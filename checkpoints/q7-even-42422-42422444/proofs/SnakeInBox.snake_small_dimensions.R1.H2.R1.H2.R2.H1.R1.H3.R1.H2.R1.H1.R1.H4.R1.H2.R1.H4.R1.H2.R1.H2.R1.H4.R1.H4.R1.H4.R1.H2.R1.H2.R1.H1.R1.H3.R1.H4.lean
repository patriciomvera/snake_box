import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s39733 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 3522845) (lf 108862657576996) (lf 1155209)) (node (lf 11879702673) (lf 7895963155152276619294) (lf 11879702673) (lf 11879702673)) (node (lf 114912858267791) (lf 10805673996) (lf 114912858267791) (lf 114912858267791)) (node (lf 8255266891) (lf 7453376393276635529224) (lf 8255266891) (lf 8255266891))) (node (node (lf 82209907429036952849072140) (lf 3490125) (lf 765702106941571108) (lf 82209907429036952849072140)) (node (lf 1531963) (lf 6641611587432091074604) (lf 1531963) (lf 1531963)) (node (lf 12618104422856315822150) (lf 17248600134) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 1974385) (lf 8560027917512914272268) (lf 1974385) (lf 1974385))) (node (node (lf 29140078370853) (lf 3244411) (lf 9076680879959936892964) (lf 29140078370853)) (node (lf 2105535) (lf 9371864822732938641460) (lf 2105535) (lf 2105535)) (node (lf 14832853205) (lf 1157536166317735978) (lf 14832853205) (lf 14832853205)) (node (lf 1144050661371592886) (lf 8560036925811680657422) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 102266259734699) (lf 8043483061248158040088) (lf 9002920928561263624234) (lf 102266259734699)) (node (lf 128107132035269) (lf 8855401037858544992332) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443580645) (lf 9002650693891923230728) (lf 16443580645) (lf 16443580645)) (node (lf 139104127525053) (lf 1044925283436396580) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1188989886728896521) (lf 3309863) (lf 135251071254566) (lf 1188989886728896521)) (node (lf 942139) (lf 9372080983420424912926) (lf 942139) (lf 942139)) (node (lf 5436448841) (lf 115458117214220) (lf 5436448841) (lf 5436448841)) (node (lf 68727060930605) (lf 9224434961141814099976) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14295474325) (lf 3408225) (lf 1107976778133979174) (lf 14295474325)) (node (lf 1126003273486385306) (lf 9371756731943835041836) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 8120901717) (lf 16778215457) (lf 8120901717) (lf 8120901717)) (node (lf 8255348851) (lf 945864782794768396) (lf 8255348851) (lf 8255348851))) (node (node (lf 56628540153895) (lf 3506559) (lf 1126015366570393636) (lf 56628540153895)) (node (lf 178125984563269) (lf 8855419040162426601526) (lf 178125984563269) (lf 178125984563269)) (node (lf 8523604055) (lf 1157559257807093828) (lf 8523604055) (lf 8523604055)) (node (lf 9445854497302812360888) (lf 8560181040999756775438) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 90673421238059478307602444) (lf 7896107267041817853976) (lf 1126015368717877316) (lf 90673421238059478307602444)) (node (lf 1486246157188972619) (lf 9298122900026426048596) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 6912794663) (lf 90169080578056) (lf 6912794663) (lf 6912794663)) (node (lf 17114816735) (lf 891820488291565636) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 1207006484530069517) (lf 3309875) (lf 134153572876356) (lf 1207006484530069517)) (node (lf 1098981675319459988) (lf 9297996775047603634216) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 120410953392339) (lf 1157554856136638478) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104127590605) (lf 747678911399510028) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 119857371906203) (lf 3342697) (lf 1107994370320023622) (lf 119857371906203)) (node (lf 16980091061) (lf 9371864818334892130348) (lf 16980091061) (lf 16980091061)) (node (lf 1794139) (lf 141304022646906) (lf 1794139) (lf 1794139)) (node (lf 136905641205973) (lf 84672328613902) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 57727112224777) (lf 7895963147455695224848) (lf 8560172046994641551398) (lf 57727112224777)) (node (lf 12027736550504854519879) (lf 8855401027962940342330) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 778329) (lf 1157562556744679498) (lf 778329) (lf 778329)) (node (lf 69827243499579) (lf 9224434964440348983310) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8707709976289488437388) (lf 9372080980121890029592) (lf 9224416980828165046342) (lf 8707709976289488437388)) (node (lf 44535388872717) (lf 9372081028500401651824) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500754985) (lf 115459056795656) (lf 66527500754985) (lf 66527500754985)) (node (lf 3350935) (lf 1044946174157324362) (lf 3350935) (lf 3350935)))) (node (node (node (lf 43433863553039) (lf 3342661) (lf 15570976872) (lf 43433863553039)) (node (lf 8120639543) (lf 9150512894450206359592) (lf 8120639543) (lf 8120639543)) (node (lf 134705007206611) (lf 141303619944564) (lf 134705007206611) (lf 134705007206611)) (node (lf 17114734799) (lf 111060070252556) (lf 17114734799) (lf 17114734799))) (node (node (lf 10551960982613844549646) (lf 3342709) (lf 8560036937906308562980) (lf 10551960982613844549646)) (node (lf 17114325179) (lf 7600959373956556062766) (lf 17114325179) (lf 17114325179)) (node (lf 120410684874907) (lf 1157518573862993958) (lf 120410684874907) (lf 120410684874907)) (node (lf 69826975260759) (lf 111060204470286) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 128105521160329) (lf 9371765723749927010320) (lf 9076843010646034153510) (lf 128105521160329)) (node (lf 40136939708425) (lf 9298113886230101524552) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810593) (lf 1157560360539963508) (lf 1810593) (lf 1810593)) (node (lf 1144052309766652090) (lf 90170289455140) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 11745452175) (lf 8855337961075482624028) (lf 1099005866521034856) (lf 11745452175)) (node (lf 8707854109071898132676) (lf 1157518571849728008) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835899593) (lf 9002758780282980319240) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326223) (lf 1126035156705951862) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1220749) (lf 3473695) (lf 129753378816036) (lf 1220749)) (node (lf 16174686381) (lf 7527046288075924013086) (lf 16174686381) (lf 16174686381)) (node (lf 14966972619) (lf 1157515273583230988) (lf 14966972619) (lf 14966972619)) (node (lf 16846266603) (lf 9224263824355973709832) (lf 16846266603) (lf 16846266603))) (node (node (lf 114910844559503) (lf 3391829) (lf 1044925283839049764) (lf 114910844559503)) (node (lf 8254873643) (lf 9297942734051098345516) (lf 8254873643) (lf 8254873643)) (node (lf 135804653068499) (lf 1720481) (lf 135804653068499) (lf 135804653068499)) (node (lf 13577380161132188991536) (lf 7231871351402665394188) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 160532187676709) (lf 3375485) (lf 8560181053094384680996) (lf 160532187676709)) (node (lf 2105533) (lf 7527109351664846848054) (lf 2105533) (lf 2105533)) (node (lf 14832804045) (lf 1157554858015686698) (lf 14832804045) (lf 14832804045)) (node (lf 66528440393833) (lf 8560054940210190172174) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 128655344124075) (lf 7600770210677578252312) (lf 1098993769208774698) (lf 128655344124075)) (node (lf 7969930299079227113608) (lf 9150666036628746534988) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676933) (lf 747678911131074568) (lf 15906676933) (lf 15906676933)) (node (lf 9445872513899808129212) (lf 891803995617148966) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11342651529) (lf 3522857) (lf 111062083518506) (lf 11342651529)) (node (lf 7852171301) (lf 7379481348182792060968) (lf 7852171301) (lf 7852171301)) (node (lf 5436416017) (lf 1157554856002420748) (lf 5436416017) (lf 5436416017)) (node (lf 13429788193594314407980) (lf 6051171644292049518604) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1253401) (lf 3514795) (lf 115460130684970) (lf 1253401)) (node (lf 4094124061) (lf 7527172396562072010796) (lf 4094124061) (lf 4094124061)) (node (lf 8120901657) (lf 141298251284516) (lf 8120901657) (lf 8120901657)) (node (lf 1007731) (lf 8560199054298754662412) (lf 1007731) (lf 1007731))) (node (node (lf 100617059377319) (lf 7600743184681767469072) (lf 9224434976534976888868) (lf 100617059377319)) (node (lf 125907840344261) (lf 9372062982216054931510) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523603999) (lf 115462009045025) (lf 8523603999) (lf 8523603999)) (node (lf 2056315) (lf 8560199055398266290190) (lf 2056315) (lf 2056315))) (node (node (lf 95119232770189) (lf 9298077831044803428376) (lf 9224480030123436720196) (lf 95119232770189)) (node (lf 119860593524939) (lf 9298276022413756923988) (lf 119860593524939) (lf 119860593524939)) (node (lf 15638257831) (lf 108860778528776) (lf 15638257831) (lf 15638257831)) (node (lf 1056895) (lf 1062957274131955780) (lf 1056895) (lf 1056895)))) (node (node (node (lf 13758505101) (lf 3375425) (lf 14094483526) (lf 13758505101)) (node (lf 7986405415) (lf 7822320299542938452008) (lf 7986405415) (lf 7986405415)) (node (lf 14631485651) (lf 2105492) (lf 14631485651) (lf 14631485651)) (node (lf 9298240007368016167116) (lf 909808497985142796) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1279055281669775372) (lf 3375473) (lf 135254024339574) (lf 1279055281669775372)) (node (lf 1564735) (lf 9371873825534146887724) (lf 1564735) (lf 1564735)) (node (lf 12765696389844770185290) (lf 1157532867380150308) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 1135043461982748852) (lf 909808498119360526) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 101716168335525) (lf 6862963493724590800912) (lf 945864784539598886) (lf 101716168335525)) (node (lf 1468229559387799623) (lf 9298239979323086733370) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 729169) (lf 141303083581548) (lf 729169) (lf 729169)) (node (lf 114248139087094465260372026) (lf 11007066148) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 26941189316623) (lf 7822176177757792567324) (lf 1126015369120530506) (lf 26941189316623)) (node (lf 130306155323595) (lf 141300398063649) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129453998121) (lf 1107970179856252936) (lf 62129453998121) (lf 62129453998121)) (node (lf 3514795) (lf 1126010967450140746) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1216014783430770703) (lf 3293511) (lf 16778936442) (lf 1216014783430770703)) (node (lf 3825541145) (lf 8855401018067335692328) (lf 3825541145) (lf 3825541145)) (node (lf 134704470319253) (lf 11007172644) (lf 134704470319253) (lf 134704470319253)) (node (lf 17114685615) (lf 134149814779916) (lf 17114685615) (lf 17114685615))) (node (node (lf 999903581619609754) (lf 3277175) (lf 7231889378995314442276) (lf 999903581619609754)) (node (lf 12819226783) (lf 9298077843139431333934) (lf 12819226783) (lf 12819226783)) (node (lf 8191345281055680184474) (lf 891803990382395425) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 113039213253971786519593014) (lf 134149948997646) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 8560118005452542083208) (lf 8855337954478412857360) (lf 9224480013630762303526) (lf 8560118005452542083208)) (node (lf 57729259970569) (lf 9150566955237920948296) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105553) (lf 76974940848136) (lf 2105553) (lf 2105553)) (node (lf 68727732019261) (lf 108861987127366) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 7010555477762724118670) (lf 9371864809538799108124) (lf 1108019662845558900) (lf 7010555477762724118670)) (node (lf 8707854107422429315212) (lf 1157536164036034568) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803241) (lf 7453250292487068925960) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490065) (lf 13154598980) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1613973) (lf 3195173) (lf 93469628776486) (lf 1613973)) (node (lf 3959873589) (lf 7600959365160463040542) (lf 3959873589) (lf 3959873589)) (node (lf 13893165199) (lf 882794047046451212) (lf 13893165199) (lf 13893165199)) (node (lf 1925323) (lf 9002920909869565952008) (lf 1925323) (lf 1925323))) (node (node (lf 7674638256168252833928) (lf 3359063) (lf 1125990077131866148) (lf 7674638256168252833928)) (node (lf 105015911211163) (lf 7527082324569524437036) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108007568621101266) (lf 15570575464) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16175177961) (lf 8707610877302113878028) (lf 16175177961) (lf 16175177961))) (node (node (lf 12148088997) (lf 3473789) (lf 8560199067492894195748) (lf 12148088997)) (node (lf 1450145) (lf 9371846809433940754486) (lf 1450145) (lf 1450145)) (node (lf 14832738461) (lf 1157533969039278148) (lf 14832738461) (lf 14832738461)) (node (lf 113643749955258445145505848) (lf 7453367389375915655182) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 24741897609229) (lf 7600815246673852039192) (lf 945864786552864836) (lf 24741897609229)) (node (lf 8560262142083443753096) (lf 9372062994310682837068) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15369543845) (lf 909808497716707336) (lf 15369543845) (lf 15369543845)) (node (lf 69827243728959) (lf 1107976777731325990) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 110512261177481) (lf 3260715) (lf 134151828045866) (lf 110512261177481)) (node (lf 134702591025317) (lf 7600878305864728363048) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948559) (lf 141297177444366) (lf 16174948559) (lf 16174948559)) (node (lf 139104127639757) (lf 945833996468731916) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 972878685320454292) (lf 3228003) (lf 891820488694218820) (lf 972878685320454292)) (node (lf 8389107757) (lf 9150485875051465343020) (lf 8389107757) (lf 8389107757)) (node (lf 14564384921) (lf 108861986971718) (lf 14564384921) (lf 14564384921)) (node (lf 68727597867061) (lf 1062964970176479244) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 126456052383911) (lf 7379400270195359711248) (lf 7231889380094826070054) (lf 126456052383911)) (node (lf 125908377247941) (lf 9150485882748046737466) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967070879) (lf 1157559257941311558) (lf 14967070879) (lf 14967070879)) (node (lf 69827377979451) (lf 1044950571801182222) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 130303739125901) (lf 8855364980474223640600) (lf 9076707920249398837318) (lf 130303739125901)) (node (lf 1679437) (lf 9298276023513268551766) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 129751499767816) (lf 16577781959) (lf 16577781959)) (node (lf 2105599) (lf 909835986312708166) (lf 2105599) (lf 2105599)))) (node (node (node (lf 11611119757) (lf 3506497) (lf 135253218738246) (lf 11611119757)) (node (lf 1107989974287311014) (lf 9298059825442386935848) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1531274456747122756) (lf 141298385453094) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 9298226494919463764140) (lf 1107966881589805068) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 86322065875085) (lf 3482023) (lf 1108015261040951404) (lf 86322065875085)) (node (lf 8523341883) (lf 9298122878036193493036) (lf 8523341883) (lf 8523341883)) (node (lf 121510733373595) (lf 1044925284308811812) (lf 121510733373595) (lf 121510733373595)) (node (lf 9298276040562678857908) (lf 1107966881724022798) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 128104984289447) (lf 8043555114444149587984) (lf 9224263840848648126502) (lf 128104984289447)) (node (lf 117661570236615) (lf 8855355999663247949896) (lf 117661570236615) (lf 117661570236615)) (node (lf 1827037) (lf 1157554862176436328) (lf 1827037) (lf 1827037)) (node (lf 139105067163867) (lf 13288767558) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 97318524510375) (lf 6862963500321660567580) (lf 9224416983027188301898) (lf 97318524510375)) (node (lf 112713566560397) (lf 141303619682337) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282160193960348811304) (lf 945846090828382216) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3293449) (lf 135254024290422) (lf 3293449) (lf 3293449)))) (node (node (node (lf 113811198828687) (lf 3539273) (lf 137454523727976) (lf 113811198828687)) (node (lf 12416639145) (lf 9298140890235679752232) (lf 12416639145) (lf 12416639145)) (node (lf 9003002018649834406084) (lf 11141128230) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 15503843503) (lf 747682209934393356) (lf 15503843503) (lf 15503843503))) (node (node (lf 270365) (lf 3424633) (lf 8707628904894762926116) (lf 270365)) (node (lf 466993) (lf 9372080992216517935150) (lf 466993) (lf 466993)) (node (lf 6241869901) (lf 1157552658723962918) (lf 6241869901) (lf 6241869901)) (node (lf 140204444672231) (lf 765696608578125838) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 58827026571307) (lf 9298077826646756917264) (lf 9224254835848416624682) (lf 58827026571307)) (node (lf 119310502125765) (lf 9298239987019668127816) (lf 119310502125765) (lf 119310502125765)) (node (lf 942183) (lf 7305541231908302716936) (lf 942183) (lf 942183)) (node (lf 114852675792886373586534460) (lf 129752708055148) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3288719377) (lf 8855392004271011168284) (lf 9224480056511715786868) (lf 3288719377)) (node (lf 43435743043599) (lf 1157552656710696968) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855486620552901755048) (lf 9076563770976462258184) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473689) (lf 15570518120) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 22541666230281) (lf 3326245) (lf 14094221350) (lf 22541666230281)) (node (lf 7718002741) (lf 9298077834343338311710) (lf 7718002741) (lf 7718002741)) (node (lf 5436465229) (lf 1157533965281181708) (lf 5436465229) (lf 5436465229)) (node (lf 15772246187) (lf 1062964969908043784) (lf 15772246187) (lf 15772246187))) (node (node (lf 12147957909) (lf 3391835) (lf 115459862249510) (lf 12147957909)) (node (lf 855787295844155546) (lf 8043591158634331406380) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 5973401673) (lf 17248911468) (lf 5973401673) (lf 5973401673)) (node (lf 16175145137) (lf 945863683283124236) (lf 16175145137) (lf 16175145137))) (node (node (lf 1026919682631073957) (lf 3383707) (lf 9224281854147646013476) (lf 1026919682631073957)) (node (lf 1613893) (lf 9150512902146787754038) (lf 1613893) (lf 1613893)) (node (lf 6376087631) (lf 141301338636356) (lf 6376087631) (lf 6376087631)) (node (lf 136905775456441) (lf 9002893891570336563214) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 59926672416805) (lf 7600842268271616311320) (lf 9224281871739832057924) (lf 59926672416805)) (node (lf 12175328519692063703115) (lf 9298239990318203011150) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 7047274567) (lf 1098959682066612232) (lf 7047274567) (lf 7047274567)) (node (lf 14093889002893577273406) (lf 115460130635818) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 24740957921293) (lf 3162419) (lf 111063828348996) (lf 24740957921293)) (node (lf 846777897163456660) (lf 7379535391378320605224) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14027432081) (lf 1157515273717448718) (lf 14027432081) (lf 14027432081)) (node (lf 132507057823917) (lf 9076437672385918910476) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 120407194837147) (lf 3178857) (lf 1126007669317910596) (lf 120407194837147)) (node (lf 12685107357) (lf 8043699245025388494892) (lf 12685107357) (lf 12685107357)) (node (lf 16711885001) (lf 141302814687336) (lf 16711885001) (lf 16711885001)) (node (lf 13724936103172250681396) (lf 9224416948942327840780) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 22542605918217) (lf 7379409277394614468624) (lf 8707628905994274553894) (lf 22542605918217)) (node (lf 1026937276964864197) (lf 9150503897146556252218) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 17114587343) (lf 1157552661139882058) (lf 17114587343) (lf 17114587343)) (node (lf 68727731871803) (lf 1126015365093998606) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8707709976289488486564) (lf 8855401009271242670104) (lf 1098993771087822918) (lf 8707709976289488486564)) (node (lf 59928551710789) (lf 9298276025712291807322) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642343) (lf 738675010411200520) (lf 66528037642343) (lf 66528037642343)) (node (lf 3187075) (lf 1098987170662613062) (lf 3187075) (lf 3187075)))) (node (node (node (lf 918828892453732493) (lf 3195205) (lf 129755928952906) (lf 918828892453732493)) (node (lf 135252682399910) (lf 9371864816135868874792) (lf 135252682399910) (lf 135252682399910)) (node (lf 119311307530437) (lf 141300801372234) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175161519) (lf 91268860657676) (lf 16175161519) (lf 16175161519))) (node (node (lf 8117414157133615939732) (lf 3195253) (lf 6272640672762163413028) (lf 8117414157133615939732)) (node (lf 8523341855) (lf 9298239971626505338924) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356811) (lf 1157560355171254308) (lf 138003676356811) (lf 138003676356811)) (node (lf 69827109511255) (lf 91268994875406) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 128104984289445) (lf 9371720687753653223440) (lf 1062964971921309734) (lf 128104984289445)) (node (lf 1646665) (lf 7822347338732888768584) (lf 1646665) (lf 1646665)) (node (lf 1826977) (lf 1157559260491448428) (lf 1826977) (lf 1826977)) (node (lf 1144052860663447770) (lf 15838904428) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 11879702671) (lf 9371765730346996776988) (lf 9076897073632771997770) (lf 11879702671)) (node (lf 130306155323589) (lf 10805641224) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108608430249) (lf 7453232278088559411208) (lf 128108608430249) (lf 128108608430249)) (node (lf 3293453) (lf 1126027460124557416) (lf 3293453) (lf 3293453)))) (node (node (node (lf 927837191354318991) (lf 3260747) (lf 135256305746036) (lf 927837191354318991)) (node (lf 16711622837) (lf 9372026945722454507560) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 11409563690) (lf 1761367) (lf 1761367)) (node (lf 1080992568866095278) (lf 1125984578634203148) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 1319069) (lf 3539321) (lf 7305793448880598712356) (lf 1319069)) (node (lf 1564861) (lf 9371765743541136310324) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 1157560355305472038) (lf 6241820701) (lf 6241820701)) (node (lf 140204310323415) (lf 7231862345302922264590) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1342130966965370923) (lf 9298239956233342550032) (lf 9224263843047671382058) (lf 1342130966965370923)) (node (lf 114912455614601) (lf 9372081006510169096264) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925349) (lf 78074452492296) (lf 1925349) (lf 1925349)) (node (lf 139105067180221) (lf 747687708029403172) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3288670225) (lf 9298140883638609985564) (lf 3288670225) (lf 3288670225)) (node (lf 12322848423588720590862) (lf 725157614727577612) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1925227) (lf 8560172030501967134728) (lf 1925227) (lf 1925227)) (node (lf 3391773) (lf 16778477690) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 1220745) (lf 3359007) (lf 111061680865316) (lf 1220745)) (node (lf 16174686383) (lf 9297915704756752678942) (lf 16174686383) (lf 16174686383)) (node (lf 14027448463) (lf 17248124940) (lf 14027448463) (lf 14027448463)) (node (lf 8255266859) (lf 945864782526332936) (lf 8255266859) (lf 8255266859))) (node (node (lf 82209907429036952849072136) (lf 3359055) (lf 882795697253416996) (lf 82209907429036952849072136)) (node (lf 4094124075) (lf 7527055302971760164908) (lf 4094124075) (lf 4094124075)) (node (lf 119311441748167) (lf 13557309514) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129722695761) (lf 8707601870102859120652) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1315079681447624741) (lf 3277179) (lf 9224254832549881741348) (lf 1315079681447624741)) (node (lf 1548473) (lf 9150666023434607001652) (lf 1548473) (lf 1548473)) (node (lf 14832853197) (lf 115460130480170) (lf 14832853197) (lf 14832853197)) (node (lf 1117028512710705334) (lf 9076545759876487626766) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1053944579064430763) (lf 9297861658262689251352) (lf 9076707904856236048426) (lf 1053944579064430763)) (node (lf 128106595131529) (lf 8855419052257054507084) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241477) (lf 9933225992) (lf 15638241477) (lf 15638241477)) (node (lf 9445872513900345131228) (lf 1062939681945911332) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1188989886728962057) (lf 3326247) (lf 137450094542886) (lf 1188989886728962057)) (node (lf 1378164162030911540) (lf 6641602578033813061672) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 7583965261) (lf 141301338177548) (lf 7583965261) (lf 7583965261)) (node (lf 62129722466349) (lf 9224479997138087886856) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117110136348821) (lf 3440993) (lf 1125991176643493926) (lf 117110136348821)) (node (lf 1126004372998013082) (lf 9371765739143089799212) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973385241) (lf 16778535034) (lf 5973385241) (lf 5973385241)) (node (lf 958579) (lf 8560181039900245147660) (lf 958579) (lf 958579))) (node (node (lf 1324114368627277863) (lf 3539327) (lf 9076843009546522525732) (lf 1324114368627277863)) (node (lf 178126521434181) (lf 9298140897932261146678) (lf 178126521434181) (lf 178126521434181)) (node (lf 6376054815) (lf 1157560357318737988) (lf 6376054815) (lf 6376054815)) (node (lf 9445854497302812229816) (lf 9002902898769591320590) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 97318390292645) (lf 8855337958876459368472) (lf 9224416979728653418564) (lf 97318390292645)) (node (lf 120410416455883) (lf 9371909876321398472788) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908967) (lf 91268592222216) (lf 1908967) (lf 1908967)) (node (lf 17114816703) (lf 909834886801080388) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 1207006484530167821) (lf 3326259) (lf 135253084520516) (lf 1207006484530167821)) (node (lf 9002857885867424645268) (lf 9371783751342576058408) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119861130461395) (lf 1157559254183215118) (lf 119861130461395) (lf 119861130461395)) (node (lf 139104127590573) (lf 765693309909024780) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 981886983952629915) (lf 3178861) (lf 1126008768829538374) (lf 981886983952629915)) (node (lf 12684992669) (lf 8043708252224643252268) (lf 12684992669) (lf 12684992669)) (node (lf 67626341195851) (lf 1157516374705487908) (lf 67626341195851) (lf 67626341195851)) (node (lf 136905641074869) (lf 765693310043242510) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 89464347826477860678582280) (lf 9297915697060171284496) (lf 8707745999584586399782) (lf 89464347826477860678582280)) (node (lf 1468220762757857351) (lf 8855419042361449857082) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1056863) (lf 127557442535457) (lf 1056863) (lf 1056863)) (node (lf 114248139091603013227069530) (lf 9076897040647423164430) (lf 114248139091603013227069530) (lf 114248139091603013227069530))) (node (node (lf 1433647) (lf 7600770212876601507868) (lf 9224434995226674561094) (lf 1433647)) (node (lf 59928551661581) (lf 9372081032898448162936) (lf 59928551661581) (lf 59928551661581)) (node (lf 57731273269289) (lf 1044919785072951304) (lf 57731273269289) (lf 57731273269289)) (node (lf 3416479) (lf 1062960572666839114) (lf 3416479) (lf 3416479)))) (node (node (node (lf 43433863667727) (lf 3162439) (lf 15839412332) (lf 43433863667727)) (node (lf 3825639465) (lf 9298086847040151207976) (lf 3825639465) (lf 3825639465)) (node (lf 121510330785941) (lf 141304022597754) (lf 121510330785941) (lf 121510330785941)) (node (lf 17114734767) (lf 14094008332) (lf 17114734767) (lf 17114734767))) (node (node (lf 10551960982613844549646) (lf 3211639) (lf 8707610890496253411364) (lf 10551960982613844549646)) (node (lf 12819292335) (lf 7822320302841473335342) (lf 12819292335) (lf 12819292335)) (node (lf 138003407855771) (lf 882796790993436705) (lf 138003407855771) (lf 138003407855771)) (node (lf 69826975162455) (lf 14094024718) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 6789194545579406164104) (lf 7600959357463881646096) (lf 9224416963235979001894) (lf 6789194545579406164104)) (node (lf 57729259986953) (lf 9150548940839411433544) (lf 57729259986953) (lf 57729259986953)) (node (lf 1777873) (lf 1157562559563251828) (lf 1777873) (lf 1777873)) (node (lf 2072701) (lf 91269801082918) (lf 2072701) (lf 2072701))) (node (node (lf 105015105872015) (lf 9150485866255372320796) (lf 1126027464285306984) (lf 105015105872015)) (node (lf 8117504253868195217548) (lf 882794046778015752) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835899561) (lf 9224119709167897591816) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408145) (lf 11007115300) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1351821) (lf 3490079) (lf 134151425392676) (lf 1351821)) (node (lf 11879653521) (lf 7600833264370896437278) (lf 11879653521) (lf 11879653521)) (node (lf 13893197967) (lf 747686058225090572) (lf 13893197967) (lf 13893197967)) (node (lf 15906726091) (lf 945866981549621256) (lf 15906726091) (lf 15906726091))) (node (node (lf 6493974569610265067656) (lf 3424597) (lf 1062939682348564516) (lf 6493974569610265067656)) (node (lf 103916399583387) (lf 6715425585324827770924) (lf 103916399583387) (lf 103916399583387)) (node (lf 135804116164807) (lf 1720449) (lf 135804116164807) (lf 135804116164807)) (node (lf 13577380161132188794928) (lf 7305658327697637818380) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 99517413531813) (lf 3391869) (lf 9076689887159191650340) (lf 99517413531813)) (node (lf 1515697) (lf 9297996782744185028662) (lf 1515697) (lf 1515697)) (node (lf 16980353237) (lf 1157559256062263338) (lf 16980353237) (lf 16980353237)) (node (lf 66528440393785) (lf 8707628892800135020558) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1417261) (lf 7822131139562495524888) (lf 1108000968463532074) (lf 1417261)) (node (lf 8560226109437932765320) (lf 9298239989218691383372) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676901) (lf 765693309640589320) (lf 15906676901) (lf 15906676901)) (node (lf 9445872510601273245884) (lf 115459862200358) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13490135177) (lf 3162411) (lf 14094254122) (lf 13490135177)) (node (lf 64325255864357) (lf 9297942731852075089960) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583965201) (lf 1157559254048997388) (lf 7583965201) (lf 7583965201)) (node (lf 13429734148749316948012) (lf 6272532573176966791180) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1261056277933719577) (lf 3539297) (lf 1044928582373933098) (lf 1261056277933719577)) (node (lf 4094074925) (lf 7896107278036934131756) (lf 4094074925) (lf 4094074925)) (node (lf 14564384981) (lf 91270270894118) (lf 14564384981) (lf 14564384981)) (node (lf 2007157) (lf 9002920912068589207564) (lf 2007157) (lf 2007157))) (node (node (lf 127005875314855) (lf 7895891089861657165840) (lf 9076897052742051069988) (lf 127005875314855)) (node (lf 13758963909) (lf 9372080996614564446262) (lf 13758963909) (lf 13758963909)) (node (lf 14967070935) (lf 115462009528390) (lf 14967070935) (lf 14967070935)) (node (lf 69827377979507) (lf 8707773007988211138574) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 130303739125925) (lf 9371864807339775852568) (lf 8560199086184591867974) (lf 130303739125925)) (node (lf 128656686547147) (lf 9372081013107238862932) (lf 128656686547147) (lf 128656686547147)) (node (lf 2023655) (lf 111059801817096) (lf 2023655) (lf 2023655)) (node (lf 1056893) (lf 1098986071150985284) (lf 1056893) (lf 1056893)))) (node (node (node (lf 95118293082253) (lf 3408193) (lf 127556637229126) (lf 95118293082253)) (node (lf 135802102669479) (lf 7896107275837910876200) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 10335977601) (lf 1744981) (lf 1744981)) (node (lf 9298240007368016167084) (lf 115458654175244) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1279072875734892573) (lf 3408241) (lf 137453047595130) (lf 1279072875734892573)) (node (lf 4228341815) (lf 7896161321232462676012) (lf 4228341815) (lf 4228341815)) (node (lf 121510733439179) (lf 1157533966891794468) (lf 121510733439179) (lf 121510733439179)) (node (lf 1135043461982617780) (lf 115458654191630) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 92919941079177) (lf 7379472327789397770256) (lf 8560181054193896308774) (lf 92919941079177)) (node (lf 118211393167559) (lf 9298276008120105762874) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056857) (lf 141303620452468) (lf 1056857) (lf 1056857)) (node (lf 140204713140459) (lf 11141283878) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 25841409253391) (lf 7895963154052764991516) (lf 8707908148962381332554) (lf 25841409253391)) (node (lf 114912724082829) (lf 141300800765985) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500509225) (lf 1125984578365767688) (lf 66527500509225) (lf 66527500509225)) (node (lf 3547567) (lf 127557442895976) (lf 3547567) (lf 3547567)))) (node (node (node (lf 96217938927759) (lf 3342663) (lf 129757942218856) (lf 96217938927759)) (node (lf 8120639529) (lf 9298122875837170237480) (lf 8120639529) (lf 8120639529)) (node (lf 134704738771141) (lf 17248321572) (lf 134704738771141) (lf 134704738771141)) (node (lf 15772278959) (lf 135249326424076) (lf 15772278959) (lf 15772278959))) (node (node (lf 999903581619609742) (lf 3342711) (lf 7305676355290286866468) (lf 999903581619609742)) (node (lf 17114325167) (lf 9371864819434403758126) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029609626) (lf 891803994342080550) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 113039213253971786519461942) (lf 135249460641806) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 8560118009301034123400) (lf 9150485859658302554128) (lf 7453367404769078444074) (lf 8560118009301034123400)) (node (lf 99135754527527676485877768) (lf 9298140907827865796680) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1712289) (lf 6051162634893771505672) (lf 1712289) (lf 1712289)) (node (lf 114852675792889672658419804) (lf 111061010382922) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1450033) (lf 8855364982673246896156) (lf 1126034061355073652) (lf 1450033)) (node (lf 8707854109071898083468) (lf 115457847992328) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789159081) (lf 945849389363314696) (lf 132506789159081) (lf 132506789159081)) (node (lf 3522833) (lf 13288816710) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1613989) (lf 3227941) (lf 107763280150566) (lf 1613989)) (node (lf 450613) (lf 7822320294045380313118) (lf 450613) (lf 450613)) (node (lf 14966972559) (lf 882782501436162060) (lf 14966972559) (lf 14966972559)) (node (lf 1925291) (lf 9076707886164538376200) (lf 1925291) (lf 1925291))) (node (node (lf 10537345173) (lf 3424599) (lf 765703206453198886) (lf 10537345173)) (node (lf 138001528610987) (lf 7600869300864496861228) (lf 138001528610987) (lf 138001528610987)) (node (lf 1108007568621101254) (lf 15570313320) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 16175177937) (lf 9076545758776975998988) (lf 16175177937) (lf 16175177937))) (node (node (lf 15369314469) (lf 3506557) (lf 8707773020082839044132) (lf 15369314469)) (node (lf 2105521) (lf 8043699250522946633782) (lf 2105521) (lf 2105521)) (node (lf 16980353181) (lf 1157536168062566468) (lf 16980353181) (lf 16980353181)) (node (lf 113643749955257345633878072) (lf 945863683417341966) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 59926403964965) (lf 6641602569237720039448) (lf 8560181070686570725444) (lf 59926403964965)) (node (lf 1663051) (lf 9372081008709192351820) (lf 1663051) (lf 1663051)) (node (lf 9003074085041038983332) (lf 115458654142472) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 14093889002893577470046) (lf 882798995385647146) (lf 14093889002893577470046) (lf 14093889002893577470046)))) (node (node (node (lf 110512261243017) (lf 3309867) (lf 135251339690026) (lf 110512261243017)) (node (lf 134702859460773) (lf 8855256902879259574312) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027448465) (lf 10805690382) (lf 14027448465) (lf 14027448465)) (node (lf 130307900154029) (lf 8559928838321111941132) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 972878685320454280) (lf 3260771) (lf 1062957274534608964) (lf 972878685320454280)) (node (lf 8389107741) (lf 9298059827641410191404) (lf 8389107741) (lf 8389107741)) (node (lf 14564368585) (lf 111061010227274) (lf 14564368585) (lf 14564368585)) (node (lf 66528305913909) (lf 1098993767195508748) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 126456052433063) (lf 7822122127965194256400) (lf 7305676356389798494246) (lf 126456052433063)) (node (lf 14295867589) (lf 9298059835337991585850) (lf 14295867589) (lf 14295867589)) (node (lf 14967038159) (lf 1157560357452955718) (lf 14967038159) (lf 14967038159)) (node (lf 68727732068443) (lf 1062964970310696974) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 130304007577741) (lf 7896161310237346398232) (lf 9224281872839343685702) (lf 130304007577741)) (node (lf 44535388921925) (lf 9372081014206750490710) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781927) (lf 134149546344456) (lf 16577781927) (lf 16577781927)) (node (lf 2105597) (lf 115462009684038) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13758603405) (lf 3522881) (lf 137452242026566) (lf 13758603405)) (node (lf 135252682408119) (lf 9371846801737359360040) (lf 135252682408119) (lf 135252682408119)) (node (lf 1531287651155116117) (lf 93469294100522) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 9298240007367613317292) (lf 1125981280099319820) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 103914386186389) (lf 3506545) (lf 1126029659550466156) (lf 103914386186389)) (node (lf 4228309039) (lf 8855419034664868462636) (lf 4228309039) (lf 4228309039)) (node (lf 122610245066955) (lf 1157552658589745188) (lf 122610245066955) (lf 122610245066955)) (node (lf 2023543) (lf 1125981280233537550) (lf 2023543) (lf 2023543))) (node (node (lf 101716168335497) (lf 8855211853688846254096) (lf 945866983562887206) (lf 101716168335497)) (node (lf 126457663258823) (lf 9150503904843137646664) (lf 126457663258823) (lf 126457663258823)) (node (lf 1827033) (lf 1157559260223012968) (lf 1827033) (lf 1827033)) (node (lf 139105067032763) (lf 13557203018) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 11879702699) (lf 9297933718055750565916) (lf 9003074068540780544074) (lf 11879702699)) (node (lf 130306960629963) (lf 725156514947497992) (lf 130306960629963) (lf 130306960629963)) (node (lf 13282196222757367775272) (lf 8560027915313891016712) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3326217) (lf 137453047545978) (lf 3326217) (lf 3326217)))) (node (node (node (lf 95668115996815) (lf 3162443) (lf 134156257230956) (lf 95668115996815)) (node (lf 16711622839) (lf 9371927866530652176424) (lf 16711622839) (lf 16711622839)) (node (lf 8117540287063797563540) (lf 17248337958) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114456239) (lf 765696608443908108) (lf 17114456239) (lf 17114456239))) (node (node (lf 270361) (lf 3449251) (lf 9002776810074652622884) (lf 270361)) (node (lf 1056825) (lf 7527091336166825705524) (lf 1056825) (lf 1056825)) (node (lf 6241869853) (lf 1157554857747251238) (lf 6241869853) (lf 6241869853)) (node (lf 140204444672215) (lf 882790198889971726) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10994736881380318609451) (lf 9371864802941729341456) (lf 7453376411968333201450) (lf 10994736881380318609451)) (node (lf 128106595147973) (lf 9372026963314640552008) (lf 128106595147973) (lf 128106595147973)) (node (lf 942187) (lf 945832896688652296) (lf 942187) (lf 942187)) (node (lf 139105067245805) (lf 134150754566260) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 7583703087) (lf 8855401011470265925660) (lf 7583703087) (lf 7583703087)) (node (lf 52232104534031) (lf 1157554855733985288) (lf 52232104534031) (lf 52232104534031)) (node (lf 9150634525732254580904) (lf 9224137723566407106568) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3490073) (lf 15838953580) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 40133852274697) (lf 3162407) (lf 127554489745446) (lf 40133852274697)) (node (lf 942133) (lf 7896161313535881281566) (lf 942133) (lf 942133)) (node (lf 5436465225) (lf 1157536164304470028) (lf 5436465225) (lf 5436465225)) (node (lf 1941613) (lf 1098993766927073288) (lf 1941613) (lf 1941613))) (node (node (lf 14295441557) (lf 3539291) (lf 1044926383350677542) (lf 14295441557)) (node (lf 1126004373065261226) (lf 8855247897879028072492) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 8120901719) (lf 16375881844) (lf 8120901719) (lf 8120901719)) (node (lf 132507057856689) (lf 8560172032700990390284) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1368103) (lf 3408255) (lf 1044950573277577252) (lf 1368103)) (node (lf 46734412161093) (lf 7896161326730020814902) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604059) (lf 1044942876494856260) (lf 8523604059) (lf 8523604059)) (node (lf 136905641238745) (lf 9076680867865308987406) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 33538124849165) (lf 9371765728147973521432) (lf 1044950575425060932) (lf 33538124849165)) (node (lf 1486237360290627659) (lf 9298276019115222040654) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 7047274535) (lf 1107966881321369608) (lf 7047274535) (lf 7047274535)) (node (lf 14093889002893308837950) (lf 1044928581971279914) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 42333143965709) (lf 3195187) (lf 14094467140) (lf 42333143965709)) (node (lf 1098981675520925860) (lf 8043618178033072422952) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16174948553) (lf 1157518572252381198) (lf 16174948553) (lf 16174948553)) (node (lf 139104396091597) (lf 9933258764) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 120409073885339) (lf 3211625) (lf 1044943975536721990) (lf 120409073885339)) (node (lf 16980091067) (lf 8855355984270085161004) (lf 16980091067) (lf 16980091067)) (node (lf 14564270233) (lf 141303083122796) (lf 14564270233) (lf 14564270233)) (node (lf 13724918087124272185396) (lf 9076861010750892507148) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 57727112241189) (lf 6420223621556246741008) (lf 9076563787469136674854) (lf 57727112241189)) (node (lf 1630279) (lf 9298077849736501100602) (lf 1630279) (lf 1630279)) (node (lf 14966972575) (lf 1157554860163170378) (lf 14966972575) (lf 14966972575)) (node (lf 69827243696219) (lf 9076842997451894620174) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 8707655931444491223180) (lf 9298122867041077215256) (lf 1108000970342580294) (lf 8707655931444491223180)) (node (lf 42336231399437) (lf 9372063002007264231514) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454243913) (lf 747682209665957896) (lf 62129454243913) (lf 62129454243913)) (node (lf 3219847) (lf 1107994369917370438) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1171471) (lf 3227973) (lf 134153975529546) (lf 1171471)) (node (lf 3825655861) (lf 7822347321140702724136) (lf 3825655861) (lf 3825655861)) (node (lf 134704738771155) (lf 17248698516) (lf 134704738771155) (lf 134704738771155)) (node (lf 17114734823) (lf 93467883945996) (lf 17114734823) (lf 17114734823))) (node (node (lf 8117414157133615939724) (lf 3228021) (lf 7231871364596804927524) (lf 8117414157133615939724)) (node (lf 12819325111) (lf 9372026947921477763116) (lf 12819325111) (lf 12819325111)) (node (lf 122610245001371) (lf 1125990077601628196) (lf 122610245001371) (lf 122610245001371)) (node (lf 69827109511223) (lf 93468018163726) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 128105521160357) (lf 7379481334988652527632) (lf 1098993768940339238) (lf 128105521160357)) (node (lf 44535120453701) (lf 8855365006862502707272) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810649) (lf 1157560360003092588) (lf 1810649) (lf 1810649)) (node (lf 1144052860663447738) (lf 16375775348) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 96218744414351) (lf 7600959364060951412764) (lf 9224471026222716846154) (lf 96218744414351)) (node (lf 130306155323533) (lf 17248092168) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803301) (lf 945847190340026376) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326221) (lf 1099008061383540844) (lf 3326221) (lf 3326221)))) (node (node (node (lf 113261375897743) (lf 3293515) (lf 137455329034356) (lf 113261375897743)) (node (lf 16711622825) (lf 9298275998224501112872) (lf 16711622825) (lf 16711622825)) (node (lf 65427317907527) (lf 17248370730) (lf 65427317907527) (lf 65427317907527)) (node (lf 1144046262452601006) (lf 6125057699778824273932) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 1319065) (lf 3187075) (lf 7453367401470543560740) (lf 1319065)) (node (lf 1564857) (lf 7527172400960118521908) (lf 1564857) (lf 1564857)) (node (lf 8389369933) (lf 1157562554328760358) (lf 8389369933) (lf 8389369933)) (node (lf 140204310192311) (lf 945846091231035406) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 102816082665643) (lf 9372026932528314974224) (lf 945866983831322666) (lf 102816082665643)) (node (lf 128107668906183) (lf 8043708269816829296716) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925351) (lf 693632417067548680) (lf 1925351) (lf 1925351)) (node (lf 139105067049149) (lf 882795696850763812) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 7583703081) (lf 9298239962830412316700) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300615) (lf 81373255966732) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255283307) (lf 8707745983091911983112) (lf 8255283307) (lf 8255283307)) (node (lf 3440925) (lf 91270471270436) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 1351817) (lf 3408159) (lf 14094204964) (lf 1351817)) (node (lf 11879686313) (lf 6420241643651337650206) (lf 11879686313) (lf 11879686313)) (node (lf 13893198023) (lf 141297580081164) (lf 13893198023) (lf 13893198023)) (node (lf 7181262891) (lf 8560181037701221892104) (lf 7181262891) (lf 7181262891))) (node (node (lf 82209907429036952849055752) (lf 3457359) (lf 891802896508174372) (lf 82209907429036952849055752)) (node (lf 67624059232299) (lf 7600842279266732589100) (lf 67624059232299) (lf 67624059232299)) (node (lf 135804250415315) (lf 13557047370) (lf 135804250415315) (lf 135804250415315)) (node (lf 62129722695729) (lf 9076536751577721241612) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 160531650773029) (lf 3309947) (lf 7453376408669798318116) (lf 160531650773029)) (node (lf 1548465) (lf 9372026952319524274228) (lf 1548465) (lf 1548465)) (node (lf 16980353243) (lf 141301338423338) (lf 16980353243) (lf 16980353243)) (node (lf 1144050110474928310) (lf 7453250295785603809294) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 128654538801323) (lf 9371648634557661675544) (lf 9224281857446180896810) (lf 128654538801323)) (node (lf 128107668906121) (lf 9150566957436944203852) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241445) (lf 84672328564744) (lf 15638241445) (lf 15638241445)) (node (lf 9445872513900345131196) (lf 1107975678219698212) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11342585993) (lf 3424553) (lf 107763548586026) (lf 11342585993)) (node (lf 1482805) (lf 7527046293573482151976) (lf 1482805) (lf 1482805)) (node (lf 5436448785) (lf 1044923633632083980) (lf 5436448785) (lf 5436448785)) (node (lf 68726792233005) (lf 666610819571761164) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14295670933) (lf 3473761) (lf 882798995788300330) (lf 14295670933)) (node (lf 1548349) (lf 7379535393577343860780) (lf 1548349) (lf 1548349)) (node (lf 8120901705) (lf 16778272890) (lf 8120901705) (lf 8120901705)) (node (lf 8255365235) (lf 9224263826554996965388) (lf 8255365235) (lf 8255365235))) (node (node (lf 1324114369164148775) (lf 5756068777307456864272) (lf 9224416962136467374116) (lf 1324114369164148775)) (node (lf 178126521466949) (lf 9150666024534118629430) (lf 178126521466949) (lf 178126521466949)) (node (lf 8523604047) (lf 1157562556342026308) (lf 8523604047) (lf 8523604047)) (node (lf 9445854497302006923448) (lf 9076689875064563744782) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 130304007577771) (lf 9298059816646293913624) (lf 9224434994127162933316) (lf 130304007577771)) (node (lf 129207314784459) (lf 9298239993616737894484) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577798375) (lf 93467615510536) (lf 16577798375) (lf 16577798375)) (node (lf 9445881521099733975230) (lf 115461875466308) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10537279629) (lf 3391797) (lf 137452107808836) (lf 10537279629)) (node (lf 1499191) (lf 7527172394363048755240) (lf 1499191) (lf 1499191)) (node (lf 14363033811) (lf 1157560353694859278) (lf 14363033811) (lf 14363033811)) (node (lf 130307497500845) (lf 882786900220870668) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 119859250954395) (lf 3244397) (lf 127557442945128) (lf 119859250954395)) (node (lf 16980091053) (lf 8855364991469339918380) (lf 16980091053) (lf 16980091053)) (node (lf 1558297154291458122) (lf 1157518573728776228) (lf 1558297154291458122) (lf 1558297154291458122)) (node (lf 139104664461525) (lf 882786900355088398) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 89464347826477860678565896) (lf 6420241635954756255760) (lf 9002893904764476096550) (lf 89464347826477860678565896)) (node (lf 1468229558850879559) (lf 9150566947541339553850) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 761945) (lf 127557443002472) (lf 761945) (lf 761945)) (node (lf 114248139091603013227069498) (lf 9224480000436622770190) (lf 114248139091603013227069498) (lf 114248139091603013227069498))) (node (node (lf 26941189349415) (lf 7379454319987958022172) (lf 9224480031222948347974) (lf 26941189349415)) (node (lf 100344827939109294114897932) (lf 141296371245064) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528037642313) (lf 1062934183582466056) (lf 66528037642313) (lf 66528037642313)) (node (lf 3449251) (lf 1098989369685868618) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1216014782356914191) (lf 3211591) (lf 16376283252) (lf 1216014782356914191)) (node (lf 3825639449) (lf 7896161319033439420456) (lf 3825639449) (lf 3825639449)) (node (lf 134704470319301) (lf 1319066) (lf 134704470319301) (lf 134704470319301)) (node (lf 16174932143) (lf 127552744914956) (lf 16174932143) (lf 16174932143))) (node (node (lf 105014032031887) (lf 3228023) (lf 9076545771971115532324) (lf 105014032031887)) (node (lf 12819292319) (lf 8855337970971087274030) (lf 12819292319) (lf 12819292319)) (node (lf 138003407790235) (lf 882796797234806822) (lf 138003407790235) (lf 138003407790235)) (node (lf 69826975031351) (lf 127552879132686) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8560118009301034123428) (lf 7822320286348798918672) (lf 9076861025044543668262) (lf 8560118009301034123428)) (node (lf 44535120437257) (lf 9298122893429356281928) (lf 44535120437257) (lf 44535120437257)) (node (lf 2105561) (lf 1157562559697469558) (lf 2105561) (lf 2105561)) (node (lf 68727732084845) (lf 93468824338474) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12819226791) (lf 9298059818845317169180) (lf 1099008065544290412) (lf 12819226791)) (node (lf 8707800064226900869260) (lf 1157532865501102088) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108474212521) (lf 7231889363602151653384) (lf 128108474212521) (lf 128108474212521)) (node (lf 3440913) (lf 11141333030) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1613965) (lf 3522847) (lf 135250937036836) (lf 1613965)) (node (lf 16174686377) (lf 8043555122140730982430) (lf 16174686377) (lf 16174686377)) (node (lf 14966972615) (lf 1157516373094875148) (lf 14966972615) (lf 14966972615)) (node (lf 15906726059) (lf 8560199052099731406856) (lf 15906726059) (lf 15906726059))) (node (node (lf 7674638256168252850316) (lf 3490133) (lf 1098968479367594020) (lf 7674638256168252850316)) (node (lf 138001394393259) (lf 6862999537914772619308) (lf 138001394393259) (lf 138001394393259)) (node (lf 9076798002144061571270) (lf 2105554) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13577380161131920359472) (lf 945847190608461836) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 11611218085) (lf 3416479) (lf 9224263839749136498724) (lf 11611218085)) (node (lf 1515681) (lf 8855337975369133785142) (lf 1515681) (lf 1515681)) (node (lf 14832803997) (lf 1157560355573907498) (lf 14832803997) (lf 14832803997)) (node (lf 113643749955258445950943320) (lf 9076563774274997141518) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 26941055131685) (lf 7895918115857467949080) (lf 1126015366973046826) (lf 26941055131685)) (node (lf 8560262138234951729288) (lf 9372026965513663807564) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547845) (lf 882786899952435208) (lf 16443547845) (lf 16443547845)) (node (lf 2089087) (lf 1044926382948024358) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13490266249) (lf 3195179) (lf 127554758180906) (lf 13490266249)) (node (lf 64325524299813) (lf 9150395800859894513704) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027448525) (lf 1157560353560641548) (lf 14027448525) (lf 14027448525)) (node (lf 13429788191944845393964) (lf 7305550241306580729868) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 10330573028833030774792) (lf 3162467) (lf 1062942980883447850) (lf 10330573028833030774792)) (node (lf 8389107765) (lf 8043681230626878980140) (lf 8389107765) (lf 8389107765)) (node (lf 14564384969) (lf 141298653937706) (lf 14564384969) (lf 14564384969)) (node (lf 64329148440629) (lf 9076707888363561631756) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1035927981531660455) (lf 9297843639466133225488) (lf 9224471005331995918372) (lf 1035927981531660455)) (node (lf 14295834821) (lf 8043681238323460374586) (lf 14295834821) (lf 14295834821)) (node (lf 14967070927) (lf 1157552660871446598) (lf 14967070927) (lf 14967070927)) (node (lf 69827377979499) (lf 9076707889463073259534) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 103915460059277) (lf 7822347312344609701912) (lf 8707773038774536716358) (lf 103915460059277)) (node (lf 128657491853515) (lf 8855419057754612645974) (lf 128657491853515) (lf 128657491853515)) (node (lf 1892551) (lf 14093975560) (lf 1892551) (lf 1892551)) (node (lf 1056889) (lf 1107993270405742660) (lf 1056889) (lf 1056889)))) (node (node (node (lf 112710479126669) (lf 3440961) (lf 129755660517446) (lf 112710479126669)) (node (lf 135802505322663) (lf 8043681228427855724584) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327403610181) (lf 141298251235364) (lf 64327403610181) (lf 64327403610181)) (node (lf 8855504637150434525356) (lf 1044916486806503436) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10478164998020239958028) (lf 3441009) (lf 1062977065743908968) (lf 10478164998020239958028)) (node (lf 4228341807) (lf 9150539918246993887276) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139091) (lf 1157536165915082788) (lf 138003542139091) (lf 138003542139091)) (node (lf 1117027413064843444) (lf 1044916486940721166) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 128104447402149) (lf 7527046280379342618640) (lf 8707755006783841157158) (lf 128104447402149)) (node (lf 127008023060679) (lf 9372062984415078187066) (lf 127008023060679) (lf 127008023060679)) (node (lf 663585) (lf 141303754670198) (lf 663585) (lf 663585)) (node (lf 140204713140443) (lf 11409719338) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 34637770743823) (lf 9297915703657241051164) (lf 9003056054142271029322) (lf 34637770743823)) (node (lf 121509793849541) (lf 141302814277665) (lf 121509793849541) (lf 121509793849541)) (node (lf 13282196226605860044872) (lf 6125057697579801018376) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3178761) (lf 129756466151532) (lf 3178761) (lf 3178761)))) (node (node (node (lf 113810124972175) (lf 3457353) (lf 134155988795496) (lf 113810124972175)) (node (lf 8120639513) (lf 8855419032465845207080) (lf 8120639513) (lf 8120639513)) (node (lf 134705007206597) (lf 11140382753) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114652879) (lf 137448349712396) (lf 17114652879) (lf 17114652879))) (node (node (lf 1318945) (lf 3375481) (lf 7453250307880231714852) (lf 1318945)) (node (lf 17114325151) (lf 7896161322331974303790) (lf 17114325151) (lf 17114325151)) (node (lf 1810525) (lf 115459861299233) (lf 1810525) (lf 1810525)) (node (lf 113038991888536552793096246) (lf 137448483930126) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 8560118009301034107016) (lf 7600977371862391160848) (lf 945863685296390186) (lf 8560118009301034107016)) (node (lf 99135754527527676485861384) (lf 9371927884122838220872) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9445732885817342951584) (lf 6124949611188743929864) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 114852675792889672658288700) (lf 14094123156) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3288719405) (lf 9298086840443081441308) (lf 1126035160866701430) (lf 3288719405)) (node (lf 1695823) (lf 115457848778760) (lf 1695823) (lf 1695823)) (node (lf 9150666052579048063176) (lf 8560054936911655288840) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3408153) (lf 13557252170) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 882795696851353736) (lf 3260709) (lf 108862791794726) (lf 882795696851353736)) (node (lf 7717969973) (lf 8855337962174994251806) (lf 7717969973) (lf 7717969973)) (node (lf 8191291231262545068174) (lf 1157532865769537548) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846250187) (lf 9224281838754483224584) (lf 16846250187) (lf 16846250187))) (node (node (lf 99516339658901) (lf 3490135) (lf 882796796765044774) (lf 99516339658901)) (node (lf 138001528610971) (lf 7822230229749414133804) (lf 138001528610971) (lf 138001528610971)) (node (lf 1777753) (lf 17248878696) (lf 1777753) (lf 1777753)) (node (lf 16175177905) (lf 945849389631750156) (lf 16175177905) (lf 16175177905))) (node (node (lf 12148121765) (lf 3539325) (lf 9002920925262728740900) (lf 12148121765)) (node (lf 2105505) (lf 9371864823832450269238) (lf 2105505) (lf 2105505)) (node (lf 1826911) (lf 115461875572804) (lf 1826911) (lf 1826911)) (node (lf 136905775554793) (lf 8560172033800502018062) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 59927477723179) (lf 7527046284777389129752) (lf 9224263857341322543172) (lf 59927477723179)) (node (lf 50033081294923) (lf 7896161339924160348238) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892455) (lf 1044916486538067976) (lf 1892455) (lf 1892455)) (node (lf 14093889002893577470014) (lf 891806194640404522) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 900812294652559497) (lf 3326251) (lf 137450362978346) (lf 900812294652559497)) (node (lf 134702859460757) (lf 9150404808059149271080) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027432137) (lf 17248141326) (lf 14027432137) (lf 14027432137)) (node (lf 139104396091621) (lf 8707502790911056789516) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7969822190145161560200) (lf 3309923) (lf 1098986071553638468) (lf 7969822190145161560200)) (node (lf 12685107381) (lf 9371846803936382615596) (lf 12685107381) (lf 12685107381)) (node (lf 16711885013) (lf 141300801421386) (lf 16711885013) (lf 16711885013)) (node (lf 68727329169461) (lf 1108000966450266124) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1384489) (lf 9371648630159615164432) (lf 7453250308979743342630) (lf 1384489)) (node (lf 15369609413) (lf 9371846811632964010042) (lf 15369609413) (lf 15369609413)) (node (lf 17114587351) (lf 1157562556476244038) (lf 17114587351) (lf 17114587351)) (node (lf 68727732068411) (lf 1098993767329726478) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 130303739076749) (lf 8855392002071987912728) (lf 1044950575559278662) (lf 130303739076749)) (node (lf 59928820162635) (lf 9150666044325327929434) (lf 59928820162635) (lf 59928820162635)) (node (lf 15503777959) (lf 135249057988616) (lf 15503777959) (lf 15503777959)) (node (lf 2105593) (lf 1044943975134068806) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13758734477) (lf 3547567) (lf 14094516298) (lf 13758734477)) (node (lf 135252279746726) (lf 8855355982071061905448) (lf 135252279746726) (lf 135252279746726)) (node (lf 1531287651155091524) (lf 141298653888554) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 17114734827) (lf 10335911948) (lf 17114734827) (lf 17114734827))) (node (node (lf 121506572230805) (lf 3539313) (lf 1126034057596977268) (lf 121506572230805)) (node (lf 4228243487) (lf 9150566939844758159404) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356819) (lf 1157554857613033508) (lf 138003676356819) (lf 138003676356819)) (node (lf 69827109511283) (lf 10335928334) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 128105521160359) (lf 9150359758868735950864) (lf 8707773021182350671910) (lf 128105521160359)) (node (lf 126458200129735) (lf 9298077857433082495048) (lf 126458200129735) (lf 126458200129735)) (node (lf 1827025) (lf 1157560359734657128) (lf 1827025) (lf 1827025)) (node (lf 140204578660539) (lf 1720468) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 97318524477583) (lf 9371720694350722990108) (lf 9076861044835752968266) (lf 97318524477583)) (node (lf 121509793849485) (lf 81372988317704) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905372803303) (lf 9076536749378697986056) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178765) (lf 1062977065341255784) (lf 3178765) (lf 3178765)))) (node (node (node (lf 113260302041231) (lf 3195211) (lf 135255768875116) (lf 113260302041231)) (node (lf 12416622761) (lf 9150666016837537234984) (lf 12416622761) (lf 12416622761)) (node (lf 9003002018649834406036) (lf 11408850977) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144046262452797646) (lf 882790198755753996) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 270353) (lf 3473785) (lf 9076563786369625047076) (lf 270353)) (node (lf 1056817) (lf 8855256909476329340980) (lf 1056817) (lf 1056817)) (node (lf 6241820749) (lf 1098969579348983846) (lf 6241820749) (lf 6241820749)) (node (lf 140204444672183) (lf 1062934183985119246) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1342130966160048171) (lf 8855391997673941401616) (lf 8560181056392919564330) (lf 1342130966160048171)) (node (lf 110514274869385) (lf 9298276015816687157320) (lf 110514274869385) (lf 110514274869385)) (node (lf 194621209395302) (lf 8559919828922833928200) (lf 194621209395302) (lf 194621209395302)) (node (lf 139105067245789) (lf 135250266194038) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3288702993) (lf 9298122869240100470812) (lf 3288702993) (lf 3288702993)) (node (lf 52232104501263) (lf 1157559253780561928) (lf 52232104501263) (lf 52232104501263)) (node (lf 9150666052579047833768) (lf 7453367386077380771848) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3522841) (lf 16375824500) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 40134926016521) (lf 3211559) (lf 129753513033766) (lf 40134926016521)) (node (lf 483383) (lf 9298122870339612098590) (lf 483383) (lf 483383)) (node (lf 7583965263) (lf 115458116427788) (lf 7583965263) (lf 7583965263)) (node (lf 68727060930667) (lf 1126015364691345416) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 117110136316053) (lf 3318163) (lf 1062940781860192294) (lf 117110136316053)) (node (lf 1126004373065261210) (lf 9150395803058917769260) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973401625) (lf 16510099574) (lf 5973401625) (lf 5973401625)) (node (lf 9445818463007429755056) (lf 9002893890470824935436) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 30239724216359) (lf 3441023) (lf 1062964971787092004) (lf 30239724216359)) (node (lf 1459212463857270853) (lf 9371900852629469298742) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087583) (lf 1157552660737228868) (lf 6376087583) (lf 6376087583)) (node (lf 136904835801273) (lf 9224254820455253835790) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 59927477723173) (lf 7600959361861928157208) (lf 1062964973934575684) (lf 59927477723173)) (node (lf 1486246156383649867) (lf 9372081009808703979598) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 7986798663) (lf 1125981279830884360) (lf 7986798663) (lf 7986798663)) (node (lf 17114816759) (lf 1062942980480794666) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 42334217707533) (lf 3227955) (lf 127556503011396) (lf 42334217707533)) (node (lf 1098981675520925844) (lf 8855274917277769089064) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14027399313) (lf 882794047180668942) (lf 14027399313) (lf 14027399313)) (node (lf 139104396091565) (lf 84672328597516) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 120409073901723) (lf 3260777) (lf 1062958374046236742) (lf 120409073901723)) (node (lf 12685058221) (lf 9150503889449974857772) (lf 12685058221) (lf 12685058221)) (node (lf 16711884953) (lf 137449289236513) (lf 16711884953) (lf 16711884953)) (node (lf 13724936101522781667380) (lf 9224479999337111142412) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 57727112241161) (lf 7379454313390888255504) (lf 7305793449980110340134) (lf 57727112241161)) (node (lf 47834058006599) (lf 9371864826031473524794) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587295) (lf 1157559258209747018) (lf 17114587295) (lf 17114587295)) (node (lf 69827243696187) (lf 9224416950041839468558) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 8707709976289488486540) (lf 9298239960631389061144) (lf 1126015368852095046) (lf 8707709976289488486540)) (node (lf 59929625469003) (lf 9298276037806919712880) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129454243881) (lf 765696608175472648) (lf 62129454243881) (lf 62129454243881)) (node (lf 3252619) (lf 1126008768426885190) (lf 3252619) (lf 3252619)))) (node (node (node (lf 25840603766799) (lf 3260741) (lf 135253487173706) (lf 25840603766799)) (node (lf 3825655849) (lf 7896134297435675148328) (lf 3825655849) (lf 3825655849)) (node (lf 119311307530389) (lf 141302814638184) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175128783) (lf 107761535320076) (lf 16175128783) (lf 16175128783))) (node (node (lf 8117414157133615890572) (lf 3277173) (lf 7305658340891777351716) (lf 8117414157133615890572)) (node (lf 12819325103) (lf 9298276000423524368428) (lf 12819325103) (lf 12819325103)) (node (lf 138003676356763) (lf 1157562554194542628) (lf 138003676356763) (lf 138003676356763)) (node (lf 66528440279095) (lf 107761669537806) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 128104447385737) (lf 7600842263873569800208) (lf 1126015366704611366) (lf 128104447385737)) (node (lf 48933166964805) (lf 7896161336625625464904) (lf 48933166964805) (lf 48933166964805)) (node (lf 1810641) (lf 1126029660020228204) (lf 1810641) (lf 1810641)) (node (lf 1144052860663316666) (lf 16509993078) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 11745452199) (lf 7822320292945868685340) (lf 9224480033421971603530) (lf 11745452199)) (node (lf 130305886822541) (lf 1157515273314795528) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789388489) (lf 8560036922513145774088) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211535) (lf 1108015260638298220) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1187857) (lf 3342667) (lf 137455463252086) (lf 1187857)) (node (lf 16711622809) (lf 9372062974519473537064) (lf 16711622809) (lf 16711622809)) (node (lf 12618104422856315822150) (lf 13154656324) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 1144046262184165550) (lf 7453223273088327909388) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 1319057) (lf 3195259) (lf 945863684893736996) (lf 1319057)) (node (lf 1564849) (lf 9150485879449511854132) (lf 1564849) (lf 1564849)) (node (lf 6241755165) (lf 1157532867782803498) (lf 6241755165) (lf 6241755165)) (node (lf 1144050661371723990) (lf 8707601871202370748430) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 129204361732267) (lf 9372080975723843518480) (lf 8560199070791429079082) (lf 129204361732267)) (node (lf 119310502125705) (lf 9298086866831360507980) (lf 119310502125705) (lf 119310502125705)) (node (lf 15705358564) (lf 7231763262812585050120) (lf 15705358564) (lf 15705358564)) (node (lf 139104664527037) (lf 909817294615035940) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7583703057) (lf 9372026939125384740892) (lf 7583703057) (lf 7583703057)) (node (lf 14027448523) (lf 81373256753164) (lf 14027448523) (lf 14027448523)) (node (lf 7315742795) (lf 9002893888271801679880) (lf 7315742795) (lf 7315742795)) (node (lf 3473693) (lf 93469494558756) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 1613961) (lf 3440927) (lf 127554355527716) (lf 1613961)) (node (lf 11879686289) (lf 6641602572536254922782) (lf 11879686289) (lf 11879686289)) (node (lf 113813078204559) (lf 738678858970333196) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941739) (lf 8707754990291166740488) (lf 1941739) (lf 1941739))) (node (node (lf 79724190736521) (lf 3375445) (lf 115459728031780) (lf 79724190736521)) (node (lf 67624193450027) (lf 8855220876281263800364) (lf 67624193450027) (lf 67624193450027)) (node (lf 122609976631495) (lf 17248632906) (lf 122609976631495) (lf 122609976631495)) (node (lf 13577380161132188991568) (lf 9224110704167666089996) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 160532187643941) (lf 3342715) (lf 945864784405381156) (lf 160532187643941)) (node (lf 1548449) (lf 9372080995515052818484) (lf 1548449) (lf 1548449)) (node (lf 14832853149) (lf 1157552658992398378) (lf 14832853149) (lf 14832853149)) (node (lf 2039929) (lf 945849389765967886) (lf 2039929) (lf 2039929))) (node (node (lf 128655344107691) (lf 6420178589958019465240) (lf 1062964972189745194) (lf 128655344107691)) (node (lf 8560262142083443769540) (lf 9298140910026889052236) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443613413) (lf 738671711876317192) (lf 16443613413) (lf 16443613413)) (node (lf 9445872513900345000124) (lf 882796796362391590) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13490069641) (lf 3457321) (lf 108863060230186) (lf 13490069641)) (node (lf 4094074917) (lf 8855211866882985787432) (lf 4094074917) (lf 4094074917)) (node (lf 7583965257) (lf 1157552656979132428) (lf 7583965257) (lf 7583965257)) (node (lf 13429788193594314408012) (lf 78074720927756) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 954862087519273109) (lf 3490145) (lf 891806195043057706) (lf 954862087519273109)) (node (lf 4094124085) (lf 7527109346167288709164) (lf 4094124085) (lf 4094124085)) (node (lf 5973286937) (lf 17249026170) (lf 5973286937) (lf 5973286937)) (node (lf 974963) (lf 945866981818056716) (lf 974963) (lf 974963))) (node (node (lf 1324114369164197927) (lf 7379382255796850196496) (lf 9076861023945032040484) (lf 1324114369164197927)) (node (lf 117111747322053) (lf 9372026953419035902006) (lf 117111747322053) (lf 117111747322053)) (node (lf 6375989279) (lf 1157536168196784198) (lf 6375989279) (lf 6375989279)) (node (lf 9445854496202495295672) (lf 9224263827654508593166) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 103915460059301) (lf 8855355973274968883224) (lf 9224471022924181962820) (lf 103915460059301)) (node (lf 1053962173398221003) (lf 9372026969911710318676) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 15638257863) (lf 107761266884616) (lf 15638257863) (lf 15638257863)) (node (lf 2105473) (lf 1044942875622441028) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11611021453) (lf 3350935) (lf 111063962566726) (lf 11611021453)) (node (lf 3825655847) (lf 7600959370658021179432) (lf 3825655847) (lf 3825655847)) (node (lf 14631469267) (lf 1319060) (lf 14631469267) (lf 14631469267)) (node (lf 139104127393965) (lf 891794099475628044) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 119859250970779) (lf 3285391) (lf 129756466200684) (lf 119859250970779)) (node (lf 16980091037) (lf 9298086849239174463532) (lf 16980091037) (lf 16980091037)) (node (lf 1558312547588472923) (lf 882795697723179044) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 1135043461982748884) (lf 891794099609845774) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 97318121824421) (lf 6641602564839673528336) (lf 9224254833649393369126) (lf 97318121824421)) (node (lf 1468229559387750471) (lf 9150666026733141884986) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 761937) (lf 141302815146088) (lf 761937) (lf 761937)) (node (lf 114248065300118170422165562) (lf 1261716) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 26941189349391) (lf 7600815248872875294748) (lf 1044950575827714122) (lf 26941189349391)) (node (lf 114912724082885) (lf 141298384551969) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642281) (lf 1098962980601495560) (lf 66528037642281) (lf 66528037642281)) (node (lf 3482023) (lf 1107996568940625994) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1216014783430656015) (lf 3227975) (lf 16510500982) (lf 1216014783430656015)) (node (lf 8120639541) (lf 9298113868637915480104) (lf 8120639541) (lf 8120639541)) (node (lf 117112149942421) (lf 2105498) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114685647) (lf 129751768203276) (lf 17114685647) (lf 17114685647))) (node (node (lf 122606218076303) (lf 3252619) (lf 9224119724561060380708) (lf 122606218076303)) (node (lf 17114325175) (lf 7600977388355065577518) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029675210) (lf 1157532867514368038) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 113039213253971786519593046) (lf 129751902421006) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 8560081976655523119240) (lf 7896107262643771342864) (lf 9224434977634488516646) (lf 8560081976655523119240)) (node (lf 57730333745221) (lf 8855419050058031251528) (lf 57730333745221) (lf 57730333745221)) (node (lf 1777825) (lf 666609719791681544) (lf 1777825) (lf 1777825)) (node (lf 68727732019293) (lf 107762475499588) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 11745419407) (lf 7600977378459460927516) (lf 1126029663308562540) (lf 11745419407)) (node (lf 8707854109071898132620) (lf 1157533965012746248) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803273) (lf 7305676339897124077576) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457297) (lf 11409768490) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1351829) (lf 3178789) (lf 137449960325156) (lf 1351829)) (node (lf 16174686353) (lf 7379481342685233922078) (lf 16174686353) (lf 16174686353)) (node (lf 122609439662223) (lf 1157518572118163468) (lf 122609439662223) (lf 122609439662223)) (node (lf 2056427) (lf 8707773004689676255240) (lf 2056427) (lf 2056427))) (node (node (lf 7674638256168252850312) (lf 3539285) (lf 1107975678622351396) (lf 7674638256168252850312)) (node (lf 138001394393243) (lf 7379508371979579588652) (lf 138001394393243) (lf 138001394393243)) (node (lf 999917878962176198) (lf 15570108449) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 111225898279994892218925104) (lf 8560036924712169029644) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 125905692598437) (lf 3441021) (lf 945866983428669476) (lf 125905692598437)) (node (lf 2105529) (lf 9150485880549023481910) (lf 2105529) (lf 2105529)) (node (lf 16980353229) (lf 1157562554597195818) (lf 16980353229) (lf 16980353229)) (node (lf 113643749955258445950812216) (lf 9224137726864941989902) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 33538124898341) (lf 6420223625954293252120) (lf 9224434979833511772202) (lf 33538124898341)) (node (lf 8560262142083443769480) (lf 9298276018015710412876) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547813) (lf 891794099207192584) (lf 16443547813) (lf 16443547813)) (node (lf 69827243728991) (lf 1062940781457539110) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 110511187435657) (lf 3244331) (lf 129753781469226) (lf 110511187435657)) (node (lf 11363716799950966136868) (lf 7379517376979811090472) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027448521) (lf 1157562552583929868) (lf 14027448521) (lf 14027448521)) (node (lf 139104396091627) (lf 7453124193896525578252) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10330573028833030774792) (lf 3195235) (lf 1125993375666749482) (lf 10330573028833030774792)) (node (lf 4094009373) (lf 8855337969871575646252) (lf 4094009373) (lf 4094009373)) (node (lf 16711885015) (lf 141300398768196) (lf 16711885015) (lf 16711885015)) (node (lf 68727597867093) (lf 1044950571666964492) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 126455515512999) (lf 6198808649475800924176) (lf 9224480012531250675748) (lf 126455515512999)) (node (lf 15369576645) (lf 8855337977568157040698) (lf 15369576645) (lf 15369576645)) (node (lf 17114587355) (lf 1157554859894734918) (lf 17114587355) (lf 17114587355)) (node (lf 69827377979483) (lf 9224281842053018107918) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 130304812884139) (lf 7896134288639582126104) (lf 9002920943954426413126) (lf 130304812884139)) (node (lf 128657491869899) (lf 9298239994716249522262) (lf 128657491869899) (lf 128657491869899)) (node (lf 1892519) (lf 127552476479496) (lf 1892519) (lf 1892519)) (node (lf 1056881) (lf 1126007668915257412) (lf 1056881) (lf 1056881)))) (node (node (node (lf 112711552868493) (lf 3473729) (lf 134153707094086) (lf 112711552868493)) (node (lf 104465954168998) (lf 8855337967672552390696) (lf 104465954168998) (lf 104465954168998)) (node (lf 64327672045637) (lf 91270270844966) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298240007368015970476) (lf 1062930885316018188) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10478164998020239958028) (lf 3457393) (lf 1108013062017695848) (lf 10478164998020239958028)) (node (lf 4228341791) (lf 9298113870836938735660) (lf 4228341791) (lf 4228341791)) (node (lf 121510733439131) (lf 141301338374180) (lf 121510733439131) (lf 121510733439131)) (node (lf 1135041811574325428) (lf 1062930885450235918) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 97318121824393) (lf 7895981161854204739600) (lf 9076689888258703278118) (lf 97318121824393)) (node (lf 1035945575865450695) (lf 7600977402648716738632) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 106390194915959185433296928) (lf 141304023105658) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 140204713140411) (lf 13154549828) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 34637770711055) (lf 6641602571436743295004) (lf 9076843030437243453514) (lf 34637770711055)) (node (lf 130305886871749) (lf 141303082745889) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282196226605860044840) (lf 7453223270889304653832) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3211529) (lf 134154512662644) (lf 3211529) (lf 3211529)))) (node (node (node (lf 113811198713999) (lf 3490121) (lf 135255500439656) (lf 113811198713999)) (node (lf 12416639157) (lf 9150566937645734903848) (lf 12416639157) (lf 12416639157)) (node (lf 134704470204565) (lf 11141390374) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114652847) (lf 738675010679635980) (lf 17114652847) (lf 17114652847))) (node (node (lf 270367) (lf 3408249) (lf 8560054952304818077732) (lf 270367)) (node (lf 516153) (lf 9298239972726016966702) (lf 516153) (lf 516153)) (node (lf 6241869909) (lf 1044926383820439590) (lf 6241869909) (lf 6241869909)) (node (lf 113039213249465437307715638) (lf 738675010813853710) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1400875) (lf 8855355968876922372112) (lf 8707746001783609655338) (lf 1400875)) (node (lf 114912455614661) (lf 9150666034429723279432) (lf 114912455614661) (lf 114912455614661)) (node (lf 876647) (lf 7231754255613330292744) (lf 876647) (lf 876647)) (node (lf 114852675792889672121417788) (lf 127553684799592) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3288719401) (lf 7896161312436369653788) (lf 9224480052113669275756) (lf 3288719401)) (node (lf 44535523139599) (lf 141301338144776) (lf 44535523139599) (lf 44535523139599)) (node (lf 9150666052579048063144) (lf 8707628889501600137224) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3424537) (lf 1720474) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1122313) (lf 3309861) (lf 111061815083046) (lf 1122313)) (node (lf 483381) (lf 7600977379558972555294) (lf 483381) (lf 483381)) (node (lf 1712209) (lf 891801246301208588) (lf 1712209) (lf 1712209)) (node (lf 16846250155) (lf 1044950571398529032) (lf 16846250155) (lf 16846250155))) (node (node (lf 117108525703317) (lf 3359067) (lf 891803996019802150) (lf 117108525703317)) (node (lf 138001260044443) (lf 7896017206044386557996) (lf 138001260044443) (lf 138001260044443)) (node (lf 5973401685) (lf 15839010924) (lf 5973401685) (lf 5973401685)) (node (lf 16175145169) (lf 7305793435686459179020) (lf 16175145169) (lf 16175145169))) (node (node (lf 125906229502117) (lf 3359103) (lf 9076707901557701165092) (lf 125906229502117)) (node (lf 9445588753034933305504) (lf 7896134305132256542774) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087639) (lf 115461875310660) (lf 6376087639) (lf 6376087639)) (node (lf 136905775456473) (lf 8707745986390446866446) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 59926403964941) (lf 7895981166252251250712) (lf 8707773037675025088580) (lf 59926403964941)) (node (lf 58829174317131) (lf 8855392031758801862734) (lf 58829174317131) (lf 58829174317131)) (node (lf 7986815079) (lf 1062930885047582728) (lf 7986815079) (lf 7986815079)) (node (lf 115457138711704186634616894) (lf 909820593149919274) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1155085) (lf 3391789) (lf 108864805060676) (lf 1155085)) (node (lf 134702322458773) (lf 9371765736944066543656) (lf 134702322458773) (lf 134702322458773)) (node (lf 16174948557) (lf 88521021964302) (lf 16174948557) (lf 16174948557)) (node (lf 132507057823949) (lf 9002650696090946486284) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 102815008792731) (lf 3342691) (lf 1107993270808395844) (lf 102815008792731)) (node (lf 12685107373) (lf 7600977387255553949740) (lf 12685107373) (lf 12685107373)) (node (lf 14564368537) (lf 17248698522) (lf 14564368537) (lf 14564368537)) (node (lf 13724936103172250681428) (lf 1126015364959780876) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 31338833174565) (lf 6198817656675055681552) (lf 8560054953404329705510) (lf 31338833174565)) (node (lf 15369674949) (lf 8043699252721969889338) (lf 15369674949) (lf 15369674949)) (node (lf 14967038111) (lf 141301338685514) (lf 14967038111) (lf 14967038111)) (node (lf 68727732002875) (lf 1108000966584483854) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 6936768500368374268044) (lf 9298113859841822457880) (lf 1062964974068793414) (lf 6936768500368374268044)) (node (lf 51132458688581) (lf 9298239996915272777818) (lf 51132458688581) (lf 51132458688581)) (node (lf 1908841) (lf 137448081276936) (lf 1908841) (lf 1908841)) (node (lf 2105585) (lf 1062958373643583558) (lf 2105585) (lf 2105585)))) (node (node (node (lf 112711552966797) (lf 3178821) (lf 127556905664586) (lf 112711552966797)) (node (lf 1107989974287311014) (lf 9298077839840896450600) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12544308438262711230532) (lf 141300398719044) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16175161551) (lf 90169349013516) (lf 16175161551) (lf 16175161551))) (node (node (lf 121506572230797) (lf 3178869) (lf 1126035157108605046) (lf 121506572230797)) (node (lf 8523341871) (lf 9150666019036560490540) (lf 8523341871) (lf 8523341871)) (node (lf 122610245066907) (lf 1157559255659610148) (lf 122610245066907) (lf 122610245066907)) (node (lf 69827109511271) (lf 90169483231246) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 128104447402121) (lf 9297933711458680799248) (lf 1044950573411794982) (lf 128104447402121)) (node (lf 126458200178887) (lf 9371864833728054919240) (lf 126458200178887) (lf 126458200178887)) (node (lf 2105567) (lf 1157562558757945448) (lf 2105567) (lf 2105567)) (node (lf 138004481663163) (lf 15570468968) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 11879702695) (lf 7600842270470639566876) (lf 9224434997425697816650) (lf 11879702695)) (node (lf 130305886871693) (lf 141297177395208) (lf 130305886871693) (lf 130305886871693)) (node (lf 136904835915945) (lf 7231871349203642138632) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244301) (lf 1108013061615042664) (lf 3244301) (lf 3244301)))) (node (node (node (lf 113261375783055) (lf 3244363) (lf 137454792163436) (lf 113261375783055)) (node (lf 12416622745) (lf 9298239969427482083368) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834291348) (lf 11409825834) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1144046262452797614) (lf 1062934183850901516) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 1319071) (lf 3506553) (lf 9224137738959569895460) (lf 1319071)) (node (lf 96718788214909369626001440) (lf 9297978767246163886132) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369941) (lf 1157559255793827878) (lf 8389369941) (lf 8389369941)) (node (lf 136905775308983) (lf 6272631653468280750094) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1342130966965354539) (lf 9298122862643030704144) (lf 8707755008982864412714) (lf 1342130966965354539)) (node (lf 128107132035271) (lf 9372062992111659581512) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892581) (lf 666610819303325704) (lf 1892581) (lf 1892581)) (node (lf 139105067245757) (lf 137449289449594) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 7583703085) (lf 8855419025868775440412) (lf 7583703085) (lf 7583703085)) (node (lf 12322848423588720623686) (lf 1157560353292206088) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 9150666052578913616040) (lf 945863683014688776) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3375389) (lf 16510042230) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 40134926082057) (lf 3227943) (lf 134151559610406) (lf 40134926082057)) (node (lf 942135) (lf 9298239963929923944478) (lf 942135) (lf 942135)) (node (lf 5436465169) (lf 115459526590476) (lf 5436465169) (lf 5436465169)) (node (lf 68727060930637) (lf 9224416946743304585224) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12147990677) (lf 3375457) (lf 1098969578879221798) (lf 12147990677)) (node (lf 9224227824150619963546) (lf 9297969755648862617644) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973385289) (lf 17248993398) (lf 5973385289) (lf 5973385289)) (node (lf 7986913395) (lf 9224254819355742208012) (lf 7986913395) (lf 7986913395))) (node (node (lf 56628003282983) (lf 3473791) (lf 1098993768806121508) (lf 56628003282983)) (node (lf 1459212463857270853) (lf 9371909859828724056118) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376054863) (lf 1157554859760517188) (lf 6376054863) (lf 6376054863)) (node (lf 9445854497302812360920) (lf 945864782928986126) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 59926403915789) (lf 7822320290746845429784) (lf 1098993770953605188) (lf 59926403915789)) (node (lf 1486246157188956235) (lf 8855401042256591503444) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 7986798631) (lf 10335879176) (lf 7986798631) (lf 7986798631)) (node (lf 140204578889919) (lf 1125993375264096298) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 42334217805837) (lf 3277107) (lf 129755526299716) (lf 42334217805837)) (node (lf 1098979476296204436) (lf 9150422822457658785832) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16174948497) (lf 1157552657113350158) (lf 16174948497) (lf 16174948497)) (node (lf 132507057627309) (lf 738671712144752652) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 102265185861787) (lf 3309929) (lf 1098987171065266246) (lf 102265185861787)) (node (lf 12685058205) (lf 9298077842039919706156) (lf 12685058205) (lf 12685058205)) (node (lf 9150562459341049888920) (lf 137449289293946) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 139104933028053) (lf 9933275150) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 26940786647049) (lf 7600815242275805528080) (lf 945863685027954726) (lf 26940786647049)) (node (lf 56630151028807) (lf 8855392020763685584954) (lf 56630151028807) (lf 56630151028807)) (node (lf 778333) (lf 1157560357721391178) (lf 778333) (lf 778333)) (node (lf 69827243630651) (lf 9076861011850404134926) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 8707709974640019669132) (lf 9372026936926361485336) (lf 9076843028238220197958) (lf 8707709974640019669132)) (node (lf 59928551710733) (lf 9372063014101892137072) (lf 59928551710733) (lf 59928551710733)) (node (lf 66527500755017) (lf 882790198487318536) (lf 66527500755017) (lf 66527500755017)) (node (lf 3318163) (lf 115462278119498) (lf 3318163) (lf 3318163)))) (node (node (node (lf 43432789811215) (lf 3293509) (lf 137452510462026) (lf 43432789811215)) (node (lf 3825655833) (lf 8855364989270316662824) (lf 3825655833) (lf 3825655833)) (node (lf 121510330785989) (lf 141303083073644) (lf 121510330785989) (lf 121510330785989)) (node (lf 16175128751) (lf 108861046964236) (lf 16175128751) (lf 16175128751))) (node (node (lf 1288081174635479071) (lf 3309941) (lf 7453232293481722200100) (lf 1288081174635479071)) (node (lf 12819325087) (lf 9372080991117006307372) (lf 12819325087) (lf 12819325087)) (node (lf 138003407855819) (lf 765703206922960934) (lf 138003407855819) (lf 138003407855819)) (node (lf 66528440148023) (lf 108861181181966) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 128104984289417) (lf 7527082309176361648144) (lf 9003056034351061729318) (lf 128104984289417)) (node (lf 57729259987013) (lf 8855392028460266979400) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105565) (lf 1157562559026380908) (lf 2105565) (lf 2105565)) (node (lf 1135045110511911098) (lf 16778428538) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 12819226795) (lf 7896107269240841109532) (lf 1062977069502005352) (lf 12819226795)) (node (lf 130306960629901) (lf 1157516372826439688) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789388457) (lf 8707610875103090622472) (lf 132506789388457) (lf 132506789388457)) (node (lf 3244303) (lf 1126029659147812972) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9346855575561) (lf 3457357) (lf 747687708432056356) (lf 9346855575561)) (node (lf 9150418326558640242840) (lf 9372080988917983051816) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1540295950055702615) (lf 13288874054) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 1144042963649282222) (lf 945846091096817676) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 1351717) (lf 3219847) (lf 8560172045895129923620) (lf 1351717)) (node (lf 1564833) (lf 9298077846437966217268) (lf 1564833) (lf 1564833)) (node (lf 8389369885) (lf 1157533967294447658) (lf 8389369885) (lf 8389369885)) (node (lf 1144050661371723958) (lf 7231871352502177021966) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 129205167038635) (lf 7822122132363240767512) (lf 8707773023381373927466) (lf 129205167038635)) (node (lf 128106595147913) (lf 9371900864724097204300) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 7453124191697502322696) (lf 15906709733) (lf 15906709733)) (node (lf 139104664395965) (lf 115459727982628) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 11879702701) (lf 9372080982320913285148) (lf 11879702701) (lf 11879702701)) (node (lf 14027448519) (lf 141297177427980) (lf 14027448519) (lf 14027448519)) (node (lf 7315742763) (lf 9224254817156718952456) (lf 7315742763) (lf 7315742763)) (node (lf 3490077) (lf 107763145932836) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p39733 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x109c21580af16222584017899a963f1e9c3d987b116561ed459493050bb228dc1359313261e2c743db8b2703f6181c324861b0ad215942a4849b094a1a3c58f8b11119a0c9c3e2857d104a0d340a2801707114c5e3d887b7164e07ec3da8b2904d61ecc30386490c964c1430d87a70ad20c5418988f111ea1f143e388cd104e1a3c0a2842b002e258498ac04f01214c4e35784a109ee1c4c229888911dd4c3e2ec87b70f66181c32483b10c96062c98287b10f6a2ca45958b1d261e317423484671aa634743589311a60e0c92987c7b50f6e4c362d185eea6171ee44078108a60f218497fd25d021117663db87b30c0e19241d8864b03164c143da81350bb21b1c364857d08961194112810b0b46040a958d277024949ce40b8819913a217a2ecc7b10bb21edc3d986070c960c3c97f92b08207334c68e8103103249cc19252ff8f621ed459487b70f664c1459586b124c2354a2ecc60725fe17642be52ff8f62181c3db87b30c96192497f93050f6a2ca4595830f1aa61ac4958d2b115f14bfe3da87b30ad21594363857d064e176497f53058f621edc59387b51652171458885c7146e16dc30385690aca0c4c1879305260e05ac1c793098b6a15f2983c7b10f6a2ca43db8b270b8e28dc2e2802d16214c163d887b7164e1ed459485c51622171c51b85b70ad215942c49303805a0e42980c7cb0fe94bfe1c387b50f660c4c187857d0d9216d497ec10b02c94bee11b86c8a5f311bc36352f786424bd62ba885725e723ec456467d9a1230a40c88cd48cf719f42bd867aa5e3159418a830f01614bbe3db87b5170a187c5da52ed8f6e1ecc3038648a5d716ac33a52e98b5a0d5a973c7b50f6216ac37e5235877648d2512c5c714494b962b48565001a00041c852e38042206c3e6c8fb0f99499e3d987b10eb2138c63348239046499c1a352e18f6e1ecc3068648a5bf1edc3d885770af219d296ec7b10a7215b296dc5e90e4d4b66279851725854b5e102810b02c54b5624d87ad04c20b4c36f82f70e224b1442652c3a586033a965c5570f624b2a968c7a909de1d042a792d10f2d4b4e2a7929325a3245c44f4845908a08ba967c0f905720b6c18b498780c2017c4c352cd83fe06f234ec7b708761a72608cc11182a0c5a4ccc7b70d3926264c4805d1331212e42582f6a40715d4901817495c310bc966856c94230e8c1f34a0f9422018402f8a0e9423284402e8ae09093212417b52cd86e21052965c4150c2219da964c49b25854b1e3e588aaa58b1f1447852c38a9e1fe448688a08193214406452c181f2144402b80da9113243444448a78f92229c2a7488191522202424c849122f246448b52bf921a211295ec4b90e494aee6648cc7062d4ae63048650a56f081415e810b036d336e66d8cdd062d4ad607d92a50aca0c5a959c6170af94ac608582bd04754abe2d4857ca55b15fc2be4ce1857a081418b4c518c1215f2428c7ff05ee1f244284c4f989e314418b4cdf8a1e1e2a62accdf19c20c5a629cc5318aa0c5a955c39d246348c40bb52a98b1215f2953c0fb097602ca952c0fb01654a8e2ff9112a49f15d49278122a54347ec43a529f8b5a15f294ec6130fbf16ac2be406980d2207c47387dea53716442be52998c320eba94bc79d0b561c1294ac60f0af91e6e3d485250f354a4e3d4879aa52324343fc528f8f5e1a34427c2f7119e23444274ae995d221ca946c467088d4a2e48688caa513239c48052878a9e225c48c889ea50b163c2be489192322242441c8c91232220a941c82b118723ec4615281a4620e7a931c82b15d31ee4461862c950f1ecc5438ae8947b0c4c1848013001a070251cc7b70f6a28fc51c85c514794846931834490d3227443447bd8f7a484293fc1c302f149f60e58178a4f7048c93cc10724ef48fc40d47c18f8220d293ac835064249ce3e08860a4e30e84937d23102f149b69138344a4d71f04411526990460d24933c7c110d51f7647f87dca4bf0fc492f52658b421edc3da85ed0bde0d6409a83450246498e434889d104149862d185ec964b1edc3da85c90b962c9292fc5fd15132a242ba487791ce21da92ec7c1103149363db87b32499496e0849259a47e20aa929c7b70f66494a92bc1350b9d495601e8c28a4a706ac32552518aea493e40e88ff115d49361e78648a49704ec083524986be0d12923c7b50f622bde187830115eb093c37f4af38f6e1ecc5798af50c3e2bda922c5770f6e1ed42b485650b4e0e242fb52438aca157c007801308ed20ee8fd883aa4831194363523f91f6203a3eac8fb0fa948f62fe923ba4560e7a900d20110ed48e63da87b308d21b1a41fc8c7107d2a2645a887b07412a1e3db87b315122a1a91bc3b9246b0e7c919d21f064148c6419887b913a21ea917ccc902763472916c3b9073d48ae43d85750f7e22d2914c349244f484c43a52258772488e1cf9221864a487e439921d91f6215a90dc7b50f62122c37e4087810e01da544c7b70f66188c3128aee950f2a2430f8a86a4330ee419252178aea0d2490ac8af242723fc4325211905e05da907c575240605e2906c8e7105d482e3de9209916215d2903c48f0df948162ba9203905e480647388b0a3ff049c8fec82d23f723fc40e51f98f6e1ec40ee867696071edc3da85cb0b922c0a8fbc42703f6172434651f586260c3c8f9c12902c9) (ReplayFast.packedGroup 6 0x1ecc59585650abe0c541878aa30c4235643588af9013a11dc00380b4820701543d887b7164e1ed459486891622171425284270f662cac3d38565062a0c3c35581030b021b243f18aa303ee1884158868f119623343e187c5121623c43b8871309fe09b44ec899b014602c23f1c1030b021ed43d987b70d1217b436485a90bee1aac02a854d0f620c4c187830925ae042c00b81c10096266c368c09d25e1012e01b87b10f6e2c9c3da8b290d122c442e284a5084e1e9c136871311e21f1406680f30fca2764025896103fa0212066c0370f621edc59387b516521a2458885c5094a1ecc59587a7240a033430f8961009e2c52081c6ab00aa112c3d887b7164e1ed4594868916221714252854d0f662cac2b4855f1aa2188430f8aa3162a1b441f58037009e015c4b089d9019a09ac1338a3715f2042c08146d180aa11bc3d887b7164e1ed459486891622171462e40558f621edc59387b516521a2458885c50a9a1ecc5958b1d0d5e01540088a3d18c22a8c3f186211aa101563d987b116561ed45948b1d0d5e1edc5938689162215342b4855f0da22c541f5930f0fc601546ac530f8abe15a42a687b10f662cac3db8b270d122c443688b1507d61ed459485c51aa20156310805515451b4630f831b1a3d1a262a687b10f6a2ca43db8b270f662cac2b485650d12005c3688b150c3e4c3c58e86af1ab24c6c98b8390a6371ed43d9858d0d8d4c3e3d887b7164e1ecc59586d1162a187c34480170a9a15a418a8313261e4c6c0488c2912c200ec05089d8a6370024987c7b10f6e2c9c3d98b2b0da22c5430f854d18bd1b4634480170a9a1edc3da85690aca157c368930f064e0fac1c892450bde16040048476a61f1ec43db8b270da228dc34480170f662cac2b2830f261e1884551931512c2006498d530f8f661ec459587b516522c7435787b7164e1b4451b85c70a9a35446ac87e38b024c72368c689002e15a42b286d10b6e0cac1c846d18da215343f18d590ad2157c6a885e5263a0c9c98783eaa63b1ed43d986c6a61f153436888278012317a3f1c54d0f621ed459487b3165615a42b2855f0d561abc58e832708ee00241f546d18a9a1ec43db8b270f662cac2b4855f0c422a8c195805507d503363d987b116560acc27f80f50f6a2ca43d38713019a23ba344c54d0f621ed459487b7164e1ecc59585690aca0c4c18786890b6e171c51b87e317e60e440b686210c3e16445518b1502160c9c57c86d10d622fd23f1c7b10f6e2c9c3da8b290d12171c0168a368d1315343d887b7164e1ecc59585690abe1a24310861f15462c5498e8827261e0fac01b804f00ae25844ec80f503fa13fc15993050fc603363e187f901994c763d887b516521594187826d263a4c6e952899a904f1ec43da8b29163a1ecc59586af104e2fc45fa93178b021b1a413c7b10f6a2ca458e84a10f662cac35787a70e2623d43e3882711e21f143f287b7164e1a2430f8b150c422a8c2a685690abe0c4c1849317260a0fac0e08329070603fc6a981450da2042c51b5305806e013c4b080f526091a262a687b10f6a2ca43db8b270f662cac3d38bf3262e1a2446687c511e24c7498d8b1d0d5e1284389531b8f621ed4594854d17e64c746a8837f07061edc59393170d1223343e288251a3e34bc1ac844b2636126c254899b006628dc0a193258b424c8e1a3932186464c7e90e8862a63b09ac1368a370066266a98dc54d17e635441c187b10f6e2c9c98b8689119a1f1447887ef179e1ed459487b316561e9c2b2855f0e261aac358847715f202b404e899a8d131ec43db8b270f4e1a2298bc1fb03fa28dc0188960a627159418792a4a61f15343d887b7164e1ecc5958327162a187c5f983831aa14c1621580848a9b1ec43da8b290f662cac1878309260a15342c5857f0b0e354c358823b15f1153630387b10f6a2ca43db87b30aca157c324854d261e128425284a9163a2c444cd832708e211cc04e86c8a61f1ecc3d887b516522cac98793130d5e1ac458e8af9013a028c4cd89d901e613fc15993170f861fe406553178f621ed4594826d01e61fb40555313a60a186c3d887b516521edc59387b316561e9c2b4831506264c4c4ec80f109fe0acc902877105e209ac136890b122628dc4cd87c30f92232c3ff868f019e109c2158037162225840198090a6274c3c3db87b30c0e192432593050c361ec43da8b29164e1e9c989871311de23c447b87c30f8a1f2448588cd0fe64c5c4cd80f3015e005c98a8961263307f4215868ea62f1ecc3d88b2b0f4e025c04a8b1d15f213dc1568770a62709b4133899b012a2be2987c54d0f6e1ecc30386490c961ec42af831506124c3c98989d900ae0372989d3050c361ec43da8b290f6e2c9c3d98b2b0f4e159418a830f09fe0acc3b8920512160bc4135826d0f8628dc4cd88cb016a1a3c019842716214c3e3d887b516521ecc59585650abe1aac35784751639481615984ff0e261dc44778b1f921a242a2ecd20502ed15363d887b51652176451b826b0f6e1ecc30386490c964c1459587a70aca0c541879313163a4c3c98b8b1f0e261ac457c854d26324c544b080191336027405a53158ad20c541899314a6331edc3da8bd717e2119c92285ee8a9b1ec43db8b2703f61ed4594826b260a186c3d38017028a209441387c50f8e23343f8868f0a9a)) (q (ReplayFast.packedGroup 6 0x4004809d17e62f1405a862113562b04254826d008e1c4c4b988f903fa10ac04287cb0fd505f60da87b10f662e4c3db8b8d133600240be8973008e2b043108c5e82fb1ed43d88b91062a0c3c00b85651336002405a89ab04da12a4079800d006e20dc189811710ca29640b185a90b6e06d43d98b930f6e2e340fe842b00362d5c2f281a1158201444f482b302fa2c0411786b118c105f618481b50626045c0dc88370b6e1ec43da8b910f4e0c3c12186ab0e2615f4478817d02fe1f145758b3d109a0b3417b41a18f4e18840d0868f1a3e233419087c510be23c43df8713102e1ac4083499b802e0c3c18981170f62219452c8163036a1ecc5c987b7171a15a42af8315061207040488ac112e6188433e8c29007201fc4f48c4101b6076c0c080b700e5219600b8117036a1ec43d98b930f6e2e342b48565062a0c4c187830910ca07040488ac112e6188400c8cd5185226ac0808039016a2c0404f89e890cb1ed43d88b9104d604d400b88370b6e045c3d98b930f6e2e343d38565062a0c3c1848009001a02d492289ab0bde12a400c858112e6090c023804516022b044f486b10c42481241bc837022e06d44328309062600240e0496180322fc241bc7b50f622e443db8b8d106e045c0da886506120c4c0e0830f121700040b64865822e06d43d887b517221ecc5c987b7171a0c4c1878ac10c4235442e285c716ae2964016816c822f002c08b4857a42a15d241bca590b8e3172117c7b50f661b220d0c1f70c420ac40d0868f251620da08bc0ff036a1ed43d88b910f662e4c3db8b8d0ad21594189830f0612045c2db85c50b8e2d5c52c861d12e6215c07a8865037a042c58082ad1216099c00b8033135612a4057822f257e1fb2485c38f02d616d4467c61323f121963d887b517221edc5c681170b8a2d5c2e38a590c3a25cc0da87b31726157c18a830915821884614803913d2003c06e48578f621ed45c887b7171a045c2e38a590f662e4c35888568c3b15a418a83130062024208bc1170b0a1ed43db930d0f62187442bc11116011eee2c287b70f6a16a40a685ee8c3b045c2c281b50f6a1ec45c887b317260894358861d0f731b246ac461d8f6a1ecc11281170b0a1b2408b87b50f622e443d98b930d620c240da83130f6e2e343108ac1037a233c30e85850f7617bc3dc814d0aea1a9c9238d608f770c3c18085a90b4a33dc6b082510492012a3dcc8af0f76219440e88ad0f72215c3da87b117221ecc5c986b117a20ab408b85850f6e2e342b48315062617bc2f6813502ba05341ac809119ee25cc091812503fa0c8496a8d21068e0dcc69848cf985616143db87b50f6215a418a83130b2a17bc0ae809117ea25cc03f8c430c26078433b4117836a1ed43d88b910f662e4c3db8b8d1aa2188456088cf0b1e045c6a986b11601233e18481b506261ec43db8b8d0f662e4c6a88621158206f44678d530eca355c30b87b30f621d6c14b8cb8919f1ecc3da86c9046e3172422c57524020e72414c32124e604123f1c58725d902763da87b117221ecc5c9830f06121aac35886af16022dfc12180a3013a27a44d580f109fe0acc06784a904da02bc368c7f9121a1fb2344c57f25d9194e3e388ce836b1ecc3db864f0c361ed43d88b9117261e9c2b28315061e0c240da8051001227a43298001016a1a244d58b01095209b490286ab0016090a329c7b50f622e443db8b8d0b6e17149728b568c9f194c2bc864e8d131ed43d88b9104ce1ecc5c986b10c361e9c2b28315061e06d4028800913d202d490284a9135506d630d87b50f622e443d98b930f6e2e343d385650abe0c541878309036a001408a810d001e2c0452c80b501ba1ac413385c7135627a42549204836b186c3da87b117221ecc5c987b7171a15a42b28313061206dc970857f0b0e16240da8b010d62354c2e285c716ae4c0c52c41b58f6a1ec45c887b317261edc5c687a70ad215941878309048602640528003013e26ac5bf839113d212a413686af036a2d5a2fbc3130612045400081c08beb17dc2bb85f48a9b1ed43d885ab0dfd0db65f38be506be2fc20dac5c5240905160da864a8207023c000808c819b004c003816c812f0c4c187805582ca00140b5404b8f621edc59386891622109c3da8b290b8a1ecc595804b154618843d381f70d1e23343e287ef012e266c13680f3094a02aa025c7b1020601543db8b270f6a2ca43448b110b8a15343d98b2b061e0c2402586b115f2033458a861f1aa205140528242828b1edc3da8117021617da066c7b10f6a2ca404b899b04da03cc3448b11094a1edc59380cd028a013c4b081fd260a1f943e287ef0159051606687b10f6a2ca43d98b2b00961ac457c8097133609b43db8b270d122c442e284a5084e15342b4855f06260c241f581c1063203fc085836d146e21c40fd81450f9620a2025c7b10f6a2ca404b899b04da040c3db8b270d122c442e284a5084e15343d98b2b0f4e15a42af8d590e26187c47a8b150f8e21b4066836d00960c641f540cd8f62025c4cd86891622005c00d931512c1025e02a87b10f6e2c9c3da8b290d122c442e284a50a9a1ecc59587a706260c243f186d125e2027404b8af913b20ab41338713019a23bc0e087c301fe2112368c0550f621ed459487b316561ac43688af88fc7040c02a87b10f6e2c9c3da8b290a9a) (q (ReplayFast.packedGroup 6 0xd6e1ad87b30f6211bc3ff8b07061e0c2404b814b04710d6e3d987b10f6a2f0c3558a4304da12a43d3871311e223cc466899b1a3a024c2b485650abe29fc0fd8001013e309c1c38d2d16f20d6c347861b07860fac5c94a438f661ec423783150aca0c3c05889c0933718cc2378c5a8fff1fac3da87b315811fae2c785810fd6163423787b30f620c542af830914861ffc06e8adf172626ac01f89fe8fd71ecc3d887b51786024c189830f25ca2dfc0008b79138205b43f5446f88de32b44cd85770af2002453c499b80062d5c3d987b10ad215944cd838f16f200441b6499b96ae1ecc3da92f913351c065958701069932b63d987b1001211bc902809f0136000c4e09315195a25f2902c00914864c72656c0110006266c4ec4be78b022f062d2857c96e722a4469868c93d3024c3d987b10ad21594189830f02da0e3c53f89e916f12d5e004809e8f8b064c669409f8f6a1ecc04f87c508de1ffc2c692f893571edc3d9920501391f1604f87c50ffe1ed42c687b306661b1a3e2c7b70f66027432787c518bd1ffe2b4855f07c60fac30589be8c6716345f3434d9356327a04fc3130612290c04f8b73036d027e5218c670ad2157c189830916ae11bc007809f000600440e083e30c660d323fcc8a90ffd0d365e0929909c232b43fc834d0af932b62b4856506a30d5c1a885a707212f062ab83150602101c1d180eb01812efe3db87b5177d2d5e5218b7316ad2efe2d385ee96e704541174b5794862b6e1878309160929e62b4855f137e15f42c683ea94870c4c184858f0b0e07024fec1c30cf51f2e3e5880c93ab32b41448cc0937f1edc3d985870c95028e3db87b3013a193c3e280a292f71edc3d985870c1a192a4acc5c704d6213c347493581261ed43d88b4d0b8e290a41bc58d0af91f0e3db87b1017316b433a40a38f620c4c1848c29037a028c49a803f12b1028e01d803d13a9024e3db87b10abe0c5418488370f8627f406e8003014620dc05c8093185502e641b87b10f6e1f0c4fe83090abe0c5406e809f8f6a1ecc04f80a10d95024e04987b10f6e15a41898315106e02444bd80a30abe0c243e189fd01b603742b28bf500fe310c98989bf00362dcc00883e307d60e243058407075e02e403a40938f621edc2b48313062a20dc048897b0146157c18487c313fa03742b2830f08de2fd40498a7900322d5a049c309106e157c18a87b10f6e1f0c4fe80dd08de028c56d809316e5028e18488370abe0c543d887b70f8627f406e87b317821ed45df86af0d62028a049c7b10f6e15a41898315106e02444bd855f06121f0c4fe80dd17ea006c04989be95b71ec43db856906260c5441b809112f62b6c184855f0f8627f406e8565248200440078391036e179497052418abe20dc18483150f621edc3e189fd01ba0c4c00781c095b7027441b87b70f661ec456d864f0f8a4952902c64f0f8a30a2900ccb5077e3012368c0f10da1310625080f104da1b4605786d101951fe62b285570922123c2d883528f8731043e187f90f621edc3d98bc1056613fc8fcc0f1019531063d887b701e21ed45df87ed188226fc254826d015531069788313061e0c24180800325692c460798b1097cf1ed43d9924097a323cc3f74bc58ad20c54189806f011d2c1611c822e906f2dfc3db87b10f662f043da8bbf06260c3c184800b0012000411c8b050d623184117858125ca05b441b4b29965234c25d3c84d05ed2e462c185ec971b1edc3d88569259619ea446c7ef11e61f92051cba701462c123e4c7c911192dfe189830f06120c0400092b496af4a944df4b3d91521fca594cbf506c234824f4c5c913d12c9e3db87b10b5e079c33b4b1d8566033a432c2670e250db6432836d1a220d8c68e4aa38f6e1ed409a85c70bea354a401c7b50f66200a51bc7b70f6228dc2e28aa2946f1edc3d88a3716e525862e38960962b1f8c44f47e78fde23cc45147c78f8e1f9a44dc7cb1135200e2c386c68fc72464401446f88de000c3f14b11815e1b4406748e391fe238a580c2450ddd2be62c786c890cb0db41b48864933715942b483890f6e1ed43d985810bea4bec3df47e395f21f8a3e2c7b70f661ec43e2899b17812be62c087b50f661b2405286c695d70c4c18481c10f8a25ca560c2250d91296693983228fc702743f1931314b12a8e2e58a7894b30c4c1878a59001e05b252cc5690aca0e443da87b30f6220dc52c861f17862de44e087eb94fe17143f54a598ad215941c887b50f62354468f8bf306d228dc5bb4a539a460ee469f4a378b8e294a4f4c01d17e127663d987b10f6a2f0c3db8bc10ad215941c88b790b8a006c5f849ab8f6a1ecc3d88bc30dbe2eca4cdc62315bd25ce3d987b10f6e2f042b4831506260c2404881c112fa2b7c01e8623185123e63db87b306260c24327858725c206da3e2c7b70f621f12432c3611a5920de3db87b50bea1ec45df89bf14f22dcc2e587eb803e2fc23e2c61f0c4a2b6a3dfc7b70f6a15a42b28313061e058c1c485a90bd911be237931a836b05f419041a1864a05f69398106822f1edc3da85a902ae17ba04ec837022e06d43d887b317261edc5c687b50abe0c54189830902fa02740e08ac10c4230a45f9800301ba27a401c8973004a009c2fa409d82fa20dc2db8117036a1ed43d88b910f662e4c3db8b8d0f4e159418a830f006e) (ReplayFast.packedGroup 6 0xe1c521c007071d288667982491ab51cf63a0873900511cd639e8735005127a61d8839e93b31ecc04e8b3b0e5e2cda4e8c3b9195d270630292aa93572a9c4e8803b1291266e352920892fb30340cb8cf291370e4c44d497386be0c824b0d28102f123c655387411571226e9008cba90e330bc1df8d5e90df2e1c5c18621157121b62ba921506891fd62d781e8815f03c413480ae86d702bc1b588710fe92196362857c901b028416180dc871b081c046438b8716158c1c647ff886a140c2b6468d8f5e1a323f7c0fb01d51fae0f9868a81bb03e406e47e782f64b323b7c2b30edd1f962568533085e15b23e1c6070cfd0aa618d84210789038e2a78b1501c5032e07882a901951c4e06f84c711362032380c49d01550d3607a803b09fa033a196c0f1055e00e406740b388d2111a01ec26d0952153c3f380aa805300f4001803d065a00a4630800512c100f63d887b30ad20c4c18a8701012225f407a87b51786159418780b3138209b4254803d11e61fbc1a68b79003602ba1a6c7b10f660c5418785650166270401e88f30fde15a41898701012225f43da8bc3095209b407a834d14fe0064057434d8f621ecc2b48313062a1c04048897d065a0c3c2b280b3138227641c485a7069a1ed45e187a7095209b42db803d11e623c438886d30e261f0c3f28313061e0c040b181db04a604ca3f2c0290f661ec43da8bc30222490c3f5403d8f621ecc2b48313062a1c04048897d065a27642db8093085607f407a834d00b61e9c2af87e5119a020c98c80190c3629fc1f58b93007a043457547c38f861c06196800b00121c023e1c32d00521ecc3d8831306121f0c0028003036e258456f8cd71856064468547c3865a1ecc3d887b51786024c3db83150ad215941898309012225f43e18b93007a06f40db87ff0b160e443248b790c16171469c8d1d0776309a01ec7b10f662e4c56f803d13551ffe34487c38ad20cb41a6855f07c60fac30587ff080e1f0a3ffc7b10f6615a41898315012225f419687b50f6e15941c4897316f2162c930836c865b00a43d987b10f6a2f0c18a85690aca0c4c1878309000e003400980110122090c05a897d160e27046308bd70d66006c5d5832d16f11fce0ed81888fd31edc3da85a706e62e421a6c34d1869108e0db83e30c9d0d363f483150aca0c3c432842306fe02cc3d987b113821ec43d9856906260c543f4886508460dfc047897d0aae0c3c18080eb1442017402f8af1173a0d2c4cd834d17b62cac00c8257025229fa380c02912c23182211c9e9160a21944f487e90f661ec43da8bc301260c542ab8313061e0c0421185c714fe05b4018897d01d6288402e805f15e22e748fa834b0e01108e43287b30f620c542b2830f0846270400180b288471ecc3d887b5178612a43ff801708461fca3ffc9e90f661ec43da8bc301260c542b48313061e023c0b687fe8fe71ecc3d887b5178609b45e680930f4e2fc40578a4316e61fca432cc3101261ecc3d887b517862de42e2886517e2000c62e486581261ecc3d88b79084e1ed45e184a50fd20cec2e2836b10de22a447b89e900521edc3d3830f0612169c2f6858310da090c4b08865160d21b63da87e90b4e1ecc3d8835501262de42138bc3094a0cec2e2836b10da23443f8886f1152234c47b8029062a15942ab830f060203ac51080ef1886122c0018bf501662fdc4e0870b015d310e3d987b10f6a2f0c04987a70aca155c24886d30e220bc43464c318f661ec45bc83150ad21594189830f002e023c4be801b016627025abcc43187e1c246224b298c1a162c92949e9801e1ecc3d883150ad20c4c4f4897d000a023a4f4c00513d12c462d8921a93d3002c59447e996221ec43d9856906260c543f4808f12fa2d5c008800f12e715942b483890f6e1ed43d987b10abe27a42fa87bf0afe0fac4b98b9296af2c443d887b30ad20c4c18a87e9011e25f4594cbff17ae01fc6184b1180121fa4588487190aa21c2588c0290f661ec42b48565001a002c1c4896116522de2582c0290f661ec4187830918c2090c6268229160d27fe27c8b108847005c3d987b10f6a2f0c04983150ad20c4c2a485470856108c4be8b93011a00c4017804f009a00dc53f89c115be27fc1358a79855e2c42521c0930f661ec40fd81fd14fe00c44be496180521ecc3d887b5178615942af830f0612090c23b87eb960e1acc5d547e980063122237c41503d219ea1adc8d311521fa204fc1fd08560202014c09f002e0d6c2db87eb08de1aac3d987b10f6a2f0c04987b70f4e0c542af8309000208bc06e89ff01e225845bc85f5084e12940148025138225f413681fd0e2623c447987e5119a021498c80390c3617dc56f49618f661ec4184846f0abe0c5400080dd13fe03c4002801706b616dc35587b51786024c3d383130056009c4e0897d04da12a40fe842b0e2623c447987e5119a021498c80390c36070456f409f92c215a42b2809f07120cb498d409f861e11bc3f58309013e002c582499b8f6a1ec42d286fc92c31ecc3d887b5061e15941ad87eb0f6e155c18085ed0b4a169c2d482511656124c1a647ff92fa258453f435b8f621ecc3ff8b0708de1ed45e18093062a15a42b28313061e266c1ad80b5072227045bc85c517e2007c53f811102d90d6e3d887b30f6a2f0c049835b0b8a171c5bc802d14fd)))) (q (q (ReplayFast.packedGroup 6 0x4cea9a1c2250d993bbe777898721094d062d78133025e0914377878d0cfe19dc99ec43126794cfe1f686ef0f1a19fa620cc4106a54cf61068998960305dc0ba828103862c028efc39d23be18aa580c5af131204cc3c68b0091631ba42e7878d11614cee0a08104a67309140995337825e04d4082533583260efc994881302114cce906923f25e14cc609a812ea65f079c097532d87724c0c99483ed10b64cae1a9835906414ca62ca920d10ee22ec993c175073a18ac0e191dea63b0b143c55317826604c40e18135262d4c6e1ac931987da0d4a98bc175262b496408247758eea1d7a418c6790cea070c3c681750dd623a44185313902e20cc978530f87724c16919839ca607064c1dc92f907394bee42d88bb0c594be62ca887310fa48fc979c7c125e304140ba92db826a070c09752d98e124b5e57888e30dd94b4630785ad25094996453892099c31d8c340862698e7065c1df862c98830fb41ce4b9387e20d1c913839c963b03440624b15877e0e724ffc78d0dcd262630785ad259619fc2608b14930f0fc41a449598d16246632988a486d7129c1b5471381de1c4a486c1fb12b123fe07892c2819303c406448fb81e24b62479c2d125a100f6079803c91cf128c4ff48dd89f2310246bc9871311234604b9264918f310c63948a99886341244ec5a1172502be25180ae8fd71ebc3f5470181e61c02154c4f505511dbe3d5876e912b03c458e48558f6a4b6a13ac27519c11c463d687108e1b1eb438640cf81e2033a3cbc7a90f2d1e663d487988f271ea43c947958f521e52387c7ad0e1d021607a8084810303d404046878f5e1a1a347c7af0d1d02ae07980aa815b03cc056476d8f561db23b8c7ab0ee11dae3d5876a8d171ebc345480190aa2002423c8a91129202e454880a9087211c42147db908e1f6a3e9c8470fa51f6644e87d88fa322743e8488591a2221243fc8d110fd224e4798892911723cc4454899921a226244bc919112d231646388dc9177239c46247d791ce1f5a45cc8ff11751f3e47f87ce916b23ec46b48ab91f622e22bac8b50ae9153e455854e914b22942a748a39146153a450c8a10a9d227e44f854e961f1edc04b87b10ce9037e07780de81c303bc070408381ea020a406c615161d1fbe29b87ee80a3014440652c18b42049a95ec7b525790e3607e838c8fcf0adc3f3409f81ea027a065c4f301952e3604b8b8c99bf1ecc66f409181fa0242045c0fd0115023e07e808e81b303e406c408d81fa023206dc0f901b503ae07b80ea81d303dc074524d8c0a0e7a8fbc7af23ed02d607d80b4816303ec0584cff8c1649323c5c7b30f151c9e3da87268e4b1ed439247238f6a1c8a390c7b50e411c7e3da871e8f4b1ec43d247898f661e223c3c7b30f0d1e163d987848f071ecc3c148cf85864b02426cc4319fd20962d788ce85ef16b433c834f0d020d642e6414382860bdc42688f310494b1e3b1875ea3bf1a041f6867890a70bdc2a792c710a522b60c99254903b167c12488ad103a477a457c2f710aa214a456c8af11594b562d6841106ad4b2e307876091631a0433b48ad8b3e446c417c193101f15d445888ad11ce23ec417880f257f05dc95ac21702114aae09d8124a2ff180430185fb22fd22be124859f103b15d445788ff103a049409d9004a3db1a9c35491eca5170ee419047bf88960c8a08bc7bb012e1edc3da85ef022e1efa940c7b30f621d62939c34524c3484c4085255979a0412929c8ad0ae9491e1d780bd00f5485e91583a10982485c22452458c1a06c40c3521788f2485a921c02500e5490691383a0a47b15942ab848ea4374c841a25215a63e0c82908c5c91471482e14b92058f661ec43ad4c43812e233c6219201812e491a587c7b30f622c3a656c0970f6a1ec42b28557240d327e1af831c9887319c2b487b1012e1edc30986750aae19dc0f084150aca155c6218c8c960f025c3da87b10dfe1bf41228479160d1f8642387e080d301a40934b078b422c1a639ccff1a0e0d7c67e43158f6a1ecc5ba872f16d1040e18a85690626040a630c2970eb5316e2e38a50989b1c243764c49827a049258cc4e1075d2c5e58b86d9163131163d987b109be1d62621c49310bd23a646388e89207231c4814b0f89ca1d62537c7b5161e28e2536c7b514da293653785c5149930c60c98176981b0ee491e40978b5e025a5edc04703812f5e0848bcd8aea4bcc40740978b5a025a539c7b50f62024c5dd85c714e52d0e3db87b301262edc3988b4297571d6c5cec29718cd2e4e908812696f347ec42c4b73a5ea0c92592c7491203482c48040978b56025a536c7b70f6a2d9c5da85cb14d92c3e2e38b30812f168c180830f04a2025c53f8a33145e32524fec3ed13f928ce5198c72961b28dc3db87b5154e1cc451c8b470b962cba553c7b70f6a1ecc5534a7d90d20d2251bc7b50f62024c51b8a7d0b922dda42fc4e1089120d644e835f10be0c8239fc8350e92211c48347378e6e1cfc01448b3916615d2517c7b70f6a28bc5928b0d0b8e2c3a519c249193d28be3db87b5146628d42e28a2e967749440924b378e621cbc9384a7d8f6a1ec451b8a7c9657062c3254b1587da0e82583d269024d2c166b08d4d0c66348a45bc8b70ae92bc6457857495d711e41a44adf8f6e1ed43d986250c462a9e5de8a770b962dc253fc5690aca) (q (ReplayFast.packedGroup 6 0x41427782ad0d6a4dca377c833241a206443d920906420e742ca931a85070fc492f86ef069107163ba880f038a48fc92985950b3a167c9be913c838b1dd44078ae105064de40e246ef88f236020e2c59f24121f5c43b88bb032648340bb8175059a071499381cb03860a0457888e327163a3426084e307420fb499f8dbe85071dd44078ae10b6e064c9bc8ce3227a183c2ce920915e2483443b88bb11c605dc0ba936305020b341da93af08924b2c3af84790f1a1d8c37386ef0c5209840f98283251d4ebe2719094a753183c9d2c5a30af92b866779253247e2b82677c59d0b3e4522570cae10b3e20ba570c19322921674904920d257d203e4078cef15c14c9e0c983bf008601046398105073a18ac07882b3083e04ec09b928e9dff12b42494cef8326167c904920d02ea072c0e19253247e22ec43b860f26ca33bc77f84c109c60e841f69327267f3bcc0438e74a64f064c9c58dbe9dff167c904920d032605dc1408af111c63a36965878d0892167c23c8e8c99df4e2c0088007001a359a5c8c4cd09aa15b2570c1930eea2074904920d02ea070c0bb828124a648fc57888e30aea21a445d8877101e183c9b1936515c2450489e8e89268a375c5c884c1072a4b2c3af878d0ec618a422484790dce17141a04b91a41221dc1d0925f07da021c77f4ae18c1e207490488bb241a21dc9b2819324a648fc0068007020a3a3c0a08d6c903b16742cb914a901f186c407881d227d203e30d881d1afa494c91f800727491dd62d68ae1101e1dd43078b9119de4834904859f26da404a677c19302ee05d414081c319de167c9048af110ee238c4c4878d1d1b09243774cef8502121c241860f1d1a0d4c1ff936d19ca339c6774e8d890e120c307834b06ee0dcc5878ce519df4ecc2b64b91972220cc906887b2412167c89f837306a60fb41ce800d077e3a325c8c60f032605dc0ba8281038633bc9048af124a621dc45d88e3247e2624993878d077e1b9c383933f27164ea41a984110cc22e449d353a986e60dfc6fb533fa67e44fa677c19302ee183c2cf913f001a3a3410b93348eeb2b84407860f0eea0d4c58784ad27524834904859f0b2e35f49d88cef090e0dbc9d753a995c2203c3ba8353095a183c58781930c3605dc0ba8281038619e433f869d08761e84188856d27524ece266875f0a16111a9d4c61b1afa494c91f881d227e0dd49d2d157268a376a3bac3ed0eea20cc906887b24120e749d883bf27651dd620883ff0a660fb4307819302ee05d414081c32752120c9d293b124122bc443b88e313121e3437786e7049245043848774a763167c2cb9140a74b064c0bb828102ea4ec41ce83a1077e13043b0875f0f1a1d8c9d9920915e2494c45d88e3247e18a437381050b8e00349d253b38b3e165c0068e8ea76321dc904859f0b2e33bc67893af8ada4eb626693ab88be111a9d4c19302ea186c9d38d7d241221dc1ce83bf103a4cfe0068e8c9afb167c2cb915695c316b40c9835706aa0fb42178ae1270235f2570c35506ae203c1c9933f07da482443b83a10982064c906817502ee0a04929923f15e2238c965878d0dce1124208828115c21c2479881cb22ad203e0c98479101e169c9c0835706aa0fb42178d7d86f60dfc6be8833241a21ec90483a10b3e1304224913e9afb05dc0ba82810c1e103420893a71afa3394673856d099a110c285875e9afb167c0e592531afa451691f938a8eeb45146728ce70ada13343ba53a7a27e072c78952b588ca111278cc3a11b031304224480f83260e4c23c933f101d33d60bb9253247e4ad2570c3ed074213040e181930726183c4c4840d08221ec4570938b039633d478c83751b0133d641b875f274e3c4a570d3a919ea456c8a2844308be2b829d4c8370ebe44fc9d3c86508854e9671981cb1d1d4cfe2ca859f0b2e0d5c1aa915719e233bc8a0840d08222b84266845f08854ce60aa812e94fb15d41f88a7c83af4ce499f41518b520bf418581d702a2094c09653a38c1e20da9cdc19327354e862d481d702a204ba465c19325f20e741f69317048a1ca43079329102604140848135025e070c0ba882b118618ac316868103f6107415688310d1a1ac4465539f80123d3a9cec5810af94e6e9049253241a48fc0ba81c30b524cda9ccc7230bdd4cce904933324a506563158627032a1db29cbc32100821f6c4305395859a48fc90e88c302120414190862b054e098c0f78427251d4e4e3e08174a72309b4429538f86de0d4a9c6c5a706e60d4a9c5c13902094e062d39380a6c7064c9b153898cfe12b43d08490a70f13041d0533fa426238c99f8348a70b4b1448e53838396049a442c88511494e061b98354a6ff215c1a3537d8c1e4db29bdc3b910894de63079370a6ef4bd49455375895e1c8a9b9d1f711971db458f88caa6e3168c9b6536f845204229b6c5830af94dae1dc83212652216a90fd21f07394da606a8014a6cf48240e5920d02e94d960cb83bf26c74b1c260839ea6c3072c0ba5265a4ca1e629afc363068d4b1e0bb862d05024b1a9aec39d07da4d6e1a9835925154d6638486baa4530fc4914839ca6af04cc09780e526ab09c41294295851e0a529a9c60f0ec21d7c3d18777062d4d461f68844852b0a5418b534f88564a3a9a6c6b50c594d2e2d781d7028e04ba9a4c3bf268f01fc02053458326) (ReplayFast.packedGroup 6 0x183c9ce861b0da60ef41da860f088212ac24985510f4217763b0875905761e2a1dac4490b3a064c2d7860f0afa160c97c83b4877b16740c992f90b5e183c2be8583088e0ed626084e3073e0ee4858413f81da06549cd86d301da050c0ca85af0c1e4e742be8193027e0d4c1aa8483262e2c041da81550252177c33b87a304a50ed62d7812f065f19942fa413f828603b40c985af032a183c2be939d25f21b4c5e38ae1045a232c9d083590bca0cbc0978131038609140ba882b247e230c0ca837b028603b42d7860f0afa160c09f8be2845b130422083a107da4ba209fc193020a04fc08480ed0b5e050c307857d032a17741bd939d0b0616dc30d816f089211e4243834b161e20c4820822d0d6218b43148c73077a0ed434688d30ff2033c4e9850d0a1627b41ca89f893a715b418380f903721e2c4e94be397ca2f8c5c884491b1a121c231856c978f16bc1bf815706a60d540978131090619942fa8b0184e61c8a570c1930b5e4be457085af03264c5c465860f0afa0dec2f2812f03ca183c223844506962c3c5c8830d04a52b861a983ed131323941d048cb87fe0ddc1a9419581da16bc0c99333032a03b42d781430c1e064c2ce85971312464c97c83b926520e7c42d8325089613bc2228479119526262cb859d032a00447da48e58982111a0cac0ed0b5e050c0c9819524122bc4906887711c62c0423c92e915c20d520cac0ed0b5e050c307857d0c36165c0ca859311ca0d64197903c92330fb41ff834b07420e4426084b3088523960c992f90b5e0d4c1aa83ed07fe103424193030742347468d84c10ada11862308446865f064c9b541958b5e183c2be819325f2054e197835307da0e842608337088d050e07681430b5e054c87e8195241215d49bd920d10ee22ec40c83ed1d1a39fc9ad910707e23bec0f380871ba20b361b0928a84b30d7c945419582a643f430785af0b2e446c9ce911f032a065c12c8e7e855b16bc09785eb0cf109660048f7e832b167488383b90b5e4ca442d88e526ba0ee42d7887310fa230c3e0862d0c5605d434081c30cee04cc3c6824525160c941ac86af06aa11e437541538c1e16bc41b81532412483443b88bb1231054e2d786d30b3a165c883911b27020dcc2c1835307da003473f8197077e0e7443988c30c561a042f885ed02aa4dd20a1c19304b2054c0ca81430b3a0b34929414383261ca40a182ad2075050e2db860f023626240c98d2b1a5246441dc936b2652204c42d8109020a0c940a186b524c5262630785af03264cb481d482f90560b3691f936e832b054c12c81930e5206542ce82ad24122bc48cd920d1172238c0ba81c3131106560a982590c1e064c394882f0b2e0b34156919082a7096430785af03261ca40a981950b3a2f1a0cac60f0b5e064c3948195178f0ab49ce919e832b16dc30785af0326046c3948bc71a5634a48dc91910b020ee4981932925f24dac409885b073e0d6420d8109020a0c9428c8135028613bc24f88a70be220ac4898681118606525e3c60f0b5e064c9ce932d233d054e2d7819302a61674999415384b2183c2d781930e5220bc2cb82ad24122bc492991911a2a34648cf920d10ee238c91f817702ea2c049a28281038611e46fb812f25d2054c0a783ed270e4d4a417c5af032646d48cd932d0559096641782589313167430788b18e1216bc0978133026a0914458482f8b3a20ba166c5af0326165c384920915e2483443b88e302ee05d414081c3178e262212cc60f0b5e064c9b682591882130416691b50b2e1c249048af1241a21dc45c81750742070c1f686790d02495c09742cd8982183c0c982cd0b2e1c249048af1241a21dc45c88e302ea0e8458081c307da11e417b4c418b5e183c9b682590326310416647bd8f7a204a620c60f0b5e165c384920915e24834471817702ea0a040e18761178f04cc3c682450dd10b362d78193266616bc307936d04524cd40068eae84b3183c2d78837032646e48f0859724122bc4929920d10ee238c91f8b01268a11e470d837506a9095612c82fb04a903b607682cd0b3e482443b8bc707720e7c260859f0aea206462051f78386049a076c0ed20093c661a386df0ba5246648c8e8d8c1e4d926c0c3b919db48242ba8877103233ae1cf8ce989823102671c479068d3106223844b06492f1e16680ed178e3ffa389c51d0e252f1e2cf920910ee483445d860f26ca003472b4ae187da0d2c78c4919801a39fa166c0ed1ff50a9e9bd857507da2064995426389c6111a0e2c463088d03b63948193038a0ee4156859d0b3e165c0768ceb19d2183c994936b1026216c0848105064a127c0a18833105621ec461839d073e18ac20d851909de24648fb4143893e098c1dc819302ee05d415382cd272a07bc4398143073a0e7c1b2851909de214a076c72903260ee407688171026206443d920d11760c84192839d073e05d4315841b0a3213bc0f9868d1192203e44b84c681db1ca40c982ad0772042408280ed106620ac40c887b11860c84192839f0c5a18ac24f84ef0d6a47dc22987c911a503b6407819302ea05dc2ca83b90c1e4dac1ac835306aa0fb41ff8483073a21cc4619395258e03b45e38b90901f064c0ba81770b2a0ee4676860f272a4dac439877586b23102156c3b9241215d492988771176206491f839f0c5a18ac19083250212))) (q (ReplayFast.packedGroup 6 0xee49048575241a21dc45d88191d1a0c846ba83611d452f1e5e38e9a99df03b4002800f00160d943078cef1a8a4824906887711763a347264d45877216746a286ef1f6935160ba81971c9933be74d8df9032e0efc0ba8cef106648343ec9209054e4ec403f81e71e29350e2cb87090ec21d7c3c687630dce1adc695c4791a53112c2214d1b88f233ae271844885070d9407682830b2e48242ba920d10ee22ec746800b001e00146754d159a2a0ee4385832106be35c268ac5971ade3a5c09e83631e320492675c8191c8a33463858d6692333a243858d6c85070a0c2cf80ed2412483443b88bb1d1a002c0078e4c859b0ee467542838386071c1b2860f01da334468a9209241a21dc45d8e8d05060b342d7812f022615f2166c575103245048a58e8f26f60fc41f682cd1e010a0e57888e30aea206490488bb10ee186c2d682832282457c1dc937b07da19fc33c92e913fe1e34340847906b2189c37386af06390a0e2d6812f2682052c141847912320d52141c679050627fa68ac0ed0c1e16542be81c30b2a003c089812f1f1933be41588c3106621ec8ef4cd18c1e4b4494285950b5e45048a5937b07e248242ba83ed1e02483443b88bb10324d9474782cd810e0b346ee4c23857a07fc18b49ff8b5a0d4a0e3c9ff06ca03b40e392090aea483443b88bb10323a3400580051d5e35cc3858e98838f071c076859d0b2e46d48cd83b900161bbc757819702e9307e6118c1f062d331e38485d298d71c2435c4c41886e26625f2c18b24052f1e0cb920295c30efc1dc8e88855b168c15641c7838e27fe2d1860f01da16142be4831877240ea17bc5a91061096677983611af5071e17b81c7038603b41b292090aea483443b88bb10323a3430789ff178e2b840e58be507da0964620928b00163a625f2d37b20752b865e38ae115e2238c45c857510d2186c2d79341025e04d40a58be526f637dc1b18344978f466c5e3937b07e23cc24ffcaf1117215d440c81c3236a3a848c8937b07da27fc2d7812f0cf204d40a586811c060da42e84c4186be0d8c74c80871bed2f1e2ba881923363abc5e3937b07da021a603d287098d2f961f6833d0cf22f8e34085d0978f466c1668e1684b33cc412c8f1295c315d440c913f04b2455a4ffd14903963c7c043870b1c0527e60c5817693db16bc2be484987e20e7217bc84905ed22c62188352909303b42d382ac9063053409742f7838e0bda375c8490f310bde0e180ed0da6183c2d692d115e222e447188310236072c00986eb274e3cc479a937b0e120fb417b867f08f227fa418c0ed25a22bc447188b90aea206490488bb0b5a183c30d88b110620ee49bd83ed06a60d5c33c867f06b211e4340878d063a1b9c9a086270d5e456a458c0ed0b5a183c94d4831a27e466c458919e8e170da494546eb8c1e10441a9938906ad0d9600980ec8507083434e41c7838603b42ca859d0b2e071c141812f029a46d2141ccef038f165c2ca81c301da186c0e38831025e051c0a68f310c1e104437541c78b2e16540e180ed0c36071c0e68283106204bc09981470292052c0a68245233635146a38d431c2e183c96883b923c20d941ce83ed0dd70d4c34e867886cb0ee430785970b2a186c43a887311c64874461928b24320d641b2835306aa0ffc23c89990cee1e343d186eb062e1abc38582a5251e189a418c0ed1afa1654156c58525290a9e0cb8040850703b42c8822d8b2a4a520ebc197268d06569c9887c82a7169c1a9414387720a9a09fd319074103b60a980ed0286183c09f8195045a15d4578886910320ab44f684c1088e1124225847910620a0c90c85af1df2079c0eb49ed8b5e183c2be857510d2482443b839f07420ee41f690f905063be44e9c1e7025e177c33c42ad8aea2064156844b24323ffa418d21921f10ab63078af111c615d4434920910ee186c2238445098211e41cf93410772079c87c82831df108b62ce9000832b054c07685af0286183c09f936d032a4824906887711763a341168467001a38fa116c0ed0b5e050c307813f02a64db40ca8af111c615d430d8447088a138c23c934103ce21a477741958b3a165c884415381da050c09f8195241215d443b881902a608b42d788cb055a112c90c89f8855b111c4e984c1245908b630d80ed0b5e050c307857d02a6164c0ca8af111c6482443b920d027e0ab4362822d0ebe1124140847902f2070c9a042ada41221dc22384c109c60e7c1dc908282a703b42d781430c1e15f40ca920910ee054a0cac0ed0b5e050c307813f0c3620c49ce88cb13da112c4fc83b9064a1bbc42d8877045a0e7422483ed09062c3c1a982ad038605e4140875f0a160654183878a93f316bc465860f26da331c6648f7b08c611740ca49ed8da603b40a188310b5e183c9ce8bc711964e849b6813f0c360e4c22384450982133424183e113a60ee41cf86ef10e64874461832106b20d4c208808f13da062c0cb89f901f2016460349f998d60ef24f6c60f027e05dc31682810ec61d6c63492dc93a7331c66483bc9063165c07685af0286183c2be813f0c3620c487f859313a611a47c049d3877233446698447077a13041ff839f06a621cc1ac921d251520c61da83370b2e334466983bd888e11142418b90876b0ffc9c74195972215b42438448827f050c07685af032a064c09f93330b5e) (q (ReplayFast.packedGroup 6 0x108a599ceef0e6e3164004800f084527a62cb9208901b200c2db87371de634f46b086010d4a165c4068b351a1622dc904925324ba21dc90e8b3317ea34842c489e925c12fd63db87b306420ec45fa93290c9d2cce3068d7d0f6e1ecc2608b3302f6352c327864b076216242238cff1a413bce04b8b6d8b0e39d2599c73d0f661ec45994b6b8c1a15f2596c7b30f622cb45b6873116d52cd666b8b291a152cce59a872f1665200e4018eef8b12025c73ac6070af92cae3038b2a995f1a945824c958b2e1664699480d8c0615d445b887b0f8232ba401c7371886203464a86a50b2e200c6808cfd1a1618042c387b50f66495436348038c061cdc6be81c324a615d445b921d10f61f046578d131a7a447c3db87b30c9e200c1d88cff88960c72657c6031afa070c3db87b302ea05e40c5873d13d2193a64acc430e6e35f40e18d3f1a6634343008599190227e439a873324e1320604b87b70f623202406cc430e6e025c3db87b10d42203469f8d331a1a18042cc89f919030fb4744480d8d4235f40e187b50f661ec42cb870916ea2ddc3968731116e1f040bc8c430e6e025c189830f06120c043038c531d1e002421147378c164d4c6218eef19fe20346408c950e6e2c3a64ac8c70c063dea39bc60b26a6310c1848301101a0a6c64085650ad233fc77783870f661ec464a8737166a1cb45994c9587da182c9a98c43190215bc4068caf1a6a0d14431923f243a4c5473a860b0f6e1ecc32786490316162c9b78cdc99033204901860b1cea4d4c7778cff195e3bcc62185650ad20e1c7bd8c950d46494c90e93270e1235942ba88691a6a338e04b87b50f62338c37e532786120c0414d87b5166227546a784e1262a0eb2901c60b1cea4d4c622932724052036184830110194c9e34f8cad1a99480e3058c4526a63bbc6408c95188635f40e187b30f621d6c140920f1a093bce6ab8c451a8d325664a8d2d1aae16746228cad1aa9325662183090602166469a880da40a203414c4c81a6a63bbc7798c950b32320278ccc43109a16646834ef39cea1a8467f93531dde182c6be81c30f6e1ecc78c858b0c92192c1d8818b1de53c6673a86a1195e33fc9a98eef1afa070c3db87b32406193c1d883d7264e494c90e83211e263c640c88ef2a64f231c97b52039cea1a843948cff26a63bbc62186ab1afa0c4c18481b71df20fb4901884d118e456a901c18b0386480a657ccff26a63bbc6218e750c1635f40e187b70f66344467e8d1d0b324c9c327818b075a32bc9a08d250d42480a657cc4319fa180c6578d24a64f4c9c67f8cc926a63bbc6218cfd1cea182c6be81c307620f5c60a819126b64cfc692535b9a3a310c67e8d110b321a843018ef2a6a7182c98c46e78e121b9a9a0ccff0c164cfe9408caf89ca32ba99ac5650abe000c23b8444a65b4c1c19053278c16025c7475319812e1edc3d884050ce939d673a84051cea0fb467f9319264e34846218eef1a62342c6a9835f0b32180c436c6a910d94cae4348344a653062c082473f8e7e05e298cd319264f182c98dc587012e15f298cc60b1ac631146a5531587620c82981cd7d0f6e1ecc3d8864f02f61d6a626c69f18994b2e30681b103094a6e6b1869f25354b1e353929b9aca2c446a75287a62a05da90ac105102e48544095109a21205d2936c87b073d498e58884e6a213062c884410d8f6e1ecc2b485650abe0f8c211810d0c9d495e58f88a0808b02fc0228072a4ab112c916d2f5064527e62ba887b116e1f043db87b3108a0e841d8873d13f2193a90ac87b241a0e848efc73d02ed0336189830f019946e614b8188977f33ec1248d64821b04340028bbf0721331e2cb8cc6a3274ac4082519195e222e42e9515fa4da0e728adcd0f1a161a84436511f831605d2884c3b10c9d441e329891e8297052c09750ff8e561cbc54450fd8c124a1287ccd391a4e0d7c68950b182f20a043ad4f7f8b1619227bdcd351a4a0d7c6ab473b8e564822399c7330e7600a2211c7b70f6615a42af83130612108a78cc313061e0c241808cd325760d7c6654f1386260c3c1848301184e30641af8c109df70d7c4144ef98c160f5c1d54ef3988648242ba920d103205d467e88c706413bbe67f860b1886025c3db87b50f6615a42b28313061215fc2f6864b0c9217bc1c483d702ba06da750c19124a933fe2c48cfe9d3b0d7c74b4e9ba63e0d1274bd21506893a3e2c5857c97e316644364bdf9d1e2fc409d8bde9d1f04e40a08cf09afb025c3db87b10c0e19da5facd5302822fd474680ff1afa101469e4d7d9afa00046154e8d812e1edc3d88e898c0e19d273ac60b161d386e30583aa977f15fc5df4d7d8f6e1ecc1d8864f06260c2401b83bb036e34842c492e094330274397839e80e30b2416c8a1900e203aa6bdc0f5114a228c3e38bd101060bc40564d758a0213aa6b8c4b309560d3a6a2c8bb2411350e1ac85f09a2b1c1c3764cef90ee0e72648cc9519220c5a668c7db10f9212e58f884a91cb112c4724bc7832e2466377817686cb11e4141c44b0889071e076860f038e16149d241c78c1e071c07683650506002c0028bc70b2e48242ba8af124a6483443b88bb10d220648fd88b911c622d40bc8e8d19a216b42d78d1512313346002800f00164a1466882811d3a350c2718e74978f03b4002800b06ca33bc2ca85ad178e) (ReplayFast.packedGroup 6 0x1cdc0b786890b1616242118caf1efe0f7474683ed032a35f40e1860719fe05bc19486050096025c3db87b50f661ec42cb85bf0b76170c0498a75177a04a459b86ff1ac91a263038e8d07da35f40e187b70f664bb4344864a99ff18143d987b119fd3dfe1ee86051afa3a3430383ed0386025c3d987b10afa161c3548cff25353dee937839c9de716245b54c618f661ec43958c612535353609d812296572cac4224cff8eb21d6c260828124e129ee67e836917c1231e1ac87b50f662a9c2e485c514f50f76195804b18860f742bc858906da000459a468983160ec40a243dd98860cac0258d7d03861edc3d983130612181c74692ed0c960fb41d8818b028a231c1ee8013036d0cae0258359012e1edc3da857f0bd9012e04b87b70f6a1ecc3448589009617b4303832b0c9133e630687371a720e741cd860109824a046ab404b80961a24597c01118b91a260258689165e181c59a8caf80123172595c69f14e23552344cd7d0386025c3db87b50f6615a42b2857f0bde17b409a8689022e0e240ae86071d1a4bb432583ed0762062c5958829198623446654b2b822e34444688ce68d131a241d88b2f06521eec2bf87b7012e1ed42f781350e6e1ecc59585f90c96062c6578c81105218146664caf9a26181467e4b2b8d120ec43da87b7012e15fc2f78d7d165e0ca409487bb0f6632bc67e8cc916564c5a657c7b50f6e025c2bf85ef06521eec09a87b3165635f40e18c8124ea05d2640c82919892cbe39b87b70f6615a42af860d165e15fc640864a965f25ec0258b2f1aa525ee30687370f6e1ecc2b4855f0b0e25ec640c64903620f8a597c04b1a3a2fd4190921d17ca2cbc6aa8bbf0d3e494a5fac7371a721edc3d983b10776193c0d88c2697cb1cdc69c860d0c02355c47cd26711f12efe6aa859f104a33c2597c04b188629c65888d4694df2ca4189830f146b20940b2404b809628d404b87b10f6a1bfc1878301104a093a51dcc431622157c2ab84e7241613a251ac04b0c0e28d49028d7d14761534653880d0252480251dc04b0c0e28d490285b70e6e35f404b87b50f661ec42b485650abe155c2738b111d1e1bfc8fa857d0b122cd41c38009000228dc51d8a6f1a1e33145f0873102822942537c28918c528ee3db8a6f165d28d63d987b106120c0414d82990eb2138c6464a2d8abe155c22084e6937f4bd418e41458c0a0512460c18b1afa070c594882519ba33ec09d810506eb49dc0914251a4d623020cacd7d03861edc3d98605116e21143e091088097012c0ca82511de6358a128c04b032a35942cb8a3b1afa070c3db87b30d3e09446878605241248340ba818b0c9e0ec4640884484a3012c0ca8b2919ba359438485b70f6a0c4c1878301104a33ec5df816504a204ec51a4195947616dc3da8313061e0c245388be51a9a165c0ca8d4b0e1226fc6828c43165223e4667823b04522bf41ba8bef02da050451649bf8c1235f40e187b30f621814904920d216106563048d7d03861edc3d987b10b0e26fc324875b0eb2062c0bd83b109823414926860503292f96304926694e31824353931b0d463582520c5870af928ee39b804b1a82182449ad2671a6d23e630487370ad2157c2ab930325020f8c274810d852e4912025c04b021a180c2c488f9063227e46be81c30f6e1ecc3038be50c9523e639b8d7d0386025c3db87b30f62165c303867525da34fc32583ed0762062c0a2c19507390436025810d0289203651d8934821b16dc0b7810c865335f404b87b70f620c4c18081e90c0e104433a410d8aca15a41c3873725ca0432025c1450e5216dc39b85690aca157c2ab880d188618345948329248a29041c883e3005a012c47c8a3b09ce4cd41a58b0e8097025c1878301009529062c4832b25c124d649a873d14e50ca630687371afa1edc3d985690aca157c0bd864f0c960ca41c8800107c5012e129804b026228ca51dc7b70f6a1ecc51d873d0e5e2d245a585c7148128ee3d98b43168a171c538873114752d163da87b317721cc45a249f98d4232ba406c803028a343440689f91a152cc63da87b117761cf45a649f98d4a161c97683b10f62181c04b87b70cea0fb439b8d010c022112406c6a50e6e34043008d7d012e1edc3d885690aae1c2440686070cea0fb44fc81e7082a0d2c39b8d010c0248244598877118a0e84260872f0d6e34a468249f987da0c4c18081e9082215d4995884c901b1c246be80970f6e1ec41898301116615d457888e910d222e437485d3048a04d4303867507da20340f48411068a2132406c097026105163038eef101a1a8439b8d7d0f6e1ed43d987b1028a200c4fc8d131a7e34043848b7516ee1cc43968b310aea05ec40c93150c9d27e60a288031dde203435085b70c0227e467e8d2316521c2457888b90ba620949178ce693f305144018eef06260c3c184830113f22cd40048c5293f3180440686a10d5635f43db87b50f661ec41878309165227e43848b7516ee15d43988819166205ec327823b07622bf435a831c93f31edc3d9857510320c841d883bb0c9e06c461648038b2e166c686882519f10516777880d0d42200c04b87b70f6605bc301835307da2ccc4fc85971a462cd40a28cd90b7a48540c5864f07624c122dec7b70f6a17042de8b6e828b1edc3d9858b02892cd639b87b70f6615a42af83e31efe))))) (q (q (q (ReplayFast.packedGroup 6 0xfc39787670ed2172c15787650b6e025c3da87b305de0ee487c8d3d0d8e28b41aa42ef8126025c3db87b50f661ec46898d21077e1b1c0678a2d0dfa27cc36c8a52855f16dc3db8a6d13ee033406783c3077e344a05bc367007e1d9c25287a70842229c2e58765027e024c397872906b216dc3db85650abe155c05b82af09ce29b40668a530db212445d642af807e0d9c312813f01261cbc3db855f055e02ec5698051088d0abe2e58367007e1d9409f80930e5e1cc439483590b6e1edc3da87b314722d0c0668a530db22d0451686c7167e0c6c69040b791ee248404986d30e1e0bbc949403f86ce17ec09f80930e520d642db87b70f6a1ecc3d3855f0aae2a9c5de84a50b7e0e6c2738bb70e661cf428d8cb724a62d2446186270c52108427880cd09f61b4c01f89fb016e16ec50f403f81e20abc01f92c28b771e9c07782d925a513ee3db87b30aae024c3da8bbd0aca294c36c8491175d0e6e04b857d0c261ecc3db813f0e520c24180839b05362d221cdc7b30f6e04fc04b857d0e5216dc1b38359154e1ed45de85bf073617ec2ab83010e6a1cf49298bb71186189c31483b1031613ec1aa8353145a104433586c701d6040c5438b57143e01744bc44fb86b22a9c2db84fa87371ecc3db85fb0e522c441cd8b490e6a494c461862709f7033487c836d077e0004789439b9622310c184830105350d9e09f87b70f660d9c1cd8bb70e7a2d24394830906021ee414d439b8f661ed43db813f06ce2ef41ac8aa701261ca4025839b1ab61c2436c8d59175e28b4363439b8abe155c27385b700961a221b3c04b1a7604fc04987290e5e0d9c0ca87b91a110d9e02587b70f6a157c2ab85990b2e16fc6978d5b24c62ed20cac72b0e6218043db87b121fe22dc1f687c1110104fe354819506b216ec1cd87b9009629bc6848bcf0c02109c04b87a70aea21ec53a84fb118207dc34588d314f634bc56a8d1f06ce229c261813e95ab012c009800d0cf929ee025835f06c6347c0038bf294eb1804538c57510f622dc3e089fc94df17142dd86210eca187c5378a750e621cbc538872906120c0414d872900961ed42b4855f0aae2ce45a283e10c66139a53ac729009615a42af855706120c0404e83e114e218cc14d84e7166129c64608d0a94df1ca43da87b106120c0439a872b05362d3251fc61326a22c3a47cc04b0d4a231e6a48b111ab51ee604b8a34873706542e285bb0b6e012c3da87b30ad2157c463839b0f72188c47c4a358c2615f24fec6010f6e1ec41ce924d07da1cf4440d27f0cf51ee646385b7009625ec3dc8d5b0d132c44697835f0d111ee62db85c5032a231c3dc803712f616ec1cd81f70f6a1ecc3d88bc30c02109c02585690abe1a943c788b30d16231446988f91102012c5e787a705521adc6ac86331a3e0d9c1db88a68f73012c3da87b30ad2157c1f38c29171e0eec344c0cd1a3d0e6e3da87b30b6e012c189830915ba0e6c3dc8b8f0d12070461480130776347a4bdc04b1a911ee63d987b515ba012c2b4855f07ce1a2602587b50f660c4c18486890372342408588c10d421ee21cdc7b50f6616dc02585690abe0e6c47ccb8f019a0f821cdc3b9077e03343d987b515ba012c1898309182a0e6c34481b919fa230408586a10d963482460c601116e48243e088770e6f477c2fb468986260c3c0d48a348bef1edc3d8817513fa0e82211c3ed0cf50e6e300844b0736348435086b707bb22d4929439b8f661ed456e804b012e0c4c184857d0d92184c195c10b037106562e285c90b761ca41ac85b70096025c3da87b30ad2157c18483011a7617ec0ca90f91a260f841b48be906aa0cac5c7862306360f0c56e8ba9183628b45dc87330e7a22dc5a5925d020a33340d4829a8657012c69d87290f6a1ecc31087650c3e2af469e809d0e5e4bbc51685f70d9506562e283590b6e0cac0ca80cd146d0cae2db80cd118d06560258d3b0e521ed42af85570e5e18843b28d3d0c66139c51e8ad480971edc3d98d7d0e6e012c1ac832b032a34e41cd860d07ba3504211864b02f629bc51b88c7161a1cc4908442380961cdc0ca832b1a721624689836917d2000c62c43dd873618343d987b117550e6e0ca8b3286530a240bc419580960e6c0ca83290c0e3bbc59a800114f50e6e303809725520f745948313061e0ca402587370ad2157c184830107c60e6c95d836900022f721cdc3dd07620e6a1eec04b06522ca41958313061e20940b288c706b228dc21186071afa1edc3da87b30c9e4c0c0bd88c1161a1cc42e485c5147d0e6e4bd86890c0e108c74683ed108a18041cd8a7107ba23e46924a7192f623e46b143dd87ba3a34208810314e10e6e41283290846181c74683ed1afa070c40d8873073613049408d4d19f529c6025832916520cac189830f104a0594463835906120c0491f921d064a1ad4083813b17be2c0c627809900691a26025832916520cac189830f104a05944638359146e181c1ee8c6118cd0ca6211819507ba3a341f6832b1a0e1a24194897b17ca2cac6a946899d1a0cac0ca8d07104a33c45948cd308460fb46be81c30b124bb41d88cf910ea47ec091800717bd108e0ca83dd0656108c683854d94e22efa211c19507ba012c3db87b5100616fc2dd85c3162229d42118b291a09108e1958d7d23ea1532194c32b1a0e2fd468e41958656) (ReplayFast.packedGroup 6 0xefc0068c2a8683310c68583411886342c698862307da457a311c0970f6e1ec433d86750386183c6b187350e6625821a0c0970f6e1ec49048845241a21dc1f689fd0cea183c6b1413f82e60c74085803f0b6e012c3da85690aca157c1f08387068211e409f8d21077202745a986d925ce358209fc5690abe012c1f085650b6e0e1c62180970f6a1ec437083b90c46344467e8599027e1a7c37e8a52827f17f43d987b1241204fc90684c102ee0a0439e875d016d0d0601f831d0ad2157c02583e10aca16dc1c3810b02e6310c3b386e10772344467e86230d4616641a046238f6e1ecc31143418bfa2bc409f9213072a0d02370c04b0f6e1ed43d9831306122d445aa8b5307361ac42e38aa90dc22bea3b3c5650ad216dc1c38c4300960c4c1848d2107720e6c55481b90d07002c0de431d821605cc01f804b1ab20c74621804b1a1218146978599068e484c3518af0863b15942b485b7063a0e1c025810b1ab205cc6218d091a5e166401f80970f6a1ecc3d884790dfa356c3848b7716ea15f40ca8682863b012c0858d5902e634bc2cc803f0d460c7423c8c5f1a921b5623384448d07183c6af431d9886012c684860526fe34ba085c04b021625ec91c8c5e821705cc621803f0b6e012c3db87b50f6615a42b2855f06260c2418e86830d0a0f8467e838707722d445a98aa90b8e06e4522810b0d911a0e18e85b70ad2159434183870d0b18cc4544683863a05cc621803f0d0616ec19985b70736033456f4683809615a42af83e119fa0cae1dc839a863b00fc2db804b0f6e1ecc2b485650abe0c74195863307c20e1c1cd86238c4618945b8439b8f6e1ecc5a8862116a90cae3da80970f6215942ab920702e60c7419585fd18861edc3d8855f0aae0c24180839b07da19ec58781c30c1e139c8f6829b2412483443b81791a9e1cf44fe862316850e6e04b87b70f620e6c2fbc60f19fe16f60e18676873717f462187b70f660c2418091ed0536482442288770c4618941d08b490e7a353a18ec173007e16dc02580970f6a1ecc2b485650abe1b2418e839b247218cc1f083870afa17dc2cc85bd1a220ee456d8a4502162aa22fbc5fd241248340ba81c30bfa1edc3d8860f118219ec05b935087370c743d981730bfa1ec419592091182483443b81770bee0a04260875d1a9d0cae04b87b50f6215942ab920719290c762db80970ad2159418e8387063218cc2be839b0c1e0caa1cdccad13f10cae3198d4e863b00fc3db87b50f661a0c18e8b7506562dc218ec0970f621ed401f8c430f661b2418e86d51a661bf40b9872b0d0a0cac30f839b16a51a1602587b70ad2157c34283e11a220ee45a84683807e310c3da87b30d920c7436a86ab02e61edc341832b16e21cac3db80970afa0e6c5a8860f0ecd0cae01f8c430f6a1ecc364831d00960c4c18485c70ed22acc1958a508ed31b543da87b30d92310c025831306121cac30f839b15521b861958a4487371ed402580970f6215a42af83e10afa1a1437e839a8d0b18cc91e46838ae217f402587b70f6a1ecc189830916de2ac45ba86830d0a06f4395861f006e2d4c02b804f13c625ac27f82b30eda242448889170f8e1e4c040852117251b5602587b70f6a1ecc2b485650abe155c36986e10daa2d8c5b78b75091a187c31983e116a50c7602587b106260c2451b832b156905ce3df8d3f0d4e00fc0258d3b0ed20fb43df8d3f0b6e1ed43d98b0f0c1e35040b98d3d0eca1c2453f8b7482e700fc69387bf1a7e012c69d8c431a0216642ff8af1242622e43b483ed0f6e1ec433d8881161e183c6a081c30aea2064904920d0f6a1ecc2af85570d8e112c43680290c3e188418e809d02e6344c19382810e7a18cc2738b2c90db070c69f8d2710da310c680804b1a7617fc3da87b30ad2157c0bc81751a6e1cc4311863307c22e3a436c59910d922062cc80930b9a21b636c83468f7f349c2cc803f19c6310c680804b1a7617fc4319213243a2bc43da80970f621bf43d985650aae123c3518d3d0c661b1c3df8d128ed3349c2cc803f18863404693804b1a7617fc3b4886d1a811da63078934807f00fc1b38ca68ecf35040258d5f016e0034438470f85b21e62344c04b06260c3c18483011abe336c0c98d0e8cfb19f43448cc5032e3022344c193033e303a248c8ed122e1e5a1cdc60f1ac90d9e04b9294827f22dc2ba87c110f617da05bcd410772349201fc7b50f661ca409f809306ce17ec01f872f0e561d9405b839b0b7e1244344923b0d8e34f2344c7b70ad2157c02583e124a648745c18093012e1ed43d8844b145a1bf45c086d9064a348a248c4910c6648ec69b45bb809615a42af833909f700341f34491a47634f21cdc04b0f6e1ed42b4855f17120bbe1f382af801a0f8205bc367007e04fc04987310e521edc3da8625016e2d1c56b809706120c042be817f82fe0a6a05bc5b7027e00fc1b386250b960bbc2df87650bf6024c3da87b3016e14941cd83b9055e2b0469e439b812643fc68942af86ce16dc09f803f0c4a172c1778093016e1e3c52985bf0eca1cac2fd87b50f6615942af83b921f234f45eb8b11199a1b1c0078472816f0d9c2db813f007e18942e582ef0736124425284210ece1e9c45080b725220aba248cbc907722f2a1cdc9d119690bbe02587b7147a033451342af8e520d6409f83670126)) (q (ReplayFast.packedGroup 6 0x3467e856900a6157c02583e1021e34242bc87b70f62025c33b86750aca00045bf8bc517c2044c2de8621134e25bc00d80190736099c52a45bd8f6215e404b87b70cea19dc5e2856900a6157c02583e10f6615944d48971003600641cd8a5704cf17941c8411397c20c24189804b037225344ca801b00323202087c04b1a1201c41dc800d19f901c62bc87b1012e1edc33a83ed0cee070c0388cff0f661d6c63382970eb2138c6824071809601c465d81130abe155c029807109d6012c2b483e70bfa043c133872b0a99099e13381130b7a29b2395c2670b0a014c02585690abe0f9c089809d00e21ec42bc80970f6e19d41f687b50f6632e4399872f17162e3c2dc8844821f099c2c281130abe155c029807109d6012c2bc87b70f62025c33b8309021e1f9c96685bd101a32e22dec825188616143d88579012e1edc33a83ed1aae4b1c5138cfa84cf044c2af855700a601c42758309009615a41f383130382099c2a68cc100960c2418981c1013a1ecc3978ca9157e067c602454d8f6e1ecc4374267809601c465d411380e2012c44d40718096044c0388871143e16341338d59077e30aa133ca1f0b06180402586a104ce33546a8854d1a1219f402588c10b32165c4638d2e8a9b15e43db87b1012e19dc0e1804b104a33cc09d83998b36493a133ca1f077e00445ff407180960c2418981130382014c2b4855f07ce1ec42bc80970f6e19d41f687b50f660c3c180839900e2357c66d8c2f0bfa067c1ce8abf157a1efc43940718d56014c02585690abe0f9c04e85790f6e1ec404b8677038619d41f686010d4215342db80710eca2cdc6848c43104a33cc422859f118d01c6029804b0ad2157c1f3809d06120c4c0e085790f6e1ec404b86770cea1ed43d987a70aae0c3c5c58abf171e07dc33e81e1011a25c407a842b04761a3457f88d504ce0aac03888ae8a9b012c184831303821cac33e88250a9a16f46a8454d8d42014c02585690abe0f9c51c854c8e571a84029804b0ad2157c1f385790f6e1ec404b8677038619d41f687b3157e05143b28d511a12209451c439980a6012c2b4855f07ce02741848313022607042bc87b70f62025c33b81c30cea0fb43d98399020618045128d5119a6309c0cf839d157e051443b872f0e56341c55c920914762efa512c04b06120c4c0e080530ad2157c1f387b10af2025c3db867507da1ed42c185811ab2335c6908c2b033e0e7455d8abd10e648fc90e810506420d64551439980960c2418981130382014c2b4855f07ce1edc3da830f060216dc2a683991abe336c6178a6d033e209455d8abd02ca28922a6c5b700960c2418981c10f660c3c4368abf02ca209433e43998c02014c02585690abe0f9c04e85790f6e1ec404b8677038619d41f6872f0e562cdc1cc8873247e012c18483130382014c2b4855f07ce1edc3da854d198a19f455d8abd0b8e04122a6c7b10af2025c3db867507da1ed4412884515ee200a089c053009615a42af83e70af21edc3d880970cee070c33a83ed0b22163c2c28a1f013a044c2a68d591aa6358c2fe886d0e562cdc6858825144e33da2a6c591143e16143d88579012e1edc33a83ed009628f46a88d570a9a17f43b2818b15d20e7251ec11300a6012c2b4855f07ce164450f809d0af21edc3d880970cee070c33a83ed10da28f4536917f0eca2cdc6844a6d8af21edc3d880970cee070c33a83ed0096357c6878c2f032e051251ec11300a6012c2b4855f07ce164450f886d013a163c3d88579012e1edc33a83ed188620946308a391abe33ec2fe8a2694731ec42bc80970f6e19d41f6804b0c021d946798a278b3621122a6c591143e1614029804b0ad2157c1f387b10af2025c3db867507da1ecc6a88c271aae17f43b286a1157e065c4228d070a9a3c6250fc313061e0c241808a1f077e30441dc8a1f8096347c1dd8c2893ef0ee441449e3820a27561ce887b102d2746929923f020d26ae59b8d5e92f7012c66a87b50f6619f461481050776205c55f8abd10321abc192496b877621124b0c04b1ab2064c6854935801a309a454d2c51145220602584c108923522436c7b70f6a1ecc5c58a570b8e2e3a3e2c5c902091efe358930a8f27012c3e28d508edb356c0c98cd88ecf16641a246e186be2fc22fbc187075a0a0426087468b7b334c0cf8c26868322ec315413f8126187c01441039aae16046b14053991a04fc2de857900a60c7402d83410096157c18983090012002c08180d9037201622dec57900a60c746228309060204fc1a0829f13aa0c4c184856900b602342af80db06260c2402581bd193231ec601819713550d062bc931918850c7627083ac80a74b7c633840b0ad2157c02592df0746111c19883eb0aae0c040758053018104fe96f840b1869042e09f800d021505ce1f8915e8217042c09f831d02e6310c01f804b012e1edc3d885690abe0f9c37083ed0bee213460c8341077e065c30785bd028917de2fe859922be025c3db87b1077e303c3b385f7185d1da60e18cfe8ecf0efc607804b0ecd1b86621804b012e1edc3d886750c1e0d042cc86e1077e21c460787678d4223043aec0130cf91b8662185b714fe1b82311c6a1241248ec906873d02f10d0662183130612012c0de87b3109a306469a8197077e1d9455f410b821634c42cc813f02e60c742fe803f0682) (q (ReplayFast.packedGroup 6 0x18140a58d5702ba02dc029810b005a34b42d08c871886341c302814b1aae05e408b8735245505762d080970f6a1ec441687c123f64b0412286ff1aaa1a9445b4117990e014c0858c43005a341c0a58d570d0a27f2016c15d022e00b20aec0b70236310c3db87b10ad2155c189830108dd00b662183090626012c0dc80b70236014c0858c87012e1edc3da85690abe0c3c02d802d065617bc2f6815d02c6005c1c183e10002287c33e8a83129a2aec0f9842b0d1a0d6c041432b805a310c029810b0f6e1ec46838793084602dc029810b1a5a16840a58d571886341c64388c10e6a1a144e0402d829602dc029810b1886321c02581c3005a0cac6838d2d1aa21e4c6ab85a1028a23041dc8b0713f10cae029804b012e1edc3da85ef11a204d4697884d199634d42fe8193242900b63d880b71886025c3db83ed0cea17e40e1814b00a6042c643802d1a0e34b43c98d570d0a16840ba88c110661ccc936402d816e046c02980970f6e1ed4189830f0bde17b40168162829702dc029810b190e025c3db87b102961db4307867724ce070c1f6811b00a6012c04b87b70f6a0c4c1878d470bde17b446881631a5e21346658383032634441dc814482bb014c04b87b70f6a0c4c18785ef0bda00c40b1414b822e014c08586851886012c2b4855f06260c2453f800b000a004c1f381bd06da0cac554411780a6025c3db87b50ad215942f7815d0bd902de6218c87012e1edc3d885690aae0c4c187830906020cd41f68415016e183c59386770ed2315205bc0b706ce1ed43db809700a6052c2f78135066a0fb46218c87009633ec68787bb022e181466e800d10e2278a05bc36700a61edc04b87b5029617b42f7833507da310c643804b0abe0c4c1878309060216f43dd8117016e06e400685e500220374629830918861ca4180829b0c02031426083a110fa1f0430ec28902ed179602585690abe0f9c3948c870aae0c24180829f09d6036c051889b11e116f602987b7012e1ed430e814a82bb05742f243678296310c643804b06260c3c184830106ce31544be800b0b790d9e621805300961eec1b38116829715a42ab8335082a014c0858c430096025c6788d071aa2079c3448793032e052c613800d06551a26029810b0ad2155c20a8b270c1e355c6438c431a0e0fb4342828913811a160258d51190e187e1dc83bf126a347219ac05302160cd467886850d12187c395476d8c1e2c3a395c04b00a6042c6a88c431a0e321c2b485650abe0c4c18483e1070e34741dc8ab7028a2d3c0de81c306da021c5c6461f8d121a1402580530216354462187b70f6615a42af83130612004c0dc8ac7158a187c27d8ab68d13014c0858d2d190e1edc3d883f10cf6079c61f46858096014c0858d511886341c3c981970016309a195c5690aca0e3c025805302163544643855f07c234741b6832a866b0cd43da87b7012e014c30ec5ef190e0c0418783090626310c62a85bd02ba15a42f685650bcb004c1c445bd809633cc02987b7012e1ed42f683590bde04d4189830f1986058c0c9838313ee339a19ac0530f6e025c3da85ed06b217bc6218c870f621eec08b867b161e183c0e181e7025217e437f8335109a30ec686859d07e21a148ad43359886012c19a8367801a19f219acc4306120c4c02581b9190e0cd402587b70f661ec40a28ac515922b1c30f89aa866b321c04b931719960fc461c42879402297402f8940850b012c3b642678096356c0cb8c2c83ef1684091413f8512483a089c05306cd043e35285748207185c8dc40b78ad21594018861d001a0e22038c7b900a7014c6438071021e04fc05b8b9d0012318a05bc113027e043c2bc87b70f62025c33a83ed00a6012c3d98313061e0c24180875b030e357c66d818b0bfa07dc0818d570b0602dc692839d10e648fc90e88c302124d3419241f7827e012c6af85fd0af21edc3d880970cee043c4128cfb02260c4c18783090602336c62181c30cea0fb4029859b027635349278821253621ec2c680b7073904fe038800b0626043c412830f00e200040b180090f62025c3da8301027e2bd43d88579012e1edc33a8c4306962094187830104ae1edc3da85f5146628bc62e413f80e200240fb813f0e52043c4128c4300a6025c3da87b10aca157c2ab830f06120c0437e835504ae4b942c08477048611142738a3304ce22045798ccf0452352a133c04b0f6e1ecc5898b231642187c62f41f7801a01c209fc56900a6157c025813e821f014c02585690abe043c09fc33507c1043e08786050af21ec404b87b70cea0fb433b81c319fe01c43da87b3022604fc0a2839d013a1a2443e8b370f822e2c5c7817903ee0a14143873d0e6a48ec0008b7f0b722f144d4897101e609b49a7413f821e15e43d880970f6e19d41f68677038633fc0388053027e003405b413f86120c4c02581130372043c30280710af21edc3d880970cee070c33a83ed0f6a1ecc133858d0b0216f41dc813f1a3a332459b819325ca2b6456e85c5156516f62c0858d0f6215e404b87b70cea0fb433b81c3021e1814038804b0f660c4c1878d1f1aa2335400092e507362fcc0b68b3702820da4528439b86260c3c00092e502da28da133c0710096099c2c1882700e20ee40048c5684cf012c0898071001a164a089c00b00e102de02580b71abd043e038800b00e2) (ReplayFast.packedGroup 6 0xdfc1878163190e01c41dc8765012615a42af804b0fd20f8404e872f06b2180439487b3061206e42a686c7089628b418f835710b60fb4677409380a61edc04b87b50bda0d642f7813519ae20a44128960805301c401f80530f6e025c3da85ed06b2321c30087bb0126042c3528029019a1d9467b928b0b3e4bd2066c5690abe012c016803f0fd20f8464383b9013a1a9402987b7012e1ed42f683590c021ecc5c786d726ed00a635287b50f6e025c029803f0bde04d42f6802d0fd2321c30087b30f62348467387650b3e00a4578924f23f6070c092867b0dca1b6c066410b807e00b43f4810b022f348c5888d188217321c01f85b7005a1fa402987b7012e1ed42f685ef026a0d642b4855f00960f84038810b005a00fc02987b7012e1ed42f6837f17ee2c445f7410b87721804945885910b61f3c43b8023004228643db87b50f662e2c0858b8e816f09b425480b6821709b4254842b03fa02de388868d0147194c47a4093807e014c3db80970f6a17bc088822e80e3012c6a4804b005a00fc3f48d1f00a61edc04b87b50bda0d642f78135190e1ecc5888d5b00e2024c2cf8cf30f7633540518225020e205c40c83210646287c22586c7061e0c24004824281470c24189804b007e00b45888d5b0b3e33cc3dd81b9190e1fa402987b7012e1ed468f85690abe0f842f78135016e3564051897a816f014c11740a38096209a049cc87007e00b43f488f90096014c3db80970f6a17b458880711a12356c68f8bcf06b217bc09a85b70c021ecc904857515e2494c460920d10ee20648fd923f13fa0c8c1d9844b01261eec66a818d031e041c11286cb1ab21ad4359822b00522ef43c8928e8127012c09a8cf31442049201fc0530096025c049803f146a342201fc093005a028c5888053012e00fc51a8d0c807f042c049802d01462c4405b880300a600fc64386010f6a1ecc35280711a1618cc3638cfd08960ee44df410b812600b40518b11016e200c0258053007e321c30087b50f660c4c18486a10eca01c4686870916ea2bc445988b9118a174c6358135044a042c08c92e50379042e02587b50f660c4c18481b9198a040456e40cd86962ec205bc09300e2341a051cd4700a600fc05b855f0e52155c2738c87009615a4189830f001a000400580a307360f840b6872f029621b205bc55f0e52155c2738c87009615a41f380b70c02012c3db87b50f660c4c18783090602351c6a48c1f077e042a05bc04b0ad2157c1f38093190e18043db87b50f660c4c187830906021ccc6828d471a92307c1df809d0e5e2e3c5c585b9147d024e394804b06120c040b7809309821cf405b829b019a3524643804b0ad2157c189830f06120c041f38c1f077e276205bc0b702ba165c049816f005a012c3d985690abe0c4c1848b11022e03341f381bd04ce02743978abe82bb321c04987330e7a18040ae9209241a05dc006804b02de1d720aec0930e66321c30080cd143e29c2066c00b0199052e0258d4907723462066c313061e242c05b80930982014c01f87b70f664b941cd83150e5e316c5b84093816e321c3008729005a025c2af85570126139c58880cd0296045c352920910ee0e841f6835302ba4b9450f415d81261ca40168097190e180402580b70abe155c2738b11019a052c08b86a5241221dc1d083ed06a605bc00992e50cfa230208bcc870096045a0a5cc870096165c08bcd5b077e294c0068c2c819b012c0168b1100a600fc6438601073e21cc90e88c30d5248ec2cb8d5b06422c146918765001a31cc6164093816e321c300804b0f6e1ed43d985690abe024c1f080cd02170e7c04e8b8517062e1c43b85b90e75033605b8c870126287c029803f01471edc3da8313061e4b94000800b16d22d9c0b685c71499024e05b816f005a321c02585690abe0c4c184831901260ec40a58007162227e400681bd01220334140844708ce042c06e81170145042e30083bf0216165c61640cd816e0334406409382de012c18983090126045c0ae854d001a06f20aec04b0ad2157c27d4093816e321c30087b50f62024c5dd85b90d5248ea0a5c0b702960334539414b8296045e05b802d190e23e4144816f022e1804904819525121d1a0a5cc8706260c3c1848301077e003460f410b8216482208bc72906120c0414d8b430b722d12085d289241a05dc3128746816f2cbc085802d012e02dc1f6835306b2012c6a88c870c0248dc68e410b805a025c05b83ed06a6012c6a88c870c0215a42b284c1072a1cf43998d471622042c68e8391178e0004613410b9aaa012c6a886010f6e1ed43d987b10c66354c3b280290cf6070c2238623064e1b5c5c740b7809635446438601016e187c1ce40b79a8e21f43e08873116a21dc0258d51190e180401687b50f662c446aa86a52412042c31980b71aa61d9401486d71735042e0258d51190e18043db87b50f6615a42af83e11a3a0ee404e86d7171e2e24398862102ed02de0168b111aaa1a940258d5100a61ed43d986331aa61d9401486d70dc62ec435b834b089616ea016cc8700a6025c3db87b50f62310c08580b7029600b46838d2d1aae18142d08117038619ec1f6815d10ea21dc909834908f21bf44cd8d5482bb1edc08b81c30f62014c0858c43005a341c33d83ed190e1814342839c822f02dc029810b005a34b46438c431a0e)))) (q (q (ReplayFast.packedGroup 6 0x174a595c36906452ca634885ee8467163c1198118851b185c1464af5885602041ad8af4964f12942e28710964714143c34b2183fe07a242ac4b510a92c4e0f9868c82ff1d5c0bf488984da1c421c3c5b1070d1fb644487ec961b1d045864b1188562bd23b8c4ff0ee12c3e30387de961b0b443cb4b078f3a1d824d3c609134d2c1607b80f901863192581c6070d22168c33b4aff8916112257dc607134d2bde2058a388feb0c4417f87f495eb07f4345495983fa10ac4ac4af389524e42574c60b07ae0eb256fc465088d27a635389e8805b00b40424aa580362a924fcc26913f12b6e2c087150bd92b660ee812e95ab160438a85ee9593165451a4ac782763bea504c5fb14112b160e180728f171e2c3af470f8a521c3a560ca7f0e452afe3298994957b185c3af49f9803207e44fc80ac9577228c449847e9573184c5f348a98f5a09b425488a90e211b063608726956b1a9c351912a956716840924aa983fe0702553c19102092a8e1af937e950f076c0974a838c2619e2283c50701b529fe1cd87a494f7126428f854e94eb18641d5446d840e0242235c46b08da08fa539c3cf075929c62ff8c3094df184c0f081888e7b4ba439e89fe94db0d54217835682bb15cc0ae4a5d875a10b41d74a578c121dcc3af40b18fde12c417d80b0855f016428182ae94ab065c1df89fc94a722e44084a4d8a7a1e921a8c5530aaa0d4251fc281030d28f630a85dc8b7310b418784490b72111a51dc56f06420e5c1a24a398c220eba51bc3670a5a0eb2519c5a526d928be2878782837303f407c83070ad6158418883e100b2002c0dc4a2d833e04124d5c3591355289e3ce92ea944b16bc0ee867894430d6409a85f286eb04e41ba938a943f49dc0824a198e2a1b22504c7650d4228066a2862c93fb4934302923093f32f445d349f79802278e0048c4693b316044dfc7150be526ae07e80fb026a006401a8bd293530fb403a496f86d21c24191896f0ba506fe1bf8352837706ec18281be934f15fc9d2499b87764e5a4cac1fd08561a32446c88d010525f621284f5114525ee25984ab06a925be40c88be92c30d5c33c867b0c1e0db24a6c69d1162266249ac5af265d242e2d9857c91f3184420583aa91e312bc38f48d58c0e1932468c5a90261231e0d48186918314143c44111822204ba2b2c5af0ac922be3c486ce913716a40a6827302610bde0bd82f6910310c43328185034606ac4cc48718356162c326486f8b0a1694959486d8a5e1d543d2484d8c32209e17582e103111a2630c82e30d11209615d8186903714e417387a4901b0b843d2473d8a561cf2401c3bb06411ffe0d5858b0ca11fce0e181848fd3184c0c247e78b5a19e23f2c3bb243e0c923e9c6170f7f0a5c3af47bb8a2203723dcc85906411ede1b483208f6b01fc01043e98b5e079c09943e587d215741f247b38fa621823d8c36106411e9e2da81328bcb17942e9473583b6184c2d787350fe51e4e26f84488f23062415b81848edb07740c2476982ae04ba3aec6130b5e19fa39ec4ad04e91cee30b81dd23711cce2da87328e6f09cc5208726851b0a340c34733825e1ccc0c44735825e1cce0c282db04e21b8a395c1890dc6061237bc2e50a6e03aa2ddc61303ba16bc37b85bb0df70b7c07545bb8c2616ea37bc53b0a7a19fa372c619030d1b8e10282b7045d1b2e0a685a90be51a2616d81888d0b03f407b81db00e519f61d883248c670a6c05f4625a28a206a311c59d068d188628787868c3f16641af85d1068a179643488be8b7b16d41a945bb83ba06222dcc4ab0adb14cc11f45698b561e7437e45658cee19fc99e812e8abf137c1d6455787720e7205ec2df0a6202f4074454d840e2f6a27dd1fb24260d1c36f812488df08040c244238dee2c021dec4af0e490e6e30783838b464e721b6c53505ce1bec3d24367879e386a19ac2c50c8e1e22195c20f0121094609e85d304a20492193c58502310c5e26f8446862b077496543138b461a4433c430f8a06142422343098d221932180c60925590a8e0aa824b026100a60148c22854300a41de429580522e42142c029052909d601487fe84cf00a43f24243805209d2120c029259d08fe014856c845f00a418b422b85420be415141a584820c0c11f4195834a06120c7c029030a04bc09981a504e20c5a0c6c3b102fb0fb41d5409787ba1ae2029c6190af900a60148053012e058e308857c82bb1ef4084414b9032237a08bc17d0645044e1f68344805300a40898ca6821714a416c8852819b138c060409f832e270204eca09129a024e02f805d028901c630b8297030d012e067803f813e00b63e387fc805300b401f80530f6e025c3da85ed0bde0dfc189830f0052058c4128c8700e203341dc809d005215a42af804b005a00fc3f483e10f660c4c18481b901262afc0858193050a2c44667410b813a00b46868b111a09033604e803f005a1fa408b409d8f6a1edc04b8053007e17bc18985ed005a0dfc187802902c601c409a87e9190e1804352809d1992209467e8193020a4ccc40992f9241a1cda04ec6a50f6a1edc04b8053007e17b401680710ad2157c02587e907c20d6464386010f660ee404e80cd171e1b5c97b40cd805a00fc3da87b7012e014c2f783130bda0dfc187802902c62094049c03f00521ed43db809700a617bc18985ed005a) (q (ReplayFast.packedGroup 6 0x2caa698c6a7204134be0c581c3143d34b61148b5098cf08946334d2781b6029a692c7072685211e42387108e67077430987329a471c543664d218e2a1bf268fc6170311347620881be9a33143c1f549618822079c4b083e89a271b3c3638d1184f20ef239ec6110e79343e30a857c9a1b1a9c3548fe09a17432435290ca9a1317f49124cf98bfe33e264ccc990afe16148044d07a0e6163c8044c2f8786067c61743dfa03e160480d43db87b60f7a680c6051a023172682c19302e934061dc8774911f2004447440f999a0422200c40f080208fa67fc8170eeb206443d8775064133f62728ae899f713941d64c538276314a5bbc67316ed190e3218abc96ef13945bb4cf983264bc267bc5fd0bfe3e5a3e2d21d0642230c91f87c499e70cbc5bf4c4d8822079c49a8885189a01da442c41103ce24d403b803106a52146428834c87ef22141fb4cf1817a01ea677c7070f1a1bf2673c2730e4d338e1f89241130d229643f88a499bb40d494b90328b9f1ebc3d685ce99b7055c49a4cd999b216142c7906c99b3401c2c0900a99a7334c2c3857f20d9335e962888899a7334c8354cd59fe215fc7f94cd38b0241ca667d0570afe4162640c599190133363ec8816999717ec7e44cc9a3f64b02662c19702ed330e0cb8c8699833fd42c08ff09977419465cc58120c12bae1f68aea996f3abc2c18e98996b32d48cf858323c132d62c0858d233532be734858d1cb9287e09d8a1f166d32b62bc8071052e040c2728aa9058a1d7a640cc8124a532a616181869847163c2c5857909ca01c414b83ad034e308a480c90117e1329e53781e10816491a64cd06b0b16401a48ad301122932567f985871fe932361e18972990f17fc0bb4c5b8b32316a640d21d12e531ee42c91fb156531ce35186a923d50ebe27283ae908f211c47b4c6b86c2365261dc3611875319e3b18be898c717fc301912898c342bc2fd90ac98bf1aa48f14c5d83264c4a0bec3b102fa0d1262dc35f10d6218462cc345031a25ca62bc5a10b32450262ac13b0af2205c4108c53820a1fcc59b4c4f826609c40974c4d841630e2622d0410b0641b2621c24b026530fe09d8ab298773a6c3d849d38af215dc4e94c39825e04cc138816c986b1a9c354912e96df05045b74c3186c20d12414c369028220a2617c5752412494c40c88bb247e1f141904c2d8d523ce2615c59926bd0d061a0885a98530d8490d4c27827605046ed4c2399be1d7a3e2c7c50c550ba617480e8983f07740994c1b895611ca60cc5510ab6123a1efc3df047d30562968d7498230d641f685bc865f06fc0ab812f0262108c1974c0f86b211e45964c099812167c2cd8f3a98133c042cb8f0295eb2bd42e84c05879608fc1fd83aa980717f497a4b6396c63cbc3018f0497ff12ac23b4bf78fa2205a5fac135020d2fce15e82b50dc9042e077810a97e31d943a34bef8c022a8a5f4c1090c5a22ec4094be583a608ba37fc5770dfd2f86327876316892f6e19f839c817702ec5ed4b4d85b608ba1e5c3cb16992f7e0999355025d2f762bb8bdc97b70ae406c47538ea62f6a5eec48312f611125edc2bb0f0d2f4e2fe836126ed15b61d78a5d0ad92f3e2a8855308ed2f2e2ae856308ed2f263ce8758978f15e42bb86750c6a1d625e2c2e901d52f0e9c29292977f0ffc3498960869714242818442865f0d2c1974bbd888a112428084769777120c1bd8b2c977321841924bb7826a2ed6122812c976314143c14bad83ba1e425d5cbab1e4a165c7904bab8b3a166479d4ba983160a043724ba78cca193a5ced23f243a22d408383230b961aea37fc79d0dfd1cf620283af0e7a0eaa51ec79d14792e6e1b083229727140428483ac972318141d04b87970e0eb25c7c35f16652e360e181f697170d8499247f383161fca5c4c4df0abe2e1e2dc83ae8e6f1cdc5c2c4b508892e0e280823e970318042ba4b7f86fe0d525bbc2970ec12dd6434881914752dbe08386b30ba52da609d8229020d0b362fe82cc96cf17f46c04b638c0218147874b578bfa0ee45b94b558b320d7c9164b5396a618042fd8f2a96a73cbc2fe8f4096a30a245384b4f82760d7c08b4a718326496c5384a3d95d215e451e83ac851b0d8409c8116835b06b41464b4d87aa08fa51ec3d51479063e306818e95e703cc579410b8f52042a2fbc6190bed2d2e2b792f892b303d44ac49f981ea27e2551c59915452d2616d82528e7f180c39f41c78bfa071a5a3c5fd26f50dae079836a921b1eb448648f38a3623ca454c0f3115129ee20d8a7a92fb03d44be49618b5a2582128c59b04a11cce39987a6968b1a7c6354b438d3e4d62373c5970dcd03b62fe80ec968317f4639403d8f5a00f2594c5a316512bd60fe8af482ff0adc0bf4b3f8b562db251bc3cf146d2ce630787de8aaf17f42ab4b378b36353256dc5971899215613d8854911312a44444ad58b4a2b6a539c5a515a905a63058a7282cf05a41858166944b184c5124a278c1e289a189c60706251cd639a83e885471694151455f8c2a157a365c5850d951d760ee875c966b18141ce4b338b420d1a40ec59f1039232e2d688ca8edf13fc3b7489589fe2252598c61907592cbe2da8356837f169c0df4a4d85da2932596c5b506a9108e2578422865710fc195486d85c221b219ac50f0669143630c818880a3143402844fb89f6) (ReplayFast.packedGroup 6 0x3e462380a708e20c74632495f876231f407e80f919061f761dd83b91802325c02c800b036248523ebcc4713ee1f5c6198bf901fa15ac2b0800918020f8c001800f17b231a403f822912bd1f5e4fb8c33182e2fe463e86ab0ace03e42b080fb188e029c004847118020c94001800f10b2216c5ec8c690fba1f5c03f93470316064463b8619030a070c0338c65184b0fb458c49f797f227dc6238c7d01fa03dc001807500e62f641f68c250776102c6414c25984a48bc63f4c259d2e079c6374c1781f203ec22580a7188d302e27087f497f300446234b218b623532515c5fd162928a664e824918dd285e07e80f703c201ca501c13925c604924ebc59f0249270e3099370935704e40834823a5821684411498f83223c9249dca291276006c4c7495d9456298c0318a02853f0a7c93e48d78322057202ec05d00c2285a3fac0f701f20302199c333088d1d5e1f8925f151218046ae46838c122902338c757273906e62cb92d8828b051433885b3242a48c400981b88ce30514902829b0ce21fd4307921e8ce30bfc1868253028a16bc099466b8c0a05d2128c70904a118ce9b0829fa3fa4e0a14dc29f0c660a6a0a2c14501fa03dc03980750ce219ac90f4145990631dc34185590ad6105417f8b21242a051446b800b17f20eec0098c3c91af485434182ff164215642b5841518ee05140c588d7098227f41408c3701ee03e405f48d781ee03e40608b05060e0bfc14c4145828a0fc463f41458c0a062c07b80f912ba235c4e081450502072c65548d7938603ec07b88d703160c1c188800b037a0c4c01d8c0b182e30949b081cb105a484c8fd8767135607da4e1c0f701f2275c02e89c292bb062c07e895d039648dc0058c0b0776004c672523781ee03e44e08281195702fc6554683a42a0c1c1888683242a48dc14f85ad24550a7e2ac83070ac20bfc14f41b9860e0c440dc81bca46f18cc64452318c0e3a3a14dc559060e158417f829b09ce2c12917c0fd01ee104403a463381ee03e418382ff019a18ca14fc29f09d62c12915c6091d1d487e90a830706223a3c2be81bd0b2206e290ac311060e278c0db52118396287a74bc3610b423a5a905c66d0eb1481e0e581f6a40b03f407b81e700e5052e595814b1685480e170829ea4030d7c99151f58776488a5c2c4c10165075639283bd1709053e0a781d5025d23063c288c108c21e228f5c4b1096e11128f0c20b0121477e2d48132a3af2cfc4cc51c38956142c11f518f885a0f8c1f2850f0c9513261ca84f11142226426451078d1a441c3cc49858aee15ec3244983886e0f8a088c3950991013602681108403080433d4981887e463a397c0f301e226044c1872f130946e609d859b06be0d14431886b247e49ac8cfc107042604925a6c26f1699466e2d3857c97cb1404297823e8ec3185c3b04b9383be2f922b6cb930ad91ffe30687fea2b7140c1d184eaa11b18640c241d18b562a0a06cc1d101b132a684587652119144e65480be828f19fc33d85a3133103660a380d881d314f407440db8a26036a088c51101b503660d1915b0af615e40884095812a03628c7c20f0119456e0d181d10309455636786c7097209e43924f018afe3c028a2c57f0d2245063268649058a142c3c34b878af62e1a2b6c4ab0ad92f263078bc8a2570c940cf9306a23f1404255852b047d44261dd839ea1ff16641a350f986be28ea601cc03251543261bb88b10bd91fce09c938b0fe6048a5bbcb77075d3c962cd8f2492df165c4b74d538b5a354a5bbc61716ed31362d68c4c995b308c656432f8b6a0cba74ec5991d3925663d789589e07167c7814ca78c22329a5c4c61517111b9e34f86e69433160450c4c498b3631220f1c5b303c535f62c08d7c9a7f17fc69f4c1f8b5e307a5d6c61317592dfe20e8b12965315fc5944a378c1628da39ac5a716fd1a16342873497eb2fd42f950b18bf64242839c0d1017d3f862728b1c9eff44d42ff91549e8307742d7812e9e7718142ff91ac9e73220433b43918b6a258449a8391129b08344a64f2b86da1592621c7730eb12a1e20289fe83b716cc0ed868518862a1a792c13b23253c862bc857703c2102c0c28a8314ea08246204e218bfe3882088c11102313c6621d84ad07110606140818099e716a46794a87950e076c0f1872a9e27101c1ab4f0f8ee64ae2781c24927053c0634885ec9df7192432d87589ddf06ac3b9864a9a87168490991fb068a350c0fb4c5986be314c434881918b133ee30a8cfa875f18541d748d1829a234274dc4ab0e05078e12681e302653a4620583129d1b17fc8e14e818c221f7a70dc1e7062535f638a86c697e317ec5f84d658c0617ec8bb4c53902e20846294d639ac646cc30291789ac7180c30091729ac3409c30190529abf49ac6294d559cbe0d7c7324b7796ee040a5dfc60d1aa926fe30681af0516061a442c135137d0e4620892d507d2079c4428353095a2efc1c84d5b887a0e426acc6050c0240d26abc6910be1350e09a8d429aab06c41eb864c9aa7313434889609aa31dcc3674d4f87763a426a6c60d1481352e30381ab0ed935261dd8e809a8f351c8bd86012319351e30186052391351628286489a8334fc8bf918e9a7f180c30291d69a7b36743008d909a770eec69cc19113f913461e984d1166134de301905e9a6b0eec7334d339032))) (q (ReplayFast.packedGroup 6 0xdc20f841d0832251c54d8a91155e0242240c2c1058a0b1c4e782bb151a0b3c06f88071126126c17c84f909e62a5454c880b0aa612cc547833d09021b4c36c8aa10e9a1e92405c2c505820b1c4e784f3153213b411f82c505760b0454682cf0a5614bc54b8aa10db21e6c490880b01bd2ade35f872295630b1416084170842109c5488a9b155f143c31d800707d52ab621088a12522033c01b803b011a251a2e3c5c71cde42040cb908a954b03bc20f805f15492aae28b8aba954b149c071402b80564a9a027c439009d2a1625e827d0e451bce39e8501088210dc1d584e6877b1bcc25785350779020e2158082942310b450843bd95820ef2530c4890891296615a82dd045d063e0ee8613031216bc60f82db031d28c63488e8886a3232c5dd823f090e10341a847bf8c3213943df4a29832e2d0439c8176942f10cc8f04a0d8b4615fc6ab4a0b8e9205e43c681c30f85281625c842f047d27de6f082291b99279e82d82292005278e806822920f126a67bc813d1f01255609d8d8892a709247ae4951a06e412c1b48da8929f04e46c1494b820e086c578494987fe08fa47dca59021120be7c181971c7d1b4641781768b8f171c0cf81912159171e73b81931ce511ee28c841909910dae13585c70e2102a604780a900da01bc50240a9941601ac542403d892a158c01e836b002e02a456989510f5e023c048803711fe148c28f8a0d00da2b0a054c017092a158c0798517015223ec2a78037100202440658aa5129102a605487af15ae12d405380c518950dae24a80f306d6145c23d854f05e61b4223dc8012602032c056826515190dae24a8a9904ca1b42041c1fd010500f624a80f30f5a09b401e80ad167a2f4447b88a30a2e2ab456985c5164e11ec1b5403d8f5a1c1c23c84950ac6005c01e803711fe23ec291851f141a2544561806d011d00f600b8091129e252c4a884f30a2e00f4558801b12a92546556801b12a1252e4a98aaf0856252a4a9c01b084e254a4a7caab0036253a11ec305061608f24b6c5b5165e29b4296823e92bf06449b749458322042241dc5992401144e1458512906f0924093883b04451ffe6c382291b311fd63078b068fcb111460a84488fbb34fc8bf8d410bfa46123ebc2892195017602e8b928f8b01748e1456d80ba15b23dec05d170d1d5e02e8be48e7b017488f473380ba2d321edc05d07b51cae02e87328803017420046ff80ba2e221e5c05d07951b8e02e8c048dbf017439e446b80ba11aa2dcc05d0b711b2602e872a8d830174371418f80ba063a014c05d00510a8602e82a0852b017414a428580ba0a1213ac05d04e9099e02e82668ad7017496e424380ba090a11fc05d047d08be02e822e860f01742808577047e2f942968705060e0d3c13985e10d81158602e857706ae14b4536844517ba2e0a2acc5770bf61d9435088b3118a240c35b8cef0e85013e027846c88df165c5b944158ae61f921c6c08d071a11ba1cec4d708910c460848ccd268d0c36304890a860f16c437e42ff891633aa177c5fb0ae90abe2d3936c85370f3c305864884af1a845f841298af215dc3ce86ff025219da0f4c48b165d05fe00483e2828b161c78740fd8c0a3dea07dc1910f7a2a9a07cc35f0ecd03de1dd924c813b112c911405d97f227dc641805d076203f407c87dd18f9017602e89f71905024e0ee87e880bb278c14d825702fe0e4c02e814518ee03ec64d80fd01ee15ac2b08c330c1e024c2d7883707c60272049cc33072601740a28c7701fa03dc18882ff18de07a40e589450126281214dc25700ba31dc07e80f705362c14260924d10fa1f04562866a853703f407b82811352270212bcc0100ba31dc0c887d718d105fe02e83930535017636483930ab203f407b80f90ad6158412b8a1718660c3463f841507e20e7443983070dbe1fd417784eb017e05fc60083e712da279c02e803915ce05ec55b417f99460e4c2ac856109d61aa407b80f9017e1fd407e856b05fe0abc0bf857d0b2a1d5a177c56b0ac20bbc5bd46df81ee03e436f80bf18c90c363fa830c8dbf0a5c632430d84ae1b241cf88730ace0c1e64b86c9072603ec64d830d01fa03e4183856b0ac20c4417f85810b1e16346488c6918fa0f843e2818b033e016460045678c264a7a12bc257142e30ca12bc6c90dbe1fd41cf88791206319465186a900b61fd407d8c9b0b0e0e4c07b80f9017e0a043a48b6b0ffe03ec64d85670ab20c342b582ff167e16b42d185af193a095c514841509261c9458b47ff87e216b463f47f589821fd463246df81f6326c2c386c9142e30cc36f839d07e231fc2d692b28dbf257c63486df18fa03ec64d87730b0e21cc91f921d064a112c36782250212062c3ff46df8c1a03ec64d88370b2a257c6348a1718661b241c985670ab20c34183856b06220bfc4e18b3f0b5e16b46488c9d0e4a095c637816518fe105409d83f1245228c436f8a6092bf06ac3ffc07118c91b261c980fb1936159c18683070c0a18042fe8c771946325c2c3877319120e6c59f87250d921b1c2348465047215ac2b0800b07c61ffa07dc95f01f61aac1868307001e08ea61bc58b182f181c94f4c0b8afe2daa5ecc87d166927de6328c0b1911257e07d86ab061a0c1c11e47d7801e311a07dcbf90fae257c1d88c7d13c630041e18c970c16159c2b086ab01f6) (q (ReplayFast.packedGroup 6 0x2a344e78a99151e2a6c21380f1132600f40658a970ffa4a44257865311422a744ca8b130a3a23744a38017015114ce16282c100622a3c0888a9b084e030c16389cf05760a9418287c50a65145616282c100622a3c0888a9b084e030c25d82c7139e0aec54682a5060a0be45498afb0a2a2a641a7850b0f8a08fc299ca97096e00f44c945158a0a08fc28285a3074e19d42bc860f0bda1c6c3c143a78a0a1d343d28ad50f050d3e54a849f084e03c428a4111818612ec16282c100622a3c16389cf01e20aec546830505f2044454e84a5069e2a8432a865b0cc22a4c20d83a7133211ec54c85158a32153c261c801019511ee282874d0f4a2f9c3c143a78c6a15f21a7c305058a0b041d38a910c7626642db80c3098608fc1a782bb151a0b440188a8f02222a74252847b152e148436c9293123a4b14388870d04d61aac51187830bbe4ea223dc2c5058218ec15d8a8d058e273c18182a505f212c44c9847b09931b6c1298a8a88f70b4444488ed11de245c948879b0196033c5498a99006e28421d3c0c3098608fc1a782c50582044454e8031151e0b1c4e782a5060a0ec423d85290a4a14845038a93152e1f142588a951326029c18d806d15161b6c7d683390b060e9a036c6f700da251c00d88dc88f70b141608031151e10840618111153a129425d82c7139e03c4152848080671084078874108f6146c5568a930a9e016c40087cb0066033c503803b00da251a261c2c505760b0454682d100622a3c0888a9d094a030c25d82c7139e03c4287850515222a6421087410a3649921a7c2c5058200c45478111153a129406182c7139e03c415d8a8d0da60d3c11f850f0a161414264434f8f1a0444061803105820d3c2d284c30b02348c3e286fc898716942db855b0da60b1415d82c1151a0b443c68a9d1e021e0c39486fd0f2a12c448e8cd713250d3e18289990c6a2c3a088c303060a106408889990efa2c3c3904111860a106406184bb058a0b040188a8f0baa17a4511834f154215f431786570c1e2a4c08884c30efe1c6c11f41118a4a0b1415d82c1151a0b4406186d30e2e1c543cd823f1762246c2878a9911322a443a0811089932a4454a8a99084223ca261c2c505760b0454682d1058e273c0788303054a4dd43918a85152e125425a89930a422a5400f826913f2239c0568947006e2f441958ab111450d3e2ea830508320be4261834e89770b04162830505f21ebc3d487ad15362a8454e834f083212ec2ea84c38e2e1e943a5857c89770c1420c89990c0e129e32d857c8833176c1d3c63513310d3e181823f0efe1c9c2d186550bb615f2061c2c5058200c454782c7139e0aec54682a5060a15442a9834f1522129c20c87a9154214f42b5852f15262a640618395196618441d344a78aa6154416282c10606127c2528499094e2a5454e8a9713261afc55b8489254a001c2384419884214540788aad0a9e016c3e58033140e14c429e853b15322a84549874109910d3e16082c505762a3416389cf0aa614542a88031151e03c41528419128e12ec50382cf0986248c299834f0a9e106c549856b0a5a2a843cc8a98869f0b0416282bb058e154c2a88a8f060a1ebc3d487ad15362a8454e863b0ad614bc29a89991526030c54b85d5067a0d3c65845338aa6145416282bb05822a34181849f094a126454a8a9d152e2adc29585350da62a6455087410f2d130e152830510021f2c0678033006e016c04644bb81e214f429d853715422a4c54b87a914f620048fc441985820b1415d82c7139e00c454782a5083247e2212c60508dd10662148a8d139e154c28a855101e21fdc4008425122e12ec503805f152615ac2998aa1152e1ea424c854e80630b1c16282c1139e0aec1528031083247e4546823f0a2a1fdc48b87e30976202c50344bb8a2a14c429e8a9915420b443cc44258fee225c3f18a8d0a2a00cc50385310a7a2a645508741098d106616082c50976264c25c8a9d04da12b454b82c7139e0a94070d1f90ff62f443804033859e0382018c2c7058a0b044e782bb06060a94182855b0a1e1dec28587810a0a47e43fd87fd25222f443e38033006200bc0488009016900c64e78a951522029c4c980310122023c00680c51ece0e247b883b91ed6101c1d44031802e00c40578a228067273c5488a99152a03c402c89470076109401980a7132638f47298bfd094622842618e4b1c92184418e4033a54e005c019808503f2288a06fc2c5058209d420c8a9305762a3416782c7139e0c14276854509f213f42798a9515222a64296823f096e12cc4c98a8f04da037c4038bd1015a005c00d89470092024213ac2c505760b0454682cf058e273c2aa8563100a13f42798a91153209d421c8437085a2a3c4a38a9b1526171402f80e1157e2022402c2c505760b0416389cf054a2abc20f8804955f2a34405c2cf01bd1206450841fa52247e220cc2c505760b0454682cf058e273c3d680f1054a0c1420c8a970902107c3fb9291122e1f8c070805b00be251c047801710162a5425088dd1142264c20d802f151d202e16282bb05822a34167873d0f8a2a6429a8aa10f331d043cc448185820b1420c8a97058e273c27c880b09562a5220fc2c1058a0b1c4e782a523f1106616282bb05822a3416782c7139e1eb407882a5060a126c06f88050fc64a4424080cf113e) (ReplayFast.packedGroup 6 0x147c05a8993006601bc550406d8d8a0b14160803d153a00c40158435151e171421c894703fa155420b82c7139e03c415d8a8d06060a9417c83a50152219455082d1251e09841358a8b144604ac127402b858a0b0401e8a9d006215542ae82c7139e0c0c17c8a9109fa01b436280a30882139c0548aa1016e12942548a8f0056264a05bc39308820b1c16282c1139e2a4427e87af0062158c2aa841701e202dc246833b07f62a4c29283f6816f1b1474040a99d021e92051c2c505822a743d780310aaa105c16389cf01e20a9417c8a970936023c55087a50fbe199c549851f0901023e24d87af0062105c16382c50582273c07882bb0ad62a32036c2c7058a0b044e7803d153a1a040188555082e157407882bb151a0c0c152830505f21e0c30d806d0f4a2a84168890d144623542bf858b0b1205b40018bca80db186c54884fd153a1a042b184170aba1b4c30391410aee15fc2c5858908e2110454b8703093647e43fd87fd258a194c1b587eb144647cc540403d8f5e1a0401885630aba0b1418186bf156e1c9c2d2803d0f0615fc46a86310af900f618180310ac62adc36986bf0e4e105c2ae82c7058a0b044e780f105762a34394874d0ea22f045508a330bc20b442388a8f08822a5c24c85210f2e24744908893114e11f427e833d152210b4549403185820b1416389cf05762a341818305006214fc2a384f909fa13cc54a8a91153200f455082d100da2a7425a86bf156e1c9c36985b7011e2a6c949891f0ca61a1c346861b03f62ec451187510bc62f02047c63b08322ce45d8406d858a0aec1608a8d007a2a8416882c7139e00c42798a9909f22a5439e8a9709fa2a4429f84ed060a037c36c8a070a6208fc25984b7132601bc54d863b188201b42db872909222222037c26d151e2a5c36c8a8d05a22f0c593406d8c7631045d885a310ca11ac30883e0807b0b1416082c7139e00c42798a9909fa2a4427c8a95060a0be42978757096612d425b8a8f153a264c0198a9b0c76310432a847a806709b417c82c505820b1c4e784f3153214bc3a687a50b561b4c27c8a950a8e171459380b711ea07cc3298a810d0e19a430d8865176100c616382c50582273c15d8a8d060600c454780c30976044454d806f006608fc285877f0a0a1c9c54c8a9d0b8a14f41a78a9280670b141608033154200c454781111536109c06182c7139e0aec152830505f201b425784bd152e264c01e874d0f4a1bd4545825f01c101b616282c1092a00cc5508031151e044454d8427018612ec16389cf01e20be454e85c500da229c44f88f711a6225c04787a50da61a341788710811f0b1416087290e9a131c54c406d858a0b040188a8f02222a6c54e85c500da00cc55080c309760b1c4e782bb054a0c1417c808f152e12c44c980a30e9a2a6428c80a881471e94369853a811f0b141608a8f153a171424a855b084e0be423c85170a3e148c54c8a93140e1d3452686d30b56199c3398a8116262334962870d0d5615f40758783088a190447c84e680db0b141608033154200c454781111536109c06182f90f8a12d429984b7152e2a743a689930b8a1e9436980b7115207cc28f8a810ce62a4a019c2c50582044454d80c300622a3c019823f00da12d454e85c5011d01b60618033047e125403782c5058200c454781111536109c25d82c7139e0a941d38a9d0b8a01b430d87790a2a148454b84b11326029c7ec878f1112028c34345158c3603c445388d30d0d0e9e24a80f1095e2a5c29084808067030c25d82c5058200c454782c7139e0aec54682a5060a143c285850515222a5454c849f006501b616282c100622a3c25280c309760b1c4e782bb151a0a94182806d047e143c2828a9100662a62036c2c50582023c54a82bb151a0b440188a8f094a044454d8427018612ec16389cf01e20a94182855b074e2a5c25889930a2a14942948a93140e01b454586db0a77222420fc41f11dd145613680f111462bcc47f8bd103fa00dc0568947002e02421d3c5210db2229c49088f70f2e1c3439486ab0f05023e16282c100622a3c0888a9b084e030c28587c5047e2a5c25b85210db222a44c9406f8b6e0b141608031151e044454d8427018612ec17c853b0a0a08fc2ed8993011e0e9c0378aa1152a1f1425a8a97153a148436c88a8811f12542d185b7058a0b045478427058e273c07882f90c361de478086870e2e12bc46987a5152e229c2908aa080df0b041628031018612ec088853b0a0a08fc2ed8993092a14545478a9b084e0b1c4e780f105762a34152830505f20e9c55082d100de1c6c2578783152e1ca4290926480df2a8416885a30b6e2a3c54d842701e22a742f6826d0af24a3c33b81fd128e01bc047801711b9176e24a85a3058a0b045478a9b084e0b1c4e780f105762a3417c84bd09622a747808a97074e2a842b5c2d10a421b64969453b8a2a0fb42d185b70222030c25d8031058a0b0415d82c7054a0c1454c853d0a6614ec05484bd1e0114f616282c100622a3c0888a9b084e030c25d82c7139e0aec54682a5060a08fc287850b15222a5424f8033154219cc5408b1311a61fe4065453b858a0aec16082c7139e2a6428a83ed0b4616dc0188a8f02222a6c21380c3097603c415283050ab6125429980a9097a12c42f68a970b02145c3c1889f0e52203a054ca95092a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16342c381f3207d07e62ba836310d243fa0f9c1110b1a161c070847903e64134088826301c2032c2c3905901c211e40fc858720ed07e63548bee83e7112c2348fa910763eda065c57909c2032a088c58720c604447aa416da63e43fa088c12b1972163c2c690052076067c1e1882901d3000c6d640e18d56038465d80e10b1e4014070858d20760384074811102da000c6d6882903e30f0c095416d81c2163c80280e10222067c07080e90257002473141118b0e418a074cf5501c3161c2c68449088a00fc260844b022203840748f671eee1e4c6848f6a822300fc2c38f59089200fc2c685fb022213847a7844508961124260803f244a3d4a088c03f1e8d03a62608ceb09c23ebc6848fc881c33dc46758fde81bf002469340cf8892032e2b6844681930efc50440c385da03a205bc20d04e208ba016c32d007200b2058c79d0c1e19da056c41d16fe220c1fc40a9853a08ac16e818481471e141628824811f0bac3d2408594860ce2041c4ad047d01f616d86c080df0aec117406d932a0d6c041405b9af60bcc17a8059911a02b2025c27b045d00fe2348444807b0acc3b8403b81e213fc92b876e8067179c95e4031841e0802015c2c5058200c401d894700562a5421f8a9b0f5e0be4152830305762a3416389cf006613e420b80f109020b1416080310076251c2198a93087a2a3c21f8a9b058e273c0158a9509f2155418182a505f2149428f851915422a5c54c874d077a0db43d28a9d15161b4c130841f164d00ee015803105820b1416389cf05762a3418182a505f200f42a1803f151e10d4217843b15222a4c54d803b0a4a147c28c81fd15422a5c54c874d077a0db454e8a8b04c20b2c064403f85f20a9418182c705820b1415d8a8d006200ac01e89cf00662a5427c803f23f21fec962888b00962a6c02c8a93085a2a4418d845080b300c42aa82c1058a0c0c17c85250a3e14642938aa1152e2a64503874d077a1bdc3d28a9d15161b4c1308b2680970a9416382c50582273c0158a9509f20aec01882f9151a47e43fe887f0ff6222c181803d006610c421b8a931522149428c803b06362a8454c82a908ae1d3430d86ab176100fe17c82a506060b1c16082c505762a34018802b007a150c20b89cf01e2016c01f8a930a4a147c28c8aa1152e2a643a683bd06da2a7454582610596012c54d84370cc62a44540803b03e20322025c1fd0b8a4a3a01fc42d08622a4454d803b007e0d3201ec9cf00662a5427c841701e200f4025807d139e2a5427c8417087610dc5478a9100b20c6c01d88ff0022304a01ec9cf00662a5427c8563007a02d44c9806d0f5e2f5454d801b08762a3a036c41701e2120201ec9cf152a13e420b80f1007a012e54d87af090100f603e8a95139e10ec21b8a8f000e2a4402c831b00763912019ca950ac6150424f84a1092e2a3c54e8a97086a10f421d83bd1522251c54d8aa105a20d343fb87fd122e194c94989950da616dc392402b80620b1c16282c1139e03c415d8a8d054a00ac54d843b087e10dc5478947152200cc2a584a509322a7454b86bf084621545458a23059607e412e885080670b1c16282c1139e00c40158a9b086e2a4427e8431152610fc4a3843b151e155420b80f1054a0d343fe88010f8e00cc2a78a7b0a4a146454b8aa115321d3432a86f280670b1c16282c1139e00c40158a9b086e2a4421f8947007610ec54784170f5a0bd454e80850d7e215400e8a22805700c416382c50582273c07882bb151a1ebc0158a9909e600cc21a842d151e2a4c01e8a97098629ea01ec2c505760b0454682c7139e00ac54c80cb058a0b040158a99006200cc2168a930a3210d454782c7139e13cc3d78563082e03c415d8a8d06060be43fb9291122e22842528a9d156e0ef43698b0d154100ce16282c1058e273c0158a9909e600c420b82a505f22a4401985170a32147454b8a93140e10cc2178947151e00ec0fe80cf00961ff402d87c70fde021400d899280670b141608a9105762a3416389cf00562a6427987af0062105c07882a500662a7413a8a07007a01bc4a3803b00da033c9648a9680df0b0416282c7139e00c420b87af00562a6427980f1087a10cc5478a93094a0e5444f8897098901b63d780f10076033c025929100b6228405884a9132500f627980f101964a4445084a90136264a019c2c505822a440198aa105762a3416389cf00562a6427987af0062158c20b855d01e20c0c17c86bf077a1c9c54b80cb2522228424c8a8f070211242384033858a0aec1608a8d058e273c0158a990062158c18182d10e82146c0198a9d156e1b4c3cb891b2522032a019c2c505760b0454682c7139e1ebc0188303054a0be428d874105a201b43cb86d3099100ae01885630aba0b1c16282c1139e0aec546803d153a00ac39487770e9a2a841688033152213f40478a97088211c4008847480db13f420b80f11236248494888a7069a12944a3843d151d00ce20b8439086a10b44a38a8f152607f42e28525220d00ae16282c1007a2a740188555082e157417c802b087210d42168947151e2a4c0fe84a50b8a00cc3c1861b07921a3c27388c90882224454b833d0a3e11f436986d90f4a2a82019c2c5058200c4015842d152610d4547803d153a158c2aa855d05760c0c3be86c500da139c234846508820f9454b80a30002) (ReplayFast.packedGroup 6 0x33fc82443fb801e3d521fcc5b701c23d540f9831902220fdc07090650d4607cc2c589bf07f648fc929859b031e40621fbc3f720aa17f4302860120c640ac834858b0afe040c038900520c2070c0ee818b143e40621fbcf5507ee41842bf90630bfe17ec8159069052e3f8465643f787ee40147aa81f3063203842bc85b70b260fe48348603205626fc1fd8811102e484c40c83e187c20ec407443fb863203842db859320ca40141148f55020e000c0c78c2687f33d54070906503e6139467d8ae90762191473180e900e22184815925d12bd0fde2bc85771d1e418c2ff85fb2056308c83443e18ade0eac1f6840524924122074c32106d203a20f9c1f3074b40ec152c0111ea907ce0f980e101960a941d2858907ee17ec1fc85fb19ee0f847e443f9a51a138c82f43f7874a16241fb43a5819607cc81c426d8ade05041b181071022484c3e788b921fe008c01085d10ba6126c13680ab1622194c3f842a583e6032c15290390b06415a152c0cb03e603841fc90390b22162482d89e720b23d4c152928d08ce138c222905f074a0b421fcc0cb03e60fe41fb858920710fe606581f31ea6032c0f983f9251a40e21fcc0cb03e60fe4222846720710fe606581f3207211e42718599019607cc070859120b6279c80182a520be494c2ba8765247e22d443486b905ea041a1fbc0cb03e64162065c4e1019611221f0c26309c601c414b845f263a2af21eec36515b50e9e35486a3234d0e963b282f18b2e0f745a241f383e60bc42c1832f80223d5a178c0e103e631143518f4f207640f42bf8585207e3ffc2fe8229074a0e9c82182f1021248fc929859d0b3e40dc809832f06a20ef626781c485e30bc481f43a781c207cc62286a31e9e40ec81e857f207e16147ff8229074a17f42459037074e111c13184c1208a1d945a89025077a0424178c19f05e10ef640b8813247e21ec944925307421d0c2d083ed0f1a1d7480943a7a07603840f98c450d463d3c81e857f207e16147ff8229074a122c81b844b08820e9c82283bd0212205446286bd0ec62f221dec18b032601c481243a781c207cc62286a3207a15fc81f85851ffe08a42fe85790eca2d4435e902511c2231492e88b3021216840c5876d20250e962fe8ceb0892111482284c108961d9435e88df10f60e7c1df82f1801239720f9c1f305e2004481d9037077a038417882a5074a0044820903f0b163ffc114903b0b2e1c241d38ceb088a4114225860107ba1aea1d3c0e103e60bc415283a500224104384903f0b163ffc1149037207615dc23c848709060e9c223844b0d76236447088e324ba2b6c0838245049204d40989012874f165c26084e3099e411411f860124a62f5c91d88b503160ec43498be0874b038417883a5002241021d2c5fd01c20bc415281f3074a164481d9037074e165c1dec35b20850e9e81d925315e2482445a88e325120e9c821848b19d6112422290450982112c2ac43a7a0761c241d3844b0d761adc10987650dda346c82243a7a0761114223826308f213048228adb043a2fc21d2c61b0b6e0384008859285e307cc0708f551e9e3d447ad85910b121a8c7a48f59045217f4178859706d73d741adc48b069f158422442f1a4a62f5c91f819f020e38ec0a080011b0507ce070859903e63d3c7ad85910b121a8c7a48f59045217f45eb819f001a38ea0f9c0e1054a07cc008903b208240fc2c58fff04520bc43028601204a4114196c071052e138c32142f18b32494c91f81070282000c6d342a58d521a8c820907b20ca0986233826283e7186c2db80e100220446007859281c31aac2c680e108f204440f98261054a0bc419685fd1e9e02cc26084e3208a1aa41a790370b3215d491d8869077e43fc65783630002369a1a7c5fd0916410c2cb923b077e0024657434d8d521a9c8d4432d81c2044417880cb054a163481c42f58b9643fa178c2a50b1a3fa2152c26103e604440708479054a0bc41dc85fd02da3d1c7f580b3091613047fb839f10ee27a2178c2a504c207cc08880e108f2163c2bc8f471fda3f8c05984d30996137c7fc86a90bf60bcc7f5848b09061b8c7fb8e550b2e30ba152c26103e60444070847901960a94178835f21fe218c90e83230896098c82f82f38d5217ec55142f1854a038408880cb04c207cc16885970d4e032c2c78f53200602cc271905f0bf630bc16dc0091cc10b4682e848b208d0a9613081f30222038423c83b9054a1aa4353816d05a2122c7a882cb20a50b4683e82cb1eb905b61af816d12e50b2e2348262854b17f423c8aa3054a2d9a154c87b05990a962fe83b90b1e15dc2cb859b054a122c8008f51016613041cf8873247e487438583211b52170c0008105033e397a152c5fd0772403482890210e561dd462e903284c307cc08880e10b02163c2c686ab0aee0984245903d1eae3304803906f0166032c35384c120ae0ee42fe8c0d073e167c43d901b18ba09d6395902c84c316042c6903d0b023fc408880e10b02032c82b81110b0209842348f5684d716742ba426183e604442c08f57077217f422384c1073e21cc90e904b0f6209760018dae849f07747958c1e83e71aac669811101c2161c2c686ab03e6122c7ac8c95207e41d405984690196098c2cb86a70982416483b860124760eec100c0091ccd07ce2c381f31fe507f61448d3a83e7)) (q (ReplayFast.packedGroup 6 0xc7748db300fe0d844cd41e999a6067c0018db327161cac1ef41a1829603fc1b580f903e60c64070906d0b2606840f483bb05eb002473441e999da32042cb904f06b641e20d0c6050c0240c4196907a82970dac07c81f301c208a40f484470892112c23c814b00120684261818b09622164430885d243a484c92e88c5020e1aec17a83bb03221324825841f000636a2264c57902da40b4038818520e20774300901b0b42494a17ace6505ea397a258c4b10645130e08488fb102e2064258c325077635520d0c57f01c207cc07c836b045207a40a5844908f2111c225857906f20c940d0885910c2217409a921324ba231408486bd0d76062c38384b10992067c0c884c3205e17d40c2835903ba2ccc80e44c98ec6399c5b387650b3a39b45e48e6a898707cc07c81e9088e112c2bf8379064a11241b5822910c24974084818b10ba231435d8843243a11740e28579033e0644817869700e2061c11f907705021224300822320ea1b7492944b19cbe067c826414b888e117422581c5089215dc243848b047e00240a5857f06ee0de419281a110ba04d446286bb0e0e22c42fa4379877234d218dc0c10df603120a5c0ff0632164c0a583bb064a0684430885d24ba2314084818b03220c6c816807106f10cfe3009070863704ec5a190210e5640ca0a5ce651cd6052c0018d6883d308a41b580f903e61304271831b1a1212c4300922307760cfc26180091cca2e7443992530742166c2cb83ed1cb207a473544c38afe080219fc1f309820c6c07c836b0452138c68484b10c02488c1dd84c3099215fc004833e8993002473244c383e6130418d80f906d608a42718d090962180491183bb16aa139a258d0770afe41c45ce84b11ab2130c829826d000636da261c72b0006408c6db8d3318a912c64398b5524a60e84829859b0b2e0fb481181e920f90c6e07c84e3098208a41b581f30896111423c8009063639b41dd84b120a605b4838857f20ee17f427944b18896111424584c309c6130483b85fd09f90c6e07c836b0896002422284e3099e135c260822903e61804264831b0916120c11f837909fa399c7358b6705521d9446f8905096113f61dd8ced073e21cc91f8109033e064483a902f0b3e1cac80e43798af21a4c1ff83790fcd0c6e300822906d603e40f9831b0afe0cfe0f980f906d608a430084f30af2399c72f8b6707720aa43b28b51067e24143a38e5b031628fa279c3bb073e21cc91f921d02120c840cf904d06c2000c6d8431b8af2412c18d85a12036002473283bb067e062c0c8876d20590c6e676857506360d1a264c60101f2112c222847901fe0dac0f9831901c216dc55185930986132467683bb09cf002472f44c983e60c6407080ff0b6e164c3008479154603e426784d7098208a42cd8597202a4144242823f0d2613241f6842d074221cc91f88b50212041c0c585c10c9e1d8c35c44c98af215dc33c8a251d12070c813878d05121cfa261c44b088a138c26784d70af215dc2458483047e1a4c1ff867906f3023c05c436b81f2032c0f980e10aee3d4c7ad86a306d606947a4822909863d642bf8f5709ce130426b84cf09c63d7c30084c90896111423c8aa31ea2122c2418f5d0e3e08fc3848597092233b46c1831b06f22bf2264cf5b06322e745aa887309923d441d08445177a0fb46b844e79eb60c64223844908962f3c5e58b9d0f8a132430286011e9a1f4c7af44c9a4a62d542cb84c59ea2122c7ae44c381963d4c1b58f490af20aa440b88df120a04240c581931e9a01c40c38f5f05021d945f888e50d790dae2bc85771d1e16147ac8f5716ce119c2cb836b1ea112ee1a38574896f064430e44b18e861b5c35c44a98d521a8c8ed44a587e2485a250cceb04c611e4225816d06be2a8c1cb921a89371aa435191f089230da40a0810714a6174a154c819055109461248250891b166c8df434790d220641a3828388f20a0c19144818bfe065c2ec409d888a130404e447d87e23a72028c26309c601c414b8051018911ee2cb925284770c14185823a84db16640a0826d13a106d61b08139036911d640c887b17b60c8219fd32d02120cfc4ea4471852e29ba233c5fd077232020b9c3b902e5115e5a3911c88a30a2407d44338762107e1b4814103690fe61d78cfb07ef0fb41d88e9c831b21a440c8345031a0c820becaf11902484c0be41f18bf6386207cc0e120ca3d5407c8229082d03e61fc81f120c2107c07c902b03e241841fc83f701c241943518f5503e615e42bb9253241248fc90e928901d20ec41d68cfb098241a42198e8f20c60f0c5f88e630502231a219cf55200a041c00181411b5903e67aa80f9082f003c80240f981c2419435183f707f207c4830843310d23d540f983190af203fc2c9841707560fb420280f9209110ce2ba841f8b32106636f9048882f0ec41eb80e91cc621840c892fe83e30fe41fb80e120ca3d540f985790afe1614831900503e240ac5a88a7120d20a042728cfb0ebe03141638cde83e31614802857f20c6105c20c81f117d110662c290050afe418c0cf812a882f1d8c3b287bf20d10fe61fb80e120ca3d540f9905507f241842c2900504524154830857f20c60ee42c290050aee00247318003033e36b4084932d06c2105a1fccf5503e60fe481583fb200a00247318003077606444148dac882f) (q (ReplayFast.packedGroup 6 0x8fa28ec25f0155065630681948a370ad439945158a5a10b411f44fd8346209c11744f389721c8a264c585255d130e25a8e9a89631694690426b8d3e09aa058c5ab016112861f88344892317ec350890089134b2c5df86651df1105e22384450996121411f44058a6e217a15cc0c701820ae43dd43f987861ec21f0c5970d3e1c248c842f1832219aa0f4c5b5026104ae1248c4881d33d5420b8fef03d24064095902b01d21cec834416d86c649cc99d40e9825640ac0f4901901d241247aa816d0d520bc457892131172000c6d6814106c617441a2868107da2892178c5fb20c6077434283150fd23b8c7318003031636b40a08363267601fc5fb8020825703a48248fef07c204ac30182f120d10f8635483e120d104ae7aa816d116e1f0467a819102550f860f4901901c2088410d86a714e2419c186906283d303a4824816d1fde04ec0f4906908f640ac178836b043e086c93c8c3e85e317fc302906320aa33ec1fc83cf207507a67aa816d0d520dac2fc86030c0240ac82a8c5310d220640f48011207507a62fc83e081d33d540b68fef03d24064178902b07f6401423d90690d5210cc1b590630bf218046299055103210141d58367076203a481d447b80e234bc08144338d5217ec1b5441586d62cdc10d927885e33fbc17881e9203205b41fd900507ff04ec1b583df843e086c0f9436b82760d1e578925323f648fc8cf42f18c0a180c82a9069080a0eba0f4c1e90e5640aa0f4c1e90c0a1b7c82a41e99eaa0024731816d01c20d1c0f4828905e10d1e07086a905e34c24307906883d33d542ec8191082d05b62db80e10ade15c42cd85970b323d5480c906720921cac0b6902b00122ce47718e6320d20a249848b0f0c22418c82a83bf032e05dc41986ef0fb240ec9a380071b5905b60078c4c827f0eec982412190ae1d9a08bc81112950446354813e81f3137c94640e181f23d1c07080111fd1038607c81111fda03847fa86a31e8e3fbc0908ff319aa162c7f1822903d2045c23c82f102da3fac2458ff70e1212441a3426d827609240f9d2b1020d05b63028fe70b163f8c0b683bb072e395418a91b91fc9045e7f9858b1fc633542bb844508962e7492986051fce0d3c7f5835f169e045c7f2813515b107a607c81211fe6162c7f18cd51fde15bc2cc82f1069e3faa090c0f902223fb40708ff50d463fbc2bc82a903d22d9c40b884103e63fc42c28fe304520424083818b03263f9c0c281870502088c09081dd1fc907ce233859703e5044607080f91fea1a8c7f785790aee0dac7f48111089211143c984c108963fe41368fe31d1e16147f98ff10eca17ec1ef86bd0d6e085c38487471fee24142ac88190b7e0c8a1efc8df118a206445983230b320d645438fea84db03e41b58fe901c23fd4351822907be09b466a43df81c203e47fa82291fde0dac7f481110f263fe47a3844508ba112c22484d30d461d945a885fb0d7a3f9c1ef88db11c23954944925d079604240c585f686d703e4179c0111e8d044607080f91fea3d1c7f781111fe233542c28fe304521bfc7fc87650bf60f7c0048e548223038407c8ff50d4604447f9858b1fc608a4136cff30b163f8c7a3857905e63fac13683478006367a179c40500060eac2198d9e85e3038407c8ff5045211e43518fef0aee2a8c7f5848b1fee165c578925311c648fc56d8107048a092409a81311fc9044623c80e101f23fd43518fef0dfe3fe43b285fb05e604447f5821309160bc47fb41f39fd6122c7fb411188f2038407c8ff50d463fbc2fd82f31fd6122c0dc8ff681f30dac00780f901960384088905b0d460dac0f9900313ce0d1c1ff844b001239841e1912a87ff279c801905b04c6002482f8e610eca17ec1efc3c3033e2fa21a3c0cb199e0d1c1ef8811102e205491f88e31032231420a844b088a0ffc23d82d0882b411c2bb832316860d64168835487ff098c222905f08f20b445a2872d0dcd0f7e06581070282052a1a3c0cb199e09b40a5c0031b55044607c81f301c2052c0888c9907fe1a8c1ef84150b1640042cc84a106be0d1c8074415a09a1664250835f20ee0d1e1a38b8087ff341c2c5900a87bf052c08880f907be0d6c83a858b20190f7e0a5811119320dac07c81f301c2165c1ef900b082a3fec1ff8479069d10560048e57077633b4302872b1ff90ffe2cb824915b623ac474926b1166049c302860103863ff4081900e87bf003c1b5432d86d209420d0c59d20dd04460f9836b063203840d0861b022106860a5836b01f207cc07085b70b0a336464c86a316ce06840048e5683d3112422284c1089634220d0c585034240042bf8319019600dc1f285b719320ee42fe8cd90b0a07a41f681bf07be216c43b839f098211240e2848b06a20cb21efc3b924320c842258359088a16f4245832d9ff6167c80641e9877217f458a8873243a4864225844704c6111426b84cf1762403c241823f0eca0ffc5be41a18b6e32641dc85fd0b0a16847fd81a1162a21cc90e87b1000636820d0c58507da0fc44e98ed682970dac07c81f301c2052c2b886a90d4e1a8c83d907919d6098c23c848b091212142258463209e002411f8e69082a48041f6906d0d2e289a0a5c36b01f207cc070814b034216dc6698b670552205c41980091cd2067c0848105042e04d4643903103d2413c2d083df126a) (ReplayFast.packedGroup 6 0x7c01e803b011a018c28f841b012a016c4bc406393d6018c5cc405b81e6147c04a89fb15de13e4030805a811b27cc5d78063815e24543b7403b92ea27c45d28b9f172e10a43d5803a807b007c031401d826a00d40f78429003a25fc4da89b7136626b43d7803b8a3e00ea00ec42901ea00744de89b9007a26c200ec01d00c7172470b4019919e00640f7899f134a26844d1899d01ea03c202cc207011a08bc176807a803303cc46781f5018600645af896516b22d845718a130f5e13fc02c401989f200644b48b7116b62b9450a87ab00b30b5455240198f5e00644ad89631272107416a806312ce03cc28f80e2803307ec1348019141e10ac02c41f5926227844ed89df13ca2774078c42b007b147c078402f840600bc49e8a511496293c52384ff03e900be01781ff08521eac01e803b1222194c5888a690a3e297a017c941127e00bc4a14203938e271449789c91396273428f841b01ea02520ffca6714d6298c53b84f903e906ce28f81b283eb147c4ac41ef925624944948927005e24b201cc5c5005a0af42c387730d8e09e401c8641017507ae0bf866d16d906ce20d80f082ff17142c387730d8e09e401686090c92059468887250ab6154c2df81b302fe0af401c80bb0f263fba0d9c5bf0ee618243ad85c5005a0af42c386c704f213941428039036602ea0bfc3d7088a13a20b2c7730c12161c2e2802d057a1b1c13c8165045e1e7c3ad8a590161059601681ff0161042e2f08623135103c624b80958f5613dc04a40bb8ab6158c1f1409591422c7c3b5402985d600a2040c5110635017e304877304120a142a3822e809b1a4432540398022004c11c40339b6a4034837841f208500b62c386090afa18243b9802d0cb61d6a016c02d08f200cc22285c5046e161c3b986c70c12192c2ea8595028a10dc112803905fa475c2d7900520c2419c13690188073171415a85870ee61b1c304864b04f2178a019c02d08f211147aa402f8a3e106c3d5803a805b051430485870ee6192c21b86c70b8a09e4016802f0a0600cc11f852f0eb60ad401c85d516721c92019c6090b0e1dcc32585c500660ad4253875a806717142c387730d8e1824325802d005e09e40198039a1fa08e2019c5870ee61b1c25784b9097a12540a285030c12192c2e282790c361aac394865b0eb602ec019822f0cba146c52c82df04fa2e845d18acb15da2d744d989ef172a2c6c50d82b303da13fc20d825f021500ce0f5820d0406083c0198529009a2d9456889bb14d625dc4fa8269003e00e453c404d8ed6243c445845280672e840788ba31596299457689b313de1eac158826905ae212c3b7402f84f216fc52b82e1056a178a016c6090b0e1dcc32586c70b8a09e411a8165092a00b42df8a5705c208bc34d87250de215f2016c1650a8a150424a85c5046a051430485870ee6192c21b86c704f2186c35587290a0608fc29785310a5600b45d08a1b17461dac2be89090baa245c39286d305b100b621b84950a0608fc26c852b0a62137428a85490a8a09e43558729093e128c016876b121e2444489888b0f8e1fe422a831907c600dc44a802f012a01344cb898d135e24ac02f81f5010100be4ef857d0066179c1c3402d84f22d9456889bb00660e3c04a802f002e27d4016897682cb171411a816500220a620b2c5c5046e08d40a286090b0e1dcc32584370d8e09e430d86ab0e521a3c281823f0e3612f42578011088a15f432d875b02fe13a41eb85af0d2a197c2838165045e0b2416f81ef04fb09f4294c4f909ee27d213ec69708a507be57685e91742286c5d18a6513662b2c0f782b10a5209a413e4697910e1f2448b89130ed628743878bb282ff140c272817e8cb718242c387730cb6192a347c5c5046a18242c387730c961b1c13c85bf14ae0b842f1429985321e842df42998aa615440a286090b0e1dcc32584370d8e171413c84dd0a5e13643ad83e30afa175439291d705fa080c96582988d1b35f46708ad48d0f15ac26b823e8cd314ac249855b09d5198e2678463088519861b08b3284970934125822e8caf38a40cb8efc82fb0d7c2cc817c854f28ac1df807f10e61f54153465583c2061402780768c9f16d40974643841229ca320c009001608e231dc24913ad0ba603a82e900ed18c60cf93488c5f064c3354623827205047c6433d9492296c19e8a648beb099422987ed01550cf619e89508bd303bc079898a81e303d407889328bc71a541174165841a05922f0cd9512aa361a13ec7a90dd509ee25e827d0e49015613d80548bb7436c870835f21b908f608c800f0479025e3518229012d0b6616c87968b9712b42578f00891f15542b1848e8b8b161c6a845c38b3604ec0f945c18ad22cfc5878423252d16fe3048c42821f167408745bd8b4628c2211c57f0af215dc21187368adb0c8c98f86228ad711242238561890e156622f823e805b07d4016454f8ae24c8a2a5c35f26422e3a2a3c7a30eb5150e2bb86cc871f2f042be85b1071d14fe1af8283171d0cce2c6846506660ce229ec36114760d0c1d08479098234a4191453b89c2033a299c5370df51036206894885df16942c0888485cf0b9c6f485ff1c1d0b9e30285fd1bdd079635082ee829307942b282e7026504b62d98149049604b20b9c5fd02e5149e2d885258916148e224844506ae29b4296850112f6)))) (q (q (ReplayFast.packedGroup 6 0x80e2c4860b040605a432682c516450eae20885ad0cfe293403d42c189964eaa13cc61107560eb41fe836a81230124392830304f222ba024c54305821b1a012c20b0872012401280908cab08ac05e92988ca73edc7de87651f711946853828921850b06160878885730f4400882b88c933f0c0cf8e488ab312ac2ac42fd8d9206143c882fd03810ea61d48eb1032244721d4c1970bca39fa187c37706d608fc18783a8885b1634689850515bd0dbe1b78339085a4e3a323d1cb2222067c754433386e60cca320c1bb1552347a31cc5a7273918b62d38300861702448f0832b06164e62311c1c3036510be19c842f075517d644791f8859f119400c427790fa09da04ec48b013a2bfa034c60503964e0c14f806910420b3c43d8b91166a13c438942d58b6a111416a84488bc3169c53685e106a917ae2d98aff09160b5422245e989c21ef21ccc13d073102e605c8af08bcf17ac4a645e5833e064c74a45e3a31a1d948c445cd8b9a479c30191868b9b17ec2ff918c86830d0419043d396f21eda1b5c4d306d50f261e983c9047d02e647188b90b2e1c2437385cd0f1a1a0405c4095827a166c2e8408d812a38ac0468ef68bc30dec11f45dd8b5629322eac71902c22ca2036c06d0c55174e0c8925d25e5172e1b981d88b8b0f8460781b88b7707ac6338d7c840b0ee4316404b840a012a2a4c13b1675151e92892c08a8b17fc2a0c193250d14fe2cd8125104221a440c853e8a5b22ac91f859706d205045b7896e8a53180c0dc43238b2e1c2419185d28a3b1a9430088b68a2b04ec2cd81cb249d141e159926118550f762cc814106c617946154323917e22f440c88e907ba0c8a0cac195045d140e20584bc89ff17f490c83b925f50db61b6881b06ad13f6301824905120a7a27dd2b515be13de23c84c119c51366353859d24a512f62bc857703c2061431c8678894f17043ce8a27090a2f1c3498294893b11341ae832289371dd409a8833025e070c1784495902e20843f9448f877633fc55342dd8b4230c213bc861059901be16e806e816b0b143238aa8813309dc04c80b483a31d5443681d1240511d62c386cf0ca2112c33e442986260c241f684288613181c2bf830888ab0f5c47c404f95ee23e42058a6f03c202f43f4804f00f110fe2cf9251270510f61b487b4886715e42ee442b94ba0eb41e9823e88530ec459a437186e2120c1aa402b80561e12211c42308522b3435a8adc88531acc3588ace88472a7c54e86af1529107e0998c4f18720bf412943e78d463f3a1dac6030c0a46621c7d25d1abd0e2614084c10fe90e1e054818686d7132c11f433d87724864190844b06b21a32176c22905650bae2d68b6c85bf0d8c09e859d117213ea16cc13903e50b5e34c930c85ab14044bd896c85931c542c085a514e60af62f9843b07110ad61af8c9f06ca43fa159c141020d0ac62b7847484db167c136429b8d4e20da02fc49700bd06e634f81b88533184c32a4293894617d20a4c5af0291069e0d384fc8223180c088416d8b3205b2143c59b086509f62cd836a84f7181c8a242718c123bba134c5ff1a09097e2c38422831f2eb40c742438b46172a11bc49d0a3908d6353849a841f16a499c420d8a062842101c589053507fe306887083f716b41da41f58b463c020f7c52d22b507ae2c08d2280fb09c403e41d9882227fa0dbc5050ea506ce2d4876882ff1a142dd41658bfe317208ac7150b021b1c1608d2281e7072c1f881f725422cd2078d2e303ed03be0c9881726dd038e247873c818712bc11f40af887201241f340958cae06440c98e34811b06440cf8f0a805b1a9c076401b880600b400d4089886219fa03ac4ad087a08fa00dc0750826006a031c84f0d1501863bc875a80bf13bc555405b88160eba02cc82f0322064c727403d845e076404480768077092483c40398492419a017c2491fed00b621f8674803b0a54224401b880608fa00cc5870c12006400d865d0af9006e2e2802d003208242c387730d8e09e415e822f007a0b7c17085bf0526017c00e801b087e00e42ea91d70e4a34442ad8553005e045411c40398032171401682090b0e1dcc3638279057a08bc01e82e10c1200ec3e1401d8b8a00b415e85870ee61b1c13c8019041208bc01e82e10c1200ec2f391550b561f0a00dc02d003218fc2c383390b8a0af43b986c704f20824117803d05c216fc14986090076017c30d86ab0e5200e403c80590f8616ac2d785ad0e4a09ec68892fd0ab6154c01a802f003a0cf46cf893b00363afc143895d00c206cc49e401b948e24fc00d899080b3171401682bd0b0e1dcc363827900320824117803d05c216fc2ea8670807b18243b9854680770bac16e875a807300b400c85870b8a0af43b986c704f20824117805f0c121a443d1875b0b7e1f0c14985ab0b5e1c94688855b0aa600bc01c8f57027a3d2a01cc1350b0e1dcc36380190d22171401682bd04f2082411787a30f8616ac13d803500be1c942ad85bf1a2218243ad82930aa6360c017c2bd046e11140db8ef909d1006657d801880533d2c4a78f48803f1d7c297875a803b03bc07a893680331dcc30485870c92171401682bd0d8e09e430d86ab0e520594392827b1a2245542b1849502fe00a40f5803907ae1e4c1d788cf00b200640178243109a4ada00cc8cf026a00d400c801d01e6) (q (ReplayFast.packedGroup 6 0x19442cb86f48e774204016908a8ca342ac68090cc8a8716742cb90ba84b33fbc7f4873b0d663f8c3808ff71fda150c60585491ff23fac0878869103221ec32883b9064221240ee868503660962328c59d03ba1a140d98ef50e7a37122a1cfed0dd62bec39f86a50e8219442ce810f0a3a49743e0884310321f443758cf90a860ca40e181b323be04bc6e28245026a0d845cd82230642008c27a82290525194685e8f690ca234b41dc8193217e2e144fe4741a14e42b408783b9103221ec3d888491b7a336c778473f997a32fc85790d321861a9c077859d181a435426080b31eed1cf61f88c30826318041448131048a088c41c883d247e483408392db065104c630081310f4e04d40e1810724b20ca239dcfe90e023f8c36e872b1fda1c9e7f38d011fe51c2e1d883088d831a9c3604353847e0ddc1a94701813a3f9234bc767243618d6433844b10ee26222b4c58d0fbd07de8fd92130f3a183c55981f7048a070c94b8aeb0cfd14665e682ec89ff14bc16343078ad2111210cc55d09d504063e08c86813b0bcc04e40ad860e372a04ecfe90b763fb439d8549013a02b486290c70b3618d42ba88190e160402056c09d1fda16ec39d8549015a3f8c7f98525023a14646c08727043209da04ec09d1fdd04066e080031ed9027639d85bb015a02740808ab90ded04060808fed0a923fcc7f585a10e010c1e0008e78823b038494e41018916112422287e51aea35c42aa8307253902767f68697013a0404393811d032613fc37bc6a90d46435210cc19324ba1f040848219190d047635490d282031bdc2d085491b021524904920d24a648fc459883f15e247ec86990ad02020ca4109811d020d1bde86190bd214e064c69684ff217d02767f68549013a3fca34bcfed0a924244840908b0d2e42142d086a9211630349299209243a230c90686f7145239ba39dc0ad0e73038458747278d5242ba31ac6a9219514662d0859b2175106e0c984fe871315e431a8431052a1d620bcc6050afe1e7434885bd16060fb40e18d43105a21d40bc8389074103be1dc80ef103221ec90c83210aae4934226844f0836146460345bb81c24a5227fc3b90bfa16ec22584ff26221d8c1128a1881db16045e0846901661d446be40ad81da02b4199c0111ec503b67fb872701da0ccc05647378c023dda399c59f15e247ec124873302763dba199cfed0022001c199473395663da2199c6a71eee3614300859f04921af20f7c3730b061194199938d03de0ce2398c13d16751cb62c48e748e4f02b4392c0111ec103b67fb87251fc602b47f6872101d91c969be80ac86df0dbc95a47218b12314235ac8e30d6902b60568fe88e2f0c4c40d8b028e230eec3ba40ad815a3fda387c2890bb11c363988222815b1c0c05647059b76000436c8e708e07184c2f74701a4a615d490e887b059a3fb2334c35f16e9171e22386690889060e11481828a9318042fe90d28307088c08482810316060a056c5491fda02b42e38fe48df70a4c01146e79b72000473745c79fc61a9c2cf86eb15e247ec124859f25563fc2115c3bb12e502b62a482551fda02b483f90a32132424c57d909d0772064c1448d2d13fa427c5c28f62815b3fb42e380ad15f6167c37586e7116e210c3e0925d15e247ec1158fe70df609240808193257d1bee848908b19520a241dc8249161628bc58446f7a10a422c1dc80010f6236e2056c5b71fc61b7437586e70b3e494c4618af123f60cec7f38249087e049c7f983b903262d1c606862b0a3202b2373c69f0d4a435236ec57f182d171e2cf8fed0dd6160436e86e715f6092437b86a715e222dc929857523f61f04421921d118621ec2e382cd0203150c08090bc8b8f429c8568ab3077204d409c83211b7a0d642f880010d02171c31546f78dd6342c86590a9218e1bc61dc8193181a1bc4500410184462acc08081768dcf3fb436e859f0dd61b9c35386f72152431c3eb81930bb11bde375859f0deb1a9c2ba887b24a64874379c2cd1fe51bc639c85d88dd7180430290ae8dcf160460b46e38446040459d46dd8b3e421c84886010d4a2bec6c0908a8db7497413b46d9877633b235acd150d690d4e1a983548daf17f430290ac8d9742b485590a70d4e119a35bc35f0d6d15267fb8fe90d663fb43648fe30a92426c84e85970bfa1a9c9298c2f243a39c438580011b7515267f680ed8d8a1524353860501da09f486645498b3e42b485582490d4e17f42a446c98c1217ba32cc1350cb11b1607092b28d8342cc07690a48d7f092459d46bd82722cea32cc3591419193e0a6864f14e6196431c450f8ec61d121f1c50f07c51aee2c28bc08bdf03842be42c9800a053400982c887bb16a40a685ef1e321b2a11cc3dd1a4a141a0f5c115047207aa35bccc714a6041a35ac5a1242647ec5998a2102491ace07093a886df122c24384830b1a1194216836f047d1ac6114826c86a710041a945038a063c82357c4cd08c11a6e2cc835f02e51a5e2fe809d877202722b4c5ab0f3a15a425a82c68d1f0eb452e8d188d1b110460d468b84924172061c52b0185020e29580828cfb16847dd46718c061142200c483080119b611c86cc8cbb16849348ab28cb73b6c81383f12051195e2d78b6c8a8742b414490d2858f1bf4673870481b70b1c06d4417882e134c22344398b1a119495a82670671) (ReplayFast.packedGroup 6 0x38413e849f275238ca262c01f1dba137401c82b5003e3b8430284c50a6618bc320841501d23cc2320c21f0442086c2e188d71c6518be13e8ee48a673b1c317860504fa3b32262c039056a007c2628ebf082a3b8a262c4dd00720ad400f8ee102de14cc26285a70e4a1a9c180808d0c820eec10d866e8e4b389c3028191077619bc10b89188cdf4c4422582631dc5127e30288b70aea1f6c92e881910f6127a320ce3105fe38e2262ce2d1e3e06441dd82630596112c2628f228a67137401c82b5003e3b8476385330c5f1a9c76582ff1da114ce3028ecb1c4a0bfc36c859f1da1137600f86b300720ad476d810300e201440e1818b143e3cc2262c2292621007e00f84dd00720ad4299872900d2181421f8039056a185c67584150989185e0048f548a673d4c82a841581a21052289cfc30c5a3ec2162c47b0589137600f8039056a144c14b810300a213747aa45139e9a034481584e319d6033429b831a882b138c67580cd0a662c7200fc039003e1acc28986170c0a072c732813b0b36105230bc1cb0c5e0bc4419882b0fb2206443d923f093e40f2289ce610c5e415a034c5a107e201a430281cb043e0874907401f80720ad400f8e5b00a2398a00fc72500720ad4070866f0e6e11ec00f82c580a2418200fc039056a040c03882970c2e2bec3208513058a007c5e2473780720ad49d49025077640ac13182cb08960c94430925d205a2da4818466f81c240a414b810308f61acc8e384e3256619bc3b047259c7600e439281cb1ea60bc4419882b0fb2206443d923f1e9e127e0c883bb01ee04240218325064213bc114822723f2127c44784528e4b00e415a86b31e9a11ec7ab44dd963a41cc26e8bc48dcf488459a46d790d209aa32cc6e720490226307879d0b560224058463395f640fa2dcc5fd1eb110661dd8bb884d316944ec41438b120ce202dc5fd0285012e506804b03e900e637f90050e76016c37f8ee300723fbc67e861504d21b7c20c85a120c6064c39b4419a36e064c90891b501c21cdc5e0859f237509a65bb902a80731cec1d78cfb09ca16e477180390e7602d431984e5075e33ec2dc86150396106474c83cf1d6209a441691fb166e3c0c36b8cb717823ad220cc0390e7602d431984e5075e33ec2dc819120760f3c20c85a10e6e418a319c4e5075e33ec2dc902a80730c6439d83af19f6139405a83ed076216e481584191d3a3b8c2d083af19f613942dc83ed0396398c83081910e4a18cc01c85ff113a464c32c906288331cec1d78cfb09ca16e420c473b8dfe3fba39bc5ff0c6718cc10f93668e6740fc37387c10e4d12fe190832506b2112c25f47278bfe22da312c19102721894903472589ca18545e0857f0d1e2f2205accfb020601c405a87be8deb0d840c646eb80fe03c2373d03f0ca23b7236bceaf01f23932364c3590ecd1b060088f9c8d7f0d840c684948cd3168462c41f78b5607da328c1cb04d112362cf848c8c6b17fc45641d183a219ea317c1912421179e13690868a7f07843f443338b5e426215acfef04db09b42d5824e84db093c13682b5066616bc85086a521450cce7f6824f04da0ad419986010b5e428a199c2b50e02093c7f683330d821b2215ac701056a09b41278fed0ca214fc0088f75049e3fb41368701056a194429f80110e6e093c7f685e704da1c0415a86510a7e004416f87328a7f0b7c29f90d70c0209f229fc2df0276165429f90b90c021afa29fc2df0276092413e86010a7e430a16fc6a70d52435a15ac24f0c5e093c7f685950e0209b4848908f0b5a421431a86a50c02043c578886910320b7c15a86e684db093c017826c866716bc199426d8b5e3f92017c24f0b561c047f6824f1fc600bc37a813b0dd616541248b3b0bfa07cc114826d1ece3dc41678f7284db00448598705216900be1278fed1fc61c0436b8fe30b5a00bc09d859504fa049413688210cd24302136c5fd027609b431d8229104221a440c90f91ed242f485f870588d20062380c5e71fe10cce19990948deb1a9c375d0b700223dd2365c6cb0daf086c10f85c28d97181413e46c98b5e16b484b46c58c0a15d44349253115648fc3e6814106c64d140108ea109422bd2360c5950aea2d54434844b088a11e461585af0e0919462d6824e8c6b1c94841462f8b5e41fa15ac3bb0569179e2d1824e887f1a9c124843e8a870d842a145df800e107a179c62f03864cda127c2f3049d01be037804c8a933fdc7f881b91fe90abe30782ae837f055c0d98cf306fe06fc2c086650be115160ec89610bce24d2127cfef049e3fa22a1d21b0c6a0d12127c24f023a152412787011fda3f8c2a2854285630ee415881648a8b3f9c7fc828901c215f42a28ed507e2181c7f983b9032627022a2c607126a3fcc09a85448b8f484c6184549899a093a2a1c5eb1fd513360708b3884b3177c058424f9fde3fdc7f484cd0ca2096412785431fda15242e3844b1fe23fe43528b5716aa42f2127cfed0e02096426686510d82093c3098ad9183e077459685e706da19da360c7271fc5093e309824e8ca33fa412c84cd0ca21b0435385431fda1bac45b87c10e023fc47f58c8107763f9c7fc8e55065200040e1841e8d8303845b5465181c2305a266c6511fed071626681c48ca31b1436482590e023fb439d86c10ca21b2c0168ff285530aa40b246518dae))) (q (ReplayFast.packedGroup 6 0x3d3a159c00b028217ac0078f5d1c76165c1dd9253243a21146088320806705042f58033208641147ff8f4f0b2e002472e81750e5640920bac289032217620a0c6050c021cac81a40338bd616d40198f5d1e92165c92985750f9a48fc90e8775076e0eec71d80011b0614b40a0836905661bec59540cd877611ea019c0090bd600cc05984c102ea165c8068e6b0e5603348194175a476195c1bc4033801217ac0ba89e31cd60eec001803282eb165c2ba88b70e5627a490685970b6a0bfc1aa8357038604440ba900f032239b21abc5b5026604bc12281350b890d563888e5a85ff402c81885d31cd102060528081001e3d5a150c2a106aa0bfc7f24355854202947a5902120363f946988011082a098c02890131cb2112c80883bb08490b8e0048e58854309cc15042d58cc60d5c1aa837d08190a8629385ad0102095409880e1054215f47fd90212026408c309859701ae4042150c0e1182e40720fdd29503f60d3c25582a0855f1a9c3518f4284df18146f940a5814a09bc139c00f1e9509be293800b11a2169c0a6812f05c6094c181826f04e60c9c59481dd259904c635386a922d102962db80a50a0e0b5424385eb0c5a0e4c15785a701c24acc12781311e9a3d247a785011eb104c60df8bbb0596055409884ce85e7064c40b883305e5141e2db80a50c5a0abc2d3872901c23d2c636901318e240747fd92b31fca0b2c80880ef203d0f7600283dc8a0316d468044fd8b321b120fbc5a103ed0b2632782c8809315dc02443a982de0ea2216c4650859080e1e782028537167c14d413182621c7a217c3c7085d133e2d390c8895711642b042b989c20ae2246c59f09f910ae305842a8653180c19442718b0e09c2238c5b50a8911b62d0848c88c3169460541bf8b5206fa220c5010d19038e22080e2803f03fc00f443b8c06282a00dc563003510063008a28873b057c291835389060d4a013c613004d09d64b58e64810302940408275203509560088f4a814b0204052901103d303840e2c613233502961c98bbb014a4e3420682550e0102961c987010e56071200ac015090e0e7200ac155047e029400a41c59776169c0df88cb04fe15440aa8f4c813707ec34384cf0ad502061c9870101363fec8038bbb01022eec2da81bf04fe232c2a881551e91026e04d81c4836b3d740048e6a82ab002411f84cf036904c63918b0102aa07a204dc5b50c0a026c098800d06de41c4732906d06f70a240c886d0826317ac2da903d20de41c468086a7026241ac114865720d9026e5dd808101360b521a8c27b0885026e2da8351037e026c7af435186a2057c13f4351890e09fc267835101aa0c6a1a8c6a90b6a3d6c114813084ff16d40df8350838b406c2d381c506aa0d5c1bd840d0cc63d2a0e2c4870906232c11f8255038a09860018f4a84ab133c9d541c5899e029424381b5a6d20c6a0afc4cf08c102060fd858306e64e049c684870ac2103419c84cf010103962e988b681af181437840cd83222d2c07b409b86a2154406a809a814b154406b809b899e0c6a023d2331669009e2d6841103b207845418077030a10ec013804708d900f623882b4803f06d43598039003e0ad4283803d19d6098c130800308f2112c81e8b8b1b5d00f60da86b320c1007e283815f003e06d4359811b20c2138c6758263038a0b2c00184ab02ce412c29384870802029404d80a104aa1c7c11f80cd018a09fc072828f0079141e0da86b31ead06d62e180e9036a00e47a982b519d60b2c001847913ce141c6d545c38b8603a40da80390a6640a22e1c039036a03a47a990470012149c730868b131d06d60da86cb0c5e0bae7a680031b4906d636582eb0c5e3d340089025036a002472d42eb8d9603a43178f4d204e00242938e5b2066092479285c3033e08a4175462f81d200e4299c0510569129e2538b0e85d740bc17590308a130adc0e044dd80ee009c6ad448f8b3e166c8e7447b8eea15d21a9c5a7090e0d4a1efc19107764c421a3c3df068d11ce302848e836b0d8409c83bb036a0c841098c7a865f0ec4373421d8b422bc490791fb043a049a168c50908e50b168fd923f0fe505e634c81c082bf00e415a4117a5aa0b4482a406982be190a00fc069003e004475f4069803e00e43948179022e01a4289411782f2007c01c82b50d66045c23d82450492084c16285a10e520cbc09d81071022484c4c3847919b911ee01c8117058a0fc4197813b0cba11e467580111f310cbe0088f9a822f045c2718051251a3e5a0bcc01f00720ad40bc847b09ba0cbc28a82ff00223d7228ac0e920c10cbe35385130c0a1454197451380223d4a26ec51301c21372289c1cb0d4e3c0c40f920d0a26181417885151d4646d420a8fb48a2700447d8447b80720abc2c1847b09bb2ce40088fba88f7167c3538f0324d61c9c23d84c58c0a10fa23dc0110a2505e600f8039056a05e416280111e9905e600f8039056a0abc0bc8051209105e60088f94822f45ec23d91c6803f007c76e84c509ba00e415a801f1dc214cc31786a702f2045c6758263082a11e4225854b1d99045e30285a11e623cdc09d81f7022d05e635186a702f2105475f41799e6e3cd42d2841b02f23cca317c039056a14cc30280e104fa4ea479884151d9914ce29986a30c5e38c471b82cb1c4918be0c8822104360572299c6050b42) (q (ReplayFast.packedGroup 6 0xd640188d1d0b96104402d86a70492167c09580b90fba054c019905f1b56416414486bd0902400c0058e60806700c402d80150b9634740ec83590d4e026c2cf841125aa121c124812b0172054c3ee8353119602042d381fb03320b5401981c3075601dc2bc830b077a002c0148b3a833307641ac81990b3e1a9c2ba881925163fca0ccc5cb1fd1054e8148371204904ae2d385ba813707ec810801525aa121c01885cb0822016c0fd86a72022405c80986050136408c14480b9203a0ee437781770326065c1ab40b98626023c2de409b80b6405c31681c7203900ce0198f5f0012003c904920d069d016e00a80810b4e101c7898153090e0c3a018c6df0b5a00540ec841106760db40ce812b046a016c0cc80b90136045c83e86050512483c0e1807b00ee293401887c30d3a19ea04dc01525aa11e436f82490136415c0df905e81371814124801525aa120c0ec8411013622dc93581270386137205cc01525aa11e436f8ff71fda0924302854880b70674095823506da005496a848308f207641ac86df0b5a10440fd836f0172408480d90170c0e165c04d901d00b6404a1b7c1fb1fc904ae0ce836d002a4b5424386df0b5a076420881fb16da1f741b7812b02be01d403b81c30566066445b926b0f82049c124832920f904ae0fd819d0dbe16b45b687dd06de04ac15981990aea206443d8fed0de63fa21b7c5ad16da04ac09886df0b5a404c810901b202e40742cb805a81731b7c810901b202e407c2cb860501710db600a92d508f21b7c0fd819d06da00540ec83590dbe16b40958b6d06de40a4159902503320dc6601902e86df44d40989137227644c489c859718050db68089029206240cc8168d59049206e21adc0a521d90d5e7fd800b1cb10d56260910883f70d542da801508220fa423881fb03ce0db43e14355802a0d542088e1b08e10d561c88014869f417c80782f11cd90b561ce80158dbe0052157c6130d2206ac0ff88cb05430f8c32540d7a0be17ec82c401581ae005413fc00f1ea5055608d809c81af1b7c13681550b5a035a0dfc52920b5055600a86df1dc21b7c00a9003002a055416a82af0dbe405c07081bf0a4e41720dfc6df091a159c814415585420d3c35485eb0e56005436f902920ba3d4c30180091cc205d42cb9057037e2eec13f88cb0aa205521a7c6df0b5a0054070929520bd0b5636f809c855f1b7c82f42a18dbe09b212ec0cb0bd2014a0e7c60302e90276801801f202d00ce8ff8328802b149c00a8c370b5a073c00a80330236027494a92d10b0a164460482af04b902760e782a102563b7477382b3013a303426080b31d7d0a860e785ad002a00cc00982a10b3e08d412e42a1839e3baa143c2490e61097676e805b1dcd073e0ce8527006600540e7858f0ace003c14341cf839e0972143cf4d1ebe12347ae425d802a07be00982fe839f07bc0e742058356002c8c781fe83df16b49188014839f00cc00a81cf046a05049299209243a21dc00a82cd03d3003c7ac41cf8b3e003c7ae41c583861fa2095c5ad02560dba00ac015033b16b42dd41378c0a18048b8412b8b4e04aa052c6050c0243da01dc5fd0c0244a200ac03b0b620054245803f00662db40528f49026e15cc2b883ff1ead04de7ab85b904f902962d8848b014a12c2095c1ef01af0dc404d403b8b5a00ec76b8015007602741c98b6d16a6042c01980d702762bc48fd863b1dd5035e06b810b8d4e1aa47a240d7813a00cc1c98b531dda3b947758ee70c72092430986bd1db635e406b80070e650276019859f1dd500ee00a8033007616b45b6809d201a05040708a3502150276159814104f900ee2d68015056600ec8038033013a18e4309900d021710fc7fe403b807602762fc85ee807700cc085801516da00cc31c86130076167c124843f0aea482435e881910f648346d2902f059a001c32c403ba0ea40cc7ae865100221f0413b9042802b16b401d848b002a0d3c587403b846a00ec0198393013a180483e900f20e21ac483d409d8332046c45b926b013a042c803900b201a3d24384812b04924b5c6d0847905a9042e0cc827d068e3d5c09c825c80771b7400ac525002a00cc08d8393007630245a98ee51dd63ba47738ed71dda1c243b280968077005401982350282066408d920915e222ec8fd81370c7600ec0038011021504de837900d20ea0a1c83e403b849218ec09381cf0076402402d8ffe807709f409b907120d641b481e8c8f19261d9401d41998b3e166c83741838d521a8c83d403b96ae08145a38c0d09de11340ce819907de0fcc42940158a4e00cc00a8249201a00cc00a8249007641f483a8d2d03d240ca00ac235002a0e4c5a98ed700663bac2cf92530d7a48fc0c1847925ae3ba46bc8707045203841bf8bf483071cd46bc4015802a05062fe860120ed00560198015201a10fc07081c51ff90056019823502360e4c0a0859f087e03845788b3b0d7a47ec4718135013a049c0e1818308f2120c37687070be60ddc1b9837f0029060e459883f24a648fc39a8da50c2636cc0c18da4828341f44f1907516a21c0c81940a589160d6c2be866725d102062ad855309061782019c2a1006616d42dd4033854217ac2da80a505660204019836f000e17ac159814100223d746c18f5b0b2e14640098f4885671a9c354907c806700cc15982ff801e) (ReplayFast.packedGroup 6 0xeec1dc8e82829f005408b8fbe8267014437f82b481f718142d9822f0ba6112c43e8355088d02c6030804501f616cc0f389350c1e2ce4058879d04b215943e185c1090a0e2207dc13300c201143428935004a04d40a780e1161e1f7407d90291e9a40bc00480111cb6409436d8a2c81f70a242a08f59001203ec733414f82ca1a1402281330b6603847af8db7206a2c3c004801120ee053c73683ff208905960018f5e82af11241728446829f059483b41338666053c34280a5008a01847fe900f1ffe0a240708f49161e002480481331cad053e02283330d0a16cc030800d0e5a3ff480790091cae0a2452a84c1251a3d22099c2770f823312050c59d0b32448a048c0910af90116050839300c20114136893503ce107c2459242808b02841c9806104da16a40f3820f03660fa4099848b16920112050c061004a09b403080a102ae0e7427181e70b5e0fa4245841f189e053c1204157814200940f18061002a079c34283e9126a195c38b8245026a065c105841902ae358c0cc82290372460c8b586b722f906e630183b523ba1adc8e8415793a222dc11487c123023f140048156832f005488a9105222e446487691110c0606e41f0847906be3df436a90fa82af476c25b8eaa829316bc94a40a183aa02843558235004a018400a8685126a04d43ee8149045227440ab81971a5a46b42ce91d4832f45cc2ce918282af47742ce91b282931f7488c9105222e43b42ce82890bb23df400481968143052401291d323b2055c03080151f8a0ad427180a082af018400a91af0b3a1a9c88a91db0bf6055c3429180865f0d84675826305cb11e4225854e83ab16bc2dd414983aa079c2d7860f073605245ef41d586660b9401286850fba24d409a85af03ce018400a835703aa16747d8800307dd07560f187dd189e22dc197925d03660004082810703aa0384324822508d21b321abc35723050fbe03080151f6200240994357a3ba3f1c144800908f50cbe3ee8015065e45cc1f18de8865f005431a832f07c6383a172c02503c60ccc012868500c2005417283ef06ae106620c91b10b2e46aa20cc59d0b32473a1abc935026a009434287dd1d4211341ab8157232d0b960f381b305c90fbe8b580111f2d0b96012820b05ca00247d14333804a400a197d1b302ae46b20f1c6a70d524772048c465088a11942bb842d07de02420abc1930e1d01ce97a87b680c30d4c342902b2092079c228860f126a01cc3ce8157004a114432b806080e7401449a8135004a078c30280730cae41941148107247e1364833407380e6064c8314073926a04d4228860f02360414943923f050213641998fd1091601cc05f42c780320514225832e808f0d8402342858ba60eec5ec422f8ba610620f1c02520a902de5f58bed113d018649a83e90b5e079c30481e301621e740308691016e1f0c3bc84130eb213a42ad8c19058d082e006800705c9055e12c856481a7155c43d816480c316bc0f38c4f126a0fa430481e301621e740304073926a079c2458073041616bc62780d320e608bc17281570291018634a80b7050a0182245c5af03ce4d5a243c605254509663078259121504060c981010e4d120e08b917a88f703ec756424f8b5e093a0d0c599034111ce6f387b722e911c68e087b71c11039630180e488a31a140128f55200a24d409a80091a8e41a481584511cc50b960f385af026704cc5ef82e500f601cc50b812e86670ccc127441f8b5e079c20f444d8b5e079c2ef442580b23e740cf8e42804b16bc20581e7004a23e220ac35f06c23832208c6e115e2171c70b402580ee00940974241818e0904060440d822e443a0cbd0ed1cfa065c8894407896a1bf2141c35f050643fa1ffc81907f10fce35186a922590fbe257804886db0d841b642a389222ea450441eb854607aa1f1c36109750f5e36b8c308143111c22480a108ba038a1e9c479089615b21dec3af19f60ede1f683b118750eae42b8c3081c7038c249853701810e762d4830087231aa4890437f89c22b7a1b8c3cf05820dc200ec45900390de61bc9244832b01740ca437d879209e21bccef907ae4b2c57481b106ef06dc5d3437388ba105a1b8c43906cd0d961af8365154504861b1812086df0d7c1b6c18d0ae90d961b2922c86af3ebc0048e9e861f44749658e7e822f045c150c0e10acd067634882a10611047e3548e1c822f0c3c185811703b2181408f800d037e0d5c09c8015033a0644731419d803e0054943828920d1047e0ec8117033a0db40df8139003e181400a83470ae20dbc08f80151cc50dbe8d084511d310bce59f8fd0833b0c2c1ab4117822e0054152415382a60bca08bc1d9002a0db40ce81171cc50db600a861686af00546d643539aa611c208bc3bb0b6a181408b434f802a4152178c0150a290a7e110821f053d047e1dd86050dde127c1788595023e11ca187c01520090c2e00182d5802a3d520fdc5a71f95076600a902a838f1aa48d041bf802a40620dac19102ed067600a903a8333460430191da82a721ec515412b81d2007c88d4117893611ca04dc16b023102065708d4e802b149c00a405b9ab240a2019c6df1a7d00c61e98c48802b0054013803100b6005419d841125aa172c24380332066045c821860502560acc83e80b9051241d41dc86ef190e065c0da40338136005496a848703b2))))) (q (q (q (ReplayFast.packedGroup 6 0x181425280e1029205fe3548f5e80b318141f88011001a2b7c27d84c117222d2c32b805882eb00fc27b80b2827f04fc1f880e10b5e195c2be85f90c2605d401f80b308f2130467183a10b3a166443a8873242648744618343204a0d846f68df1067a37ba0bacf931b160fbc7ce413f87e21634008800d027e13ec2ca857d0cae184c3608d8b05ca390a09fc5f913d902de0158065049e015c05b813f01ea03840a481750b3a166432b8f5308d2417408a905682eb417c3548603051204041aa865707c6465a0aec5e900a615f4305916e816f00ac032824f00ae038405b80f502ba16542be86132051057609f80f520be1aa42d7857d0c2645ac1bd8de8827f0dfc28941158e2a1b1c08a88c081eb032c0b140b78dfe01441658f9680cb015c015813f02fe0fc403282a520d20a2405b859d01ea418c59f906681eb064c41889c0816f0a2435486050aea05d408885d9020221a40e1818b016e18142ba887b0852104407a40b7a33a30c470c406580ae00ac09f817f07e21ca40dc80b702ba01942ca868282bb086c11088d702ba062c16380f59f4a002474c40b78372038439480b7045a019205bc21b044229c483140658c0a0fc442288b70aea29f454487e110d2145c27884a1098e019424c8421112e03d405b889f1862345a0bfc33320a904fe03e902a80bf07c470e402b80be00ac02b8ee11dd202d4070814901de16747768d2d1dd62c3c77340ef8c0a1a8c1149253116648fc41f8107026a16bc77682890222088c0e18bb4816b01f476d40679792142c219405f80ae019c02f813f016a1a8c070814902fe06b40dd85950afa03bc303822920ee05a4100416d8c6640f2077c61b1a5a05b46508ca501dd06ee30284a4835b181407086a3029206ec0d684a482ff015c00880e10d4608a40a481bb02fe06b62ce81a59eba2c3c7ac417f863218141f8925315e221145448a7d247e484c278800d0a2e04242508191093210841e28bfb17fa229209fc05700ce02d4070814900fa0fc46d28d591e9a004481283d707de40cc587902e816b015c03380e102923d6c00883f1208236cc83d83610c0204fc17a40678056038482d806702923d4c114905f02d20b6a033c02b00fa40a202fcee300ae02d4033906500be40ec30b860507e236b41b081a480bf08a41f8903b00be36b40bf88170212062c049902a82ff0d84434881910f630c41a1849d17360c8451d928b0742167422783b30a2e05fc63a8d03157505fe18a906280bf08a41f8805f102e04240c58dad06c20bb40bf81a5827e398a0bfc56f0bfa1284431921d10060c84757870b1d61017e434881910f636b41b08c311736200c1a183211476167460e8c210766017c1d0406780564152032c06700ca073438940b5801a00ac82a805707e236b473182e5069e418a015c24f016a00aa0b6d0451a5a40fa05ac6110a7500ae771802b20ca02d430b822920d2180c17e8e6282d3180c17e40b5848240aa015c02b049e015c2729065045202d40b48cfd02fe418c2ff819314e20424140923f163a13647e84169845233ec1d883af07da1854070890b1b5a05a474c81a51d6905a60c88310816b05b405a8cfd02d2461a05accfb07620ebc1f68615016a03848b68deb12160d848c583210b3a171c42c416d8c3605b40b4902a834b167461d417f8c2a28f4485416d845202d474a819f0212205c8b683ff1bd505a667d83d509ca18540d682970f1500ae127816902da00440d286ff06ae00340bf8229005606ec7ef860305fa393a0ddcd2d1ebd00ae0088f9d045200340dd80110dfe10947cf802b0eca2a7a0bfc0111eb505b62708b3102fe0ae20b4cee3045e05bc02b824f1b5a05a41ab85cd20ca08a40b691e705fa0034758416d9a5a41a20b4c3190c2a13941d78cfb02d20fb41d883d1075205b40eb82290212205c91f80e10fb2242c9a38eb51d6217fc26c41d7a3ca3acc65a85ff03ae242c3ea84d923d108be11d8f07001a08ba11dc24f1b5a10141ab9063049e36b4202835720ca08a412085e3001a06ec74a85e500fe00ac4ab8a9f0476022a202ccfb07a202d478384e502d233ec1e883b1230e3a548c485e5268e08a420743ef87e20d8498743d78b3a0f5a1f0c31707a61e4a1bdc5f907c50d5e2d7836704061a5434886651871093e199824e86ab195c707434f8b5e1cb2199c0e102c716bc0b142778c0612da107ce1f06c2468a02bc20f00ae4002107c015200a015e107805703aa01f413b8f51208e414c8138333001202cc2608011051240dc69d8e5e86670754107807d00ae358c7a89053204e002482782291cbe0bf625b819124b50b965158cd10c6109de107904880fb184c0ee8f41183e024c03e818880af083c13b8056848307740498c1f1e8201f428640578482083c0ea905320923fac270805715d2413c8268d2d204d030606084050635015e30c831d09c205fc049805701810906107824104ef41247a880b309c23faa120c20f1cbe083c12081d520a6409c12cd04f0c060dea120c24101c216a40294041833e0f0c0204241841e075412090531cbe180c35480e102ea16540b14241841e409c1078f5100063d4400886190126062c82490371b52412c7f5882907620c72117c6110b5e07747a0818f189e0bf2107c1170dbe0d3a105c4890b0e0de20dcc5af274506661e78cfa832f) (q (ReplayFast.packedGroup 6 0x43b42d086a9025d05a639c80f39ffe05a407990090bf6403a0a9d0b1211503ce0b485f901e600b40b990f5225e180488b8153211e06b40ef85a314821a442bf84d1137e2c6418e878707da10241d8864b06fa3a5c02583851ba9054e8918153211d06b61898b03081221343d2417d88860e1425a81f482e700b407981691ffa17e401580fd15f609240b990030bde17a47f14177a4d606820b9c3f10c0244941af84a1113a218c0e1921d2596200c7434169805600b40b48613186a03f40b984a5210614ec87d4173805600b40b4861302e6168c2f7417381fa05cc61a861302ee05f406784e1211105de1b2911082e730d42524169986a03f4874812f21da184429d9080825f0fc43708b4721de2bec878402f8c021292016c0f5005600b4266802e82232ce430785ab09be0c5c0338865179100be01785a101e700ac7fd402f805600b42d5802f01e6072c08891190c2215f4065909081e700bc01685ab21be029630885ee805f00bc01683f1014a072c0978111220644a40b983b901e62d1a097c111220644a434d912481e70fcc1ac82ef01e5029687390db21c61aa45a3402f8e7200b600a802d21ba442c017910d00721314882402f802a123486e402d81fa00bc052802d0072121c0d98039090e183c09785a3273a2ad4252412f887e4404893869b224500b687290e3005a05da052c02f01fa3fec0b780ef02d100be0528afb025e072c01c81ad0c0a43ec888911706be09244118d1b005d06b6097803901fa06b40d9c43f222d06b614f84a4825f436c87290e10d4e04bc30281778dfe437a097c6e115460fc423c879321bd0296052812f0c06403a097cc3501fa05a49049289241a1a442bf860721ce0a2408881770386062c581864b0f1a143a052c60702de04bc30180a521ce440c8979125039609241af9091184a2272097cc3501fa04bc0b4c1cb087e0444897412f81fa005486d85db097503f62d0859d21c903d680280152001035e0a080d681d71a7c25240d3802a409a050c0a10c0617fc83b40a1a06a17ec817409f813e1804137409f9c2a180c6f440578a6203aa023c59906be1a5a015c02b1dae00ac0ea807d01ea0294069812f00ae403c7ff8ffd05120384023800101422c3c80183f12006395c04f90088143000401581d500fa03d4052805701420fc480140a18d521b8405080fd0366070c0dc811081fb352488840a1851205a42ce80a1222e03f40d941698d52211408886232221011e0708ffd008e2c3c7a4800902d1011e2d7804707e23df46e7911700120d8473e807f0b3a043c08887d103864cc401040478d52011c0d680091efa361c7c2859d0a8506b60d683ab0373167488b83bb1d0906b66e783bb1ad5011e0d6859d222e011c6ea41ad875621146e740f58c22034c29d80f480cf1e740338446834321844358282813f0efc04f419393322892097c007025d039624380e521d904be015812f00123d2207ec1c301f904be1a7812f00ae00ac03e8169a006368472b8ffd20120fc4153403b807644642fd9112825f003406980f502171844270801116320c7420482b9079a0c6c07582f901b903d60158fe281df318c87b85fb21e1039624385fd21e10296052835b0c064462069c02b200902de3548eb6811b023430185ff234902368b785fb22e100ae07a80d3016e00ac199807d1dba023400085b31db63b8415480fb0e7238d2046c5af01ea015c01580d303aa0ccc03e80b71dba0cec04680e515f62eaa072c0570056034c07a81d5066601f405b8edd011a00040858b6324a6039490e865715f604bc24f80ef1c6d04be715822b1e110236000810b011a04bc2ce8f2d1e1a0ac479f412f96c6482445b9253241a21dc92e921d020a04d409781c301ca19ac1668f0a81cb3cbc78280e51c5d034e069805700560ccc07080010cae0524587807d15f608d40b483f1032635640d086e104e9064e069833300ae064c0708149161e05a432b8235016e2bec03e9025034206ea0b4c657005601f4000902913ce39840b4905e8327034c57d851482a72c641fb831c81a7015c05b802b066601f40a980d301c200042d792950fba41641f8902f050a399a069c07d02a616bc0018f5307e2034c7a64153a07e01f42d7800120720fc472e8153204904fe1f88a2a8243167445b40f58056000c7aa40b7800e00aa05acc610bfe180c86940658d52472202cc599024100ae05b80590056015c0328ee303aa03d405a8d79027e064c2ce85990cae3bac772841b1dcd064e1f186a91dd904fe78e86a9051213f478a858115f63b1478b8469020204542ce8f1a81eb0e4c09f4065816e0164015824f00ae16340328011256a1194006847904c603d43028d770472064c354810b1e7a2cfc08a419380ae064c2ce8ecd03d63b420c9d209241a389413b8ed281eb01f476140b780560194127805900ae03d46bf80b71e220d840c98f2f027e1aa425d859d0b323cb479486570b0204542348ec883270b2c764413f8cae2d4a05bc0111d91019677180598056093c02b8065016e04fc02c860507e203840c985950ae216742cc81ad059600fc059846908f213045c8887510e621e443e9213247e20fc48187c1068606e41078657022a47bc71183ef235106e6302828906521d1c0e187630d9e08941118bb7020d06b67a78d8307de06920c9c60502ea) (ReplayFast.packedGroup 6 0x3f4c7ec8e9d07da2c647bb403b80b2004c0b98619001e1a8c01d83b114ea2cc41f684c1013203242af8e4b07863e9204cc6a30b4207942fd8765092221a4904925315e20a041a2834911764a2445a91fb0a1a1b9424c87430386062c29092c1249e18a412482470422172423f88470d7100ee00780590026026415686ff1c963e946c98fcb07f200ec09e885903ee3f4204cc00f02e6168400986a30c36186405180c903ca17ec3b28a09054621a49048af10316130445d928923f6423437285f72532297431381c305020fac1f686730f5e4b04927874509da156c28883450692092409a85210932109c08c8abb01321cba064c61b0b423ebc7e98d9d06da0ac41b74059801e3d6c00280e1001e004c06481730c2601647d88d8f1f421f7c1aa8fbb04920cb47da93a91f7a147493581c5024d0166064800f002604fc7a985a102e614fc00786a307660ccc2d08173001e0b1c08783f100b218040b483bb187505a67d28f6700a23eba02cc3f1075629f40b4884500b23e947b3847909820ec47d3805106a1043e3098ec51d963b041b087df00a2200c7688ed31032180408742c79f520b1c76743339b1a35dc1dd833307e24ea442286011b390ece7258d671c8a38941f885431c7a18040288e52858f0eec1f88c3a827f16840b986130026003c09f8fa31c9236443ef86a3076904fe2d081730c26003c2fe86a3078a48242ba887710320a1c09f8a2b07da0ecc1fc82c71d890ece3098d77058f4ea40f082c6850f359c5e98e448193003c0b981ab0026062c3098f590d460ecc7d88e470fbe0d5414380c927523ef21d9c6a30b420ecc7d18e491b221f7c1dac2e51f8e0ed401d93a91f810ece2d086a3078a0ecc5e98e4501924ea47d743b3a7520eca1e2c6a30b4217f42ba8819078a2f4c3ef8fa700763eb21e2cd671b1a32346ca43b58bfa332a1d9cd911ace03246ce43a99faa00ec3ef8fdc850f0d5c7d88d8f1f6a3eec2fe828681371bfc0d5858b0c3203cc1be809b0ab62c644df87871102192a1cdc585062d026e30c858b035642341c3800503a60c0c5f9809a81e7134c079437ba53a3aea194c65f0c950b6e29d86f682e705cc36f832906f6168416d432986f605cc00780e1002a3a041aa41eb87263a040f5403380660ca21bdc00b06210dc6260815682e7002c0b98283802a0fea0b9c17304770c442c5800f161e0d520b9c3fb062205cc00a800f06aa08ec1ab4173800a0fec0bf8283002a16840078fb11c8e194c7de81731f6d03367df80cd1c950dbe7bb85fb1ee10da630185ff1fbd0d6e2ba836f0dea36521abc59b0b423ed21aac59f0cf900c61dd803086a7167c2cd8fd6868721d49098660867b0efc92992092476230c906840084eb09d4530402f8d4200ba199c3bb1b2a11f46bb43318b0a0cbe30993a48653180c74642bd8b460af498643178c224e9218ac441080e11da17fc2ff1ebd02ee05d8144862300140bf42ff96723d7216ac0131e9d05fe009817f05fd0b4630885a3250902ee05d82d082ff05fc00782d505df003c7a842db801e3eca0bfc2ef05b60fec0bf832f05fb003c7a3417f85b6003c0bf42db85de0b6c1fd82f5001e0f8c30286ff1ea50b6e00782db05fa359c04f8d8b1b3a36441dd8c811b2a0a2410e8481108a0fb40e183131b2d0bf616d800f05ea0bf430186051f910bf61f183fa85eb003c7a642db85b60bbe0078d8285b70b6c1fd82ef0c060ac40078f7685df0a141fd42db801e390c0078d8b07f6003c16d82b11ec90b6e17282db1f390bb630585e914810a16142857485cb4bd41fc42db8c160db2100d0530c02411a0b9c17304010b1e2d1867f0d7619e4526832b00f104de09b83b522d50b06822860320490ae6816860320e10ac62fc8b19063a0fb41d88e96855334dc8144251827a0942153d0b90bf642ca0a3ca75028e10dc33d42a5a18617ec85e429f9fda18046e5428586f61bd2141c5a101a509d62a9852b09fd09be6f985fb1bdd09461b4843d0f66200a10fc81910f603da0bbc21f02ed093e10f803082ef05dc62440f7877633a407b423d941a13cc594423b8b0a2ce211cc3ed0d022a0a117cf3b22ee17f48b9422d827a0d8c37541a389260d2a0acc1a302b208f2110c5f3150a00d210dc8571665083e09c8e0c84070c4c29c8b0284030a2466141f58b4241220ebc59f03ad07c6308937083d7123c36f846c83af16848e2410b801a042a0e6c0150905020618c8080839716141ee41bb802a10320dcc0ff022d02c6058802a808b011401541b386a600aa030c0610055006e2ae801a8123184c2c689c30ad20242016c02d1dad05ce9418b40825f054c097402d805a40120b4c3f11511054e20486910afe18445948a0d097228141e48d45085504be94c80b90a5e16f2024c371009103f62d585ee818718442d5857d0186105c2b183c704f1030e22c833104f101262c6846515be15f421782c10092030c95a402d805a00447a440f388124a62052c691040500ee1b18250805b03d401d86ff0076133401d802d014a14cc87440a5807614cc052803b005a43d40728afb21de0d7c136826307a633aa052c02b01fa00ec016853321d243d487683f1025e1a7c879839b008e43ba01dc169014a03bc01d825d02a50296079802d014a047487440a581e616ac05280f3005a00ac08e90d921ee))) (q (ReplayFast.packedGroup 6 0x42920b2c0111ebd058e3018db70c060592044c1ef0112009401580050366058c13786031c4106ce0ea81ee82c702240f78163004a00aa0b1c08903de162c0b1408983de02240d981f70c0a362a0fbc205000a18140588f94836707dc3028003013e16bc91581b30162379a044c1ef011207de173830b045e0014058408983de07dc1018088840b0054002806084070014022408983de07dc2fc809f1c2616bc0ff8061005606cc5209295073a0fa449a8e01011238442c48245026a37d420a832283ff16bc91541f78252162c0028149013d04a62d985f900c200ac00a857d0162358c2e084a707d224d43ce84850712097c09441efa02207bc0fb401d803a11120fbc605202d07be80885ff0c0617e40f781f70dfe376a0fdc6ff033244fa0fbc6ff00063e2a0f7c6df1bc645748b391512146001c58c84e10bd20c740b980cb228e0df41f683b11d3a458c3488243070a17b425a844283d717f489c41d38b421ad20cec01f00623ff4081c031003e00b41c981028097012c00f8031005a0e4c0ce810383c2040c2f3419d8096050600f80311ff9012e0a08d59038a18042fc83930062067407081d303de26fc0fd804b03ee18042fc83b1072e1f7c0f5864d0d0207fc75c80091fb107fe09d861e83d7062c0d88eb91d7a0924792404b8c02012c1d88309036239b2025c5b700620e4c30081ef137e074c0f581c303be012a0fdc031072618040f789bf0bf2074c1dd81f783d6070c0ef81f7009703842fc833f0b464e74026818b00960d64190932d10b2084c66441f7906a314a026c04d0c420c220f5c031072618040f581ef84da432a0f5c5f90c02074c07081850312062c1488ac70fbe41c40f4c2030f4a2c0a0f2c2910f49074e018900e833b06741c98200838b18040bc419d8062045a0bfcfd3002246820bccf5f002241120adc13b02b505de2bd85771df505ce20484db147105ae2d1851482d3180c45b824905121f0442186e30c39056e09c8e0482b300c4875801f22f101ee205807a828f2ddc84c4145a2b204fe2fd915c821f0784537840b19e22bda076d08d0cf608240a340d1837e4052066c4690b0203b408a40c1882e0dcc231823f06d6298205dcddf00063e3a05cc56f063a0edc58c40a9862605e433c406d9b4e00446c14041878601b402040a3843e15d204dc5f508a5026606884e10181022657d8e0c810f399c0438db080d72bec732405986fe3d1a02ac581062d006e3078b390b564de43ce85690b12019c13a830709c6121414a84030112006c03582e880773d24018c00b0062015402c81ab0dca423401d858f0c160264051806e813300ec018805900aa046c045851480df074c037408b83560014372860b1a9a1bfc04580a9060a0c0c5f9877d04662be42eb816a80e716fc1708a5680b300c436f8005001e026c1aa8031007605fc30c80591f9a4a142f48f7080b3016401882d1007501660f7800f01360d540bf8319006200ec2c7807316ee01647f74073801e0d5468680991c8e363c7da8fbd078617ec0394099801e3434018835502fe18641ad85fb06323ef472983c30131026e01d80310b1e3a02045c5e925090156018803b05a200ec018858f03d60c42018c27f001602e401d80550062169c341808b0026026a045c055007602e41858015001e05fc2cf82f2806301541858015017200ec007808b02fe2c840098027017609247258d931f9600c47d240bb828a3eb2045c0b90076163c0078b0f06a5015605c803b001e02ec009808b0136003c01d80bb0172004c04580551c8e3ef47d083bb0d5218040668fb280ab003c01d80bb0172004c0d5860d0b1e00140c281c300aa4a7429f813f028a09247258d9300623f2a02ac0b9017618340d58187050206140e18005002600ec2c7800f02363534087813f02b2092414d92c1044a074c32f882124d6046402a86cd03fe20640d0844b076231ac18f4159801e004c00280bb017206ac30681850386043c09f803b0b1e2c3c0a2ce511fae366c1288ed0827f39147d38ec5045a3632087c0b9017606ac29f40bb847602e613f800b050607a4009800f01763ecc09f85150b420c44007810f017200146c940b98bfa02e4172413f801e392a087c00f1f4902ee00980bb05dd0336007835719d902ee01d858f0b420c4419780050b420c4401d85fd0b1e003c05d83bf021e4a74066410f8b4217f400786a70492043c6768fa6821f16842fe873108ce3632066cfad1fae366c0bb8c808177003c2d08e451c9a359c14383b9049d02e635386a91fa221bc7e940a38b1e08c40ad8118813706ac303858f0d220c240ce82050aaa10d456a80b8811706ac00c80bb035609c43578983028900ee01d86df001600ec0b9800f0116004c04d859b002a3f347e5858b055d026e007803b002a3efc009808b001e00ec00a83e7061605cc7e68d931f4a06ac3068fef00e206147e981c30c020e640fd80cc8117186c007803b002a0c2c0b98e4b1f7e3f3c6c983bf05e216140ac80130b4e0f949598613004e3f4c0458ecb0eca01fc05189708077002c070803b05dd016630c84df25664a64347920a807700ec0078f5a8077001402c803b0736003c0b985a10026186404d8fa51f9a364c7e586f5035604f44108b8d2119026e00781730c32046c04d83a91b2d03261cd809a8077001401d40999f5e) (q (ReplayFast.packedGroup 6 0x44160806315f640b203fc6df00f6007c6b0808d18ea3d34004804d00f6007c7a6801105820d8463c81390ade396c03f8a0301e2008416981c90f9e1f34408885910c64e2c4d58b9b064230c4330819b04b6125c27a83c107ea214a046c04d00f6007c30186251ebe0024736407b809a005c018802d011a013c03d408d8112012e302804a811300c4801407b80623ff43018605201e058c801405f809a005c239860308e1016e026856f06e900f601285f91a9604ea01cc17b035e29d494c863f03a100ce7cc860520a9009601e802500662ddc019873b007900ce019803d0bf2009401c80d50a76051201cc03902e6022201cc1dd175a024c286884d053900ce026856f004a00f42fc8033092a017c37a805b006200e403d853b054d01ee02d8031007a00e4012804d002e00441b7804f0215017e02d8015006200f401c85f90a760a9202dc031007a00e402d86df237a17ec8db405b809a15bc01e80250bf200cc24a86f5006200f401c817f0bf646740088fcc806700c401e8025009a005c027802c804b00f402685f90ade016c019807b004a00c401c805f0272023437a809f902e20849c581710245009603d8025009a00cc02d85ff0c0600f48b3914306c2456408883e122c901ee012805b0bfe180c01e807b22ce3e3c07c915880f7016c01e8031007200441b4405f807a00c401c80ee8067016c2ff803d0dbe00cc0b181d52299016e01e86df004a016c0ac913280b7016c01e805f00f607c4046407b80be009402d803d02c64de4898405f80be009401e85cd009a15bc0b183bd2125017e026805b0b4600f42fc80b90b7602d2012c05b007a17e401284c90055016e05085150dfe00f602f805b007a01ec30281ea80f7016c01e8f7e80bf075406b405b80fa00f402d80d7013e055202dc07d0bfa00f406b915900a2055201ec0d70062007c072803d0059013606c805b02de0134025804d020a05043009022809b013402f80031ea5013602f812501da00c403d802d020a016c2fc829f03b600447058df5002a380402680fd1c190136076805f024a17e402d803100f600b407087df1c2609244df81050ade168c9ce8e11009a08a40c581f3021204d4408823d23f60bec8fb81f6824b03b402d816f009503f61c781a081db050402f810503663762049c13b012607740c482f70b5e3ce43ae40d9820a017c06b40d5a14617ec84e405f81da036406a805f00b604142fc812f1bb503b606c80d500be456402f80d901aa041409f40d981aa016c08285f900c203646a5809303ba0224286855508120bdc0c940d580b603540c7805f1b46017c13040d580be17e402d810501e6022480e805f0bf2016c08280f3011217ec8114089811216bc04981dd0a1a0bdc076884d034e04b43d2405f80be051a04cc0e106f5017e01880fd0132035418c807b0dbe04942fd805f005a016c08285f90ae615bc7db8fcd0cd205847ea86ab0452168c0708e8106de3f7458c831d04920ff41d883eb03e60e341a58135044211e41ac81d30f71026604c81250bf603f47ac4099806201ec09285fb01fa418c04c8ff282c33f541c18fda828f03f409285fb1eb2004481f40fd81fa17e402d8105028d03f62fc80fd0062016c0b085f9020a017c00386df00f600b40be8fe90cd23faa0bec0f3006200b44df8b19019617a418e8d4d0c4205f40c5863f143e070c28681e50ced05f684686650c9505862fc805b020a017c03785150a763fc20a3c05f025f1454037c12f0baa01bc0a5850c825f06b40378161025d01be0ef857f032a06bc03786e480bf00c403d86df005a016c08285f9028e05f40b5805f1c0619a47798df682fb00c403d802d028e17e402d86df024a17ec0be8e070cd237ec0088d9682fb00c402d80f30bf201ec016814718a621a41be817d0cd2369c1b381ed07da1b220f6c3cf08b2050a0bec6df1b51051e2fc81471c2e14ec6e1414795f604942fd8e19024a17ec2fc853b15f63712092c03100f61b7c082802d00b617e40928d9d1c1200440f6800915f60352092c12502fa051a092c5f900b600c403d802d03de04143348f5f20e241a40798ff90132049406a41ef8dbe041482941ed9bfe19a470f40d580f604140f6801100b617e483480f301aa3fe20f6c5fb20c617ec008805b00f617e40798ff301ab2c64270831d07fa0c6c06a83ea82fb0044082904482972c0c170817c80f701ec0f6814b03dd07a617081e883ef2ca438c81e883df01ec7a981ed80b617e409d810502de1804025902280f7016c0828ca714de0784205865500f5076e0828d3c836718046f1417d8afe2c3c0f44147820a3d7a09dc13b005504160a0810481db3ce40764105820a058c02d86ff028d058e0188038820b04140028141020a00c40078d8882ab42742fe8fec828301f402d413b83b60112082c05b0d660ad40288514813f01448a940898d0a00aa02dc08900b6050430280310072055202dc16300b6027c57d8104824b13841be824302f904162fc81b30a7602d204fc0a10366027c0b18c75011200c47fe82b90c3600546b0806386be04ec2fc856f18b6063492e926b117e492c0828b37024a173c2e8825b23720aac0f682d3083a018a0d9c163205505666b28158813f027c0b18deb000e45b204fc1b3013e001c09b41b382c606cc6f280111b1506ce2fc80070a76) (ReplayFast.packedGroup 6 0x14d41ed8176809308a47c48705203d006e00d80130022007c7a4401b8b12004c048801b203100ce19d881d0b32458200dc589002602440cc80850066006c02440338066020c80b40498022098c22c93ad19d6005402480e3051e003406e4091861a0112042c01500223d42033d14b02161f7c8a74059802200ac80f8ed9010601647c893791f1a166459c830700ce11e42608104810700ac80f8ed90e42165403ac6a302f501662ce80ea809300541318ceb01461164249402b8026003402480111e9a00ac1448075076201640088f4915be3d4c71d84c11a7101d60088015002601d40588f5080eb4ad456f852b08ca163419c84ad002a124c95a84650b1a0ce456f80130056004403a815f01060e043548f491eae04447a54075a56a11942c68339095a2b7c295805900561ca427580750a0a35f202cc01100b10126008804900fa3d2a024d2b500561ca404889c3031e16342328d13085a2b7c295804914de14fc0f0880d066a18f421c867a809301240c789c30b1a11946898adf0a56001c008803100561ca430980910efa10b400a846d005a056c05c823f07b21a4c0a184390c9a02140c582fb0f4a19ec0e18a1f1f6902e6394858d095a12bc19c86cd066a08943f481c324f501260c789c30b1a11946898adf0982001c018876300561ca43098049002a11b405f83350a7e1fa40c3802d03860a040a381e3017223f448391fb071e083c0914147802200540c789c308da051c75f40bf831e119456f852b00561ca404880151dfe050a042d2bd0cd901d601587290b1a119400a8adf04320212015c0111ebe05940088075002600ac7a540afa44e02fa03ac00d08ca098c56f84450d5e1354057826700ea0ba2057c58d0dfe119419c86af059e02bc56f820d04c61354174416588ca0044018816504c6007c7b0418f8b1a4a72073c1e100f219ec2ee8a82818f1d8c05c405d8c261fa40c3828b00b9028e26b80e7018d009601280a2831300940fc417f804a0a120bec025067905d60128174824300940904047804a011a075c02501d505ee01284a482e700941f74171804a06d20b0c0250975057601291f482b3009491a4155804a08720a3c02509f50516012922c8283009436c413f804a0d1a09dc0250d7904de0128340825f009426c4097804a025a096c025221104a6012896a824b00941354111804a09f2086c0251649042e012846e820b009467140fd804a457a07cc025190103c60128b7281df009442240ed804a22da072c02511650366012925281af009490440d5804a2f5a068c0250c550316012839e817f00941d040b9804a1d1a05ac0250e9102ae070832e814300941d5409f804a0f8a02bc0c500ae02fa049c0250b42086a03fc0250b42151a03dc0250ae9018e2da922a80b7009497b404f804a2bc2020c025033e0102026c581065d012e2cc803d804a0d92019c031003e00b2012c04d007a00cc012804b2292012c0df4033809a0094019860100960054027803d22a1013e00a804d004a012c0289097007a013601280330c0a07648134025809e01341b0803300c60e5c190885911720fb402d833b0c0a0e4c02580250bf215bc808865b0b5e24d40f38135062619e45f1902c80c7016c026804f06c200cc302804b004a15bc6148c310896218c91f88ab1ab2404400c85af20620e74915902d16de3ff202dc0630bf2016c09d804d009e0d84019804b004a15bc72c8ffb0776200c61d886107da0fc492e8ed90a7e07840c583132676406a031c06300b600cc1c98025021a0ad2031c0330c02012c2fc805b0276408a02dc04b007a09ca027c04f0162013c03f804f00660e4c012803d069e04da027c04b04aa404a019c07b00c60054027803300b6018c00a808d801e018203dc6df00c7018c7f6805b00f601fc37f806080ff07fc012407b80c601ec3018ff880f7013c7f38063809e018c03f807b055101fe02d804f004a04a4022407b804a162c0a4805a80c7016c01285f900c60f3c009831d00c1018e027806320921bfc6b04063809a17e42b7806301720ef4815860320d1018e16086ff2075016e02780630dbe012c80a804b00b6404402586032045016e0258fe500960094026856f03321bfc1de913e809f013c02d40638096405a02dc03d009609cc7fd404f809601342fc80ff0276405c0688f4b0022404c7f280b92031012e027805b0022012c7a9405b809e01ec00f805b00c6080400a807f0c02415203fc07b003e013c03f4063809e01ec00f806300ff012c82f4063809a0d84027807b027217e42b786010c0640a4642849510d21f4440c8c310cc200840118b9b0642147c251897d17a202ac11b826505b1016e027807b003e071481c404f809a01ec2fc856f00b6125402786f500c605bc012861b01c23fa40ae903a80c701342b7805b00f617e424a804f003e21a4012801106ce28dc1e783ed07fa0d141ac836302863d5c235827a809f1b7c027805f9ea2004481b404f8bf2016c012804d002e013c105807b0ade12543e886df02723b7c72f843d15f6412a02dc6df00f6007c012807f00c6180c0498819011a3ef4793845511f2004475283b1232a064402f805b03863a42046c063012601342fc856f0dea0232049c04d00f604e42b7809e811b01ec00f80630c063d7c00882c080c71b7c63a807b003e009430d8d611e9a)))) (q (q (ReplayFast.packedGroup 6 0x2bc047818b030a070c960868b08c2415a057c079015e02d41b08fc50006384205ac06300f2022400e801f09520584057d0390112018c0088007003a04fc09c8d90814f044400e40898112007203cc079002a411a028c0510039022e00e803101e9020600e807d827204fa03cc25d002a3faa028c0d9058a013a023c01d0c32058c0e3866918bd007603e801d203100ce1718f4a803b005400e9014805f168c180846103d22c0a00ec0472026014400b80630066405c0178081003a111c22480790806104c2ac4079888e117c0f0853f14de0adc015861300f21d3c03b829900260cdc2a68177252901e63ac867b0c7a4c7200ec1e114de13043aa801d08f202141f68078810b02bc1a4407983c229bc0068078803b1d5400e800d080601e2040c01100c600ac80f90230d4203b492e807b10d2035c9448033202e0144017853f031629bc14081e1002e270c7c683632676021423c84490982095c086808b0f1a044c03cc67b0656016605e8078805f00ac80f8ed900b200bc8114051808e01446eb80111b11014602380072025011e0318047013e011c1b080511db214fc019901702ae13040ac80a701760202053c36102ae130403ac0b90641011e0288ed9008e000c29f8033202e029c6ee835f017e37340d48d6d016a01d205fc07501771aa405f902280eb014476c80470006029c6ee853f0066405c23380f901760eec03a40bf81fe04ca053c0470006184c2d1939d203e02fc6e686a3014d02fe0078046814f184c2d1939d00a23b6402380030a7e062c03180ff13ee0352023c0511db229bc29f82b703c2184c0318033202e011c2d180a7017e36240028001015239041f68128817f184c2d1939d0d46407a053c0470c26168c9ce901f00a23b640f080630066405c35180a117a60fb41898f8e808f018c023809f008e014476c853f0066405c0538001036237742338dde814f018c023807b103200cc80b8f8d06be200c7204047808e0fb47c680511db214fc0c58033202e0d7c05a80a70342055c92e84c1267602044b980b990b621dc06240a78066405c0288ed906be02d405380011b11029e537853f056e07843098d6d000a01dc2a684bd0fbe029a05ac37102b1029e3538e92810300cc80b83b9011639ec0d58080811706a40d890e2808f00cc80b80471f1901d60d88d6c80a3018c019901700a205d403a901e80a300cc80b806302f600cc80b83f1008e00cc04580511ede0cc415a408b823a04c2031c0e1159100e602a8f6e8067032412080390dfe408c008800300661384031808b212a1aa404f8dba80c7022c1208039006613840708062811700e401984e10482005484b40338c320eb401c8009002200cc52e83eb01e6156c00a80c1034608fa029c0f3079609e2019c2410066406201cc241203100ce0198039017100ce2ca8d4d006500e612086ff20461aa430c807b103200e40c58053030e0bb41c382bb17e611d201cc03904821bfc81186a901ca240c30c80d5011e089480f80cf1482161c26084d301160f241b58a750862085c06389848117116c36684af088900e6045802d0a7e102c653803914dd023e11480d480a7062c04780530c32061c0c287bd036e0ca2047c241203e1bfc81186a10066095404583790c3215dc2bf80cb016a03cc1be855b23d602fc064845d088a23c407180a70316061406e808f0c6e0e8c33a40a781aa089405380df01b606bc21140e38a0600b206eca750c3206141bb8186819309047a540bf8ab6111c224845d17fd02d60198241203e02e412a86ff20461a8430c80cf099613042bb857f04ea0df42b18373082e112c18a80f10f1a0ec40868a75050219cc28640338172090437f9023203e1a8412a80150c32165405f857f019600cc079837d019e12142ad856306e647ac2608445098612d418a86890f1a02d453a86730a1a1e4414e40b58c320ec432284bf030e216c1409289016902fe2ca80528173090412a86190a764252045c2410172022c06440b98482003c7c54033903a00cc8a740a38d4a05a204ec6a1039d01be308806e81230b6c63940858b320622041c083013900ce2d08032810700c480b40738d52073a038c6190d7d019e01886a7186a067488b40638b3a3a0485040499ff602c407a401b821e00b200cc9a70032005403880190676018a00cc06700921bfc00c804904c633ac23c801b0062007c0398fff089600c42a5900680e700c4800404980ce01cc038804880e7019c038801919f60ec41d783ed03f63a748ab4071806204aa033c11b0292162c05880628033019c0388073010a0064041408580c6002480f86a30106012c07093a91f19020e0048f8a80e700242718f8a80e3006c03380091f0d006600c8ceb08b6020a033cf4b001e396480b80e11ff62bec00d8067203e01c47c382cb227d019e031801b0d4608a403383bb01f2455c5878033028101c600c844b0ee6018c1dd832502ba216c90e84c1241a04bc52b8281052e05c45e4913a80cf315c06a818b032201c4898406380ce06fc00a806300c1019e0ea8049a292012486e858b003644f430486ff04c601442718ceb2456405c22591330b2a002c74583bb010a407c2df80730a6a1be453f914f0d4e019a042c6a30049012600d913d22921bfc1318051202e112c899804907be3a2c0048f88810718243b98a410b7e) (q (ReplayFast.packedGroup 6 0xa4008803b01ee3a0480b40299a6204848104025a4ba1f044a2821702e1003600685a101620054014802500120044015900b1b42395c7ff86a306c205fc02d83bb007100ae00f813f027236cc6db809d1ad100a600080031c763d247ad81910d46023a006c5a1005200340008f49003e38ec0398f5e80531684058800d004b3d24014813e801b02cc270800b805e00d4006802b004a002c01f80b3001e002423c84c101ea000c0248e571b423ffc1a1812c801700947a480310b1e3d2c0a48f5f001600ac7a780151ea21aa40258f56804b00ac00a80ff004a3d440588f4b003e1b2c2d08f5f1eae3d3c3548afb16ce3d62012c2cb001202cc26080ff00560054012803b007a02c402280fb1cbd00f672c81fd204500ee81b80b12025009605984c1007e11e401580150d9600ec012903702da05e472e85a102f900963658015004a397c0fe9052804b1684042817b013e0fb4012403b85661aa459f80cd20e100962d0802502aa2d9c0358e270386021a006c035005e00ac003801500763d341658009001a409c80890351cb616843548140807700ec00380150162409a01dc00705e9002e32b802b002a00ec0058447088a135c0e5871b0925002e0a8814d0b1e001432b802b000e005422d82bd11361b0c468811904a6002c17c81bc807705342c7803a806b001c01a902880770b2408a84b304d100d600a827f006a00e680b90030106411c7a9905f0b4200240398e60806b09fc00a80b1208d00be17e82b4801b4094003c02f00c6003401a861300a2001a01ac01d005e007c0c186a900564112006c613006a000c01c801d005e007c00681830d5200f40269070801b00bc00680a71eae0e0c7ad4035805e00e40318035007a01340408dae806b00bc0068063010236ca003c06d000e000c7a7400d805e018c351822901b248fc01d800d000600bc083802f003a04e4036400d8076018c01786a301b248fc072883f0452007401c808f1356062c02c860d001a014c124807f0446070c0c0400d8da60034031814100f600d4004809880b31a8c0178063011e062c00e80d9247e08a44d5803b030a061c07081c305020a6c3ef8053800636d201dc063005e1a8c08e808f03161fa40e1801d0d46013c8fd8953024d00e600e802f003e005401c8fbd0d5200ec7dc804d02223ed201dc063003a00bc00f801500723ef435480ed0c2608a4047838f0316061c7da80e10fd20a045e081c305363eea01cc039001a018c00a803b0282139a01dc01d005e007c00a86a920a500e600a805e806b21ec40c82cd001900be00e8031005e00d40088ffe806b00ec00e402f803a00341c9816f00a600bc0818034805f0074018802d011607845378053005e4b2c01c800d00c601ec40c8e3f04563e02029c01d006200e402980011b0e0074018808b00720034031805917a63e0a02cc00d003a00c402c83b902061aa4894405981160d840ab84c100ea0032029c01d0062022c309802d03c21e4429f8a6f001a018c0e08197040e017402983611d2e016c0ab83ed00b1017600e8031005a14fc30981e10f220704103800d032e018c03b83ed01de0074018802d011600340cb853f0c2607843c881c1040e01dc1f68e9d003a00c4016853f072605bc08180670d520fcc034912480a700740188d8700730074018802d0116184c0f087910a7e003403180030012040c01c81c1032e081c10480e707da30ec6d0403982de007400683930062022c0818035005a0784537802f00060024031807b103200e46e9822b1ad500e60b7801d001a0e4c0458103006a018c04f40358062019c59f83f2801b00740188089003600740448163006a003401c823500560d3201cc00d006a022400e81630072030c1d3400d801a00e60448619019e138401580351fd1003601c8007011200e4031800d014e007400880310c32058c076805124ba1ffc6ca8d67021202940cf8d96807300d40448619003a018c9cf8039014e03b4028925d1ade37f46fc8229027e04246df8135033e2c640a98dfa8073018c0448035273e00740b18003014e03b492e8fab1f4e3914114806f0212067c7d440358112043c03c801d01121864334806300ba024c7f8801d00c601e4044803900a6017430c8093027e04d40708071012201ec0c6835901da210c02788e31782168c2f985f10e0e2a144c080351b8e3724114809704921c343744093809e484c58c831d09c20fb41d883491a5603c2048c01d02c63fe202ec053003a022430c81630121014e0448619019e138403c801d0cd201547f8403980f2007404486190cd2014c06784e1001200e2029c089003a18640b180910112024c00480531eb6168c03180790112186400e807b031a0d64076925d0452023c083818b01c204d484686e5178217cc0e182810e3a0a6c02e8f74812701e40448619003a0de433483190062164c836806300f2022430c801d0cd208a4047818b211a1b940e18281053600243ef8fd68113018c00e80310112007c04980af095202ac05380b500123f0205ad1cd0c8e023a057c04d00f202240579057007b0074031803d03424974935924b042a30fa057c5132071024e0578587161e02240578afb016a007400f807903c6024c23c803f014e3f0205acafb015e00ac03c905706be40e2057c60d003a022400f807900c612a402791fb014e) (ReplayFast.packedGroup 5 0x4c00586df002e004c002800b0372415200bc08b0027001400e803106760d84010801b005a443c0f0816b0a7e004c1f68a83002e0eec1dc830e802f0014340818b002e0c64018811b026e4474189863f22360e2c0b3813d1489004e002801d00620084016853f0036443c1b0801305ba218c90e928b223a06c473f83bb01f90086009801d0272008416e80a110c621ac91f926b005d008600e802900420d84019832109ea004c027881113561ab409c829300461f44410802a80430d8400e802900660c8409c92130f9e47ec599802300422acc24b851f006a25f45e88236806b001464540338272004c42c8861103247ec92e807b005f2acc10a89aa80530d84009801d00520a3409c8145173621648fd802b842a2aca014c00506c2004c00e8031003600b488781e102d614fc0c580291cfe4b2c88e83b9026e08e461d4029800a0074018802d0a7e29bc15b861302d6078400d910f06c2004c01b83bb063e03f442c83ed11722a0c0548681012a446a00cc0052055004600280111ea90056002801300223ecc01486df006200440a74013800a004c2d080111f15004e002801300c2053449a800500c2004c0a6801511a24d2c126824b00560c9c15b82c3003100ae002851b057e006602b8fee802b00142ce90668027001400885991f950046002808d000a004401480310026006418580150056007c08b8e0b239204e4338402b806206ea00ac005003200a4018801100120052009c0110dbe00a40188013039a0042014c1bf0021006636f8010802b045c75340138542004600281f5001b001480c400b800a4122003c35d09f2026a002c015000a00447a84005802600d4006800f001a0b54015800d01c2001c7ac80050d521a9c17f400588ce3d5c002814d1b0624d40b98ebe800f001c7a6802b002600a400680e10c3600647af86a90512002c7ad81a50b5e1674092851d000a035c434881910f61f046c192890a7a0d841f6805b072a10ea015c00d006209ca009c0110dfe003400980e1002a3d447a78f5f000a1aa46c1817f0b3a3a047ae40299e8e0046007800d802a00347f5800d1fc6003400880e11d020ad2008c00d000e3f9c00682b50dfe02c4006801505be004481181d721ae0924076813b004a02b2008c00d01623f94144800d05be168408881010022433c57d90d080231684051400d802a00347a8800d01ea0044014800d0012038400a8e5f206e009443e886101ee411c2f484e11a1e02cc12c90528053003400380d2801b003401480071ff900a601485a1027e04e4006800705d500a600680b1000e4042006c0e1016200347fd80151e9600cc012887d10c2))) (q (ReplayFast.packedGroup 4 0x34005800500c1003e009800b801e002a009c0052009001e00280070749002e0028f54800f00640098005003a046c00a80210036008c01380d9118601ec40c87d90062045c00580a7000e04fc09a80291006005c02083591e6228347994029800a398a003c021003a046c00a853f031603540478227000a062c01881170016046c00a8e6300f620643ec83bb1006010c00380f0804f001400e801f0236005401891ed18e602dc354811701d2478c00587150b02005c09f8c2d026a14fc5378b2905ae1422011c0050002008a00dc021004e006c00286168037007408d80150c260c2c00583190036029c06c807b005606341ac88c3247e00b40018005003a007c0378e4b1f9a28b409a8028805b00148304029800a038400e801f02d601bc2f886811cc600a4831402b800a4152013c005003a008400f811f004e382c002801d0236005401080d9118601ec309816b0dbe002c053818d06b2385c6b9813f01c204d42f88a0d0d023864014c19f07860342013c005004700246c94021800a0074018802d021e443c002801d006200b429f8a6f056e009c00581e102360054309816b02060e446e880011cfe0eec07c911b0152052c1f684568037001400e801f18e6019402a8046802f00141f8801d003e04a41dd8e9d18e6013462f40138032) (q (ReplayFast.packedGroup 1 0x3c0028001023e38740768d930f82002413b8d72800300040088005001a004c07686a900063f4a009c00f000e00140128e62801b002c00f800e8017) (ReplayFast.packedGroup 0 0x7800b002201f40068011000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39733 : (runProg 6 (evenMask 217) (s39733,get4 s39733 0) p39733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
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
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6271 := (m.poolC false [10, 51] [63] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 60] [63] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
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
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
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
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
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
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h66 h75 h89 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u10 := (R u25 (R u9 (R u1 Z414 1) 9) 25)
  have u11 := (R u25 (R u9 (R u1 Z420 1) 9) 25)
  have u13 := (R u25 (R u9 (R u1 Z423 1) 9) 25)
  have u41 := (R u25 (R u9 (R u1 Z426 1) 9) 25)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s39733 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3458,(R (R Z7311 u11 11) u75 75),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u96 Z1235 96),Z5202,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2010,(R (R Z6038 u11 11) u75 75),Z2010,Z2010⟩,⟨(R u49 Z2698 49),Z6848,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z377,Z3677,(R Z7399 u13 13),Z377⟩,⟨Z1466,Z5418,Z1466,Z1466⟩,⟨(R Z2214 u11 11),(R (R Z6260 u11 11) u75 75),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z2840,Z6953,Z2840,Z2840⟩⟩,⟨⟨Z894,Z3869,Z7529,Z894⟩,⟨(R u96 Z1647 96),Z5624,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2375 112),Z6464,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R Z3048 u121 121),Z7101,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z4916,Z7664,(R (R Z1089 u69 69) u81 81)⟩,⟨Z1856,Z5803,Z1856,Z1856⟩,⟨(R u113 Z2550 113),Z6745,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3204,(R Z7209 u10 10),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3505,(R (R Z7330 u11 11) u75 75),(R (R Z164 u2 2) u3 3)⟩,⟨(R u25 (R u9 Z1273 9) 25),Z5312,(R u25 (R u9 Z1273 9) 25),(R u25 (R u9 Z1273 9) 25)⟩,⟨(R u48 Z2041 48),(R Z6075 u41 41),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2749,Z6877,Z2749,Z2749⟩⟩,⟨⟨(R u66 Z503 66),Z3759,(R Z7421 u13 13),(R u66 Z503 66)⟩,⟨(R Z1517 u89 89),Z5442,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u48 Z2254 48),(R (R Z6289 u11 11) u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u49 Z2898 49),(R Z7002 u41 41),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z945,Z3885,(R Z7551 u41 41),Z945⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5698,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2407 48),Z6560,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3100,Z7139,Z3100,Z3100⟩⟩,⟨⟨Z1121,Z5015,(R Z7753 u41 41),Z1121⟩,⟨(R (R Z1897 u5 5) u33 33),Z5841,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u49 Z2591 49),(R (R Z6765 u11 11) u75 75),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R u119 Z3251 119),(R Z7248 u10 10),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3560,(R (R Z7359 u11 11) u75 75),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1358 u89 89),Z5371,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2110,Z6152,Z2110,Z2110⟩,⟨Z2777,(R Z6904 u10 10),Z2777,Z2777⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3800,(R Z7459 u13 13),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1558 96),Z5480,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2295,(R Z6348 u13 13),Z2295,Z2295⟩,⟨Z2986,(R (R Z7038 u10 10) u13 13),Z2986,Z2986⟩⟩,⟨⟨Z1005,Z4793,Z7591,Z1005⟩,⟨(R Z1786 u33 33),Z5739,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u48 Z2457 48),Z6628,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3121,Z7166,Z3121,Z3121⟩⟩,⟨⟨Z1147,Z5056,Z7786,Z1147⟩,⟨Z1937,Z5871,Z1937,Z1937⟩,⟨Z2637,(R (R Z6786 u13 13) u41 41),Z2637,Z2637⟩,⟨Z3328,(R Z7266 u10 10),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z310,Z3641,(R (R (R Z7377 u11 11) u41 41) u75 75),Z310⟩,⟨(R u32 Z1420 32),Z5394,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2168,(R Z6224 u10 10),Z2168,Z2168⟩,⟨(R u119 Z2821 119),(R (R Z6924 u11 11) u75 75),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R Z748 u13 13),Z3849,Z7495,(R Z748 u13 13)⟩,⟨(R u96 Z1602 96),Z5543,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2339,Z6404,Z2339,Z2339⟩,⟨Z3011,(R (R Z7060 u11 11) u75 75),Z3011,Z3011⟩⟩,⟨⟨Z1035,Z4848,Z7621,Z1035⟩,⟨Z1822,Z5772,Z1822,Z1822⟩,⟨(R u112 Z2480 112),Z6704,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨(R Z3157 u121 121),(R (R Z7188 u10 10) u13 13),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u119 Z1190 119),Z5153,(R Z7820 u41 41),(R u119 Z1190 119)⟩,⟨Z1971,Z5984,Z1971,Z1971⟩,⟨Z2668,Z6815,Z2668,Z2668⟩,⟨Z3390,(R Z7292 u10 10),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3464,(R (R Z7315 u11 11) u75 75),(R u66 (R u65 Z66 65) 66)⟩,⟨(R u96 Z1242 96),Z5213,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2017 119),Z6048,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u113 Z2712 113),Z6855,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z389,Z3708,(R Z7405 u13 13),Z389⟩,⟨(R u25 Z1484 25),Z5429,(R u25 Z1484 25),(R u25 Z1484 25)⟩,⟨Z2227,(R (R (R Z6266 u11 11) u41 41) u75 75),Z2227,Z2227⟩,⟨(R Z2862 u55 55),Z6961,(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z3873,Z7533,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1651 96),Z5654,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2385 112),Z6476,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3054,Z7112,Z3054,Z3054⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z4929,(R Z7670 u41 41),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1866,Z5811,Z1866,Z1866⟩,⟨(R u113 Z2554 113),(R Z6751 u10 10),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3208,(R Z7218 u10 10),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3515,(R (R Z7335 u11 11) u75 75),(R u66 Z181 66)⟩,⟨(R u25 Z1316 25),Z5330,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R u48 Z2048 48),Z6084,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2756 u50 50),Z6887,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z565,Z3763,(R (R Z7427 u13 13) u41 41),Z565⟩,⟨(R u32 Z1522 32),Z5464,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2261 48),(R Z6296 u13 13),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u49 (R u25 Z2911 25) 49),Z7010,(R u49 (R u25 Z2911 25) 49),(R u49 (R u25 Z2911 25) 49)⟩⟩,⟨⟨Z967,Z4743,Z7560,Z967⟩,⟨Z1750,Z5706,Z1750,Z1750⟩,⟨(R u48 Z2411 48),(R Z6573 u41 41),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3105,Z7146,Z3105,Z3105⟩⟩,⟨⟨Z1127,Z5027,Z7768,Z1127⟩,⟨(R (R Z1919 u69 69) u97 97),Z5850,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2605 113),(R (R Z6770 u11 11) u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7252 u10 10),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3614,(R (R (R Z7363 u11 11) u41 41) u75 75),(R u66 Z286 66)⟩,⟨(R u25 Z1375 25),Z5375,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z6172 u10 10) u11 11) u75 75),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z2781,(R Z6909 u10 10),Z2781,Z2781⟩⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z3826,(R (R Z7472 u13 13) u41 41),(R (R Z692 u10 10) u13 13)⟩,⟨Z1572,Z5487,Z1572,Z1572⟩,⟨(R Z2319 u13 13),Z6364,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R Z2994 u121 121),(R Z7045 u10 10),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z1017,Z4802,(R Z7598 u41 41),Z1017⟩,⟨(R (R Z1791 u3 3) u33 33),Z5748,(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨(R u48 Z2465 48),(R Z6636 u41 41),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3131,(R (R (R Z7174 u10 10) u11 11) u75 75),Z3131,Z3131⟩⟩,⟨⟨Z1154,Z5081,(R Z7802 u41 41),Z1154⟩,⟨Z1953,Z5914,Z1953,Z1953⟩,⟨Z2647,(R Z6791 u13 13),Z2647,Z2647⟩,⟨Z3337,(R Z7271 u10 10),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3649,(R (R (R Z7382 u11 11) u41 41) u75 75),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1430 32),Z5404,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2172,(R (R Z6238 u11 11) u75 75),Z2172,Z2172⟩,⟨(R u119 Z2828 119),(R (R Z6929 u11 11) u75 75),(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨(R Z773 u75 75),Z3855,Z7502,(R Z773 u75 75)⟩,⟨(R u96 Z1606 96),Z5557,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2343,Z6413,Z2343,Z2343⟩,⟨Z3021,(R (R Z7065 u11 11) u75 75),Z3021,Z3021⟩⟩,⟨⟨Z1039,Z4864,Z7632,Z1039⟩,⟨Z1834,Z5780,Z1834,Z1834⟩,⟨(R u112 Z2484 112),(R (R Z6715 u11 11) u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3167,(R (R Z7193 u10 10) u13 13),Z3167,Z3167⟩⟩,⟨⟨Z1195,Z5164,(R Z7830 u41 41),Z1195⟩,⟨Z1975,Z6000,Z1975,Z1975⟩,⟨Z2672,Z6821,Z2672,Z2672⟩,⟨Z3397,(R (R (R Z7297 u11 11) u13 13) u75 75),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3489,(R (R Z7320 u11 11) u75 75),(R u66 (R u65 Z70 65) 66)⟩,⟨(R u25 Z1255 25),Z5269,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u119 Z2022 119),Z6062,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6860,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z405,Z3716,(R Z7410 u13 13),Z405⟩,⟨Z1506,Z5434,Z1506,Z1506⟩,⟨(R Z2238 u75 75),(R (R Z6270 u11 11) u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u119 Z2867 119),Z6966,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨(R u66 Z923 66),Z3877,Z7540,(R u66 Z923 66)⟩,⟨(R u96 Z1655 96),Z5671,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2389 112),Z6536,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3077,Z7129,Z3077,Z3077⟩⟩,⟨⟨Z1101,Z4944,(R Z7734 u41 41),Z1101⟩,⟨Z1870,Z5815,Z1870,Z1870⟩,⟨(R u113 Z2558 113),(R Z6756 u10 10),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3224,(R Z7225 u10 10),Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z186,Z3522,(R (R Z7340 u11 11) u75 75),Z186⟩,⟨Z1348,Z5355,Z1348,Z1348⟩,⟨(R u112 Z2064 112),(R Z6104 u10 10),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2768,(R Z6894 u41 41),Z2768,Z2768⟩⟩,⟨⟨(R Z614 u75 75),Z3769,(R Z7444 u13 13),(R Z614 u75 75)⟩,⟨(R u32 Z1534 32),Z5470,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2275 112),(R Z6315 u13 13),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z2959,(R Z7017 u41 41),Z2959,Z2959⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z4758,Z7568,(R (R Z986 u67 67) u81 81)⟩,⟨Z1755,Z5714,Z1755,Z1755⟩,⟨(R u112 Z2431 112),Z6592,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3109,(R Z7152 u41 41),Z3109,Z3109⟩⟩,⟨⟨Z1131,Z5032,Z7774,Z1131⟩,⟨Z1924,Z5860,Z1924,Z1924⟩,⟨(R u113 Z2615 113),(R (R Z6774 u11 11) u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7257 u10 10),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3618,(R (R Z7368 u11 11) u75 75),(R u66 Z290 66)⟩,⟨(R Z1408 u89 89),Z5380,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R (R Z2158 u10 10) u41 41),(R Z6184 u10 10),(R (R Z2158 u10 10) u41 41),(R (R Z2158 u10 10) u41 41)⟩,⟨Z2785,(R Z6915 u10 10),Z2785,Z2785⟩⟩,⟨⟨Z702,Z3830,(R Z7481 u13 13),Z702⟩,⟨(R u32 Z1576 32),Z5497,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2330,Z6378,Z2330,Z2330⟩,⟨Z2998,(R Z7051 u10 10),Z2998,Z2998⟩⟩,⟨⟨Z1022,Z4808,Z7604,Z1022⟩,⟨(R (R Z1813 u67 67) u97 97),Z5757,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2472 112),Z6656,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3139,(R (R (R Z7179 u10 10) u11 11) u75 75),Z3139,Z3139⟩⟩,⟨⟨Z1175,Z5091,Z7807,Z1175⟩,⟨Z1957,Z5942,Z1957,Z1957⟩,⟨(R Z2651 u50 50),(R Z6799 u41 41),(R Z2651 u50 50),(R Z2651 u50 50)⟩,⟨Z3357,(R (R Z7276 u10 10) u41 41),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z346,Z3660,(R (R Z7387 u11 11) u75 75),Z346⟩,⟨(R u96 Z1444 96),Z5410,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2183,(R (R Z6243 u11 11) u75 75),Z2183,Z2183⟩,⟨(R u119 Z2832 119),(R Z6933 u13 13),(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z3860,Z7507,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1636 32),Z5586,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2350 48),Z6428,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3030,(R Z7070 u13 13),Z3030,Z3030⟩⟩,⟨⟨Z1046,Z4874,Z7651,Z1046⟩,⟨Z1846,Z5784,Z1846,Z1846⟩,⟨(R u49 Z2496 49),Z6722,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3184,(R (R Z7197 u10 10) u13 13),Z3184,Z3184⟩⟩,⟨⟨(R u32 Z1209 32),Z5174,Z7852,(R u32 Z1209 32)⟩,⟨Z1990,Z6008,Z1990,Z1990⟩,⟨Z2677,Z6827,Z2677,Z2677⟩,⟨Z3436,(R (R (R Z7301 u11 11) u13 13) u75 75),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3496,(R (R (R Z7325 u11 11) u41 41) u75 75),Z158⟩,⟨(R u25 Z1261 25),Z5283,(R u25 Z1261 25),(R u25 Z1261 25)⟩,⟨(R u48 Z2032 48),Z6068,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2726 113),(R Z6864 u41 41),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u66 Z499 66),Z3735,(R (R Z7416 u13 13) u41 41),(R u66 Z499 66)⟩,⟨(R Z1513 u89 89),Z5438,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u48 Z2247 48),(R (R Z6276 u11 11) u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u119 Z2873 119),(R Z6994 u41 41),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R Z931 u81 81),Z3881,Z7545,(R Z931 u81 81)⟩,⟨Z1712,Z5684,Z1712,Z1712⟩,⟨(R u48 Z2403 48),(R Z6544 u41 41),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3087,Z7134,Z3087,Z3087⟩⟩,⟨⟨Z1108,Z4971,Z7747,Z1108⟩,⟨(R Z1892 u33 33),Z5833,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u49 Z2578 49),(R Z6761 u10 10),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R Z3235 u55 55),(R (R Z7231 u10 10) u41 41),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨Z261,Z3553,(R (R Z7354 u11 11) u75 75),Z261⟩,⟨(R Z1354 u89 89),Z5363,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u112 Z2071 112),Z6116,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2773,Z6899,Z2773,Z2773⟩⟩,⟨⟨Z648,Z3793,(R Z7452 u13 13),Z648⟩,⟨(R u96 Z1548 96),Z5476,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2285 112),(R Z6328 u13 13),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z2968 u50 50),Z7026,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z992,Z4774,Z7573,Z992⟩,⟨(R Z1759 u97 97),Z5722,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2435 112),Z6608,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3115,(R Z7157 u41 41),Z3115,Z3115⟩⟩,⟨⟨Z1143,Z5043,(R Z7779 u41 41),Z1143⟩,⟨Z1930,Z5866,Z1930,Z1930⟩,⟨Z2633,(R Z6779 u13 13),Z2633,Z2633⟩,⟨Z3318,(R Z7262 u10 10),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3633,(R (R Z7372 u11 11) u75 75),(R Z297 u69 69)⟩,⟨(R (R Z1412 u75 75) u89 89),Z5389,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2164,(R Z6204 u10 10),Z2164,Z2164⟩,⟨(R u119 Z2817 119),(R (R Z6919 u11 11) u75 75),(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z720,Z3843,Z7489,Z720⟩,⟨(R u32 Z1582 32),Z5504,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2335,Z6396,Z2335,Z2335⟩,⟨Z3005,(R (R Z7055 u11 11) u75 75),Z3005,Z3005⟩⟩,⟨⟨Z1028,Z4812,(R Z7613 u41 41),Z1028⟩,⟨Z1818,Z5761,Z1818,Z1818⟩,⟨(R u112 Z2476 112),Z6680,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨(R Z3152 u121 121),(R (R (R Z7183 u10 10) u11 11) u75 75),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R u119 Z1184 119),Z5137,Z7815,(R u119 Z1184 119)⟩,⟨Z1962,(R (R Z5966 u11 11) u75 75),Z1962,Z1962⟩,⟨Z2664,Z6810,Z2664,Z2664⟩,⟨Z3378,(R Z7282 u10 10),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3666,(R (R Z7395 u11 11) u75 75),(R Z350 u69 69)⟩,⟨(R u96 Z1452 96),Z5414,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2189,(R (R Z6247 u11 11) u75 75),Z2189,Z2189⟩,⟨(R u119 Z2836 119),(R Z6945 u13 13),(R u119 Z2836 119),(R u119 Z2836 119)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z3864,Z7522,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1643 96),Z5597,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2361 48),Z6444,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3042,Z7085,Z3042,Z3042⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4899,Z7659,(R (R Z1068 u5 5) u17 17)⟩,⟨Z1851,Z5788,Z1851,Z1851⟩,⟨(R u113 Z2507 113),(R (R Z6732 u11 11) u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3193,(R Z7202 u10 10),Z3193,Z3193⟩⟩,⟨⟨(R u32 Z1218 32),Z5185,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2002 u55 55),Z6030,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2681,Z6842,Z2681,Z2681⟩,⟨Z3452,(R (R (R Z7306 u11 11) u13 13) u75 75),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3460,(R (R Z7312 u11 11) u75 75),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u96 Z1236 96),Z5206,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 Z2013 119),(R (R Z6040 u11 11) u75 75),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u49 Z2699 49),(R Z6849 u41 41),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z378,Z3680,(R Z7401 u13 13),Z378⟩,⟨(R u25 Z1471 25),Z5422,(R u25 Z1471 25),(R u25 Z1471 25)⟩,⟨Z2217,(R (R Z6262 u11 11) u75 75),Z2217,Z2217⟩,⟨Z2852,Z6954,Z2852,Z2852⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z3870,Z7530,(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1648 96),Z5647,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2376 112),(R Z6467 u41 41),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3049 u121 121),Z7105,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R Z1090 u81 81),Z4919,Z7665,(R Z1090 u81 81)⟩,⟨Z1860,Z5807,Z1860,Z1860⟩,⟨(R u113 Z2551 113),(R (R (R Z6748 u10 10) u11 11) u75 75),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3205,(R Z7210 u10 10),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3506,(R (R Z7331 u11 11) u75 75),(R (R Z165 u2 2) u3 3)⟩,⟨(R u25 (R Z1276 u17 17) 25),Z5314,(R u25 (R Z1276 u17 17) 25),(R u25 (R Z1276 u17 17) 25)⟩,⟨(R u48 Z2044 48),(R Z6076 u41 41),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2750,Z6883,Z2750,Z2750⟩⟩,⟨⟨Z504,Z3760,(R Z7422 u13 13),Z504⟩,⟨(R Z1518 u89 89),Z5453,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u48 Z2255 48),(R (R Z6290 u11 11) u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u49 (R u25 Z2902 25) 49),Z7003,(R u49 (R u25 Z2902 25) 49),(R u49 (R u25 Z2902 25) 49)⟩⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z3886,Z7555,(R (R Z959 u3 3) u17 17)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5700,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2408 48),Z6564,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3101,Z7142,Z3101,Z3101⟩⟩,⟨⟨Z1122,Z5017,Z7758,Z1122⟩,⟨Z1899,Z5842,Z1899,Z1899⟩,⟨(R u119 (R u113 Z2602 113) 119),(R (R Z6766 u11 11) u75 75),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,⟨(R u119 Z3252 119),(R Z7249 u10 10),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3561,(R (R Z7360 u11 11) u75 75),(R (R Z272 u2 2) u5 5)⟩,⟨Z1359,Z5372,Z1359,Z1359⟩,⟨(R (R Z2130 u97 97) u121 121),Z6160,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2778,(R Z6905 u10 10),Z2778,Z2778⟩⟩,⟨⟨(R Z667 u73 73),Z3810,(R Z7460 u13 13),(R Z667 u73 73)⟩,⟨(R u96 Z1559 96),Z5483,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2309,Z6352,Z2309,Z2309⟩,⟨Z2988,(R Z7041 u10 10),Z2988,Z2988⟩⟩,⟨⟨Z1014,Z4797,Z7592,Z1014⟩,⟨(R (R Z1787 u3 3) u33 33),Z5743,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2459 48),(R Z6629 u41 41),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3126,Z7170,Z3126,Z3126⟩⟩,⟨⟨Z1148,Z5065,Z7790,Z1148⟩,⟨Z1943,Z5872,Z1943,Z1943⟩,⟨Z2638,(R Z6787 u13 13),Z2638,Z2638⟩,⟨Z3331,(R Z7267 u10 10),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z320,Z3642,(R (R (R Z7378 u11 11) u41 41) u75 75),Z320⟩,⟨(R u32 Z1424 32),Z5395,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2169,(R Z6232 u10 10),Z2169,Z2169⟩,⟨(R u119 Z2822 119),(R (R (R Z6925 u11 11) u41 41) u75 75),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R Z749 u11 11),Z3852,Z7496,(R Z749 u11 11)⟩,⟨(R u96 Z1603 96),Z5544,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2340,Z6409,Z2340,Z2340⟩,⟨Z3016,(R (R (R Z7061 u11 11) u41 41) u75 75),Z3016,Z3016⟩⟩,⟨⟨Z1036,Z4860,Z7622,Z1036⟩,⟨Z1828,Z5776,Z1828,Z1828⟩,⟨(R u112 Z2481 112),Z6708,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3158,(R (R Z7189 u10 10) u13 13),Z3158,Z3158⟩⟩,⟨⟨Z1191,Z5154,(R Z7822 u41 41),Z1191⟩,⟨Z1972,Z5990,Z1972,Z1972⟩,⟨Z2669,Z6817,Z2669,Z2669⟩,⟨Z3393,(R (R (R Z7293 u11 11) u13 13) u75 75),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3465,(R (R Z7317 u11 11) u75 75),(R u66 (R u65 Z67 65) 66)⟩,⟨(R u96 Z1244 96),Z5214,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2019 119),Z6050,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u113 Z2713 113),(R Z6856 u41 41),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z400,Z3710,(R Z7406 u13 13),Z400⟩,⟨Z1500,Z5431,Z1500,Z1500⟩,⟨Z2229,(R (R (R Z6267 u11 11) u41 41) u75 75),Z2229,Z2229⟩,⟨(R Z2864 u55 55),Z6962,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z920,Z3874,Z7537,Z920⟩,⟨(R u96 Z1652 96),Z5661,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2386 112),Z6484,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3056,Z7113,Z3056,Z3056⟩⟩,⟨⟨Z1095,Z4930,(R Z7671 u41 41),Z1095⟩,⟨Z1867,Z5812,Z1867,Z1867⟩,⟨(R u113 Z2555 113),(R Z6752 u10 10),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3210,(R (R Z7220 u10 10) u41 41),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3517,(R (R (R Z7336 u11 11) u41 41) u75 75),(R u66 Z182 66)⟩,⟨Z1322,Z5338,Z1322,Z1322⟩,⟨(R u48 Z2050 48),Z6092,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2757 u50 50),Z6889,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3764,(R Z7428 u13 13),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1530 32),Z5467,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2269 112),(R Z6298 u13 13),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z2946,Z7013,Z2946,Z2946⟩⟩,⟨⟨Z971,Z4745,Z7564,Z971⟩,⟨(R u66 Z1751 66),Z5707,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u112 Z2428 112),(R Z6575 u41 41),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3106,Z7147,Z3106,Z3106⟩⟩,⟨⟨Z1128,Z5028,Z7770,Z1128⟩,⟨(R (R Z1920 u69 69) u97 97),Z5852,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u119 (R u113 Z2612 113) 119),(R (R Z6771 u11 11) u75 75),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7254 u10 10),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z287,Z3615,(R (R Z7364 u11 11) u75 75),Z287⟩,⟨Z1395,Z5376,Z1395,Z1395⟩,⟨Z2136,(R (R Z6175 u10 10) u13 13),Z2136,Z2136⟩,⟨Z2782,(R (R Z6910 u10 10) u41 41),Z2782,Z2782⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z3827,(R (R Z7473 u13 13) u41 41),(R (R Z694 u10 10) u13 13)⟩,⟨(R u32 Z1573 32),Z5488,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2326,Z6368,Z2326,Z2326⟩,⟨(R Z2995 u121 121),(R (R Z7046 u10 10) u41 41),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z1018,Z4803,Z7599,Z1018⟩,⟨Z1796,Z5750,Z1796,Z1796⟩,⟨(R u48 Z2466 48),(R Z6644 u41 41),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3133,(R (R (R Z7175 u10 10) u11 11) u75 75),Z3133,Z3133⟩⟩,⟨⟨Z1160,Z5082,Z7803,Z1160⟩,⟨Z1954,Z5922,Z1954,Z1954⟩,⟨Z2648,(R Z6792 u13 13),Z2648,Z2648⟩,⟨Z3339,(R (R Z7272 u10 10) u41 41),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z334,Z3651,(R (R Z7383 u11 11) u75 75),Z334⟩,⟨(R u32 Z1431 32),Z5406,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2176,(R (R Z6240 u11 11) u75 75),Z2176,Z2176⟩,⟨(R u119 Z2829 119),(R (R Z6930 u11 11) u75 75),(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨(R Z775 u75 75),Z3857,Z7503,(R Z775 u75 75)⟩,⟨(R u96 Z1607 96),Z5558,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2345,Z6415,Z2345,Z2345⟩,⟨Z3022,(R (R Z7066 u11 11) u75 75),Z3022,Z3022⟩⟩,⟨⟨Z1040,Z4865,Z7644,Z1040⟩,⟨Z1843,Z5781,Z1843,Z1843⟩,⟨(R u112 Z2485 112),Z6717,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3179,(R (R Z7194 u10 10) u13 13),Z3179,Z3179⟩⟩,⟨⟨Z1201,Z5168,(R Z7831 u41 41),Z1201⟩,⟨Z1976,(R Z6001 u41 41),Z1976,Z1976⟩,⟨Z2673,(R Z6822 u41 41),Z2673,Z2673⟩,⟨Z3399,(R (R (R Z7298 u11 11) u13 13) u75 75),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3491,(R (R Z7322 u11 11) u75 75),(R u66 (R u65 Z71 65) 66)⟩,⟨(R u25 (R u9 Z1257 9) 25),Z5270,(R u25 (R u9 Z1257 9) 25),(R u25 (R u9 Z1257 9) 25)⟩,⟨(R u119 Z2023 119),Z6063,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 (R u113 Z2720 113) 119),Z6861,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨(R u66 Z496 66),Z3719,(R Z7411 u13 13),(R u66 Z496 66)⟩,⟨Z1507,Z5435,Z1507,Z1507⟩,⟨(R Z2240 u75 75),(R (R Z6271 u11 11) u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u119 Z2869 119),Z6969,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R u66 Z925 66),Z3878,Z7541,(R u66 Z925 66)⟩,⟨(R u96 Z1656 96),Z5675,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2390 112),Z6540,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3078,(R Z7130 u41 41),Z3078,Z3078⟩⟩,⟨⟨Z1102,Z4953,Z7735,Z1102⟩,⟨Z1871,Z5816,Z1871,Z1871⟩,⟨Z2574,(R (R Z6757 u10 10) u41 41),Z2574,Z2574⟩,⟨(R Z3232 u55 55),(R Z7228 u10 10),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩⟩,⟨⟨⟨Z187,Z3524,(R (R Z7341 u11 11) u75 75),Z187⟩,⟨Z1351,Z5359,Z1351,Z1351⟩,⟨(R u112 Z2065 112),(R (R Z6106 u11 11) u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2770,Z6895,Z2770,Z2770⟩⟩,⟨⟨(R Z616 u75 75),Z3771,(R Z7448 u13 13),(R Z616 u75 75)⟩,⟨(R u32 Z1535 32),Z5471,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2279 112),(R Z6319 u13 13),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z2962,(R Z7019 u41 41),Z2962,Z2962⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4761,Z7569,(R (R Z988 u67 67) u81 81)⟩,⟨(R u66 Z1756 66),Z5715,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u112 Z2432 112),Z6596,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3111,(R Z7153 u41 41),Z3111,Z3111⟩⟩,⟨⟨Z1137,Z5036,Z7775,Z1137⟩,⟨Z1925,Z5862,Z1925,Z1925⟩,⟨(R u113 Z2616 113),(R (R Z6776 u11 11) u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7258 u10 10) u41 41),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),Z3619,(R (R Z7369 u11 11) u75 75),(R u66 Z291 66)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5381,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R (R Z2159 u10 10) u41 41),(R Z6186 u10 10),(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨Z2786,(R Z6916 u10 10),Z2786,Z2786⟩⟩,⟨⟨Z703,Z3831,(R Z7482 u13 13),Z703⟩,⟨(R u32 Z1577 32),Z5499,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2332,Z6380,Z2332,Z2332⟩,⟨Z2999,(R Z7052 u10 10),Z2999,Z2999⟩⟩,⟨⟨Z1023,Z4809,(R Z7605 u41 41),Z1023⟩,⟨(R (R Z1814 u67 67) u97 97),Z5758,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2473 112),Z6664,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3141,(R (R (R Z7180 u10 10) u11 11) u75 75),Z3141,Z3141⟩⟩,⟨⟨(R u119 Z1178 119),Z5100,Z7809,(R u119 Z1178 119)⟩,⟨Z1958,Z5954,Z1958,Z1958⟩,⟨(R Z2652 u50 50),Z6800,(R Z2652 u50 50),(R Z2652 u50 50)⟩,⟨Z3359,(R (R Z7277 u10 10) u41 41),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3661,(R (R Z7389 u11 11) u75 75),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1446 96),Z5411,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2184,(R (R Z6244 u11 11) u75 75),Z2184,Z2184⟩,⟨(R u119 Z2833 119),(R Z6934 u13 13),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z3861,Z7509,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1638 32),Z5589,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2352 48),Z6432,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3031,(R Z7072 u13 13),Z3031,Z3031⟩⟩,⟨⟨(R Z1064 u17 17),Z4875,Z7652,(R Z1064 u17 17)⟩,⟨Z1847,Z5785,Z1847,Z1847⟩,⟨(R u49 Z2499 49),(R Z6724 u41 41),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3189,(R (R Z7199 u10 10) u13 13),Z3189,Z3189⟩⟩,⟨⟨(R u32 Z1210 32),Z5179,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1992,Z6012,Z1992,Z1992⟩,⟨Z2678,Z6828,Z2678,Z2678⟩,⟨Z3437,(R (R (R Z7302 u11 11) u13 13) u75 75),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3498,(R (R Z7326 u11 11) u75 75),Z159⟩,⟨(R u25 (R u9 Z1264 9) 25),Z5292,(R u25 (R u9 Z1264 9) 25),(R u25 (R u9 Z1264 9) 25)⟩,⟨(R u48 Z2035 48),Z6072,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2734,(R Z6866 u41 41),Z2734,Z2734⟩⟩,⟨⟨(R u66 Z500 66),Z3741,(R Z7417 u13 13),(R u66 Z500 66)⟩,⟨(R Z1514 u89 89),Z5439,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u48 Z2248 48),(R (R Z6282 u11 11) u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z2879,Z6995,Z2879,Z2879⟩⟩,⟨⟨Z936,Z3882,(R Z7546 u41 41),Z936⟩,⟨Z1723,Z5687,Z1723,Z1723⟩,⟨(R u48 Z2404 48),Z6546,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3092,Z7135,Z3092,Z3092⟩⟩,⟨⟨Z1112,Z5001,(R Z7748 u41 41),Z1112⟩,⟨(R (R Z1893 u5 5) u33 33),Z5835,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u49 Z2579 49),(R Z6762 u10 10),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3236 u55 55),(R Z7232 u10 10),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨Z262,Z3555,(R (R (R Z7355 u11 11) u41 41) u75 75),Z262⟩,⟨(R Z1355 u89 89),Z5368,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2073 112),Z6124,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2774,(R (R (R Z6901 u10 10) u11 11) u75 75),Z2774,Z2774⟩⟩,⟨⟨Z654,Z3794,(R Z7455 u13 13),Z654⟩,⟨(R u96 Z1549 96),Z5477,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2286 112),(R Z6332 u13 13),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z2970 u50 50),Z7029,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z993,Z4785,Z7576,Z993⟩,⟨Z1765,Z5723,Z1765,Z1765⟩,⟨(R u112 Z2436 112),Z6612,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3117,Z7161,Z3117,Z3117⟩⟩,⟨⟨Z1144,Z5045,(R Z7780 u41 41),Z1144⟩,⟨Z1931,Z5867,Z1931,Z1931⟩,⟨Z2634,(R Z6780 u13 13),Z2634,Z2634⟩,⟨Z3320,(R Z7263 u10 10),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z300,Z3635,(R (R Z7374 u11 11) u75 75),Z300⟩,⟨(R u32 Z1414 32),Z5390,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2165,(R (R Z6208 u10 10) u41 41),Z2165,Z2165⟩,⟨(R u119 Z2818 119),(R (R Z6920 u11 11) u75 75),(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z721,Z3845,Z7491,Z721⟩,⟨(R u96 Z1599 96),Z5505,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2336,Z6398,Z2336,Z2336⟩,⟨Z3006,(R (R Z7056 u11 11) u75 75),Z3006,Z3006⟩⟩,⟨⟨Z1030,Z4816,(R Z7615 u41 41),Z1030⟩,⟨Z1819,Z5764,Z1819,Z1819⟩,⟨(R u112 Z2477 112),Z6684,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨(R Z3153 u121 121),(R (R (R Z7185 u10 10) u11 11) u75 75),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z1186,Z5149,Z7816,Z1186⟩,⟨Z1966,(R (R Z5968 u11 11) u75 75),Z1966,Z1966⟩,⟨Z2665,(R Z6811 u41 41),Z2665,Z2665⟩,⟨Z3380,(R Z7284 u10 10),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z3668,(R (R Z7396 u11 11) u75 75),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1457 96),Z5415,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2206,(R (R Z6248 u11 11) u75 75),Z2206,Z2206⟩,⟨(R u119 Z2837 119),Z6946,(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z3866,Z7523,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1644 96),Z5608,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2362 48),Z6448,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3044,(R Z7088 u41 41),Z3044,Z3044⟩⟩,⟨⟨Z1070,Z4900,(R Z7660 u41 41),Z1070⟩,⟨Z1852,Z5791,Z1852,Z1852⟩,⟨(R u113 Z2511 113),(R Z6733 u13 13),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3194,(R Z7205 u10 10),Z3194,Z3194⟩⟩,⟨⟨(R u32 Z1219 32),Z5188,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2004,(R Z6033 u10 10),Z2004,Z2004⟩,⟨(R u49 Z2686 49),Z6843,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3454,(R (R Z7307 u11 11) u75 75),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3462,(R (R (R Z7313 u11 11) u41 41) u75 75),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u96 Z1238 96),Z5208,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2015 119),(R Z6044 u13 13),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u49 Z2700 49),Z6850,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z379,Z3684,(R Z7402 u13 13),Z379⟩,⟨Z1475,Z5423,Z1475,Z1475⟩,⟨Z2218,(R (R Z6263 u11 11) u75 75),Z2218,Z2218⟩,⟨Z2853,Z6957,Z2853,Z2853⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z3871,Z7531,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1649 96),Z5649,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2377 112),(R Z6468 u41 41),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3051 u121 121),Z7110,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z4920,Z7666,(R (R Z1091 u69 69) u81 81)⟩,⟨Z1864,Z5808,Z1864,Z1864⟩,⟨(R u113 Z2552 113),(R (R Z6749 u10 10) u13 13),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3206,(R Z7213 u10 10),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3510,(R (R Z7333 u11 11) u75 75),(R u66 Z179 66)⟩,⟨Z1307,Z5318,Z1307,Z1307⟩,⟨(R u48 Z2045 48),Z6078,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2754,(R Z6884 u10 10),Z2754,Z2754⟩⟩,⟨⟨(R u66 Z505 66),Z3761,(R Z7424 u13 13),(R u66 Z505 66)⟩,⟨Z1519,Z5454,Z1519,Z1519⟩,⟨(R u48 Z2259 48),(R (R Z6291 u11 11) u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u49 Z2904 49),Z7008,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z4733,Z7556,(R (R Z960 u3 3) u17 17)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5702,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2409 48),Z6568,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3103,Z7143,Z3103,Z3103⟩⟩,⟨⟨Z1125,Z5019,Z7762,Z1125⟩,⟨Z1905,Z5848,Z1905,Z1905⟩,⟨(R u113 Z2603 113),(R (R Z6767 u11 11) u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3260,(R (R Z7250 u10 10) u41 41),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3564,(R (R Z7361 u11 11) u75 75),(R u66 Z284 66)⟩,⟨Z1360,Z5373,Z1360,Z1360⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6164,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z2779,(R Z6907 u10 10),Z2779,Z2779⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3813,(R (R Z7468 u13 13) u41 41),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1560 96),Z5484,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2317 u13 13) u41 41),Z6356,(R (R Z2317 u13 13) u41 41),(R (R Z2317 u13 13) u41 41)⟩,⟨Z2989,(R Z7043 u10 10),Z2989,Z2989⟩⟩,⟨⟨Z1015,Z4799,Z7594,Z1015⟩,⟨(R (R Z1788 u3 3) u33 33),Z5744,(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨(R u48 Z2461 48),(R Z6630 u41 41),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3127,Z7172,Z3127,Z3127⟩⟩,⟨⟨Z1149,Z5078,Z7796,Z1149⟩,⟨Z1950,Z5874,Z1950,Z1950⟩,⟨Z2645,(R Z6788 u13 13),Z2645,Z2645⟩,⟨Z3333,(R Z7269 u10 10),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3644,(R (R (R Z7380 u11 11) u41 41) u75 75),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1425 32),Z5397,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2170,(R (R (R Z6234 u11 11) u13 13) u75 75),Z2170,Z2170⟩,⟨(R u119 Z2823 119),(R (R Z6926 u11 11) u75 75),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z764,Z3853,Z7499,Z764⟩,⟨(R u96 Z1604 96),Z5547,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2341,Z6410,Z2341,Z2341⟩,⟨Z3018,(R (R Z7062 u11 11) u75 75),Z3018,Z3018⟩⟩,⟨⟨Z1037,Z4861,Z7625,Z1037⟩,⟨Z1831,Z5777,Z1831,Z1831⟩,⟨(R u112 Z2482 112),Z6712,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3163,(R (R Z7190 u10 10) u13 13),Z3163,Z3163⟩⟩,⟨⟨(R u119 Z1192 119),Z5155,(R Z7824 u41 41),(R u119 Z1192 119)⟩,⟨Z1973,Z5992,Z1973,Z1973⟩,⟨Z2670,Z6819,Z2670,Z2670⟩,⟨Z3394,(R (R (R Z7294 u11 11) u13 13) u75 75),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3467,(R (R Z7318 u11 11) u75 75),(R u66 (R u65 Z68 65) 66)⟩,⟨(R u96 Z1245 96),Z5217,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u119 Z2020 119),Z6052,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u113 Z2714 113),Z6857,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z403,Z3713,(R Z7408 u13 13),Z403⟩,⟨Z1501,Z5432,Z1501,Z1501⟩,⟨Z2236,(R (R (R Z6268 u11 11) u41 41) u75 75),Z2236,Z2236⟩,⟨(R Z2865 u55 55),(R Z6964 u41 41),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R u66 Z921 66),Z3875,Z7538,(R u66 Z921 66)⟩,⟨(R u96 Z1653 96),Z5668,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2387 112),Z6488,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3073,Z7116,Z3073,Z3073⟩⟩,⟨⟨Z1096,Z4931,(R Z7672 u41 41),Z1096⟩,⟨Z1868,Z5813,Z1868,Z1868⟩,⟨(R u113 Z2556 113),(R Z6754 u10 10),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3211,(R Z7221 u10 10),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3519,(R (R Z7337 u11 11) u75 75),(R u66 Z183 66)⟩,⟨Z1325,Z5349,Z1325,Z1325⟩,⟨(R u112 Z2058 112),Z6096,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2759 u50 50),Z6892,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R Z590 u11 11),Z3765,(R Z7429 u13 13),(R Z590 u11 11)⟩,⟨(R u32 Z1532 32),Z5468,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2273 112),(R Z6304 u13 13),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z2956,Z7014,Z2956,Z2956⟩⟩,⟨⟨(R Z984 u81 81),Z4749,Z7565,(R Z984 u81 81)⟩,⟨(R u66 Z1753 66),Z5712,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u112 Z2429 112),Z6580,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3107,Z7150,Z3107,Z3107⟩⟩,⟨⟨Z1129,Z5029,Z7771,Z1129⟩,⟨(R (R Z1922 u69 69) u97 97),Z5853,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u119 (R u113 Z2613 113) 119),(R (R (R Z6772 u11 11) u41 41) u75 75),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7255 u10 10),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z288,Z3616,(R (R Z7365 u11 11) u75 75),Z288⟩,⟨Z1404,Z5377,Z1404,Z1404⟩,⟨Z2150,(R Z6180 u10 10),Z2150,Z2150⟩,⟨Z2783,(R Z6911 u10 10),Z2783,Z2783⟩⟩,⟨⟨(R Z695 u13 13),Z3828,(R Z7474 u13 13),(R Z695 u13 13)⟩,⟨(R u32 Z1574 32),Z5491,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2327,Z6372,Z2327,Z2327⟩,⟨(R Z2996 u121 121),(R Z7047 u10 10),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z1019,Z4804,Z7600,Z1019⟩,⟨Z1799,Z5751,Z1799,Z1799⟩,⟨(R u48 Z2469 48),(R Z6648 u41 41),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3134,(R (R (R Z7176 u10 10) u11 11) u75 75),Z3134,Z3134⟩⟩,⟨⟨Z1162,Z5086,Z7805,Z1162⟩,⟨Z1955,Z5930,Z1955,Z1955⟩,⟨(R Z2649 u50 50),Z6793,(R Z2649 u50 50),(R Z2649 u50 50)⟩,⟨Z3351,(R (R Z7273 u10 10) u41 41),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z335,Z3656,(R (R Z7385 u11 11) u75 75),Z335⟩,⟨(R u32 Z1432 32),Z5408,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2179,(R (R Z6241 u11 11) u75 75),Z2179,Z2179⟩,⟨(R u119 Z2830 119),(R (R Z6931 u11 11) u75 75),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z777,Z3858,Z7504,Z777⟩,⟨(R u96 Z1608 96),Z5566,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2348,(R Z6421 u41 41),Z2348,Z2348⟩,⟨Z3023,(R (R Z7067 u11 11) u75 75),Z3023,Z3023⟩⟩,⟨⟨Z1041,Z4868,(R Z7645 u41 41),Z1041⟩,⟨Z1844,Z5782,Z1844,Z1844⟩,⟨(R u112 Z2487 112),Z6718,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3181,(R (R (R Z7195 u10 10) u13 13) u41 41),Z3181,Z3181⟩⟩,⟨⟨(R u32 Z1203 32),Z5170,(R Z7832 u41 41),(R u32 Z1203 32)⟩,⟨Z1977,(R Z6003 u41 41),Z1977,Z1977⟩,⟨Z2675,Z6823,Z2675,Z2675⟩,⟨Z3433,(R (R (R Z7299 u11 11) u13 13) u75 75),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z3493,(R (R Z7323 u11 11) u75 75),(R u66 Z87 66)⟩,⟨(R u25 Z1258 25),Z5273,(R u25 Z1258 25),(R u25 Z1258 25)⟩,⟨Z2025,Z6064,Z2025,Z2025⟩,⟨(R u113 Z2724 113),Z6862,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z497,Z3722,(R Z7413 u13 13),Z497⟩,⟨Z1508,Z5436,Z1508,Z1508⟩,⟨Z2242,(R (R Z6272 u11 11) u75 75),Z2242,Z2242⟩,⟨(R u119 Z2870 119),(R Z6975 u41 41),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R u66 Z926 66),Z3879,Z7543,(R u66 Z926 66)⟩,⟨(R u96 Z1657 96),Z5679,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2401,(R Z6542 u41 41),Z2401,Z2401⟩,⟨Z3080,Z7131,Z3080,Z3080⟩⟩,⟨⟨Z1104,Z4957,Z7740,Z1104⟩,⟨Z1873,Z5817,Z1873,Z1873⟩,⟨Z2575,(R Z6758 u10 10),Z2575,Z2575⟩,⟨(R Z3233 u55 55),(R Z7229 u10 10),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3525,(R (R Z7342 u11 11) u75 75),(R Z192 u67 67)⟩,⟨Z1352,Z5360,Z1352,Z1352⟩,⟨(R u112 Z2067 112),(R (R Z6108 u11 11) u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2771,Z6896,Z2771,Z2771⟩⟩,⟨⟨Z617,Z3773,(R Z7450 u13 13),Z617⟩,⟨(R u96 Z1546 96),Z5472,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2280 112),(R Z6320 u13 13),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z2965,(R Z7020 u41 41),Z2965,Z2965⟩⟩,⟨⟨Z989,Z4767,Z7570,Z989⟩,⟨(R u66 Z1757 66),Z5716,(R u66 Z1757 66),(R u66 Z1757 66)⟩,⟨(R u112 Z2433 112),Z6600,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3112,(R Z7155 u41 41),Z3112,Z3112⟩⟩,⟨⟨Z1140,Z5038,(R Z7776 u41 41),Z1140⟩,⟨Z1927,Z5863,Z1927,Z1927⟩,⟨(R u113 Z2617 113),(R (R Z6777 u11 11) u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7259 u10 10),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),Z3620,(R (R (R Z7370 u11 11) u41 41) u75 75),(R u66 Z292 66)⟩,⟨(R (R Z1410 u75 75) u89 89),Z5386,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R (R Z2161 u10 10) u41 41),(R Z6188 u10 10),(R (R Z2161 u10 10) u41 41),(R (R Z2161 u10 10) u41 41)⟩,⟨(R u119 Z2815 119),(R (R (R Z6917 u11 11) u13 13) u75 75),(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z704,Z3832,(R Z7487 u13 13),Z704⟩,⟨(R u32 Z1580 32),Z5500,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2333,Z6384,Z2333,Z2333⟩,⟨Z3000,(R (R (R Z7053 u11 11) u13 13) u75 75),Z3000,Z3000⟩⟩,⟨⟨Z1024,Z4810,Z7607,Z1024⟩,⟨(R (R Z1815 u67 67) u97 97),Z5759,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2474 112),Z6668,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3147,(R (R (R (R Z7181 u10 10) u11 11) u41 41) u75 75),Z3147,Z3147⟩⟩,⟨⟨Z1180,Z5101,Z7810,Z1180⟩,⟨Z1959,(R Z5963 u10 10),Z1959,Z1959⟩,⟨Z2659,Z6804,Z2659,Z2659⟩,⟨Z3372,(R Z7278 u10 10),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3663,(R (R Z7390 u11 11) u75 75),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1450 96),Z5412,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2185,(R (R Z6245 u11 11) u75 75),Z2185,Z2185⟩,⟨(R u119 Z2834 119),(R Z6936 u13 13),(R u119 Z2834 119),(R u119 Z2834 119)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z3862,Z7510,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1640 32),Z5594,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2359 48),Z6438,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3032,(R Z7077 u13 13),Z3032,Z3032⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4885,Z7654,(R (R Z1065 u5 5) u17 17)⟩,⟨Z1848,Z5786,Z1848,Z1848⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),Z6725,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩,⟨Z3190,(R (R Z7200 u10 10) u13 13),Z3190,Z3190⟩⟩,⟨⟨(R u32 Z1215 32),Z5181,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1995,Z6020,Z1995,Z1995⟩,⟨Z2679,Z6840,Z2679,Z2679⟩,⟨Z3439,(R (R (R Z7304 u11 11) u13 13) u75 75),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3500,(R (R Z7327 u11 11) u75 75),Z160⟩,⟨(R u25 (R u9 Z1266 9) 25),Z5301,(R u25 (R u9 Z1266 9) 25),(R u25 (R u9 Z1266 9) 25)⟩,⟨(R u48 Z2038 48),(R Z6073 u41 41),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2736,(R Z6868 u41 41),Z2736,Z2736⟩⟩,⟨⟨Z501,Z3756,(R Z7418 u13 13),Z501⟩,⟨(R Z1515 u89 89),Z5440,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2249 48),(R (R Z6286 u11 11) u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z2892,Z6998,Z2892,Z2892⟩⟩,⟨⟨Z941,Z3883,(R Z7547 u41 41),Z941⟩,⟨(R (R Z1733 u33 33) u50 50),Z5692,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2405 48),Z6548,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3098,Z7136,Z3098,Z3098⟩⟩,⟨⟨Z1113,Z5013,(R Z7749 u41 41),Z1113⟩,⟨(R (R Z1894 u5 5) u33 33),Z5837,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u49 Z2589 49),(R Z6763 u10 10),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R u119 Z3248 119),(R Z7233 u10 10),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨Z263,Z3557,(R (R Z7356 u11 11) u75 75),Z263⟩,⟨(R Z1356 u89 89),Z5369,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u112 Z2074 112),Z6130,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2775,(R (R Z6902 u10 10) u13 13),Z2775,Z2775⟩⟩,⟨⟨Z660,Z3797,(R Z7456 u13 13),Z660⟩,⟨(R u96 Z1556 96),Z5478,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2287 112),(R Z6345 u13 13),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z2971 u50 50),Z7036,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z999,Z4789,Z7588,Z999⟩,⟨Z1770,Z5724,Z1770,Z1770⟩,⟨(R u112 Z2437 112),Z6620,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3118,Z7162,Z3118,Z3118⟩⟩,⟨⟨Z1145,Z5052,(R Z7781 u41 41),Z1145⟩,⟨Z1932,Z5869,Z1932,Z1932⟩,⟨Z2635,(R Z6781 u13 13),Z2635,Z2635⟩,⟨Z3322,(R Z7264 u10 10),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z308,Z3637,(R (R Z7375 u11 11) u75 75),Z308⟩,⟨(R u32 Z1418 32),Z5391,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2166,(R Z6212 u10 10),Z2166,Z2166⟩,⟨(R u119 Z2819 119),(R (R Z6922 u11 11) u75 75),(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z723,Z3847,Z7492,Z723⟩,⟨(R u96 Z1600 96),Z5506,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2337,Z6400,Z2337,Z2337⟩,⟨Z3008,(R (R Z7058 u11 11) u75 75),Z3008,Z3008⟩⟩,⟨⟨Z1031,Z4818,(R Z7617 u41 41),Z1031⟩,⟨Z1820,Z5768,Z1820,Z1820⟩,⟨(R u112 Z2478 112),Z6686,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨(R Z3154 u121 121),(R (R (R Z7186 u10 10) u11 11) u75 75),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u119 Z1187 119),Z5150,Z7817,(R u119 Z1187 119)⟩,⟨Z1969,Z5976,Z1969,Z1969⟩,⟨Z2666,Z6812,Z2666,Z2666⟩,⟨Z3384,(R Z7285 u10 10),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z353,Z3670,(R (R Z7397 u11 11) u75 75),Z353⟩,⟨(R u96 Z1458 96),Z5416,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2210 u41 41),(R (R Z6254 u11 11) u75 75),(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨(R u119 Z2838 119),Z6951,(R u119 Z2838 119),(R u119 Z2838 119)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z3867,(R Z7524 u41 41),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1645 96),Z5614,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2363 48),Z6456,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3046 u121 121),Z7090,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z1072,Z4903,Z7661,Z1072⟩,⟨Z1853,Z5794,Z1853,Z1853⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z6738,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨Z3202,(R Z7207 u10 10),Z3202,Z3202⟩⟩,⟨⟨(R u32 Z1221 32),Z5189,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2006 119),(R Z6035 u10 10),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u49 Z2687 49),Z6845,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3455,(R (R Z7308 u11 11) u75 75),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3463,(R (R Z7314 u11 11) u75 75),(R u66 (R u65 Z65 65) 66)⟩,⟨(R u96 Z1241 96),Z5209,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2016,Z6046,Z2016,Z2016⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6851,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z380,Z3707,(R (R Z7404 u13 13) u41 41),Z380⟩,⟨Z1481,Z5427,Z1481,Z1481⟩,⟨Z2226,(R (R Z6264 u11 11) u75 75),Z2226,Z2226⟩,⟨(R Z2861 u55 55),Z6958,(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z3872,(R Z7532 u41 41),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1650 96),Z5652,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2378 112),Z6472,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3052,(R Z7111 u41 41),Z3052,Z3052⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z4923,(R Z7668 u41 41),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1865,Z5809,Z1865,Z1865⟩,⟨(R u113 Z2553 113),(R Z6750 u10 10),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3207,(R Z7217 u10 10),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3512,(R (R Z7334 u11 11) u75 75),(R u66 Z180 66)⟩,⟨(R u25 Z1312 25),Z5323,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R u48 Z2047 48),Z6080,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2755 u50 50),(R (R Z6885 u11 11) u75 75),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R Z508 u73 73),Z3762,(R Z7425 u13 13),(R Z508 u73 73)⟩,⟨(R u32 Z1520 32),Z5455,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2260 48),(R (R Z6292 u11 11) u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u49 (R u25 Z2908 25) 49),(R Z7009 u41 41),(R u49 (R u25 Z2908 25) 49),(R u49 (R u25 Z2908 25) 49)⟩⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z4741,Z7559,(R (R Z962 u3 3) u17 17)⟩,⟨Z1749,Z5704,Z1749,Z1749⟩,⟨(R u48 Z2410 48),Z6572,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3104,Z7144,Z3104,Z3104⟩⟩,⟨⟨Z1126,Z5025,Z7767,Z1126⟩,⟨(R Z1918 u97 97),Z5849,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2604 113),(R (R Z6769 u11 11) u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3264,(R Z7251 u10 10),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3613,(R (R Z7362 u11 11) u75 75),(R u66 Z285 66)⟩,⟨(R u25 Z1362 25),Z5374,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z6170 u10 10) u11 11) u75 75),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z2780,(R Z6908 u10 10),Z2780,Z2780⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3823,(R (R Z7469 u13 13) u41 41),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1561 96),Z5486,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2318 u13 13) u41 41),Z6362,(R (R Z2318 u13 13) u41 41),(R (R Z2318 u13 13) u41 41)⟩,⟨(R Z2993 u121 121),(R Z7044 u10 10),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z1016,Z4800,Z7596,Z1016⟩,⟨(R (R Z1789 u3 3) u33 33),Z5747,(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨(R u48 Z2462 48),(R Z6632 u41 41),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3130,(R (R (R (R Z7173 u10 10) u11 11) u13 13) u75 75),Z3130,Z3130⟩⟩,⟨⟨Z1151,Z5080,(R Z7797 u41 41),Z1151⟩,⟨Z1951,Z5902,Z1951,Z1951⟩,⟨Z2646,(R Z6790 u13 13),Z2646,Z2646⟩,⟨Z3335,(R Z7270 u10 10),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3645,(R (R (R Z7381 u11 11) u41 41) u75 75),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1426 32),Z5401,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2171,(R (R (R Z6236 u11 11) u13 13) u75 75),Z2171,Z2171⟩,⟨(R u119 Z2827 119),(R (R Z6927 u11 11) u75 75),(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z765,Z3854,Z7500,Z765⟩,⟨(R u96 Z1605 96),Z5551,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2342,Z6412,Z2342,Z2342⟩,⟨Z3020,(R (R Z7063 u11 11) u75 75),Z3020,Z3020⟩⟩,⟨⟨Z1038,Z4862,Z7626,Z1038⟩,⟨Z1832,Z5779,Z1832,Z1832⟩,⟨(R u112 Z2483 112),(R Z6714 u10 10),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3166,(R (R Z7192 u10 10) u13 13),Z3166,Z3166⟩⟩,⟨⟨(R u119 Z1193 119),Z5157,(R Z7826 u41 41),(R u119 Z1193 119)⟩,⟨Z1974,Z5996,Z1974,Z1974⟩,⟨Z2671,Z6820,Z2671,Z2671⟩,⟨Z3395,(R (R (R Z7295 u11 11) u13 13) u75 75),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3488,(R (R Z7319 u11 11) u75 75),(R u66 (R u65 Z69 65) 66)⟩,⟨(R u96 Z1247 96),Z5225,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2021,Z6056,Z2021,Z2021⟩,⟨(R u119 (R u113 Z2718 113) 119),Z6858,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z404,Z3715,(R Z7409 u13 13),Z404⟩,⟨Z1502,Z5433,Z1502,Z1502⟩,⟨(R Z2237 u75 75),(R (R Z6269 u11 11) u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z2866,Z6965,Z2866,Z2866⟩⟩,⟨⟨Z922,Z3876,(R Z7539 u41 41),Z922⟩,⟨(R u96 Z1654 96),Z5669,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2388 112),Z6492,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3075,Z7117,Z3075,Z3075⟩⟩,⟨⟨Z1100,Z4938,Z7681,Z1100⟩,⟨Z1869,Z5814,Z1869,Z1869⟩,⟨(R u113 Z2557 113),(R Z6755 u10 10),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3223,(R Z7222 u10 10),Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z185,Z3521,(R (R Z7338 u11 11) u75 75),Z185⟩,⟨(R Z1333 u10 10),Z5353,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2061 112),Z6100,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2762,Z6893,Z2762,Z2762⟩⟩,⟨⟨(R Z591 u10 10),Z3767,(R Z7433 u13 13),(R Z591 u10 10)⟩,⟨(R u32 Z1533 32),Z5469,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2274 112),(R Z6312 u13 13),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z2958,(R Z7016 u41 41),Z2958,Z2958⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4752,Z7566,(R (R Z985 u67 67) u81 81)⟩,⟨(R u66 Z1754 66),Z5713,(R u66 Z1754 66),(R u66 Z1754 66)⟩,⟨(R u112 Z2430 112),Z6584,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3108,Z7151,Z3108,Z3108⟩⟩,⟨⟨Z1130,Z5030,Z7773,Z1130⟩,⟨(R (R Z1923 u69 69) u97 97),Z5858,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u119 (R u113 Z2614 113) 119),(R (R Z6773 u11 11) u75 75),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7256 u10 10),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z289,Z3617,(R (R Z7367 u11 11) u75 75),Z289⟩,⟨(R (R Z1407 u75 75) u89 89),Z5378,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2153,(R Z6182 u10 10),Z2153,Z2153⟩,⟨Z2784,(R Z6912 u10 10),Z2784,Z2784⟩⟩,⟨⟨(R Z697 u10 10),Z3829,(R Z7477 u13 13),(R Z697 u10 10)⟩,⟨(R u32 Z1575 32),Z5492,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2328,(R Z6376 u41 41),Z2328,Z2328⟩,⟨(R Z2997 u121 121),(R Z7048 u10 10),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z1021,Z4807,Z7603,Z1021⟩,⟨(R Z1812 u97 97),Z5753,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2471 48),(R Z6652 u41 41),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3135,(R (R (R Z7178 u10 10) u11 11) u75 75),Z3135,Z3135⟩⟩,⟨⟨Z1165,Z5089,Z7806,Z1165⟩,⟨Z1956,Z5934,Z1956,Z1956⟩,⟨(R Z2650 u50 50),Z6798,(R Z2650 u50 50),(R Z2650 u50 50)⟩,⟨Z3352,(R (R Z7275 u10 10) u41 41),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z336,Z3658,(R (R Z7386 u11 11) u75 75),Z336⟩,⟨(R u96 Z1440 96),Z5409,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2182,(R (R Z6242 u11 11) u75 75),Z2182,Z2182⟩,⟨(R u119 Z2831 119),(R Z6932 u13 13),(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z3859,Z7506,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1628 32),Z5582,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2349 48),Z6426,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3025,(R Z7068 u13 13),Z3025,Z3025⟩⟩,⟨⟨Z1042,Z4872,Z7647,Z1042⟩,⟨Z1845,Z5783,Z1845,Z1845⟩,⟨(R u49 Z2495 49),Z6721,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3182,(R (R Z7196 u10 10) u13 13),Z3182,Z3182⟩⟩,⟨⟨(R u32 Z1206 32),Z5172,Z7848,(R u32 Z1206 32)⟩,⟨Z1981,(R Z6004 u41 41),Z1981,Z1981⟩,⟨Z2676,Z6824,Z2676,Z2676⟩,⟨Z3434,(R (R (R (R Z7300 u11 11) u13 13) u41 41) u75 75),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3495,(R (R Z7324 u11 11) u75 75),Z141⟩,⟨(R u25 (R u9 Z1260 9) 25),Z5277,(R u25 (R u9 Z1260 9) 25),(R u25 (R u9 Z1260 9) 25)⟩,⟨Z2030,Z6066,Z2030,Z2030⟩,⟨(R u113 Z2725 113),(R Z6863 u41 41),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z498,Z3733,(R Z7414 u13 13),Z498⟩,⟨Z1512,Z5437,Z1512,Z1512⟩,⟨(R u48 Z2243 48),(R (R Z6274 u11 11) u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u119 Z2872 119),Z6992,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z927,Z3880,Z7544,Z927⟩,⟨(R u96 Z1658 96),Z5681,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2402 48),(R Z6543 u41 41),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3086,Z7132,Z3086,Z3086⟩⟩,⟨⟨Z1105,Z4960,Z7743,Z1105⟩,⟨Z1874,Z5819,Z1874,Z1874⟩,⟨(R u49 Z2577 49),(R Z6759 u10 10),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3234,(R Z7230 u10 10),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z247,Z3528,(R (R Z7353 u11 11) u75 75),Z247⟩,⟨Z1353,Z5362,Z1353,Z1353⟩,⟨(R u112 Z2070 112),(R Z6110 u13 13),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2772,Z6898,Z2772,Z2772⟩⟩,⟨⟨Z647,Z3774,(R Z7451 u13 13),Z647⟩,⟨(R u96 Z1547 96),Z5473,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2281 112),(R (R Z6324 u13 13) u41 41),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z2967 u50 50),(R Z7021 u41 41),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z991,Z4768,Z7572,Z991⟩,⟨(R u66 Z1758 66),Z5720,(R u66 Z1758 66),(R u66 Z1758 66)⟩,⟨(R u112 Z2434 112),(R Z6604 u41 41),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3114,(R Z7156 u41 41),Z3114,Z3114⟩⟩,⟨⟨Z1142,Z5040,(R Z7777 u41 41),Z1142⟩,⟨Z1929,Z5864,Z1929,Z1929⟩,⟨Z2628,(R (R Z6778 u11 11) u75 75),Z2628,Z2628⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7260 u10 10),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z293,Z3632,(R (R Z7371 u11 11) u75 75),Z293⟩,⟨(R Z1411 u75 75),Z5388,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2162 u10 10),(R Z6196 u10 10),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u119 Z2816 119),(R (R Z6918 u11 11) u75 75),(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z706,Z3842,(R Z7488 u13 13),Z706⟩,⟨(R u32 Z1581 32),Z5503,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2334,Z6392,Z2334,Z2334⟩,⟨Z3004,(R (R Z7054 u11 11) u75 75),Z3004,Z3004⟩⟩,⟨⟨Z1025,Z4811,(R Z7612 u41 41),Z1025⟩,⟨(R (R Z1817 u67 67) u97 97),Z5760,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2475 112),Z6672,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3151,(R (R (R Z7182 u10 10) u11 11) u75 75),Z3151,Z3151⟩⟩,⟨⟨(R u119 Z1181 119),Z5107,Z7811,(R u119 Z1181 119)⟩,⟨Z1960,(R Z5964 u10 10),Z1960,Z1960⟩,⟨Z2663,Z6808,Z2663,Z2663⟩,⟨Z3375,(R Z7281 u10 10),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3665,(R (R Z7391 u11 11) u75 75),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1451 96),Z5413,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2188,(R (R Z6246 u11 11) u75 75),Z2188,Z2188⟩,⟨(R u119 Z2835 119),(R Z6941 u13 13),(R u119 Z2835 119),(R u119 Z2835 119)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z3863,Z7511,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1642 32),Z5596,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2360 48),Z6440,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3035,Z7083,Z3035,Z3035⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4892,Z7655,(R (R Z1067 u5 5) u17 17)⟩,⟨Z1850,Z5787,Z1850,Z1850⟩,⟨(R u113 Z2506 113),(R Z6731 u10 10),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3191,(R (R Z7201 u10 10) u13 13),Z3191,Z3191⟩⟩,⟨⟨(R u32 Z1216 32),Z5183,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z1998 u55 55),Z6024,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2680,(R Z6841 u41 41),Z2680,Z2680⟩,⟨Z3451,(R (R (R Z7305 u11 11) u13 13) u75 75),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3501,(R (R Z7329 u11 11) u75 75),Z161⟩,⟨(R u25 (R u9 Z1270 9) 25),Z5308,(R u25 (R u9 Z1270 9) 25),(R u25 (R u9 Z1270 9) 25)⟩,⟨(R u48 Z2039 48),(R Z6074 u41 41),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2748,Z6873,Z2748,Z2748⟩⟩,⟨⟨(R u66 Z502 66),Z3758,(R Z7420 u13 13),(R u66 Z502 66)⟩,⟨Z1516,Z5441,Z1516,Z1516⟩,⟨(R u48 Z2253 48),(R (R Z6288 u11 11) u75 75),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u49 Z2895 49),Z7000,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z943,Z3884,(R Z7549 u41 41),Z943⟩,⟨(R (R Z1734 u2 2) u33 33),Z5697,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2406 48),Z6552,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3099,(R Z7138 u41 41),Z3099,Z3099⟩⟩,⟨⟨Z1114,Z5014,(R Z7751 u41 41),Z1114⟩,⟨(R (R Z1896 u5 5) u33 33),Z5839,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u49 Z2590 49),(R (R (R Z6764 u11 11) u13 13) u75 75),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3250,(R Z7237 u10 10),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z267,Z3559,(R (R Z7357 u11 11) u75 75),Z267⟩,⟨(R Z1357 u89 89),Z5370,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u112 Z2076 112),Z6148,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2776,(R Z6903 u10 10),Z2776,Z2776⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3799,(R Z7458 u13 13),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1557 96),Z5479,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2292,(R Z6347 u13 13),Z2292,Z2292⟩,⟨Z2984,(R (R (R Z7037 u10 10) u11 11) u75 75),Z2984,Z2984⟩⟩,⟨⟨Z1001,Z4791,(R Z7590 u41 41),Z1001⟩,⟨Z1771,Z5734,Z1771,Z1771⟩,⟨(R u48 Z2456 48),Z6624,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3120,Z7165,Z3120,Z3120⟩⟩,⟨⟨Z1146,Z5053,Z7785,Z1146⟩,⟨Z1934,Z5870,Z1934,Z1934⟩,⟨Z2636,(R Z6783 u13 13),Z2636,Z2636⟩,⟨Z3326,(R (R Z7265 u10 10) u41 41),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z309,Z3639,(R (R Z7376 u11 11) u75 75),Z309⟩,⟨(R u32 Z1419 32),Z5393,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2167,(R Z6216 u10 10),Z2167,Z2167⟩,⟨(R u119 Z2820 119),(R (R Z6923 u11 11) u75 75),(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z3848,Z7493,(R (R Z747 u11 11) u13 13)⟩,⟨(R u96 Z1601 96),Z5508,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2338,Z6402,Z2338,Z2338⟩,⟨Z3009,(R (R Z7059 u11 11) u75 75),Z3009,Z3009⟩⟩,⟨⟨Z1034,Z4829,Z7620,Z1034⟩,⟨Z1821,Z5770,Z1821,Z1821⟩,⟨(R u112 Z2479 112),Z6688,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨(R Z3156 u121 121),(R (R (R Z7187 u10 10) u11 11) u75 75),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u119 Z1189 119),Z5151,(R Z7818 u41 41),(R u119 Z1189 119)⟩,⟨Z1970,Z5980,Z1970,Z1970⟩,⟨Z2667,Z6813,Z2667,Z2667⟩,⟨Z3385,(R Z7286 u10 10),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z354,Z3675,(R Z7398 u13 13),Z354⟩,⟨Z1463,Z5417,Z1463,Z1463⟩,⟨(R (R Z2212 u11 11) u41 41),(R (R Z6258 u11 11) u75 75),(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨(R u119 Z2839 119),(R Z6952 u41 41),(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨Z883,Z3868,Z7525,Z883⟩,⟨(R u96 Z1646 96),Z5623,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2364 48),Z6460,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3047 u121 121),Z7097,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z1077,Z4914,Z7662,Z1077⟩,⟨Z1854,Z5801,Z1854,Z1854⟩,⟨(R u113 Z2549 113),Z6740,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3203,(R (R Z7208 u10 10) u41 41),Z3203,Z3203⟩⟩,⟨⟨(R u96 Z1229 96),Z5192,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2009 119),(R Z6036 u10 10),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u49 Z2688 49),Z6847,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3456,(R (R Z7310 u11 11) u75 75),Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39733 ok39733)
