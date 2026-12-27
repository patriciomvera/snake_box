import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s20189 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6862972505321892069400) (lf 57349) (lf 57349)) (node (lf 168229171806259) (lf 7600977391653600460852) (lf 168229171806259) (lf 168229171806259)) (node (lf 14564384981) (lf 137447141310484) (lf 14564384981) (lf 14564384981)) (lf 3219847)) (node (node (lf 43432789794827) (lf 7527091322972686172188) (lf 43432789794827) (lf 43432789794827)) (node (lf 1548349) (lf 74773770280968) (lf 1548349) (lf 1548349)) (node (lf 761889) (lf 6979731492) (lf 761889) (lf 761889)) (lf 3391797)) (node (node (lf 119859250970780) (lf 9371756729744811786280) (lf 119859250970780) (lf 119859250970780)) (node (lf 1468220762355195910) (lf 891787497707847688) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 132507192090831) (lf 1125993373518823466) (lf 132507192090831) (lf 132507192090831)) (lf 3408241)) (node (node (lf 128655344107691) (lf 8043618180232095678508) (lf 128655344107691) (lf 128655344107691)) (node (lf 8781650092566125265038) (lf 1071933684510654476) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 113643749955258445145505848) (lf 8855211853688846254096))) (node (node (node (lf 2617319431) (lf 7527091320773662916632) (lf 2617319431) (lf 2617319431)) (node (lf 134153036562613) (lf 7527109351664846848054) (lf 134153036562613) (lf 134153036562613)) (node (lf 14832853195) (lf 130849265975318) (lf 14832853195) (lf 14832853195)) (lf 3457297)) (node (node (lf 44531361898509) (lf 8043708243428550230044) (lf 44531361898509) (lf 44531361898509)) (node (lf 4228341815) (lf 4563697697) (lf 4228341815) (lf 4228341815)) (node (lf 958569) (lf 108858631045156) (lf 958569) (lf 958569)) (lf 3342661)) (node (node (lf 270361) (lf 8043681228427855724584) (lf 270361) (lf 270361)) (node (lf 114912455614601) (lf 7305658325498614562824) (lf 114912455614601) (lf 114912455614601)) (node (lf 111225898279995991730552880) (lf 134148204068914) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3219847)) (node (node (lf 1062946280693907596) (lf 7896134299634698403884) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027432137) (lf 1062927584633061390) (lf 14027432137) (lf 14027432137)) (lf 140204713140411) (lf 7822239221555506102288))) (node (node (node (lf 110512261177481) (lf 7896161310237346398232) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825655861) (lf 7896161326730020814902) (lf 3825655861) (lf 3825655861)) (node (lf 14832804045) (lf 111057654333462) (lf 14832804045) (lf 14832804045)) (lf 3473693)) (node (node (lf 46732801155093) (lf 7822203200455068467230) (lf 46732801155093) (lf 46732801155093)) (node (lf 17114325167) (lf 8657715268) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642313) (lf 129749620686884) (lf 66528037642313) (lf 66528037642313)) (lf 3457357)) (node (node (lf 1324083581899038726) (lf 9371927866530652176424) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 42336231399437) (lf 639588115316588556) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104933028021) (lf 137447141425220) (lf 139104933028021) (lf 139104933028021)) (lf 6641512492847125954576)) (node (node (lf 131403384971407) (lf 7822230230848925761582) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762089264516544363790356) (lf 91262015537172) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139105067049149) (lf 6346382606463792283672))) (node (node (node (lf 42334217707533) (lf 7822194192156302082076) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416524441) (lf 9371909862027747311674) (lf 12416524441) (lf 12416524441)) (node (lf 14967070935) (lf 1125991174495322148) (lf 14967070935) (lf 14967070935)) (lf 3244331)) (node (node (lf 84628054252200188107210772) (lf 6641611585233067819048) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1515681) (lf 639585916293333000) (lf 1515681) (lf 1515681)) (node (lf 7315497005) (lf 91266444984358) (lf 7315497005) (lf 7315497005)) (lf 3490139)) (node (node (lf 57727112224777) (lf 8855247897879028072492) (lf 57727112224777) (lf 57727112224777)) (node (lf 43435743043599) (lf 76971317166092) (lf 43435743043599) (lf 43435743043599)) (node (lf 140204444672231) (lf 1107994367903989830) (lf 140204444672231) (lf 140204444672231)) (lf 6862945479326081286160)) (node (node (lf 3288670225) (lf 7527091336166825705524) (lf 3288670225) (lf 3288670225)) (node (lf 135804250415303) (lf 1098969576328445972) (lf 135804250415303) (lf 135804250415303)) (lf 115457138711701987074490430) (lf 7600815246673852039192)))) (node (node (node (node (lf 872488965) (lf 7822203197156533583896) (lf 872488965) (lf 872488965)) (node (lf 33538661834773) (lf 9371864822732938641460) (lf 33538661834773) (lf 33538661834773)) (node (lf 14564368585) (lf 134148203888660) (lf 14564368585) (lf 14564368585)) (lf 3318163)) (node (node (lf 81605370723245044522893318) (lf 7527109337371195686940) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 4094074925) (lf 1062926485121409036) (lf 4094074925) (lf 4094074925)) (node (lf 1827037) (lf 137447141163044) (lf 1827037) (lf 1827037)) (lf 3359035)) (node (node (lf 85837127663781805736230924) (lf 7822239234749645635624) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 126457663258823) (lf 765686706262540296) (lf 126457663258823) (lf 126457663258823)) (node (lf 140203907735759) (lf 1098971775352242218) (lf 140203907735759) (lf 140203907735759)) (lf 3211639)) (node (node (lf 59926403964965) (lf 7822320301741961707564) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465225) (lf 8707773006888699510796) (lf 5436465225) (lf 5436465225)) (lf 1153058410315284664) (lf 7379481334988652527632))) (node (node (node (lf 4764852231) (lf 9371765728147973521432) (lf 4764852231) (lf 4764852231)) (node (lf 65424633258023) (lf 9371783759039157452854) (lf 65424633258023) (lf 65424633258023)) (node (lf 1126021967399051466) (lf 93463052107798) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3211543)) (node (node (lf 44531361882121) (lf 9371900838335818137628) (lf 44531361882121) (lf 44531361882121)) (node (lf 4228309039) (lf 5503221793) (lf 4228309039) (lf 4228309039)) (node (lf 892997) (lf 1107994367903711268) (lf 892997) (lf 892997)) (lf 3342663)) (node (node (lf 1319065) (lf 7896125290236420390952) (lf 1319065) (lf 1319065)) (node (lf 1663051) (lf 765686708007419912) (lf 1663051) (lf 1663051)) (node (lf 9445818464107209818288) (lf 1071965570347876420) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3342715)) (node (node (lf 25841409253391) (lf 8043735273822407524396) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027399313) (lf 1125977980355772430) (lf 14027399313) (lf 14027399313)) (lf 139105067032763) (lf 8043618164838932889616))) (node (node (node (lf 109962438312073) (lf 7379454319987958022172) (lf 109962438312073) (lf 109962438312073)) (node (lf 3825639465) (lf 9371927874227233570870) (lf 3825639465) (lf 3825639465)) (node (lf 16980353181) (lf 134148204068886) (lf 16980353181) (lf 16980353181)) (lf 3440927)) (node (node (lf 30238650343447) (lf 7822239229252087496734) (lf 30238650343447) (lf 30238650343447)) (node (lf 1056825) (lf 17247830084) (lf 1056825) (lf 1056825)) (node (lf 16846266603) (lf 137447141605412) (lf 16846266603) (lf 16846266603)) (lf 3162451)) (node (node (lf 100067236446375) (lf 7527055302971760164908) (lf 100067236446375) (lf 100067236446375)) (node (lf 100344827939109294114897932) (lf 76970377510924) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135041812513849524) (lf 135247849914436) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 7822104113566684741648)) (node (node (lf 8781442908838841073806) (lf 7379517380278345973806) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134155184308437) (lf 108856349065236) (lf 134155184308437) (lf 134155184308437)) (lf 139104127525053) (lf 7526974227183351070744))) (node (node (node (lf 112711552868493) (lf 6641611578635998052380) (lf 112711552868493) (lf 112711552868493)) (node (lf 33539064487979) (lf 7896161336625625464904) (lf 33539064487979) (lf 33539064487979)) (node (lf 14967038159) (lf 909820588183601188) (lf 14967038159) (lf 14967038159)) (lf 3375405)) (node (node (lf 101165808427144) (lf 7600842277067709333544) (lf 101165808427144) (lf 101165808427144)) (node (lf 46734412161093) (lf 747672307484491784) (lf 46734412161093) (lf 46734412161093)) (node (lf 139104396091565) (lf 1098969576328806438) (lf 139104396091565) (lf 139104396091565)) (lf 3375457)) (node (node (lf 101166882300070) (lf 7379517379178834346028) (lf 101166882300070) (lf 101166882300070)) (node (lf 100949364644900102929432590) (lf 1125976880844144652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905775440055) (lf 1107996566927245386) (lf 136905775440055) (lf 136905775440055)) (lf 7895963147455695224848)) (node (node (lf 11879702697) (lf 7379535397975390371892) (lf 11879702697) (lf 11879702697)) (node (lf 135254830145734) (lf 1098971775351734292) (lf 135254830145734) (lf 135254830145734)) (lf 9445881521099733975230) (lf 6420241640352802766872)))) (node (node (node (node (lf 1409392645) (lf 7379508360984463310872) (lf 1409392645) (lf 1409392645)) (node (lf 31339638464533) (lf 9371873829932193398836) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564270233) (lf 137447141605396) (lf 14564270233) (lf 14564270233)) (lf 3482023)) (node (node (lf 113811198828687) (lf 9371783744745506291740) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685107373) (lf 5503197204) (lf 12685107373) (lf 12685107373)) (node (lf 1810641) (lf 6979878948) (lf 1810641) (lf 1810641)) (lf 3375425)) (node (node (lf 10551960982613844549654) (lf 7527109343968265453608) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 48933166964805) (lf 909801896485879816) (lf 48933166964805) (lf 48933166964805)) (node (lf 140203773485231) (lf 5503483954) (lf 140203773485231) (lf 140203773485231)) (lf 3375481)) (node (node (lf 59926403915789) (lf 9150485875051465343020) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448785) (lf 747675606019391502) (lf 5436448785) (lf 5436448785)) (lf 2056315) (lf 7379508356586416799760))) (node (node (node (lf 1122313) (lf 7527172385566955733016) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407855638) (lf 8043681236124437119030) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241869853) (lf 6979878934) (lf 6241869853) (lf 6241869853)) (lf 3408153)) (node (node (lf 79724190736521) (lf 7527028273677414498334) (lf 79724190736521) (lf 79724190736521)) (node (lf 8523341855) (lf 129749620129825) (lf 8523341855) (lf 8523341855)) (node (lf 565285) (lf 1062960569982205988) (lf 565285) (lf 565285)) (lf 3490121)) (node (node (lf 3557105701) (lf 7896134297435675148328) (lf 3557105701) (lf 3557105701)) (node (lf 1486237360156401674) (lf 891787497708224520) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16846332147) (lf 111056177938500) (lf 16846332147) (lf 16846332147)) (lf 3408255)) (node (node (lf 91277957943850287122169870) (lf 9371909854331165917228) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 185823505580115) (lf 78069889384462) (lf 185823505580115) (lf 185823505580115)) (lf 9372081034555501002938) (lf 7896107262643771342864))) (node (node (node (lf 5033271307) (lf 7895963154052764991516) (lf 5033271307) (lf 5033271307)) (node (lf 8120639529) (lf 7822338323837052616762) (lf 8120639529) (lf 8120639529)) (node (lf 8523604059) (lf 91264028819492) (lf 8523604059) (lf 8523604059)) (lf 3309861)) (node (node (lf 10256632915856673923078) (lf 6862963506918730334248) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1564857) (lf 134148203888673) (lf 1564857) (lf 1564857)) (node (lf 16040943819) (lf 1126029657402867748) (lf 16040943819) (lf 16040943819)) (lf 3293523)) (node (node (lf 126456052433063) (lf 6715425585324827770924) (lf 126456052433063) (lf 126456052433063)) (node (lf 130305886871693) (lf 76970377527308) (lf 130305886871693) (lf 130305886871693)) (node (lf 69827109511223) (lf 1108015258624950340) (lf 69827109511223) (lf 69827109511223)) (lf 6641530507245635469328)) (node (node (lf 1450033) (lf 7527172397661583638574) (lf 1450033) (lf 1450033)) (node (lf 65426781003847) (lf 129749620129812) (lf 65426781003847) (lf 65426781003847)) (lf 9445872513899808129212) (lf 6198817661073102192664))) (node (node (node (lf 112161730035853) (lf 7527082315773431414812) (lf 112161730035853) (lf 112161730035853)) (node (lf 11585104751533025091634) (lf 9371900864724097204300) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14966972575) (lf 1071950177184858148) (lf 14966972575) (lf 14966972575)) (lf 3506477)) (node (node (lf 14698143901) (lf 9371729708147047514152) (lf 14698143901) (lf 14698143901)) (node (lf 5704884293) (lf 74773770174472) (lf 5704884293) (lf 5704884293)) (node (lf 1135037413930401964) (lf 891806189405896746) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3490145)) (node (node (lf 32438747504683) (lf 7896026213243641315372) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813078204559) (lf 765688905822715916) (lf 113813078204559) (lf 113813078204559)) (node (lf 140204310323415) (lf 1071986461069115496) (lf 140204310323415) (lf 140204310323415)) (lf 6641602564839673528336)) (node (node (lf 11879686289) (lf 7896044232040197341236) (lf 11879686289) (lf 11879686289)) (node (lf 8120901719) (lf 134148203626516) (lf 8120901719) (lf 8120901719)) (lf 1056889) (lf 7527046284777389129752)))) (node (node (node (node (lf 4630683653) (lf 7896017195049270280216) (lf 4630683653) (lf 4630683653)) (node (lf 64324987297813) (lf 8043744285419708792884) (lf 64324987297813) (lf 64324987297813)) (node (lf 67626341195859) (lf 108856349065238) (lf 67626341195859) (lf 67626341195859)) (lf 3178765)) (node (node (lf 113261375897743) (lf 7822338307344378200092) (lf 113261375897743) (lf 113261375897743)) (node (lf 16980091061) (lf 93461307228193) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 135247849619492) (lf 1990887) (lf 1990887)) (lf 3506497)) (node (node (lf 14966579343) (lf 7527172394363048755240) (lf 14966579343) (lf 14966579343)) (node (lf 57729259970569) (lf 1098953083654012936) (lf 57729259970569) (lf 57729259970569)) (node (lf 9372022478413690945710) (lf 134148203774002) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3473785)) (node (node (lf 130304007577771) (lf 7896125292435443646508) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448525) (lf 78069889269774) (lf 14027448525) (lf 14027448525)) (lf 1702429936633724986) (lf 8043591143241168617488))) (node (node (node (lf 40134926082057) (lf 8043681219631762702360) (lf 40134926082057) (lf 40134926082057)) (node (lf 1107989974287311014) (lf 7896125297933001785398) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 105181121517887267174711324) (lf 135247849619478) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 3522841)) (node (node (lf 29139004497941) (lf 6641602572536254922782) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819292335) (lf 135247849472033) (lf 12819292335) (lf 12819292335)) (node (lf 16577781959) (lf 1126010965704917028) (lf 16577781959) (lf 16577781959)) (lf 3260747)) (node (node (lf 3557072901) (lf 8043735271623384268840) (lf 3557072901) (lf 3557072901)) (node (lf 128656686547147) (lf 909801898499457032) (lf 128656686547147) (lf 128656686547147)) (node (lf 7852433461) (lf 1107996566926999620) (lf 7852433461) (lf 7852433461)) (lf 3539327)) (node (node (lf 97318524477583) (lf 6715425586424339398702) (lf 97318524477583) (lf 97318524477583)) (node (lf 46734814781461) (lf 2416099348) (lf 46734814781461) (lf 46734814781461)) (lf 2072701) (lf 8043708236831480463376))) (node (node (node (lf 1155085) (lf 6715389547731715719196) (lf 1155085) (lf 1155085)) (node (lf 12416639129) (lf 7896161328929044070458) (lf 12416639129) (lf 12416639129)) (node (lf 6376054815) (lf 91266444738596) (lf 6376054815) (lf 6376054815)) (lf 3309863)) (node (node (lf 1253401) (lf 7822194198753371848744) (lf 1253401) (lf 1253401)) (node (lf 1548473) (lf 630578719186059272) (lf 1548473) (lf 1548473)) (node (lf 15772246187) (lf 1126035154961088548) (lf 15772246187) (lf 15772246187)) (lf 3359063)) (node (node (lf 26940786663433) (lf 7600869300864496861228) (lf 26940786663433) (lf 26940786663433)) (node (lf 990906280989769868) (lf 76969169682444) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1684415537855774774) (lf 1108019656671526980) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 7822131135164449013776)) (node (node (lf 7583703087) (lf 9371864819434403758126) (lf 7583703087) (lf 7583703087)) (node (lf 65426780905495) (lf 137447141048340) (lf 65426780905495) (lf 65426780905495)) (lf 69827243728991) (lf 6715371531134182948888))) (node (node (node (lf 25840603766799) (lf 8043591149838238384156) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819325099) (lf 9371900865823608832078) (lf 12819325099) (lf 12819325099)) (node (lf 1056863) (lf 4563812388) (lf 1056863) (lf 1056863)) (lf 3195187)) (node (node (lf 1532063) (lf 7600869298665473605672) (lf 1532063) (lf 1532063)) (node (lf 1630279) (lf 747672307484508168) (lf 1630279) (lf 1630279)) (node (lf 69826438094895) (lf 1062942977796112426) (lf 69826438094895) (lf 69826438094895)) (lf 3244399)) (node (node (lf 1342104577880973322) (lf 7527109346167288709164) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 8781650092566125297862) (lf 891789696731480076) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9372063017957162926262) (lf 7527046280379342618640)) (node (node (lf 16174686353) (lf 7600959377255090946100) (lf 16174686353) (lf 16174686353)) (node (lf 5973385241) (lf 129749620391956) (lf 5973385241) (lf 5973385241)) (lf 2105593) (lf 8043555118842196099096))))) (node (node (node (node (node (lf 90117) (lf 7379481339386699038744) (lf 90117) (lf 90117)) (node (lf 1482805) (lf 7822338320538517733428) (lf 1482805) (lf 1482805)) (node (lf 14564384969) (lf 108858631045140) (lf 14564384969) (lf 14564384969)) (lf 3227907)) (node (node (lf 43433863536651) (lf 7822239228152575868956) (lf 43433863536651) (lf 43433863536651)) (node (lf 4094124085) (lf 76974471151628) (lf 4094124085) (lf 4094124085)) (node (lf 729169) (lf 130849266090020) (lf 729169) (lf 729169)) (lf 3424565)) (node (node (lf 10478020867438799912972) (lf 6863008542915004121128) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1468220762757849094) (lf 74773770190856) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 140203907735783) (lf 1098971775352061994) (lf 140203907735783) (lf 140203907735783)) (lf 3457393)) (node (node (lf 128655344124075) (lf 9371783753541599313964) (lf 128655344124075) (lf 128655344124075)) (node (lf 8781650092016033906830) (lf 1098955282677530636) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 113643749955257345633878072) (lf 9150359758868735950864))) (node (node (node (lf 4764803079) (lf 7822239225953552613400) (lf 4764803079) (lf 4764803079)) (node (lf 134153036562613) (lf 7822257256844736544822) (lf 134153036562613) (lf 134153036562613)) (node (lf 14967070923) (lf 134148203511830) (lf 14967070923) (lf 14967070923)) (lf 3490065)) (node (node (lf 26939175854089) (lf 9371873816738053865500) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228341807) (lf 10805084196) (lf 4228341807) (lf 4228341807)) (node (lf 860229) (lf 1062958370958917668) (lf 860229) (lf 860229)) (lf 3211591)) (node (node (lf 270353) (lf 9371846801737359360040) (lf 270353) (lf 270353)) (node (lf 119310502125705) (lf 747672310437429256) (lf 119310502125705) (lf 119310502125705)) (node (lf 111225898279994892218925104) (lf 909835981346619460) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3244411)) (node (node (lf 1062952877763674252) (lf 8043708252224643252268) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16174948557) (lf 1071934784022020110) (lf 16174948557) (lf 16174948557)) (lf 139105067229403) (lf 7527109330774125920272))) (node (node (node (lf 110512261243017) (lf 9371900836136794882072) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825655849) (lf 9371900852629469298742) (lf 3825655849) (lf 3825655849)) (node (lf 16980353237) (lf 6979993622) (lf 16980353237) (lf 16980353237)) (lf 3490077)) (node (node (lf 46732801187861) (lf 7527082316872943042590) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325151) (lf 6979878945) (lf 17114325151) (lf 17114325151)) (node (lf 62129453998121) (lf 130849266532388) (lf 62129453998121) (lf 62129453998121)) (lf 3490125)) (node (node (lf 1324087979945549830) (lf 6641611587432091074604) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 59928551710733) (lf 639588117464072204) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135043461982863572) (lf 129749620686916) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 6715299469142098378768)) (node (node (lf 105015105872015) (lf 7896017207143898185774) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762974726248130400632852) (lf 93461307228180) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664527069) (lf 6420169582758764707864))) (node (node (node (lf 42334217805837) (lf 7895981168451274506268) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622825) (lf 9371927876426256826426) (lf 16711622825) (lf 16711622825)) (node (lf 14967070927) (lf 93461844148260) (lf 14967070927) (lf 14967070927)) (lf 3260715)) (node (node (lf 84628054252200188107210760) (lf 6715398561528040243240) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 2105529) (lf 6124958618387998687240) (lf 2105529) (lf 2105529)) (node (lf 139104396091627) (lf 1071947978161815590) (lf 139104396091627) (lf 139104396091627)) (lf 3539291)) (node (node (lf 89462576903014139050622984) (lf 9150395803058917769260) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 61028197556239) (lf 76972793561100) (lf 61028197556239) (lf 61028197556239)) (node (lf 140204444672215) (lf 1126008766681907270) (lf 140204444672215) (lf 140204444672215)) (lf 7379454313390888255504)) (node (node (lf 7583703081) (lf 7822239241346715402292) (lf 7583703081) (lf 7583703081)) (node (lf 135804653068487) (lf 93463052107796) (lf 135804653068487) (lf 135804653068487)) (lf 140204578889967) (lf 7822176175558769311768)))) (node (node (node (node (lf 1409359877) (lf 9371729699350954491928) (lf 1409359877) (lf 1409359877)) (node (lf 29140480991253) (lf 7822347327737772490804) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711885013) (lf 130849266532372) (lf 16711885013) (lf 16711885013)) (lf 3326211)) (node (node (lf 96217938927759) (lf 7600896313666168111132) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094074909) (lf 10804822036) (lf 4094074909) (lf 4094074909)) (node (lf 1827033) (lf 108856349327396) (lf 1827033) (lf 1827033)) (lf 3391803)) (node (node (lf 14832345229) (lf 7896026211044618059816) (lf 14832345229) (lf 14832345229)) (node (lf 126458200129735) (lf 74770146426888) (lf 126458200129735) (lf 126458200129735)) (node (lf 140203907735727) (lf 1107978974741200938) (lf 140203907735727) (lf 140203907735727)) (lf 3252619)) (node (node (lf 33538124898317) (lf 7896107278036934131756) (lf 33538124898317) (lf 33538124898317)) (node (lf 7583965263) (lf 78067741655054) (lf 7583965263) (lf 7583965263)) (lf 9445854497302812229816) (lf 7527055287578597376016))) (node (node (node (lf 2617434119) (lf 7822257240352062128152) (lf 2617434119) (lf 2617434119)) (node (lf 65424633258007) (lf 7527172402059630149686) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810525) (lf 93465468026902) (lf 1810525) (lf 1810525)) (lf 3277079)) (node (node (lf 82209907429036952849072140) (lf 9371909845535072895004) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8523341879) (lf 6979616801) (lf 8523341879) (lf 8523341879)) (node (lf 892965) (lf 1126008766681628708) (lf 892965) (lf 892965)) (lf 3408201)) (node (node (lf 1319057) (lf 8043699242826365239336) (lf 1319057) (lf 1319057)) (node (lf 50033081294923) (lf 765686710423339016) (lf 50033081294923) (lf 50033081294923)) (node (lf 1153054011731607728) (lf 1098987168514752580) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3416479)) (node (node (lf 61026049810471) (lf 8855392013067104190508) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174948497) (lf 747675608032788494) (lf 16174948497) (lf 16174948497)) (lf 140204578660539) (lf 7527172381168909221904))) (node (node (node (lf 900812294652559497) (lf 7527028272577902870556) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3825639449) (lf 7896107285733515526202) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 137447141605398) (lf 1826911) (lf 1826911)) (lf 3473695)) (node (node (lf 47830836387863) (lf 6420241649148895789096) (lf 47830836387863) (lf 47830836387863)) (node (lf 1056817) (lf 134148203773985) (lf 1056817) (lf 1056817)) (node (lf 15906726091) (lf 1071986461069115428) (lf 15906726091) (lf 15906726091)) (lf 3195219)) (node (node (lf 1035927981531660455) (lf 7600842279266732589100) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 114912724082829) (lf 76971317035020) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135043461982617780) (lf 137447141605444) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 7895891089861657165840)) (node (node (lf 8781505959783715651726) (lf 7822239238048180518958) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1761367) (lf 111055640756244) (lf 1761367) (lf 1761367)) (lf 9445872513900345131228) (lf 7822122132363240767512))) (node (node (node (lf 112711552966797) (lf 9371729701549977747484) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638576115755) (lf 9371900862525073948744) (lf 34638576115755) (lf 34638576115755)) (node (lf 17114587351) (lf 93463991631908) (lf 17114587351) (lf 17114587351)) (lf 3391789)) (node (node (lf 118759605141657) (lf 7822203205952626606120) (lf 118759605141657) (lf 118759605141657)) (node (lf 5167980613) (lf 74770146295816) (lf 5167980613) (lf 5167980613)) (node (lf 139104127393965) (lf 1062940778773151782) (lf 139104127393965) (lf 139104127393965)) (lf 3408225)) (node (node (lf 828759099802173576) (lf 7527091331768779194412) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 114912858300615) (lf 747674507313201164) (lf 114912858300615) (lf 114912858300615)) (node (lf 136905775308983) (lf 1126010965705162826) (lf 136905775308983) (lf 136905775308983)) (lf 8043537100045640073232)) (node (node (lf 11879702673) (lf 7527109350565335220276) (lf 11879702673) (lf 11879702673)) (node (lf 1777753) (lf 4563812372) (lf 1777753) (lf 1777753)) (lf 9445881521099197104318) (lf 6641602569237720039448)))) (node (node (node (node (lf 2483134469) (lf 7527082313574408159256) (lf 2483134469) (lf 2483134469)) (node (lf 64325255864357) (lf 7896161325630509187124) (lf 64325255864357) (lf 64325255864357)) (node (lf 16711884953) (lf 1126030756914511892) (lf 16711884953) (lf 16711884953)) (lf 3514795)) (node (node (lf 95668115996815) (lf 7822320292945868685340) (lf 95668115996815) (lf 95668115996815)) (node (lf 12685107357) (lf 8657715220) (lf 12685107357) (lf 12685107357)) (node (lf 1777873) (lf 129749620391972) (lf 1777873) (lf 1777873)) (lf 3408193)) (node (node (lf 10551960982613844549646) (lf 7600896320263237877800) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 57729259987013) (lf 74773770305544) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203773452463) (lf 6979878962) (lf 140203773452463) (lf 140203773452463)) (lf 3408249)) (node (node (lf 90673421238059478307651596) (lf 9371846803936382615596) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7583965257) (lf 78069889155086) (lf 7583965257) (lf 7583965257)) (lf 69827377979451) (lf 7527082309176361648144))) (node (node (node (lf 22541666230281) (lf 7600959361861928157208) (lf 22541666230281) (lf 22541666230281)) (node (lf 93696104730989123407757334) (lf 9371846809433940754486) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241820749) (lf 129749620391958) (lf 6241820749) (lf 6241820749)) (lf 3424537)) (node (node (lf 7674638256168252850316) (lf 7822176178857304195102) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819325111) (lf 135247849357345) (lf 12819325111) (lf 12819325111)) (node (lf 16577847527) (lf 1071967769371164708) (lf 16577847527) (lf 16577847527)) (lf 3539273)) (node (node (lf 2751766533) (lf 8043708250025619996712) (lf 2751766533) (lf 2751766533)) (node (lf 1486237360290619402) (lf 74773770567688) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16846348531) (lf 111057654333508) (lf 16846348531) (lf 16846348531)) (lf 3441023)) (node (node (lf 91277957943850287122137102) (lf 8855419034664868462636) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 185823505596499) (lf 891790796243107854) (lf 185823505596499) (lf 185823505596499)) (lf 9372081034554964132026) (lf 9371846788543219826704))) (node (node (node (lf 2885804043) (lf 8043537106642709839900) (lf 2885804043) (lf 2885804043)) (node (lf 8120639513) (lf 7896125300132025040954) (lf 8120639513) (lf 8120639513)) (node (lf 6376087583) (lf 891803990382395428) (lf 6376087583) (lf 6376087583)) (lf 3211559)) (node (node (lf 10256777031044749778950) (lf 7379472340983537303592) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1564849) (lf 1108019656671526945) (lf 1564849) (lf 1564849)) (node (lf 16040943787) (lf 1108016358136594468) (lf 16040943787) (lf 16040943787)) (lf 3342675)) (node (node (lf 1384489) (lf 6862999537914772619308) (lf 1384489) (lf 1384489)) (node (lf 130306155323533) (lf 76972793446412) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528440148023) (lf 1126029657402867780) (lf 66528440148023) (lf 66528440148023)) (lf 6862891436130552741904)) (node (node (lf 3288719405) (lf 7600959373956556062766) (lf 3288719405) (lf 3288719405)) (node (lf 47834326425623) (lf 130849265975316) (lf 47834326425623) (lf 47834326425623)) (lf 9445872510601273245884) (lf 6346436649659320827928))) (node (node (node (lf 918828892453732493) (lf 7600869292068403839004) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11585104751533025091626) (lf 9371909871923351961676) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 17114587295) (lf 1098971775351734308) (lf 17114587295) (lf 17114587295)) (lf 3359023)) (node (node (lf 1532061) (lf 6715425583125804515368) (lf 1532061) (lf 1532061)) (node (lf 5167947781) (lf 1071931485487005704) (lf 5167947781) (lf 5167947781)) (node (lf 1135039063399170220) (lf 909820588183814186) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3514795)) (node (node (lf 32438747488267) (lf 8043600165833586163756) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405532717199) (lf 765688907030675468) (lf 131405532717199) (lf 131405532717199)) (node (lf 140204310192311) (lf 1099009158747635816) (lf 140204310192311) (lf 140204310192311)) (lf 6715389541134645952528)) (node (node (lf 16174686381) (lf 8043618184630142189620) (lf 16174686381) (lf 16174686381)) (node (lf 5973401625) (lf 108856349327380) (lf 5973401625) (lf 5973401625)) (lf 1056881) (lf 7600833261072361553944)))) (node (node (node (node (lf 4630814725) (lf 9371756720948718764056) (lf 4630814725) (lf 4630814725)) (node (lf 93089501971846011145191444) (lf 9371909858729212428340) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 67626072694859) (lf 5503221782) (lf 67626072694859) (lf 67626072694859)) (lf 3211535)) (node (node (lf 1187857) (lf 7896125283639350624284) (lf 1187857) (lf 1187857)) (node (lf 12684992669) (lf 93469293232164) (lf 12684992669) (lf 12684992669)) (node (lf 1990891) (lf 137447141310500) (lf 1990891) (lf 1990891)) (lf 3522881)) (node (node (lf 999903581619609742) (lf 7600959370658021179432) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 99135164195684672269221896) (lf 1107960283042971656) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1974385) (lf 135247849619506) (lf 1974385) (lf 1974385)) (lf 3506553)) (node (node (lf 103915460059277) (lf 8043699245025388494892) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448521) (lf 909805195020763150) (lf 14027448521) (lf 14027448521)) (lf 140204713140467) (lf 9371756716550672252944))) (node (node (node (lf 79791760605869319544422404) (lf 9371846792941266337816) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 135252682408119) (lf 8043699250522946633782) (lf 135252682408119) (lf 135252682408119)) (node (lf 14832853205) (lf 137447141310486) (lf 14832853205) (lf 14832853205)) (lf 3375389)) (node (node (lf 46731190542357) (lf 7600833264370896437278) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819292319) (lf 108856349327393) (lf 12819292319) (lf 12819292319)) (node (lf 16577781927) (lf 6979993636) (lf 16577781927) (lf 16577781927)) (lf 3293515)) (node (node (lf 10773132750418941878276) (lf 9371900844932887904296) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 128657491853515) (lf 1062924286098735112) (lf 128657491853515) (lf 128657491853515)) (node (lf 139104933028083) (lf 1126010965704917060) (lf 139104933028083) (lf 139104933028083)) (lf 6198790635077291409424)) (node (node (lf 105015105904807) (lf 7379508373079091216430) (lf 105015105904807) (lf 105015105904807)) (node (lf 64327135158293) (lf 4563582996) (lf 64327135158293) (lf 64327135158293)) (lf 139105067245805) (lf 7896161305839299887120))) (node (node (node (lf 15944059559947) (lf 6862963500321660567580) (lf 15944059559947) (lf 15944059559947)) (node (lf 16711622839) (lf 8043735281518988918842) (lf 16711622839) (lf 16711622839)) (node (lf 8523604047) (lf 1062940778772611108) (lf 8523604047) (lf 8523604047)) (lf 3326247)) (node (node (lf 13745439023113) (lf 7895981175048344272936) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548465) (lf 7305541231908302716936) (lf 1548465) (lf 1548465)) (node (lf 1941613) (lf 765703200681836582) (lf 1941613) (lf 1941613)) (lf 3424599)) (node (node (lf 31338833174537) (lf 7822230229749414133804) (lf 31338833174537) (lf 31338833174537)) (node (lf 1062970472298815628) (lf 76970377641996) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 140204444672243) (lf 1126034055449444420) (lf 140204444672243) (lf 140204444672243)) (lf 6346436645261274316816)) (node (node (lf 3288703017) (lf 9371900848231422787630) (lf 3288703017) (lf 3288703017)) (node (lf 103366625961301253300994070) (lf 91264028819476) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 69827243663455) (lf 6862945483724127797272))) (node (node (node (lf 43432789811215) (lf 9371756723147742019612) (lf 43432789811215) (lf 43432789811215)) (node (lf 138001528610987) (lf 9371927890719907987540) (lf 138001528610987) (lf 138001528610987)) (node (lf 761945) (lf 108856349179940) (lf 761945) (lf 761945)) (lf 3277107)) (node (node (lf 1794207) (lf 7822230227550390878248) (lf 1794207) (lf 1794207)) (node (lf 47834058006599) (lf 765686706262425608) (lf 47834058006599) (lf 47834058006599)) (node (lf 1648379043718479918) (lf 1071950177185071146) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3285391)) (node (node (lf 102266259734699) (lf 7600896322462261133356) (lf 102266259734699) (lf 102266259734699)) (node (lf 8191291231262545068174) (lf 76971317428236) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9372058511608756486326) (lf 7822194185559232315408)) (node (node (lf 32439284441139) (lf 7822320306140008218676) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120901705) (lf 130849266237460) (lf 8120901705) (lf 8120901705)) (lf 2105585) (lf 9371720692151699734552))))) (node (node (node (node (node (lf 90119) (lf 7527055291976643887128) (lf 90119) (lf 90119)) (node (lf 31339638579221) (lf 7896125296833490157620) (lf 31339638579221) (lf 31339638579221)) (node (lf 16711885015) (lf 1062960569982205972) (lf 16711885015) (lf 16711885015)) (lf 3260675)) (node (node (lf 43433863667727) (lf 9371765730346996776988) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094124077) (lf 76968230133772) (lf 4094124077) (lf 4094124077)) (node (lf 663585) (lf 134148203626532) (lf 663585) (lf 663585)) (lf 3359031)) (node (node (lf 10478164998020239958036) (lf 7379517376979811090472) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1035945575865450695) (lf 1125974681820774408) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 132507192058063) (lf 1062942977796407338) (lf 132507192058063) (lf 132507192058063)) (lf 3482023)) (node (node (lf 1417261) (lf 7527172396562072010796) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 1107962482066489356) (lf 1712209) (lf 1712209)) (lf 136905775554777) (lf 9371720687753653223440))) (node (node (node (lf 1543626759) (lf 7896026202248525037592) (lf 1543626759) (lf 1543626759)) (node (lf 1499191) (lf 7896044233139708969014) (lf 1499191) (lf 1499191)) (node (lf 16846151899) (lf 135247849357334) (lf 16846151899) (lf 16846151899)) (lf 3522833)) (node (node (lf 44531361898505) (lf 7896161312436369653788) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228341791) (lf 17247535140) (lf 4228341791) (lf 4228341791)) (node (lf 860197) (lf 1071965570347876388) (lf 860197) (lf 860197)) (lf 3260743)) (node (node (lf 1319071) (lf 7600977385056530694184) (lf 1319071) (lf 1319071)) (node (lf 118761216090310) (lf 747672311913824264) (lf 118761216090310) (lf 118761216090310)) (node (lf 132507192107185) (lf 108858631045188) (lf 132507192107185) (lf 132507192107185)) (lf 3277179)) (node (node (lf 1062952877965025420) (lf 9371873825534146887724) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027432081) (lf 1098956382188896270) (lf 14027432081) (lf 14027432081)) (lf 139105067229371) (lf 7600896307069098344464))) (node (node (node (lf 109961364504713) (lf 6346436651858344083484) (lf 109961364504713) (lf 109961364504713)) (node (lf 3825655833) (lf 8043744286519220420662) (lf 3825655833) (lf 3825655833)) (node (lf 16980353229) (lf 129749620686870) (lf 16980353229) (lf 16980353229)) (lf 3522845)) (node (node (lf 46732801122309) (lf 7822230222052832739358) (lf 46732801122309) (lf 46732801122309)) (node (lf 499761) (lf 10805379140) (lf 499761) (lf 499761)) (node (lf 66527500509225) (lf 134148204068900) (lf 66527500509225) (lf 66527500509225)) (lf 3457359)) (node (node (lf 1324087980348203014) (lf 6862972516317008347180) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 100344827939109294114947140) (lf 639588119879991308) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135043461982863540) (lf 130849266532420) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 7379382255796850196496)) (node (node (lf 131403384938639) (lf 8043591159733843034158) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400518164) (lf 3355738132) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 139104664527037) (lf 6641530511643681980440))) (node (node (node (lf 81000834017446539126980612) (lf 8043555121041219354652) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16711622809) (lf 9371864833728054919240) (lf 16711622809) (lf 16711622809)) (node (lf 17114587355) (lf 93463052107812) (lf 17114587355) (lf 17114587355)) (lf 3309867)) (node (node (lf 84628054252200188107194376) (lf 7379481348182792060968) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2105521) (lf 639585918440816648) (lf 2105521) (lf 2105521)) (node (lf 139104127639757) (lf 1098969576328691750) (lf 139104127639757) (lf 139104127639757)) (lf 3178845)) (node (node (lf 97318121824393) (lf 9371756731943835041836) (lf 97318121824393) (lf 97318121824393)) (node (lf 61028197523471) (lf 1071933684510392332) (lf 61028197523471) (lf 61028197523471)) (node (lf 140204444672183) (lf 111057654399050) (lf 140204444672183) (lf 140204444672183)) (lf 7527028265980833103888)) (node (node (lf 7583703057) (lf 7896026217641687826484) (lf 7583703057) (lf 7583703057)) (node (lf 135254830153943) (lf 93463991631892) (lf 135254830153943) (lf 135254830153943)) (lf 9445881521099734106334) (lf 7895963151853741735960)))) (node (node (node (node (lf 2483101701) (lf 6715425574329711493144) (lf 2483101701) (lf 2483101701)) (node (lf 64324987412517) (lf 7896134304032744914996) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564368537) (lf 134148204068884) (lf 14564368537) (lf 14564368537)) (lf 3350935)) (node (node (lf 113810124972175) (lf 7822257242551085383708) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094009373) (lf 4563673108) (lf 4094009373) (lf 4094009373)) (node (lf 1827025) (lf 111055641018404) (lf 1827025) (lf 1827025)) (lf 3522875)) (node (node (lf 990895282853224588) (lf 9371765736944066543656) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 126458200178887) (lf 74771354386440) (lf 126458200178887) (lf 126458200178887)) (node (lf 132507191861423) (lf 108856349327410) (lf 132507191861423) (lf 132507191861423)) (lf 3309943)) (node (node (lf 59926403964941) (lf 8043681230626878980140) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436465169) (lf 78069889138702) (lf 5436465169) (lf 5436465169)) (lf 1153058410315055288) (lf 7822203192758487072784))) (node (node (node (lf 4764917767) (lf 7896044216647034552344) (lf 4764917767) (lf 4764917767)) (node (lf 65424633159703) (lf 7822320307239519846454) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241869909) (lf 4563812374) (lf 6241869909) (lf 6241869909)) (lf 3293463)) (node (node (lf 82209907429036952849072136) (lf 9371927859933582409756) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228243487) (lf 10805379108) (lf 4228243487) (lf 4228243487)) (node (lf 958533) (lf 111056177938468) (lf 958533) (lf 958533)) (lf 3424585)) (node (node (lf 29140078370853) (lf 9371864816135868874792) (lf 29140078370853) (lf 29140078370853)) (node (lf 50033081278475) (lf 74771354501128) (lf 50033081278475) (lf 50033081278475)) (node (lf 1153054011597390000) (lf 1107994367903711300) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3359103)) (node (node (lf 61026049810447) (lf 9371900847131911159852) (lf 61026049810447) (lf 61026049810447)) (node (lf 50033618231379) (lf 765690006542303246) (lf 50033618231379) (lf 50033618231379)) (lf 9372081034555501134042) (lf 7600959357463881646096))) (node (node (node (lf 1006739467) (lf 7600815248872875294748) (lf 1006739467) (lf 1006739467)) (node (lf 8120639541) (lf 9371846811632964010042) (lf 8120639541) (lf 8120639541)) (node (lf 6376087639) (lf 765703198936973348) (lf 6376087639) (lf 6376087639)) (lf 3490079)) (node (node (lf 47832447000599) (lf 6641602578033813061672) (lf 47832447000599) (lf 47832447000599)) (node (lf 96718788214909369626001440) (lf 135247849619489) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 15906726059) (lf 1099008059235991588) (lf 15906726059) (lf 15906726059)) (lf 3227987)) (node (node (lf 126455515512999) (lf 7822203208151649861676) (lf 126455515512999) (lf 126455515512999)) (node (lf 130306960629963) (lf 1125976880844013580) (lf 130306960629963) (lf 130306960629963)) (node (lf 2023543) (lf 1071986461069115460) (lf 2023543) (lf 2023543)) (lf 9371630615761105649680)) (node (node (lf 8781505959783715618958) (lf 9371765740242601426990) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 65426915254355) (lf 5503221780) (lf 65426915254355) (lf 65426915254355)) (lf 9445872513900345131196) (lf 7895909108658213191704))) (node (node (node (lf 112160656195725) (lf 6715425576528734748700) (lf 112160656195725) (lf 112160656195725)) (node (lf 67624193450035) (lf 7896161338824648720460) (lf 67624193450035) (lf 67624193450035)) (node (lf 14967038111) (lf 93465468026916) (lf 14967038111) (lf 14967038111)) (lf 3440941)) (node (node (lf 972878685320454280) (lf 7895990182247599030312) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 5704851525) (lf 74771354255368) (lf 5704851525) (lf 5704851525)) (node (lf 1135039063399415980) (lf 1107976775717945382) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3440993)) (node (node (lf 101166882300040) (lf 7600878308063751618604) (lf 101166882300040) (lf 101166882300040)) (node (lf 122609439695047) (lf 7453232280287582666764) (lf 122609439695047) (lf 122609439695047)) (node (lf 140204310421719) (lf 129749620686930) (lf 140204310421719) (lf 140204310421719)) (lf 9371702673355143708688)) (node (node (lf 16174686383) (lf 7600896326860307644468) (lf 16174686383) (lf 16174686383)) (node (lf 5973401685) (lf 5503336468) (lf 5973401685) (lf 5973401685)) (lf 9445881518900173848766) (lf 6715389545532692463640)))) (node (node (node (node (lf 4630618117) (lf 7600869289869380583448) (lf 4630618117) (lf 4630618117)) (node (lf 33538661720085) (lf 8043735278220454035508) (lf 33538661720085) (lf 33538661720085)) (node (lf 1794139) (lf 91262015537174) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 113260302041231) (lf 9371846795140289593372) (lf 113260302041231) (lf 113260302041231)) (node (lf 16980091067) (lf 134148203487252) (lf 16980091067) (lf 16980091067)) (node (lf 9445732885817342951584) (lf 130849266237476) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3440961)) (node (node (lf 86441664369572614550765582) (lf 7896044225443127574568) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 40136939708425) (lf 1062924286098178056) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773255855) (lf 129749620391986) (lf 140203773255855) (lf 140203773255855)) (lf 3424633)) (node (node (lf 90673421238059478307602444) (lf 7600977387255553949740) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436416017) (lf 747675606019506190) (lf 5436416017) (lf 5436416017)) (lf 69827243499579) (lf 7822230214356251344912))) (node (node (node (lf 40133852274697) (lf 7822320290746845429784) (lf 40133852274697) (lf 40133852274697)) (node (lf 135802102669479) (lf 7600977392753112088630) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820701) (lf 130849266237462) (lf 6241820701) (lf 6241820701)) (lf 3473689)) (node (node (lf 7674638256168252850312) (lf 7895963155152276619294) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819325103) (lf 91264028819489) (lf 12819325103) (lf 12819325103)) (node (lf 16040911047) (lf 1098989367538040868) (lf 16040911047) (lf 16040911047)) (lf 3195211)) (node (node (lf 3557138469) (lf 9371873823335123632168) (lf 3557138469) (lf 3557138469)) (node (lf 120410416455883) (lf 1071931485487398920) (lf 120410416455883) (lf 120410416455883)) (node (lf 137455464251635) (lf 1071967769371164740) (lf 137455464251635) (lf 137455464251635)) (lf 3473791)) (node (node (lf 97318524510375) (lf 9371927868729675431980) (lf 97318524510375) (lf 97318524510375)) (node (lf 1744981) (lf 78072305451022) (lf 1744981) (lf 1744981)) (lf 9298289549712696230074) (lf 8043699229632225706000))) (node (node (node (lf 5033287691) (lf 9371702679952213475356) (lf 5033287691) (lf 5033287691)) (node (lf 12416639157) (lf 9371864826031473524794) (lf 12416639157) (lf 12416639157)) (node (lf 6376054863) (lf 909818389160312868) (lf 6376054863) (lf 6376054863)) (lf 3227943)) (node (node (lf 10256777044238889312262) (lf 7527046293573482151976) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1564833) (lf 630578717038575624) (lf 1564833) (lf 1564833)) (node (lf 16846250187) (lf 1126030756914511908) (lf 16846250187) (lf 16846250187)) (lf 3391829)) (node (node (lf 22542605918217) (lf 7379508371979579588652) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306960629901) (lf 747674506507878412) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826975031351) (lf 1099009158747635780) (lf 69826975031351) (lf 69826975031351)) (lf 7822122127965194256400)) (node (node (lf 3288719401) (lf 7822320302841473335342) (lf 3288719401) (lf 3288719401)) (node (lf 65426781003799) (lf 134148203511828) (lf 65426781003799) (lf 65426781003799)) (lf 2089087) (lf 6420223625954293252120))) (node (node (node (lf 1171471) (lf 7822230220953321111580) (lf 1171471) (lf 1171471)) (node (lf 12685107371) (lf 9371927886321861476428) (lf 12685107371) (lf 12685107371)) (node (lf 778333) (lf 1107978974740693028) (lf 778333) (lf 778333)) (lf 3522863)) (node (node (lf 1794205) (lf 7379508369780556333096) (lf 1794205) (lf 1794205)) (node (lf 5704818693) (lf 1098953083653881864) (lf 5704818693) (lf 5704818693)) (node (lf 1957999) (lf 93463991844906) (lf 1957999) (lf 1957999)) (lf 3539297)) (node (node (lf 1342097980676988938) (lf 9371765739143089799212) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 122609439662223) (lf 7453250294686092181516) (lf 122609439662223) (lf 122609439662223)) (lf 9372063017957968363734) (lf 6862963493724590800912)) (node (node (lf 11879653521) (lf 9371783757939645825076) (lf 11879653521) (lf 11879653521)) (node (lf 5973385289) (lf 5503483924) (lf 5973385289) (lf 5973385289)) (lf 2105599) (lf 7822194189957278826520)))) (node (node (node (node (lf 1006706695) (lf 6863008534118911098904) (lf 1006706695) (lf 1006706695)) (node (lf 93091568025198314593222676) (lf 9371927873127721943092) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12765696389844770185298) (lf 6979616790) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3244303)) (node (node (lf 9346855575561) (lf 8043699236229295472668) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091053) (lf 3355738145) (lf 16980091053) (lf 16980091053)) (node (lf 16242262246) (lf 909835981346619428) (lf 16242262246) (lf 16242262246)) (lf 3547567)) (node (node (lf 270367) (lf 7822320299542938452008) (lf 270367) (lf 270367)) (node (lf 99135754527527676485877768) (lf 1125974681820889096) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129856946281) (lf 137447141310514) (lf 62129856946281) (lf 62129856946281)) (lf 3539321)) (node (node (lf 130304812884139) (lf 9371864818334892130348) (lf 130304812884139) (lf 130304812884139)) (node (lf 16174948559) (lf 78070828793870) (lf 16174948559) (lf 16174948559)) (lf 140204713140459) (lf 7379517363785671557136))) (node (node (node (lf 92919001391241) (lf 7822338305145354944536) (lf 92919001391241) (lf 92919001391241)) (node (lf 1107989974287311014) (lf 9371864823832450269238) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14832853197) (lf 108858631045142) (lf 14832853197) (lf 14832853197)) (lf 3391773)) (node (node (lf 29138736029701) (lf 7822194193255813709854) (lf 29138736029701) (lf 29138736029701)) (node (lf 17114325175) (lf 108860308766788) (lf 17114325175) (lf 17114325175)) (node (lf 15503777959) (lf 134148203888676) (lf 15503777959) (lf 15503777959)) (lf 3342667)) (node (node (lf 1368103) (lf 8043744278822639026216) (lf 1368103) (lf 1368103)) (node (lf 128657491869899) (lf 1125974681821446152) (lf 128657491869899) (lf 128657491869899)) (node (lf 139104664576213) (lf 6979993668) (lf 139104664576213) (lf 139104664576213)) (lf 6346364587667236257808)) (node (node (lf 96218744414351) (lf 7527082325669036064814) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045637) (lf 6979502100) (lf 64327672045637) (lf 64327672045637)) (lf 139105067180253) (lf 9371900831738748370960))) (node (node (node (lf 24740957921293) (lf 7379472334386467536924) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416622761) (lf 9371900854828492554298) (lf 12416622761) (lf 12416622761)) (node (lf 6375989279) (lf 1098969576328445988) (lf 6375989279) (lf 6375989279)) (lf 3424553)) (node (node (lf 31337759301653) (lf 8043555127638289121320) (lf 31337759301653) (lf 31337759301653)) (node (lf 2105533) (lf 630578721601978376) (lf 2105533) (lf 2105533)) (node (lf 7584194637) (lf 765703203097755686) (lf 7584194637) (lf 7584194637)) (lf 3359067)) (node (node (lf 57727112241161) (lf 7896017206044386557996) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 891789696731217932) (lf 1695823) (lf 1695823)) (node (lf 136905775538391) (lf 1126035154961088580) (lf 136905775538391) (lf 136905775538391)) (lf 6420223621556246741008)) (node (node (lf 3288702993) (lf 6863008549512073887796) (lf 3288702993) (lf 3288702993)) (node (lf 103367511432038939215151126) (lf 91264968343572) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 115457138711704186634616894) (lf 7379454317788934766616))) (node (node (node (lf 43433863553039) (lf 6863008536317934354460) (lf 43433863553039) (lf 43433863553039)) (node (lf 16845856939) (lf 74769206878216) (lf 16845856939) (lf 16845856939)) (node (lf 761937) (lf 111055640870948) (lf 761937) (lf 761937)) (lf 3309875)) (node (node (lf 14698373279) (lf 7896017203845363302440) (lf 14698373279) (lf 14698373279)) (node (lf 47834057990151) (lf 74770146312200) (lf 47834057990151) (lf 47834057990151)) (node (lf 1648386740299874350) (lf 1098971775351947306) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3309935)) (node (node (lf 1053944579064430763) (lf 7822257251347178405932) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8781587041621250719886) (lf 76972793823244) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2039929) (lf 7895981161854204739600)) (node (node (lf 168228903354419) (lf 7896107282434980642868) (lf 168228903354419) (lf 168228903354419)) (node (lf 5973286937) (lf 134148203773972) (lf 5973286937) (lf 5973286937)) (lf 3162371) (lf 6641611576436974796824))))) (node (node (node (node (node (lf 141837671120900) (lf 7600842268271616311320) (lf 141837671120900) (lf 141837671120900)) (node (lf 33538661834789) (lf 8043699249423435006004) (lf 33538661834789) (lf 33538661834789)) (node (lf 14564384921) (lf 6979993620) (lf 14564384921) (lf 14564384921)) (lf 3293443)) (node (node (lf 81605370723237347941498886) (lf 7379535384781250838556) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4094124061) (lf 76974471544844) (lf 4094124061) (lf 4094124061)) (node (lf 106390194915959185433296928) (lf 135247849472036) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3424567)) (node (node (lf 10478164998020239958028) (lf 7527091329569755938856) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 117661570236615) (lf 747672307484622856) (lf 117661570236615) (lf 117661570236615)) (node (lf 132507192058031) (lf 1071950177185366058) (lf 132507192058031) (lf 132507192058031)) (lf 3506545)) (node (node (lf 24741897609229) (lf 7600959372857044434988) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465229) (lf 1125976880844406796) (lf 5436465229) (lf 5436465229)) (lf 1153058410315284696) (lf 6641611572038928285712))) (node (node (node (lf 2617368583) (lf 8043600154838469885976) (lf 2617368583) (lf 2617368583)) (node (lf 30239992635415) (lf 8043618185729653817398) (lf 30239992635415) (lf 30239992635415)) (node (lf 16846119115) (lf 91266444738582) (lf 16846119115) (lf 16846119115)) (lf 3178773)) (node (node (lf 26939175837705) (lf 8043735265026314502172) (lf 26939175837705) (lf 26939175837705)) (node (lf 8523341883) (lf 108856349065249) (lf 8523341883) (lf 8523341883)) (node (lf 958573) (lf 1098987168514752548) (lf 958573) (lf 958573)) (lf 3293511)) (node (node (lf 1319069) (lf 7822338313941447966760) (lf 1319069) (lf 1319069)) (node (lf 118761216090248) (lf 9002758780282980319240) (lf 118761216090248) (lf 118761216090248)) (node (lf 1153054011731837136) (lf 1062958370958917700) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3309947)) (node (node (lf 1433647) (lf 7896161321232462676012) (lf 1433647) (lf 1433647)) (node (lf 16174948553) (lf 1107963581577854990) (lf 16174948553) (lf 16174948553)) (lf 139105067163867) (lf 7822257235954015617040))) (node (node (node (lf 109962438246537) (lf 6641584557038233780252) (lf 109962438246537) (lf 109962438246537)) (node (lf 8120639543) (lf 9371909859828724056118) (lf 8120639543) (lf 8120639543)) (node (lf 14832738461) (lf 130849266532374) (lf 14832738461) (lf 14832738461)) (lf 3359007)) (node (node (lf 10182981059645284720644) (lf 7527091324072197799966) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 466993) (lf 8657895492) (lf 466993) (lf 466993)) (node (lf 16040960235) (lf 135247849914404) (lf 16040960235) (lf 16040960235)) (lf 3539279)) (node (node (lf 100617059377319) (lf 7379481350381815316524) (lf 100617059377319) (lf 100617059377319)) (node (lf 100344827939109294114947084) (lf 76968230027276) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117027414004367540) (lf 134148204068932) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 7526956208386795044880)) (node (node (lf 7010555477762724118670) (lf 9371756733043346669614) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14765719765) (lf 4563697684) (lf 14765719765) (lf 14765719765)) (lf 139104664395965) (lf 7379400274593406222360))) (node (node (node (lf 112710479126669) (lf 9371720694350722990108) (lf 112710479126669) (lf 112710479126669)) (node (lf 1531963) (lf 9371873840927309676616) (lf 1531963) (lf 1531963)) (node (lf 14967070879) (lf 891806189405683748) (lf 14967070879) (lf 14967070879)) (lf 3326251)) (node (node (lf 119309428007049) (lf 7527055300772736909352) (lf 119309428007049) (lf 119309428007049)) (node (lf 9445588753034933305504) (lf 74769206771720) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 139104396091597) (lf 909818391173873702) (lf 139104396091597) (lf 139104396091597)) (lf 3318163)) (node (node (lf 101716168335497) (lf 6863008545114027376684) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644900102929465414) (lf 1107962482066227212) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905775440087) (lf 1062960569982451786) (lf 136905775440087) (lf 136905775440087)) (lf 7822176171160722800656)) (node (node (lf 11879702701) (lf 9371765743541136310324) (lf 11879702701) (lf 11879702701)) (node (lf 135254427492550) (lf 1062942977795899412) (lf 135254427492550) (lf 135254427492550)) (lf 9445881521099734106302) (lf 9371702677753190219800)))) (node (node (node (node (lf 4630585349) (lf 6862999526919656341528) (lf 4630585349) (lf 4630585349)) (node (lf 64324987412501) (lf 8043708256622689763380) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711885001) (lf 135247849914388) (lf 16711885001) (lf 16711885001)) (lf 3449251)) (node (node (lf 113811198713999) (lf 8043618171436002656284) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685107381) (lf 8657600532) (lf 12685107381) (lf 12685107381)) (node (lf 1810649) (lf 5503483940) (lf 1810649) (lf 1810649)) (lf 3350935)) (node (node (lf 1302559) (lf 7379535391378320605224) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 891787497707962376) (lf 1646665) (lf 1646665)) (node (lf 140203773485263) (lf 111055641018418) (lf 140203773485263) (lf 140203773485263)) (lf 3342711)) (node (node (lf 26941055082509) (lf 8855337969871575646252) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448841) (lf 78067741671438) (lf 5436448841) (lf 5436448841)) (lf 1153058410180837560) (lf 6715425569931664982032))) (node (node (node (lf 4765048839) (lf 9371783742546483036184) (lf 4765048839) (lf 4765048839)) (node (lf 93696104730989123407855654) (lf 7896107283534492270646) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6241869901) (lf 108856349327382) (lf 6241869901) (lf 6241869901)) (lf 3375385)) (node (node (lf 82209907429036952849055752) (lf 6715371534432717832222) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8523341871) (lf 17247830052) (lf 8523341871) (lf 8523341871)) (node (lf 958501) (lf 111057654333476) (lf 958501) (lf 958501)) (lf 3457353)) (node (node (lf 3020234789) (lf 7822347321140702724136) (lf 3020234789) (lf 3020234789)) (node (lf 1486230763086635018) (lf 1098953083654127624) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16577896691) (lf 1126008766681628740) (lf 16577896691) (lf 16577896691)) (lf 3383707)) (node (node (lf 61026049777679) (lf 8043744281021662281772) (lf 61026049777679) (lf 61026049777679)) (node (lf 185823237144659) (lf 765690008958222350) (lf 185823237144659) (lf 185823237144659)) (lf 9372081034555501134010) (lf 7822320286348798918672))) (node (node (node (lf 2885787659) (lf 7822176177757792567324) (lf 2885787659) (lf 2885787659)) (node (lf 3825541145) (lf 7600977394952135344186) (lf 3825541145) (lf 3825541145)) (node (lf 6376087631) (lf 91262820859940) (lf 6376087631) (lf 6376087631)) (lf 3522847)) (node (node (lf 47832447049751) (lf 6715389554328785485864) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564861) (lf 111059332120650) (lf 1564861) (lf 1564861)) (node (lf 16846282987) (lf 1108015258624950308) (lf 16846282987) (lf 16846282987)) (lf 3277139)) (node (node (lf 126456052383911) (lf 9371729710346070769708) (lf 126456052383911) (lf 126456052383911)) (node (lf 121509793849485) (lf 76968230043660) (lf 121509793849485) (lf 121509793849485)) (node (lf 69827109511255) (lf 1099008059235991620) (lf 69827109511255) (lf 69827109511255)) (lf 6198808649475800924176)) (node (node (lf 8781505959233624260750) (lf 8043618181331607306286) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426915254295) (lf 6979616788) (lf 65426915254295) (lf 65426915254295)) (lf 9445872513900345000124) (lf 9371648634557661675544))) (node (node (node (lf 112161729937549) (lf 7379508363183486566428) (lf 112161729937549) (lf 112161729937549)) (node (lf 67623924949035) (lf 8043735291414593568844) (lf 67623924949035) (lf 67623924949035)) (node (lf 17114587343) (lf 1062942977795899428) (lf 17114587343) (lf 17114587343)) (lf 3457325)) (node (node (lf 12550660253) (lf 8043564134837543878696) (lf 12550660253) (lf 12550660253)) (node (lf 4899512325) (lf 891787497707831304) (lf 4899512325) (lf 4899512325)) (node (lf 1080994218401956012) (lf 93463052173354) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3473761)) (node (node (lf 1400875) (lf 7822239236948668891180) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 747674510937079820) (lf 131405532717255) (lf 131405532717255)) (node (lf 140204310421687) (lf 130849266532434) (lf 140204310421687) (lf 140204310421687)) (lf 6420241635954756255760)) (node (node (lf 11879686313) (lf 7822257255745224917044) (lf 11879686313) (lf 11879686313)) (node (lf 5973401673) (lf 6979731476) (lf 5973401673) (lf 5973401673)) (lf 1056895) (lf 7379472332187444281368)))) (node (node (node (node (lf 2483200005) (lf 7822230218754297856024) (lf 2483200005) (lf 2483200005)) (node (lf 64325524299813) (lf 9371900851529957670964) (lf 64325524299813) (lf 64325524299813)) (node (lf 51133398278219) (lf 4563697686) (lf 51133398278219) (lf 51133398278219)) (lf 3293449)) (node (node (lf 113261375783055) (lf 7600977378459460927516) (lf 113261375783055) (lf 113261375783055)) (node (lf 12685058221) (lf 91262015537185) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 134148203773988) (lf 1925351) (lf 1925351)) (lf 3473729)) (node (node (lf 12819095695) (lf 9371783751342576058408) (lf 12819095695) (lf 12819095695)) (node (lf 57729259986953) (lf 1071931485487136776) (lf 57729259986953) (lf 57729259986953)) (node (lf 9372026984762366017710) (lf 130849266237490) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3449251)) (node (node (lf 97318390292621) (lf 7822338316140471222316) (lf 97318390292621) (lf 97318390292621)) (node (lf 7583965201) (lf 765690004797423630) (lf 7583965201) (lf 7583965201)) (lf 1702428837122097210) (lf 7896017190651223769104))) (node (node (node (lf 40134926016521) (lf 7896107267041817853976) (lf 40134926016521) (lf 40134926016521)) (node (lf 135802505322663) (lf 7822338321638029361206) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241755165) (lf 134148203773974) (lf 6241755165) (lf 6241755165)) (lf 3490073)) (node (node (lf 7674638256168252833928) (lf 6420241643651337650206) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 17114325179) (lf 91266444738593) (lf 17114325179) (lf 17114325179)) (node (lf 16040911015) (lf 1107996566926999588) (lf 16040911015) (lf 16040911015)) (lf 3244363)) (node (node (lf 3020201989) (lf 7896161319033439420456) (lf 3020201989) (lf 3020201989)) (node (lf 119860593524939) (lf 8707754990291166740488) (lf 119860593524939) (lf 119860593524939)) (node (lf 2007157) (lf 1098989367538040900) (lf 2007157) (lf 2007157)) (lf 3506559)) (node (node (lf 131403519221931) (lf 9150666019036560490540) (lf 131403519221931) (lf 131403519221931)) (node (lf 64327135158341) (lf 1071934784022282254) (lf 64327135158341) (lf 64327135158341)) (lf 9372076526007534436538) (lf 9371864802941729341456))) (node (node (node (lf 5033517067) (lf 6641602571436743295004) (lf 5033517067) (lf 5033517067)) (node (lf 12416639145) (lf 7822347331036307374138) (lf 12416639145) (lf 12416639145)) (node (lf 8523604055) (lf 91264968343588) (lf 8523604055) (lf 8523604055)) (lf 3260711)) (node (node (lf 10256777044239291965446) (lf 7600833269868454576168) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 2105535) (lf 6124949611188743929864) (lf 2105535) (lf 2105535)) (node (lf 16846250155) (lf 1108019656671526948) (lf 16846250155) (lf 16846250155)) (lf 3424597)) (node (node (lf 57727112241189) (lf 7527082324569524437036) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970472298815690) (lf 765688905285795852) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1684412239320891446) (lf 1126030756914511940) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 9371648630159615164432)) (node (node (lf 3288719377) (lf 9371846805035894243374) (lf 3288719377) (lf 3288719377)) (node (lf 65427317907527) (lf 135247849357332) (lf 65427317907527) (lf 65427317907527)) (lf 69827243729007) (lf 6641584554839210524696))) (node (node (node (lf 43431850270727) (lf 7896017197248293535772) (lf 43431850270727) (lf 43431850270727)) (node (lf 138001394393259) (lf 8043735292514105196622) (lf 138001394393259) (lf 138001394393259)) (node (lf 778329) (lf 1125993373518610468) (lf 778329) (lf 778329)) (lf 3162419)) (node (node (lf 14698373277) (lf 7527082322370501181480) (lf 14698373277) (lf 14698373277)) (node (lf 11953868503918762827780) (lf 74769206788104) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 69826572574799) (lf 93465468239914) (lf 69826572574799) (lf 69826572574799)) (lf 3211631)) (node (node (lf 1342104577746755594) (lf 7379535393577343860780) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 131405532684431) (lf 76970377756684) (lf 131405532684431) (lf 131405532684431)) (lf 9372063017957968232630) (lf 7379472327789397770256)) (node (node (lf 16174686377) (lf 7527172400960118521908) (lf 16174686377) (lf 16174686377)) (node (lf 8120901717) (lf 6979878932) (lf 8120901717) (lf 8120901717)) (lf 2105597) (lf 7895981166252251250712)))) (node (node (node (node (lf 1543577607) (lf 7379517368183718068248) (lf 1543577607) (lf 1543577607)) (node (lf 12617973941) (lf 7379535399074901999670) (lf 12617973941) (lf 12617973941)) (node (lf 12765696389844770185290) (lf 129749620129814) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 3440913)) (node (node (lf 26939175854093) (lf 9371864809538799108124) (lf 26939175854093) (lf 26939175854093)) (node (lf 16980091037) (lf 8657453092) (lf 16980091037) (lf 16980091037)) (node (lf 893033) (lf 108857154650148) (lf 893033) (lf 893033)) (lf 3178821)) (node (node (lf 270365) (lf 7896107275837910876200) (lf 270365) (lf 270365)) (node (lf 99135754527527676485861384) (lf 747672309497905160) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 111225898279995991999184976) (lf 135247849734194) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3187075)) (node (node (lf 130303739125901) (lf 7822347323339725979692) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448465) (lf 78072305188878) (lf 14027448465) (lf 14027448465)) (lf 140204713140443) (lf 7527091316375616405520))) (node (node (node (lf 110511187435657) (lf 9371864807339775852568) (lf 110511187435657) (lf 110511187435657)) (node (lf 1515577) (lf 9371873831031705026614) (lf 1515577) (lf 1515577)) (node (lf 16980353243) (lf 1062958370958917654) (lf 16980353243) (lf 16980353243)) (lf 3440925)) (node (node (lf 46730922074117) (lf 8043555122140730982430) (lf 46730922074117) (lf 46730922074117)) (node (lf 12819226783) (lf 5503483937) (lf 12819226783) (lf 12819226783)) (node (lf 7047028777) (lf 135247849734180) (lf 7047028777) (lf 7047028777)) (lf 3391821)) (node (node (lf 30239724216359) (lf 9371909852132142661672) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 9003083039456151584776) (lf 1679437) (lf 1679437)) (node (lf 139104933028053) (lf 134148203888708) (lf 139104933028053) (lf 139104933028053)) (lf 6420151563962208682000)) (node (node (lf 131403384971431) (lf 7600869301964008489006) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135043605) (lf 129749620015124) (lf 64327135043605) (lf 64327135043605)) (lf 139105067180221) (lf 6198808653873847435288))) (node (node (node (lf 42333143965709) (lf 7527046286976412385308) (lf 42333143965709) (lf 42333143965709)) (node (lf 16711622837) (lf 8043744288718243676218) (lf 16711622837) (lf 16711622837)) (node (lf 8523603999) (lf 1107976775717404708) (lf 8523603999) (lf 8523603999)) (lf 3195179)) (node (node (lf 48929945346069) (lf 9371720700947792756776) (lf 48929945346069) (lf 48929945346069)) (node (lf 1515697) (lf 639585915353808904) (lf 1515697) (lf 1515697)) (node (lf 7584194605) (lf 91264968589350) (lf 7584194605) (lf 7584194605)) (lf 3391835)) (node (node (lf 57727649128485) (lf 8043591158634331406380) (lf 57727649128485) (lf 57727649128485)) (node (lf 61028197556295) (lf 909804095509135372) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905775538359) (lf 1098987168515031110) (lf 136905775538359) (lf 136905775538359)) (lf 6641584550441164013584)) (node (node (lf 7583703085) (lf 7379517383576880857140) (lf 7583703085) (lf 7583703085)) (node (lf 103367511432038939215052822) (lf 91266444738580) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 115457138711704186097745982) (lf 7527028270378879615000))) (node (node (node (lf 25840603750411) (lf 7379517370382741323804) (lf 25840603750411) (lf 25840603750411)) (node (lf 1126004373065261226) (lf 747672307484598280) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1056861) (lf 5503336484) (lf 1056861) (lf 1056861)) (lf 3326259)) (node (node (lf 1794235) (lf 8043591156435308150824) (lf 1794235) (lf 1794235)) (node (lf 1468216364308684806) (lf 74771354271752) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 140203907735787) (lf 1107978974740906026) (lf 140203907735787) (lf 140203907735787)) (lf 3342703)) (node (node (lf 128654538801323) (lf 7896044227642150830124) (lf 128654538801323) (lf 128654538801323)) (node (lf 8781650092566125297806) (lf 1062926485121695756) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 113643749955258445950943320) (lf 8043555114444149587984)) (node (node (lf 168229171789875) (lf 9371846808334429126708) (lf 168229171789875) (lf 168229171789875)) (node (lf 8120901657) (lf 135247849619476) (lf 8120901657) (lf 8120901657)) (lf 3195139) (lf 6715398552731947221016))))))
set_option maxRecDepth 524288 in
private def p20189 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a2a36ec72f0db910e638f8438890f1bd424346e98dde121a372c6ed090d1a6637584868d2f1ba424344398dca10e2166c699059917f634b82cc800f17f4003460b8c16001a2ffc5ff000d044608e81108227047408940ad824602b208ac11d022917d62fa8e408bf317e46f045f78bee38f2093c12b024d04a60948e2e9593048c7144105886204122fdc5f315910d661d08358816f04ac05b40b5825602d2059c12b0165046e092811a8a5717ec29545298bf614a2293c5fb0a4d078e2f981e281d704a407545d38bee174a2c7c5f90b1d17b62fa85ec8b1b17e42c6458b8bf2162a2c4c5f90b11161e2fc85868bd717d42f545e98bea17a22f3c5f50bcd17962fa85e48ba317dc2e845cf8bee173a2e6c5f70b99172e2fb85ca9c7f04ac71f465d8e2e197234dc2010cf605da329c2cd090e194c34d4d67894a12ac6b34691859a09c434486909ccb1a441664dcd859a1a7434d467b9b9a19ea731c4b506ee0c32730c0b100dd397e1da84150761397605880929cb30f4420d8e59000a396e1998dc9076539661e8841b1b5d0e0e25184a506fb127c64941cf870612341be41c983920b4c0e746738e5e19ca6c2c1bd013103f607e80988e4f00a46c246bb8b321c9c35d4725899a067c0c046058c0a001a385c1bd02a1027604e80868c07180c00346fb8df61c9237cc70b0df1395e6c883329cab175c2cc4e53828a181e00386070cb139160178e449ca3069c3004e4f830e05da726c3d3005a1c826dac5991b6a0eca368c6e70da20eca725c3d90e430c0c351c0070d461c842ff4e4984521802723c5d709f91bde39086f69c8b36c40a2406580220192359c11f0176093c072463981ca0c74359863883bb00d40ee805d1c3d14f629e849c9c8713ec1978d870df9390623285ec9c7f0eac0fc80b49c7b0a7c2e8443d874210f424a45218be61482093c3a901650436093810c9c77100c234839b092938e6174838f069138de1fa82e90635041608f8287020938d61f980cb01c138ce091805f086e0422718c11f051a01740844621890e18840704e2f880e03aa716c1bd03051ace34e86b29c5702ec21a8e168c471bcc3114e2983ca0e5c05546438de6190a327c52f0939185630a864e8eaf38a43ab80630f0938a602f806110cd389608f8e249c4f0fdc08f825301763896072863d0209388e08f81049c2f048470b4695859a038c34a86338e2e18ca710c695059937b66f682cc9c3f048407280af1c3b18cc38b861e8d0b1cbc34246378de618da70dc1d90a45386624386218c661c5c37646118c221882323c72f0c8d385e072863d021138562ac8e138cf21c2639087089c230ebc6cc81fc9c1f00bc0a18e078cae36540fe47018836381a312c6150c4919ae380866a9bb7047c6ed4e0d843a1a04318463d8c7a1cac31847038c221c0a357c7050d5d2b260f283970a452abe55784b11591382e30a86389c1301541974e0784de366a702c3b30d9f001c36786fb0c09380e25a830c9c0305e433086cc9bff106c1d84dfd8bea11bc24a4dfb886211346e7455387e217c412382a90aa637e616685810c1e1a526e7cdcf02111bc624386f1078937d62f7842d0b2a121c6fa85dc9bef121c6dd8df58e5a1ba26f9c1e9028e05aa6f8c5791b790a4e093829305660b9a6f3c53109390d6622083588a5b17ec29646938d260b3228ec51d09f515e66f382cc8aef15dc24c85789bdf1cb431d471584de0802329c6150de918a632986288c1f183c38a4dcf890e18f439586ea91c7243415788e2878310b41e041039b9e040a6f6c6931bd71cac33543c1889a0f0210dc2a104350f061f683ad090e0f04378c6eb0dab1cac36a46138c261bc424346c38de61b0a6f4c2410aaa0b346dd8de78d221cb6397872c9bc71c84314421b850609040fd82cd1bc6086a340c72b0d01379610e82cd1bc71a0439586929bc3103c2c64aa5954a2a8c1734ddf891e0c9a6eec4c909e1376e084821d0c7e1a0e38b86829bb314cc24e4dd789ae12726eac4bd093903a609480e89ba70e841934dd1899212726e7c643059a184c34c4da99b5218a26e6c6fb0cc503b6094841101d9372e09480ec9b931adc36647278dce1c9a6e3c4d9093937162698dc08c3b1c2c30e4dc389b20cf22f0c5ef08ae17826e0c4b3093915ee2f184b30af51a2639786889b7f1b0438286409b7b17bc22d85e09b7717bc2f04db98e5618f26dbc5f30a420b3438187050d2d1c0639587009b6b1b34391c70b0e451b6639786d88c571bec31546a78dce1a9a6c4c3331b1205e2333c053035205e2306c60d0ccd36ce3328609800e181e30486069b03360417f465b8c1a196a6d8c65b06061834354461b8e42186a300c601028936be1d98dad860636ae3518da98e421b2a35bc70b0d6d369e11482008d3f1a7c36446278e3e189a6d2c22907a2366a6d1c6e70da1368637d86ce9b3f00bc0a14d9d835605d26cdc3b30402366636886e70cf9365e01381af0289194e39086788c03194c30086790401186638f86189b2b1bec33d4d938662364600386b70e16180a6c7cd790281363602b83309b17361c1994d898cca361e37386ba9b0b0ccc6c1c3031b0335f435a469f8e3e1a7a6bfc66502f135f639086a28cc31c2c3304d7b828a197e32f8d798e42194a6bbc35f060535d6017814483c70e4c0f184c30a41) (ReplayFast.packedGroup 6 0xbc35482fe9eab079c0d24e6f956e2f541dc8c96956f0edc1dd8bc6864f3d2c1934a8180a639ba069c121023a0f4c0694a7f956e2a040ab8a7e956f05540b08ab69ea706f40a64ab9835a13ea559cab9041a2aca7a8c3ef08aa121a7a7c4d9067107c60f880b69d37134c0e081829c07380c7838e9a9e9b00bc3054f4b86160e6c1864f49899214c42dd85b49e8f14141ce852a9e8b11cc2f440f381e601c2792c3b907613926268833c8a2714c426b85bb0b6a16bc6eb82c10a2617d213dc4d9059e09ec7928f209b370f546cd412b800a3922092c12b024a0dc404a4f43841607fa7a0ce230222191c31d4f3f8c66388279ecedb02113cee22f82b102253ce61a88f029e4f0a8c1664e899d12080212ec39f1e4d039e0b380e70095068e12e8255029d06860d082db03453cde01483610e410fa60f283970a410f9e70e80ac855b0fa424583e6822b01e415681149e6b0e4421986e49be7095c6f94f33881210041854f3186e20ce2746cf151d1a14aa6edc4b71bb53cbe25d8dd89e5b13441b983389e570f4c1d74327864e0c2a794c43f0ba1377e1d08ddf06b53c9e0f5808f016516ae23285ab0bd13c9626c82c1056e060a791c2c11d553c862d885b70a62174a78fc1ed0a593c7626c83391b863c6e184830d1e0f11847834dc98836372278cc4d302fd3c5e223810c9e2b0e9c2954f13896e07140a84f118556194a787c41b07653c3623785ea9d5711bc7554f0b82ce0522784c4bd02a100ee06d803a9cb7106c72d4efd837a134c25b8efd1c590a460c1829102fd073e77b818109a6073a783c40305ad09de13b81809e0b0ee45e24f03833e01ba780c4d91dff12f40c18efd829a05fc159825703dd3bee0c181ef02fd3be615d846d02353bde26c818083df07bc14882e69deb04ac0928ef3837a024a778c0530c1514361ce850d03da14aa777c4bd061113c624b84f109da0e8c29545758966178c2ba4eed8962128c5e74eeb844e181c0a14ee9816e07ac0bf4ee7880a1632772c2630b1d15ce15082410d250af623582bd0ae617a2771c4d9030605fc14881f103493b8620982651b953b7e0fc80b69dbb104c0754edb8c7a038276cc4130b1d3b5e3eb88fb0176211a6e0c5331b813b560df8eb6887b05fc15a818085af0b5c21e4e3b85ae38ea149c2d70525125616b849485cf0b5c1734199833205fa769c02905fd3b4620a835d06793b3e1b8833c9d9b14cc6eb4ecb8e5a177a022c0b100893b2626b827d03013b1e56486110c813b1612983ff0b021484761c7030e313b06113802b0c013ad626b8eb49d7f183c372408780a6021a6dac5d71b693af601a8e1e9b030d840148d811c113aee0888d898c2a121a557c2291c892a960ab814085af0b5c55742e580ae3622171c27d0e490b76263849c85af0b9417182dd05ae128c2528aa49d73133424e4eb7899a067c0bf44f3830a13ca6c5cd8b0cc90cbe02b832e9d6b09f40c14eb38e5a36ea279c33f09e53ac638187349d5f132c1a883388d8b1b1439a4ead809e05d234dc04f04de1a6a755c5150bd93aa612d858c9d4f048c37486e50c2218cc05682c701c93a9602182611b9537a60d38de89d470d7c3904117822e070c04c44df86c606b426f4ea19b6605da74fc07d01593a7611582009d3712d41844e999b6605d2253c4a9094e127c6a34e97845207f274ac3a30a592f861db8be09d2710340754e918056050a73dc3d5045a39ea747c3d11ce53a361ce83089c73008471c4e8b855e15e62bc85de89c30f542704e6b861e0f2c18544e1845639aa26fc05709be137427084fb02ea183437f4e899b2a1812743ce87001e002c5e34e87961a0064573467b82ee19ec0ff4e8580322f12741c01f001618126e4c3331b920ec2740c2d305be08ea73fc6cf075d137e02b84de9cfb127c6484e7b8056035a721c22d0056051226fc32f1c861af426f860d02e916ce12986528b6316cc24d85b09cf306b40ba4e778c9a0b3273ac1a9004e05126bdcd7b02e939ce01783009ce3155c26281429cdf06a40ba4e6d8e5e177a6c1c02906c2360c1974e6b81b6002c00f8e6981aa18ac3024e67803a1822720c6090cfa07f271ec6bd065d38e6005860a9c6f05440a681171c6b095c11d4e2f83fa03041d74e2b88920a7c0864e29805a0c026fac49f1be9389e57b800f182d386e1e883d5183137ee55086529beb12ac2548c909bd308940a84de186660f2c1ae830c9bb707140a64dcf8776083c708472f8c261cda062c0290e5d02fe00080c5017e18a60fe862901a91cbe1b083028e571c0c374471f855637a231cc3fd0c711c5e08f8dce8207047c0814705823e37ea37ac2a71be907761ca81dc8de70a2c6ed46ef87f238aa376c4351c4d1ace1fc86b28dd70e3c71b46e7824238d2370c4331c711a762f98e1a8b0717c42c145818be216022bfc5f10afd041e08f81068213047c08445dd8bde17722efc5ef0bbd02be09180ae8157048c055451f8be6147a291c5f30a45039609080e481c3048407040e38242038a346c69d0d1919d634e86748c8b1a7432246b18de61b82347c6f30d611936379864c8c171a3c305467f8d1e19fa316c6e70c59185e37386168d8b1c1436246c18e0a1b02337c7050cdd1b6e38b86da8daf1c5c36b46ad8e2e1ab2343c7170d0d1b7e39586de8d7f1cac35f468b8e56)) (q (ReplayFast.packedGroup 6 0x12c4022805700aa128c636900b173d0cc6638900b1745011600c84b92022128c5568cc91626106c6248f25004a1b345cf86b7008a0cc41a08b62a023007c2518c491991403e2548cc0a01b12e46e886278952128c2588cc0818f189c063500b899a3fca784c4b1094632ea744c4cb1a09380601582271d110dae0d68178869b0dac1b68495069a108419d4c498836311e3058e050d7a3782022c4b906ea3c6c08580448c0300ac1138600988b015c1378e8889f313e42cc460184de1802621c4a31821310620d826f05c91836258860c977b015c199460d8c1a128c621460d8972183424e852f177930ae013826f00a63c225dec4ad18451836806860d0936128c8058f63099613346258bbd1882311c615841b0356015c1378e011e49309e2518c448c1b18342518c268c1b128c62184b90946183432784ad189118362548c450996403425c900b099a2ef46258c2b04de18343698f2508363102306c60d0cfe08041128151034e05e402b8c40a01b12e4299849d0992128c805c4a91889402620583c685ab400416a8fa29503014c54050079c161ce26ccc3d51b323a72802c56f0939400e2678de6a00306fc2698ee89fff185439c4dd989aa37627fec2011ff7069c1338f78808b0dd478d80449ff314c466b4ff789ae060a1a5c34b092a108419b42e184ea066c0bd42d585aa0b8411d4a8b95162f2c7c28bd29feb16b415b85ec8077007c01d4ff39dea06f47744f8589a23e122dcc5b904061522729c02b044e394a7f8c4b91d992a060138a809e1b0b0428a8f0c9f231b0431a4f099b66199a32ac2271c8114767f181af0a3a1952728ceb71ca21c921aac20f03f90d4e1128f0882170d4c1aa404581620114036832102152f961df8be483473e440d1821e86eb0f8c1ba830c9fdf109c7ad410b821612527f2c02b1fc93ebe213833a9f1706d40dd8f8a950318245404ddb816201b21bbc377038a376c7f68faf012d3fb61bb81c51bb6025c02083089fd705fc728c2671ca13fa66d1870c9f2f0cf47cb833a9e370f84191830a824b3cc41b881251e353db60928f6c9fcf0dc40928f1c9fcb089c7d94fe3844e365a7efc33d1fbe0ce27d9c6590cfa3ecc0a24601835618027f0cf81028903f61b980fc9fbf0cd47778f071e893f761158f5c9e373c6c19e4f6d9e620dc47778f6d1e891be61dd83b08a3b1be428e4fdb815e18942434fd980263f5e00b8b488e4f0d843934fd5867e39827e9c6c10dd13f46137817887871b5c1e14fcf805a1a8c7144fcd9f922d6a7e3c0151f8d3f2e2f185b69f93004c0088bc69f8b0c4c7e24fc780322d1a7e2c3b71f8738a46d58f2a8c4f189c33b4fc198420dcc5c74fbf96ae00546324be987722fa27dec04d0c152fa61db8be89f7701343044fb997fa005c64b4e8580363a127dbc01b00322f527dac42706792bf60118afc9f673e041004a818cca2a027d8c15104ae053207ec0fd06793ebe0fa816c8bab175427e4dad9b5a0eba7d6c2271d213eae11a81509d370c4c58941c187a20c0207ece9b038203f20b6c14d02a2095c0b64afd805a2bf27d4c3b915cd38561158e149f4b0cd407d80948e5319fc3944261805a3e92022c0b1008a09840234e9980563a627d3c00d002e2bb2181c3d3005a0c0a74cc1ab1d313e961e98dad1e551b3e01686cf1e5538a61e98e289f4706fc0a84fa187a20c0a7cfc401078d3e760cb818086ab0d5424a4f9b87963d127ccc34b092a0dac19c4f9786da0d2a76ac3511daa3aba7cac3d3005a36ba7c9c02d0c113e4614b828f1ded36666cc83ae9eff00cc3c8434b86963dfa7c7c1511c6a05322d4c5a9052a173a7c5c2e7046a3e2a1e4c48909160f227c6c5e30b593e2e0b3814e918b205c06588c4857f0afc08d4f8983d602d238ecf3b0c2a1c727c3c43f0b953b562318ed51e060e7c1c04da99b5203527c2c36f067a380c19c4ded9bda064a220c43b08820cea7c1c40b0b0d3b461818ed107653e0613381a7030509de0cd827681e70d44392819f01e53dfe1a784949edb3c1c19e41b7832e06dc0bf45b3824216ca38fc5ef0e3d17ee2f985fa9bf304846fc4f3f82463cfa79bc0551e6d3bae0158eea8c73048431c46f588a21bd27a8c2431ed93afe0908ebe9e6b0e247a84eff82463cd22b9c2830ae53ba677f8f089b0701546c141dd87fa0772069c02d01a537062678dc083e307c47744f019e023c227bac5411ee93dae1ff8f6a84b309640754efd9dfa3c4a2bdc5330af515d629985749efb136419d4f45897a0c32161c2c31e893dee25e830a9db3099476c4edf87563b7a76ec2651db916ae15b85aa9ef313640c14ea588223a922fbc4490bed098613080ea84ef135c13b4f7787f613042c04f758532097c7b9c5cf091e163a7b8c43f0b9d169614a85a50b9d3dbe0fb8f4683d3076429041c783d20ae40a381c69edb0abc1f980cd0aaa04fc07182330d0a18ba7b5c2530b011b5607283c50daa18c26e8c5331ba11cae2978f628bf70e5c39585fa9ed315342c64f6789761272755c5b50b6214cc7554f658966193a7b1c4b305b93d861b98e489ebf138c24e45b387fe16ca7aec5d70ab13d6e265835106753d6601a89769e7f093c79f4aaf87a22aba6fcc25307fe37e279fc03303c23cfc072423d827a08f27abc68504613afe2f8825307fe3afc2c042ff9e9a) (ReplayFast.packedGroup 6 0x151621d840108c2125212ac25504b61512662c41304ca163262eccfb035e336a5f2c3b717c918760268d96813b187404e4c5986e22d92625c6590cfa3ff40a24c438972331a5abc04d16ad301635486d31da12f9e25d8f8a8e3f115c38f433189ae0cc2393c0550e4d17ee09185fa8077002c01d4bdf896a3fb25e8cfb71f71070e25d81c2974312e478d471d896e3e8a367c0151f911a8677a8efc884310842118f968c47188c05546818352014c72944219f2e10847cc465589462c4a2d6c70b1ea638b427882b31c69164e0d48ec086ef12f41bb45838a6213246ea45598b7616b2278c4bb037a3bd47d584f08aaf00ac32a44f19ea606f40e18efa88730dc41864311871e1c5a126c5bb1bb9034e1148e748103128c04086a080ff1354298807e810714c4809408181062e840404083810200645e84081888213c401683d301a6128c04184ad0d020ee41308fc31e561b3c1ae83110d961b4c6d184b109522d946be8de30e1219fc0408d6900ae164c21c4081845615642ab81fd01ae0934040871d0b051a0627883d3095a020c25184b118ba303c33e870d04563a742ab81fd049a0a0c10e86810e26160c1fd83f71f8505ce26a8fae810713c41e9802d0946034c25681730772098479586cf06ba1b2c04184b1095235f45b28caf00ae164c62c4b6589aa3ed20b9c4f10946034c0b984a916ca2f7c26b84d509922f9c02b8c0497bf3cbc5ef417389e2034c11384b118ba2d9432c867d1aea08040d3817304ce3fdc5e1426d896209b25b2cba1005a0f4c5b28e7e8d9312ec76644c38356050426184fa81a7034c3648a9b8946312a364c6c915360ee47e1831301a612c46644b6f9c1a039254dc0d318851b2654d80d381a6006477646a189623072069c4a3096230740698eed077213c436784b10d42015c25184a9195e132c66046a187723cac3658d7d005a0f4c25184a90b271a846bb85931a0a134c6b846a1995e13647444593899a131c350408387723cac369867f0d9635e46f18d7d005a0f4c1138e731aea367c06a81fd01ae09841878315034e020c0a980d90416043c1ae804901322b820e1c23703860542136c4a31941034608e812101a1034e2208eed077212c425484ad094613c41e9802d1e561b3c62e82611f861b2c364867d0e1a0d741c482eb0622378c069826d087209bc02780570402089c6638ccb19d6339c7578b6e8873335c62c8cc684db08ac6cc855903fa035406b826d0bde17642ca85930172020408984391b11316666285f518b1335e1ae8659044e3f940a280d7034e020c0878099172d13c625184b109e23282665c5f5198931d620d835f1f2931763538da31c520bb47954bd189e2128c6014ba185ea0bbc7e14b6585da3f3a54dc4f10946358a394c4d11ec903f626c80fc8e1f0f446da46fb8a5e371a344cdef1b7516e62978dc48b2f365437d81ff0b72165a2fac52f1ecd166676a8f5a8a3708ac6cd4513899a067413a8180869b132c1a644f1808a1106258833b89463202104c4990b763d242d784f105a617d2102c1851d41037e7f5818081bb1ca42cc4045808a3c2203fc5bb0409011677683b90032037c02290152042089c01583d5075e1b2c3698de31af21c2433f860b1cf603547218e910ab23a5c74e811d054a037403f81d50bde3cec1048e7681bf037c80d43318a26060a16ac5311bad08162a485450882402206fc51b02de011425484bd202a0b543878019077212c454d8ff3067608ac1ea8dcf075e1b2c3698de30e1219fc74e81fd04ce081410484a30ab2155c1538331004a182c06a804d01be160c388868904e6175c665872516c90cc625e84a9174a2e846f383311eba2ea219dc0190952333c5d3802517a2182c19d84ad196e335c7098de719b12f4602a804d196e03cc5b34a9b899a136426b8ccf199632c4668822b07aa3fa2387c51b202a12c402284bd05aa12a45e88bd317ae133411583d51fe62e2c54d86d30e1e0ebc7ae8e6f1bce2f6254dc0250cfe3a741338725168e00547de451b808a405428d8a9b097a0ee480c820b19da316e11583d51c212a6e54d8cdd077212a42588c5f18b608ac1ea8dcf075e31743698de70cfe40446304a9b8772006425484b1204631bc54d8c7504560f546e783af18e61b2c6f3870918ee3d7463883771f0a2e5c7098c68a04712c41dc902107aa0ebc369867f1d3a09bc54584b104560f546e786b71bce403e251900ea04312c480fc4a3198d146e80f851a9517128c664451ba02a01142588a8a89df13bc28d84fa9c27009402a8c48951712a45e88bd7178608ac1ea8a8b17a640846f38bd904de3d747098e9c95170f5411584a917a213d4263849d15161c045ec8531204312b45ea501f897a406a80ec6d31e49406e25890198946316280bc4a318d9405625884a31839379e2648de699bb128c66e4d978c0e365a7fac5bb1fea3d22809c5bb0a911a862518d0686770ee400c86d30d423c941d7841507960cec185833f061e0bda676c4a319d93fa620d8f5d1fd20eca808c26f1d39189e00f80db01a9011602284b90c4e132c32784b1201934262568d08a01b12b435bc4a3198918362518b9e8683133432740459e12011425884a3195d01163068eed201a189c1a0804500ae12c42518c59199231b420d84cd1fca368c7924045896201121a0c60d1dda))) (q (q (ReplayFast.packedGroup 6 0xe2e14e82950532254c2ca82a5053e215c08f828105b6162c45d85df12ae13d427b8961063b139c29441c7853a0a5414c8953054a0a7c42b85f1023e0b6416d83f1063a191c1ef869707160e1c0e340e981d2255a1efc2db05b20a6414e829f10ae0a544a982a5063a192436d83f1059e10d4218895b12be033c245840d08121fac4aa80cb05f60f7c2a6854f12ca167c2f440cf853a0a6414f88570862257c21580cf09290c761f885f1023e044c088807500f6032c3b887eb016a00f4018803f119a2554262838905f60c7435786e9086a3a4c4ad458b823e1cc439b8db90c9a184c0838113071a016403a8e60819f0a7414a829912a60a94230846512ba25942a7858b1b7a1cdc3268111019e032c4a882590fd5162e14e829905b613d427b852b12c1094629f858a838f255c0a3c96101d3139c74a407992a60a9408e82d905020b6c088811300ea03ac0748edd0252124c1f5841112c625744aa85f1019e254403c8771007a02cc466805904a21314083863f0c86191430782cd1e6a16040ea89590a9a153c4a18f2312c901e62f8807512a60a9408e828100f20e544a186991b72041c04f865304a223340e381470cc139ee1c786991b72041c02c805f1cc302cc3b848b5914e1fac05d895a914f030c05c87f4913301e40eb80ac85370a6c4538899085a2272453c42f0866229a14dc435086e10c4537406d9cc20a6c03648af8aaa17722d0c5a1115e1f9406787d8915f0324065890a8b4322d43e880cd115d0da622a83688afb0bec06683de8ac7158c77342b7856e16821cbc3970af92bd61258af486371ab418e84a3063539d60608e749cef032c0714e75872a092c75e4e1589b22d9475a842704fa3aaa6bdc0571af532161cf8aca8cc30b6c167818102f6134c0e644f99c2a3a720bcc41b04de37241d886cd0cc21c8c27c81788d2b17bc1f981210562032c34a43e387c60c32606cc0d190939c60ab8b1f06262c82574c15715d139be5878e9b1619109621285b49cb719545864e4799c212946284e2f850e0a3414589529a4304b43794cf9926e10cc494426b84d6117c13781111ffe1772660c3ad15820f02606c4ad18f12fa67378c8f197a0efc5e64be597ca33d41dd8be2965f2fa467e4219965e082c10c8d20965f30341068bee95eb030407249b796c6128c5ad49b3870633024d5d01918a11e0e3c18c6e831b041c139818d030e33424c8c4a918c9263e27a85de917f0b343218e22878711341d683ed07861b9245dc44f070e2a2245bc4b116e51e0e2588cf88f03057453e477f816a1c16382808d011e22da382c8bb0116252a31cc1d91e4d0f5e1f5849302420f2c1eb80b90176257c4ad895512c2113420585f3090e1b944b186451c16183c35682530982041c7bb80590f02038c1ec831c87af0fac24983d70c7200c438289b30efe17cc05a80b700b21c5c22c8455117e02344d1470580620fac2498121089a1e0c382848700b2191405b81051eb21dd23c1c5f3136e102c4d583ad152518e61f581210c7211343c18487059238923c1c6451c160414072824b12a518e61f5895f049638922bec1e501590f5e1f581210be2094c2be80e50c6e18cc38d86e5089a26344d984c11eee0f5c31c457d8be215f41e583eb092600c43c080590e2e1c1422c8455117e1dfc4d1808d01691e060908031016e2bd43c0877f086211343c185f10d3236e471180b912aa00d43b84783932200d43c1477f931a00d43bf47818f02263c1cb87768f0300d41c9878095eb262c01a877c832f065c0da817a8def19e43658e2e82cf0d8c37b833282cb05940b382e695d72bac5858b19041e2b9a575caf5165e08645754af5841a082c57a4e438a66133c7e54e3b89aa0492558c05506c2396a551caa3156110ee551843a8a8b2a8c2a2442195461082085caa3021538d65519000869b2a8c1a6434b95460d2a70dcaa31fbd2f9e5518be69c072a8c7014e1395463c1a0f7caa303dd38265518f1c9bfb2a8c7804def95463ba216bcaa305ad37865518e3a9bbb2a8c6fe449595461252173caa305cd375e2f782ab1c411a8e02a836100521a8c7694d8387a2360a6e3c4c91e5d366e33f8c049b33182433e8e9c9b1709bc3014d8986c238226bfc3d31c0935a61ea8e048673134419c4d63882a3e52301c6091afd027604e86029a0b06fc78c4ced80521822675c0b910692b1625c83408ebb17bc329466791ca1d7401a87d48cbf197c3334aad90ae1f0406088608cbf197c73a41759b1605d2551caad154612945624aad8962128c5564ccb8a66332a674c0390e91336e6d18d871bc20eca568c449021906e60b281b902992b2e0fa80b6957f14ac395852c9563100422184948b4316842f44a89865610bc34c86df083d0da617d8368950b2a14558818715112a561d6841c950b06240c68a8495230eac66d4a8d951a2afc54883bf15a12a3654a8a8d07762b2a54ac3b707722a521aac0271f7505060d58140818f0eec10780c706a904d609a81fe99cb1c246bc8d7d005e0f441148e711d1d10ee21d84650929337e70d83d319512f8626c817e8def1ad437b8e4697bb2f7466f8ce507762f6a5eecce917c22f72674c3bf077233a2184c2ad07ca100c1844ce78506339a0d2c1a5099a060a673c2491cc9337633a873899b707e40594cd7881e161a665c4cf1f19) (ReplayFast.packedGroup 6 0x256c4b1895d04a21184235854d12be25942ca85dc80b70a0416d86450c2a041c076805900ea02ca021c44b023e119c239847108da257c4b2895912ba16542f782a707123cd41f786130d1a191439b827104e6388c08388af009e07f403286190ced010614c829d052a254c14f8857089600fc4aa811f05b20e5402080430fd60ff402d88b908e611c4236896512b225742f782fb06361b9202dc48b08961224152805b00f625646ee846912ca25742f780cb1d75016e089864b0c8e184434b82cb0159010e14f829d0532215c14a8953007e255416c8041072a112c08f82db00b622e403c8043016a192a02dc48b0896119c239846d04b2257c4b2895d12a216542f782a707de1cbc4574043872a122c2258489023e01ec03c89590c8e3774234896512ba17bc1f786968083122c01880351b961faa01fc29f053a0a6442b829505b20a04021803f0ee2010424a809f1c46041c02c805f12ae016c0188dcb116a0f242e2835a80b70a0414c829d052a254c14f8857023e010c01f87710082125404f8e23020e016c02f895700ee112c16d80a112ca11cc6ee88b912b20a94089838d0c9618441cb889912c2250c285831c81430a0414c829d052a254c14f8857023e010c01f87710082125404f8e23020e016c02f895700ee112c2f780a108ce118c70988b912b2257479d80cf071a191c4b1869707da0fcc4ad87eb0a7e3b62050c28105320a7414a8953053e215c08f8043007e1dc40208495013e388c083805b00be255c03b80590896257c2ca80a101d22574236810081430a7414a829912a60a9c16d86e30d62189439b83970bbe258427a831c80ef004402c84950896028408888b908ce11cc238846d12be25944ac895d054e165403b80e90dc61ac4346873704e222bc7204111892a112c152807b12b237846ee846312ba25944af85ef0b2a03a437186dd0d62185434b873702220f3c2ee40e9883a107c1d6832906b2256a04fc953092a112c31d872d0c8e1b7404f80e911720a9403d811112b237846ee846312ba25944af85950bba0f5420e40e98896119c239847112be25944ac82a70715027e31d86dd0c8e1cb4322895310ae112c08f81e112ba03b445c846708e611c44af896512b217bc15385950bba0e3420e83cd090d010614c829d007e1dc414f885705020b6c167848b07d6103c2018411013e258c4ae87eb04a601c403a80411c2e039402f863512ae02d6308839701532584053c4e70a5901c6711863f0c661b9c08d88b880830a6414e84110fd6103c4b182530be2100c4ae829f10ae027c1f5811f052a254c16c828105b601d402080a70152388c31f86431b7218cc16686990dce0a8c22a88b9128602444ac404188221fac01988cd0062103c4b182530806257404f83eb021218ec31f86410ce618cc30880e1159203344b089511be605ac78a8943027a13d415181d7036500fe14f829d0532215c08f829512a60a0416d803f0fd601041f5840f0806027c4b1895d0be2094c0388031016e02d402c81090c7e190c32286330dce22e4045808d1286256431c845512c2121c1c380e880e3094c712404185320a7401f87eb00860a7c42b829505020b6c24a8071024e02dc03a803100822334127833505d622d219ac8571c4a388c1f9863b12ba191c0f042eb80860f1a038c04305320a7401f87eb053e215c140805900e200c402088cd049e1bbc1e3895a83c3112c4a9846d117203b6152811280e30a7414f8dd300e100fe16c803e80870a7c14e829910ae0b6414082db091e11142e08443087e255c0e3863f0c8236e431986110086078401fc03f01d9078642b895b0fd6078403880b683c300c402086b31199010e42b895705d6257c4ad811f00e61dc402f839100861fac5a68a8307f21a6420c8b4a808703b40188043015e078446642eb916a372c7528031007e23343b8805f0722078405741c7820e388c02f88b50ee200fc6e5409f8812104445a4007853a0a6400380cf12b20a544a982a5053e215c2f8811f05020b6c215847b086a10dc218895b12ae257c23183350a8a12544ae840d08121fac4aa80cb04a6044432486470c66399473b8031006a00e43b888cd016a023c4a181d9085225842d385a31ede1272003c29d052a0a644a982a5053e215c167848d0926001c21b843112ae257c16b83a507460e644aa877112c22564260807b0226192c38183e909ea13dc4b2859f0bd5001e1c2829d052a0a6414f88570be2047c16c80070c8e1a5c1f883ff07be2572003c3850922254c15285f1023e044c0038db90d320fec1f8895512ba37841d4895900f61dc2003c953054a044c0888025070a17c408f8281020e388c026801100f2001c3f586190b660ffc06d809f0dd21dc403286af07560ea44b0895509820bac18f41298be2047c140895b07ee1a642438db90c2a388c03c88b4819f0a7414a829912a60a9414f88570be2047c14082db038e257406781290c7636e439686470dba044c03a807b0ee202d4018840112b60fdc37686990fd60e2401f895488030a7414a829912a60a942a28aa312be11ac4b2838b8b2a177c1b1841e819f0a6414e81c712ba0a7c42b8435019e10044ad412985320a740e3895d053e215c16c82811c460e2c09488b487170a6414e81c712ba17c416c85451546257c235896507160ffc1efc1290fd5)) (q (ReplayFast.packedGroup 6 0xa7c42b843112be11942cf85eb0bd212cc2a684f5086a256c23e84c11eee3b1438c81d90e06250c28f851109b614f47c3403d853e0a7414c8857052a254c16c8281059e00fc4aa804100ca010c4b0809f12ca01c424a85c10886171c21f85eb0b1e257c27a89630982029c01e895880e30a7414c809f12ca00fc4aa804312c20e4c020829f10ae0a5416c828105b60b3c1f5807700f61014209895d0fd622d41eb859f0bd617a427a856512a2033412280e100e218d4789870302d2078c466407b853a0a6403b895b07d6027c4b2803f12aa010c4b083930082019414f8857023e0b3c4b184c100f6184c24386970e361c1c32286dd0152257405685eb0bd213d42a68521058e1602056c29d053216442cf8a9512bd02a614f829d0532215c14a895305020b3c20387eb116a0414056859f12bd01ee14e8299013e259402082cf00f613d42f585ed0b36167c2ce895f089a25742b8849c80f70a7414c803f12aa010c4b08963098201dc04f89650082019414f8857052a0a0416d82cf0152257420387eb116a02b42cf895f089e01ea056c5e90a9a03b2054c29d053225544b184c1053e215c08f8281059e113422a845912be256445c859f058617ac259850f0a2a250c0ec8553200a254203bc29d0532027c4b2803f12aa010c4b0839300820b3c551840b00ee10344ae89630b3e1fac26085eb0bd213d42a68ec51d7e076422a89430a2a256204fc29d0532010c4b08041007e255404f84950152102c4b184c1015902a6020809f092a0fac14e8299007e255402189610726019414f8857052a0a0405a8963098202a426d85bf0222115c4ae84070fd622d460885d90bb63dac761851e8223136c08f82db059e184c09485fb0e0e1dc428f869d09ea13dc4a189590e0a097439281ca816b0fac08f84050826257445a84570167121c3228e22813f019414e8299007e255414f8857052a254c14082db088a110c21f895712b6257c1fa809e81530a7414c803f12aa0fec0208065053e215c14a895305020b6c0548495088a10fc4ab809f12bd02a614e8299015a256c14a8953054e00fc4aa83fb008625841c98065053e215c08f828105b6123c059895d080e1fac45a80b508b6117c4ac88b9015225442a880ed9ed603a638980cf9b72388a05ac253023e1b942d987170c66079402c80e50ee200c405b40b388ae153c30987370e3617742bf85910a6e172a056c29d053200fc4aa804312c20e4c0208443154612544ae840d08ae153c75f87ea814f13d414e8299007e2554021896107260104032829f10ae0a544a982d905020b6c24a84450886255c4ad82e907ea027c4b28515128607a438386430d1e041418f88b50062372a03dc95b07d6254c42b895f12aa25841c9811f0fd622d41eb810512ba19046dc84050e061a644b183e903d2114c376877100621dfa03bc29d053200fc4aa804312c20e4c020829f10ae0a5414082db1546257420683d70fd500f64ad83f50726047c2278613090e1c1c32281e307d2041408388cd0ee222d402c803d1595010e020829d053200fc14a82db00ee259403d84ff0a06142c284817d008614b414e829912b625644aa829512a60b3c2df84e70bd2255c24e82e90ada257418282fb1a1a0286697826f19e1010e14e8299007e255403b8965008201ec28489590712140c27f804312c60fec032829f10ae047c16d82cf08862a8c24a895d081a1fac29684550b7e1b942f4849d0db615342b7857d12a101ee16d82cf0bd616fc2944077853a0a6416d8077014e255a03bc04100f6125403b829d0532010c4b1803f12aa0a7c42b82810142117c22d8457117225644ae8aa3080e256c3f588b505d202a44a8855117fd02a677c808d0ee200d437640a1853a0a6401f8955071e010403d8495052a254c153804312c60fec032829f10ae047c14084870d2e191439680a109ea36ec2a7895d1546101c45a8e2281430b6c295409f871e047c2ca88bb08a239ec4ac848700ea191430a80ed020e22e402f808d0ee101ee14e82950532254c153803f12aa010c4b183fb00ca0a7c42b811f05b611142e4843f12ae14a44af838f09ea165403cc4511cd901de14e8299007e2554021896307f6010414f8857023e0a544a9854d00f212542228443087e01da03cc48f0a9a0a7414a829912a60a9c01f89550086258c1fd804100ca0a7c42b811f05b60b3c295852d09ea16fc2738957071e37dc22f845b08a222e44ac895f08520dcc08d404380ca0a7414c803f12aa0a7c42b811f05b20b6c295852d0086171427389650b1e3b642c4895707d6102c20287eb116a3d8c2af838f12ba254422b8245019a188203bc95712b6257c1c786f480cb0a6414e85f30bde17c44b0896512c6010e16d82d90a5614b426385030b8a12742ad858880830a7414c803f12aa0a7c42b829512a60a0416d804112ae019402185ef12ca11cc232810080cb122c14e829905b20fd41fd895b12c6016e29f858e80870e3c225811f1cf6121c03a861501da22e4233847308e2257c4b289590b2a2a22020c299053a0a544a9829f10ae122c2258489007e255408f828105b60cfc0208771008622e4152805b0e72019403b848707120e4c4ac89611bba118c273896512be14a42ca898e80ef0a6414e82db0be602a2032c48b08960a7414a829912a60b641fa83fb07de) (q (ReplayFast.packedGroup 6 0x27c5198a3d1492290c41481d9148d086e49689411276248c49f87e703b30e3c17480c11981027e0ed812d013e29745268a6314c229541d682e9191d027e0fd82a1153e076203cc1211052206c3f3882f025a07ec54e403f843601e404f803f058e15545598ad2858f04843ec8823104e04b41d68aa8807f0a2422b85ef007e076c38f82c7144e2884511881d071e0ba406083c0858f17bc1538ecb19cd00fe2f782bd0bbe1cdc39c8dcd03a600fc161c2c3085e10cc49c42c3925610b4493403f8bde184c01f838f124a143447342bd854e0aac481409f88ae17bc15185df0e6e0af404f88ff11ee10bc1c78612857b04842408485101a204c40b82e90561027e0ed84570546177c39c85ef1b9a0a144078039013d0a8e15382ab13b9027e22b85ef0bbe1ccc39c86331b9a038c14280cd13b901e62f7807903b6027c50c8a05103227c4228842f071e048415382850ca501e62f7890b125233e43f2893d05560e3c0908078813f0a240ed812d054628945228825054e1144090809e854717bc15582a314be294c4168451085e0e3c0908652854707ec14cc33b18f1086e2f78299145e27f453488371496247c09080c103b604b410d42998bde115c14c89df13d223d440882ab050a076c090857885330a644878905123a0a8c49042998512076c09682bd053228b41528834857b28c441c82a582421c7a14cc457075a32fc5548555143e0a9c04f4275858e0a6414d8275058622d4717811f054a1fdc46d80391c490a962f78457054a0e3c15e86e50fea2364319803901c90b1e4ba8965136a26c44ce8983132626b40fd83ad05d2344214cc299058725a44c48955131625dc151898c853317bc14c87f7134e236c4cc89af12ba048401c8433071e114470c8af485330a6415242bd871e17bc174843305621fb44b9812107810ac622b85ef055615545668df685332b4402c8298854b265c4cd896b12f2255c151c3ad0aaa07ec68f429988ae17bc1c7828712de1fd44d482ab0aaa04842178df6850f0e3c54686e108663f4a13ac85910be2174433829b10c62184155838f151a17bc22b85551bed09ce2e785d10a760b72138c44509ca1742110c25f0a82088212cc2b10bb908ce45a823284a71e0c255899084a314c42648558848f0d9413042338a8e3b8455641ef87f21b520f4c4b907c5023e1cf808e83cb0f441d741e3800609bc33d41e1862607020ecc28303f615cc345827083af2f740aa8be8839f076c14482cc8397091406680e0833313340cc41c788aa0fcc090838905f61a5c36c83da815b12cc056414780a60daa047c08f1f1104a60d58eac824f12f40a741138db61cca088c4d50a623752082c18102fe09e413a81b505cd040e241847d1e7903b631e810881d7115c45740e9852a09fa065c28701963d0205ac0bb086a3b6c711409b88a217bc08f8287013502ce0fb8abf1dc902b62f184cf0a2d02a6121813f0465029e1ca8898813f17bc141809b8b2a15e203dcdbb19ba06ca03bc035048a0ff40714071892610147bd838080cb0acc0f7405b872a0ff401a824b0172387a021cea705920b2c1f380e480830cbc02b8d90807f116c1c48612807b0fd417486f0800f0a7414c829f05b2215c0038493007a010414e8299000e010c3b8803d12b60eac4b085f305020b6414a8953053e215c01f8435070a047c059829d0532001c0218771073e25641d489550756258414f8857007a256c21a848d05b20a04167845b08aa113c4b2895d12be167c2b182bd0bd2258c4a8854d048e03a47bb4043807a001c14c829d053e215c14a895305b20a04021805b08f201944aa83a107360e9c4ab895912c2017c22d8455089e07944b2895d12be167c2b182bd12c6254412382a10205019614082d9053e0a6414e829512a6001c01e804300b6215c4ad843500ca388c31f86410c1e1b04038896100ee25641cc895700be13743704077800e123414c829d05b20b3c22d8455089e11744b2895d12be22e42cf85631df217a44b189510a9a091c7bb407185020a7c14e829910ae00f44ad8435052a001c02189531c461904360863f0dae0b6402d803f073a0e8c4ac895708b6113c02f82e912ca257c37083c50b3e136c29b8f8680cb0b3c14082d9053e0a6414e829512a6001c01e804300b611e4246838510ae047c03a806512b2116c22a844f12ca25744af859f0ac60af42f5896312a213d412382a100e225841d1850b12ae250c02f81d7020501c60f284c11b6d01961cc839d12ae258402f8ec71c65016e42b803f12b610d41c2811f00b6026c42b895b086a0e141d383a312aa255c03982e900be2a1c38b405b92c217cc059404385b2215c249804181d622d201fc95b086a124c23b83f507ee0fb44aa896312ba0e841cd83a70ac6255c4ac896112ca0a9c27b81c70c761cb47b48dba807b001c2498491078d001e14c829d053e215c16c803d086a256c00389630816016a003c29d052a0a6401f8965053e215c01e843112be10d44ad8545086e255c23f847508560a0416d82cf000e22e42338495081210343f5814704a625544ae854f12a60a9c2608f771bf21c440f281d90e5a1dc44a18dbb011613d427b81cd039625647bd81ce807f0a7414c829f10ae00f4218895f086e255c21a895b05b610ec204840b081a25544b187eb028e094c167829d0532) (ReplayFast.packedGroup 6 0x63e21a85ef08ae0a8c6dd87310e6636e4319818f01760634084806313c1063e409881100c60a1a0c6c0bb039502ce40b8a0310ea278c50b89fb024210dc15585ef08ae02ca083c107031a220c454884f0f96223408182ab0bde0484396886103b6339a0c6ca8d0296212c42a8849086617bc22b82bd0165041e083818d01862fa421a814b03b2063c120824b0fb107664968917121a248c0c9c1fb05d22faa0c7c11f0bde115c15e8dbb0e621ce46dc8dcd031e04220c6c18d124e24ec3f1891d086e018c2f7845701720c420c6c11f03b604b40af88430e3e208a0afc0b9179e12845ea4107823e041c45a80e90226052e5f4821902ae053c5ee40e98fda1fec3f887f50fde17bc22b82ab019f10cc059c38f1bed02ae04f852b09ea026c2748ed91eea15342e78f710856123c22184491dca163c11f80b301561f043f587f70fea1fe445a80e8815702ac4d8886312ba26bc4b882ab051622d42288dbb016b033c39840ab87e602ac4b2885712a2040c45a80b4815702ac4308865155a03a61d680e881570fcc14588b501d202ac089c96f01c226b2055c0ab075a25ca083c8cd11be233c46d88450fa6236445383ed01c3040c05ad007039502ce04d84e709d23dc42e7842b091e110c22480b3047e0b44244854d016a0384480884711fa23cc47d8ed70fae17bc146806308ae0fb4066814a81c303844298851109e1efc1d680c101d32f34604820d17d9038614484f509b6018c07480c3021218ec31f86410e5a18cc36086e101c21f643f287e702070aac2f040e187f203842d0811b1cc60c9448f81cb120903a608f8939121224dc49d87e308a20aac06683f30bde02e40818df6816b026c27384e91ee2173c2158443089202cc11f84f509b6076c05a85ef01d20a240968107023e018c0ca86711bd6190c34981090556030c05c8822820f04b414481db09ea2fa444187cb054a2292074c54d01d221e443b88750f8a21b422883ed075a0aac0668dbb02260f72074c11f051a018c08385ef047e0b4432086430cde0b340c982a302de03a205ac0b5143a285c50d887b1036279c1f683ad089a0a3403180bb019a2a4c0a5c1030e2d02d60ed812d016a22b445488ab0f9e0eb40608bcc816b0a2403181950ce2190c08480c30172210a059c0b314e624b444f8a09133a29d4538812d029502ce11f84f50166255c42f899713362354453899912d6047c14583ad0e3e2f340af8c06816702cc05a818d10e2226c3e4888105120a920c6c11f051a063450289e11406204c6eb83ed017618cc0e5418d851a047c2f7812d031a28e453682ab018622fa0c6c11f0e3e28ec51b814b81860eb45e640b5925223dc483884b0512047c38f40b3858a076c4948907124e212c3ef80ab819a0fb405a409f85b60b7c7b9407b80f63d7c04dc52d05b6173203dcf75007e153429b85850a7e2afc059849d05a6074416d81f303da07e427182710a4e17dc79484f509fe3714394850100e6027c2f7807b013625244ab885f11aa2654157811f051609246f8409b85361534055827f0136052a055c29b113a281c4958a6f058e1ed204dc0ab0135052e4f5891114a2222416387a2815717bc15385951b7a1cc43968db90d160634425822f10e1026e49288971402293c12482a7013501ee039829b0a9a09fc03d80ab02960cac0ec87a513da295c445821b1225076619584510bde0a9c2ca8dbb0e621cb46dc868b031a07641178872831b0a140c6414b8296018c03087530ea21d3c2ca812d197102ae13980ab054e0abc4e740ab8bde36f439880ab1b72223c4f98a5b0f52030c71842738f722284507893314ee086e030821a81571cd4308872d070e09cc11788530ed602ac4774273870e21e43cc89c50157018c03e80aa845f04b46738a85153101ee2f7854d00f621944c0895f11ba268c08f82a708b63acc673407b8a9a1144139856b045e1dd44bd896711a2251403e82ab027e01ea117c451054e16546dd87310e661b7c343841f0656256446b894b12da092409f81fb045d09ce22885ef04e60a9c2ca8dbb0e621b7c20f841d065626841d6899e84e725fc3ba895310b625f41f683911c5e017c061871684cb127c65741d990a60cac426409f80e60a6c04f856b04ca09fc0ec4265925a227c1648a0883b31d5c0ec827312c907660ec814b04ca0cac4568a7b043625020a5c14b16e907664fa8a1d138e28440b881d885931edc4ce8a71058f092409680c304eb017437942738f0a219c4da89b1135a2694091839101860eb41958acf078509964518a79126a086e06182491a41052e5c4818916bd027e0a5827f00f201cc04f8a29147a29244ba8a3f139a05c43ab81d986562dd204fc073013e24b446f891711e21d5c0fd817116e1027e039829b013e29544ce89d903f605c40968c62813f09043ab81d9027e2dac5aa809f03f604b44c041d9929e21ac4ed812d01861bca04fcb6d16aa0cac09689a480f301cc4808a09143a279c4e38a110eae04fc1958b6c807f00fc2c68589091e14ec24e84e30a5a149c16d84cf04e500fe16f82d9047e099412f826304b614b429584db09c6139c27484f5093a14ec66b8587091e0fac202840b0b9e16942c8859b0b4609d401f8079013e27d448089ff141228744f38a1714360a1415081db071e10bc174844d075a2b04329409f8436))))) (q (q (q (ReplayFast.packedGroup 6 0x3262c885de813f00fc66287dd01c224741fc8121019e10cc04f852d0a563d1c27485030a0e0322070c53f1f05033e12f85410b11032e13181688193234c48d892311ca23d43ee845b070e17bc157809783a6092c04b409f85a6074416f81f303da07e40fb8ee70b1a17e447288d3123e122c1f5841311ea1d8c3ee824b0512048c1c88047124601de28185ec808f17bc15784570ca500fe2a685610ace12cc25d84b90ad214ac29381d105be07cc0f681f903ee139c01f8f75013e14dc2c2853f0b860c9424a844b008e01da05ac8e305560aa44784047808e372a055c38f07ea10cc01e82150ca502a6144812d1bf501ee21983f50dd21b043704077809601dc03d809b016a02a40558834816b25bc51689e3016704b473740ab815229ac5348f5113a902a67378e71164a04fc4a6812d138101ee03d80ab015200cc0598e6f1ce22c94599813f05d2252409689bc816700cc1fc80b31376251c4eb80c1051217bc1558f3e816704fc58f84b1160d02a6127812101661ddc3c487910f661ec414482a9019a375c34380a8816700e47378e71164a2ccc09f82e90f1502ae05587730f1e1e7409680391cdd02ae1fc80330156277c4b489c91466030414482af0bde3cfa055ce6f1ce22ccc17489e1025a25aa03dc07b0ffe203441087430fda209440f8829055e0924219838f02460a241f6875c80f701ec39e87410e7e1d143a3812d027e0ba4628407b8486048c03d8811100620dc41d87ef10620aa41f685ef051210cc1c8865280f700dc7378e71164a2ccc09f82e9100901de025807b00ee1f4c3f387d90fae1f943ef87dd0e760a242f782ab04820fb4219838f0246194a03bc3f9011a01dc467890711e62414053c0611ce902361fc81210ebe1d943b68763018210cc1c782e90bde1bc203bc24507f20484046839500ee033449f88db19f223f42f782ab012f0a24329408d848a0fe409088d311ea2464491828908660e442f78f1080ef0e5401a80771cde18bc31a86330d0a1844057808d11be0184496408d848a0fe409085ef0556375c77f8231040e23da03dc8d9126e242449d87e3123a1d9c47d80cd0242091403b82890c66375a01fc4b30a4e139c29581f703f207b416f8569097212ec2b385610a9a16ec76c858f07d6102c207803f00f6122c169811b02e60de404b407b8096164403d808d1166168449d876708be09647ff8114811b026c046813f1046290451687a11192093c73b8e1d014d026e04d8ce90f5d026e01b80331069023657c8b1f164e2c945918fc5164101ee02589d511d620244e588c10f1a00dc0648b0116060c4c57f403f8966149c273852b03ee07e40f681f30ad212e425d85670ac201ec16f85bb0b1e102c2de85a9081e3b6424582db04423b240b98379007d01e635b8c96807f2f7401f8be900de043414d80790356129404d40798096023457589c500f21ff44dc89c3137626fc1d685ef019a071a046c1d70ccd01ee259852709ce14ac16f85bb0b1e102c20783eb1db207dc0fc81ed03e615a42b385610b76136c16f82db097612cc2a68223092e05f45ee803f00f602340d58be9137a270c4e389431376061c2f78457050d0236546804b0156026c0ae808d0ccd026e6b98c0b077635ba046c09b011a05c446d40ab966a2bcc1df8b3e813702340b880e911a600d43ad408d921e1f6c01a876080f72fa42528218807f2f945978d02800f00fc003853300f60b6c16f808d0b1e123c7af85d2811b001c01f85bb1b82149a03dc007007e37042954007807e15347ba807b0a5e15742ad855f1db2026c26d84e709d2027c29584f501560b3c14082d9052a0a7c2c7848b07d6102c20781070166001c04680b5018603043e640b5816a033c0fd8a4b0196294a067ca39019628ba05acbed17e20edc5f5408d951a033c061808d016a032e1748beb17fa2fd41068ab6816b10d405a8993107628cc03180ed039502d621a8457016a25a450f8063054e1a2408440b5886a040c39887331b7218cc084818d00c61fba046c0c3016a023441880e1145502d641f8a3d14aa092c0e580cd054207ec7ab862e811b10d406185ef08ae02d44b588211442092c15381dd1b7637dc065879f0e620e244638db9146a02340848059152102d621a80c3016a040a067c113019e227c3e4888101820382089c89510fe221c08f87c6819f10cc1c782e9019e1f3c4428891018207ec5f540cf8bde115c6fb82a7055621f2003ca8d053e0a5414080070226033c0c78a091036279c4ff8063031a3e443704113940a21dc40c89fd0866018c05d86e11b7e0422059c4f5022602cc509411389ea044c44188a511521f2c446811f8482040c15580cd03f61ccc3438230822713d40a5811f0172057c089411f823e20d4421883d10560e3c2f78457086e0a9c6fb415f89ea02e40af8a7101c228da0afc0b9049610dc03181091c2e18fc018863302d6072c3738f13023623220a5c9a714da21045348a4114b210dc031824b017207ec70b8bef06322faa083c29f020e052c4d38a13126e2294420812d02bd052e14f829503b2052c494890b10a2245448f80c30325076614f8281000e281447e89e510ee20640ec89fc820f0a7c14a8281020e001c0598a8d0436033e43d887110de17bc22b82a3019d086e0c78a091202206c4f389ff03b3018c12180390ddd) (ReplayFast.packedGroup 6 0xabc14484570bde373405c8831072210cc243405f80be016c04d405f80e6017c037877680e7092453589d5131229a47a88289025a28b404f865d047a058a037caf50c5e18cc396805f1316264c4a384570bde0abc77f80a71309017e1248289025a023202ec077008e27ec40889fd0f2227fc22b80330bde2b4402c80b913ee0e442198fda807b14dc01e809b00ba3dfc408405d8492016c3f787450f8e04b4061843504e9016e124803301821ecc3c487770bde0abc144812d1bc900f629b803d0e8a1e4404b8776807b00f402d89fb102221bc127828d00ba1bba02dc12d15ce016c44980c10f8d016e0618cea807b1fbc4aa8993128e08cc42e85ef055e0a2c79f4037807e0b4c16f858d091601dc2c4853707d6123c07480cb198a07e402580cf03e63b9c01a80e10932125c01e803700b6017c05784e70a4a16ec03980b5016608cc5768af100de0c4c6ea8aee81670184096805d16362c5c58e85d7113d02be24c8527096a12dc03780b3046501be5788ae915cd017e01f82df0b1a123c16d80b9006a00fc66280cf01c203a416f8ee7019607cc0fc804b0b1a123c24583eb0b1214dc01e82db0932125c05d803700de02d202dc035007e331406780e101d20b7c77380cb03e607e4025858d091e122c1f585890a6e00f401b839505a601dc02382db03a2126424b805b00be02e45018813140a282412785ef08ae02bc05dc059021902be057861f0c2218cc3748e77085a230c0788a0680bf00dc0fc81f30932125c02f80b500e6139c29384b5096e06dc7378e7116762bc459581890465017e02c805f09ce0d6a02fc95700ba21c202dc03703e607e4025833f00b601cc05a806100be215a05acad515ba2b640ab831315ae375456d405b85b604340fc81f3067e01ba01ec2d300ee07cc0fc804703da0b6c0e8849700b6093c01c80b5012e1e6c3ca87870f2e17bc22b82af007a02ec3a88ad100b205fc05c8793071e0ba403d8b0d03122ca205cc4e70a4e17442828b6506ad00f62f780e5007a18bc3c9872d014d02d63bd87710ede1df43c280c115ea17bc22b82af0c5e1cb401e8779014f139c29385d109ea032201ec38f086600f204fc5ef055e388204bc24f051204b4046878d16de02e43aa817f161205c43d382b701de1ef43ac86950f7502360608e0d15e9016e0fc81ed03e60b6c0e882d30e961d043a4873d0e7e0924144805b09ea140c292874d0ba2115c157859101d9016e29385ed09ce1d343a385ef08ae0abc1c784330ca5011e09181210e821cf43a2812d155629f418b815d154e3dec54b403581d2032c01f80e1019e331404f809705be07e4773858d0b12123c24580350246048439d40358a6e07e40f681f305be0b6c0e882d3020e016c01a833f071e011c05a84db0a4a17b404680a7120223342f7845700c201ea053c0a70205023639d808d08ae1db2053c061014d040e219838f11be1f4c2f78457018200f2053c433071e39d437087e70d7e17bc22b8698808f236c3f288fd014e1da201ac1d105b607cc0f681f900b6041c01a87e5125223f43b484e71cea01641ad403583f207b40f982df05b607441698107016a139c29288f711ce1f7c46a87650bda092c0608289072a00d449681dd008e1a5442582c301e222c205ac5270ba213d42818505096a12dc2c88113016a238447c890102061d7a05ac5910236044c08380b511be232c3ad82af006a177c8038af48237044c3f087e70faa1cec081c38900fa0abc1b486c50bbd02d6144804b020e092c05a89350eda0bec01a8e75166e064458740b5822616440768239016903b62f7857880b71f8c47588fb11b224dc125828900b6249c27385270ba213d428185050b2224ec08985ef1d15016e3b388fb11b20cfc030805b109e01bc5684097807e331407080cb01d2027c08380cf0a5a14ac7a384e709d213d42818507096a03b4247848b080a040c04b892712761f8c47588fb125e236449b838f0bde0abc22b81d304960bec1448dcd008e1ce436382c30bbe0d9c2c883290851025e66280e10206041c067809711ee239c3ef892511aa24b4494824b0182074c1c482890bde0abc023871f1c4210d448386331096096c373829f1162042615d82e6812f0e3c2198109023624fc46d88ed11fa24c42f782af08b6025a08dc433071e046c17d88d7126a23a447c828903a6092c023411b85d2045669284a51915044e22a84571269042621982e9071e1f5c3f087d30fce1f543f2845b03a60a242f782af05f61b943298c8b0dae084410983c4820704843f087e30fbe1f9417482fb157503b626d8cc501c2041c067858d0b0e3aa416c823f0a6e170c24a80ed071e0424081811d024212043e887d90fc61f9c23682e905621f92084c5ef08fe24ec48087e705d203040f78abd062e2b1a081c38f0896041c0818433007a01ec02c810d1dae030406187be8207112c05a893b11d623ec46c828903a6040c329410787ea0ff43f1410388660b0c48484610e3e33e2076c44b016a249c47b88e70fbe249446a8907125a0fd4090838903a60a2438f85ef0ca624a423082c281d300fc20785f905be14ac25a8324819707dc29584b70195027e01f80cf198a1f7447a81210496027c48c84e71d2a3c7c29381d105b607cc47284f50a061414469892312360a242f782af1cca1cb422285d108b6)) (q (ReplayFast.packedGroup 6 0x12946b84175896234620b8c41504de36920b6c1870d3505ae258901682d311bc2f24167805e36c46cf4163835a180a04fc25108de027a0b0c0291f41057e386862d0c4d05560d08f551fed054633f8e9c82430ec434f82f680bb1294599404b80960174090816119c105362528c9a829730c42528c16825b0dbc0968e48827f09bc2c9412d86de380c1b783388247350c2508d4e8243055402e411f85720acc16982cf034a05ea036c0b100d904762558d6c823708a462540c587a20312089c0550c1104361b08e58821308a4137865e820f0f44602410587a6035a081c29d09d63d5207bc3511e5903c602981a91b1e17fa077c363035a0b92076cc990952333a075cfdd0e1a1c2431680e98dee0352072c15d0281038e0058b1681c3015c20d8cdb0cca19f40618de90e290336113822b18bd032e066802b019503360668b9100422b7a066c027004a0332067c1511f6205b4169823a819b007457c40cb804a007c5714011809a004430240c986a61c52061c0571fa101ee061807b1755030e62e81a9035a338a05dc4b50a620b7205cc05702f102d6013861c80e3103c03840b3805a392a057c05502cd027e264809e8157014c73c40a9855603aa032c4b700c9029e25c8374813f14c47fa409b80ae395a04bc1b50331019638e81bf1a0a134c0a68fb100ca060a046c34300a2106c6c94083839207ac21e81cc80cf019c1ad407d802e00647e6407b976e06ac5d6407780ae05d2039c37316c901be5b380151931018e16082b50b5d01862528b4480bf017c29885bb0a86020c14b806080bf1324298849d099216ec298854300c616d42d7856100bd018e04185310b76150c147806184be087a02fc4c90b7613b42d585030411016e0ef83930a45012e02e8b3302ae2c7a023c237046a0b9a021c0dd1d3900fe16c819b020900f61148142806f0f446d74035801a399a019c20b17ed001e003803f019e038406580e9006a00dc296852b1e8e136c27384e909ea140c28384b5096e00cc02d812107fa00e402f804b007a255c4b2895b12b20e3c2198073008e016470586b31c56215a01ec0cf01c2018401c83fd049e048426d806f0bde0abc0218997133e0e3c22d80630ca61ba414582830d8221844be8e2b01ee016401e89a880c70abc2f7842f086e26a443080f712fa03c467388bd0c8e021479d40438bde0ff409080430c6e382c166828b050601dc4ca885f12f20e24031804680ef0304174843303de085c5e3406f933a26b417480c117ee2f6c0ab8bc680c710b407b899a8097136c02f80cf01c2018401c804b00720ff4127812109b603840678cc500c6280c50b8a0b071e17bc157845b00de011c3298e0b051a0a14071887513de0ab407788c5142501be2178437142a21d407b8e2b13de016414281711bd9018e01c83fd049e048426d80cf00ee18c43198e0b0d7e01ec50486e100c601ba03dc09f051a0a1403786e1140221c44f58389008e03dc2168a0680ef00e41fe824f0242033c359806f00ee284450085ef071e01ec1568457141901de1fe80e30242033c03b829f055a01f40398a05019a39dc4f088c304b6042203ec3891412286c174845505f62af403d4073871201ca03bc38910e221ec039c5ef08b601ea037c0591c5621cc43d8871055e17bc21982e9071e116c02386e50dd2194c33a86ad0d82062c375834506c206c202fc0cf01c200e4090805f00de271c4e089bd137e17bc1c7845b00f601640318e2b10d101be01c804b825a012c737405f87fa048402f406180720ff409081db03aa017e4a689491296250c4a78043071e10cc705804680b7331402d81db03aa1fa202dc0e1019e331402f88090ffa202c40287e9100e0fd412485ef071e0ba4219845b0152016c03d82ab054e018c3ff88010f86096c149405f81c2033c662804b00de29fc030812d0fe2017c3fa4061902e0184409406f80ba39bc18c8315194101861c782e900ba016c02f812d103620542f7845b00f6016403080b70e81017e219838f07ea1fac3fd87f3049217bc157845b0156085c329405b95422ad40ab8ac28067032c01f80cf006e14b427480e901c2139c29584b70a0e140c27a8f47006a3314019804b998a0122023c5ef08b6121a021c3f915e900f619583468067136c01e89fb102226ec4ff89f913ee0fe409085ef070e116c2198699090e1afc31280330f223b7c02c804a806707540198e9e807b136c01e80470086076c02d404393121ddc4c98947130e26141fc80c1006601f41c3845b0866010a02dc289025a017432a81210492026c019805b07f21ecc3c487ad0f560ef42f782af070e116c329405d961a32440ae8c50808f136c76f805900ba076c023405d824226244c98987130a0fe42f7838708b610cc34c86bf00970bc41a4404784920a2409681950ce219b433786c30d06011c5358a6714ca03041c38433043a12b41a44047824217bc2fe82af13aa27444e983f908660e1c22d8612807b092440187ef107620cc41881d5055e0a2409685ef007a1d1476f8e3f00b201d40ca86691bd619cc34981b30f022aaa01ec38703aa0924091807d00c2188c0e74037806a03a4065803f01c2033c6628499092e0b4c0e882db05be07cc0f681f91dce16342c4804b091e122c1f58537008e01dc01b803d00ba092402f88030fde20d441b87451076) (q (ReplayFast.packedGroup 6 0x322a035c1cd006602fc0228bc702ce073405f804500d600cc1278c99045208b40aa424f806612e46e8837c845b0f5405e40bf806601ac0aa806b010207340b38033178e089c01980bd07a6018205ec001017e38441d780bd1b5108462508cb482cf00cc02d8167041f32b40408c8c82cf00cc0b381d9979a02045e3416782ce08b4019815482cf07340358167010200cc12781d900ae01446328b5b05c60e0a0ecc0810066394c2ab81a7041e3ad46328c9703b2084464a4167844e00ac1e980e91c5212fc0b340e98d4a35f431580e8849f00cc12f805700a2319c5ae82e3049d097e01982351ca6097c0d381ab1d6a319a035c03300d508d61ea82270056155c73480c11cfd08b60198c1a839b00cc14c412f89623522019c1f7094a0a6c14e829f025e3ad40d38227005602040a286571b2a00cc0fe412f894a04bc11a822d052e005c0e6423580560204151805717ee005c0c5412f844e00ac1518057035608d409742a3810233da14fc4a50102344a14ec4a5010230c214dc4a50102016c69942979a0e370468542199862089c7288218825f17fc3048d79025d059e0b38eea85270d7c0d58e44851b069c087809882f312ac0bc427b895635320e6c057039909de61881cd17ed059e6cf81670cb20cb436842639e92397c02f40a9894a02a211ac1371af505d6257817480c716ec29884c904fa3ad421285af00c617b2117c27d0661018e26485310b76018a116c2351815084625a9002841312bc2588d36840f12bc61b41ed8cb619fc081418b8bfe35e4114818b00790736105855682e7006c10b4129894a2ce2056c2291ca1001e2bd8575044a35d40d380ad0a320e74003837b08c6332a081c2291fc2369a054c4b11a6502462528d4680f712946b2406197920064645405b80c2016c039ccbb00d7128c647406183ee016e02d8b6502e6109c1ae807b01220184039806b0102319463c8c950412305a030c09100f6016c5b2835d027a01840408c65173231e40d48207182d024603d8b6503da01ec02d8b6506ba3fbc0408c8b1732324c63c8c17025a325428e8c9080d709f475a8ec9012201ac080407b80b601d67f7821a80c305cc1a784271fde2d9426a827704fa3ad413d8f9d1e4214540e6405b80c20a340308211020601ec5b28591136e0d74017804f05fe3d342ff86090e421bfc6bc866507a6098c1ae807509b63f0401781ab098604a427e84fb1aea02a4758805a843b0f4c0aa4211820601845b281ed86e20204645410380f601840818b4116b2014c0f6410380c201ec081804f04e607b614681a91ca605560408c168207020463c407b80c2040c0408c6480c3018403d8b6506ba040c03984d5096205540f68b8116ee2d44104c1ab040d07b6009802f030e013c30487210cca0f4c0948c3482ab00bc5f18cef041630a411383d31b3607f203dc06116ca0dc40f6801300c22d941b8810300e612c46788d29030e013c74c8c2e80c32d941ae810302aa01ec45b82090422014c030421180c200bc39083d30c1219640d48aa516a5082600d8fd6840f089c1e98e4482ab2d94081807b02aa013c026822e82ab004c0aa821104890556009835d02aa0bfc189821e82ab12c467b4103884e05cc13e8eb51d92040c70a82c10b6101ee26a813d043a2d940b984270962081c096836d02aa01ec1168fd904122d0c5c9804f1ca5082602980270d0218245a88c350cca0822116c1df185233ec5d68b73033b089c05a415584fa3ad47648155057e067478b8100840f2de45d98c2f002601341aa8027044e380434080b504ce33c46948e43040d08762588d0d025a30b410e8bb116ee345c3678d1b045a02d20b1c05302c50a367e38fcc8517403c141428989720492143c32305ad079e60e84a1184506061338e4282ab3fdc0c081e7039a0b3c0aa42839cfa324a08dc25902350a0664a84a3198509d680f8c9884e718345cc4271a02e3192131cc1f093e307212fcca91b82329212dc4a3093a310c65042599b461a9c1e88ed084af0ed402f8be8849f127c651424b992209262508c96848b12c410b4243895630ca11fc4b1047d09062528d12847f12ac68a423d802e2f8a11dc4a5186108e600d8fa6823b129408e4231896208c211bc4b10956354211acdc1181d08ce2528d48846312bc69f422f894a2eba111c4a516f90886258821f894a33da10ec4b91bb1086e2588219894a12ac6a14217894a2ed210ac4a51a89084e6848cf68423061c5404209830e04a2103cd0d023634b2097c665028204bc6ce40f1804e03c20fdc4b103f312ac69341f7894a12c469e41f38c12046a0f7c4b1094a34920f6c4b116f107ae11480b483bf006c0098b7283bb361c5de41db80ae07660d58e52823f3d4c38581bd04ae033c11d82bb1cba047a0ebc3d11e6d072e13781ca838f09bc00681c6839f007c0e741d5803e35a20e9c2fd1e1d074600e8055039f395c0c18e048397007400681b28393060c78741c7803e06ca0dbc26f0367015c6228de90c0506c61158e40834b08ac0128e4083371aec5de4199805a35fa0c9c1ab00ae362a0c8c2f50d45063e1e88ce50d963c3a0c6c35f1cb1062e0988e408313009c089415f82be3d720c1c35d1f3505fe0138d9682870d746b140e58042039201dc0210286196430b862d007639ac313417d991a05ee2528d3282f3) (ReplayFast.packedGroup 6 0xd7c0aa83d306061a9c7f280e918a208ac3648c98843f080464d8c8f05ae087a100cc8f0402323463a81548403323c14184cd02aa00b41e98c050cb6096464c82011732091c7f18c510bea2fa212cc3d3005a0962075c22b01d50b7626c81bd1c5a3b8c07c8092801300245af420187a600b426c8c0509e2196c33f8c51044e08047fd8d74835f2c745d48b6918c206bc04ec04d013909667ee82590e19046e017811a85b701345b3411b89b2046a16acb95009a2d52149c28105320a4c150c08100e50a4e13882a1191e0b541498dc705150b5e02d84d51e5e314216acc8f0542087e10f8c99182e08ac074c02d178e03a41818d7706ba2d9464642a185020b5c6478c9b05aa0a8464642d598ea305a150c27105aa0b4c16782a105150b5616a82d781023c22162c3d905890b5663c8c9b043e326413782c5182d0b4e60b8c791936180462842b787b208ea157c2cf05623264150c4cb0be90a4e60b8c7918a20f4c11386010526326c02d8c8c85370bcc6c1427780520d943904257875e095c158425b8996193a124c60b0d520f440e082ed1cfd08ee13782c4846b3abc158423398f2326c11e8b98843f323c1e88c98843332f42508cba839732e40848cb6813b002404e41b9809e2d7a0c5c00b17b1059601782271c520f4c074416186ca05820afcdab03c902fe05f8ca0815b12c472384b1015a015c02a84a519ee2ed4805821a815b12c40c58119000a12e400680ad003e08ea056cc47083612c40d28e4680c7061c33d405d84560f540af4005896208cc0318329000a06e40b7805d0042059425284ab00a202b45be41b980ba00840b284a50956015c05682d28337015400e8c4683071b4c78740dd84de106c2eb8db50306066a031c4b11c8e12c406e82cd00c6046206ec2a1096206e410f8119094a06945da8d4917ee09bc20d837704160b2c0ff85d701b906e6258818b097a087c0e581a5843602442c182b883170ca4002817d896201720bbc01d0225059601e818a829b135c7f9412781920aaa08fc0270c0e034a064c005041e12c4002817c817b082c62d4005808a0012036c2f9095a096c2998ff8800b01b40648005017a015c08f8d3d024e006413b8c16824f106c1378057044e380428d8715056e19f425c8cda823f047c64d40bd817a0592085c2290e0102f602b814d04de106c2528c170c02380428d84a1192a0adc5e8872b0705001603680bd000a01f4648810b04ed0016648811f000a086467b411f97ee005c13b410b80a22df2056ccf71a9202b46a140bd817a040e2528383059e2b1463240bd893e01b40b280bd094a0e0c63282d1099a01f41578c1681df182432c867d020502f605e8005094a319464c80ad192502f62528275178e305c11483d5017a08d2064c06d00d600cc648406d80da406c723806d808a01b2057c3b917ad01b608c84bd015e042c02b806d19220e0c1678dc70a5e1cac64d8c95083609bc05c80ef076a2e642cb81b903861ae43318e8d024e36340bb85c509e5029e06480c280db042c02b8ba1097a129410d80911b8e14bc3958d4b1a8a106c13780b901de0ed45da8597014e06e40e18663024e05dc036818716f9042e08f8c6502160ac208fc4a50436042c67b40af823202bc08f8c991922305c12483d504561c0464d8df50b06324a08fc11f17be129410d809105963524618858307aa08ac7f48d4a823f015c2528bb51a922fdc0d28c30815f12f416b8c991922319471a8c9504920b5464d80af023e2e62057c41b015e0e0c0d3829a85af12f416b811f043d0b5e10f80639c6a129410d809105962ed46a484cd00c637bc15c81a7083602ba08ccf0905ad042e28984cd17ce37ba04ac30d012a0464184406d821601b216cd00b05610b5e69e8165894a323a093c04702ca049a169c05700a22dca06fc2270056037a0a5d01502950b465ad805119190b3e048824a85970b2c6a242cd897a047a0c9c02103250b2e25184a5192904962658124854b2a6c61d4213854a084a164d0210466326215cc2b919350b1e25684b118e50b162eb84f88587180c33e80c9834e0322154c4bd05523d120d2c01703490b062528d6a802b326c00a8b688423084465742158962085215fca8b19350af6258823a857312946a5420d841a082c5fe40438bae0ae4021807d082a3d6c14542bb8952394465842b9804a366211ec26f02c504ce099823c85533d2c154832680330ae400d801917710ade15b801b00322f5a15ccc17002e2eea15bcc99002e2ffa11ec23d18c90ad611c8e86853b0a745cc801717190a7600d8019171501f6367807d053a2d22099c01b00322f0a007c1330036003c585413398f20034596403d800208a409981391c0e00f2142cc87050a334a159c23701d90ac66fa821b13650aae22082ab1a250a160d78e52840f024403cc07909420a12048c4af096202420f3c1e70962081a0bac17518190abe7008f811ca5048e2538123095a12c466642ab894a31e2154c48b06fd0a9e75c8382854b12842528c728547406c72342a1a036129467041a5841606920c8c2ed0321077e0ef8fbe82ab055460d429f984e30ca033c44700cd01c62458070853b006c7e3429b899a37ba14bc4ab1aa50a162568c9084bf069c6ca80c8849f326c116c4a919a105b6115816c839b12c46a5416785420a1434840bf8946)))) (q (q (ReplayFast.packedGroup 6 0x13c01681b082570a0c07dc1c51ec20dcc07d8098824309bc04e4111815a33ca081c4bb01e733f412d825281e3013c6d9809c81cf07dc0748c9e81cb33bc68e8c2d16ee013c63a81991c9a12ac687841506ba3454265833c804b06f46c28ef3073e009206fccf11a4634bc61781c71661037625d80cf8122096c10d40cd87aa08ea065c20b00c7013c03140c78962069205bc4b1052d02d61e9802d033217fc305841b1afa1b4c6bb8f2b1aae0ee460940ab88361c540db87010cfa0bf40ee40a5896e071406740a3894a04ba04ec04f1c9d023e25284b119ee013c5be408789623e5461a40239f2a008c61c4071841607f2036c20b177d017671b8098804700dc0118afd160a2bec137870e804b024c64280b71d020522010c0570371004627a82830042049c008805b135603740934021853200841418011004a017413983631d6a069c06382e305610176141801100ba02d2012c0210506004404782b500e201b44d58e5b04e6032c012406d856a2e5c6268c6500aa05fc254822918de1324036402580ae009430485ff0cca1bf430d8b9f06c606b40b180ab010e027413480a280e30a0c04783290042004403882a90796396c15a811904e6007477886d304ad028e05280a306c6137c55c81950cd6148a047c021002203a406f808f0199037e141801100bb017406ec11100f103365cd8b1118aa31a41198caf01970574078402185320a0c010801104fa0ac40228ff10662092a05ac20f011f016c4d54021850600442c8808318b2023c54f8a9d1616003c6318c7d189e015c01081ab0c12180c32c8665028205146ce815902b6059a047c0110506020c1388c59056a083c72d8057135600840ed86090cb2039460e408385060184008407198ca094c2c182c680c30ac42c1807880bb32bc24f84a11962160c65a4047897a38ec0238cb10b060842023c4bd1c760992021c1bd1d69009600e802117290046155802500220a0c15f8043024e05bc02382b1010601f402e901b201a128c5628b63173e07ac663405d98a232445ad8b99016a08a40818274808f0ac4079803e8087049c26c83711e623db47678289082a108c143830705560f2c02183b300e5010e1e586cb0e1209d47ee8f5d0452305201fc51309b237f470d8097037609741a682e70646039a008c2b505320a0c00880250232010c15f803f08362b9c5868f25095212b43668b1516321c8c3928ac504ce395458d403f80220a0c08c80250086011c15f82b1099a3adc392819f034e099c01f84b9068201e201fc247007e017407780de80bb00fc09580de808f010c08c804705b201745738b0d15c20ee41b180551b91017620d81d104e5011e64d8b1d008e2ea400e836300aa05dc254860b0dfa334471e84cd1d6e067c19f821e808f402c11640438232010c16b841b02320ca40aa804505a2314458681d50042326425c8c4680870464194804519360b4458681550836073a01fcbc1182a017462f4011856a0a0c10782ab004a00fc023801101060a2a008c025007e011c0218011173a2d8462b819d1835010e5838ae115aa067457b4011804a00fc02380cb00220d740d78043097201840aa804518a206745ad4011804a00fc02380cb1e9e370c19f84150022010c25c806100e20f2c182830f1bbe2b145f48121059d01c61d98e050d960b540268d791fc62d3a008cba919362f645b4801d1e4a3684008404786e208d426c8ecf1e623e941d281f0807f136425e8ff31bfa386c0d181a7011e0d7401f80c7053100fe26c8e1b1bfa3c340da8ff3097a108401f848f00e23ccc79c85d10a96011c29a8dd4808f011c1f08576818f01145cc8b0d16b602e600e809c80c32e2c5ca8b8f01b6089c06386fb1749010e0218c5f174e309416d82848087010c030805d019a2f0405a8b4680c330545a7804d03e5010e5c5805d171d0096074802500860ad4030400b9786002c58440438652049c021406180c2009405c8c6318fe2f146448b0b189e31e402b841b1c72407205cc119057e09c405c80dd03263ea458640dd97820ee462840af8836066a030c29900c200941388119097a015c15f826f01ba106c05c81b3076a2fa4057852f0266128c2cb8bc7161a3a0c60b40af815e3262099cb13003e3072030c02501d2010e5e48c7b1956327c63380b90772322a012c0e9004a08f40748025046607a400180610266055414e80431d0a31e2021c045193609bc02182ae83d307a411ec23d05420114742423d84be32aa119cc9d1796049c0058b1083d30ad4030807d06e212f40588f451dde02540f4840306420d2a012c0e9052608cc012829904e20afc1398c2b135508ce64e8c6918fa2e6c65c8127047a0074588402581d202fc16982ab04e212f415f80250562132c70d834d17420c8c18583cb04ea08ec80a4025973208cc0128c1685a70a6407480bf05be09c417284a305a50b965cc8233003a2c3216fcc8905af011464d42d3973e2c4c00e823c85270a4c14c828304e2011416942a185a63192149c20f050612f409282b0850703a405f425f98f6319c62986011831091e010801f182908ae12f86048317062c58e421f834e13ba06fcc2501be317a074c2a101d106460c88dc881071364041420181e60ac2041c19f06a23adc0418f0283cb0bb40f240e9992a31e41498c8f0402326c26b821f191a) (ReplayFast.packedGroup 6 0x16dc0d385d502f10116032800d012202a401fc4b1094a0be426c85f504361664051821516fa0f440268276803300fc5c18d590302006201fcd5b02422e0a01ac4b709a21272012c02900a617fc30d8ef10dfe1aa41b281ad02c6058472684fd04d60222011cd5b1a8217d40838d5c80432cf418a8d4a803b35240838d3c8023082c72081ff044a099c0a78ef702a6061409d400d801a02fc0068299001a0044093812d008a0142008c00d004212f4023805d02320044032801d172e01b45cd401d823212f400e8055083600d4332867d014e2c24005819a803b2c441198c69003a014c01f40118022008c0128cb280bb04b4006804f80220a02023c00d00420afa01fc26f0456180a01ac41b1b0e368c0e48332804b33545d180af162d007e3048ea10cfa04d2006c1ef0556091401f8021008e007c1378053004a003400e80350585009602380c90049007e00f82c0808f00fc023812d0429011e25880c704de051c3318d951e86010e2528bf6807f091401f813d015a02a201fc221008e010c02c803f0561011e0be8dfd034e12f4704835d0172010e25882010445008601080bf03de00860108060804b007c09440238022038c011400980122c42011c01117a5007e09e80ac8033004c07840058232006400f84bd004a374401280430032007c0118583000a05d2021c019003e12f401180250b0638ec1044023803200946e3801f0032010c25e8e3b024e05341bb802280870064023801e804b0a2c00f801900431644063401f8032010c00f8021004a006425b90030461009600c84b720060862010c0e7003f0064012801f096e400c0ba401f8032009400f84b72006370478982250042329c60c8bc919be373a00fc019096e400c1098019003e008625b90030121007e00c8dc1014a12dc0e280fb0102007c02e809306ba02c40108c9902aa01f405940258556009411080e918cd009600c8283004a129425781fb187a357c6e3805f1ac20ed405e8c02804b019c1418019004a0af41e9802d095e02040bd8057009e35545e88ea2809f017c1da804e804b019c14180810956359c0bc805706be0a7c0128e4c80cf0a0c10d801900ce0204167406789aa3cbc040805f00fe0ed410184a50146316c618406383de02fa027c215057a0d7c130401f896e071471b40198232006425e804f1fce049c0de8fb11ea6402c1bb808100a20ad403181c3052e019c6168d0f1a2a2cb400f808d16ee0b8417381f5032e03e4779406781020ddc02884bd1fce04f4056817a80c70064166804f80320ddc0408063024e0ad4033806900e230b46778d0f165a106c0274071810201a409e8111010205ec036c4bd01c101a609e8d3b015a3472033c0831929018e00c8377097a020402880cf00320dc477784bd0872100c08b8f6d093604947c7809507ca022c1d4848908463e7c19b8067020209fc14782950a92048a028c0111929013e02b81ce8047020c6418c7119a630845e98b1700ae138200cc0190046020402781150102014403186a10595018e35080e90102063463a8c3909e2133412140518d4203a4040817a809f006401180811a5e02043508d3b193606f40438051170e3adc14b40198046020403680191a1a02046788d2300ae34bc20d80a117e630bc105851b0cf607fc0318d2d030a19f45bc84bb1b0e037c7ea8d8c8033020400c8cf319de34040408be318520f4c63a8f0f19f61b4c789867f044a01c200cc08100d23c4c00c8d0f1a3a30b45f580570836013a00cc225096e02a402b809701561c041e98018812f300461d8017041600b47204069810201a46878d171a3a31d46164069810202a402b808704de01a45fd8c751775021e0408c01054a005c05a406d804602046468c7904e2322c64d80e91e26089410e870080d3106c00b820b03fe19f46c38da30c12074c199404f802e0662012c01717f1008e0958023019a07bc155804f05ba020404b84d90b5a12640de8be11ef2099c14884f101f603e407f8279004a3df417384af09d63c2c12a8d591aaa0b1461b404f837a2f847bc80f901fe3bcc0348f7c804704ac07d8081004633ec6778d0119e202045f18c2907a600b4075806c8047013c09580cb0102008c6868c2d013a08fa011c08104de008c5f98c2f0956082c69381ff1eb6132c33e84151b46146c37c8d2d0bea34aa011c26f01f6020425580e51eb63abc2658351082a03d41ae8ddb010e008c7ca85f503cd039607d808104f60a7c16280dd1aa1032e027812b010234bc0408c3b0956354c04ecf5b02863aba036c4af020633fa027c12b0102032c25d804f095e03ca027c0cb097604ac07d8081019a01f402784ab16fe12bc12d8b82809f039425d804f030e01b412d809c81cb345c0728d0c813b09bc106867a80db07e403680e51a2d01b6027826f00da02747c9866480db09bc03184ab00d9033604082b8819703ec040812f019633ec67f8cef17c633c461483d1005a03aa065c0fb026604bc095808101962ddc5a88b79170a0adc5c040cb8102033468d8bff04de032a066c18700fa02040a084cb019a345c0b68c34819b02040a48c2f019a34320a4c08101ca0204137825900c6082c5dd4141855a02040d081411362175c13d414187a20f542558c3e826705a408b85e6825f0204680812b01023474600807d1a5e2e1c6ae8c3b0416)) (q (ReplayFast.packedGroup 6 0x59411383d3005a020400780d5041618ac6488657097e367a008c003054604640a5800d0556059418782f901b2036c024817d1cdd003e0a5811907a600b431482aa801b0aac0a58227023202040068d751b3e003c33e81fd02622f1a007c153034e052c08c83d30556089c01580810d4e18b47398303020a0354187835d021e021406c803901320124572400d829604641e982ab044e00ac04086590cae1a9c3168da31b2a39cc18180d1020a3cac1d981fd07ea0e24229842d0a722a3c37840078556052c113802b02320f4c79582610d961b4c1ae8de31af219fc06b8d75051a001a004c12d024d001e113800703fa04c46cf4001801e003410384b50966125c16482b1002209b425884a31e12004c657800102d608bc66480091901000602b80010491004e25880071e12128c25a826d00b603f47b082ab199205c40b54011801a0ac425982c9001e004401981f7094a352c00980a9002a33dc155810904de00f400f8bb501ee023a00ac011001a003c0fb80130152129425a811509660b2408d8d12802700cc2528d4b096a045425982c907a2125c00982210012344a009c10b0555004625a800d022a12cc1648c91191e00440358c8d096a045425982c91922326c0c78c78802300340038c8f00b603f47b082ab193605c4632400f801a12d4017806280030bbc17a8000801b12dc151400b80060a8a002c3d501d5000e002800280130f440f68182800f09cc0398017000e02fc0278079001a002c03c800f025a32342698c7d024e00242dc8cb68013009c11482bb0452009c0048fb2801f002c0968079024e0ad402a84d3096a009c0078ac50515003e6248c8901de3362005c0790016003605d828a801700340968c69197231f4093800b1855003603c812d024e002c096801b004e062430586590cca1b4c0088dff0026003400740139e0a31e2008cc771912093c069872b19b1003e63283b91785002e713800f031604fc0054007800e01ca006c1a90185001e00b8079001a0044003801300aa0d840148c8707a21c8414d8c7880270d840148013002a017c1da8dad07a209d200ac36101da2abc0d48252802701541b08029002600dc72b8c9905e60bbc6c04013882a09f475a8f49034e2abc076400780f2003400880e900f2178c003841504a20a2a003c5e30966133c02a836106520be419987270d6a0f2c6bc800680230aac1b08011002604345578015035231da009ccd90026326200ac0e909a600a406282290d4e3eca008c01106c20afc0098c6503523102008c011057e004e02a83610321004607484b30a5e0a9c648400d801a016c107400d803a00841558019002600a40068f5b1d5e10541ae803704e90036006801504ea00a430586a9023e004200ac01500de04240ef40138026094a010c2ab01d2134c0148021191a32dc1e881ed0d521b4c0f283008043046c13a401d841e03a439480788037014c02a8c6880132d7c00483548033072c6344017800626aa009c2b30212093a006c05316ad0006000815f0381000e1558003001a18340068003173100360068f09010200360018013001a326c6478017191a2ac41e98c16802f00340018013193603a42688029003231941378c17002e0aba00cc06501d1005e0a881068027003400180e9096e0ac46f380788023319463581e118d9000e00181730021000e008801b04820064008800d000607dc054801315620f4c15e401380360ae2001c2b10006004c25b8dd080270ac40068011002607dc1b08001014602441e8805f076a36b2009c0190151000e1588dc70562003400880190026006c000801d001a0d84008801b002e000c1718221095e04e409b80230cf601dc13384151e922ff200ecd311a6a34e41b283d11b5a0ed402f82088033037400e80110036000400680130032086c7ad8eaf082a0d7401081370272078c15c402199ea00dc67f401980260be400c4013802e004c00d8b48803b004400b8013003601d45a440198b32086a008c4b1042e0aac008821b0042003400e84b100ca12dc0148025095e00646988cf51a7e0d84020809b036e0cfc20a80351a810066032802519da12bc014860b0d7a1aa433284db006202a41b080c5094a1a8c72b8d891e6e0fbc1c784150836105c19f831f0d561afc1a48059003233dc01a82b88033006467e401d89620074008800d008a086c006801101221334327803e808b12ec01fc0a903ee075c051402580a601546794011896200440068065094a00940298cf6804b01940148ced0c1619f43698bf7041607fc1338091044234f4022826f1a9500462588011003b00740064023835a085200ec4a5044208540128d3c8023086c00682f90b32132c2528011095e01345bd803f170500460148ced0c16194433e8bf7002212ec00e402184720aac1228091001a008401181f706c200a404d841b008e12940e6404780523bc435480c506c2026c20a8041067e00940298035003e099c0bc8e43046d00d67a4824d04ce0812011c02100a600340148091004600d4258801f04de350201ac11d00f614c42138b65006a371c04f402380523bc436980530a6e12c400f826704de011405b8d3b0996008a022c2630435008611081f7001a00a4048804500aa0d8408986a31cae1bf420a841b00423ad40df80468043129401040478a62135c75a827d1e92) (q (ReplayFast.packedGroup 2 0x4025803b16190016155814b044e00ac09e8003023202040fe86791af2001c025800d02ae00cc6928d4b001235140a2800503560ac410380a3158a33da006c00302320204645800900a1001e1558fad0295000e155814b00060a8c113800d000e003c060801102a6383a007c2ab0232000c151814b001a) (ReplayFast.packedGroup 1 0x580010232020402181d900030aac0a58227027a000c08c8081000a082c6458051001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20189 : (runProg 6 (evenMask 217) (s20189,get4 s20189 0) p20189).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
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
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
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
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h50 h66 h67 h73 h77 h82 h98 h116
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u74 := (R u77 (R u73 (R u65 Z437 65) 73) 77)
  have u75 := (R u77 (R u73 (R u65 Z443 65) 73) 77)
  have u89 := (R u77 (R u73 (R u65 Z449 65) 73) 77)
  have u105 := (R u77 (R u73 (R u65 Z450 65) 73) 77)
  have u13 := (R u77 Z618 77)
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
  have good : Claims4 f s20189 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4968,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5617,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2269 112),(R (R Z7256 u74 74) u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3320⟩,⟨⟨Z315,Z5129,Z315,Z315⟩,⟨Z1519,(R Z6005 u116 116),Z1519,Z1519⟩,⟨(R u48 Z2464 48),(R (R (R Z7516 u82 82) u89 89) u116 116),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3564⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z5351,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z6770 u75 75),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨Z2816,(R Z7651 u98 98),Z2816,Z2816⟩,Z3827⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5459,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z2028,(R Z6997 u98 98),Z2028,Z2028⟩,Z3077,Z4809⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4993,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5654,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u77 Z2330 77),(R (R Z7316 u75 75) u82 82),(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3395⟩,⟨⟨Z357,Z5167,Z357,Z357⟩,⟨(R u32 Z1573 32),(R (R Z6361 u82 82) u98 98),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u50 (R u49 Z2524 49) 50),(R (R Z7533 u82 82) u116 116),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,Z3641⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5377,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1851,Z6809,Z1851,Z1851⟩,⟨Z2865,(R (R Z7720 u89 89) u116 116),Z2865,Z2865⟩,Z3868⟩,⟨⟨(R Z1144 u82 82),Z5482,(R Z1144 u82 82),(R Z1144 u82 82)⟩,⟨(R u112 Z2067 112),(R Z7090 u82 82),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3135,Z4842⟩⟩,⟨⟨⟨Z186,Z5036,Z186,Z186⟩,⟨(R u32 Z1414 32),Z5687,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2385 112),(R (R Z7371 u75 75) u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3455⟩,⟨⟨Z475,Z5228,Z475,Z475⟩,⟨(R u96 Z1607 96),(R (R Z6543 u98 98) u105 105),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2645,(R (R Z7552 u82 82) u116 116),Z2645,Z2645⟩,Z3675⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5411,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1931,(R Z6887 u82 82),Z1931,Z1931⟩,⟨Z2985,(R (R Z7753 u98 98) u105 105),Z2985,Z2985⟩,Z4738⟩,⟨⟨Z1190,Z5514,Z1190,Z1190⟩,⟨Z2158,(R (R Z7202 u74 74) u82 82),Z2158,Z2158⟩,Z3194,Z4906⟩⟩,⟨⟨⟨Z263,Z5095,Z263,Z263⟩,⟨(R u96 Z1456 96),Z5742,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2428 112),(R Z7500 u82 82),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3521⟩,⟨⟨Z588,Z5327,Z588,Z588⟩,⟨(R u96 Z1653 96),(R Z6734 u82 82),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u50 Z2753 50),(R (R Z7591 u98 98) u116 116),(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z3739⟩,⟨⟨Z1005,Z5439,Z1005,Z1005⟩,⟨Z1990,(R (R Z6952 u82 82) u105 105),Z1990,Z1990⟩,⟨Z3030,(R Z7785 u116 116),Z3030,Z3030⟩,Z4788⟩,⟨⟨(R u32 Z1218 32),Z5589,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2223,(R Z7224 u74 74),Z2223,Z2223⟩,Z3236,Z4944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4972,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1313,Z5624,Z1313,Z1313⟩,⟨(R u112 Z2279 112),(R (R Z7275 u74 74) u105 105),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3326⟩,⟨⟨Z326,Z5139,Z326,Z326⟩,⟨(R u32 Z1530 32),Z6081,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2472 112),(R (R Z7521 u82 82) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3589⟩,⟨⟨Z697,Z5356,Z697,Z697⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z6794 u82 82),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2821,(R Z7675 u116 116),Z2821,Z2821⟩,Z3852⟩,⟨⟨Z1102,Z5466,Z1102,Z1102⟩,⟨(R u48 Z2035 48),Z7011,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R Z3100 u116 116),Z4816⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5001,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1375,Z5662,Z1375,Z1375⟩,⟨(R Z2342 u105 105),(R (R Z7333 u75 75) u98 98),(R Z2342 u105 105),(R Z2342 u105 105)⟩,Z3424⟩,⟨⟨Z366,Z5177,Z366,Z366⟩,⟨(R u32 Z1577 32),(R (R Z6373 u82 82) u105 105),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z7537 u82 82),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,Z3651⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5384,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1871,(R Z6819 u98 98),Z1871,Z1871⟩,⟨Z2890,(R Z7737 u98 98),Z2890,Z2890⟩,Z3872⟩,⟨⟨Z1160,Z5489,Z1160,Z1160⟩,⟨(R u112 Z2074 112),(R Z7094 u82 82),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3141,Z4854⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5078,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1424 32),Z5701,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2390 112),(R (R Z7385 u75 75) u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3463⟩,⟨⟨Z518,Z5251,Z518,Z518⟩,⟨(R u32 Z1638 32),(R (R Z6548 u98 98) u116 116),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u113 Z2712 113),(R (R Z7556 u82 82) u116 116),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3697⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5422,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1950,(R (R Z6907 u74 74) u98 98),Z1950,Z1950⟩,⟨(R Z2997 u114 114),(R (R Z7757 u98 98) u116 116),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4744⟩,⟨⟨Z1197,Z5522,Z1197,Z1197⟩,⟨(R (R Z2188 u74 74) u98 98),(R (R Z7206 u74 74) u82 82),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,Z3204,Z4912⟩⟩,⟨⟨⟨Z289,Z5102,Z289,Z289⟩,⟨Z1471,Z5768,Z1471,Z1471⟩,⟨(R u112 Z2432 112),(R Z7504 u82 82),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3527⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5332,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨Z1723,(R Z6751 u74 74),Z1723,Z1723⟩,⟨Z2775,(R Z7615 u105 105),Z2775,Z2775⟩,Z3758⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5444,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z2002,(R Z6958 u82 82),Z2002,Z2002⟩,⟨Z3034,(R Z7806 u116 116),Z3034,Z3034⟩,Z4793⟩,⟨⟨(R u96 Z1232 96),Z5598,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2241 u75 75) u105 105),(R Z7235 u74 74),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,Z3260,Z4952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4981,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1321,Z5631,Z1321,Z1321⟩,⟨(R u112 Z2286 112),(R (R Z7282 u74 74) u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3335⟩,⟨⟨Z346,Z5147,Z346,Z346⟩,⟨(R u96 Z1547 96),(R (R Z6205 u74 74) u105 105),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2478 112),(R (R (R Z7525 u82 82) u98 98) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3614⟩,⟨⟨(R Z747 u13 13),Z5364,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1820,(R Z6798 u82 82),Z1820,Z1820⟩,⟨Z2828,(R (R (R Z7690 u89 89) u98 98) u105 105),Z2828,Z2828⟩,Z3858⟩,⟨⟨Z1114,Z5470,Z1114,Z1114⟩,⟨(R u48 Z2045 48),(R Z7055 u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3105,Z4828⟩⟩,⟨⟨⟨Z141,Z5012,Z141,Z141⟩,⟨Z1383,Z5667,Z1383,Z1383⟩,⟨(R u48 Z2352 48),(R (R (R Z7356 u75 75) u98 98) u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3433⟩,⟨⟨Z380,Z5199,Z380,Z380⟩,⟨(R u32 Z1582 32),(R Z6381 u82 82),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z7541 u82 82),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z3658⟩,⟨⟨(R u50 Z898 50),Z5391,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6839 u98 98),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2924 113),(R (R Z7741 u98 98) u105 105),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3882⟩,⟨⟨Z1172,Z5498,Z1172,Z1172⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7118 u89 89) u98 98),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3154,Z4862⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5082,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1431 32),Z5718,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2404 48),(R (R Z7491 u82 82) u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3495⟩,⟨⟨(R Z533 u9 9),Z5316,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1644 96),(R Z6641 u105 105),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2719 113),(R Z7560 u82 82),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3704⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5431,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1960,(R (R Z6922 u75 75) u98 98),Z1960,Z1960⟩,⟨Z3006,(R Z7761 u98 98),Z3006,Z3006⟩,Z4755⟩,⟨⟨Z1201,Z5542,Z1201,Z1201⟩,⟨Z2203,(R (R Z7210 u74 74) u82 82),Z2203,Z2203⟩,Z3208,Z4921⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5118,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R Z1489 u13 13),Z5801,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u112 Z2436 112),(R Z7508 u82 82),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3533⟩,⟨⟨(R u77 Z648 77),Z5339,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u50 Z1729 50),(R (R Z6758 u74 74) u116 116),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R Z2785 u114 114),(R Z7643 u98 98),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3762⟩,⟨⟨Z1044,Z5448,Z1044,Z1044⟩,⟨Z2016,(R Z6971 u89 89),Z2016,Z2016⟩,⟨Z3042,(R Z7833 u116 116),Z3042,Z3042⟩,Z4800⟩,⟨⟨(R u96 Z1241 96),Z5602,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2248 48),(R (R Z7245 u74 74) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u48 (R u32 Z3283 32) 48),Z4957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4985,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1327,Z5638,Z1327,Z1327⟩,⟨Z2307,(R (R Z7311 u75 75) u82 82),Z2307,Z2307⟩,Z3372⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5158,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1558 96),(R Z6353 u82 82),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u113 Z2512 113),(R (R Z7529 u82 82) u98 98),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3618⟩,⟨⟨(R u77 Z765 77),Z5373,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨Z1834,(R Z6803 u82 82),Z1834,Z1834⟩,⟨Z2839,(R (R Z7694 u89 89) u98 98),Z2839,Z2839⟩,Z3862⟩,⟨⟨Z1125,Z5475,Z1125,Z1125⟩,⟨(R u112 Z2058 112),(R (R Z7085 u82 82) u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z3131 u53 53) u57 57),Z4833⟩⟩,⟨⟨⟨Z161,Z5016,Z161,Z161⟩,⟨(R Z1408 u89 89),Z5674,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2373,(R (R Z7360 u75 75) u98 98),Z2373,Z2373⟩,Z3439⟩,⟨⟨Z471,Z5209,Z471,Z471⟩,⟨(R u96 Z1603 96),(R Z6525 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2615 113),(R Z7545 u82 82),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3666⟩,⟨⟨(R u50 Z903 50),Z5398,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6857 u116 116),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u50 Z2966 50),(R Z7746 u98 98),(R u50 Z2966 50),(R u50 Z2966 50)⟩,Z3886⟩,⟨⟨Z1180,Z5509,Z1180,Z1180⟩,⟨Z2145,(R (R (R Z7174 u74 74) u75 75) u82 82),Z2145,Z2145⟩,Z3158,Z4878⟩⟩,⟨⟨⟨Z247,Z5090,Z247,Z247⟩,⟨(R u96 Z1445 96),Z5732,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2408 48),(R (R Z7495 u82 82) u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3505⟩,⟨⟨Z565,Z5320,Z565,Z565⟩,⟨(R u96 Z1648 96),(R Z6721 u98 98),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2726 113),(R Z7566 u82 82),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3716⟩,⟨⟨Z995,Z5435,Z995,Z995⟩,⟨(R Z1972 u98 98),(R (R Z6948 u82 82) u89 89),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7766 u98 98),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4777⟩,⟨⟨(R u32 Z1210 32),Z5558,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2209,(R (R Z7214 u74 74) u82 82),Z2209,Z2209⟩,Z3223,Z4940⟩⟩,⟨⟨⟨Z308,Z5122,Z308,Z308⟩,⟨(R u77 Z1506 77),Z5822,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R u48 Z2459 48),(R (R (R Z7512 u82 82) u89 89) u98 98),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3555⟩,⟨⟨(R u77 (R u73 Z656 73) 77),Z5344,(R u77 (R u73 Z656 73) 77),(R u77 (R u73 Z656 73) 77)⟩,⟨Z1765,(R Z6766 u75 75),Z1765,Z1765⟩,⟨Z2807,(R Z7647 u98 98),Z2807,Z2807⟩,Z3821⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z5455,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z2024,(R Z6992 u98 98),Z2024,Z2024⟩,Z3050,Z4804⟩,⟨⟨(R u96 Z1247 96),Z5609,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2255 48),(R (R Z7252 u74 74) u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u112 (R u96 Z3309 96) 112),Z4961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4969,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1307,Z5618,Z1307,Z1307⟩,⟨(R u112 Z2273 112),(R (R Z7259 u74 74) u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3321⟩,⟨⟨Z316,Z5131,Z316,Z316⟩,⟨(R u32 Z1520 32),(R Z6035 u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2465 48),(R (R Z7518 u82 82) u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3566⟩,⟨⟨(R Z692 u13 13),Z5352,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R (R Z1791 u33 33) u51 51),(R (R Z6773 u75 75) u116 116),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨Z2818,(R Z7670 u105 105),Z2818,Z2818⟩,Z3829⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5463,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z2029,(R Z6998 u98 98),Z2029,Z2029⟩,Z3078,Z4810⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4995,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1359 u74 74) u82 82),Z5656,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u77 Z2336 77),(R (R Z7317 u75 75) u82 82),(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3397⟩,⟨⟨Z359,Z5171,Z359,Z359⟩,⟨(R u32 Z1574 32),(R (R Z6362 u82 82) u98 98),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u50 (R u49 Z2525 49) 50),(R Z7534 u82 82),(R u50 (R u49 Z2525 49) 50),(R u50 (R u49 Z2525 49) 50)⟩,Z3644⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5381,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1853,(R Z6811 u105 105),Z1853,Z1853⟩,⟨Z2866,(R Z7733 u98 98),Z2866,Z2866⟩,Z3869⟩,⟨⟨(R Z1146 u82 82),Z5483,(R Z1146 u82 82),(R Z1146 u82 82)⟩,⟨(R u112 Z2070 112),(R Z7091 u82 82),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3137,Z4850⟩⟩,⟨⟨⟨Z187,Z5041,Z187,Z187⟩,⟨(R u32 Z1418 32),Z5692,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2386 112),(R (R (R Z7377 u75 75) u105 105) u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3456⟩,⟨⟨Z478,Z5238,Z478,Z478⟩,⟨(R u96 Z1608 96),(R (R Z6545 u98 98) u116 116),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2647,(R (R Z7553 u82 82) u116 116),Z2647,Z2647⟩,Z3677⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5418,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1934,(R Z6891 u98 98),Z1934,Z1934⟩,⟨(R Z2993 u114 114),(R (R Z7754 u98 98) u116 116),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4739⟩,⟨⟨Z1191,Z5515,Z1191,Z1191⟩,⟨Z2159,(R (R Z7203 u74 74) u82 82),Z2159,Z2159⟩,Z3201,Z4907⟩⟩,⟨⟨⟨Z267,Z5096,Z267,Z267⟩,⟨(R u96 Z1457 96),Z5746,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2429 112),(R (R Z7501 u82 82) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3522⟩,⟨⟨Z590,Z5328,Z590,Z590⟩,⟨(R u96 Z1654 96),Z6735,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2762,(R Z7593 u98 98),Z2762,Z2762⟩,Z3741⟩,⟨⟨Z1010,Z5440,Z1010,Z1010⟩,⟨Z1993,(R (R Z6953 u82 82) u116 116),Z1993,Z1993⟩,⟨Z3031,(R Z7786 u116 116),Z3031,Z3031⟩,Z4789⟩,⟨⟨(R u32 Z1219 32),Z5591,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2232,(R (R Z7228 u74 74) u98 98),Z2232,Z2232⟩,Z3248,Z4945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4978,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1315,Z5625,Z1315,Z1315⟩,⟨(R u112 Z2280 112),(R (R Z7279 u74 74) u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3327⟩,⟨⟨Z334,Z5140,Z334,Z334⟩,⟨(R u32 Z1531 32),(R (R Z6178 u74 74) u82 82),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2473 112),(R (R Z7522 u82 82) u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3591⟩,⟨⟨(R u77 Z706 77),Z5357,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R Z6795 u82 82) u89 89),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2822,(R Z7676 u116 116),Z2822,Z2822⟩,Z3854⟩,⟨⟨Z1103,Z5467,Z1103,Z1103⟩,⟨(R u48 Z2038 48),(R (R Z7039 u74 74) u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3101,Z4817⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5005,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1376,Z5663,Z1376,Z1376⟩,⟨Z2348,(R (R Z7337 u75 75) u116 116),Z2348,Z2348⟩,Z3427⟩,⟨⟨Z377,Z5182,Z377,Z377⟩,⟨(R u32 Z1579 32),(R (R Z6377 u82 82) u116 116),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7538 u82 82),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3653⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5385,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1873,(R Z6823 u116 116),Z1873,Z1873⟩,⟨(R Z2891 u116 116),(R Z7738 u98 98),(R Z2891 u116 116),(R Z2891 u116 116)⟩,Z3875⟩,⟨⟨Z1161,Z5490,Z1161,Z1161⟩,⟨(R u112 Z2076 112),(R Z7097 u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3147,Z4859⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5079,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1425 32),Z5711,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2401,(R (R Z7387 u75 75) u116 116),Z2401,Z2401⟩,Z3464⟩,⟨⟨Z519,Z5313,Z519,Z519⟩,⟨(R u32 Z1640 32),(R Z6557 u98 98),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u113 Z2713 113),(R Z7557 u82 82),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3699⟩,⟨⟨(R Z984 u81 81),Z5423,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1954,(R (R Z6910 u74 74) u105 105),Z1954,Z1954⟩,⟨(R Z2998 u114 114),(R (R Z7758 u98 98) u116 116),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4745⟩,⟨⟨Z1198,Z5525,Z1198,Z1198⟩,⟨Z2189,(R (R Z7207 u74 74) u82 82),Z2189,Z2189⟩,Z3205,Z4914⟩⟩,⟨⟨⟨Z293,Z5114,Z293,Z293⟩,⟨Z1477,Z5773,Z1477,Z1477⟩,⟨(R u112 Z2433 112),(R (R Z7505 u82 82) u105 105),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3528⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5333,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u50 Z1724 50),(R (R Z6753 u74 74) u89 89),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨Z2780,(R Z7618 u116 116),Z2780,Z2780⟩,Z3759⟩,⟨⟨(R Z1040 u116 116),Z5445,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2004,(R Z6960 u89 89),Z2004,Z2004⟩,⟨Z3035,(R Z7807 u116 116),Z3035,Z3035⟩,Z4794⟩,⟨⟨(R u96 Z1235 96),Z5599,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2242,(R (R (R Z7238 u74 74) u89 89) u98 98),Z2242,Z2242⟩,Z3261,Z4953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4982,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1322,Z5632,Z1322,Z1322⟩,⟨(R u112 Z2287 112),(R Z7289 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3337⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5150,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1548 96),(R (R Z6207 u74 74) u105 105),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2481 112),(R (R Z7526 u82 82) u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3615⟩,⟨⟨(R Z748 u13 13),Z5365,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1821,(R (R Z6800 u82 82) u116 116),Z1821,Z1821⟩,⟨Z2831,(R (R (R Z7691 u89 89) u98 98) u116 116),Z2831,Z2831⟩,Z3859⟩,⟨⟨Z1119,Z5472,Z1119,Z1119⟩,⟨(R u48 Z2047 48),(R (R Z7058 u75 75) u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3109,Z4829⟩⟩,⟨⟨⟨Z158,Z5013,Z158,Z158⟩,⟨Z1385,Z5671,Z1385,Z1385⟩,⟨(R u48 Z2359 48),(R (R Z7357 u75 75) u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3434⟩,⟨⟨Z403,Z5201,Z403,Z403⟩,⟨(R u96 Z1599 96),(R Z6393 u82 82),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2612 113),(R Z7542 u82 82),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3660⟩,⟨⟨(R u50 Z899 50),Z5392,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z6842 u98 98) u116 116),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2930 113),(R (R Z7742 u98 98) u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3883⟩,⟨⟨Z1173,Z5499,Z1173,Z1173⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7128 u98 98),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3155,Z4867⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5083,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u32 Z1432 32),Z5719,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2405 48),(R Z7492 u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3500⟩,⟨⟨(R Z534 u9 9),Z5317,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1645 96),Z6701,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2720 113),(R Z7562 u82 82),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3706⟩,⟨⟨Z989,Z5432,Z989,Z989⟩,⟨Z1966,(R (R Z6926 u75 75) u116 116),Z1966,Z1966⟩,⟨Z3009,(R Z7762 u98 98),Z3009,Z3009⟩,Z4757⟩,⟨⟨(R u32 Z1203 32),Z5543,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2204,(R (R Z7211 u74 74) u82 82),Z2204,Z2204⟩,Z3210,Z4937⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5119,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1490 u13 13),Z5806,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u112 Z2437 112),(R Z7509 u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3536⟩,⟨⟨(R u77 (R u73 Z650 73) 77),Z5340,(R u77 (R u73 Z650 73) 77),(R u77 (R u73 Z650 73) 77)⟩,⟨(R u50 Z1731 50),(R Z6760 u74 74),(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨(R Z2786 u114 114),(R Z7644 u98 98),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3763⟩,⟨⟨Z1056,Z5449,Z1056,Z1056⟩,⟨Z2019,(R Z6972 u98 98),Z2019,Z2019⟩,⟨Z3044,(R Z7837 u116 116),Z3044,Z3044⟩,Z4801⟩,⟨⟨(R u96 Z1242 96),Z5603,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2249 48),(R (R Z7248 u74 74) u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u48 (R u32 Z3284 32) 48),Z4958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4990,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1328,Z5642,Z1328,Z1328⟩,⟨Z2312,(R (R (R Z7313 u75 75) u82 82) u105 105),Z2312,Z2312⟩,Z3384⟩,⟨⟨Z353,Z5159,Z353,Z353⟩,⟨(R u96 Z1559 96),(R Z6354 u82 82),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u113 Z2515 113),(R (R Z7530 u82 82) u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3619⟩,⟨⟨(R Z775 u75 75),Z5374,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1840,(R Z6804 u82 82),Z1840,Z1840⟩,⟨Z2840,(R (R Z7695 u89 89) u98 98),Z2840,Z2840⟩,Z3863⟩,⟨⟨Z1129,Z5476,Z1129,Z1129⟩,⟨(R u112 Z2061 112),(R Z7087 u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3132,Z4837⟩⟩,⟨⟨⟨Z165,Z5020,Z165,Z165⟩,⟨(R (R Z1409 u75 75) u89 89),Z5675,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u112 Z2375 112),(R (R Z7361 u75 75) u98 98),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3451⟩,⟨⟨Z472,Z5214,Z472,Z472⟩,⟨(R u96 Z1604 96),(R Z6533 u98 98),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2616 113),(R (R (R Z7546 u82 82) u105 105) u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3668⟩,⟨⟨(R Z904 u17 17),Z5402,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6869 u116 116),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2973,(R Z7747 u98 98),Z2973,Z2973⟩,Z4735⟩,⟨⟨Z1185,Z5511,Z1185,Z1185⟩,⟨Z2146,(R (R (R Z7178 u74 74) u75 75) u98 98),Z2146,Z2146⟩,Z3189,Z4883⟩⟩,⟨⟨⟨Z249,Z5091,Z249,Z249⟩,⟨(R u96 Z1446 96),Z5733,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2409 48),(R Z7496 u82 82),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3506⟩,⟨⟨Z567,Z5321,Z567,Z567⟩,⟨(R u96 Z1649 96),Z6722,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2734,(R Z7568 u98 98),Z2734,Z2734⟩,Z3719⟩,⟨⟨Z997,Z5436,Z997,Z997⟩,⟨(R Z1976 u98 98),(R (R Z6949 u82 82) u98 98),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z3026,(R Z7767 u98 98),Z3026,Z3026⟩,Z4784⟩,⟨⟨(R u32 Z1212 32),Z5571,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2211,(R (R Z7217 u74 74) u98 98),Z2211,Z2211⟩,Z3225,Z4941⟩⟩,⟨⟨⟨Z309,Z5126,Z309,Z309⟩,⟨Z1507,Z5846,Z1507,Z1507⟩,⟨(R u48 Z2461 48),(R (R Z7513 u82 82) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3559⟩,⟨⟨(R u77 (R u73 Z657 73) 77),Z5345,(R u77 (R u73 Z657 73) 77),(R u77 (R u73 Z657 73) 77)⟩,⟨Z1770,(R Z6767 u75 75),Z1770,Z1770⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7648 u98 98),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3823⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5456,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z2025,(R (R Z6994 u98 98) u105 105),Z2025,Z2025⟩,Z3051,Z4806⟩,⟨⟨Z1255,Z5610,Z1255,Z1255⟩,⟨(R u48 Z2259 48),(R (R Z7253 u74 74) u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u112 (R u96 Z3310 96) 112),Z4965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4970,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1310,Z5619,Z1310,Z1310⟩,⟨(R u112 Z2274 112),(R Z7267 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3323⟩,⟨⟨Z320,Z5137,Z320,Z320⟩,⟨(R u32 Z1521 32),(R Z6045 u82 82),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2469 48),(R (R Z7519 u82 82) u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3572⟩,⟨⟨(R Z694 u13 13),Z5353,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R Z1812 u97 97),(R Z6778 u75 75),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2819,(R Z7673 u116 116),Z2819,Z2819⟩,Z3830⟩,⟨⟨Z1095,Z5464,Z1095,Z1095⟩,⟨Z2030,(R Z6999 u98 98),Z2030,Z2030⟩,Z3081,Z4812⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4996,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1360,Z5657,Z1360,Z1360⟩,⟨(R u77 Z2337 77),(R (R Z7318 u75 75) u82 82),(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3399⟩,⟨⟨Z360,Z5172,Z360,Z360⟩,⟨(R u32 Z1575 32),(R (R Z6364 u82 82) u98 98),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u50 (R u49 Z2526 49) 50),(R Z7535 u82 82),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,Z3647⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5382,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z6812 u116 116),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2870,(R (R Z7735 u98 98) u116 116),Z2870,Z2870⟩,Z3870⟩,⟨⟨(R Z1147 u82 82),Z5487,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u112 Z2071 112),(R Z7092 u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3138,Z4851⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5073,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1419 32),Z5693,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2388 112),(R (R Z7383 u75 75) u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3458⟩,⟨⟨Z479,Z5240,Z479,Z479⟩,⟨(R u32 Z1633 32),(R (R Z6546 u98 98) u116 116),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2648,(R (R Z7554 u82 82) u116 116),Z2648,Z2648⟩,Z3684⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5420,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1945,(R Z6895 u116 116),Z1945,Z1945⟩,⟨(R Z2994 u114 114),(R (R Z7755 u98 98) u116 116),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4741⟩,⟨⟨Z1193,Z5516,Z1193,Z1193⟩,⟨Z2162,(R (R (R Z7204 u74 74) u82 82) u89 89),Z2162,Z2162⟩,Z3202,Z4908⟩⟩,⟨⟨⟨Z270,Z5097,Z270,Z270⟩,⟨(R u96 Z1458 96),Z5760,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2430 112),(R (R Z7502 u82 82) u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3524⟩,⟨⟨Z591,Z5330,Z591,Z591⟩,⟨(R u96 Z1656 96),(R Z6738 u98 98),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2768,(R Z7594 u98 98),Z2768,Z2768⟩,Z3742⟩,⟨⟨Z1021,Z5442,Z1021,Z1021⟩,⟨Z1996,(R Z6955 u82 82),Z1996,Z1996⟩,⟨Z3032,(R (R Z7797 u105 105) u116 116),Z3032,Z3032⟩,Z4790⟩,⟨⟨(R u32 Z1221 32),Z5592,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2238 u75 75) u105 105),(R (R Z7231 u74 74) u105 105),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,Z3258,Z4946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4979,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1316,Z5626,Z1316,Z1316⟩,⟨(R u112 Z2281 112),(R (R Z7280 u74 74) u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3328⟩,⟨⟨Z335,Z5141,Z335,Z335⟩,⟨(R u32 Z1533 32),(R (R Z6193 u74 74) u98 98),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2474 112),(R (R Z7523 u82 82) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3596⟩,⟨⟨(R Z723 u74 74),Z5362,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z6796 u82 82) u98 98),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2823,(R (R Z7688 u89 89) u98 98),Z2823,Z2823⟩,Z3856⟩,⟨⟨Z1105,Z5468,Z1105,Z1105⟩,⟨(R u48 Z2039 48),(R (R Z7043 u74 74) u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3103 u116 116),Z4819⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5006,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1380,Z5665,Z1380,Z1380⟩,⟨(R u48 Z2349 48),(R (R (R Z7343 u75 75) u89 89) u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3428⟩,⟨⟨Z378,Z5186,Z378,Z378⟩,⟨(R u32 Z1580 32),(R (R Z6378 u82 82) u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R (R Z7539 u82 82) u105 105),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,Z3654⟩,⟨⟨Z894,Z5389,Z894,Z894⟩,⟨Z1886,(R (R Z6829 u89 89) u98 98),Z1886,Z1886⟩,⟨(R Z2892 u116 116),(R Z7739 u98 98),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z3880⟩,⟨⟨Z1164,Z5493,Z1164,Z1164⟩,⟨Z2084,(R Z7108 u98 98),Z2084,Z2084⟩,Z3152,Z4860⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5080,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1426 32),Z5716,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2402 48),(R Z7489 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3465⟩,⟨⟨Z522,Z5314,Z522,Z522⟩,⟨(R u32 Z1642 32),(R Z6561 u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2714 113),(R Z7558 u82 82),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3701⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5424,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1958,(R Z6916 u74 74),Z1958,Z1958⟩,⟨Z2999,(R Z7759 u98 98),Z2999,Z2999⟩,Z4750⟩,⟨⟨Z1199,Z5531,Z1199,Z1199⟩,⟨Z2192,(R (R (R Z7208 u74 74) u82 82) u105 105),Z2192,Z2192⟩,Z3206,Z4915⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5115,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1479,Z5796,Z1479,Z1479⟩,⟨(R u112 Z2434 112),(R (R Z7506 u82 82) u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3530⟩,⟨⟨(R Z616 u75 75),Z5334,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u50 Z1726 50),(R (R Z6754 u74 74) u98 98),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R Z2782 u114 114),(R Z7621 u116 116),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3760⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z5446,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z2014,Z6963,Z2014,Z2014⟩,⟨Z3037,(R (R Z7818 u105 105) u116 116),Z3037,Z3037⟩,Z4798⟩,⟨⟨(R u96 Z1236 96),Z5600,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2243 48),(R (R (R Z7241 u74 74) u89 89) u105 105),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3262,Z4954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4983,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1324,Z5633,Z1324,Z1324⟩,⟨Z2295,(R (R Z7307 u75 75) u82 82),Z2295,Z2295⟩,Z3339⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5156,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1549 96),(R Z6221 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2487 112),(R (R Z7527 u82 82) u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3616⟩,⟨⟨Z749,Z5367,Z749,Z749⟩,⟨Z1822,(R Z6801 u82 82),Z1822,Z1822⟩,⟨Z2833,(R (R Z7692 u89 89) u98 98),Z2833,Z2833⟩,Z3860⟩,⟨⟨Z1121,Z5473,Z1121,Z1121⟩,⟨(R u48 Z2048 48),(R Z7082 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3121,Z4831⟩⟩,⟨⟨⟨Z159,Z5014,Z159,Z159⟩,⟨Z1395,Z5672,Z1395,Z1395⟩,⟨(R u48 Z2361 48),(R (R Z7358 u75 75) u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3436⟩,⟨⟨Z404,Z5202,Z404,Z404⟩,⟨(R u96 Z1600 96),(R Z6409 u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2613 113),(R Z7543 u82 82),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3663⟩,⟨⟨(R u50 Z901 50),Z5396,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1899,(R Z6844 u98 98),Z1899,Z1899⟩,⟨(R (R Z2942 u89 89) u105 105),(R Z7744 u98 98),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩,Z3884⟩,⟨⟨Z1175,Z5502,Z1175,Z1175⟩,⟨Z2136,(R (R Z7131 u98 98) u116 116),Z2136,Z2136⟩,Z3156,Z4871⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5087,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1440 96),Z5724,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2406 48),(R Z7493 u82 82),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3501⟩,⟨⟨(R Z536 u9 9),Z5318,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1646 96),(R Z6717 u82 82),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2724 113),(R Z7563 u82 82),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3708⟩,⟨⟨Z992,Z5433,Z992,Z992⟩,⟨Z1970,(R Z6946 u82 82),Z1970,Z1970⟩,⟨Z3018,(R Z7763 u98 98),Z3018,Z3018⟩,Z4761⟩,⟨⟨(R u32 Z1206 32),Z5544,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2205,(R (R Z7212 u74 74) u82 82),Z2205,Z2205⟩,Z3211,Z4938⟩⟩,⟨⟨⟨Z300,Z5120,Z300,Z300⟩,⟨(R u77 Z1500 77),Z5810,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u48 Z2456 48),(R Z7510 u82 82),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3543⟩,⟨⟨(R u77 (R u73 Z651 73) 77),Z5342,(R u77 (R u73 Z651 73) 77),(R u77 (R u73 Z651 73) 77)⟩,⟨(R u50 Z1732 50),(R Z6761 u74 74),(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨Z2787,(R (R Z7645 u98 98) u105 105),Z2787,Z2787⟩,Z3764⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z5453,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z2021,Z6974,Z2021,Z2021⟩,Z3046,Z4802⟩,⟨⟨(R u96 Z1244 96),Z5607,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2253 48),(R (R (R Z7250 u74 74) u98 98) u105 105),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u112 (R u96 Z3300 96) 112),Z4959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4991,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1333,Z5646,Z1333,Z1333⟩,⟨(R Z2318 u13 13),(R (R (R Z7314 u75 75) u82 82) u116 116),(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3385⟩,⟨⟨Z354,Z5160,Z354,Z354⟩,⟨(R u96 Z1560 96),(R (R Z6357 u82 82) u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R Z7531 u82 82),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3620⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5375,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1843,(R Z6805 u82 82),Z1843,Z1843⟩,⟨Z2841,(R (R Z7696 u89 89) u98 98),Z2841,Z2841⟩,Z3864⟩,⟨⟨Z1130,Z5480,Z1130,Z1130⟩,⟨(R u112 Z2064 112),(R (R Z7088 u82 82) u105 105),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3133,Z4839⟩⟩,⟨⟨⟨Z184,Z5022,Z184,Z184⟩,⟨(R Z1411 u75 75),Z5679,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2376 112),(R (R Z7364 u75 75) u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3452⟩,⟨⟨Z473,Z5215,Z473,Z473⟩,⟨(R u96 Z1605 96),(R Z6535 u98 98),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2617 113),(R (R Z7549 u82 82) u105 105),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3670⟩,⟨⟨Z936,Z5403,Z936,Z936⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6873 u116 116),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2978,(R (R (R Z7748 u98 98) u105 105) u116 116),Z2978,Z2978⟩,Z4736⟩,⟨⟨Z1186,Z5512,Z1186,Z1186⟩,⟨Z2153,(R (R (R Z7182 u74 74) u75 75) u116 116),Z2153,Z2153⟩,Z3192,Z4888⟩⟩,⟨⟨⟨Z261,Z5092,Z261,Z261⟩,⟨(R u96 Z1450 96),Z5737,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2410 48),(R Z7498 u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3510⟩,⟨⟨Z568,Z5322,Z568,Z568⟩,⟨(R u96 Z1651 96),(R Z6725 u116 116),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u50 Z2746 50),(R Z7572 u116 116),(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z3733⟩,⟨⟨Z999,Z5437,Z999,Z999⟩,⟨Z1977,(R Z6950 u82 82),Z1977,Z1977⟩,⟨Z3028,(R Z7768 u98 98),Z3028,Z3028⟩,Z4785⟩,⟨⟨(R u32 Z1215 32),Z5587,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2212,(R (R Z7220 u74 74) u105 105),Z2212,Z2212⟩,Z3234,Z4942⟩⟩,⟨⟨⟨Z310,Z5127,Z310,Z310⟩,⟨(R u77 Z1512 77),(R Z5973 u82 82),(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u48 Z2462 48),(R (R Z7514 u82 82) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3560⟩,⟨⟨(R u77 Z660 77),Z5346,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1783,(R (R Z6768 u75 75) u89 89),Z1783,Z1783⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7649 u98 98),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3824⟩,⟨⟨(R Z1090 u81 81),Z5457,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z2026,(R (R Z6995 u98 98) u116 116),Z2026,Z2026⟩,Z3052,Z4807⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5611,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2260 48),(R (R Z7254 u74 74) u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3317,Z4966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4971,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1312,Z5620,Z1312,Z1312⟩,⟨(R u112 Z2275 112),(R (R (R Z7272 u74 74) u105 105) u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3325⟩,⟨⟨Z323,Z5138,Z323,Z323⟩,⟨(R u32 Z1522 32),(R Z6063 u98 98),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2471 48),(R (R Z7520 u82 82) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3575⟩,⟨⟨(R Z695 u13 13),Z5354,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6793 u82 82),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2820,(R Z7674 u116 116),Z2820,Z2820⟩,Z3831⟩,⟨⟨Z1101,Z5465,Z1101,Z1101⟩,⟨(R u48 Z2032 48),(R Z7000 u98 98),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3099 u116 116),Z4813⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4997,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1374,Z5658,Z1374,Z1374⟩,⟨(R u77 Z2341 77),(R (R Z7326 u75 75) u116 116),(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3412⟩,⟨⟨Z365,Z5173,Z365,Z365⟩,⟨(R u32 Z1576 32),(R Z6365 u82 82),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7536 u82 82),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3649⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5383,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1870 u98 98) u116 116),Z6815,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R Z2887 u116 116),(R Z7736 u98 98),(R Z2887 u116 116),(R Z2887 u116 116)⟩,Z3871⟩,⟨⟨Z1148,Z5488,Z1148,Z1148⟩,⟨(R u112 Z2073 112),(R Z7093 u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3139,Z4852⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5075,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1420 32),Z5697,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2389 112),(R (R Z7384 u75 75) u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3460⟩,⟨⟨(R Z483 u9 9),Z5249,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1636 32),(R (R Z6547 u98 98) u116 116),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 Z2708 113),(R (R Z7555 u82 82) u116 116),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3688⟩,⟨⟨Z967,Z5421,Z967,Z967⟩,⟨Z1948,(R (R Z6903 u74 74) u82 82),Z1948,Z1948⟩,⟨(R Z2996 u114 114),(R (R Z7756 u98 98) u116 116),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4742⟩,⟨⟨Z1195,Z5520,Z1195,Z1195⟩,⟨(R (R (R Z2184 u74 74) u98 98) u105 105),(R (R (R Z7205 u74 74) u82 82) u98 98),(R (R (R Z2184 u74 74) u98 98) u105 105),(R (R (R Z2184 u74 74) u98 98) u105 105)⟩,Z3203,Z4911⟩⟩,⟨⟨⟨Z288,Z5101,Z288,Z288⟩,⟨Z1466,Z5767,Z1466,Z1466⟩,⟨(R u112 Z2431 112),(R Z7503 u82 82),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3525⟩,⟨⟨Z611,Z5331,Z611,Z611⟩,⟨(R u96 Z1658 96),(R (R Z6750 u74 74) u82 82),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2774,(R Z7606 u116 116),Z2774,Z2774⟩,Z3756⟩,⟨⟨Z1023,Z5443,Z1023,Z1023⟩,⟨Z1998,(R Z6957 u82 82),Z1998,Z1998⟩,⟨Z3033,(R Z7803 u116 116),Z3033,Z3033⟩,Z4792⟩,⟨⟨(R u96 Z1229 96),Z5597,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2239 u75 75) u105 105),(R Z7233 u74 74),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,Z3259,Z4951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4980,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1317,Z5627,Z1317,Z1317⟩,⟨(R u112 Z2285 112),(R (R Z7281 u74 74) u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3333⟩,⟨⟨Z336,Z5143,Z336,Z336⟩,⟨(R u96 Z1546 96),(R (R Z6195 u74 74) u98 98),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2477 112),(R (R (R Z7524 u82 82) u98 98) u105 105),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3613⟩,⟨⟨Z724,Z5363,Z724,Z724⟩,⟨Z1818,(R Z6797 u82 82),Z1818,Z1818⟩,⟨Z2827,(R (R Z7689 u89 89) u98 98),Z2827,Z2827⟩,Z3857⟩,⟨⟨Z1107,Z5469,Z1107,Z1107⟩,⟨(R u48 Z2041 48),(R (R Z7054 u75 75) u82 82),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z3104 u116 116),Z4826⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5011,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1382,Z5666,Z1382,Z1382⟩,⟨(R u48 Z2350 48),(R (R Z7353 u75 75) u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3432⟩,⟨⟨Z379,Z5196,Z379,Z379⟩,⟨(R u32 Z1581 32),(R (R Z6380 u82 82) u116 116),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z7540 u82 82) u116 116),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3656⟩,⟨⟨(R u50 Z896 50),Z5390,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6836 u89 89),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2921 113),(R Z7740 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3881⟩,⟨⟨Z1167,Z5494,Z1167,Z1167⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7112 u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3153,Z4861⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5081,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u32 Z1430 32),Z5717,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2403 48),(R (R Z7490 u82 82) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3467⟩,⟨⟨Z531,Z5315,Z531,Z531⟩,⟨(R u96 Z1643 96),(R Z6603 u105 105),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2718 113),(R Z7559 u82 82),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3703⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5430,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1959,(R (R Z6918 u75 75) u82 82),Z1959,Z1959⟩,⟨Z3005,(R Z7760 u98 98),Z3005,Z3005⟩,Z4752⟩,⟨⟨Z1200,Z5537,Z1200,Z1200⟩,⟨Z2199,(R (R (R Z7209 u74 74) u82 82) u116 116),Z2199,Z2199⟩,Z3207,Z4920⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5117,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1484,Z5797,Z1484,Z1484⟩,⟨(R u112 Z2435 112),(R Z7507 u82 82),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3531⟩,⟨⟨(R u77 Z647 77),Z5335,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u50 Z1728 50),(R Z6755 u74 74),(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨(R Z2783 u114 114),(R (R Z7633 u89 89) u98 98),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3761⟩,⟨⟨Z1042,Z5447,Z1042,Z1042⟩,⟨Z2015,(R Z6965 u116 116),Z2015,Z2015⟩,⟨Z3038,(R (R Z7819 u105 105) u116 116),Z3038,Z3038⟩,Z4799⟩,⟨⟨(R u96 Z1238 96),Z5601,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2247 48),(R (R (R Z7242 u74 74) u89 89) u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u48 (R u32 Z3274 32) 48),Z4956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4984,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1325,Z5637,Z1325,Z1325⟩,⟨Z2300,(R (R (R Z7310 u75 75) u82 82) u98 98),Z2300,Z2300⟩,Z3357⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5157,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1556 96),(R Z6349 u82 82),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u113 Z2511 113),(R (R Z7528 u82 82) u98 98),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3617⟩,⟨⟨(R u77 Z764 77),Z5372,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1828,(R Z6802 u82 82),Z1828,Z1828⟩,⟨Z2835,(R (R Z7693 u89 89) u98 98),Z2835,Z2835⟩,Z3861⟩,⟨⟨Z1124,Z5474,Z1124,Z1124⟩,⟨(R u48 Z2050 48),(R Z7083 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3130 u53 53) u57 57),Z4832⟩⟩,⟨⟨⟨Z160,Z5015,Z160,Z160⟩,⟨Z1404,Z5673,Z1404,Z1404⟩,⟨(R u48 Z2363 48),(R (R Z7359 u75 75) u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3437⟩,⟨⟨Z405,Z5208,Z405,Z405⟩,⟨(R u96 Z1602 96),(R Z6425 u116 116),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2614 113),(R Z7544 u82 82),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3665⟩,⟨⟨(R u50 Z902 50),Z5397,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6851,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2946,(R Z7745 u98 98),Z2946,Z2946⟩,Z3885⟩,⟨⟨Z1178,Z5503,Z1178,Z1178⟩,⟨Z2144,(R Z7133 u98 98),Z2144,Z2144⟩,Z3157,Z4875⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5089,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u96 Z1444 96),Z5725,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2407 48),(R (R Z7494 u82 82) u105 105),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3503⟩,⟨⟨(R Z538 u9 9),Z5319,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1647 96),Z6718,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2725 113),(R Z7564 u82 82),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3710⟩,⟨⟨Z993,Z5434,Z993,Z993⟩,⟨(R Z1971 u98 98),(R Z6947 u82 82),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7765 u98 98),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4767⟩,⟨⟨(R u32 Z1209 32),Z5550,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2206,(R (R Z7213 u74 74) u82 82),Z2206,Z2206⟩,Z3222,Z4939⟩⟩,⟨⟨⟨Z307,Z5121,Z307,Z307⟩,⟨Z1501,Z5818,Z1501,Z1501⟩,⟨(R u48 Z2457 48),(R Z7511 u82 82),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3553⟩,⟨⟨(R u77 Z654 77),Z5343,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R Z1734 u33 33),(R (R Z6765 u75 75) u82 82),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2795,(R (R Z7646 u98 98) u116 116),Z2795,Z2795⟩,Z3820⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z5454,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z2022,(R (R Z6982 u89 89) u98 98),Z2022,Z2022⟩,Z3048,Z4803⟩,⟨⟨(R u96 Z1245 96),Z5608,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2254 48),(R (R (R Z7251 u74 74) u98 98) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u112 (R u96 Z3306 96) 112),Z4960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4992,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5653,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R Z2319 u13 13),(R (R Z7315 u75 75) u82 82),(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3394⟩,⟨⟨Z356,Z5164,Z356,Z356⟩,⟨(R u96 Z1561 96),(R (R Z6359 u82 82) u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u50 (R u49 Z2523 49) 50),(R (R Z7532 u82 82) u105 105),(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩,Z3632⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5376,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1844,(R Z6808 u98 98),Z1844,Z1844⟩,⟨Z2861,(R (R Z7716 u89 89) u105 105),Z2861,Z2861⟩,Z3866⟩,⟨⟨Z1131,Z5481,Z1131,Z1131⟩,⟨(R u112 Z2065 112),(R (R Z7089 u82 82) u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3134,Z4840⟩⟩,⟨⟨⟨Z185,Z5028,Z185,Z185⟩,⟨Z1413,Z5686,Z1413,Z1413⟩,⟨(R u112 Z2377 112),(R Z7365 u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3454⟩,⟨⟨Z474,Z5217,Z474,Z474⟩,⟨(R u96 Z1606 96),(R (R Z6541 u98 98) u105 105),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u50 Z2644 50),(R (R Z7550 u82 82) u105 105),(R u50 Z2644 50),(R u50 Z2644 50)⟩,Z3672⟩,⟨⟨Z941,Z5407,Z941,Z941⟩,⟨Z1924,Z6878,Z1924,Z1924⟩,⟨Z2984,(R (R Z7751 u98 98) u105 105),Z2984,Z2984⟩,Z4737⟩,⟨⟨Z1187,Z5513,Z1187,Z1187⟩,⟨Z2156,(R (R Z7183 u74 74) u75 75),Z2156,Z2156⟩,Z3193,Z4905⟩⟩,⟨⟨⟨Z262,Z5093,Z262,Z262⟩,⟨(R u96 Z1452 96),Z5738,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2411 48),(R Z7499 u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3519⟩,⟨⟨Z569,Z5326,Z569,Z569⟩,⟨(R u96 Z1652 96),(R Z6732 u75 75),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u50 Z2747 50),(R (R Z7590 u98 98) u105 105),(R u50 Z2747 50),(R u50 Z2747 50)⟩,Z3735⟩,⟨⟨Z1002,Z5438,Z1002,Z1002⟩,⟨Z1989,(R Z6951 u82 82),Z1989,Z1989⟩,⟨Z3029,(R Z7784 u116 116),Z3029,Z3029⟩,Z4786⟩,⟨⟨(R u32 Z1216 32),Z5588,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2214,(R (R Z7221 u74 74) u116 116),Z2214,Z2214⟩,Z3235,Z4943⟩⟩,⟨⟨⟨Z314,Z5128,Z314,Z314⟩,⟨(R Z1514 u89 89),Z5977,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u48 Z2463 48),(R (R (R Z7515 u82 82) u89 89) u105 105),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3561⟩,⟨⟨(R u77 (R u73 Z663 73) 77),Z5347,(R u77 (R u73 Z663 73) 77),(R u77 (R u73 Z663 73) 77)⟩,⟨(R (R Z1788 u33 33) u51 51),(R (R Z6769 u75 75) u98 98),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨Z2815,(R Z7650 u98 98),Z2815,Z2815⟩,Z3825⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5458,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z2027,(R Z6996 u98 98),Z2027,Z2027⟩,Z3073,Z4808⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5616,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2261 48),(R (R Z7255 u74 74) u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3319,Z4967⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20189 ok20189)
