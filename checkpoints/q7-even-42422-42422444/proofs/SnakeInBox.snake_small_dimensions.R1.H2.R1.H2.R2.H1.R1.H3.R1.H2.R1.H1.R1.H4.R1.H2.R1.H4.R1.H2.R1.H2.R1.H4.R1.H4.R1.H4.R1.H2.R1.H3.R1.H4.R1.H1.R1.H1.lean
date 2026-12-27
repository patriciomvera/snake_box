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
private def s33873 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 3539297) (lf 1062958370958917652) (lf 1155209)) (node (lf 8707709976289488486540) (lf 9371909845535072895004) (lf 1098989367538040900) (lf 8707709976289488486540)) (node (lf 59928551661581) (lf 9298122900026426048596) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 1157554860700041298) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 79724190736521) (lf 6346391609265000529936) (lf 909809593067536406) (lf 79724190736521)) (node (lf 134702859460787) (lf 9298140884738121613342) (lf 134702859460787) (lf 134702859460787)) (node (lf 1728595) (lf 1157522970298957838) (lf 1728595) (lf 1728595)) (node (lf 69827109511255) (lf 5534662810227242549260) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 6107160603) (lf 6862900447727854010392) (lf 129752707727386) (lf 6107160603)) (node (lf 138001394393267) (lf 7822230230848925761582) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711885013) (lf 1125988427595989014) (lf 16711885013) (lf 16711885013)) (node (lf 9445872513900345131196) (lf 6124994650483552600078) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 30239724216359) (lf 7822131141761518780444) (lf 11140628518) (lf 30239724216359)) (node (lf 1564861) (lf 7896161326730020814902) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 909820594022334506) (lf 6375989279) (lf 6375989279)) (node (lf 3162407) (lf 1071939182068416532) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13490266249) (lf 3252619) (lf 1071986461069115412) (lf 13490266249)) (node (lf 105015105904783) (lf 8043555122140730982430) (lf 1099009158747635780) (lf 105015105904783)) (node (lf 44535523139655) (lf 10805583892) (lf 44535523139655) (lf 44535523139655)) (node (lf 69826438094895) (lf 1157560360137310318) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 417819) (lf 9297915697060171284496) (lf 130851950936086) (lf 417819)) (node (lf 135802102669491) (lf 7822257249148155150376) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704738771155) (lf 1125988427059118094) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144050661371723990) (lf 945832893064839180) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 51129237069837) (lf 6420241640352802766872) (lf 7748398213060121411620) (lf 51129237069837)) (node (lf 9224227824150619963546) (lf 9371783754641110941742) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584816600607743361050) (lf 945844442769276954) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9445881521099734106302) (lf 7453178238191565750286) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10920724719606218129416) (lf 7527046286976412385308) (lf 801734196724121642) (lf 10920724719606218129416)) (node (lf 5167980613) (lf 9371873833230728282170) (lf 5167980613) (lf 5167980613)) (node (lf 1827037) (lf 1157533967831318578) (lf 1827037) (lf 1827037)) (node (lf 3424567) (lf 747687700647411732) (lf 3424567) (lf 3424567)))) (node (node (node (lf 112710479126669) (lf 3391869) (lf 9076491721079005593622) (lf 112710479126669)) (node (lf 3288719377) (lf 7822239229252087496734) (lf 137452510462026) (lf 3288719377)) (node (lf 113813078204559) (lf 88520081440780) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372026984762365821102) (lf 909801896485748744) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 3691241495) (lf 7600959357463881646096) (lf 6567788572444494970906) (lf 3691241495)) (node (lf 9076653869361651826838) (lf 9298122875837170237480) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038389123694614) (lf 111061479538708) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 69827377979483) (lf 8707601870102859120652) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 52231030431771) (lf 9371765728147973521432) (lf 1071946878650187812) (lf 52231030431771)) (node (lf 12685058221) (lf 9298113871936450363438) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675210) (lf 1157540563961659428) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3416479) (lf 765690006542303246) (lf 3416479) (lf 3416479))) (node (node (lf 163831125229611) (lf 8043591149838238384156) (lf 130853293113386) (lf 163831125229611)) (node (lf 1646665) (lf 8855365006862502707272) (lf 1646665) (lf 1646665)) (node (lf 1917158) (lf 141303082745924) (lf 1917158) (lf 1917158)) (node (lf 3293509) (lf 11140382740) (lf 3293509) (lf 3293509)))) (node (node (node (lf 113811198828687) (lf 6715299469142098378768) (lf 91269531746326) (lf 113811198828687)) (node (lf 16174686353) (lf 7896107270340352737310) (lf 16174686353) (lf 16174686353)) (node (lf 7583965261) (lf 1071945231396356108) (lf 7583965261) (lf 7583965261)) (node (lf 8389599349) (lf 9076536749378697986056) (lf 8389599349) (lf 8389599349))) (node (node (lf 84628054252200188107194376) (lf 9372080975723843518480) (lf 8781451904489196240922) (lf 84628054252200188107194376)) (node (lf 16711622837) (lf 9297996777246626889772) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061472918) (lf 765700457405693974) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135045110511911098) (lf 9003083041655174840332) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 1318945) (lf 8855392002071987912728) (lf 135250937036836) (lf 1318945)) (node (lf 8523341855) (lf 8855364995867386429492) (lf 8523341855) (lf 8523341855)) (node (lf 14832853149) (lf 1157536166049300518) (lf 14832853149) (lf 14832853149)) (node (lf 3490065) (lf 8781596013080202592270) (lf 3490065) (lf 3490065))) (node (node (lf 90673421238059478307602444) (lf 7600959364060951412764) (lf 129754318340146) (lf 90673421238059478307602444)) (node (lf 181425459003467) (lf 9372081008709192351820) (lf 181425459003467) (lf 181425459003467)) (node (lf 15906726091) (lf 1107994370789785670) (lf 15906726091) (lf 15906726091)) (node (lf 3391829) (lf 11945787412) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1122313) (lf 3285391) (lf 1062960569982205972) (lf 1122313)) (node (lf 61026049810471) (lf 9371927859933582409756) (lf 1071972167417741380) (lf 61026049810471)) (node (lf 130306960629963) (lf 8855419057754612645974) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104396091565) (lf 1157562557281550418) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 114908697059465) (lf 7526983229984559317008) (lf 1098960780235669526) (lf 114908697059465)) (node (lf 846777897163571364) (lf 9372080983420424912926) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 119861130461395) (lf 1157533965415399438) (lf 119861130461395) (lf 119861130461395)) (node (lf 1684412239320891446) (lf 7748272099076415275020) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 120409073885339) (lf 7895918115857467949080) (lf 6567788577942053109796) (lf 120409073885339)) (node (lf 105015911276699) (lf 7600878309163263246382) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711884953) (lf 747686059164614682) (lf 16711884953) (lf 16711884953)) (node (lf 69827243729007) (lf 7305586271203111387150) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 161631833538599) (lf 9371657643955939688476) (lf 108862791794726) (lf 161631833538599)) (node (lf 2105535) (lf 9298122883533751631926) (lf 2105535) (lf 2105535)) (node (lf 17114587355) (lf 17248370730) (lf 17114587355) (lf 17114587355)) (node (lf 3309863) (lf 738675003700232212) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110512261243017) (lf 3424633) (lf 1099009158747635732) (lf 110512261243017)) (node (lf 131404458746023) (lf 7379481342685233922078) (lf 1126034055449444420) (lf 131404458746023)) (node (lf 43435743043599) (lf 725157614459142152) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192058063) (lf 76974940848136) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1946361877) (lf 6862972500923845558288) (lf 9003074039953478221846) (lf 1946361877)) (node (lf 105015642841239) (lf 7822320299542938452008) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098999269854716114) (lf 141297579147284) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1144050110474928310) (lf 1098955282677137420) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 85837127663781805736280076) (lf 7379481339386699038744) (lf 801730898189238308) (lf 85837127663781805736280076)) (node (lf 4094124077) (lf 9371846805035894243374) (lf 4094124077) (lf 4094124077)) (node (lf 121510733373595) (lf 1157554856941944858) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105473) (lf 6567779558648170446862) (lf 2105473) (lf 2105473))) (node (node (lf 97318121824393) (lf 9371720694350722990108) (lf 891806189405896746) (lf 97318121824393)) (node (lf 179225630408775) (lf 9371909862027747311674) (lf 179225630408775) (lf 179225630408775)) (node (lf 1826977) (lf 1157554858552557618) (lf 1826977) (lf 1826977)) (node (lf 3473723) (lf 945846087204503572) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13758734477) (lf 3506557) (lf 6567779563046216957974) (lf 13758734477)) (node (lf 3288670225) (lf 7527109338470707314718) (lf 9003083080138081812562) (lf 3288670225)) (node (lf 122609439662223) (lf 738678858970333196) (lf 122609439662223) (lf 122609439662223)) (node (lf 111225898279995991998988336) (lf 1125974681820758024) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 118208171548823) (lf 8855337954478412857360) (lf 8707610884998695272474) (lf 118208171548823)) (node (lf 8120639543) (lf 9372062974519473537064) (lf 8120639543) (lf 8120639543)) (node (lf 119311441649815) (lf 2105364) (lf 119311441649815) (lf 119311441649815)) (node (lf 1702428837122097210) (lf 91268860657676) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 86441664369572614550765582) (lf 7600959361861928157208) (lf 7748524313849688014884) (lf 86441664369572614550765582)) (node (lf 16980091053) (lf 9298122879135705120814) (lf 16980091053) (lf 16980091053)) (node (lf 6241869909) (lf 1157555957124677668) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 8781451897892126474254) (lf 3547567) (lf 3547567))) (node (node (lf 102266259734699) (lf 9297978754052024352796) (lf 909824986230325298) (lf 102266259734699)) (node (lf 114912455614601) (lf 8855392028460266979400) (lf 114912455614601) (lf 114912455614601)) (node (lf 958533) (lf 137449758998596) (lf 958533) (lf 958533)) (node (lf 3260743) (lf 93463052107796) (lf 3260743) (lf 3260743)))) (node (node (node (lf 927837191354318991) (lf 7822104113566684741648) (lf 765694404588814358) (lf 927837191354318991)) (node (lf 102816619602099) (lf 7822347315643144585246) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965201) (lf 1157562552583929868) (lf 7583965201) (lf 7583965201)) (node (lf 66528305913909) (lf 91268592222216) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 972865490711134344) (lf 6862891440528599253016) (lf 945840589646626842) (lf 972865490711134344)) (node (lf 1531963) (lf 7896134299634698403884) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 891801246972297238) (lf 5973401673) (lf 5973401673)) (node (lf 68727732084797) (lf 693632409685622798) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 270353) (lf 9371909843336049639448) (lf 9224434976534976888868) (lf 270353)) (node (lf 17114325179) (lf 8043618185729653817398) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 17248337958) (lf 16980353229) (lf 16980353229)) (node (lf 3408153) (lf 8781713106670514438158) (lf 3408153) (lf 3408153))) (node (node (lf 103915460059301) (lf 9298059818845317169180) (lf 8781713126461723738162) (lf 103915460059301)) (node (lf 129207314784459) (lf 9150548944137946316878) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943787) (lf 945866983227408458) (lf 16040943787) (lf 16040943787)) (node (lf 3359063) (lf 1125997771565187092) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 40134926082057) (lf 3408241) (lf 1062964968028782612) (lf 40134926082057)) (node (lf 97318524510351) (lf 6346436652957855711262) (lf 15972810820) (lf 97318524510351)) (node (lf 130306960629901) (lf 9372026971011221946454) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135039063399415980) (lf 17248977012) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 7674638256168252833928) (lf 8043492064049366286352) (lf 8707754997987748134934) (lf 7674638256168252833928)) (node (lf 30239992635415) (lf 9297942731852075089960) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 1157540562485264398) (lf 1744981) (lf 1744981)) (node (lf 140204444672183) (lf 675616911396077580) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 981886983952629915) (lf 9371657641756916432920) (lf 91270471270436) (lf 981886983952629915)) (node (lf 138001528610971) (lf 9371765740242601426990) (lf 138001528610971) (lf 138001528610971)) (node (lf 52232909905947) (lf 801729254693158938) (lf 52232909905947) (lf 52232909905947)) (node (lf 115457138711704186097745982) (lf 8707538820807587446798) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 127005875364007) (lf 7600815248872875294748) (lf 8781559997477323096102) (lf 127005875364007)) (node (lf 2105533) (lf 9372080996614564446262) (lf 2105533) (lf 2105533)) (node (lf 14967038111) (lf 1157559256062263338) (lf 14967038111) (lf 14967038111)) (node (lf 3244331) (lf 84666958954516) (lf 3244331) (lf 3244331)))) (node (node (node (lf 42333143965709) (lf 3539321) (lf 6272586621870053474326) (lf 42333143965709)) (node (lf 8781505959783715651750) (lf 8855220868584682405918) (lf 130855172161606) (lf 8781505959783715651750)) (node (lf 114912858300615) (lf 738678858701897736) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507191861423) (lf 8707502788712033533960) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 46732801155093) (lf 7822203192758487072784) (lf 6567779565245240213530) (lf 46732801155093)) (node (lf 135801968418967) (lf 7822347321140702724136) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 141298384551956) (lf 1761367) (lf 1761367)) (node (lf 136905775554777) (lf 6272568601973985820684) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8117414157133615939724) (lf 8855220865286147522584) (lf 8781451909986754379812) (lf 8117414157133615939724)) (node (lf 8389107765) (lf 7896134300734210031662) (lf 8389107765) (lf 8389107765)) (node (lf 122610245066907) (lf 1157562553523453978) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056881) (lf 9076536752677232869390) (lf 1056881) (lf 1056881))) (node (node (lf 828759099802173576) (lf 7527055294175667142684) (lf 1071950177185071146) (lf 828759099802173576)) (node (lf 127007486189767) (lf 9371927876426256826426) (lf 127007486189767) (lf 127007486189767)) (node (lf 1810593) (lf 1157560356110778418) (lf 1810593) (lf 1810593)) (node (lf 3440961) (lf 1098968476816801812) (lf 3440961) (lf 3440961)))) (node (node (node (lf 25840603766799) (lf 3408255) (lf 90170020102166) (lf 25840603766799)) (node (lf 11879702697) (lf 8043618172535514284062) (lf 135255903092846) (lf 11879702697)) (node (lf 8191291231262545068174) (lf 88520081833996) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192107185) (lf 6125012661583527231496) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117658348617879) (lf 7896134284241535614992) (lf 6567806586843004485658) (lf 117658348617879)) (node (lf 8120639529) (lf 7600842279266732589100) (lf 8120639529) (lf 8120639529)) (node (lf 135804116164807) (lf 141303216979988) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067163835) (lf 93467883945996) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 122606218076303) (lf 8855337958876459368472) (lf 8707773020082839044132) (lf 122606218076303)) (node (lf 4228341807) (lf 9150666020136072118318) (lf 4228341807) (lf 4228341807)) (node (lf 6241820749) (lf 765703206922960934) (lf 6241820749) (lf 6241820749)) (node (lf 3293453) (lf 1098956382189158414) (lf 3293453) (lf 3293453))) (node (node (lf 128655344124075) (lf 7600896313666168111132) (lf 1107983372787417138) (lf 128655344124075)) (node (lf 114362699792520) (lf 9298239987019668127816) (lf 114362699792520) (lf 114362699792520)) (node (lf 16040911047) (lf 945864784204152902) (lf 16040911047) (lf 16040911047)) (node (lf 3195211) (lf 11408850964) (lf 3195211) (lf 3195211)))) (node (node (node (lf 26939175854093) (lf 6198808649475800924176) (lf 801723201607843862) (lf 26939175854093)) (node (lf 12483739827) (lf 9371873817837565493278) (lf 12483739827) (lf 12483739827)) (node (lf 14027448465) (lf 725164211931660302) (lf 14027448465) (lf 14027448465)) (node (lf 136905641074869) (lf 9127362568) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1269787) (lf 7822122132363240767512) (lf 1107970178647883802) (lf 1269787)) (node (lf 67624193450011) (lf 9371900847131911159852) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973385241) (lf 945844442500841494) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672658288700) (lf 78069889138702) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319057) (lf 6346391615862070296604) (lf 93469628776486) (lf 1319057)) (node (lf 12819226783) (lf 9371846809433940754486) (lf 12819226783) (lf 12819226783)) (node (lf 6376087639) (lf 1157560355305472038) (lf 6376087639) (lf 6376087639)) (node (lf 3375389) (lf 765694402843820052) (lf 3375389) (lf 3375389))) (node (node (lf 130303739125901) (lf 7896134290838605381660) (lf 1062958370958917700) (lf 130303739125901)) (node (lf 128656686547147) (lf 9150566958536455831630) (lf 128656686547147) (lf 128656686547147)) (node (lf 9224444023324234301610) (lf 1157554860163170378) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539291) (lf 557076) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 11342585993) (lf 3506545) (lf 15972810772) (lf 11342585993)) (node (lf 131403519221903) (lf 7895963155152276619294) (lf 1071986461069115460) (lf 131403519221903)) (node (lf 8707854109071898132620) (lf 9372081016405773746266) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 1157555961956515948) (lf 1957999) (lf 1957999))) (node (node (lf 679957) (lf 7379454313390888255504) (lf 8707809041183276679190) (lf 679957)) (node (lf 93696104730989123407855638) (lf 7896026211044618059816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972254741) (lf 1157555955648282638) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310323415) (lf 765688905285664780) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15944730714125) (lf 7895963151853741735960) (lf 9224119724561060380708) (lf 15944730714125)) (node (lf 138001260044443) (lf 8043618181331607306286) (lf 138001260044443) (lf 138001260044443)) (node (lf 50033349713947) (lf 891801247240732698) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578889919) (lf 9224047654872394416142) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 126456052383911) (lf 9297915703657241051164) (lf 130853024677926) (lf 126456052383911)) (node (lf 1450145) (lf 7896134307331279798330) (lf 1450145) (lf 1450145)) (node (lf 778329) (lf 1157562554597195818) (lf 778329) (lf 778329)) (node (lf 3195187) (lf 1071941381091704852) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1207006484530167821) (lf 3244411) (lf 84672461881366) (lf 1207006484530167821)) (node (lf 8781505959233624260750) (lf 8043591150937750011934) (lf 8707809069770579001418) (lf 8781505959233624260750)) (node (lf 114912858267791) (lf 9127075848) (lf 114912858267791) (lf 114912858267791)) (node (lf 131407143362735) (lf 738665108095533064) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 5838675991) (lf 7822239221555506102288) (lf 8781388854094412939290) (lf 5838675991)) (node (lf 7010591510958326464662) (lf 7896161319033439420456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232641372183) (lf 141299189956628) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445854497302812229816) (lf 6125012663782550487052) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 34636696870935) (lf 7600878297068635340824) (lf 909817289648930852) (lf 34636696870935)) (node (lf 12685107381) (lf 9298086850338686091310) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855819) (lf 90170758561828) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105585) (lf 7453232281387094294542) (lf 2105585) (lf 2105585))) (node (node (lf 1342104577880981547) (lf 8855220867485170778140) (lf 8707755008982864412714) (lf 1342104577880981547)) (node (lf 117661570236615) (lf 9372080998813587701818) (lf 117661570236615) (lf 117661570236615)) (node (lf 2105553) (lf 111061479538756) (lf 2105553) (lf 2105553)) (node (lf 3547567) (lf 801731996492808212) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1216014783430656015) (lf 5756068777307456864272) (lf 9224110709665224228886) (lf 1216014783430656015)) (node (lf 11879686289) (lf 9371783745845017919518) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092016033906830) (lf 1157540562351046668) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9445818464107209818288) (lf 9002704737087451774984) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1253401) (lf 9298113855443775946768) (lf 801725400631099418) (lf 1253401)) (node (lf 12416639129) (lf 7896026213243641315372) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571270) (lf 1157509776696098838) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 138004481663163) (lf 8781541968785162420236) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 8191075032088930599054) (lf 8855364980474223640600) (lf 8781596025174830497828) (lf 8191075032088930599054)) (node (lf 4228309023) (lf 9372080992216517935150) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 141298384797734) (lf 8389369885) (lf 8389369885)) (node (lf 3375377) (lf 111060204470286) (lf 3375377) (lf 3375377))) (node (node (lf 59926403964965) (lf 8855274910680699322396) (lf 8707755013380910923826) (lf 59926403964965)) (node (lf 1663051) (lf 9298086866831360507980) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 1157554859894734918) (lf 15503777959) (lf 15503777959)) (node (lf 3391821) (lf 97861098684436) (lf 3391821) (lf 3391821)))) (node (node (node (lf 44533509398537) (lf 7600761199080276983824) (lf 8781451902290172985366) (lf 44533509398537)) (node (lf 93091568025198314593222676) (lf 9298122870339612098590) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948553) (lf 1157516373229092878) (lf 16174948553) (lf 16174948553)) (node (lf 136355885252788) (lf 130851011411976) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 3959660571) (lf 9297861658262689251352) (lf 9002902905366661087258) (lf 3959660571)) (node (lf 67623924883483) (lf 9372026947921477763116) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564384969) (lf 1062938032812687382) (lf 14564384969) (lf 14564384969)) (node (lf 139105067180253) (lf 1071934784021889038) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12148088997) (lf 6862900449926877265948) (lf 7748434242956652068902) (lf 12148088997)) (node (lf 516145) (lf 8855364996966898057270) (lf 516145) (lf 516145)) (node (lf 6376054863) (lf 93469293445162) (lf 6376054863) (lf 6376054863)) (node (lf 3408159) (lf 909809593067159572) (lf 3408159) (lf 3408159))) (node (node (lf 130303739076749) (lf 8043735265026314502172) (lf 1126008766681628740) (lf 130303739076749)) (node (lf 51132458688581) (lf 9298239990318203011150) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930605) (lf 1107996569813041226) (lf 68727060930605) (lf 68727060930605)) (node (lf 3440993) (lf 135247849619476) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 1351817) (lf 3211631) (lf 1098987168514752532) (lf 1351817)) (node (lf 8707709976289488437388) (lf 8855419025868775440412) (lf 1107996566926999620) (lf 8707709976289488437388)) (node (lf 100344827939109294114947084) (lf 9371909876321398472788) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639725) (lf 1071972170840522834) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 97316511015053) (lf 6420178585559972954128) (lf 10066886678) (lf 97316511015053)) (node (lf 134702322573477) (lf 9371927861033094037534) (lf 134702322573477) (lf 134702322573477)) (node (lf 1522266157846528083) (lf 88520216051726) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69827109511223) (lf 6272532573176966791180) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 50031738740763) (lf 7379409281792660979736) (lf 134150754304026) (lf 50031738740763)) (node (lf 103916399583387) (lf 9150395804158429397038) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564368537) (lf 1157562553255018518) (lf 14564368537) (lf 14564368537)) (node (lf 9445872513900345000124) (lf 6272568603073497448462) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1324087980348211239) (lf 7895918118056491204636) (lf 1062940778772856870) (lf 1324087980348211239)) (node (lf 1564857) (lf 9371900852629469298742) (lf 1564857) (lf 1564857)) (node (lf 8523603999) (lf 945849391041364010) (lf 8523603999) (lf 8523603999)) (node (lf 3211559) (lf 1098960780235292692) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92919001391241) (lf 3277175) (lf 1099008059235991572) (lf 92919001391241)) (node (lf 131404458746027) (lf 9371720695450234617886) (lf 1108016358136594500) (lf 131404458746027)) (node (lf 44535523106831) (lf 137449759055994) (lf 44535523106831) (lf 44535523106831)) (node (lf 1648379043718479918) (lf 1157562559160598638) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 679963) (lf 6420241635954756255760) (lf 134150485868566) (lf 679963)) (node (lf 101717107859607) (lf 8043618178033072422952) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206611) (lf 1157562552718147598) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144050661371723958) (lf 9395404812) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 51131384569883) (lf 7895981166252251250712) (lf 93469494558756) (lf 51131384569883)) (node (lf 9224218816401005428890) (lf 7600959373956556062766) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 121510733439179) (lf 1157540563290570778) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445881521099733975230) (lf 84671925010446) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 97318121824421) (lf 7895981168451274506268) (lf 97867943788586) (lf 97318121824421)) (node (lf 5704884293) (lf 8043735281518988918842) (lf 5704884293) (lf 5704884293)) (node (lf 1827033) (lf 1157540564901183538) (lf 1827033) (lf 1827033)) (node (lf 3522871) (lf 801730896981164052) (lf 3522871) (lf 3522871)))) (node (node (node (lf 112711552868493) (lf 3416479) (lf 9224065673668950442006) (lf 112711552868493)) (node (lf 7583703087) (lf 8043600158137004769310) (lf 129756465823826) (lf 7583703087)) (node (lf 131406606491851) (lf 141296639574028) (lf 131406606491851) (lf 131406606491851)) (node (lf 9372026984762097385646) (lf 945830694041583624) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5838725143) (lf 7822320286348798918672) (lf 747682205102555162) (lf 5838725143)) (node (lf 9076653868811560468630) (lf 9371909852132142661672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748167) (lf 115459526115348) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827377979451) (lf 6272640659568023879692) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 34636696838159) (lf 7379535382582227583000) (lf 1098968476817063972) (lf 34636696838159)) (node (lf 12685058205) (lf 9371900848231422787630) (lf 12685058205) (lf 12685058205)) (node (lf 8191345281055680184474) (lf 11007172644) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3449251) (lf 93468018163726) (lf 3449251) (lf 3449251))) (node (node (lf 102816082665643) (lf 6863008536317934354460) (lf 134151828045866) (lf 102816082665643)) (node (lf 44535120453701) (lf 9298086864632337252424) (lf 44535120453701) (lf 44535120453701)) (node (lf 958573) (lf 141303216980036) (lf 958573) (lf 958573)) (node (lf 3162439) (lf 1062940778772611092) (lf 3162439) (lf 3162439)))) (node (node (node (lf 95668115996815) (lf 7379382255796850196496) (lf 8707610882799672016918) (lf 95668115996815)) (node (lf 8855234388183685070992) (lf 8855337962174994251806) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436448785) (lf 1157555955514064908) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867093) (lf 9224110701968642834440) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 101715094462601) (lf 5829873772398985314328) (lf 9076599809669085937690) (lf 101715094462601)) (node (lf 12416524441) (lf 9371783753541599313964) (lf 12416524441) (lf 12416524441)) (node (lf 9076798001593970114710) (lf 801729254424723478) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144052309766652090) (lf 9076897039547911536652) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 270367) (lf 9371900836136794882072) (lf 137449960325156) (lf 270367)) (node (lf 12819325111) (lf 9372026952319524274228) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 945847192018108454) (lf 14832804045) (lf 14832804045)) (node (lf 3522833) (lf 129751902421006) (lf 3522833) (lf 3522833))) (node (node (lf 97318390292645) (lf 7822320292945868685340) (lf 130853829984306) (lf 97318390292645)) (node (lf 181425459019851) (lf 7896161339924160348238) (lf 181425459019851) (lf 181425459019851)) (node (lf 15906726059) (lf 1157560357452955718) (lf 15906726059) (lf 15906726059)) (node (lf 3424597) (lf 1062947375842476052) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 22541666230281) (lf 3309935) (lf 1071967769371164692) (lf 22541666230281)) (node (lf 61026049810447) (lf 9372026939125384740892) (lf 1098993765584617540) (lf 61026049810447)) (node (lf 121509793849485) (lf 9150566962934502342742) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057627309) (lf 17248911468) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7674566190327676371080) (lf 7600770206279531741200) (lf 1107967979624628246) (lf 7674566190327676371080)) (node (lf 9002857885867424759972) (lf 8043555127638289121320) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14363033811) (lf 909815644944941070) (lf 14363033811) (lf 14363033811)) (node (lf 1684415537855774774) (lf 8707502790911056789516) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 120409073901723) (lf 8043492068447412797464) (lf 747687702660694052) (lf 120409073901723)) (node (lf 138001528610995) (lf 7822239238048180518958) (lf 138001528610995) (lf 138001528610995)) (node (lf 9150562459341049888920) (lf 1157516374034399258) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 69827243663455) (lf 7453160223793056235534) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 100617059377319) (lf 6346436651858344083484) (lf 8707755006783841157158) (lf 100617059377319)) (node (lf 1548473) (lf 9371909859828724056118) (lf 1548473) (lf 1548473)) (node (lf 14967070879) (lf 1157554858015686698) (lf 14967070879) (lf 14967070879)) (node (lf 3326247) (lf 747682203089190932) (lf 3326247) (lf 3326247)))) (node (node (node (lf 900812294652559497) (lf 3449251) (lf 1108016358136594452) (lf 900812294652559497)) (node (lf 131403384938639) (lf 7600842271570151194654) (lf 111063962566726) (lf 131403384938639)) (node (lf 61028197556239) (lf 88519813005320) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192058031) (lf 639585915219591176) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3557007381) (lf 7379481334988652527632) (lf 9003083047152732979222) (lf 3557007381)) (node (lf 135802505322675) (lf 7896107275837910876200) (lf 135802505322675) (lf 135802505322675)) (node (lf 134154915848402) (lf 90170758299668) (lf 134154915848402) (lf 134154915848402)) (node (lf 113643749955258445950812216) (lf 1107962482066096140) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127663781805736230924) (lf 7600842268271616311320) (lf 7305712384087305895972) (lf 85837127663781805736230924)) (node (lf 4094124061) (lf 9298077843139431333934) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139035) (lf 1157555956453589018) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056895) (lf 738668408778031118) (lf 1056895) (lf 1056895))) (node (node (lf 101716168335497) (lf 6715398554930970476572) (lf 909820588183814186) (lf 101716168335497)) (node (lf 179226167279687) (lf 8855419042361449857082) (lf 179226167279687) (lf 179226167279687)) (node (lf 1810649) (lf 1071954576506994738) (lf 1810649) (lf 1810649)) (node (lf 3350935) (lf 11006148628) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112711552966797) (lf 3539325) (lf 738672806824542230) (lf 112711552966797)) (node (lf 7583703081) (lf 7600896314765679738910) (lf 130857722298476) (lf 7583703081)) (node (lf 131405532684431) (lf 1157515273583230988) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380161132323012656) (lf 5682272789415183171592) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 118209782161559) (lf 9298059812248247402512) (lf 8781397861293667696666) (lf 118209782161559)) (node (lf 3825639449) (lf 9372080988917983051816) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415255) (lf 129753177489428) (lf 135804250415255) (lf 135804250415255)) (node (lf 1702429936633724986) (lf 8707610877302113878028) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 87421577519247) (lf 7822320290746845429784) (lf 108862657576996) (lf 87421577519247)) (node (lf 16980091037) (lf 9371909855430677545006) (lf 16980091037) (lf 16980091037)) (node (lf 6241869901) (lf 1157559255659610148) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 9530015758) (lf 3383707) (lf 3383707))) (node (node (lf 1053944579064430763) (lf 9371765730346996776988) (lf 945853783786160178) (lf 1053944579064430763)) (node (lf 119310502125705) (lf 9298113886230101524552) (lf 119310502125705) (lf 119310502125705)) (node (lf 958501) (lf 141304022384708) (lf 958501) (lf 958501)) (node (lf 3293511) (lf 891806189405683732) (lf 3293511) (lf 3293511)))) (node (node (node (lf 113261375897743) (lf 7895891089861657165840) (lf 7748398205363540017174) (lf 113261375897743)) (node (lf 102266796671155) (lf 7896134291938117009438) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027448525) (lf 88520215658510) (lf 14027448525) (lf 14027448525)) (node (lf 68727329169461) (lf 8781397851398063046664) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 972878685320454294) (lf 7379400274593406222360) (lf 10335322138) (lf 972878685320454294)) (node (lf 33539064487963) (lf 8855364991469339918380) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901719) (lf 1157533965952270358) (lf 8120901719) (lf 8120901719)) (node (lf 68727732019261) (lf 738668406630416398) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1319071) (lf 9298239960631389061144) (lf 9224480012531250675748) (lf 1319071)) (node (lf 12819292335) (lf 9297996782744185028662) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 1157554857747251238) (lf 14832738461) (lf 14832738461)) (node (lf 3424537) (lf 9003083042754686468110) (lf 3424537) (lf 3424537))) (node (node (lf 95119232770189) (lf 7600977378459460927516) (lf 9003083062545895768114) (lf 95119232770189)) (node (lf 129207314800843) (lf 9298122896727891165262) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 1157540566511796298) (lf 16846250187) (lf 16846250187)) (node (lf 3424599) (lf 108856349327380) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1188989886728896521) (lf 3441009) (lf 1071972167417741332) (lf 1188989886728896521)) (node (lf 131403519221931) (lf 6715371534432717832222) (lf 16375513156) (lf 131403519221931)) (node (lf 1062970472298815690) (lf 9372081014206750490710) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1080994218401956012) (lf 17248993398) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 188437) (lf 6346436645261274316816) (lf 7748542320551616135190) (lf 188437)) (node (lf 65424633258023) (lf 9371729708147047514152) (lf 65424633258023) (lf 65424633258023)) (node (lf 48933972369429) (lf 17248141326) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905775440087) (lf 693631310173995020) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 119859250954395) (lf 6420223625954293252120) (lf 8707610890496253411364) (lf 119859250954395)) (node (lf 102816351084699) (lf 7527109347266800336942) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909840411) (lf 1157522971104264218) (lf 52232909840411) (lf 52232909840411)) (node (lf 115457138711701987074490430) (lf 8781325797102559870990) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 100067236446375) (lf 7822176177757792567324) (lf 115459861659686) (lf 100067236446375)) (node (lf 1515697) (lf 8855337977568157040698) (lf 1515697) (lf 1515697)) (node (lf 17114587343) (lf 1107978977626996778) (lf 17114587343) (lf 17114587343)) (node (lf 3309867) (lf 945840589646282772) (lf 3309867) (lf 3309867)))) (node (node (node (lf 42334217707533) (lf 3187075) (lf 6567734527049943171094) (lf 42334217707533)) (node (lf 8781442908838841073806) (lf 9371729702649489375262) (lf 134153707094086) (lf 8781442908838841073806)) (node (lf 131405666967755) (lf 765700456466169864) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773485263) (lf 9002650693891923230728) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46732801187861) (lf 8043564121643404345360) (lf 738675005847797786) (lf 46732801187861)) (node (lf 105015642742935) (lf 8855364989270316662824) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426781003847) (lf 93469293232148) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554745) (lf 6567716507153875517452) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 990895282853224588) (lf 9371729699350954491928) (lf 9076599815166644076580) (lf 990895282853224588)) (node (lf 4094009373) (lf 8043708253324154880046) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356811) (lf 747687708901818404) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105599) (lf 9224110705267177717774) (lf 2105599) (lf 2105599))) (node (node (lf 828759099802157192) (lf 7600842270470639566876) (lf 1107978974740906026) (lf 828759099802157192)) (node (lf 127008023060679) (lf 9298239979323086733370) (lf 127008023060679) (lf 127008023060679)) (node (lf 1777873) (lf 1157562555134066738) (lf 1777873) (lf 1777873)) (node (lf 3473729) (lf 1107975676205760532) (lf 3473729) (lf 3473729)))) (node (node (node (lf 43432789811215) (lf 3441023) (lf 8707601875600417259542) (lf 43432789811215)) (node (lf 11879702673) (lf 8855274911780210950174) (lf 135256305746036) (lf 11879702673)) (node (lf 8781587041621250719886) (lf 141296639967244) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507191877809) (lf 693629113969360904) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 963870386419859607) (lf 8043708236831480463376) (lf 765696603612069914) (lf 963870386419859607)) (node (lf 8120639513) (lf 7822203208151649861676) (lf 8120639513) (lf 8120639513)) (node (lf 118211661586583) (lf 141303619682324) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067032763) (lf 97865930522636) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 105014031999119) (lf 9298059816646293913624) (lf 8781559996377811468324) (lf 105014031999119)) (node (lf 4228341791) (lf 9298239972726016966702) (lf 4228341791) (lf 4228341791)) (node (lf 8389369941) (lf 1157518573862993958) (lf 8389369941) (lf 8389369941)) (node (lf 3211535) (lf 108861181181966) (lf 3211535) (lf 3211535))) (node (node (lf 1417261) (lf 7822257242551085383708) (lf 1125997771565334578) (lf 1417261)) (node (lf 118760746303624) (lf 9372026963314640552008) (lf 118760746303624) (lf 118760746303624)) (node (lf 16040911015) (lf 1157540566243360838) (lf 16040911015) (lf 16040911015)) (node (lf 3244363) (lf 1062942977795899412) (lf 3244363) (lf 3244363)))) (node (node (node (lf 26939175854089) (lf 6420169578360718196752) (lf 7748434234160559046678) (lf 26939175854089)) (node (lf 1482805) (lf 7896161313535881281566) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 1157509776159227918) (lf 14027432137) (lf 14027432137)) (node (lf 139104664330421) (lf 1107960283043233800) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 2080612379) (lf 7895909108658213191704) (lf 1125984577425801242) (lf 2080612379)) (node (lf 32439015923739) (lf 8043744281021662281772) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901705) (lf 1157540563022135318) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672121417788) (lf 909805195020632078) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1351717) (lf 6420178592157042720796) (lf 8707628905994274553894) (lf 1351717)) (node (lf 17114325167) (lf 9371864823832450269238) (lf 17114325167) (lf 17114325167)) (node (lf 6376087631) (lf 1125991177113255974) (lf 6376087631) (lf 6376087631)) (node (lf 3391773) (lf 801723200399654932) (lf 3391773) (lf 3391773))) (node (node (lf 130304007577765) (lf 9298086840443081441308) (lf 1071965570347876420) (lf 130304007577765)) (node (lf 128657491853515) (lf 9298140911126400680014) (lf 128657491853515) (lf 128657491853515)) (node (lf 1941613) (lf 1071967772794011722) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 129749620391956) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 13490069641) (lf 3539313) (lf 16375513108) (lf 13490069641)) (node (lf 105015105904807) (lf 9297915704756752678942) (lf 1099008059235991620) (lf 105015105904807)) (node (lf 1062970472097464460) (lf 9372063014101892137072) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826572574799) (lf 1157560360003092588) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 221207) (lf 7600815242275805528080) (lf 8781596017478249103382) (lf 221207)) (node (lf 93696104730989123407757334) (lf 9297978760649094119464) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51132995510293) (lf 1157559254183215118) (lf 51132995510293) (lf 51132995510293)) (node (lf 140204310323383) (lf 76970377510924) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 33537051025429) (lf 8855193843688383250456) (lf 6567806592340562624548) (lf 33537051025429)) (node (lf 7010609527555859234970) (lf 8855274920576303972398) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 67626072694811) (lf 1157533966220705818) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578824415) (lf 6051225688587089690638) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 126456052433063) (lf 9371702679952213475356) (lf 134151559610406) (lf 126456052433063)) (node (lf 2105521) (lf 8043708259921224646714) (lf 2105521) (lf 2105521)) (node (lf 778321) (lf 97867339956274) (lf 778321) (lf 778321)) (node (lf 3391797) (lf 1098962979258581012) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10537279629) (lf 3309947) (lf 8707556839604143472662) (lf 10537279629)) (node (lf 1450033) (lf 6863008537417445982238) (lf 129755928952906) (lf 1450033)) (node (lf 131405666967695) (lf 10805641224) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372026984762366017742) (lf 747672307484491784) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 30238650343447) (lf 9371765723749927010320) (lf 9076536759274302636058) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 9298113868637915480104) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 10805084180) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153058410315055288) (lf 7748326142271943819276) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 52228882915351) (lf 7822239225953552613400) (lf 945846087204765732) (lf 52228882915351)) (node (lf 12685107373) (lf 9371873826633658515502) (lf 12685107373) (lf 12685107373)) (node (lf 120410684874907) (lf 891802896977936420) (lf 120410684874907) (lf 120410684874907)) (node (lf 3219847) (lf 7748380186566983991310) (lf 3219847) (lf 3219847))) (node (node (lf 1342104577880981547) (lf 9297942725255005323292) (lf 111062083518506) (lf 1342104577880981547)) (node (lf 126457663258823) (lf 7600977402648716738632) (lf 126457663258823) (lf 126457663258823)) (node (lf 1712289) (lf 141300800766020) (lf 1712289) (lf 1712289)) (node (lf 3178821) (lf 91264028819476) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1216014783430770703) (lf 5829855753602429288464) (lf 6567788570245471715350) (lf 1216014783430770703)) (node (lf 16174686381) (lf 7527172388865490616350) (lf 16174686381) (lf 16174686381)) (node (lf 5436465225) (lf 10805673996) (lf 5436465225) (lf 5436465225)) (node (lf 1153054011731607728) (lf 6125057697579801018376) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 13745439023113) (lf 9371900831738748370960) (lf 7305712378589747757082) (lf 13745439023113)) (node (lf 16711622839) (lf 9371765739143089799212) (lf 16711622839) (lf 16711622839)) (node (lf 8191327264458147414166) (lf 738678859641421846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144052860663447770) (lf 9076689873965052117004) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 8191210140627843104918) (lf 9298086838244058185752) (lf 129753378816036) (lf 8191210140627843104918)) (node (lf 8523341879) (lf 9371765743541136310324) (lf 8523341879) (lf 8523341879)) (node (lf 14832853205) (lf 891803996489564198) (lf 14832853205) (lf 14832853205)) (node (lf 3408145) (lf 8707773007988211138574) (lf 3408145) (lf 3408145))) (node (node (lf 59926403964941) (lf 9150422815860589019164) (lf 111062620389426) (lf 59926403964941)) (node (lf 50033081294923) (lf 9371873843126332932172) (lf 50033081294923) (lf 50033081294923)) (node (lf 1108016365720617126) (lf 1071965573770756166) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359055) (lf 891810587452260372) (lf 3359055) (lf 3359055)))) (node (node (node (lf 82209907429036952849072140) (lf 7822122127965194256400) (lf 9076599807470062682134) (lf 82209907429036952849072140)) (node (lf 101716973740197) (lf 9371909846634584522782) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027399313) (lf 765700456868823054) (lf 14027399313) (lf 14027399313)) (node (lf 138554908508340) (lf 134149546344456) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 6107144219) (lf 9371648634557661675544) (lf 111061009776666) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 9372080991117006307372) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885015) (lf 1157555956185153558) (lf 16711885015) (lf 16711885015)) (node (lf 139105067180221) (lf 1125977980355641358) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12148121765) (lf 7379409283991684235292) (lf 97867675353126) (lf 12148121765)) (node (lf 1056831) (lf 9150512902146787754038) (lf 1056831) (lf 1056831)) (node (lf 8523604055) (lf 141298653233194) (lf 8523604055) (lf 8523604055)) (node (lf 3440927) (lf 945838390622994452) (lf 3440927) (lf 3440927))) (node (node (lf 130304812884109) (lf 9371900838335818137628) (lf 945866977925742660) (lf 130304812884109)) (node (lf 59928551710789) (lf 9372026966613175435342) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 1157560357721391178) (lf 62129722466349) (lf 62129722466349)) (node (lf 3473761) (lf 137447141310484) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 1351821) (lf 3244399) (lf 945866977925742612) (lf 1351821)) (node (lf 1433647) (lf 9150566931048665137180) (lf 14093533252) (lf 1433647)) (node (lf 130306155323595) (lf 9372026969911710318676) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307900154029) (lf 1157555960211685458) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114908697059469) (lf 6862900443329807499280) (lf 1062931982679834646) (lf 114908697059469)) (node (lf 134702591025317) (lf 9298239963929923944478) (lf 134702591025317) (lf 134702591025317)) (node (lf 120410953392339) (lf 141296774184974) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440148023) (lf 7305550241306580729868) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 6107389979) (lf 7600770210677578252312) (lf 135250265948186) (lf 6107389979)) (node (lf 138001394393243) (lf 9371756733043346669614) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885001) (lf 738678859909857306) (lf 16711885001) (lf 16711885001)) (node (lf 9445872513899808129212) (lf 6567716508253387145230) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 161631296618535) (lf 8043492070646436053020) (lf 1071947978161815590) (lf 161631296618535)) (node (lf 1564849) (lf 8043744286519220420662) (lf 1564849) (lf 1564849)) (node (lf 14967070935) (lf 1157540564364312618) (lf 14967070935) (lf 14967070935)) (node (lf 3227943) (lf 1107967979624251412) (lf 3227943) (lf 3227943)))) (node (node (node (lf 110511187435657) (lf 3309943) (lf 1108015258624950292) (lf 110511187435657)) (node (lf 131403384971407) (lf 6715398556030482104350) (lf 1126030756914511940) (lf 131403384971407)) (node (lf 52232104534087) (lf 725156514947497992) (lf 52232104534087) (lf 52232104534087)) (node (lf 1648386740299874350) (lf 1157562559697469558) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 679987) (lf 7600833256674315042832) (lf 135249997512726) (lf 679987)) (node (lf 135802102669479) (lf 9371783751342576058408) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269854716114) (lf 88520752545812) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1144050661371592886) (lf 1062926485121302540) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 51129237020685) (lf 6641611576436974796824) (lf 9076563786369625047076) (lf 51129237020685)) (node (lf 9224227823600260169882) (lf 7822320302841473335342) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003542139091) (lf 10805788698) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445881521099197104318) (lf 8781343811501069385742) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 101716168335525) (lf 8043555121041219354652) (lf 8707664936990316838954) (lf 101716168335525)) (node (lf 1459212463857270853) (lf 8043744288718243676218) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827025) (lf 11946696754) (lf 1827025) (lf 1827025)) (node (lf 3359035) (lf 90164517175316) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11611119757) (lf 3441021) (lf 6125057705276382412822) (lf 11611119757)) (node (lf 3288702993) (lf 9297978755151535980574) (lf 130855977467986) (lf 3288702993)) (node (lf 122609439694991) (lf 1157507577001721868) (lf 122609439694991) (lf 122609439694991)) (node (lf 9372022478413690945710) (lf 9126969352) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 47832447049751) (lf 7896107262643771342864) (lf 7748380193164053757978) (lf 47832447049751)) (node (lf 3825655849) (lf 9298239969427482083368) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415315) (lf 141301337702420) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727731871803) (lf 6567788564747913576460) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 86440483642843358226989070) (lf 8043618169236979400728) (lf 1107975676206022692) (lf 86440483642843358226989070)) (node (lf 16980091061) (lf 8855401021365870575662) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029675162) (lf 17248321572) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3482023) (lf 97866064740366) (lf 3482023) (lf 3482023))) (node (node (lf 129205167038635) (lf 7896026204447548293148) (lf 9076861027243566923818) (lf 129205167038635)) (node (lf 40136939708425) (lf 9371873840927309676616) (lf 40136939708425) (lf 40136939708425)) (node (lf 892997) (lf 134151224066116) (lf 892997) (lf 892997)) (node (lf 3211591) (lf 1071947978161569812) (lf 3211591) (lf 3211591)))) (node (node (node (lf 113260302041231) (lf 7526956208386795044880) (lf 8781397859094644441110) (lf 113260302041231)) (node (lf 1466419) (lf 7600977379558972555294) (lf 1466419) (lf 1466419)) (node (lf 7583965257) (lf 1157559254048997388) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867061) (lf 6272640657369000624136) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 119307280507017) (lf 6420169582758764707864) (lf 9224173762259030786074) (lf 119307280507017)) (node (lf 16711622825) (lf 7600977387255553949740) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 1157522970835828758) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 9224470992137856385036) (lf 2072701) (lf 2072701))) (node (node (lf 270365) (lf 8855401009271242670104) (lf 9003074047650059616292) (lf 270365)) (node (lf 12819325103) (lf 9372080995515052818484) (lf 12819325103) (lf 12819325103)) (node (lf 16980353237) (lf 1157540564095877158) (lf 16980353237) (lf 16980353237)) (node (lf 3391763) (lf 130851414065166) (lf 3391763) (lf 3391763))) (node (node (lf 97318390292621) (lf 7896107269240841109532) (lf 134152364916786) (lf 97318390292621)) (node (lf 120410416455883) (lf 8043744299713359953998) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846282987) (lf 1126008769299300422) (lf 16846282987) (lf 16846282987)) (node (lf 3490133) (lf 1071954575231434772) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 40133852274697) (lf 3342703) (lf 1098989367538040852) (lf 40133852274697)) (node (lf 61026049777679) (lf 9372062967922403770396) (lf 1126015363751493700) (lf 61026049777679)) (node (lf 130305886871693) (lf 9298140915524447191126) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 17248927854) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7674638256168252850316) (lf 7822131135164449013776) (lf 1125982378402545686) (lf 7674638256168252850316)) (node (lf 1098981675520925860) (lf 7379481348182792060968) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14631469267) (lf 1157536164438687758) (lf 14631469267) (lf 14631469267)) (node (lf 140204444672231) (lf 8781289767206029213708) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 102265185861787) (lf 8855148807692109463576) (lf 7305658340891777351716) (lf 102265185861787)) (node (lf 105015911211163) (lf 7896026214343152943150) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 765700457674129434) (lf 1794139) (lf 1794139)) (node (lf 69827243663423) (lf 7748308128972945932302) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 127005338443943) (lf 6420223628153316507676) (lf 8781541983078813581350) (lf 127005338443943)) (node (lf 1548465) (lf 9372026953419035902006) (lf 1548465) (lf 1548465)) (node (lf 14967038159) (lf 1071950180607967274) (lf 14967038159) (lf 14967038159)) (node (lf 3457321) (lf 765696601867108372) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1155085) (lf 3473785) (lf 1126030756914511892) (lf 1155085)) (node (lf 131404458745999) (lf 7822203200455068467230) (lf 115462009143366) (lf 131404458745999)) (node (lf 61028197523471) (lf 725164211529007112) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735759) (lf 6051171642093026263048) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 29139004497941) (lf 7527055287578597376016) (lf 9076897045045469675542) (lf 29139004497941)) (node (lf 100617327796375) (lf 8855337967672552390696) (lf 100617327796375) (lf 100617327796375)) (node (lf 134155184283858) (lf 141298250317844) (lf 134155184283858) (lf 134155184283858)) (node (lf 13872528070710259286072) (lf 1125976880844013580) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 121506572230797) (lf 7822203197156533583896) (lf 97867541135396) (lf 121506572230797)) (node (lf 8389107771) (lf 9371864819434403758126) (lf 8389107771) (lf 8389107771)) (node (lf 122610245066955) (lf 1157559254988521498) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056893) (lf 90169483231246) (lf 1056893) (lf 1056893))) (node (node (lf 6789194545579406164104) (lf 6862972507520915324956) (lf 11409063978) (lf 6789194545579406164104)) (node (lf 179226167328839) (lf 9150566947541339553850) (lf 179226167328839) (lf 179226167328839)) (node (lf 1810641) (lf 1157555958064201778) (lf 1810641) (lf 1810641)) (node (lf 3375425) (lf 1062939679260966932) (lf 3375425) (lf 3375425)))) (node (node (node (lf 918828892453732493) (lf 3359103) (lf 7305649325995941199894) (lf 918828892453732493)) (node (lf 7583703057) (lf 7822257243650597011486) (lf 134156257230956) (lf 7583703057)) (node (lf 131406606491791) (lf 747686058225090572) (lf 131406606491791) (lf 131406606491791)) (node (lf 13577380161132188794928) (lf 82472499068936) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 118209782210711) (lf 7600977371862391160848) (lf 9076545766473557393434) (lf 118209782210711)) (node (lf 8120639541) (lf 6862972516317008347180) (lf 8120639541) (lf 8120639541)) (node (lf 122609976631495) (lf 141303082745876) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204713140459) (lf 8781397853597086302220) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 105014032031895) (lf 7896107267041817853976) (lf 8781541981979301953572) (lf 105014032031895)) (node (lf 1564735) (lf 9298140893534214635566) (lf 1564735) (lf 1564735)) (node (lf 8389369947) (lf 1125990077601628196) (lf 8389369947) (lf 8389369947)) (node (lf 3178761) (lf 1062927584633323534) (lf 3178761) (lf 3178761))) (node (node (lf 128654538801323) (lf 7379535384781250838556) (lf 11945934898) (lf 128654538801323)) (node (lf 118761216090310) (lf 8855401035659521736776) (lf 118761216090310) (lf 118761216090310)) (node (lf 565285) (lf 909835987185123398) (lf 565285) (lf 565285)) (node (lf 3342663) (lf 909820588183601172) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1187857) (lf 9297843639466133225488) (lf 93468555034646) (lf 1187857)) (node (lf 12215287987) (lf 8043708244528061857822) (lf 12215287987) (lf 12215287987)) (node (lf 14027448521) (lf 725162012908371982) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028053) (lf 93467615510536) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7969822190145161576584) (lf 7526974227183351070744) (lf 1062934181703090202) (lf 7969822190145161576584)) (node (lf 33539064422427) (lf 9371873825534146887724) (lf 33539064422427) (lf 33539064422427)) (node (lf 5973401625) (lf 909815645481811990) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658419804) (lf 765690004797292558) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319069) (lf 9372026936926361485336) (lf 765703200681836582) (lf 1319069)) (node (lf 12819292319) (lf 9371783759039157452854) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 1071947981584711718) (lf 16980353181) (lf 16980353181)) (node (lf 3490073) (lf 693636807732150292) (lf 3490073) (lf 3490073))) (node (node (lf 130303739125925) (lf 8043699236229295472668) (lf 9076870038840868192306) (lf 130303739125925)) (node (lf 1053962173398221003) (lf 9371909873022863589454) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16846250155) (lf 13557309514) (lf 16846250155) (lf 16846250155)) (node (lf 3539287) (lf 111055641018388) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1188989886728962057) (lf 3457393) (lf 1098993765584617492) (lf 1188989886728962057)) (node (lf 97318524477583) (lf 7379454321087469649950) (lf 16509747268) (lf 97318524477583)) (node (lf 990906280989769868) (lf 9298239996915272777818) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1135037413930401964) (lf 16778535034) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 221205) (lf 6420223621556246741008) (lf 111060741341206) (lf 221205)) (node (lf 65424633258007) (lf 7379508369780556333096) (lf 65424633258007) (lf 65424633258007)) (node (lf 51132995624981) (lf 1062938032275816462) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775440055) (lf 738667307118788620) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 119859250970779) (lf 6715371531134182948888) (lf 8781397866791225835556) (lf 119859250970779)) (node (lf 138001260109995) (lf 7600896323561772761134) (lf 138001260109995) (lf 138001260109995)) (node (lf 67626341195803) (lf 88521021358106) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578889967) (lf 9002686725987477143566) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1035927981531660455) (lf 7895963154052764991516) (lf 8781596026274342125606) (lf 1035927981531660455)) (node (lf 1515681) (lf 8043699252721969889338) (lf 1515681) (lf 1515681)) (node (lf 14966972575) (lf 1157560355573907498) (lf 14966972575) (lf 14966972575)) (node (lf 3326251) (lf 10334978068) (lf 3326251) (lf 3326251)))) (node (node (node (lf 42334217805837) (lf 3195259) (lf 693636810550755350) (lf 42334217805837)) (node (lf 8781505959783715651726) (lf 6862999530218191224862) (lf 9003074066341757288518) (lf 8781505959783715651726)) (node (lf 114912858300559) (lf 88519813398536) (lf 114912858300559) (lf 114912858300559)) (node (lf 131407411798191) (lf 675614712372822024) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 1237015) (lf 8855220860888101011472) (lf 90170288537626) (lf 1237015)) (node (lf 135802505322663) (lf 9298086847040151207976) (lf 135802505322663) (lf 135802505322663)) (node (lf 47834326425623) (lf 141298653020180) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641107641) (lf 7305586270103599759372) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1302559) (lf 7379508360984463310872) (lf 9224173767756588924964) (lf 1302559)) (node (lf 8389107757) (lf 8855364992568851546158) (lf 8389107757) (lf 8389107757)) (node (lf 122610245001371) (lf 1157516374705487908) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105597) (lf 747675608032788494) (lf 2105597) (lf 2105597))) (node (node (lf 1400875) (lf 7822203199355556839452) (lf 1125993373518823466) (lf 1400875)) (node (lf 127008023109831) (lf 9372026955618059157562) (lf 127008023109831) (lf 127008023109831)) (node (lf 2105561) (lf 108862456250436) (lf 2105561) (lf 2105561)) (node (lf 3506497) (lf 1125990074983677972) (lf 3506497) (lf 3506497)))) (node (node (node (lf 43433863553039) (lf 3506559) (lf 8781388851895389683734) (lf 43433863553039)) (node (lf 16174686383) (lf 9150422816960100646942) (lf 137455329034356) (lf 16174686383)) (node (lf 8781650092566125297806) (lf 891801246301208588) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057660081) (lf 7748326140072920563720) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117659959230615) (lf 9371873810140984098832) (lf 93468823470106) (lf 117659959230615)) (node (lf 12416639157) (lf 8855220876281263800364) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164759) (lf 137449758998548) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204578791643) (lf 9395798028) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 122606218043535) (lf 9371864807339775852568) (lf 115459727441956) (lf 122606218043535)) (node (lf 8523341883) (lf 9372026949020989390894) (lf 8523341883) (lf 8523341883)) (node (lf 6241820701) (lf 1157522971909570598) (lf 6241820701) (lf 6241820701)) (node (lf 3244303) (lf 8781541969884674048014) (lf 3244303) (lf 3244303))) (node (node (lf 33538124898341) (lf 7896044218846057807900) (lf 7748524321546269409330) (lf 33538124898341)) (node (lf 972891882211819656) (lf 9372081006510169096264) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16577781959) (lf 13288874054) (lf 16577781959) (lf 16577781959)) (node (lf 3293515) (lf 1071950177184858132) (lf 3293515) (lf 3293515)))) (node (node (node (lf 44531361898505) (lf 6862891436130552741904) (lf 97866601611286) (lf 44531361898505)) (node (lf 29140480991253) (lf 8043735266125826129950) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948557) (lf 738678859104550926) (lf 16174948557) (lf 16174948557)) (node (lf 138555110105300) (lf 108860778528776) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 32437673631771) (lf 8043483061248158040088) (lf 7748524308352129875994) (lf 32437673631771)) (node (lf 67623924949035) (lf 9298122878036193493036) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120901657) (lf 10805755926) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792886373586534460) (lf 9529622542) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 99517413531813) (lf 6641539521041959993372) (lf 8781415882289246978086) (lf 99517413531813)) (node (lf 17114325151) (lf 7822347328837284118582) (lf 17114325151) (lf 17114325151)) (node (lf 8523604059) (lf 1157562554328760358) (lf 8523604059) (lf 8523604059)) (node (lf 3490077) (lf 82467935666196) (lf 3490077) (lf 3490077))) (node (node (lf 130304007577741) (lf 9371873816738053865500) (lf 1098987168514752580) (lf 130304007577741)) (node (lf 128657491869899) (lf 9371927887421373104206) (lf 128657491869899) (lf 128657491869899)) (node (lf 8389533805) (lf 1157555959674814538) (lf 8389533805) (lf 8389533805)) (node (lf 3375457) (lf 130849266237460) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 11342651529) (lf 3211639) (lf 16509747220) (lf 11342651529)) (node (lf 96218744414351) (lf 6862963501421172195358) (lf 1108015258624950340) (lf 96218744414351)) (node (lf 1062970472298815628) (lf 9372081028500401651824) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 69826572574767) (lf 1157562559026380908) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 417815) (lf 7822176171160722800656) (lf 9076743922658138800150) (lf 417815)) (node (lf 101717107957927) (lf 9371765736944066543656) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632852) (lf 1107974028549603342) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310192311) (lf 891789696731086860) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 51129237069845) (lf 9297915701458217795608) (lf 765702101170208804) (lf 51129237069845)) (node (lf 9224227824150620029098) (lf 9150422825756193669166) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 67626072629275) (lf 909815645750247450) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578824383) (lf 6567734522651896659982) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1384489) (lf 6420241642551826022428) (lf 135251071254566) (lf 1384489)) (node (lf 2105505) (lf 8855364999165921312826) (lf 2105505) (lf 2105505)) (node (lf 761937) (lf 141299190104114) (lf 761937) (lf 761937)) (node (lf 3424565) (lf 1107970178647539732) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11611021453) (lf 3342715) (lf 8781343815899115896854) (lf 11611021453)) (node (lf 3288719405) (lf 7379517371482252951582) (lf 130855440597066) (lf 3288719405)) (node (lf 122609439695047) (lf 17248092168) (lf 122609439695047) (lf 122609439695047)) (node (lf 9372026984762366017710) (lf 765686706262409224) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 47830836387863) (lf 8043618164838932889616) (lf 9224110711864247484442) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 9371900844932887904296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 17247535124) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410180837560) (lf 6125057699778824273932) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 34636696870927) (lf 7896026202248525037592) (lf 11006410788) (lf 34636696870927)) (node (lf 12685107357) (lf 7896161322331974303790) (lf 12685107357) (lf 12685107357)) (node (lf 138003407855771) (lf 1157533966891794468) (lf 138003407855771) (lf 138003407855771)) (node (lf 3318163) (lf 91268994875406) (lf 3318163) (lf 3318163))) (node (node (lf 163830319906859) (lf 9371729701549977747484) (lf 115460130095146) (lf 163830319906859)) (node (lf 126458200129735) (lf 7822338331533634011208) (lf 126458200129735) (lf 126458200129735)) (node (lf 9445732885817342951584) (lf 1318980) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3195205) (lf 909818389160312852) (lf 3195205) (lf 3195205)))) (node (node (node (lf 113810124972175) (lf 6198790635077291409424) (lf 747680006079299606) (lf 113810124972175)) (node (lf 11879653521) (lf 7600959365160463040542) (lf 11879653521) (lf 11879653521)) (node (lf 7583965263) (lf 17248124940) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011597390000) (lf 6567779555349635563528) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 84628054252200188107210772) (lf 9298122862643030704144) (lf 7748434236359582302234) (lf 84628054252200188107210772)) (node (lf 12416622761) (lf 7527109346167288709164) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571222) (lf 747686058896179222) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144052860663447738) (lf 9224263826554996965388) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 8191210140627843104910) (lf 9371873814539030609944) (lf 130852890460196) (lf 8191210140627843104910)) (node (lf 4228243487) (lf 8043618184630142189620) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 1157533967026012198) (lf 14832853197) (lf 14832853197)) (node (lf 3440913) (lf 115458251046926) (lf 3440913) (lf 3440913))) (node (node (lf 33538124849165) (lf 9297996768450533867548) (lf 115460666966066) (lf 33538124849165)) (node (lf 1486237360290627659) (lf 9372026965513663807564) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16040960235) (lf 1157555959406379078) (lf 16040960235) (lf 16040960235)) (node (lf 3293523) (lf 909824986230177812) (lf 3293523) (lf 3293523)))) (node (node (node (lf 82209907429036952849072136) (lf 8043483056850111528976) (lf 9224173760060007530518) (lf 82209907429036952849072136)) (node (lf 134702591025331) (lf 8855419026968287068190) (lf 134702591025331) (lf 134702591025331)) (node (lf 16174948497) (lf 1157518572252381198) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461982617780) (lf 9003083039456151584776) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 50031738724379) (lf 6198817661073102192664) (lf 115459056353306) (lf 50031738724379)) (node (lf 103916399648939) (lf 7379508373079091216430) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564384921) (lf 1107974029086474262) (lf 14564384921) (lf 14564384921)) (node (lf 139104664527069) (lf 5682272792713718054926) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 98967590600869) (lf 7526983236581629083676) (lf 891803990382641190) (lf 98967590600869)) (node (lf 466993) (lf 9298086854736732602422) (lf 466993) (lf 466993)) (node (lf 6376054815) (lf 891806195512819754) (lf 6376054815) (lf 6376054815)) (node (lf 3490079) (lf 10066509844) (lf 3490079) (lf 3490079))) (node (node (lf 6936768500368374268044) (lf 8043744272225569259548) (lf 13556596804) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 9372062995410194464846) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501005) (lf 1157562556744679498) (lf 8389501005) (lf 8389501005)) (node (lf 3490145) (lf 945864778902454292) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 11007000712) (lf 3260783) (lf 13556596756) (lf 11007000712)) (node (lf 25841409253391) (lf 9298140883638609985564) (lf 1062964968028782660) (lf 25841409253391)) (node (lf 114912724082829) (lf 9372081013107238862932) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091597) (lf 1157560358258262098) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 97316511015049) (lf 7379409277394614468624) (lf 1071939182068793366) (lf 97316511015049)) (node (lf 134702859460773) (lf 9372026940224896368670) (lf 134702859460773) (lf 134702859460773)) (node (lf 119861130461395) (lf 891801246435426318) (lf 119861130461395) (lf 119861130461395)) (node (lf 69826975031351) (lf 7453124193896525578252) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 120407194837147) (lf 7822131139562495524888) (lf 6272640672762163413028) (lf 120407194837147)) (node (lf 105015911276715) (lf 6863008546213539004462) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564270233) (lf 1157515274522755098) (lf 14564270233) (lf 14564270233)) (node (lf 9445872510601273245884) (lf 675618013994729486) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 161631833489447) (lf 9297870667660967264284) (lf 7453376409769309945894) (lf 161631833489447)) (node (lf 1564833) (lf 8855401025763917086774) (lf 1564833) (lf 1564833)) (node (lf 14967070927) (lf 11409825834) (lf 14967070927) (lf 14967070927)) (node (lf 3260711) (lf 1125982378402168852) (lf 3260711) (lf 3260711)))) (node (node (node (lf 110512261177481) (lf 3408249) (lf 1126029657402867732) (lf 110512261177481)) (node (lf 105015105872015) (lf 6862972508620426952734) (lf 1108019656671526980) (lf 105015105872015)) (node (lf 61028197556295) (lf 1157502079175065608) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203907735783) (lf 5534653800828964536328) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10109185075051814371348) (lf 9371720687753653223440) (lf 137449020801046) (lf 10109185075051814371348)) (node (lf 105015642841255) (lf 7600959370658021179432) (lf 105015642841255) (lf 105015642841255)) (node (lf 120960776315090) (lf 88521021014036) (lf 120960776315090) (lf 120960776315090)) (node (lf 1117028512710705334) (lf 1071933684510261260) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 85837127663781805736280084) (lf 6715398552731947221016) (lf 9224137738959569895460) (lf 85837127663781805736280084)) (node (lf 4094124085) (lf 8855337970971087274030) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439131) (lf 17248239642) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445881518900173848766) (lf 6125057700878335901710) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 92919941079177) (lf 9297933718055750565916) (lf 8781451913285289263146) (lf 92919941079177)) (node (lf 1630279) (lf 9298122885732774887482) (lf 1630279) (lf 1630279)) (node (lf 2105567) (lf 17248436274) (lf 2105567) (lf 2105567)) (node (lf 3391803) (lf 891802890870751252) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13758603405) (lf 3473789) (lf 6272631657866327261206) (lf 13758603405)) (node (lf 7583703085) (lf 9371765731446508404766) (lf 134154512400466) (lf 7583703085)) (node (lf 131405532717199) (lf 1157509776025010188) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974385) (lf 1107960283042840584) (lf 1974385) (lf 1974385))) (node (node (lf 100615985504407) (lf 8043681215233716191248) (lf 91269800181786) (lf 100615985504407)) (node (lf 3825655833) (lf 9372026945722454507560) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748119) (lf 1318932) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827243499579) (lf 747674508521160716) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 86441664369572614550798358) (lf 9371783742546483036184) (lf 1125990074983940132) (lf 86441664369572614550798358)) (node (lf 12684992669) (lf 9150548926545760272430) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029609626) (lf 1157554857613033508) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3514795) (lf 8707664921597154050062) (lf 3514795) (lf 3514795))) (node (node (lf 129205167055019) (lf 8043600157037493141532) (lf 891810587452407858) (lf 129205167055019)) (node (lf 12101460473106039078920) (lf 7896161336625625464904) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 892965) (lf 141303619682372) (lf 892965) (lf 892965)) (node (lf 3227975) (lf 801734195516096532) (lf 3227975) (lf 3227975)))) (node (node (node (lf 113261375783055) (lf 7600743184681767469072) (lf 6567806584643981230102) (lf 113261375783055)) (node (lf 1378133375436881971) (lf 8043699237328807100446) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436416017) (lf 1125988426924900364) (lf 5436416017) (lf 5436416017)) (node (lf 8121131061) (lf 6567788562548890320904) (lf 8121131061) (lf 8121131061))) (node (node (lf 828750302635278472) (lf 6715317487938654404632) (lf 891797393312874522) (lf 828750302635278472)) (node (lf 16711622809) (lf 8043699245025388494892) (lf 16711622809) (lf 16711622809)) (node (lf 5973401685) (lf 88520752922646) (lf 5973401685) (lf 5973401685)) (node (lf 68727732084845) (lf 675618010907705358) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270361) (lf 9298122867041077215256) (lf 9076861023945032040484) (lf 270361)) (node (lf 12819325087) (lf 7896044233139708969014) (lf 12819325087) (lf 12819325087)) (node (lf 14832803997) (lf 11140382753) (lf 14832803997) (lf 14832803997)) (node (lf 3375385) (lf 134149948997646) (lf 3375385) (lf 3375385))) (node (node (lf 130304007577771) (lf 8855337961075482624028) (lf 137450899849266) (lf 130304007577771)) (node (lf 129206509478091) (lf 8855401038958056620110) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943819) (lf 1157562556476244038) (lf 16040943819) (lf 16040943819)) (node (lf 3539285) (lf 1107983372787269652) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 40134926016521) (lf 3375473) (lf 14093533204) (lf 40134926016521)) (node (lf 97318524510375) (lf 9372080982320913285148) (lf 15838576708) (lf 97318524510375)) (node (lf 130306155323533) (lf 9371927891819419615318) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135039063399416012) (lf 16375881844) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 7674638256168252850312) (lf 7895918111459421437968) (lf 7748524306153106620438) (lf 7674638256168252850312)) (node (lf 1499191) (lf 7822203205952626606120) (lf 1499191) (lf 1499191)) (node (lf 14631485651) (lf 945844441963970574) (lf 14631485651) (lf 14631485651)) (node (lf 140204444672215) (lf 9002650696090946486284) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 119857371906203) (lf 9297870665461944008728) (lf 7748380198661611896868) (lf 119857371906203)) (node (lf 138001528610987) (lf 9150404811357684154414) (lf 138001528610987) (lf 138001528610987)) (node (lf 67626206978075) (lf 1157518573057687578) (lf 67626206978075) (lf 67626206978075)) (node (lf 115457138711704186634616894) (lf 82472901722126) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 127005875314855) (lf 7379454319987958022172) (lf 111061815083046) (lf 127005875314855)) (node (lf 1548449) (lf 9372062982216054931510) (lf 1548449) (lf 1548449)) (node (lf 17114587351) (lf 1157555957527330858) (lf 17114587351) (lf 17114587351)) (node (lf 3195179) (lf 801725399422943252) (lf 3195179) (lf 3195179)))) (node (node (node (lf 24740957921293) (lf 3506553) (lf 6125012669280108625942) (lf 24740957921293)) (node (lf 7010555477762724118670) (lf 8043564129339985739806) (lf 129755660517446) (lf 7010555477762724118670)) (node (lf 100948774286038799349235726) (lf 1157509775756574728) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735727) (lf 78074452492296) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46731190542357) (lf 7600842263873569800208) (lf 6125057707475405668378) (lf 46731190542357)) (node (lf 135801968418983) (lf 9298059825442386935848) (lf 135801968418983) (lf 135801968418983)) (node (lf 134155184308437) (lf 91270269943828) (lf 134155184308437) (lf 134155184308437)) (node (lf 13872528070710125068344) (lf 6124994649384040972300) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 990895282853224602) (lf 7895990173451506008088) (lf 8707664933691781955620) (lf 990895282853224602)) (node (lf 4094074909) (lf 7822347324439237607470) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356819) (lf 1157560354500165658) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056889) (lf 8707601871202370748430) (lf 1056889) (lf 1056889))) (node (node (lf 828759099802173604) (lf 7379481341585722294300) (lf 1062942977796112426) (lf 828759099802173604)) (node (lf 118211393167559) (lf 9298140900131284402234) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105565) (lf 1157559256599134258) (lf 2105565) (lf 2105565)) (node (lf 3408193) (lf 1071946878649925652) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1171471) (lf 3383707) (lf 7748371183765775745046) (lf 1171471)) (node (lf 11879702701) (lf 7896044219945569435678) (lf 134156391448686) (lf 11879702701)) (node (lf 8781650092566125297862) (lf 765700456734605324) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192107217) (lf 6051225685288554807304) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 100066162573463) (lf 7822347307946563190800) (lf 9224119719063502241818) (lf 100066162573463)) (node (lf 3825541145) (lf 7527055302971760164908) (lf 3825541145) (lf 3825541145)) (node (lf 122609976631447) (lf 130852689133588) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204713140411) (lf 9224119711366920847372) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 105014032031887) (lf 8043681219631762702360) (lf 111061680865316) (lf 105014032031887)) (node (lf 4228341815) (lf 9371927869829187059758) (lf 4228341815) (lf 4228341815)) (node (lf 6241869853) (lf 1157562554194542628) (lf 6241869853) (lf 6241869853)) (node (lf 3211529) (lf 1071934784022282254) (lf 3211529) (lf 3211529))) (node (node (lf 128655344107691) (lf 7527109337371195686940) (lf 1071954575231582258) (lf 128655344107691)) (node (lf 972891882211819656) (lf 9298122893429356281928) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16577847527) (lf 1157536168196784198) (lf 16577847527) (lf 16577847527)) (node (lf 3490121) (lf 945849385739436052) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9346855575561) (lf 5829873768000938803216) (lf 9002776802378071228438) (lf 9346855575561)) (node (lf 12483723443) (lf 8855364983772758523934) (lf 12483723443) (lf 12483723443)) (node (lf 16174948559) (lf 1157507577135939598) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028021) (lf 97865662087176) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 972878685320454280) (lf 7600761203478323494936) (lf 1071941381092048922) (lf 972878685320454280)) (node (lf 67624059232283) (lf 7896161321232462676012) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901717) (lf 1157536164975558678) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672658419772) (lf 801718802353127438) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319065) (lf 9372080980121890029592) (lf 7748398214159633039398) (lf 1319065)) (node (lf 17114325175) (lf 7896107283534492270646) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 1157555957258895398) (lf 1826911) (lf 1826911)) (node (lf 3522841) (lf 747680004065902612) (lf 3522841) (lf 3522841))) (node (node (lf 130304812884139) (lf 9371864809538799108124) (lf 13288128580) (lf 130304812884139)) (node (lf 119860593524939) (lf 8855419053356566134862) (lf 119860593524939) (lf 119860593524939)) (node (lf 15772246187) (lf 17248632906) (lf 15772246187) (lf 15772246187)) (node (lf 3359067) (lf 115454224400404) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 10268844169) (lf 3482023) (lf 15838576660) (lf 10268844169)) (node (lf 131403519221927) (lf 7822176178857304195102) (lf 16778215492) (lf 131403519221927)) (node (lf 1062963875027697804) (lf 9372026973210245202010) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1135039063399170220) (lf 17249026170) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 417813) (lf 6862945479326081286160) (lf 115458787917846) (lf 417813)) (node (lf 65424633159703) (lf 7822239234749645635624) (lf 65424633159703) (lf 65424633159703)) (node (lf 46734814781461) (lf 1071945231530573838) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775308983) (lf 747674506507747340) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1286173) (lf 6862945483724127797272) (lf 9076545771971115532324) (lf 1286173)) (node (lf 138001260109979) (lf 7896044228741662457902) (lf 138001260109979) (lf 138001260109979)) (node (lf 67626072694859) (lf 141297579491354) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578889951) (lf 9076473702282449567758) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 126455515512999) (lf 8043537106642709839900) (lf 129753513033766) (lf 126455515512999)) (node (lf 2105529) (lf 9298077849736501100602) (lf 2105529) (lf 2105529)) (node (lf 17114587295) (lf 1125993376136511530) (lf 17114587295) (lf 17114587295)) (node (lf 3457325) (lf 1062934181702746132) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1207006484530069517) (lf 3219847) (lf 7748326147769501958166) (lf 1207006484530069517)) (node (lf 8781505959783715618958) (lf 7379508364282998194206) (lf 115462277578826) (lf 8781505959783715618958)) (node (lf 131405666967751) (lf 945844441561317384) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773452495) (lf 693629111150739464) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2080579607) (lf 9371729694952907980816) (lf 8707601877799440515098) (lf 2080579607)) (node (lf 135801968320663) (lf 9371873823335123632168) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003799) (lf 97867339808788) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153058410315284664) (lf 82472767504396) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 17044242358287) (lf 7379517368183718068248) (lf 891802890871013412) (lf 17044242358287)) (node (lf 8389107741) (lf 9150512897748741242926) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356763) (lf 1157518573728776228) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105593) (lf 7305658328797149446158) (lf 2105593) (lf 2105593))) (node (node (lf 32438747504683) (lf 7895990175650529263644) (lf 108863060230186) (lf 32438747504683)) (node (lf 1035945575865450695) (lf 9372062984415078187066) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1777825) (lf 141300532297796) (lf 1777825) (lf 1777825)) (node (lf 3522881) (lf 765703198936973332) (lf 3522881) (lf 3522881)))) (node (node (node (lf 43433863667727) (lf 3539327) (lf 9076536757075279380502) (lf 43433863667727)) (node (lf 11879686313) (lf 9297996769550045495326) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092566125265038) (lf 945844441829752844) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011731837136) (lf 84671522357256) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 117659959279767) (lf 7896161305839299887120) (lf 9002776804577094483994) (lf 117659959279767)) (node (lf 12416639145) (lf 9297942734051098345516) (lf 12416639145) (lf 12416639145)) (node (lf 135804116066455) (lf 725164212468531222) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204578660539) (lf 108861046964236) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 7010483411371519295630) (lf 7896134288639582126104) (lf 8707809048879858073636) (lf 7010483411371519295630)) (node (lf 4228309039) (lf 9372062977818008420398) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 91270270189606) (lf 8389369933) (lf 8389369933)) (node (lf 3293455) (lf 7748542316153569624078) (lf 3293455) (lf 3293455))) (node (node (lf 24741897609229) (lf 8043618171436002656284) (lf 108863597101106) (lf 24741897609229)) (node (lf 118761216090248) (lf 8855365009061525962828) (lf 118761216090248) (lf 118761216090248)) (node (lf 16577781927) (lf 17248600134) (lf 16577781927) (lf 16577781927)) (node (lf 3342667) (lf 1098971775351734292) (lf 3342667) (lf 3342667)))) (node (node (node (lf 44531361882121) (lf 7379400270195359711248) (lf 8707664925995200561174) (lf 44531361882121)) (node (lf 93091568025198314593337364) (lf 8043744273325080887326) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027432081) (lf 747686058359308302) (lf 14027432081) (lf 14027432081)) (node (lf 138555110105268) (lf 115457848393736) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 50029859676187) (lf 8855139800492854706200) (lf 108861986488346) (lf 50029859676187)) (node (lf 67623924949019) (lf 9371927868729675431980) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384981) (lf 17248206870) (lf 14564384981) (lf 14564384981)) (node (lf 139105067245805) (lf 1062927584632930318) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 11611218085) (lf 6715326497336932417564) (lf 801731997700866086) (lf 11611218085)) (node (lf 516153) (lf 7896134305132256542774) (lf 516153) (lf 516153)) (node (lf 6376087583) (lf 1157522972178006058) (lf 6376087583) (lf 6376087583)) (node (lf 3359007) (lf 891795194289242132) (lf 3359007) (lf 3359007))) (node (node (lf 130304812884133) (lf 7896161312436369653788) (lf 1107994367903711300) (lf 130304812884133)) (node (lf 1679437) (lf 9150666037728258162766) (lf 1679437) (lf 1679437)) (node (lf 68727060930637) (lf 1157559258209747018) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408225) (lf 134148203773972) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 13490135177) (lf 3228023) (lf 16778215444) (lf 13490135177)) (node (lf 131403384971431) (lf 7527046288075924013086) (lf 1126029657402867780) (lf 131403384971431)) (node (lf 1695823) (lf 9372081032898448162936) (lf 1695823) (lf 1695823)) (node (lf 62129856700463) (lf 1157559260625666158) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 679959) (lf 7895963147455695224848) (lf 129752439291926) (lf 679959)) (node (lf 101717107957911) (lf 7379535391378320605224) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400518164) (lf 1157560353694859278) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 135805189939383) (lf 909804095509004300) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 33537051025421) (lf 9371702677753190219800) (lf 7305676355290286866468) (lf 33537051025421)) (node (lf 9224227824150620029082) (lf 9297996778346138517550) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357961242) (lf 1157536165243994138) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445881521099734106334) (lf 7305604285601620901902) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 22542605918217) (lf 6862963500321660567580) (lf 137450094542886) (lf 22542605918217)) (node (lf 9445588753034933305504) (lf 9298086856935755857978) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 106390194915959185433296928) (lf 891810593559330866) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3359031) (lf 1125984577425457172) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13758505101) (lf 3375485) (lf 9002704744784033169430) (lf 13758505101)) (node (lf 3288719401) (lf 7600878300367170224158) (lf 134153975529546) (lf 3288719401)) (node (lf 131405532717255) (lf 725157614727577612) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 74771354255368) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 47832447000599) (lf 9371783738148436525072) (lf 6272640667264605274138) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 8855401018067335692328) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215052822) (lf 108862456250388) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056315) (lf 6567779557548658819084) (lf 2056315) (lf 2056315))) (node (node (lf 52228882915343) (lf 9297978751853001097240) (lf 1062939679261229092) (lf 52228882915343)) (node (lf 16980091067) (lf 9150539919346505515054) (lf 16980091067) (lf 16980091067)) (node (lf 138003407790235) (lf 945846092506480676) (lf 138003407790235) (lf 138003407790235)) (node (lf 3350935) (lf 8781397854696597929998) (lf 3350935) (lf 3350935))) (node (node (lf 163831125213227) (lf 6862999529118679597084) (lf 129753781469226) (lf 163831125213227)) (node (lf 126458200178887) (lf 7822347338732888768584) (lf 126458200178887) (lf 126458200178887)) (node (lf 1925351) (lf 2105412) (lf 1925351) (lf 1925351)) (node (lf 3227973) (lf 945847186716147732) (lf 3227973) (lf 3227973)))) (node (node (node (lf 113811198713999) (lf 6420151563962208682000) (lf 7453232285785140805654) (lf 113811198713999)) (node (lf 16174686377) (lf 7822320294045380313118) (lf 16174686377) (lf 16174686377)) (node (lf 5436465169) (lf 1157554856002420748) (lf 5436465169) (lf 5436465169)) (node (lf 2007157) (lf 90169080578056) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252200188107210760) (lf 9372026932528314974224) (lf 97866870046746) (lf 84628054252200188107210760)) (node (lf 12416622745) (lf 8043618180232095678508) (lf 12416622745) (lf 12416622745)) (node (lf 9076770979996205891734) (lf 1157516373765963798) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144052860663316666) (lf 134149814779916) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 8191210140627843072142) (lf 7896161310237346398232) (lf 134151425392676) (lf 8191210140627843072142)) (node (lf 8523341871) (lf 9371864822732938641460) (lf 8523341871) (lf 8523341871)) (node (lf 16980353243) (lf 909818394999078950) (lf 16980353243) (lf 16980353243)) (node (lf 3457297) (lf 8707809036785230168078) (lf 3457297) (lf 3457297))) (node (node (lf 90673421238059478307651596) (lf 9371783744745506291740) (lf 8781596032871411892274) (lf 90673421238059478307651596)) (node (lf 181424653697099) (lf 9372062994310682837068) (lf 181424653697099) (lf 181424653697099)) (node (lf 16846266603) (lf 1157559257941311558) (lf 16846266603) (lf 16846266603)) (node (lf 3375445) (lf 945853783786012692) (lf 3375445) (lf 3375445)))) (node (node (node (lf 82209907429036952849055752) (lf 9371648630159615164432) (lf 891795194289618966) (lf 82209907429036952849055752)) (node (lf 103915996995749) (lf 9150566932148176764958) (lf 103915996995749) (lf 103915996995749)) (node (lf 8855378520966094717072) (lf 801729253887852558) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023543) (lf 639588114242846732) (lf 2023543) (lf 2023543))) (node (node (lf 3959676955) (lf 6420178589958019465240) (lf 9076743924857162055706) (lf 3959676955)) (node (lf 103916399648923) (lf 7600869301964008489006) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564368585) (lf 1157560354231730198) (lf 14564368585) (lf 14564368585)) (node (lf 139104664527037) (lf 6051207674188580175886) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1368103) (lf 7600770212876601507868) (lf 945847186716393510) (lf 1368103)) (node (lf 96718788214909369626001440) (lf 9371873831031705026614) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604047) (lf 1157533967294447658) (lf 8523604047) (lf 8523604047)) (node (lf 3522847) (lf 1062931982679457812) (lf 3522847) (lf 3522847))) (node (node (lf 8707709976289488486564) (lf 9298122869240100470812) (lf 1071967769371164740) (lf 8707709976289488486564)) (node (lf 59928551710733) (lf 9372081009808703979598) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315497005) (lf 17248698450) (lf 7315497005) (lf 7315497005)) (node (lf 3514795) (lf 13288128532) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p33873 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25029a1cd9118ca1ccc1cd83911a9607f40eb8adaa6830e441c4873d063d4cfe18b8270a67b362c70c82091ad54cee6f384271c4533466688e0b0e721cd42ee860ea6731cd439985e50db94cde18b810ca66b17441df53338296043a998c5b90b6a0f5a419c5b90b6a00041eb478180261e043a6c8330e994cbe2d7839d0722043c996c03b02654cae39a87330db614f439e52618f1649841d54cd19b86172470f8cd10b9a3522668d29519a2025c6d653298e721cd42f1860ea64f1ccc2c985bc934f095c980499f933e0cb419489a6933f267c19a89dca64b0e242d3815ca647167c387884d0fe94c86128818b03614c7e0b6833d06c60e7a98ec05500a623fa98dc24f04014c2e39c930a98a33144629839ea633158c20a465d8e721972656ccad19560e7a98bc90500a224aa98ac7af06fd297606289389453297402a80531451297652e805116454c3e987837e90031d2440053138e8620a2988c16d0ad6012c09847e190861f823fec7470ffa167a987c7ad109b213c426530d87ca150a3cdc8430f354c2e23c865ca613177c30a530786164c1615382709897177c3094c49989631241cf4d4f84ae0d040ba81fc9a9b35346a7839ea60705bc07685b5073d4c060ba81b28f3b20ac3ce52ff8bda170297ec5df25f717642e052f98682095c1cf40e782de039a0abc16b02ad4bde27f847307ad4bd62ef85c0996332bc658839e9aa335446a9839ea5e70d8c18d4cb5996632d41cf52f187be4a840df52ef8bca174c2e040ed82de03b2976c16b06ce055a3a9c753106e1f4241dc7f310754bae3aa87c6a5d349ac3e852e78ba21702972c5ef0b814b8e2f485c0a5c317a496d52df80b61e143aac8210ea94b762f783f4a5b7173c2e0473b8f8a1cec3e883dea5b317b496c47a5909e1e9296cc31503a14b5e2f285c0a5ab17448ae47138e561c4a969c72d0ab20dfc09587af10861dca968c7310c964b3e1bf8815102e1eca41cc82110713aa674a82831d511fa642787e8a59b4a841f052cb8e721cd43998bff0c3a2fe2964c209041a31f2963c5b90b5e000420e528f8b720e741cd804301191f2e3f987ca8e7b1cf46934cc5840a070256ac20703811cf656a85e50e6a1ccc65c86db198a1b7418a82e90a1a1ce439a8def1b121cf40df81d30c22382c0ec8d45252a4a3a39ec7390e6a1e4c39e87d507c20fdc3078e0b07f636fa662c0a319891cfe39f8794998b2b542f287350e661b6c29c8cc4a58b000c0fe52c387c64b0695081c0a57f4a641d452bd8e7e1e2a95dc78b075a498639f87cc965749845958d12a57320dc3a952b789a6035a95ac7cb0fe61e22959c19d030d4ac63e2873b0fa20f8a595c0a31b451f4e41087d295ab1cd43998b2b15aa1b6a662cd23012a331256ac7350b5e2b5439b85b5255e129c33a52af9c2217246df52ad8e721cd49564b798c4218745bc52ad83da1842930c0a524c14aae1068188a5531cdc399839707121a8435184d505712b5659587350e661b7429c8ad5062a32e66548d13012a32e2953c48b254b16d42d784aea54749ac3cc528b852233fa68dc7370e6a0e5c1c882890ced2b56174850d0e721cd41c8838906362b546c78df51a36183c70c928b037e1e4c39e87d507c20fec6e1528b83b6076463180051a91346e6fa87390e6a0fdc1f087d50e7a1e4c0df81d30c22386494592951a352b561c8838906360ba428687390e6a2b5430782e91b1214341fb92670f261cf43ea83e11bdd49de3438b569bbf1a1c6e3c68517f92b5e2e18dde95ab2b5494a927724ce2b5c3c9873d0faa0f8470583fb0b86371a94ac7370e6a0a0c33b4ad595aa4a546c54b53a50a0f8a56acad724ce1e4c39e87d504120e441cd81ff02fe0e2411883e11c161ce439a8b5315a94a863c992858fe61f52595c7350e66177c2f585ed250a1b7c7058b2b25294a7e213929d87c64a6e1d69299a5021f4294ac5c51af51eee41987ba96572b5c0bf8389073608c45958dbb8b8a370a6dbc7370e6613443504da18102019a68dc5c31c3d2cae2d7850d0b7e1cdc39985b9041236ec39d87830f8a200c94a86a316564a6468d84131b6e09c41fd8da105e62c4a94cc427031218941d686871c252cae2d785a70a861cdc28687351656121433a928e965708246dd873b10061cd42dc85af077e107c1f186230faa1cf43c981bd16a617e42098b2aa52f16d41ce839709a60ef406a801f01dd4a561048dbb0e761e0c949c28f03114a4626983be9b771e3c3e881bd07c22d4e39c87350bf618045a94ad79be217146dd4ad595ae17dc56a52858bda177c9428e0b251f170c708528d884e188a943c20924ce1e3c39d8783030949de93b8d90a50b0e441c4831b0e6e4a1439a867705064a1a945d267037e4a260ec8d48a50f4a1c04a8ccca50f171c6a252858e6e1cd469485c31a5a19dc14185c71a0d4a0e93681c0a50320dc3e2479190421e4293fd26f03812bfe39b873515fe2cdc3328b38a4fb2fd430e8beea4f71a8415884daa4f3134c24752778b86362a93acdf70b8637c2939c20924e3499c937c18924db1e3c935c8370f0549a621383aca4cf08240e052659b1208247065263884e0f8a930c0a11a45497e39b87350e661a941348676a4bb0abc2eb86a2a4b738141048d64a4b3029404e8d65056e33ca654c097014232a292bc3af0799) (ReplayFast.packedGroup 6 0x30743328729104e1aba9c2c2cd02ca13d405680dca68703dc9a153838e6e1ccc92e536582ce4d926d7c4d105791dae415876a9a9700141cd8397000206cc000937d270509d66a58cd304ea36ba3d8c7b106fd4e0e419934ea703059c070807f26ff1dac415875c8fcb16e42da839b072e06c41ea934e8e8f1d1c3f247a38e921e8a427c20b1add1e7e427879ea6fb16d41ce8397000203ba9bdc7ff0ed949969328d68a6f335746bf82091bb94dde6eb8def084e3832095c33702550df6332837ca6a74d4c6df53759b4e4dce0528dfea6e319d4708536f8e6e1cd433a536d8e721cd4308536b8b7e18429b4c7770fe91d7e3b5882b0ff11d163a2875e8fe31d243f85367901e1dde4278776a68f4d1c3f1536581c227bc095481d906e20729afc7370e664d7a9b1c29503414d8639b87330baa1a8a9afc4d70d414d4e9a98c3ca6af376470084b31c35180639c87350e6618049ab8c1c971f36a470d839707122e3a9aec09111bd4cc62dc85b507ae1cd4399934f1c1617dc5ea896f26622b2a9adc00f18794d6639a87330b7216d41eb8bd5001a30f29abc5fb15f5180639c87330c014d4e1e28dd6a69f1ce4399896d158e2f4c998c01118794a2e6d8928b1ae118062fb860115f12f7e11b81d08ec71d243b14bdd800206ca5c8c3190e792e3e6b582bb16e70a4c0d0495592aa1ccc39c8bdd0e6a2f842fa8e0a96e31b7470b4b5f89d61aba56dc7350e722b6c30b4b5b8e6e1cd433b49ef8ee6210c3b448158e8a20524aac7350e72185c2f987370e662f7c5f087290b6a0e741cb839116b601144f7800101de2dc44aa8b5f09ea0b4c6c5865f000a0a325b8c7370e662f7c166873517c219942f987290b6a0e741cb8b5b008a27bc0778d8b09ea25525adc5f30e6e1ccc5ef873517c21ca42da85af073a0e5c1c88adb000605ec5af80ef02661994166895513de13d46c54adb87360e4499481fc953b00841eb48bb87360e440bd800104051e36047800101191d6e1cd83970cfb06bc2cec003036107862dc85af083906869a7865f0e661ce45c68737171e06845b884f303c21cd45c885b90b5e382c2fc85f715b62dcc20e802d0086012c45d89cb0b3a0b441668a9d26a62d6a0d0c1a100124cc22cec7350e662e4419b85590e722e34234824d02d21cdc5c78729073a1abc41388290e821d0c3b9875d0ff204a403d859f01e204fc0279325148d06860f087330e6e2e3c39c8b8d0e6a2e442dc85af26be17e42fb8adb16e619f40d0841d005a010c02588bb139605a41268559066e16743ad87410ee604a4095935709ea250496393588cfb1ccc39b8b8f0b6a0e741cb82d326ba03bc4a041a1987a1ccc39b8b8f170613bc39a8b910cc61ca4357882d0e8a1e3441487430eba1ce45c6935f0bee2dcc2fc8adb03c20e6c1c8935b0b3a080c0b98e11034219f40ba8a9c8b3b00b402188bb02d216729afc1e11c154d7616882d3153a00a44a0535b8496093454e802711754d662da839d072e03ba9abc0f103c21ccc39b8b8f0e722e3439a8b910e5216e42da85af073a0e44257812f0cbe272c3578d8b023220a42fc85f70e862b6c5b9875d083a010c45d824d0b3b11a403f41e18e661cdc5c785b50b5e16740f084ef094e2e0a9aac51d1bd512a612684690c990df619886f483c3167439c873503c2183c30887330b5e0e741c884a906fa272c025813286fb17cc3998737171e1ce45c6873517221ca42da839d072e156419b86f51b1621041be82d105a61d0454e8941102203bc326802908ca2dc2254c7330e6e2e3c39a8b910b6a16bc32f866309522e0a6c5c3370ab21abc37a88271717210c420459d8e721cd40f0860f0c2217cc3998737171e2e345c887290b5e0e741c89355153a0b44125935717161abc41388290e821d0c42088130c9a167423486f511760cdc0218d8a97171ccc39b8b8f0b7216d41ce839709d613cc27a8b8b16e2250407584d307994d5e39a87330e6e2e3c3308b90a6ab1ce439a81e10c221cdc9a7867726a705d49a84cbd8b9a32f29a8cd450b9a36fa3e0c7f30f814d3e3998737171e1cd45c8934b8cc238429a3c82b10891dbe3a4876e9b1704cc4e54c6582ea06ba0f0cc6503c20e5c39985b90b6a0e741cd800101de06cc1eb8c3d1b162502632c7350bc607842f08739268d07863998737171e1cd45c8866103c12db667b84bb1bad078663285df0bc6078494a8b6c98cb4d2c2f085f30e661cdc39c8b8d0e6a2e4439485b90b5e0e741c881331396156419b86f510821d044088c650cea4c6430b8b7302ea118454e934d849619329a5c7330e6e2e3c39a8b9116b619dc33281e118c92db6399838907220c745b68da71b120bd470b53498e721cd49a3c5b90b5e0e6c1c881fd082a185a9a2c0fd26871b146984d8b96e2004454e41e1805a17cc3998737171e1ce45c6873517221ca42da85af1b1605cc0fc8adb048e0cd40f08797095e1d145c188470cc6154c37a4d8b8e661cdc5c7873517220e5c1c8828d16b619946a58cd304ea09b46d74d2d9b16317c0eb8d468c871ce439a85b90b5e184430b85e10829190632185bf0c8131969a18d2d18ca1ccc2d78391073a04c44e5811919a54d0e39985af073a0e5c1c88cd30266272c9a28d4b051a4d0c5ad82751b5e0c4c13553458e6616d41ce8397254a000c5c180ef015e)) (q (ReplayFast.packedGroup 6 0x1cc4aa8031184e036c62141298c2e180462f4117a652080a039c5b91a9601cc2d7841481db01cc6a585b90b5e03b420a895481db059439a87330e7230742ac83370012045c602814509de04a46a5839b072200d457c80ed0006080a076cd4b0e661ce40b28735183a156419b8009022e30140a284ef025200d457c83f701da25b439b8c1b09ea0b4c09580ad16c60b3432f8071016a1ca41cb83890be62b6c30786f5252a05d42df88410e82209c355867f057a06840cc8295052e3552166c7330e72002408b82cc89df1ccc39c8009022e30142da85af09de197c25744ef8ee61d0441387330e7203b44b68737183613d416987290d5d0d5e68f83ff188d04ae0b2812a828b01cc03880b50e721ccc2da85af0b4e0e741cb838901e2056c54380f501ee2ed460b85470db24e1208bc07300e202d439a87330e72307419b85590e6e306c39485b50b5e169c1ce83970712198c277811701e2056c54380f7182e151c2a186bf09021bc442287430fc612740579386822f1ccc39b873918361cd460e8071016a0cdc2ac85b5073a0e5c0a2407380e202d439a87330e72307419b85590e6e306c2da839d072e4e2407880730012045c6028145a70e13bc0b282d3015e04ae07089ef024d045e9c487390e66045a039c7390e664e240398c05022f045c60b853b0b6a16bc25340738e661cdc39c8c1b07360e241c8839700e202d4981896d05a613d42dc839d1a96024446f81650b6a02bc0a287410ed201cc070411780e202d439987390b6a169c1ce839b072e0e441c4850d06ae16642cd85730aee15c45fd8a871822057c027805d00c2110446f8b5509b61384120867f091a045c9c1812b00e202d40b287330e6e1ce460d87290b6a16bc1ce8397001201f407584af0eba25b432f874305a620a435541178e721ccc1ab8571182201c405a85b50b4e15cc5fd8389073a15dc543815f0882136c2408735183a15649c480f107b2166c027805d11be01845aa82410eb21d2c3f785210d7e14342468117022616bc1c8831d0bde07349c981ed0ee3346c257475980e202d439a87330e72307419b855902ca0e6c1cb839107121d643b8807d024e002406d930312d90d5e2869389022e044c286938901e201c405a81171a961ce439987350b6a16bc2d3839d07360e5c1c88389271a0d5c189810f02be03ac9ae896d015a02bc5b18c0504d2068405f8c11272e4e4c257929503fa18429cbc7370e6616e42da85af0b4e16fc2f086a309c211049cac41d07dd4e4e6a585b90b5e4e4620e83f286af4e24078839107120c742f783f327224d72164c2c906ae0dfa9aec071016a352c39c87330b6a0e741cb80eb18864d744b6539180e202d46a587390e6616e42da85af073a0e5c1c880eb12da02b45b18289255a10729c7c39707120ae42eb82bca71b143439a87330bd61b6a9c5c269063d4d7639987370e72306c16984f50e6a307419b855902ca352c39485b9073a0e6c09387730e821da43fb80e10b3e002403b935ca71301c405a87330e7216d41ce8397270e01c439987390712169c05a839d02b602dc54340ed80e202d40765385a70a4e1e075896ca70b1ccc39c83890b4e01c405a839d02b62a1c2da80bd017630440d0848509ba1a7c2e052a5890a129a3f2c391073607f439c873512aa185c3008d2c82574c0c3f240718e6a1ccc39c8c1d066e156439b8c1b0e520e5c1c880710e82210409592a50be60df437a8b630cbe0a32952d2a51a960782952c12b1a961ce4399839b07222554952820315f218049a7c03518bd4a960958d4b15b504ae001812a97a7135415886a4825701c43a0812b0cbe1ce43998145059b4a94602412b8e721ccc03887410b7221043b98735183a0cdc2ac87290b6a1bd42f9812b07ae1ccc39c839d072e16d4077896d015a2d8c2dc839b1a96024446f8bd3269e0b340ba802f15f104ae39987390b720e6c1ce8d4b0122237c39a8c1d0ab205942d7812a828b1ccc39c85b907360e746a5809111be21043b98735183a0cdc2ac81650e6e306c39485af0cc61bd42f98145025704ac0188c45883a25520a2c7390e6616d41ce8397015e0512166c7330e7216e41cd839d1a96024446f85b5072e309c006814581de25b2038c7330e7205946a58737183616e42da839d07361da4038896d09ea0b4c06f80090122237c039c00d07ae2f4a038c5b5073a0e5c07587330e6e1ce460d807105a2051456340718e661ce40388b6300e6304439987390e52209c39b8c1b09d616d41ce8397072203bc001828d0cbe1aba0a2c39d072e16d4064c01d01dd01ce39987390f5e1cd460e833702ca1cdc60d87290192032c54381a105920d641bf87330e721de40b28d4b0b7216d41ce839b072e03bc03988df011a013c6648c5d02320512039c7390e66092400e8ac680e31ebc3bc87690e6a1ccc39c8c1d066e05946a5873718361ca42dc839d07360b349c2896d270e166427584f318222f4c07680c901962a1c0d0835906fe0524027808d11be01c403940ed8b6a0e741cb80ea80e31ce439985b5072e0de41248071158e05240148a87019203b2039c7330e721cdc60d938709e62f4c2758c110b321da49c2896d059a1ebc3bc8735183a0cdc0b28d4b0e52311406480cb150e06841ac837f029209240398ac70052309a9c3c7330e6e1ce460d82cd0e6a) (ReplayFast.packedGroup 6 0xa600487350e66283c0b2865f0e6e307c0388729073a16e42da839712de03ac27983cd004a00a409488e1159600b4126846905a201fc095876109a61ffc609882f16bd13ce399873503c22d9432f8737183e01c43948bd508ca13cc2cd8acb04960b4435788291056204c32685f3117618049638be08b371ccc39a801d12dd04ae39a87330b6a16bc253812b180d125e0088acb02f206ca0f0c27316b504ae6648dbf092e37fa094c1e103ba1ce439a87330b7216bc1ce839b072204cc2cd824712aa185c094812b011a02440a587330256005c302874189a60342094c7390e6a04a44aa459b8b5e07841c8839d0266166c123839d072216bc09987390e6a255430b860118be18163008e01199a1ccc2da85af094e370424b89fb006a2bc22cdc1e103ba1ce439a85a7073a0e2412389550c2e180462f8dc107fa37c429d810f0e96057a123c5b90b5e105420e85e126d907861cd839103c2091c0fe41278ab20cdc37a812710921ffc3ba44619b62029470343e98b7216d4164c3d70771091e0bd8b5a83c3077412381ed03c225542da839d072e000c0bb80ef266107860f681e0848f0e442d7839d02660e6c2cd82030c0a4bec1cd83970712346c18985c1021a09c40e885d50ba20b040a5823683bb197c39b87350e6616bc1ce839b072e0e441c4813107d22044190831f252a07742ec8677035e09a40d082470386080c2f982c91ad21f6c0c089bc859301c439b87350e661ca4564899b15962a4c0b28559066e090c16486f517161eba123c5b90b5e1da47058601188907762d78391073a04c432f80710e721cd439987290eba1f9430b895508c218043b98c5f1a8e283c4d481dd0aae091c3a086f490230fa42dc85af0e7a204442085c10bd6177c20c48118e7a1afc32f8391071220442cd929506361d74420c5d91ad12046038895508c216bc1c8839d02621ce439a87330e52185c3008773141e26a42ab86ed048e1d064208741102219323f2c5b90b5e1d743b492e508311d760e285c08e8713ac50489df02062622275c74314b203dc5d8442f80e21cd43998a0f1412277c36285f71c390fa61f484eb085e16bc1c8839d02621ccc2dc875d0bc617bc20c89550fca180469487731c3a37c428e8a088fcb0fa43ae85e30e6e1cd433b8391073605ec101475d87d213ac21785af07220e7409880710e6a1ccc2dc839b0712073c0e885c10baa17642e882370e961d7494a81ed08322e3c4aa85f706ae283c60c80fd17711d762d785b9082a166a275c7350e6617b436e442f87d216bc2d385470bde15140e781d1085e0f941c8839d0262197c03887370e6a1ccc39485b90b6a0e6c1cb86750b82121420e85d9077217cc0f681af07ae007c27587e5141a283c4fa899b11f60cb422e824b02ce349c70b82f10eb91f9645f87e51a0e173468b48bf87360e5c1c8838918a6173462447e587360e5c1c88389023232f465647db98ba349c08c8cc889d71cdc39a87330e522ee45db89df17522a9427582d11b1510be1cd838907e2110421f85c10bb208da1f4c5af07220e7409887370e6a16e42d3839b085e1f9445f8547114e1f6c33b800302f60fa40488144917f10bc2d78391073a04c439b87350e6616e42d3839b0dba16fc2f585df0cea150c20c8201117d1f9621785af07220e7409887370e6a1ccc2dc85a707364a540fe87e50dba16fc2f585df0cea150c20c88bf890a05141de87ef803602423f2c39107364a540fe85af073a04c439c87350e66169c2a383e912aa185c3f286010ee626a21f4c5b90b5e0fa49b6841c8fb70e441cd81fd00e21cd43998bb915c617e43f28d2d07d24db2217c5af07220e7409887330b6a169c1c487db085e4a543f788bf1762277c07b8a5902b64dbc93c84a6917f0e441cd929503fa16bc1ce81310e6616e445f8a0915ee1d0c3f293250e96105245fc391073607f439a8733072e0e2407e8a0f13521b146cc8c6903ae35323f7c391073607f439a8733188e343c6988d0703ae2bec57b86c515c51f6e39a87330dbd10be2d78391073a04c439985b90736282c4538bb1085e023499288bf14b203dc6238c73005e01bc3f792c5185d10be39988a7176216bc1c8839d0262282c2da85a7072e0e242178d310e96347c28b8d2324f203ac0ad8cd9128e296405d80bd034236bc5d4474b8b7216bc511442f809e1ccc39a8bb9066e15645d8865f074e01c439485a7073a0e2407b8a5902b649e45418e090de21464288883f1bfa1d2c22087db174211742174a838b7216bc28e851b1bd6288e22083ef07ea27be2f0841c914f229c4f782f705f235da505c7350e66283c50489df0d8a229c4f7cd9905e636ca46fc7350e6616bc2d385470bbe1b723a4c7490efd229e6878d3105ea344a3f7c7350e662bec5118af726862b8a0a2c7390e6a255430b860102891dce6948c5f023233323b4c7390e6a178c308475d85a21d66967864c8e8703f407a8a828b370e6c1c88adb0405148639985211379166617c81be8a431cd43998b59169e4d1459044ef81fa34c2166c2f916410516399839b0722317c100812b825621fc01a88a6825700c401989a881db35a470982931b4d01c639c87330b5e0e741c88d4b00e204cc5054073872216bc1ce813280e3352c39987390b720e741cd839707220e2403880b501da024498188df12da))) (q (q (ReplayFast.packedGroup 6 0x173c2e986190a1a28240e087930f2a1fcc3d587d5107a0f841fb86c90bfa3342504c2e905ea369c459c39d0b5e0e5c1c8838904e20b040a588b300c91fc63f88dee91674cb408647f18e721ccc320841f0fca173c2e983910712385c45987f11412296418e8a9384ca1062541c4b1075929be2dc85b5079929661cb8389128e26a615d80ed135128262df87390e6a183c30883f703a64bc24facd6b1c360a4c6d449a98e6a06845b486c116d51fc617489a107c61f543f987930fe1268636386c50051251e1cb838904e204540a582c0916716fc39c87350a1a0f8c3ea87f30f261fc417481bf115b074c30888ac8fe3174c2e785bf0e721cd43f8860f0c220fdc0e992f105ea16bc1cb83891b4e09c4160814b021a01243b947f18fe206fc456ce0b03b6076462e80051a891fc617a84199c16369c2e18e110b8e4a546a24131826210646c4452189d62fd4217c6c317e5106670b84190b5e169c2a3839107120c841cd842f0bb2175411889df115a13be3848e12885f385c20c85af0b4e151c1c88389064216e4227842f26ee13aa20ccdef0b5e169c2a38e170c320e441c483210e721cd421781c10f261fcc3ea8d270a3a0f845d58baf07ee17dc6684131826236220dbc8bf0e664b2c3618bf4826308141c88389064216fc39c8735026210640db860f0c220fdc98881d30a421f543f9879313ea06fa20cc5af0b4e151c6fe8d1f1bea0be410488bf1ac2283427541b7826216bc2d3854707220e2419085b9083206dc21784ef041222fc2758841089d13be39c87351c3222cc56f8bab0bf22eba275c7350e662e6c5d086c1173d10be17c8d26836f1064098820507220e241908ca31c4608246ba85d9141a4cec3f88067007e06da20cc391073612e410041318b7e1ce439a81310832183c02486108833081439c87330c82107c1c88389064216e42d784eb082606de2d785a70a8e06dc70b84ef1bde106421744ef8e6a25545cb86c11729106639c84190a3a2eac2fd8e0a836f16bc2d38547036e385c17c8d1f1a52345c1fd89a912a913ae0988391073612e600281fe885f4bc40df87930fe61f541f1851d083334a41fd8d168263081439c87330c821f942d785bf0e6a16e40988357882a183a098c5af07220e7409885a70a8e0e2419087390e6a16e41cd8201083210bc1ab81b7097213bc36084eb17662e5c2fd8df089df1ce44eb8bab172a17ec9a744eb8e6a251c3608b96897331a40ed8e1c86af16e42d784190b4e151c39a835715be2b8456e89470d8237f21abc5b90b5e10641c8839d0262169c2a384b906ae282417c8dfc897326a457384ef134110be2dc85af08320e441ce81310b4e151c1c483210e6612e44aa842f00ba13ac1ab4a319b7638624efc73300522d3c3628b208cc31cdc39980290cc22d5a45ac61b116a014c51848ad8e6a388c45689de94471ccc57685b907b216bc20c873915ca2bac568861d137128362dc85a70ba617642274a0b87fe076c470494787b20d5c28e894694130f641ab82f9128d27d669382f91c2d277e58c86c1163d26e663183ff1c3126a656e86c715cd0d5e1ab8d28928f31a41ff8e1c91c34b340df452187b216bc2d3854707c20f7c4598521117f188430f80708a431ce4290861b163626e436384ee916734ac28e8e22915b34ac17c8e22905322b446680571111204e409889100ae22ca409c05300aa28ba3f8cc690b7e1ce439a85b90b5e184420c8e1d07fe1fc2408c7390e6629c4537861d14551fc64aa87390e6a2f5c30d8ae50bf22f623f2c5bf0b72169c3bf85d108a11f6e5918bc50c3a2f023d7ca2911811dfe39c873307360e24320863b0ba608ba3bac165015e0b3c0704773868e19a23b6c73126991da612c808c8ec34a14405475f8b121c9a3aecb0f24ee2d1a1e9c2a904e20d9c06743d187a216cc1e9474b88e615742de464b8e62192a379c6730aca1c0a334c16d026518160e1931a808315ac0b68041026518061cf827b03f9166e19b86f28a3f167c9b4814885a3051c28f87f10efd07862cf875f01b900a61c883970b5e16d41ce87330e6a00a42cd84af05a207846038133141e02cc5b28003051907862cd802919a6000c0f0459b8e661cd41ce85b5072e166c077896e8b371ccc39a85b907360e74168809126b22382168c001000a0b42279ce0d041235a225cc5b90b5e0e6c1c882010832051224bd261030d100610e81d0878717546db42d180521cd4399839d0b6a16bc1cb8391051a03bc0f084af16ca25bc66980b1180d078601487350e661cdc60f85b50b5e0e5c1c8828d095e2d943348c06825714ec26c41258ffe1d8203dc24d08d201ea014c7350e660e742da85af072e0e440148133024a03bc4b7812b17aa30f4006803b11c104ae1ce83910b5e00a44198132824b0e442d7839d0052000409940298e661cd40f08b65073a16e42da839b072e00a407783d712de2f5424b8c3c8053000409587350e661cdc60f802909ea0b4c0048a0f02ca197c39486af105e1ffc3b680df016a20a441587f91b7e33240f08b650b7216d42d38397072204a462e83cd1bae04945ea83c30b3e12e43ad8c13034e138492e828882571cd43998737183e197c01482d309ea1ca435788291056204c6df80710b7216d42d78acb049600040948c5d079a375c5ea83c30c9a17cc200841d17c1) (ReplayFast.packedGroup 6 0xb343f7812b0bb2175c099828f03220ab427089a91c2e187c2fb48259c0e12d467f461f8b4e16d427087331bae384c67b8709097601c45a5868b0c3e2094590c7cb075917de702809f19f504ce09585d70bb20b3402085f7026626a45ea88ad99ee027c6ff4133873a16d42d785a707221364270853b0296033c087937d026517f62538675051917de09585d70bb20b345b380410b7e1ccc2dc85b50b4e0e6c1c48ca3193208d464f845719121c241fa853b192213642598685117e2fb2095c7ef059a2d9c020839b071208c40958c930baa16fc22085fd07e904ae1cd838916ce08c416687ef008204ac64985f705621a7c4d484f31c2e22b47064aa599be12d46b248ad8e721cd43998dd719ee37fc25a8b4b168a2d2430d86c3037517de1cd8389046216fc39b87330b6a169c35282710eba12c417484db0a760fd420f84f3037716fc39c87351bae0eb43e288370f1e22b40dd412b87360e245b38231059a01041ce85b90b6a169c1cb812b058217dc0a58063100613645cf80d0900714ec99745f78b7e1ccc2dc85b50b4e328c64c8c79193e115c64482090e120fd429d8c9109b212cc5a5412b87360e245b38231059a01042da85a7100604ac3ae84e1154a17dc3428cff172e26a629d848e8bef169c2da84e10e6626a49bc88bf04121c2466f85f709762fb41f2848f013e496a552c5a70b6a138439a8ddd1ade388467d84bb052e06845c486c1170a14ec04f8e04825716fc2dc85b50b4e326463c8c9f08ae0824342812b07e9200e2da85a71946200c712868509c21d760a5875d00c51fbe1668b67008216fc1ce85b90b6a169c1cd839707122a942ec85d504620aec5908b6d08820fd41f88ae100ce14ec26e87ee96db0e241cb82bb193231e464f8c810e122dca590c5d50bb216fc2da85a71946200c71284410d0a0fd4570853b09b92a961c88389063a0b345b38733072e2ee42eb8e17154a064415e8b6d1932327c6408bd90e120bd45904aa580822d9c166839107120c745dc8e170bae16d42d38bd717e62a941cd8389046a2e7464f4bf380822d9c166839107120c745dc8e1717ae175c2da85a717b22a9655284d917aa2f865738e1297b316e42d3845719020bd458d4bd78bae16d42d38c9915d62a9426c8bd58296035a5b6c39d0b5e0e445b64bb980822d9c166839107120c741cd82311c2e2e8639a87331b4e13cc17a8b21163e1b0458c853b26e52e762da85a70e121a1409589de971f052c08a4aa58a762a925b6c14b021a4cb40314aeb9c4216d42d384e115d52c6e45f87390e662e7430e8ba0962716fc1ce85b90b5e169c1cd838908820fd41f8806700d615140ad84d30fdf0ee401f87ee859b0e441c4832116ce1ccc2da85a7059a17642eb8e171c1a349c7098dd70e120be465c8271055a138467b84bb17512a0e3ca86cb0f5620f2166c39107120c845b387390e6e1ccc1cd8231059a175470b8e0d1a4e13cc6b48dd705f207045b58b2116361e3c147861b106e1a943e28a82859b0e6c1c48b6704620e4419082cd1c2d2c1e1478270859b1ccc7068d2709e6384c38482cc8bef01c401485bf0e721cd430789550bee4cf24fac389072e0aec2df87390e6a1ccc5908b1f16362c1c3608b1907ca183c58985f713e92c7639c87370e662c545908b1d16362c1c341861b1c412d9e6c485d30ba2173c02085bf0e721ccc2da85a71926111c32083f5040a2d9c5b6853b11661364174810b171e35945da8bb7813e337a5dac39d0b720e6c0688065173f4df45cdc01701212e5e04f8e06971f16d42d384d91c264a0c0c4828f052e035c67b4b6d888e2d9c2e987390e661904102839107120c84138828f1ad22dae70b8d2705f249fa5b3c5bf088e0fd465c853b26e92d966d980a51c112d8e68580a11aa92b8e9458293052e3392020c0411b111d761ce85b5072e033c00b80ee808301046f741319bf6373c39985b50b4e2b8467784e109762d2a020c131008216e42d3839b07121d742eb85d50462113c5718e1726ee2be639a873316762ce4578c6c30d824b0a571c5d709e5200e71182091ae91d76098804119261d742ec8a0d15c6384c578819115f209c417481c10f1e20dc4018e1716bf38349bb8b238e12189257cc39107120c745918ae726762be46d94b2382960194587c5af0722043457dc03b0cd12be66f385b50b4e13846818af789760a545bb4af1941a17643998e171c1a1c249bb8b3a8d0b1cdc399868495c7176439985b50b4e081457084e115c6384c70688bf0e122db45f64aed897633da575cddd19f636b425d82f5052a2d9a573ce0d19ee369c384936295c7169c2da84e10e721ccc7118e251bce4cec68184bb15b72fb430e8be68ebb2b6c09846858eba1a14341868116191a1639987370eba06843428b4a95c3052c0354adb80822b6c70b4add83a6184256dc5bf0e721cd42dc85af1c2638343848a0904ca1064307861100921052568c7d10c4a2b2641b880294130e5c1c482bb01da06824d4ce21041235c23f8d2bb031117f6035810b116501066f787f10c7208143f285cf0ba6385c2fe8a0903821e3c41b87831352099410285bf0e721cd41c88e131ad210640c482970c1e33dc0a580650082043a4d4c39707220e2418e89a8954b16d42d3848f022a052c2704a59981a1b0c60745fd8fca1fc410286391c2e)) (q (ReplayFast.packedGroup 6 0x5ec137459d87360e5c0e182690b3a05f245dc041009e0e741388313264a035a1d8c1eb0c7222cc1ab85b50b4e13641cb838905820ec2459c5bf0e6a1ccc18a86dc87632fec2df92ad04e21ce439a85af0b4e0c4c0e1854525ba0ec456c8b8717122e142fc8c5f1c390ec62d385af0a8a1ccc1d88a0d18be303a0f5c5bf06ae4ab4020804f0e721ccc2dc85af0b4e07340e892d90c8207ac18984510a8a4e421abc5a70082013c2df85af07360e241ab8205046e18e445d81cf062a0c4c2a292dd16560a3c45980411bae35a456d8dee96570e74020804f264a169c2da84d901ae2fec0208d6919ee37bc14b8dd715b710a43f84a0d8b4e16bc2a2873707621a0c62f8c0a91770e6c020804f07120d5c11b82050b6a169c26c81c3267209c414788bb0a1a22cc39b87351ad237fc6a281890f121fcc3ee8483092219d42e58e10917722cc52c8e169167307c6eb4803896638221d8cd75052e340a1abc5bf03a20c4c5eb41dd9bba12cc7024049885237d2020c5bf0e6a1ccc02080490dba0c5418c81dd1902028463941dd8e6616fc39a80490db607742ec85d300820e742dc839b043a07341d88539141a0d5c033800303d602421d8c04100921ccc2df87350dba0c6418a8b2a809307742eb85d90ba601042df85b90b4e0e5c1c883890092324c10e81cd03a20c7c1d888b3057a052c57080631006113a459c5d70bb2174c2da85a703261d740bb84e113520d5a1d8c04907220e242df804103ba324c10e81d1063e175c2ec85b50b4e0e5c26c83b1104b0af430fc14b01a22e6c03143b183ba01246498041043a16fc0e685d903a20e441c4831f0bae16d42d384d90ba6064c5ea817717c2306a024cc93076207742eb85d90ba601042df87370e6a16e42da85a7043a07340e88313172e113c02483e52652187c156826909c219dc9534771807a080a30fc39704da064c45d89a6809316e40ee85d30b4e1764020821d0b7e07441898b97089e07342d783f3009210745f280408763077402085bf0b5e169c1d88545062617f60e8819104e10ec60ee85d70bb216d42d384d90ba61ccc2dc83b11946322464c8457193e324456d87090966303a1d8c1dd0082087470b85fd055a0a3c2eb85d90ba6187c70641dd808216fc39a873316c620942ea85d10b5e169c1cb838903ba0aec5b688b31626122c24783b107721dc42208bd50a8d1dc61c483970576251a1d8c5b50b5e0ec41f480030ee12c4e2ea8389072e0aec2e884d3128f2f8470b48b38baa118445985d116ca1c2457148b38baa28220eec8250baa01042df85b90b6a16bc2d3839b072e0e441c48947199a22cc2a38bdf03ba328c2208b1307e2311c16084d307720f5c6e580031821311e2df87390e6a0e742dc85af0b4e0e2413881c30c2233440ad8065007e10725efc8251083175470941dd988e251c2d785a7008220944598547199a1c2464988b30baa16fc2da85af072e0e242208b1307e2210416084d309160ee441981dd095d21062df87390e6a09c40d081c30c2221046688c62916717442df839b07120c4c4598bde99a30e742da839709a6035496380ee916717542df839707120c4c0e8827111660b041da806101a201cc0864ccd8baa17442df85af0b4e0e6c1c485450a820c4c0e88237088222ca4a3c9471c2e209424784d3188e17541cb8389058232f67098c698e1206846b48c63852e33da4a3c041104a17442ea8bd70b7e0e6c1c4831303a2251c11b4c5f98a64d546914c538a36145c68f4c47904a31162e88e0c96db2db46514c158e721cd40388c150d862eaa412c0410b7e1cd4399882516c71b7418a83190e7a2d8a621c3ad0c4620143e348258082209461eca9317cb16fc5d4d2ad26a10d5e2df87390e6a16e42d785a707360e442278067007a0d5c10147db8e721ccc3ed4ba78e6a1ccc5f58bed0d822f9252cc7350e6629644d08ba90d822e9a217c7350c4a13ac4d0842e985f381425a8cfa984f2fcc1d6482197b21f1a402c8211009307e2598dfe8beb37746f38de31bb21c2401485f500e1306e1cd839707220e246a685cd1b95306638486ca982f35242e68dc2982317346a64bb58a3a0f8a52cc7350e6629645d24825992620945da937497374df41ce85b907362e6a039d37d00e52ed639b873319722ed435284d5173d2ed62e785b90b4e1a7c9c789a90296113c5da4bfd8d86385a412c8250bb52fce3e3870917b320844028624904b0e2464980410b7e0e4411281d117b20c7a25bc825096e378a412cbf310492f661c4839705761d745cfcda7013a33da56dc5bf0a1a145c1fa8c8c8fdf2ff459b861d17ed0b3639c873315b62cc2020cd8900821fbc1668c93173e2f625fdcbf3096f374c25b8cea97e712cc25d8cf28bfb1cdc39a85b50b5e0e5c1c8826d032605e42fe4bd98e6616fc39a86dd062e2f5e6ff80a31a4d2ee615680d6973f1ccc2df87350dba0c5c2ec85d30db6143417485b90b4e14e42278b97040a2e766f7937725852e5e1ce85a707360e5c1c4806b00ce056c156826d032605e400c81b2859b1ccc2df8735059a01023f7c7ef00812d9e3428e1295c738140528dac8fdf17dc39985bf0e6a1b7418b873d1ad117de39985bf0e6a0b3636d86dd07220e2418d853d26e904ce5718cdf25160a546aa412b9922029464040419b122d9c02085b50b4e) (q (ReplayFast.packedGroup 6 0x744020804f0e721ccc2dc85a70bb6190420f8451187a17f46b4466183d616fc39a87330a721b6a2fec67f05d207ac39b8735268226a42588dd71b4e03b41d685fd0f8a20dc3cc826704e619dc3338e108bfb0eb434487c90907202441143b184d219dc25742cd873a16e41cd803d011907ae0f585d51c2617f41d8804103d617642e88483109e0b34258804f07120e6c11b87370e660ee441986610f1600a45ab812926951e2e39c87370d02186c5a846618e6e1ccc59d8681166d17f61d8804103d617642e88483109e0b34258804f07120e6c11b85d50b7e1cd4399841f1ad2384c6c48685051e06243c587830f5620dc406878f0c4a2b5438482e916e1120e2df8041009e07ac2ec83890736174411b81d1059a12c42ea87370e6a0e5c1d88d69041a384c34282bb04d222cc33b8e171c221c2433042cd808207ac2ec85d1059a213c0278389073608dc2ea85bf0e6a1ccc2da85af0b4e17f41da84dd1ad238347098d89090610ac6f783f50f2a1b7470b85450e122e8413880cd161e1f723cac50d1b120ba439e8ad50a7e1e5470b87ab0e1220f436544838baa384c2e88e0d0bb235a4020804f07120e6c11b85bf0e6e1cd4399839716762cdc38486831c2e120c58445fd8082013c2ec83890736174411b85d50b7e1cd43998397169635a47068e130e121a1470b848389060aea166c2cd083e16fc02083b1085637bc6ff83f50bfa02946d345fd83d617644598ccc876331140f542cd8b7e010402781eb0bb20e241cd85d1046e07442ea8733059a31146b48e13041a2cec3848b911c2d0b36020804f0bb20e241cd85d1046e17543998397076a35a47068e13041a1a145a582bb0e1222cc70b41eb83d6175c1ab804103d6174c2d3804f0b6a175c26c839b07120ec411a85a70b72010402785d308ae251c2e982cd1c190ec62da85a703d6175c26c8041009e16fc39a8733073a16bc1d886dd0db60c642a1932506ae17f213ac39707220a2439c87370e6a2fdc5fc8b610cca09d23eec8b700a628ca2fec5bf0b4e16e4020804f0ba6115c1f885d70e721cd42fe8191038618444a3888e8bfb010402785bf039a1f74947880314d6014446843b183d6175c1ab81eb076216d42d385d709b216e4020804f0ba6115c2fe89479c1a10b46eb45fd8e6a1ccc5cc8bed17fa2faa1d8c1eb0bae0d5c1d841dd83ba38821d8c3b107220e2418f85b50b4e07ac2eb84d90b72010402785d308ae16fc39c87350bfa06440e18611111e01241fa810b01ae251a447c7370e662fb45f48b77154a1a0c70d45fd87620e441c4831f0b6a169c0f585d709b216e4020804f0ba6115c2df81cd0bfa01241f883f5251e042c3ee880380aa015c44745fd859a2b8a1d8c1eb0b7e17f445985b50b4e07ac2eb84d90b72010402785d308ae16fc39c87350b5e0c4c2a292dd00922cac40181c30c220d5c1d88aa51c39200e2da85a709b21cd43998aff16762ce459986c110052cae2d385af0a8a16d426c87390e6e1ccc1028aff1006317c5f88bef17ea1a0430e8e2095ff0b341d88e2295d316fc39a873307220e2418e831b0a7e1b6a401cde71006389256bcb851ae107ae0f59374954b1ce439a8be717d617e457443579bae307c70941eb83d6173c1ab8aa509621a7c13882e915ae375c020842d1c192b5e020884f03763622552c04103d6173c1ab884f009e0e241cd82370b4e16e422b85bf0e6e1cd439986a5051e0ac43ee8aa503121e0c41b878f15ae1b7457f8b2b1bad2bfe39a873316762ce45fe8b1495af01042e785a70b72013c22b87330e6e1a9415887dd05d2497c1348ad715fe2cac56a8d7e965710b46174ad795aa364239ec39107121cf41904aa5954a35723eec7390e662cc45a28b4b0c3638321abc041009e0e241cd81eb0b9e08dc2d385b908ae16fc2d788b303a20c4c2a292dd00921f7456b404986ae01246ee4ad78b4e16bc2a28b3318be385a3eec5a70b5e15142dc804f08ae1ce4399877f1aba35bc6b28d75085a314c93e477f841a3832241c6dd062e1cf20f5c1eb1c2510be189827087631cd439985af0b4e2fb45f58ba70d8615141898b9883d716d42d384d90082013c2df87390e6a16e41cd838903d608bc3bf8457109e1a14147848303ba2db45c292ab0f161e0c3d58837101a1e3c56a81bd05d2074c308935707624a54217842d15ad10be39c8735166a17e459c43b196da01040de85bf0e721cd40e9861126ae076439986dd0b5e169c1cd839707220e241d88d4d0a820d5c21744838d0a0a3c2d385b90082013c22b85bf0e721cdc39a873316622d145a58b49168e186c6b78ddd1c0a062421487891bea1fcc1fa87dd0a1a120c24886630cea387a427c84f040e08346c7484f909e354a3bfc1eb0082013c2da85a709b216fc3f2877f083e2d8c595828f16ca2db45c2820703121e243c187f3106e1d5c3c7805b026a0ec45c3c39d0b6a0e5c00180ef01a10ec65b685bf0e721cd41d8861126ae06f40ec8d41096634f25c2cd5d096635925b6cd85096635fa5b2c0411bae35a456c87f096c707ac2da85a709b20e5c1c482c116570e6c1c48041009e08bc3428ad99ad2081c6c448bb875a1676940878e876316fc39c873507360e440ff81fd081a183a0f5c1eb0bb50d5e215842d1b9d07ae1ab85bf0b6a169c26c81eb076222ec2ce81cf141b) (ReplayFast.packedGroup 6 0x169c22786bf07220e245d38a59009222fc213831f191a37ec10e87090261091e2d785a70d7e15042da84d915ae35842138ba683bb091c039c1eb0bde0774039841883bb16bc2d386bf0bde15042f185b509b206ec39c87351c0a077470c8df514b2145c0e28c09181a17e457944b7843a066a039c5b50b4e136435f81bb00820e742dc85af089e150427584b7055a066c06b80d5043a4c941898073022513ae2d785a70d7e15043998ba714b2109c1898dfb18be1c2460744199ad206de0db8419008205fc954937484eb13ac4d08520848f06ec57141b7808217042f68e171bae1cdc20c80410e661a8c15886a10b6a169c26d85c10bea0c4c13a85b9037617bc22785e30e6a4ddc705824716364b2c0db86e7090a4dc22fac1bb008210642e085ef0bc617b41f48dd70b5e169c2a385b9089e1cdc39980410d461cd42fa867704d2349c6f793770a3a14822fac5f5048e4b2c70586e71c2117d621392748a431cd43998520883305fc0dd87390e6e16e42d38397071207ac2f685e30bde17d422785f7057610646fe8e231b66389499d8a0905262de42fe4419883217de0f585e3152510661f48e1302fe1c2450443e9837638320dbc9a1036d09d60dd85e31461091e02087370e661a8c350828f09621fc20f5c0410b8106ee02092e2828b4b7c0c441178fe61d5a076c4bb0759031e93d86a280830e6c1cb80c70082176433e4041818e07ac020804f0b7e1ce439a85b90b5e169c1f485d3031a115c0dd878b0d12012407681a702ee00143089353082a1f6c5dd89b91be903b62d385b90082013c1f485d308ae031c0c7818d0b7e07ac0dd878b0092175c08b80ed0bee091c3bf82cd0e721cd42d7839b072e0e4468d81b3000210546f7827503fa19a430781450c3a386451192891b1d091e6ca8e210416199a0ddc391071203b408b85f7063a169c2dc8041009e0fa42e98457018e063c0c685d7073a16d41cb9325114e2c7458d8d8f1c462bac064c0c9019d045e2d385b90082013c1f485d308ae031c0c681eb0b7e16bc1cd8397072207340dd878b02ee06cc0008415022d06ee65c80ed818e010402785bf0e721cd42dc85a707360e5c1c881bb07d217642eb818d031e115c1368179036600740008c3d03fa184412383f1009203b420c8c171b12082c3bf866681db169c2dc804f08ae0e742da9325019e1384447866101da3882330c39d009e4c9440880ed1a5e04dc67f44198b7e1cd439983170db90fa63ad80c6876329c402888d48377031c1cd83970ba619f2076c7370e6603b46e381a081db1a043438b7a818f03b42ec80410ba6031c2df87350e6606ec36e86db0cc20ba42868d891c1a082c5ce41bb81da0e6c06383890082013c2e982350bb2169c2dc84570bae1ccc0dd8e0d128e384c70b8709167506ee07685d3018e01046c4820b1c1903b606381eb0082013c1cd8397071208bc0dd85f701da17442ea8b13109e0aec5b340ed808203b442785a70b72013c22b839b071208bc0f585bf0e6a1ccc1d8878b00921e3459d43b187220e2418e804101da213c2d385b9009e115c1cd822f114e251c58a40ed87360e24020804f045e1ce439983970b9e19041d88d6915b2375c07682bb083e1fc425886848377031c1cd83890082013c11781eb0b7e1ce439a8265037617442ea884f1ad23624709932b0f2a0a3c0c48783106e1e3c20c8add037906ee06381eb0082013c2df85b90b4e06ec22b83e90f16169c2dc8041009e115c399839b071208bc427804916761cd43c6cb390f5635a2333cdfb1c4a2be46ca43e9808206ec063804f07360e241178666837707ac063839b07120104027822f0e721ccc32087e51ad2362456c841f0cc20fa44d484b116ca06ec39ec28f05d209c21f4cd890e7a2c1c5b543b187360e24020804f045e1ce439985cf0c821f946ca8d711b622ba433082071c4a0bd44fa42cd873a16e41cd878c818f07ac020804f0b7e1cd439985b90b4e0ec42e985d90bae115c61e8e13128e369c0638205032232a43c582cd1c2e0c6436e42cd9c1a375c38483e916bd031e1d885d90b4e16e4020804f0ba6115c61e85d71c26251c3448e0d0b7e1ccc0e681d10fb632e418c8e170e122adc59d879903260b3446a805126b62044063802a8f334e3c57343e98342202c3e583e88d13176453743b19ad20104027838907360ec411b85cf1c2607ac2df8041009e0e241cd83b1046e17442e78639040a1cdc1cb8c3d0576375c50480ed0bfa10a46f7878b197117f634487f087d31cdc3998ddf07590ec61d888411ad217f41d885bf03a207ac020804f0e6a1ccc2dc85a70f324d041f484570f16012459d8b390f57010402481eb0b7e4cac39b87330bb6375c7068e171bde1b041f187d1106e1f143c183ad255612c414786a48f3316fc1d881d106260fa4333c5a70b7201040278457073a4c940f587370e66176c70689471a4e204409b8bd319ed17f66b48041041a0ec470683e98b9e384a1d8c1eb0b7e199c2fe83b10f2a4cac6b443b18cfe0e5c1c482c1057607ac26985bf03a20104027839d06264c941d883e88f2b17440f5868509a638346348e16876307ac39b87350b6a16bc1da848b07621a123c5c53b07e91dfe58487370e662cec3418b368d131a045bd46679ad201042fe85d10efd0fa606883b9003e0fa22fec67f0b7e))))) (q (q (q (ReplayFast.packedGroup 6 0x4cc94b8274894b01042dc85b5072e0e2415d82bd032e09d42698a9d077909d601486bf07220e2418e87370e6616e42da85af0b4e12942a08663117e09d422a8b8f114d1fbe384867f09e60e5c1c487ef05760af435f839107120c7402087330b7216d42d785a7032e069c1eb83bd019a134c2a08115114f229c62f8bb08fdf010433f87090cd638440cd85c916e119ae2798129000a346a15cc39709e64d841c486b7057205fc1e1866b24b2368a335c0a5013e339230dc61b0e721cdc39987ee8cc7198c5808b3e8cc7198c3358b0296e335641cb838905762dcc6ce4b57863207425a6c6c316992c063328b008fb70e6c1cb839107124b243ed8d5096a336441058c9a95f30c4c0e847db8416082463c477d87ee185a30dc8bf0e721cdc3998b510c362d5a279cdd703d637bc02084f30ed34bd470b44f38b6a16e41e68b6b0b4e07ac2278b6d0fb61da49a98049084e2be4279877d0416069c6498da126912db65b58e0c9653178420683f08efb01040cb877c83d717840f547db8e721ccc3ed88bf164e186c5944b6b80821ce43998b678bba18f231dc5dd0c752d9616d868096c7156c2a34b61818e08d4128819896bf0dc40ae4b47990632142de4b458a7a123259ac26f04da0ba41479270966301ac595c065163b094c0484b1b884e0f7a58accf719ea0e7a589c0d7161f033c27e80ee960f2e2c98a45fb900a1f4c3c8842b041617ec0de4aff812a026c7c04af38ff217147f88097012a2b5c8e6879921d52bb629e848e95d7056c0354ae98682093c1cf4ae78ba20eea571cc5918ae0e7a56ecd231a420e7a56cc6730dc12b5e2e285c324252a9626c80d087ff0ffc1fd8ec6952709fc3f24a6f812e3a82535c4830f0d296606784fd09b128c698986ae944717149024a09814643aa4fac3c51cad26e6130847d0cb9251e23783ba91ab4c3c38848d1850609b245ac5c51e9522ce00183d6911f029404c8fb8909f0aec067481190221f5a2fdc3df0bf6188a421c6e10dba0dbc35e42c38dc61b6c19f8688857f0b0c1c182be908302547d242d18aee0b4241ec0931f4120ee292852f0b7920de370868907021a1239dc4270e7649a2415c0a522592096087816d025a16f2411c1170f25205e14b818890231cfc0de4809841606f2401c2070311200693781bc8fff0ba408647fb8b8e171488547f98b8e171489e47f781323eaa3fac20703791fce214929b07bd1fae0a580628fcb0c0413747e38336065c0a787d985ae0af23eac30506220e7a3e7c56d069619a23e2c5d3042e1ee60d181968f6f0db40af47b580de00da121c2430f611ece01b87510f251eb611581968f570ab413847a7855a4cfa3d0c5e525cd1e661418797862e09ba3cac5c7232d1e3621483ac8f0719242cfc8150b3d0b460b182d08c030d04300477f8c4222d23bec04924c91dd63968d8a8ee70594969412782ca049a3b6d31d262d1da60248d888ecb13c43ba459b8e5a166a1bec72f06f91d7e16e92f88d5f1cbc35746ad8e5e1ab2387c72b0e1d1c4639587108d571cbc35546ef8e5a1bba03fc16900fd1936398864c81c3059c07040dd82ce037206fc16701bd1bc639686f08deb1cb437a46ed8e5a1bb2324c7310c911d6e3ff87ce8eaf1ffc3be47518fe61d423a7c8170f2d1c9e41587ea8e4b20ac3f1472390561e82053c843014d1c8642187d88e3f210c3d34707906e1d3a2cfc7fb0b3d1c163fc859e8e071fdc2cf47018fea167a1bfc7b506fd1bce3d9837e814f1d94053414782c6051a03ec16900f905260b1814888cb11943b64045808a1dca35ec7330ebd1aee39a86f28d7305c43b446058676181203dc16900f512a639884a88c87001432146b780824d7a350c473263102460b88090811705c4045408f82e2023a097c16d025d02360b8808c82bf05ac0af415b82d6056a32dc7390cb5196639c86588caf1ce432b40ef82de03ba074c16f01d103ae0b780ea8d131cd438346878e6e1af2342c7330e4d1a0639b86ba8ccf1cdc35c46618e6e1ada0acc16b02b105760b5815c8bfb1ccc39245f98e661c8a2fbc7330e4117d6399871e8a431cd438244618e6a1c0a22cc7350e01114e1a3931088330dfc2cf88010f6d0fa62e3923a873b1eb41bf435786fe1ee43db423982960192119c5d108960efa0eec08100c506ee2598517253906de22c85a508a5031e1198385047101266eb81b700821cdc3998049018e1a8426a8b9f270635a2095c21d00d5031e02480c726e903261fa810b00d5031e02087370e6616d42d380c68093012402092ff1c2d012602485ef03d501260248da7012e3322039c3e30d9620ec3ea4049836e01cc1f485b90376169c2278d690d7e16d40648271055a1384095804903ba2bb470942478bc607c40e740498092109c64641dd8e6a1ccc5f58b990d862fb2098c1b30032018a095c041073a16e41cd821d00ce07240cb803d00320242064c041073a16d42d785a7072e0e241898547091e138415684b70332057406440738d7e06dc0dd85b90b6a16bc2d384d900e6077409585ef089e15041238357026104ae1ab807303ba10642da85a709b206ec2dc846103a2087409544618b6a169c26c86bf037616e41c88389063e1484095c45702561c24230412b8e662fb4216812a8a4301041cb8389043a209425b44eb843a2b82098c5b90376) (ReplayFast.packedGroup 6 0x2ece1b785f897630da42fc4b578b0a2d5a5d4c1ed0c292d7e2c88b5e974f198c3784ba18bd207325cfc5ef160207341b2825106492e762b586689737159c3344b9989ee13825cbc5e107e21844202865a9723174c115819a9713475c1e291cc883711ac22a4417883616b420b4b87804603ba5c2c4fb0d0d2dee17180ce96f306ac0c94b778bb2066a59fc21d0bd2174c59f840096e714e42474b7183a20cec0e64b6d89162dae5b1848e96b7087c0e646458bd2174c3224b5789f21d2a5a8c42b07c5201e2418806969f157420a424783e2091c0268109867a04240974b4d8bde2d1e2ec81d1167f065c0e6836305ae2bea58fc1d115f60732582c36d019a16440af4b0388561d4e1f1875300b52c062f781ce95f7095c19d832495d3065c0c985bf153b0d8c0e843a182d605bc1d04a8382d605b4189810c944305c40b58a1d843a018a4efc31d021927763088613068a15a423049a18c6211bc32d844f036e09842ca80628c6311bc31882550cb525de2ec83ba92ab16fc30a88e78c22237e23a865a8e0f13dc06cc58d073d0056940870724d60eac00a81870962036414780d4917f17347d548b386ce162c085815a8ee309643b848ad8122229e12981cc907713ec340483389aa122a412c2e50d0d207e2c7836f0d3a17e2408c5ef03a2073419d825904051fbe28482e701dd1f7628480ea8fb714e41f947d5839a0d940e747bf8aba158c246402980522ba23bec02910491da6014883a8ebf00a43ea474b80521d2a300c0290c011d76014875e8b7b00a498f439f805216f2192c029073d0c8e19183810649195e32d865704aa1ce60f381cc8e6f00a40e681970336079c16b839e8e6b0f6c540473381ee2772394c5e70b811ade22083f48cd7160c1b093228ccb0d843884643800a080231dc58306c2106230fc983017623ca30dc977017a239a2dcc53d021d16d64b88a2101fa28722d7c05300a20df22d3c5ed0632073a014c0291c1617146df44f385f20702277c51d25611376196841889af17b45ab44a589ae0aea1edcbaf01ea281a1e1c51d05f24b0a1d0c2ad019d0e6e9898704872f14ec1f943919046016a0f5ca4f147602fc48041338852032e95f83de80930a4c3f8402983d600a46f74041a5820f7a014c3c30092032c0148041083e08146c48dbf074217341be8d4503a6190a020c0cb078201041dd404987360124065839102664d4c00092c4826707ac39c87350b7216bc30b8415019600049a940cb80820f0c1cb8133083e032c1dd4133a55e07ac6f783c31b1204cc3df8dbf0e721cdc39a867509220e941fb83fd0b9a185c62e81f91a8904ce01482050e721cd43c887d3037a04cc1ef439787b607ac20f839726ed0f6e1e18d8903d637bc01482050e721cd41ed86110c1e074c1fb837c87b716d42dc83cd078636240f58def0052081439a87330b4e17742ef844f1c2e2f145788bc28787178c5d443b1883e1fc21cbc0410e721ccc31d43898bba17021bec81107bd032e0f580ca859b04dc02d428b8036019213aca83038100a60f58028834308340c24029808200a4094c5e30b8101c62f181f1039900a601480410ed100a65b684f3008216e45b585a7005201c422a80cb077500a601486bf0e721cd41c883890642237c09489a10d822ecc30e8b1e82531cd460a861d04ea2c62038c4f300e2018c0a58129078622b2099c1d30ef904a6277802880e316e41cd8070805316e41cd802900e301c49a48003012101c639c87350c3d00a635f838907220a2c19084f316d604cc0148071078616d42d780630296042c246812916b612ba094c04104d2066c65e407187860e2417480410b72169c22a929102be01c4134819b03420b340948c79193e0a5c63740718b4e0e240af80410b720e6c1cb826d051e0b040cb83bb077e12c40388129004e023a094c73302521f7459d41298e6622fc1d840718e6e1cd42dc85b50b5e169c63e8c9f168e1a2c40f87910382172433b8b5080531afc1c4839105160c8409984a504d216bc2d3854109e601040148071077a032e41985b90b6a22cc9a440718b5e169c2a08391115a03340318afb021d00a601484f316d617cc02087330b7216d42d785a708aa186c1dd83bf00e2137415787db10662d3c5828b3b082a04a4332895507b637da038c61b005201c43998729055a032c06687db126628cc5a78b051676059c27a85810a9a0df422e866397161c0a252c5af0d7e169c2a0838907220a2c19084f316d6010439b87330b7216d40cd86a3094a13743ae84550fb60eec5a78b3b106610544aa83db1bdd1296099826d008213cc39c87350b7216bc1de8833082a4d240bd8616851704cc138813305161294137461f807a00fc30b44a58082065c1cd839702f22f749a442b9821a00ec031428b85720a2c35f84f316d601042dc85af0b4e0e5c1c482c1094a08244ef85470a824a44269861f08a91296279828b16d61afc02085b90b5e169c6ac84a52522134c22a848f0a8e17340a58b871a6912966b086bf0e6616bc2d385411aca277c28b87db17622e3c17c8d0a85730a2c0998b6b0d7e13cc2d785a707861adc157854113be08245db925a851735ec099828b1b224a542e68d36851717246bd42758c3a2d32099c1330572384a099c39109e62dac02083970cfe1c243358e110fde0a2c252819b0342)) (q (ReplayFast.packedGroup 6 0xdde9718ce083d705ac0b785b1071e1afc290817102c205b42dd839914a222f45d789d7128a2e945b4872d0ab20cdc276857d058e0d6432e8bab049a11a420c40798d7e16a41c385f90cfe17f42d8838f0a4205ac0b0816f0a1e146c28a837706f21b9c396807901ee0dec0f58a4f09da1c1439384bc80f31cb40b5816f01a605c40b0816d12f221d44e189d501760b1c1ac84ed097a33e43f687e90dd61dbc1ce870100f2037a1bbc16b02da18b2178ccef0b620e3c35f852102d605b417883770c5b040c07e86c5130d0dde35f85a9070e17e433f85fd02e205b439983770d560dec07b887508d2117c4ec862d13a11aae1bc84f505a616c41c786bf0a421b9c39685150a1e05c40b0816d0b760e643fe882f0cba1aac37484190c5e03dc43a824d13b118be0b8816b110a093452943778b620e3c35f85210dce0de42d483870bfa18642fc867f0c5e0dda399c16b02da295407b89da8dcf05ac0b687328c5f05c40b6837b01ee0d7443a89ad08d218bc4ec437b82e205ac442846908be294c3168a4a86f305ac0b6816f11d203dc480437786f20ddc1bd85150a1e05ac0b0816d0b760e6427a87fd105e206432e86ab0dce192452980f713b10bc635f85a9070e33bc2fe86190bf219fc2d8838f0a4205c40b581610b760e640b7865d1a060bc452888bd175e25145d68bab0e5a0cdc16984f5049a11a440d87630ede0d5c09e813914ff01ec08c80dc85e305c40b5816105de0bc448580f514fe2a044488cff14f9340e0b8816102da05bc4eb8a07140a21f447a8a0305de0bc467fc72d05a613d4126846906ae206e418881b0d561b9c3244cfb940a03d453f4cf781ea1564540490b82d605b40b7890b01ea23d21cdc72f05a613d41cd86ac99eb19745d54cf38b760e6432e4cef82d605b43a185b1071e1afc29086c30d8205ac5288ced82da03cc4eb46c382d605b436386c30e691b060b5816d0d821cce3998a5699d70b541604ce5812a028c7d44cdf849e080a66dc2ff04dd33667e8809521a92fc664c8bf099a70b7c668c50301dd30e661c819f1acd333610e8196999317a431f4cbd8416188a65cc0cd0b22056a656c5ef07e1012e0258b9c99530b843388686994709640484c9f8bd208940e84ae7a66a2d5c5734c9b856e2e423a9c42b041a1d4a64cc3bd08da0efa649c349049e07f21c8c391038132461f9846b07e932362ef86f70dc13226230833f190b09fc1374413809a157420946298c5211bc32d4c8186262c0263ec2830cf531e61108211064931ce13782d504e10b262d185a5059113be21384ef24d11c1e23587bf091e1c1c2464c6f8bce0fd225cc17102da0e3c2dd85b10732104c25c44a5872a05ac1c3816f019e12940684c5b98b600aa25cc4b9009931a625880d098bf05ac0b782b7019d2a5654a8dd098b7000c0d74c358b6e05c42dd816f079a00aa618c17102d6019257ec44100c92aa6647853b18e12a5629d8d18946f34641e28c2c926b17346ab474182d605bc3a048c782e205ac03140b382e205ac0b6816f18b60014059887710c6221c49a80af118628dc634810f118e03dc50aca151a2928de0b8816b110e05bc43180d1118a02f466d85cd19cd253e3b587b0926b316c0028cbb071e0e541cc8387126902ce62d8005072a0e3c1cc8387016632ec49ac5cd1959036e19b86f08167316c06d816f02d6240c0b688eb000a24d4059810d128603d450a40b3800a24d40b7816b120605b447580b3021e253c07b8a158b9a34124bdc269019d02ce49a80b30126173466d493592f62854059809319cd02ce0b7816d11d60e540b5838f01a2033c634894b0166317c49a4a1582de05ac481816d11d604344a180f51a2925ee0b7816b120605b4475810f129e03dc68a40db98b60004002816b02de25ec61a80db0016339c06880cf051e28542588c3501b6339c2db839502da16c41cc8d57035a125c4c78db5015e134c2538aa8942b0e8404b8d9a92f7316c00280010b9a0e540b8816b02da0e640b78c3101b6002c66d80cf142a25ec4c781ad0316018c63789ae942b05bc0b58c3101b6336c067800b072a05c41cc80ad142a2a5451b81ad0316018c57e8c6f80a231d250ac16f02d6033c1ca816d071e0e6414483a104d206b40868a9f142a03d46824c2582e205bc0ce800b00563092634c5b70b624a92631d26b030d317e134828898bb0b7416a819898b30c9417f82bc98af0874113831a98a7052c5c78c47821a31162b08668987b357c14b8cec985f09b419c827089c70b4c27a80df00fb4dfc03e44df89c6168c26f455188c615443824c1f85ae4c8260dc59702bd305e60d827125da0d9c0ae84cf182d306e1b68b0502ba305e2c5848e982b16fc0cd819904da09c41b2825105ba0a041924c1189fe13dc1de4c0f83ee07cc1924c0d86de163c34e86848d770d1435d4c0b88820fc2604c3bf0c7e19042f2881e928f4c2c4a3865c97fb17644bb83bf09f20f5a3d6c5d30f592fee2eb85c08e9b179c22383f080271d340094bf98566066a5fbc58708ad2fd602c87550f8e0ea25f8c3d707792fbe1ba859702b92fa62af852097cf05e40cb4be58a4219ea5f0c1cf03a207a40f18bdf84360c925eec46f0c6207340f181ed0cb92f5e0f6861297a7168420e4bc38b121b5c2fc4bbb8bde2ede1b9836903a12a762f7836b1539) (ReplayFast.packedGroup 6 0xe5437386c10a9a09dc37640fd80f2323432f811d0be616dc1ca816b02da03f408185130e861b1c2ba83550492261c19686ef04ef20fc426870f0cfe1a02124c16b02de05b4471866d0cde26044ba80b119a907ae2db83950d0204742b981eb0ae21cc4485807909c6323432f817102d605840b6862d01ea0cac4488249049a144c3a1857b0d860bdc336866f14ea28e405782cb04ed15ee0b5816d023a01e464680f50a261d0c124832b0cfe242c32f85f302c218cc2888cf70dea20fc425884d06ae1c3c163857b14861a5c53b463382d619b453a862f815e3352316c4e3023a15cc0f585710e6201e4646817102da21f41268e1502d605b408e8079191a144c3a1898506a6242c32f816105de1b0c17b866d0cde27e44e082cb016209de98a879b04ed07ae0f580788ae305ac0b68a0301ea29f20f5c57103d515ce0b58a5119da04722b8c5bb07320bb432d45138b520e1c2fe85f90d1a0e2220cc11d08322eb2288c11d02d605b439a44e39c1e17246de44bd83da072a20cc16b02da33ea1edc16b02de03421cec1ed039d0e6e0b8816b14da234c0288b3286ff13442474331888e31ba176c5dd25b50bae1cc8387045e174c11a41ff849a19220c6c24d08d21e0a0bac7090d1504ee2f08139881a0fca092c097194d0486215820b06f901e603c811d82d605b40888d2480f301e4082811c80f305c40b585bb07320484442813919e604741bc80790e6613d40b0816b02da04844bc854f024a04ec3a185750ffa206441782d302e2221452986af0b8612a209dc11d06f201e4399816b02da04844bc854f0b5205841c3813b02ea1a1433f839a82eb16ec1cc865d02d6048430c8125023a0de403c873309ea05b44bc854f02c204ec3fe881914a618bc325413b823a05ac09085710a2614442b98a4f149604ec31986370b8104ee2d483870d0a17f434c813b028317ac2e0413b8b5216ec22784d11bd101e6092816b024204740b6813b028201e42b88575149e0bac3a1412582d604842dd83990e6204920a0c16b024205b44bc811d06f216dc1ca84f109da293452782eb0e8633cc31781410d021a1c65486970cda28d451d86e7066202b4165835b0ee505060b58171110a05b44bc85bb0b6200b4018841d149104ee0b58171110a16ec1cc813988d2049203cc11d02d605b409089790a9e05843fe870310921f8403c41258cba294a03cc11d02d605b409089790a9e0de403c85b7072a049432f8686824b05ac0b68979071e16c406d8a570d1219b452680af093e17146654121820204760ba85bb0732047467a411f8b06199208ec16f02ea25140c68bad09ea0b4c1ce816d13ae05c445e816b14a20e540b08399049a11a408e807b065e0ccc08d811f16ba2b7c9c0800900164c04551411d82de25140b888bd02d6294409e813906ba0d642718b1916d200240058c1f154501ee09d8469049a10641bf811d024204949bd807b026e037209dc24d028204fc09d837f024a4dec53f418d873a05d40b7894502da05c445e816b14a201e42db81ff05da0b3c16382cb15462da45ae8cf3031a2eac3a184690b0620940b7894502da275c0b58a5102c2197c338866f17460f6c2aa84f1174d0e760ba816b14a201e40b685bb07321cc4395872d18462eac3a183db0d9a19641a7c6270b810bb60ba84bd03fe0bb40b7894502da275c0b888bd02d6294403c85b7072a05841bf931526f62e2c1ce8aa300161d945d1834f0d0d0e760ba84bd03fe0bb40b888bd00f233cc1ce8469175512f60b58a5102da0d841ac8743031a2da20ffc16d02ea275c0b58a51071e16c4197833716ba07fc1ed439d82de25140b689d702d629442db816106fe4c549bd8b8b104a0d3c5d1855509e202bc20c813b01b90d3e32f866d07b6156437842ed82e222f41268cf317550bae2db83950d1e1a02124c16b02da0d3c1aa8a43031a1d0a0ffc66f0d1107ae2db83950d0106362db83950d221a020bac0f912160e540b8816b02c205b41c785b10732261443e835303d6281c344865f02ea19bc33689c113f20c9c16580b109e230840c6899719e6280c12687b10ed61e740708279001205cc0d9418d801609244a780e082eb16c41c7816d03d6281c29086890cbe05ac4c2835302e221f448585bb0732281416984f50cba280c126846905da1b341ce8329064e0bac4d289c10b8205d44cb800b0d5e369441682830e8a080c016807e82eb0e541c7839902ea07fc0d7818d03a10e760b6817110fa093427a82d30e5e197c1bdc16106ed0bb60b6817110fa0e642dd81eb140e242c50282d309ea1974501824d0e5e16c41c785210d12197c0b5898506a6058437185ed1b0e0bb41bbc35710621aba0f5c16b02da26141a9890b065a07ac50286e505a613d41bb86df0e5a05b40b8887d0b5205842dd8399070e1974501824d08d20d5c41886ad25a219fc30c868486ef01e470a42f184e21a7424741eb8dca01e40f586df1c2907ae37285a9070e07ac34285f90bca1b820f5c32d0e5a1b940b5816d130a0d4c0b8887d121601e40b085bb073205bc33f86910d1e271c06980bb058e340438a86e10cb217b45018ce1049a0bcc1ce879f053101e62d4816b02da0e1c0b786bf19de17e42fe85cf05e21a4434780d300f207ac17c890b06f603d44fe89c7018a0dda1bdc16b02de034c5218a77017e))) (q (q (ReplayFast.packedGroup 6 0x65c0cd82d703651dbe1e283a88ec70adc0cc4759862a073a3a7c5a10b5a113a3a1c37102b51cde10f819a8e6b12cc1d6473389ee129a397c411073d1c862c38b628e23134c1de4705880e0e7c21883f08e030fd41f885850aba151237ac4f7095d1bce1a083391601155e0b185568de30ac499f46eb86d600a2374c5b309c1102e1b18324880f101c20546e7887a133416446d9878a0eaa366c6ad0ef91b161b1836516ed1b0e369833f08c103661fa8c9101b11b061518b7b03311abe2d085a3095d1ab62d685b3095d1aae38a86da8d3b3c8479284271e3d1a667828f0305e63bf2347c2d901d519be245866f091d1a1e1b8815e886f10dc327854c811f094c047466f8ab612ba336c10d0a8d19ae10f8b708ccb11442c386598b1a123a0fdc1fb03ea0c92325c099014a3bba322c43f07ea2b9c1f8463b855a09b2319c2af04d918be17c92668c5b156c2b183f28c0f10cc20383f08b6b131c245459f862a09ba27ac53909ea166e38383f48af7143424744ad862609ba255c4ad0b5612aa205c40b073d15d60f28213039915ce2f187368ae3082459a45578e5618ea0c6c169031915461b18c588a9f058c335454d8ba230222a4cb4716ed01ee19d807a8a37179496d451584362ba2289cca3115914465a68b76824f1cb409344bd8bc612f20ffc46903fd143e59f8b9089eb17ac3ed44e3843e1912231c313022910662ac859a880717bc1f940ad86d202b21d1c36d1971012e1a3804a86f7140465443798bb20efa1bbc37518350cbe2ec83bc864f0b9c3ee42f786d22f0a177c5ef03a101162b3804485a71434165c4b1091d09e62f181ed02fa000c0e68c1f04d909de0cc819b034a068c5ef4249869209162b2852084830a1c0be41eb885a08343f841df85fa31e20e2c5d3042e066a0b0c20d2556189440287848273175c15b819a82470ac4136411d8abe118208dc24f045d040e12f862881b73d4c7b284271eb102c60c080df05361e7c3b340ad8dae16242fe407b8db2071418e40798ab21bd203bc11d00f205c40b5816102da05bc271865f191a01dc05684190e5e040c06d8a51128a22f405884f50e86160c03d8333065e048c08d833715be2d745d786730c1a2e8c5ca83a30aa21c9424f407b815a05ac06d8a5102da047403c84e3191a02c43a1836100ee10640b7894505a613d40b888bd0e5e197c0b0807b15be09141bb407b815a036c0b0811d02d629440b888bd020605bc4a2807708321cbc169816d00f2138c64680b10e860d8427a807b1756160c32f85f30c12182c2888b950ab21bd4231866281b7040c03b80ad08321cbc03c84e3191a197c08e85f302e205ac0b0816d0b760e6448580f506560b4c44880b10e860d5409c857103be14443618cf701b620fc425865b109a0d5c30c82410e2228bc2bf863114d9077e08e80ad02c201e42f980770832040c195890b05a605c40b580f5112205b42718c8d01621d0c1aa81390ae21cbc303860914ce16d40268031048a319c37982f90e9e077a09cc72f049a11a43ac410380ee02b420c872f00f2138c646865f023a05c40b5816102da05bc4eb887d11ea261427a82d301621d0c2c1810306520cb419389a5140e2704306867313da27e45188550820704e40b5816d015a261408e807909c6323405887430b06275c1a98077083205bc47a82d309ea05c443e872f0cbe17cc0b081eb048a093408189a50ae2144430586ef13da2e2c23185570e0507ae397837a827305ac0b6811d00f2138c64680ad01621d0c4eb898506a601dc20c816f11ea0b4c27a872f0cbe058417786c306ee040e0b6817110fa275c08e8079048a09344d286090ae102c62d4838701f902b603c84e3191a04742d4816b02da0e1c05680b10d8e1d0c07ec5fd05da17e2058c07909c6323470a40ad80ee01e4271865f023a17cc0b8816d06f21ccc27a82d3015a21d405880fd139e1abc413882d1716205425489d90c0e1b9c2a686ec81fb05ac0b689790aee05c443a837905a613d4397816108c6152c07e40b182d605b405689790aee05c443a811d06f201dc39982d309ea1cbc271865f02c2143c05889cf08c603f63fe882f0d5d02c608e850f02d605b405689790aee05c443a837900ee1ccc27a872f09c6197c03c85f302c202c4413882f17161ff423489d90c0e182c373899f0de902c608e837900ee1ccc16984f509c6197c35740ad823a0de403b873305a613d439780790be605c40b5816101ee153c44280ad0dce02c428e851501fa29243038a5308d2167c25440fd88c600c43818721080502c60b58171110a01e42718c8d0cbe04742f9816d0d5e20b440a84a914a6181c304804d149216d40198c66815b04741bc80770e660b4c27a807909c6197c2f9877480ef01e42718c8d0cbe04742f9816b02da07ac07e8379016203dc2a785130e8601dc37386c1066e1bb4422879d015a18bc52640ad8cbe05ac3388a35015a0b2c13c85cd1b9101de0b5816d023a01e464680fd016203dc28987430aea1cac0b888850a9e0de432f81610cda19bc5268a3509e202bc16580768163047407e837900f2323432f85f302e205ac0b0816d10ea25e428985770e861cac081866d0cde274c4df854909e20b2c058807799aa147428d8cc1093a178409c87e70fc231043b7870300ee0382081c16b02da25e41b085770b6e) (ReplayFast.packedGroup 6 0x43417481bf19ae1e4c2a0928501260f8c673841f0e8201946da84291905335e69c85b7072a05ac0b6838f0b624cdc2dc82890da6129c33d85cb1b89281e18d8a06997f31ac6608827197d329666b8ca50136329a6e4c42d075930d61ca83990ba206bc61a4d438b9a350a688c1251a21371e00888688f5f05c40b587ae9b8717542e04dc1888e08c266bc093012a335a092c0a10249344665b80951a2133c66788dbb194936fe61d83c51ba933c66dd809919e136ee04f809319851ebe51487af1b6f22ac02b88868f5f05c40b587ae9b6716a40b8816b0b76018c032822b089d317e62f8c9718ee0824213837c98bf10a4090837d040e35b2552c5b70b5205ac0b6838f070e05bc97d83a1063616e462f8aa49b630da41904daf84f609b26d6c18f04d936a614186789a470d9c6914da78b12123a344c48f091a13dc2c684e088b3116434485250aca12326d1c4e10cdd2e1641d863306f60a0c5c2848a90771a0441d8501091536760cc82510335366e2ef88429b3306a410a81969b2b0cfc6c8c45917d2251c2904d8f8d0a1af42c7848e9b170b7c13644fd89fa140c2454d898a0603aa6c2c4f924ad35fe12e80909af73ce479f84271e6d35de32d82ed0cb935d617c82f5216135c627b8565073d35be1b5836507060e04138828882b30db406a81589ad70d142304d6981aa056a367c6cf0bf1105e2358415082e15a43084d6784a619026b2c5bf0c1d358623a84149abb11dc20a4d5984b207f26aac3430cd1354e1a18b9a928f128c246440b85aa102a3dcc20903091d6610a87b88dd70b543ac86eb25b108a61148bf88c0b303c30242238446251a6a6c2a7055a056a6a5c29d16f135262f78307043607426a3c6f509192f862f78be08c5b0a9c0c940d98c5a03625d4c5e3175135162ae83e50a8d35062f781cc9a7b09ec150826c9a6f0a0c0be4d3589aa0ac406b4cc98b9e3322696c29d1a5a09b2610c20f184133ae1388ceb04dd34c63e88d2f95922c8a1a3c347021934b614f8d2b85be033a694c65d0c81349e0868d2386da09c2610c1a31841206e031881b00cd348610185e303a1344e23e865a90af1e8c42b4c2183c6344c2df8c209a3f0ab40c94d1b8626072268bc307062a17e2689c1e3041e0732687c36b04aa0c92685c67b0cea141417086809a0f03bc067459b8b7e166c1f940d989ee0362355c5e50d55340e2ad84f70b0a0e7a680c3fd07c133fe23c860e99f71ad428480d501a20db415d4cf999224c9c1fa4cf785aa0b6c33b42e78a120b9c3404cf5a36208348b64cf3840e082c8ca4cef840e08348d34a21808e2e723bec5d10ef90636398818c8a9f1cac2a747e78bce1f9a27ac5eb09e91cde2e987368cd717a433547598bda1d62303c5e70c0d143e510850e99db0dc411b4ccb80b614341748135022932e610f85d3032d1f6625b8ccd08021dd41b187d899532f7431e494784260c9247ac5c91ecd009e2ec88f50f5a009c12f894698cf00643b945499442152262cc5a30a85310e19d831a96f71bdc36d47758bae0874510877516f5308e0018e6898432f9c0be4b7b999a08745bd8b1e983711041df4c098dee4c225efc5cd20a12f0e30786270db526062f58980975f07b45d6c6f70c212eae2e6914a974f171459981ed220121f62f5887c8fbb17ac3ee4ba58b8a48ba5d1c5c523712e562f785e123492dee15a822703352da628b83fb11c12d762f392da94ab17bc0f88a5496b717249194b578b8a47625a6c5c520012d1e2e29090967f177430a4b358dee183a599c5cd2169293e2f18a4e963317348964ae98bc607bc18181ce95cf17148df4adf8b8a4402551ca6b02e92a062c785f4886f17148f04027889608cc5c8822b004e0eec27c843707ad29fe37b8c8d0dba25541c286bc94fb1c2413a4a7788f60f5a53ac5c9214529b62df81cd04222552533c33f0c21260637b898094af17249234a55881a1852529c2071ec129461ba8684930319ec33b862d1301293e0f8840d0c25293610584f2928b1bdc4a28c8c949749ac9554a4987960ee2521c6f70cf528ee14992aa94730ff47644a3587fa3b2a518c5c5247528be2868c8c940f150c03b4a058bc21702501c5cd13f127f62e491c293f317248af49ed8bba07b45ad49db8b9248fa4ecc5c91cf5275e2e285cd222527562e2924293a3173488749cf8b9a45524e3c5c90b8a49324e1c5c92205270610581c0937f172480d49ad8b8a427a4d2c2090785267e2e29016932f172486b49858b8a172485449818a02129a2fec58f0bf925e614780d292eb120c0ba47498bd60fd2389c71302921d2442b494f8cf209261248676928b1b6c485c3690d0924062b4841c91eb112c115854d1721152610e854891d319ec33a88d385c220ea322c5e70c8922f614b8fe68e5f103c39741d983b206f2243c39f0ed2128c24348ad89a20efa448c44908720e7a442c53f027521f629f83f28efb112c11587ad004e1df40334027889608ac3d68067004e0eea418c3f510620fc243ac8b300d520c61f2897716ae0de2417c29502e920b61b3815a904f10a494e482585ea070240dc59502b50d1e1a381ce8fcf327c112844701911f86216820b026e0e423eec53f07e91f6e1e28e448f631284243479d841610b4621479b8eaa016a3c1c19b05ae065a3bec25d0ee51dd6152819a8ee7)) (q (ReplayFast.packedGroup 6 0xc6c252831f091e135442787410b5216ec3d792dd08ae222c2e992fe8f5f12941c3838f04ca01dc451831f0636123c26a884f0f5e4bfa427c265072a05c40b5838702de287442747af894a1d0440985bb0b6e0f3445185a908a2222c0b5816f019e06443d780a118e1228e0b5816d021d0f76214878d25320f72445c4a504ca0e540b5838702de0f6c06784d50575220604b8cbe8eff0e540b8839902de316a341c427019518d60b5816f019d129605284a489730a3c06744a5812e330a1cdc5a902d605b42d885d10e820e6c08792d70a810e6e3d0866685d716a40b8816b0b76114431a806281f305ac0b788ac806b33840498cb2806705c40b580f900660bac01a888100ae228a175c17102d605b4439805710dd00ce0b5816d0066014c018897081f303e4018888a81f305c40b688a5006a21e203dc39b19ae03e403d85d705d616a42dd844f18620e641c3823502ee065a1cdc07b01f2175c4ef42eb81f201ec17584d10bae335c00185b717e10bae03d82eb01f2175c1c7839919ae12943bf42eb81f201ec2eb8cd7055e0baa03dc0f902e205ac0b6807b0972199c1cd806300ca043408783a1040a107c174850d0d0622bc961809319c122be0b5816d00f612e4333810f0a1a043417480f902e2018c1028db3089636046fc924114fa37ca321c64316de02f451e4643817e02ec53044b981f2335c25c807b1b6603e225cc38f07321764252407b81f201ec2ec8cd7071e0e641c384b9032e190c11a4683872a0e3c1cc838719824b0c65a44b982ee335a100c42b04162c8a03dccd700f603e42d485bb08a20e8400185b7071e16ec1cc8387000a0f3c100866d046a204c3d784b88cdb174c1c444b998da0a560498c6a80f70a5403d866d1a2101ee07c839b02d605b41c38683021a043c03d8aa4852b335c07c8395070e0af414a85d905d705dc0cc4295870e0e6c1cc8295046a0bac96b42958b6e16a42dd8451070e0e5415e8cd701f2000c0cd83d50ba60a5425c88130f5d12e62db85a909c216ec2288387072a0af46458c6d18fe327464b8ce715ed0a562d485bb08a20e1c1ca82bd1b3e321c6f08d7d19d2376c25c829504162c22456c2b1019d204e6df8dbc8feb0c5c29e8076897312e46e68ce71bb512e6214842d1be50ec63fa8121a4da200a07cc0f9024205c40b5806300ca18e431a85c0837308141d8411b82d605bc940926b075a0624258897881f337b46c381b90b5216ec22883870236335c07c84b9000a30fc1fe8c828973335c0dc8387023616a42dd84511b0e03e40e984b90a1a2384174881318e20bcc5068c7e902705ac0b6810c897305ac0b6810f06fb31c407dc09518d503e60e9817102da03e42148d5b0fea081c3c9928506fa21cc25c80fb07c112e60028c5507fa36d21bec7f50f264a14103842902d605b4029897301f60f84018800518a903ee286816b02da03ec0878d1881f3074c0b5816d1026222c45692f106fa0ba410380f9097122b6445816f02d61db40e980050062313462a87f5040e1e3c940926b166d222e0b5816d136601444bf481383a605c40b5816d115e222c43c82071026001462683fd1aad204e0b5816d25e20ba407a84b9821a3422090c1b919ae16a41ca8171071e16ec1cc8387089e08c461884b903f204846c08d8d1aa231ec6278ce7041a22bc03780031865048666b84b903f216a42dd81b9089e30c41cc83870462074c0b8816d115a04844098ddb1ada325c6308429040e3092409c12107320e1c118817102da339c4098c77187e0824612c9b3006222ba409c399070e08c40b8816d02de204c0de89b3125622bc3c78031250249ac6268c55166f061461283c1075122b62d485bb089e05b40b78dcd1abe37cc645842d041a26cc49580a91981048662f8c870242376a0c1c78f24d6060a333c5a9071e16c41c386668373335c0dc838f073222b43a0800504022c5466780991c052c562e88388915b22b4503c395071e0e641c38b14915b06e445685d113bf0e2425c46438712190a25cc38f073212e410048ad8126333a3bfc5a9071e16c41c3831d0a8201da225c17102d6112c03246838b520e3c2d88387140d19b60b5816d071e0e1c2dc89de8ccf0c842a38076837306e41cc83870c3208c40b8816b00c631ac0498c6d0e82026464741b98732335c1c781b90baa12940dc85d50b5216ec30c804f08aa22b41c385a902d605b41c785b10a8201dc08783208a334bd410044a58b82177c32141b98b7618641cc81b90cb6199a1cdc5a902d605b41c785b1070e0c7433680768373204c2d485bb0c32013c22a8399070e08c40e9816b02de1d0406784a5051e1a0c06884b104de0ba43bf839b0a320c5c0dc92ab1abe358c28b8d7283731e143c38791090606e46c981751b2d14664098b3703121e143c881b91b02360c28c8d0c966f357c6b185191a111dfe2d485b10a860c5c2a0468382f6335a333c3870b52186434288130b76013c22a83990462335c2db839502d605bc160877f125628ac59d8b09017633f466e868305262cdc67188d10ccd204e1ca838f07320e1c409477f872a0e1c160817102d610ac3bf8df9187a2c42409c20b041a35421cdc17102d6204c1cd4ce7884e10ac6434cd79a86074c65d816b02da335c08780951a29335e65d8db91af216a40b8816b02da16c428680951a2a) (q (ReplayFast.packedGroup 6 0x33120b8c17102d6107c0ed88a300d2143410292c11a01076e14a81ac82df05c40b688cd15ca00bc4f5411b82e205ac20f92f103b6018c2d485bb08a2115458a8c94806b03cc05b81ad036a01ec0498cc102d605b41fe8034816f03cc0da817102da01ec02681ad0126310201ac035023600d40d6816d02de02dc2d7802f11d900d60d6817102d605bc44480b710c900c60188034870f0ba40b5816d021a03da1bec1ad0126027465b42eb8bc21852117c21f174106b60188a06824b075c0de40f3806232940798cf0823725f40178a1e81ef00c465240f38a76228a059c17b0511029e18a827080ef1e040c34031806200ce04a8cc6806300c41f58a831a4900c603b8033006216dc2dd863480ef05ac0b680a7021e046c3a08395071e0e641c3807715ba0254661407781462852019c03102360e541c78399070e00043644031823602cc053807702e205ac1c78399070e00cc451831b0cce0e840188063046230d496b40319876046c2ff80f707320e1c079823102360e540d6816b02de02cc01980cf051e0344258811b00f6029c0b6810f1862112c175841f1a76075c0cf803081ef0e641c380f3046205ac0b78033019e0a3c06884b1072a0e3c6a8844b05d635f2079c16b06fa00ca018c07705d205c40b5816d151628444c58893006203dc9788d1c8067046c07980b3024a0e641c383a1045e16c42dd802d082a01ec2d4803308a20e6c22a411b814e01dc0b5816d071e0e1c1d883a102350ec6001816b02da029c08780b300f60e541cc83b107bb06c40be43b1871e029c03b8387063605ac0b7897a81f72a3444a800d122503e65488ab500ae286a059c0a700ee04940b5816f019e09a406880f9070e0e842db85a902da0e3c08783210bd60fcc1fa80fb087e136424685b7072a16ec2d884af0d0236143bf8813016600b420e86f70ced03ee0538077070e0e3c0b5816d021e0c842f583f502de034407d85a90b76115c1da85c0824b029c03b816b02da0e3c1c3811b821e0c6a07dc0a700ee05c40b5816d071e0e641c3806300ca111c11883a1021e315a053c17102d60e641c383eb0742046c05380631b820192053c11b014e120409280fb1551049605383eb07ba12941d0811b09021d0429c853b070e0e3c1908271051e04941d8853b070e0e3c29c832104e20a3c1ca839909e6343404a8cb489e7081c40187890f0a1f2c3c883ab1c2a13cc51b8d1487630f741f580a70742046c29c853b070e0e3c1908271051e0e641178395000600040fe86c9070e0e3c19086391a1a34140eb83b08c730e541c78399070e025465a8cd51956081c17c81d715990f761f580a70742046c29d8d09012a32ba092cd7d152a321c6f282f90f5d029e1cc838707d60e8411785b7072a05ac0b6838f0b6205bc067828f014e000c00084a703fa17fc0928d83191e2b8c6618d3f040e075c5698921015e2672092c395071e0e641c3809907ba32d2079cc750b9a320a053c16b02de0fac067828f0b6e0e841ca838f0b620e641c380a7000a129c0798d63013232c2079c399072a06b41c3822f024a03cc1ee8cc31a7e067c31c8207191d18e60b6816f151e244c057898c87bb05ac0b683dd021a0ba43324125986e026461540a787d60e8431c816b02de033c147816d01e6029c6148c37040e200c0518c2d021a03d6174928281e70e541c78399070e360c04c8cb4814f05ac1f58399070e0e84117816d014e0ba408683dd072a05c40b5816d071e0e641c38c8f15c62b74103806f10e603d444140a782d605bc06780f9024a02d41ca817102da0e3c1cc83870dca323c571820700de217c439888311520bdc45b80a901e6029c2c183610ef2051a372c28f0cc91b2662485cd18a1199604c812118d518e66b18099195d17fe49a8d3287bb02640518ca6806705c40b5816d006620a41ee8acf005e26c21eec05100aa299208dc3eb0b5205ac0b685b10236150c99b8540823737b43a0807b07d60e84286816b0b760e641c3816f023635f42ff8665045e31ec31c8c6907b918e60b8816d07ee00cc0268c4e8bff0e1c1ca838f07d60e841cc8d510e8235f40b5816f0bfd18d61e78813016517fe067828f01a212c4175c17102d6018c0dc806482370fac1d0874102360e641c388c7046230c417586390b810df60b8806282371d041f5807b074214342dd8399070e1994117837d0236356c252882682371d04286817102da081c08d85ff07c20fdc019804d18a917fe3e887d724d612e639f83db90061cf456a411b8a1a10a41f1811b0fa10df61be816b02da1ffc1f587f500f60e8425c8ca118ee17fc31a828f07d601ec0b5863502da043413483da8bff14343c787d1106a06fc0e083e10d9217fc10483f70dca325459f8c9687b71d0464383a118ee05c40b7928124d6061c0ce83db09620eac1e0802b185205f40cf8c74897305ac1d0850d02da043417484b907b51ebe6ad812182422b5225cc74102d605bc25888271ab62b54103878f24d612e40c444a589620f6a1f5cda5024b12943a087af02e205ac0b7888b019e04946d9806500c60fac0c885c0824b12943d7884f0a760492427c4a50f5e0f6c258850d0e8222020e3c1c70b811ebe2528387071e099403b88a3063e0c6c3a085b702e205ac2dd816f079a1ebc067877f0056063c97f47af871e01dc13283871146) (ReplayFast.packedGroup 6 0x15542a989fe823f12743ef8747109a21243768a79023e304a18dc65b070a195c18d4b3f8bbe1bdc30882f70c4e29fa59bc68d0b8129860088e70876f175426883b686f70ac426a837a8d4b18cc15785d714c10dee136848f09160dec35248958b0a13842d585468b63029c2d8859e856b0c4c57c8895039d0a9615a82a503b52b6613e828103b50bc629e8b450f2e0c5c99f867315b21b7c1b785e505e2363a598c58b1ad104de106813687db17ac29c83ec963f17549724b099382082c697878e95f70b7c6c44af78b8a418a572c225039a05c4033418b84a20dac0c5823095c717640cb4add800a0a22569c53b07de10f4218848d091e169c27b856705291d0e032874300cd25060cf8fc092232504062891095a3119c3814acf817a02fc520487b82d2059443d4305860a1b72566c3fd200d1c6e38b871b0d020e4c32d4aa986ba160254fc2911ee5236e89e8e5f078a452a46ac72b11a919f6172867c91732f546b4488d90d2371c4614869801e002c4a540bb91b6223443488b906be02ec2c04917841208347814897814a44ea006ca9f122e003444b40dd815e0372552c6d317d12a661b0870e94430d0c51046b9a37e171c35c4a95855a2a0a26dc5a50b66136a548c5eb07d91a9e280837b16ca09b2352c2710d4e1a942e780ac951b161c2c5806a9517177c5bd4a8384da2986530827093df14b42d285a10f1627bc1f74a658a5a16942d080d9091e17842c693948d4723445b28da88bfb1a9c35183690bf929866ce819b18ba1d7a527c4d3146f03dc245440f83f2103c6044687855e4cfa236c46d08f601921eac5c10baa0f522cac59500c21a1a50fc4c701ca035250cd333171e0cf43344a1581aa1fbc353405f88e2017a0c1c20703062b52509c26f04da0ba4508c28f02410bae20682ea832b175c0d282a50329281e23b86128997033c26580ee93eb0b040d181da93d70e1415381b093bf025404d8f7a93630a746d7499d9ed217147a7498d95a22d424c5c5d509a225f6247897b89160efc64c85870ab6304414a471f8e3e0bea06ec2c7017e037239cc5e30e71102e19c840a92f3161c235829492e3078c5db81da926b08540c946218b9e1882490c4290751245618a88cd84de2334138463180e2293c3188b28922716444d4459d822a043c19e8b9c811f10b42ce83a880bf017c04748fd88e20a52476c42b07fa0f7a466c2d505de2c0454e8028918f09a442141998bb2066245bc20b00b122be1b082d0915b133c14a474180c61d0403548a997f20acc1b880ce902727d487b45a7821e204c0894045968a14f42d38319008a044a186c1cf039a0c34181820f03b5229e29c848c81b3123c06c848c905f03b425d87c9090620ba452c645182e34d2451c2ad16ed22561378c730051224e99f85b109591ffe1ba87fe9123097c16b81da8e270ce41b1938a8c7b097c6bb46218e2a179431e429b858a060414d41e182ce155405781e08b03160c02b86210e250d661ac85810291222e1c0838d046922262c3845491070c7c1918365039922063078c930c25219604a8fb8909f173c33d8675050a1a02331c3630735038619f81da80fb01f407040fd86d203f203cc33700f115fe2bf845b0ff911260b285590cc610621e7c2611acd0b261e78449059120d62c5815c9063058c22f80531053160428f481386ce057a3ffc59702b51fd62b18473052905c623b81708f5f1ebc3fa8919018a24523fac0bb017a2a623d7ca1911fa02fc50942438e62090a367c3690d9d1e0600c80908eff133493c858b01a11da679d8cf322dd1d7e19c836503b51d7661081db061a16da3a5c42704124b0a3a0c4711afd1cbe05080951f451c860a580ce85230a441498f848e0f02947ed415982b20572382c5cd23411bae1c281fc8dcb17348bb46c98b9a3eea35cc5c5223901fe007807e81cf0b7c07346678b0e0b22281c5d906f232642c38294826f205c09b92de81ef034406b850301ed19960a580d08c8b34d426a81ad0216123a31cc0931f8518d62c58591091d0d1e181834683cb079410781c88c0b10ac69883e28adb0be413a4267852606249518266835706a40d581da869715b41a5812e8913122c390848e844714342444185a5760612018c031044518060188d708bff00c468740d9806203622ddc03119f1166e018859a8b6f00c45f045b180621baa2d7c0311a0516a60188604881700c4205457380621cba2a8c0311061121e01884868a2300c444844f5806213d2203c031080d13ce0188704894b00c432241fb806207ea13bc03104ed077e01881de88a300c42a8444b8062303a21fc03118f10fae0188c14876300c438343a180622c7a1cfc031173d0e6e0188afa873300c42884395806215ca014c03100510e3e0188768870f00c43af437d80621d2a192c0310c010b66018875c852b00c41cf41db80620c920d6c2b104e105c60218ca282df0544598416d811a1ae4453416b82962f5408dc0d101ef0b6407740f386d601a205bc5df17f501ee30f89c48067109c5da403181e616c42dd8031082a00cc0028d42806701ec0d64031806600c40d68093035a05ac0b68ca70b7236ea01ac5d525e900c607b803506fa2a0c0184035835a00d403dc093197500d61c380b701e600d403d81ad0126330203dc1b50cce01ec1fe817107be05bc3eb811b0e7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24c222fc1810a9e25ba03ac49d1211010e52186f70cea00bc1a082e10bbe183c35880530512076c38c8a8b0a5e1b74188858508be17542d2875f0c4215745fd867f00ea010c20a449d921e2434482835f88ba0c6a0d7c45d030101d60178a4306821bdc33a82e103b6177c36e831106ce102c545855d12f21d7c18782e900d20d7c284817b035e1ebc03a802b0c8600442be435f94861bdc33a82e10bbe1b743af802f0682076c1b3831108a62a2c286840b061e0fdc02ac06901a60ba40e982c700a23bcc4708eec80a7101420482950a661c5c545405180d20d7c24e85090aae0144057805500a50d7e034807b06be15fc34e8d7b02323a347438e850e963a0a1afc35f12ae2974482435f86be02bc5f140518a12155c057897f10f201444d9405392e6014c439457f8a1202bc2ab40558a12155c02b8055015e21ba2bece751cda39e472b87e11c5d13a672289411f550a2637b86750bbe0a2459b86dc8637139c0c042898bbe170401781f30dee19d42ef860f14860d04170869306360c5c144449f8d2a170224ac5530dd90606396855303010c6e01781f50dee19d42ef848b0b820c6c3468a8a892716ac2d9841488bf0b840ed840b06d22a2c35486810b5631621e6c5df0dc21b742c485430b5616b42ae86810c1e1c541b9c25b0cb501d603a847319fd0c6e2ae85430b4a1052163c34103f207ec185828883031c0c5c586ec81bb05a42748ad0817f139c06e407f86e600a203ac505079900be604807f151615742868a430dee177c36e82e9005e184423a867505c217cc32f86bf25ea06043408979052a19fc5fd851b1aee18f42ea86950d2615bc2c5853304760954130806906360c5408482c701ae127c05f849d0a12155c0b38493092a02bc19a872d0dda20fc4228849109a1dac3fe807510de2a6443f407580ea117c06f82cf1321155e05d855714d20144597455780a6015451640bb919e02ec45845098eda219c42d805710bd12767858f131e023c243a58f02817f1274249849500f602bc284896912ce255c435872b017d1426488872b0a1203142a7886108be24e2284c85b121e241405fc45f089101ee03d861b018a02fc471449f813e0d6a24ec87b159e241c062893a86b73e047b88f6f1eee1d2c7bc431b981201fc545855d0302177c37b861108ea0a5433a8a4305c21a0429b851b0dba0ce418d43578aa6127c9a386ec866b27cc5078987137627241ad858083031bdc33a85050a12168c604807f151615742ef86dd005e12043088a43030231f418b830b0a862b64206825f04c208f6015800683031bdc33a92f500fe2a2c52185df0dba0ce401782e115ba027c35884fb181215742ef86f70c2211d420a853f0636174c67d80a520e901fe60485df0dee184423a8675148601fc2ae8589052a1ac459f85c0823f173483f407f9812177c37b861108ea0b84646833906d2076c328807f166e2512017c5df005e170203fc5a30e3500be2ef86f70cea00bc37086dd0d1a2cfa017ca4306720ba437b86750bbe184401784b1181211d417085f30d7e23542ae86d7021206042458269062e0c5418581db0ca2097c12a8261058e2cc4069835700d201fc84b84b10f5e0cd406280bf0d0223fc5fd811e80ff12c4598848b0a1a1bdc33a8a4305c2177c2f986bf047a186c19a82950d0215bc2998bfb0baa01fc1af89111276218449c893f0e56117c273844886bf02bc567433589ca141419a43578aba161c98642c78a120c9c06b858b052908f62458b3100d2034c7868f7b213641ac1058927161602bc4d541819812290c37b86750bbe184446a8339005e12c4170828903021424358823d0ca217440ed840b070e0d9c06982c6866b0cd406280bf120a240c4718333121d0cd630d83350afa02f44888937127224fc395834f88b6112219aca3f147a2914199c57908b61cb422442c78962122c16383331ef6025481b4333897648b2163d09d013643fa11ec55d08ea177c00284150a7e0c6a0c0cc090aba290c19c86f70bbe184423a8295109e14dc18d402f9812177c37b861108ea19d452182e10be62354286855d005e25e41c782950a6e16242c585850a661b7419c810925ea1a0433f8bfb0a3635dc31e85d50d2a08ec12a8261063601a417486bf062a035c075887b00fe06040578a01136e27c44e2898306be187c2c04181925e24f448c811f83021da203fcfbf1f9e404c7fe874b200900be60485df0dee184423a8a43005e0e3419c865b069e1b72017ca430dee19d42ef861111aa170437b86750d6213ec282850909ca30242ae85df0c2211d452182e10be6197c35f8b3f0dba042401781db0c52102c3af865b06ce186403f8c0118062bbc59e8bc712be27dc5f18b8114e60cdc11e8559058d01fe3a3811f00fe27fc50089e511e6268c4db89f1138a260c19a823d058f116c163855680ff0594057894d12d2259c4ab872b0dda15fc424402f8476097c12a826110f61d1c03f8bcf15ea259c56088dd13fe0b3c008802f066602bc9b2407f8e5a1bb4422884710961c943a2849d00fe23cc4d18995136e059c19a82cf06ae0d7c500407f815e2534491886b123200bc233807e90f7300443d8c0315de2ae459e895f13ee1cb419a82cf06be2c1c20c48d585c2177c5458c8d06d20ce40ed86510b821a3434085a312891f7e16288d48e8f) (ReplayFast.packedGroup 6 0x46471a400f85b22eec6a7400b88a60674015800b001e004473b8057814a39ba007c19d005602c40078e770146395a005c453001602c44a58953129a25444a481690175015612c808d03b60dd4035400b82ce114c02b8055001617042e98a5080af059c229805500160dd43ff8bef057622e2005c00b1792230c5e38bbf17962c9452f87310ab2015a005c555015e002c4648bcd17a22f045938a630e5a015e1ae80bd1061002e398800b11562304443845d06ba015c46281670af202f428f400b84960b3c0058a2908d201f202ac87713ce27844f289e90176278a025c05114861bdc33a82e1005e010c03f80090d0213942d18d0b11a60b9c2ef860f068217cc32f86bf18fa1704025805506d209a418b8315058e0b643428d691ab218642e9802b00ea13a403d807911d621dc4f389e113ca27a44f18167017711a42bc831a80f7034c05d8011017e01ec72640bf802238a408c8e56817701a40588509001e38ba02ac6f70bbe183c0178a430096170463e86750012234c132805105c2010c03f868109ca168c2d985ab1a160b9c1a085f30cbe1afc37080f9081a0bbc29f81fd1a9e35641c2823b00561af430c85d30ba2015403a84e90176236c05f81191c52004400780b0817f30e405f80b111de23cc47884670af20c6c47c40bf8b9a298205dc07911d621dc4f389e113ca27a44f189af139a059c167873108d215e42a9835109b901e6062872d00f202ec05f8862818b254c0578bca81772114423876b102a07fc4a88bc900161d9203ac12700ea22645578aab155a2a9c2ac80ba80eb01d406e84670e5a01e42248847102a07fc55f8579156501d644f889b0666228202ac02b00aa01d406f88991026031203ac4e9029202bc0588b3300e905264468e530b9a393a02ac02b024e01540a486ef092a0cb44e9414991f205244f44055907e211c3d2881500aa07fc232887680ab23dc02a814990262982093c991131e21c44c98995133215e422d8169030103e62458543267e0dbc0fd841481bf0374093833700f220fc42387a5102a037c0ff80af1235037e5508a8f06a20bea06ecabb15822ad4562855501750316438885d113a22840578356817f02bc46b88cf11b2230c2bc834e80ab2e4c593805513cd01d603a8869001e254c4a689511292154c05dc579031902c6435885910ce218c199886c80eb01d44b2896b11ee25844ac89510e5a154c20c85791716037203ac4690c92203c40c87a50eb60f1c4a1892911d601561a8832b05f5014602186f70012290c33a88d305c21a042ef860f005e014437083e500a6122c2e083cd0c6e210c99f4053948600bc1a086f70cea0b8456e849280a3010c37b867514860b8400486810b460da434286370711010e52186f70cea0b8401785df0c1e002446986810b56168c5458d0b00a6010c173805103e6095c12c823c80a3290c37b867505c200bc2ef860f0012234c34085ab0b461b74545805300860d040ed830f00a1014e54586f70bbe1b74521802f0cea0b8429f838703ea124a028c17b03f9010e206848b0a85002637b85df0c1e0fdc521802f068219d4170867f17f61ac4029828903b61c6436e8a8b05d20c44187840b0ebe0d9c286855d12f2114c3108c650012150c1be8573052a20cc1db851908ee1a4c193802b00a201541ad85090136190c4098f908013290c37b867505c200bc2ef8bfb0c1e1ac4029828918ca0d040ed87190dba0c442298a8b0aba25e41b3875f08160d3433f85f30cbe1afc2b78585001201d405d80bf008602c4273833502ca155406280df15122d6460e80570e62117441440df8e561c3c42988550e4e1d5c3fe84bf084611740a48a84818b2df45ff8b390e1e215c14d404389ce125441f884d0eee1e7c3f4870f01be010c0b180c50292060425f829b08462cea021c72d13122a1c0218a7081bf1cb45bf89cb00862e3205fc34105c2076c1a6865f064e02d405f8495107e21343bb870f17da29ec5a58057029102fe5a48a7918262aa45f540bb86820b840ed834d016202ec16280bf0e1e27ec5a18c07180a0cdc14d872302ca090a05fc85110a62e2c391829b136a10645a040bb970629045858aa916e902c605a832680eb02c455c8a97142e031403a40b181621c3c428885517161d5c24a8ac11536286c07c8ab5018a0d62058cac315962adc563899b09ce1cb4021c45d0891002652186f70cea00bc1a082e10bbe183c35880530512076c38c8a8b0dba0c442c2856f0b4a2fec63284530aba25e41b3875f08160d3433f85f30cbe1afc021800900ea02c43878ac3123e2b2c55b8ac709da059c0d740b190a2214c5c5876b092a2b0419a891d017e2a6a03acabd142e2a3c5548ab0801319fc35f807502ce02c4004801100160f540b888c51182232c464835f017502c616781e1047e037c3b3884d0e1e291c0588a32847f13b42788a7283c30b3c0f0823f1532214c3b580df09da13c45f1423f859e2fb459d8b7f09da02c20f0c2cf047e078402b81490ef61dac39180df053613b42788b8083c326f45ac8b4316aa1cb4278845d03c108fe54c8aa910a61dac06f84ed09e22cf203ac07511c623944778aa911f501d611f8075125a258c554890680eb05942aa8075093a117c2738969155224ba11fc16512b62574495893912b20cdc30e823f0fbd127622e896d1552)) (q (ReplayFast.packedGroup 6 0x17ac1fa8c91076a10f4243477789861ec23b6c5cd23dd1dae5d191a88a6717342e591f48587229c5b985390bd60dfc26682c30aca1b8429986da8ed308945d04767841a18123b2c6f714d91d6e28692788eaf08345914029883200a41374747862a366c053446585260ca2017c48b005e12320eecccd096e087416b830f057a0db40ee84648e8b0a9c1888c67103510e666684b7087235fc1d18a1c8e7333343ec84b7043a0a8c15983a0805f12c401743958bc6087425b807116e211941ca47338b9a43aa2c4c4d50b111cb639687d88e63287410e8ccd04ba319a396c5e3043a2fe45b883948e571bfc190472781263e62392c2d30f191c8e05280991f1d17f62fe82708e3f024c04b90328e3b0f4c190471b870a06ca38bc4270375154e38485528e1f3e64049903c8d7b2ccc87543bd8d7a0ef2059c5cd01651c0e0678b5f01a91bbe4d8844b1a6d1bb64ba87c8879b4c1c1e646d595b209ba014c02903a110660ef8307083116262eb8833056e123c2c486a88da70a0c468826f05360d8c09386d30dfe09e419045898b122d8c36a85c08d872a4c0ed46bd8c420eea34ec51107711a66269869392f649e2347c6af16c5078614188d105360784156823d067e09ba342d269084e2082340c525128d198e1f98c9112011926242873281b7036c324923d085248c2324c42d085648aa321caf720b902be2c280ae8c7b029404b90148c53422c2e490ac88cf17342334291852222f454f46218986144230fc5cd224518762e691c882b3056406841f59516164c0fa461b86ca08c22d7c3c9052916a6890904724f2447a2cbc41f164503a627e80e88b030dcc30a457f8aba110424283ee8afb0e3411b4245867e0912195c435065515e61f885bf07750e7e29d83ef24f20e7a27cc4ff09f2122a2bbc5e707e20fcc21982c68abb1574605411b8236035a03fc07f111249e2170c5590d020e2c1708be48ab319e42ac86748aeb097423b803f0f0115ce691815a8adf1adc2aec5bf183515661a285208aaf0b1c14a87bf07dd0e6e1cd88cc873f110456940798e8601e41dd439b86a20bf4183839b073d15566a481da85870b0c00688368aa7082424e4533894a14ca2a7c74301222c741c28aea8a930a5c09045438812178419683f108620b1a075c68f1b1603aa299c4d100191466605855d0d6d0d4e14a838f099e123a194c2071002200c090814506521e241a9928507c60f7c2bb854b028e0b443bc80a50e3d092e2ec848b0496123a281c5d706fe1344125848a89734af425c44f18a76166a276c5c5216d13a62e4919a89cf171489744e58b8a41da233ce7108ce460226ec5c51efd09d6174827489b717147af42c78a5a0b1a25fca23240d102620484050529127614b881714d61a2a24ac5c50b86171c8a14169813205a404f8f6c88fb27448bf4467833e44f2232c36b06c60e141c08d210391068e0d181a503b5117e2f1854887d70ab41f5445d867e19ea22dc5c7248511663a68331088e1574570806b02aa15120e3cb77038e09c2110c01f0a0e0f5a014c211044200a43af81ce88a718d4416401b8036144a107c20f05fa076a224c58d00c9108e235841488330bf439c81da87ab128c14a43cd95b20cd21e3c2710dc21b7c2f28c0c876f11641a287e4870f0c5c3cb887d0a7e28840894375835224d21b4c3a1060e10021afc48d04de354c089435d885a22ec4e0435b885206ea1acc29305ea0482070c5c91dbd02ae1b280e0815302a4055892485c70b8c5c3435785be03ba17bc01b08f60242056c0ad0dae0bdc6648db086a30b5c16e826c86230e14188434f881a1d320b8c17104d90cde215820b258503b621680ec866b1f94136829d03b50cce14f826c865b32441f9840905290cae2228294864f45142e2916686370be4584431184ba206a187c19b0f061dcc1c282bc854b0a9413b42cf8bde4b7409588b3080101d616780751e690b3e67a820704164612164c883039d0b1e2918294853719dc33d850116c9090e12180fa85130adc06b424b8ab6304428142438b4a0b2211fc5e915c908f616b89f4847707a44b84229885626320b7c5a502dd07fe2ef8bae83eb177c4a241e1870627aa0d7c3091a4d06364d88b8483030d942d4417185ba269a0b4c0a313bd059e2f18bd682cb161c6a2415d85fa32120a4c2d70cc5049e19f8aa4823315744bc40fb89fe1fd207cc55f0d85037e2e9822881bb165c52840d38bd215d2062c5df14fd02fe2ea83d081770ab406a40b38b8e43b2058c4db0b5d02be27d8294811b031c12987d5046d01fe2e883bc80fb334c33b407b88fa281a03ac0751e9d01e627c847b052901d61048f4080230194226801080ab44f4029c5c522b501461308d1280973d6c7a683fd1d15010e1049110805f143494f401188760a52004c02f14860d0437b867505c2002412d81db0bbe010c38e8010808700bc0048a4306821bdc33a82e104b6076c2ef865b0b661a0438c80118dba0c2c059400f8b160d9c085815c801b163c485400b918e210c1b182ba80131bdc2ef860f148600bc1a0867505c217cc32f86bf00121a0417388d31a1616cc2d184e5008601fc028804b00a610345b987dd08a60154005800f0056049c03a8619128a294434286d700d22eec1b780d30f5e004400680fb0d32082c7b88eb1023240c2008ce4b1c4e) (ReplayFast.packedGroup 6 0x41c404d90d891b3236483e494391b641ea49fc93f128341d40498fe08a0f141c0ac493f9272176449ec699119524ee4df8ff0927345ec04b8fc0926f47842e291cc9263000c73744558b461152497c5d9025124964929146925b17248f242238922088a495c0051d9124a62699279256e2bb45f7800f0db9249e1e38aec921f41740498fba91c7201c7b78095205d201e049809b1f150f1e3cc853d062e0edc1e346398c72418a2bdc807041612c42bd86048e5b0bd419b42c3894a0b0a03fc4d300fd16862d088e286230944188447b8b42243a10dc5e30e5900a62f18028841f086c107401b88f6006a0e3c5d9038d0cb62f0832c866b4c1c19a424389fe090a333c5850ccd1c7e04a871e8e47028c39146498ab619220b4c48102d123962f780d88ec7177c5d640b1890a02c2084c5610211147e2eb8762818b05cc062400b85aa002a0b1c1630a3d22e647288b8924b172c91449238b8e487a15ac42f056a0dac57c491f8f92448a48ec7b7021924260498fc488cf119c48488f0900f10ac403873d1611246e1848ad89233026c8284911867e0a6a487c55f0c021232486cff50126421a484c9090bb22a54485d05101263eaa403c175100e0802484c5d9152a17344804907a14e024c80f4905a14a024c80e4903a142024c80c4901a10623fe0498ff091c7149c471848c8d270a0466d446788ce1a4c47848fb93f244f247cd14711ef17148b448f3a2822c248a2469389a6176434948f1a22223be2e6918088cf1ff423388eb813a4142233c4670ff9239604e906091c7159c2d348dd8a4e251a3fec7fd2259236e0498fe691b3024c7f448d7a0e2233e0498fd89173416c0498fb8901f173490a4467813a2262062c8b9119e028435e80c502fe232c46b853d15da2d14258887b101e000423348d79172223644688d291ab028435e48cf919e22e444680a10d7a234c29e92790ed9234e04b900e919f22e4465c09d1193025c7be48c58126403a461c85f117b026c35e48bb8a7a21ec5a248b98ffa229c42f86bd0b9a22c604a8ff0915729dc2668742914f22343bb48a1812a3f8244fc3c90771227604b9006913702647be48998b9a420a446c5cd111302647f848878b96428a43fc0a30d79061610484270309203e0a5933310f600ec031880f00c921ee9998567143121e68098093213521de04c809f1f01158e2b184a690e7109c3f287cb250a49a4438c2d307c521be04d80951ee91b6e36d800d0dc121b62e2923490d717348e744b5896612d484548698b8e4862430c5c72021212e04b8ff0818b0314400c0970fe91fa62698aec8f3f17148084329988e0452062c0c50652200a264c0991fc10ca63cf84c90d7a217c22d83b109921af499f828f07d21afc3f483290b8e2184425922e8fd3132435e88930d71031606287fc8c3b0ff401b40c58c3a132435e885f018a3d7430e80c501323bd2062c4c90d7a4cfc147885f1126177c35f87e9237a081c194922d1b86224c8de933f051e0c5c2ef880103a6172c3d085c1018a491a3f4c4c90d7a4cfc14788930d7e1fa4194886781323f423f4c4c90fd202643d08ffe8fd31af499f828f062e224c2ef86bf0fd206b443388611b8648c2433c09f20d91fa635e933f051e1e5c44985df0d7e231c37b87d510c21fa230ec3b10c3a0ec426486bd10be48dc431c099200d1fc6646800d15150ca6214820706521fc4061814490c310ac04f832890bf2bb429e82f10f2e4cfc18b83c705aa0a3437d83b687bf10ac1ef44c98992206242ec09b012a3b9a42dc0a101363c1241ad27909a614bc245815901ee33441c1883490b33c1c429c5c51e211f8695a876e899313243f080f110a6028404a8859085204147f085b119b1216604a809b014203c47f08fff10b23df2429c3b110a5216660b8a4e89930284264809510af17347ec44c98b621322426c5cb247d132626483b1012a214c21481051fa1132626485b10ff91326428809507621f8442984c91f8e121c08284d3083e10ac99a8fe4899303c404d8f7d182e49e426992b70f421434292852f051e132414a83c90772107c4268855a5564ba45a84853812a401a428c0951ffd213e5ab91c6909b3f547f283db96a60f6a082c207020a4ae402d80ff02024b0a082c78f0fa2041456a48218bbe2082082c10507c5212e3d0924a9093172c2e69212908f17348fe4845851e4aaa421c095201d20a62e5921a8fb3028c04a8ffc876313d41d8882922a90ec641485cd0fb214fc3ee887d076248123ecc8290fb213d487e4047808e4cca418d0db094a4382414c829070e20c44154829905220c485a483f814a026404f8f72906f10b459083da9063029441883870ff920c641487328027004c3e1423f888e08fc3a64829890220a2416c3cb06f920a63ec8ce490432b643288bac903317347a548138b9a171c842480f883e08140c247df8b9a1f7a401c5c723c11ffe2e685c724391ff62e691cc8feb17347f847e98b96493a3f2c7930f120824933873d03111f8605187768fbf172c90543db8f121e4c1ed47d98b9a028c27a92048fab172c8e147c98b9a46b23d8c5c723891ebe2e685c7241d132626480e502b11e962e680748f3f171c7b1478181423d123bdc6f705191de605686408eef173490242c396e60b0c26684c30811121e050809501363dca1fac5390eee))) (q (q (ReplayFast.packedGroup 6 0x16a6247868f0915115664c845517e1058638481608a073ec42e18fac822f19b402a407f822e140c03f85d50d323c3a03fc80b0b5220d403f882909a62bb4314438f90ba3bf203fc5a907b20e3c03f8283000625a4137438f822e0e3c2d485031e0e3c4c78b8f190e1205fc42985c91e2a2344141800504de3a041b183fd0bee0b041c9835119ee08dc69b81ed0c1a245c5964835822e255c7a24829822e140c787480b962a174428181170d3221623f4c09b01263ba2281c11701263bd225ec8f51e950f7e468828304de0d8c160838b1b2233da1d9c5d107122362148c0c3144904de56b8f62822f262c1d9880b052216a41c7817f022e04dc2ef83df097a256c281842b0e4e284c08282830bf740fc2e49034826f0ecc1488927022e202c2d4838f0c5216c42fd842b127a04dc393cf71012a40c2314cc1709a649e4068848b0a4a1b4c311c4fd095d17ee4938503a07a02547c04137820a171481a41178766202c14881370bbe256c2fd838f05220ecc09b880b0bbe256c97a8297022e140a25ec59f014e0c5413d82c106d612f209bc3b30522249c2fd838f05220ecc40585b1124e04da2fdc09301363e7209bc2970a0610ac04992ab026e3e343c285fb1f2d140e04d872687bf134c93c8aed0a5e056427e866f0bbe1bdc414892887670ecc1c7880b07be236c41a43df87660e3c40582910a06177c0bf809d07be1bdc4148929012e3e121efd25112f618a21d9c38f10160a4428185df02fe0ecc1ef87e90c461bdc41489291ee61c7c29e86db15d920a6005829a8fd325fc838462390aa25ec83a43df87660e3c40582910d7e1204050809707be3e643f48f8087bf0a4c215820d147605143c48785250a20141ef8b510c4a152c45743b3871e202c14885030bbe4bd414b809d01263f9408bc42b041a20a4955850d0f121e14247848d0db6045c9428805099a0ed41d9860100b20f7c311806d07ee191c23f4835a3da25ec83d4503852216a446b850309a62bb400188348a07140c04b8f7f0b8a3dd246bc0b5013a024c7f185c511ad202e3d0829193160a442d4838f10160a0c001826f127e25a693c800f149d24fe468828304de0d8c0bf82c107160d4467b8d371b2207b450988cfa0da024c7e8480b871e0a4440583d900fe201c467893f2116423484387670af6147483484ff206924fe49f809301363fd47c8896909ff178c15a407f89a6122c33786ad09fe01fc1dc49798b92494a4a1c5c90126406a405c98b052217442d4838910162366468828305363654137480b9016174434c8389119f233c04988d8927f422c0498ff8927b3dfc04a903a9017174434c83890b9217144c2809320450a46148880b0baa1a6483a85d51279202e49f838f1016250c93c850d12f2478a4bfd1cf12f71d6c4bcc20d16a21d4c3e8813524d64a4c95b4943901624fc1c792790a1a025c80c901d0ece407a464cad7241d202e49f8291071e16a4464907b20fa41e4215820d1646202c94280051d6623b483848c98522232249fc2910ba20e2434c85030ba21a64148893f0ba20e2434c89ac91b33fcc2e18ff6919f42242e1908490ab17248f542919316215405a838f013a024c7f2820d119e0a4495548cf88561e14402862512861c2446c485590aa0274467496da3c2170c8f248558ba2027404983890b8a3f8a2d4c38f12da03147968979071e25b44bf898312fe25ec4b6885f182e0e3c35e80c509020e9c21581050b62411c2d492b70a1a0a3c42a4983818a415496a869892ff25b4461897b871e25e44b6897b018a25fc82884d315da1af4050911b226210ac082497f808a1af405087fc92f702743fe49798f4225b24bac0931f4525b64c5896c92e30ba4365496d92c20e3c4b5896d22c225c42869279121525ce82580931f4925c68ae876722c525be45f809320a125b62e69215242e3fc490887670126143493c908292d717441c48962864f1ffc19349699ff615ec7e449679f4a17147d649658af6458a4b1c7f90f5e456a4b0c8191e59257e04b8eea92af025c77a493f812e3dd2443c84911f520a65a887530fa2030452546d1910e4142281c4e520e1125624a8503105244fa281c5c90b9a45921c7c93f071e1764281824b1506130c1538b6512ae119c2e082830d46000c137867703c21b44377824492bb0a74153833503b60d144634957871e176434c894d9202201e2e489bf0126428a3a3cc2102ba076a361c7c50d85190e14e82a70f8a114420dcc8503b50e3e4c5838f23010f2604a8fba871f255c4a6893f07b2190c2df895b182e0e3c269927901a214bc29284fd052a1d1c369883507920ee420d846f166a275a3a3c5bf12b6305c06884fd0cdd0e3e32185bf12ae253449f880709d21bdc00487470d4e128433b8283118e09c4174830b1b1e2b64545850d071e19546b2876307ee074c2e688e1220d201e49f894d12ae190c2df880712b714f45768317267e30343714927924e217a403d061013617148644643927e1a644a692f5078e201c32143c790be2bb497a83c692af174496b894d931625348c0495384162c0a4a6c93f12ae1a642e885c508ce465c4a685c912a525662f482b4921324248324957a0c2024c7e04953a33625461418278929b3cf48cf919d22e215ec8cc493f9272176434c893e929747944a4c5c92399121e2438f8e928b) (ReplayFast.packedGroup 6 0xe7c2e285cd25fe465c88881ed0ec90f5e9378824879725e490a43bd92ea41221ddc8cb12810ed6576853d168a177c37a86f90db50e7e274918086ef0fc435b8b29080a14b4163854f09862922191c07f088214e43a4429191ba01fc278853b073e0a441de92f709190b0e16185bf00fe110435b851907e20fd4296874308ee0b1c26184a107720f2c282854f16521562162c5cd0006448a161c07f0882306c26680790a46128c1f7856911d10afe90885c9249d053e15e814f02290a6604b8f6c852325f426684c300fe16bc1de42498126405a0afc0931fe5055e56f90ea828326b4841413f8b9a458209ecae7235903ee4e388c8817b27f48d6407f817a01fc07d815f131604f4269813f02ad04f614883bb028204f42fd813d049105064c5814101f601fc05e83df0bc21b4c06c4291827a0b0c81c824981263e5209ec98b00fe03ec0af80bd01e204f42698157a4f2034424586d30a46188a09ec09b012a3df207dc07f01f604f409f8f2301f61e0209ec13d01f60eec791413d90b603ee03f84a5017a04f40a080fb09a604fc12440fb852201fc09e8141094a055c07d8299174e0a5a14cc07f0bde14ec1cf84f10f16324421e85a70ad60a542618c11091503ee03f84a501f6421c04e91ce81f701fc09e8b1f01f6422c04e91d081f70a640ab807f057e417407d9070857f0a64384807f027a055c14885ef013a45dc86c820d102e1e2c3c2841f17b10a660a0908d013a474a148c07f027a050425280bd01e20a442698249a4f2000c37385230d3205642ec87ef09fa122c14b83570a8609242574291827a02f403f84a5028203c40ab829703da0a4404d80a109c90a5e2f78d4116020d942be88828523028404d907083430ee4296882c82af01fc09e85ef25f504f603f8291027a055c2ea8699077640d42e285c10bc240ea0abc13d052e0a440a0807f02ae04fc86f807f027e12940d08299220a0d6404b8f9e8533025c7c641a1a19a433c85f90cb05ea1d6a0abc3bb2082410c819903106b240ba09fc53b24f104f603f84a5052e031c148814109020e9c0788323057e19fc2ea84d10d32055c050905b20ce41e483e8cef0c5e0be458b8a2702421e3c09f813d24d613040d087ed058a1e8c14c42bf81420afc04a8fe6857f0afc05091a300fe12941da8377012a3f921dac0a10282479a1bbc2f90eb50afe14880a120e90a5e14885d9052e1a641dd9038852f1764148807f017a03c4050907509a63264948871100060f5c21e85068523262c148415797de055c1b686a8852302d41dd8291013618a2148c3a700fe12940a083b5016a0eec15f80c70d96026c04e90c108620a5c677837705222c32365c14100fe129454080b507760e9c1da82bf018e026c04e8431a1ca4304418829719de1c2458843bb80fe26a403f84f1073e14ec26184cd0b4e15ac14a843108e60eea314c09d21c5183e309860f03ee04721dac2c30136027486f42c387ce01fa0a0c07f0c52050429c8b7305860ed4548462980fe17ac1fa85c080ff01fc3c3445595da14f43f8407f80fe02f4365862908aa276c4a883e888ab01fc22a86cb017a18a44ed8283142646ea365c07f23b601fc44e43c7878e16fc4ad46c393621b0a22ac45500fe463c03f868f8cda0fa224ec9b10e8e170400185f103c21bba22ac07f017a1274269918f0006176422a837889e7276c8fe449d80fe4254049900687db024c7f643e9946247f21dfc6bb1ac90dfe884809d208902f605e8f2d103202f61f483ed017a0efc29d837f22c10efe1df83e907da202c05e849d09e6057c36590570d1e20a489246cb87da0efc45290508d1f415c34790ba89e713cc2ea8549940a0152279c09b2175127605e83e907620fb41df916b114a0dfc82c853b013642f205ec3e9077e057c05e853b073e1234247810f022a130c26682ff080e2e6a05ec3bf07d212940af83ed1016127405e84f320a102f61d8867f0bea02f404d90b8893b202c1f483b107da0efc0af849d0a76239493c8115224e41641748548893b0fb41f483b1217a026c279905882bf305c69189130a7649e40af40bd852e02d40bf820d0e124aac24e8785096220e4247848b0a1a1b2c174826f119a2bec0638933017a28ca405c3ed22220fa41f6885300a90fb62e683ec8d1f4adc17c8a108beb2a046d385f48adb14ec06c43ed87d20fb43d792150bc2370a1f6c68f07da0fa425288ff1016226424191810d3249e44148709041a13c428691ad0ada43aa414c3bf07d217bc15a84f28d1f0fa442987ae87db0fa45b98141098613341da83ed08121eba1f4c07f0d1e453a1dfc3bf00fe0fa4252914e87d301fc1df84a5162a0fa2279c6990b7e13ca1dfc7fd077e01fc4149153013a415434c85bf09e213ce2cd852d0a46134c0ac84fd058e13cc0038431113d20a61df84838b9a48421dfc3bf09063cb23c3c07f1eb1120e40c83bf931620a404e883509ea21548b1916101f708341498a3b0f0a1e1c4028483164605d420f84b107720efc2df859b07e2122c29680fa90ab44442ec86992096171482988538bc24bea41ac07f229d20a604e868f1132134c34c859b09161ebc424852d0942150a1f3c39f0a76092c97d848d099a0f9c07d89769017173490b475b84161d6c53e468f8b9a18a603f91fc8c1b151c24645f784da30bc14683830641)) (q (ReplayFast.packedGroup 6 0x2034216875688e73ecc04a90ba88db10b439a4467885a32f2229cfb5012a42f221ec5f704e110e6250827d0d6a19e2218c4090aed106e084914f0fee45542f3856d07ff42d404a8faa87eb025477543e9814642d21f3c84121650f7e05190b282131fdc08443c78bde0ad21d9c09f20a10ebe04c8fae86f302647d3432f963a08e2191c09f209504268a7810922aa14ec06c85e112c504268a7914b22aa04243fe42bb812a3ed2084c10922ba0ec485a91631e5a10b404d9051114a176c8b0831b224604a402a412f8bb61702084d13d13f201542f080d90b82148c29685db01a21314250848a81a31784195840907e101762f080d90a462ca4206832b098e13f41e980d501a20a7c02e81fb009a04bc084834304dd0a8679987091e610a4615083e6851702547d0414f971e053a125c0a50041090e3d792fd242d08ce1818669021d08862a08561021906865a8842b0416332c4e040f3803e1dda03fc14b0e8101e62e687f6804f03148aa4025814a1ff2010c021003e273a010d205003f01fc01384d30916007c220855d0342090c1dc401f804e01fc00f832f0441007e01380210d3216fc269848f0916156c12582bb00f201fc1198001003e0a2c2448b630772055435092b701a2000c154802500d208c412a888107d1008601384d300fe008407984410aba0ee4121848a81e70a44010c1a100fe009c269898b00420dac07941a1804e134c03f84410ade06842ae42bb80f2009c26983d9091e122c15d83230cce2d8a191c2bb004e0cbc03f42bb8646009c26982bb091e122c2ad83d900f2262c00f85050d79007e01384d300fe1994072801f0d390c8e01382bb0d3216fc269848b091e0f64191817f00f201fc11980f109122d8c14583b902aa199c95b80d10002000c15480250d4201a411882551102258a15dc3d905760a421bbd0d9012a3f6215dc07f004e134c4c5832302fe0dac1ec80f380f249e4245848916c60ee40aa877f256e038c01280f305750dae0a5866517aa038c00b82bb06d6018a110c02709a601e493c848b09122d8c1dc85a504421dfa197c14b149d0c8e1ec82910006119a010c02709a60cbc1bc807f0042007c571806101a10a4603c802709a601fc93c848b0cce2d8c0a580f680f3009c03f807909a6122c34c85bf064608cc1488377075e001433786ad0926195c0b389c6875f0ddc1d780c513f20a421d7c291004e01fc03c84d3049608cc1fa4377804e01fc03c85b109a6122c24785250d3216fc57684a106a614441dc847908e62cd449b80a102ad01e603c802709a62bb414885c9220602544df4291804e134c57681c7916243aa0bac0a121d501e603f802709a6122c24785250d3216fc19184a106a614441dc847908e62cd41f4802709a6123c292848b09420d4c03f8511077201e44c58aed0da61a642df847908e62cd449b802709a62bb403f8079000a123c292848b09420d4c28883b90d3216fc23c8473166a14340ba85c5014244020bac13d02ea43ac1798a0b1da905d605090ec82df0ffc51a407980fe009c269848f0a4a122c250851106a60ee423986990b7e11e459a8962804f262c482843d00f20eec013817f0b6224042838a75004e0eec03c85b1087a05fc283816e80f301e44808a7500f205be4a1890080f30eec21e807f00f22374002845311a2009c0bf828304de0d8c16082db1b521284288816f08da12c41e383b319b608f469b81d305d20a3c0ba906d037e1e3c40e868b120e1c24481417581263f444838553120501e621e802702fe01e44808a75087a2404013817f128601e61dd84e507bd009e1dd843d004e10c414580790b62141c1cf4079899a01fc1dd8003000a176410e81c7083610e46a6806a804f01fc1dd843d004e106c0ba856920be01e4247853b231d01e6148807882eb10f403f80270776106c1cf807f077610f40028027078e000c20d890107660a0c46888dd04de336c147836305d208f41608d3707260b6c0e982311b521284288816f00ce11b403684b122e206fc3c78793103a1d4430e8ecf02ea3b32013c3bb087a001422984c1093a009c1ef8377075e01e482f43af899a130c03f84410aae0ebc3a184770af101e60498fbc804f01e4013449d877610f426083d9004e0f7c1cf4027877610f403f85d9004e2a0c153849d1299130603f83bb087a13041cf84e580fe0eec26086d309ca123a2b4c9a905231334261807f08820a442ab853b0a871ab4246437780fe123c24585a90a4615fc356837708390f7e14183df11a209bc14d83630e5511b6245848f00fe0a0c250826f0a220a54459846d0771141e141827907bd141624786d30b5113961dd807f078e16c414188d10f421a04137836307461884160806b072608c21f6c3ed210113464d882a70e8d106e2ec89b115061d6422882a708350f1e3d083c689832a4c4d8930703b617643ac4453800610f2145c07f0b62123c245897d0ab616fc15a84890a8e0ee431a828b0ccd0f9e13e826c875f0ebc1f3443180fe11042f78cad25ba0ddc46682b50a5a114c3a1806b007e11dc2188b1c894b3f24049906887cf01fc26188aa80f301fc37384410bb2092c1f38bfd0b5a01e221ec9010b9a25ba1bbc5e106ed10c603f84410bde302c35b85190a5a1e2c20e80890e850b0e5ef908285230a44161437780fe11043c5837687eb) (q (ReplayFast.packedGroup 6 0x1a141aa83f901ed04fe35f8427090244a4795820b0176123c258835d253e1cec934868506aa0bcc2a580f78f8e0b443cd40bb8a1a14f419b82f30d79023e1d3805d07b200340db84270cde023c06380bb06f600bc2fa813f01ee082c2bd8b3b0afa445a09fd1190ad20416169859081ef3cc42768f268177109c05d842701ee169c28683e30fa21f5c39f8ac9257202d42e2869d0656082c114895300b2119c526870d0e16051c9b384a881ef04fc05a842701ee169c28683e30fa24a043b78e2d1cc61cb472e40f7884e0414195872b041603da082cf33226a45ac88c810508c9023e006805d0cde023c10082a11e5a25948b042a18cde0174213800d0176023c09f820189aa04e428f828906e2188a09fc32b0d3a00043958ebf226623b43b08200817744a48a38f2b05ea23cc2ea8336811f0e9c1ec81b7084e023c1bd802f055a18ec2fa827119a60f4417480bb09620d747958e2d05420f145e2408f884e023c195857904161a7439580f79cba44cc5f9876e811f44a48a38f2b05ea15e4479400d801a242a024c85f0087246435e404191d60ef2006c05d084e19bc1d3913d001a010c020887322210106000837b055a0cf41388a1f185e0dd417481fd00924c1c0d58d1f040a010496183fd07f6143424e8ec080930ab46178271152a16fc1ec83211a460d941e9862d17720b8c2678069089e11ac237861312c5010e337800d227a0174021885f00921af2021c37b084e010c017808f0d7a21cc88c8073222d023e0a5800701ee12c42429269171e4ccc3e382e900761e44662806280871584156863b04e230bc21e827d06420e141b281b30c590036337800d0002010c45d86ca8093025445f40438cde44f402e842700921af40478043226a269488440438d7a109c2fd80430785023e1ec86bd0b1204fc213807322c50126337800d227a017404787fd0092139417a836b0b4e14343a5911086d7025c7d940498296000421383d9074e19fc1b584b11502012488c868b0e1214441fe850d143216743a78bda80930824024408f8cde0034000805d046a1a8428687fd22c2109c2889162801b44f402e866f011e0034365449d8bbe123c24687f10db6159437a400d829614f45768b450b722e3c2d3800d0ace171437a8a8b09a644ba047c42707b21a7404786bd1aea01cc019851d0e961f44940876f1cb61624730408f884e1274047850d07c64a7c3e884b1250249ac5ea876f051e133472d408f811e001a24ec69d084e15e424e850d07c61f44940876f0aa63972039c7090a3a01ca276c427041216441698c2689cf143424ec08f0d41017602e914e85971ad4247412d891a2e64247405d8cde04b402e82cb17be026c59943f58a76123424784f709c216344f7433d82960ab4696863b04e230bc1ba891b051901768a7866f00ba0b2c19e837b0762114c1fa8479982e3cb4239c2ad177209c425885ae867b19bc16586ca8657257c79442cb89e2152202ec05d0cde0e9c16582650656106a145c28b215d0cae00086a909ea2a54156863b0b3609c450f8375087a09f456c852306561d7c691806a8597000433786a90d95007600e80d480bb01748a7408f82962e3c999833d00760c741b2806280bb04b433783a7011e099402e82cb08350fd6239849d08f20fd478d449da15e127479342cb952a0ab42788c17177234b406784c701dd0176003804700ba13b404a8966811f04b433787350dce0b2c27386210a0e39748588f2922120f14047862e89cf13d429d813b0b4e1cbc27342cb85961b2a310c621076244d2310c3b10bf50b2e373853b09ea169c3109133226a3ca488482cb0981188604b8fb505ea3bac71c842d1382208c3104735800e1cd409d853b0d951cd6273857909ea1b9c397c8f70e570bd404b8fb31dd61c462168b088dcf001c02386cb8e5e141c858469d89ca44d22fdc0a1217904b689c8973025a17ec000866f06f6451434e910b0762451c23c8f2b0d520f9a34eca95055a13c413884f50d391ad6258835c8d3b0ab4617832106ca18b400e83d28bf719bc096837b228a1a7488582090762451c23c85fb1e551aa629d86a190f612322fdc66f0762451c1bd91451f4a001c04a90b30a7617ec247841f0962309a34eca9509e20f9a096c6992251011e0a5853b021e011c09689a907de131c1954699812e3e922b4c56922311a2e0008ebc8cdf1fdc8aa466787ee312a224c9f901cb2b641364017819e035c07280170892136211ac2b70272147c2eb86671b3a0074454814b0469199e15b851f0caf0074067462990fa14fc2ce4623911606aa310ce951dd601bc45b461d829629645ea461b878a01bc216820b17e91416282912c8bf7052c03582390076020c30d810c8bef17dc61391448bef44ec25991448ae72a342b9806a823311dc08c82388bab14342d345af85d20d722d3c4d5091d164621383e30fa249ac3a5873d099915fe41e9044816302c42708591021d15f65098af10d762ce22bcc5d7056e135450a456f826a12c45dc456b8f221f4c0d0407385f201ca2b4c8371e651586156814b17aa34b4587455da5d601622abc42d0416309a2a9ce610a230bd438480728a0f028404b8f888a0b025c0528fa889cb025c7da44d3812e3eb2266c2090311130e25d8552898310b41068c26863710b418d449d885a0c6c15d44798972) (ReplayFast.packedGroup 6 0xc7c1c183850a2a0d9c098416b8b8e027c84f4109843a143c275814b0e9e018c238844f0b46161c2c68109010205aa05dc093212d008604a86bc802f005c010887f002e02ec04c809f03323df20f5c5cd048502ee04c80bb014a215a0cdc5cd124502ee00b877d0047003c1d740178046005c35280bb1ffa025c8ea40bb802e1a9405d4017804648b401180170fb21af200bc0bb0046005c04c809f1eed02ee01180990e0d008e01180bb10861af2039c42700e502ee43f802381ee066c01186a519360cda011c19b0ba607ac6cc822b17221e0c07b836b0176008c22882a70daa21220f5c19b056e1a9464d883f037707ac0dd42b7833603dc15b832f0ac2174c46285c7071242621d9d0050126424a197c19b056e027c2b0889a856f0dac05d41eb813a024c7ef41bba0e6025c7bd419b83361ddc07b419b83361a940f5883e83370dac0cd82b7057a027c0dd842710ed0af604c809f1f0d0ade04f9094837706ec1de419b81ee0dac00b8099014a21ac15b8fe68047052c36081970046066a15bcfe90e2e3f7207bc0c7172203dc7d48505055a0ada12fc41f00cd03de063850517220ab41d940bb8ba608ac3c187ad17220c3c6cc8023065e0af4228844d06da02ea011c14b04be018c07b80230cc90c3e3d685d304561dcc187825d0fd50dae195836b0eda08ca1b5c32b06d61ddc021436b8656010c1b585cd14110ed617c8a7c86d70cac1e9823306d60ed408f809f24590f4e19580430eee0dac1da832b00860f0e04f8898877b02647c243b58d4a005e156814b002e15821bcc4510da90dae195823586d608d4918432b8ba60caa11ac04306d6120a0f5c23503d50cae223822b06561d321b8cfeb012641fa1b5c00f111a1ff21aac0991fb506a66ac81fd035200aa19ec37503b50cde41f8776865f1f8c0354287850e19ea195c0670aea065a16cc44b0c25097e08a85bd021d06ce16e81b305b20a3412f8762864f2a8c0c4400f8cde007c30c800f22950aee2df82b485730c4c3d542b78126413a0ccc561055a052c32b819884d7176415688a316c21b146b7826a85170d143bd428985d23062119c04306f24522110c0b7011d0186030859c83d7175c0a582b705121b04265414f803e452a0a2c01f0bde06b2084c233022902ee110814e80a70cbc5704043a2ba003e179800d0b62014c021800d05e6003c0848053051610bc157828f084e15fc05d820d03d6051406190508517031c179800f0212014c006828b056a178c4b98313057233ac69184630a1a171419342b9856a178c24a842f054e12b4189828115b207941af8c450a622472145d05901263ed2029c00f0212031c179800d06f6014c60b86bd057600cc3e8926b057213bc04a84b101ae0a2c4228eea864f459c797876722250ae65dc8161896213ba029c427056a10bc2f1828f055a23e40b082b50bc6014a0b0cf2b228a058488541098212010c179800d056a178c02a4109801a003c21383d905e6031c1bd810905421af401987d1159213bc017809509623ecc2478b2316c6081454642a1862612b40a58c73171e04342938d55068610fc15c4109a28e114c15082b4801f0bcc13283a7001e106a01ec3830211003e01e914f018e0bcc00688e50736233429d800f008608a668f8d2d041d00f6179800d007a453a095c21d056a10bc2568d1b0b7e0a9c16c8ccc807700ec0a5822902550c8e04b88be85e744b404b8faa85c70f14168c3fd0d0508a6275814b0d42161c50e8089089d04ae10e812b143a1d0423881970b7e144a01dc14b02562874238803b089e14c499941f18a62113a0d6c53b0f16324432c8456818f4574063915482130e4c14f80e4818f0424063800d03e20ecc05186bd062616c40d684ff04510a862f188f683e30424051800d078e42d201ec5ef1a920a8410e82cf1a822be45b8881b086a096401e80911a96076a046c5ef027607c42068071011a091a165c40325ba32445e98456821304248aa42b18dda49a2114c8f70b8a0c9c38b91508213031c0528b18820317bc10e8b711a8210040808a9d05460c7c0ed814b04b22872080c5ef043a2dc46a084010eea04040c9831f04ae0e0c1b380170365031e8a08897001a44ec89480c7227216c48a3809f0e2e412c1149144818f44ec191800d112e44a41ec83a705623cac2168109122a451c2f786a50bee081457c80c68563003444b912907b20e9c08482a19a9208741568d411a3e0b641364229856210bc43f420187b2106a0d0ccdf04060bbc1c2831e827f17bc1c0838d046e2dc2080c4eb088a187207bc5850a8216ac26c40c787be44ea047c4550769017625c83db0f9a1c92024c7cd0edd00368ae800d2245011e02386a8803b135415b851f003a15e2020c4a10b690036337808f001a0124020400d801a023c02e866f0082031c05d857f0b220b4c41b40c7805e109c05d820b018e18cc15785d704e217f4174867106ba0e4406186d0818f031c2bd905701263eca063c20b084e41648b580ed0f8e1d543c887d3059a068435e40bb9dfe024c77540418082023e1d3805d07b200340db84270cde023c05d885f0d7a305c43980f7018e3c9c1058a2b01ff040407f833681ef217c23c40bb8cde017400680b5011e04fc79680f70d7a44b405d82f3059503de10586bf084e12040788aed09620d7494f873b24d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f1c3aa8791100a07640a340c383a2016c05382b90f9103061568271091e042c5dc40a780b2226202dc1d10d4a07440808c1700b20b7402d86bd014e120c23985cd0181029e16e80a70d7a016c0e8810100b2120c9838d8f06c2173407f9080814f016c0e8810100b20b740538483182e11cc2e690350183423418d908a814f4c1c29c85eb16e6363c37184b105d20d74241405b890617340e8810105ba016460b805b0d7a029c0609069177246d40b091aa8183074408082dd00b2305c02d8899055a18ec0678271185e08a418381ab19a600bc42340a78b9a030405391b0818317340539069152a2ee42df91ab005e0b7c24286da814f17b4053831525fe25740c881cb03ce1eba02dc05903a2040460b805b09622ee444c405b820213d42e6805903a2016c84381992361016e02c82dd020207446e487c710721f240cc88e5119a422c846850d051101660e886a50b9a03b406082dd0202016425884bb091e143491184bb2406030c4a94059818203b40e888bd01e20b7402c80931fe90166132842d041637243ce835d0f8e1d543c8880500b6016440481d90c4a050c0ea810d05f6155c363929f24050436234824d0f52205432640ed8b9a030405a82dd0202007c076856d0a761784247812d096218d408a82e906ba21a2076c0c105ba040408684bb01d9043627a83a1085a082c6e487c70eaa0b34878855721e503060e886a505ba074408080c1036e22f42e691b3016a0c4c21784ad18e60a9c2d0835b0962123c29887b7021a0d0c6aa81e503b50d6e1ad9202836f030408081b70ada17bc2f087b0836f173406080ed813643c2060c2dd0202007c0e884bb01da0f640db8391117a0d6c2e6801f016a12ec413850d025a18d42fa91b5236212ec15880c106d50d6e217835b104d0e4646181d081db17342e380ed108d0dae216870914e103b616e81d1020213d41b5839101da0e8604d90ee81db03b438487c70f9220e447288cd0a1a25c21c8c09b21e50d6e286848f160a118a07fc0ff0856082c4a983910a1a0ba4246826f0dbe1b8c33985df076d0b7e2b2863b0ce61bd216ec2e5020109ae00f922a82031734080420f8b8a48e20ccc5ef078e0ab4466863b041e066416e819283330ae41568d49041e0e840c941018eee3d2c1e1826b0202074416f8199013e0d6c84582ad01be07142e580e5244d0d6e1fd82ad01be0714072892506b621321fdd08d06b642020ccc26b02020b7c43f80f103a2066404f880f080647fc1ad92248333027c15c819921190b7e0e882df0ba62a5425a809f2102028c3fc86bd104e421418b8a2f0da10b7e0e882df0132027c20087a71ee90b7e0e8831511261eac22241018eee3d2c08083fb05bd1116051809f20690b7e13582df141203c404f880f2422100e259842d08da1f1c3aa88050b8e051c3e442df85be2822200c0a3013e434c877903506c3082c21687ab05d20e442b7835c841f0ab410742df878e0742107c20f05be1c0a0a3c20b0f3a016402d86250952160c1b09367028d09ae13583fb8ba60e243d743c38d4a0742135c76d0eee1ebc1fd81b504d60f0a1fdc92f0f9109ae13581d183a20ef61de8117822e010a1fcc8a121bd0f8e3aa856a87bf472c04c8fd887a71c7c24343bd90021ff21d7c4c923b9090e336824286d713c497285c10bc246ba1b4c53f0fba0cdc05b81f48697029490243378ba61ca2197c0a1012e38da187ce55078a43a214cc09d05310c16050873283a307448a581d1049644b20e8c3050ed905262f4821f19721cdc117814903a10c1612587fc848702dc22a42358bbe090a0f5c00f1f5d077604b80a51ff905563b6821a826335746b2401980321ff201dc01f236d006600c92ef0032235400b808f12c500663fe801903d604c42878017003e0f6401d88ca8263005c0f583d90262077439884b702aa0e8c5b6401980320bcc00b823505cb007c3b6423585e61f240f582f3002e17342419217101e109c039882f0a221af427388988033006446a421b801e45320f5c96303d6211c17941eb8ffa0bcc42485e1002e17042cd85230a5a02740688041113105ae5768b450a7a052c45d84cf098e1b3207bc04707e90096007915c802f009400b92fd00aa009400b86bf03d5031e299914a804b0094336816a804b03dc063801702d6009411a87de82d705ac977801682d7086c07bc0f70ba60e240b540f7804a03dc00b816b109208d62ef86a5260e0f3400486f7071a1a9c33b88c706ea06cc49a416b804a03dc0b580170f4e21fa07bc0f7229500962828235004a173400b8af30cda481a10dc45b018d006611587ad0436018c00c830e856f113c02942438df60c1210dc5d30456086a119c34b009b0144026421b82961f8a0e4c00f22b106ee1c491568333420484387172115031e063914882e31734021412b85ca0b6c0c941018bae28143d74017802e0424287810102563f9404c91de820304ac00b81090202003c22f88028257005c084824b0201042610e812b021206642df8401039a2dc4183881b04b2076c14e8b7902e2064a0ccc1090256087425b8ccd0f060a9c18881db05fa09bc1a081c8821308741568d1f096e36b42df82dd06d1040600b850f0466040408486bd0262086c04a8860826308742df81310801042643f8101820206ec41f8101802e0404084413196e2) (ReplayFast.packedGroup 6 0x240208cc65f017a172413a83890cbe01dc06d800523fa017425e80031fe2024c84186a1029614c4293811d146e131c14a864f0232359213ac65f01f5097e3508c530a1a09d206dc27f19b501de12f80db00ee1724881828304f2055a12fd0eb01b7007c06d885083c709543af40db80ee16c40018077003e22c404a89bf11a20a0c147826f04f205741838d9119ee19dc14d81db06f64b8434a81e325ca34dc0ce8311030e036c3f08e4480ef000c1ad90d506b6007c12f835b00ee00141b98355012a0dda1b9c35506e60f141c880951faa0b4427a8fcc8723025474c4373812a38f21adc35b00ee0dcc8818283072203d428d81230e1d0e4614188d105361bdc0ab437386b61724875435b803e0d6c428436b8d4e19da1adc07706b622c41b5809506e640641bbc5e5137e234414192db05361bdc4cf4373878a00140b987e50ae203d43e58ea90db20b442588b7320190dae04a8e4486b71724458407780ee0d6c869899702fe0daa12fc0951f9501de00f817f00ee097c87385c906d643e212fc0770402007c0bf809506d6400a100c5c9040103d610488d105060a3c13780f5099901de1ad83730b9205fc03b839106d63e6a03bc377078a440c4688283051e0aa413782e906420cec19f8241050e06742508187002a125c03b87890f1e12c403687cb0382046c3b7820504be305a1c8c17f06d6024c81f437782fe0dac72c4373a1d60d6e45885c9012a05fc04d837306f626fc468828306b50dce7c1836b91a20a0c137836306420e341c5836186760d760d8824086b70aa4137835992220c821aac0951f910d3610c83cf00d10d0e393809301363e32155c2ab05bd0cbe193801f112a16a2193c48d0d5e04b218ec01f1b450bee6a3848e825f17c409742f7a1120bce0498ff685bf0c2413840ff800603fa166c2311811094e7ca90170512401a02bc05704a5014e223874d0662046402941118dc60374088424d8e46093214cc35523a903fe14c80ff23990ae62ef85c10dee00241188c09036e05ec33b8501094e16b42ad83730c4e2a2a14cc0ff1095094e04b8e428463124c2b1422d814a29ba07fc0ff045a08c4052801f11a508c604b8ffe845b475c00f83ae83c302648ee40ff83c238a40f080ff049613d47378097014202747208e371c6a0ff457688bb09621fcc71541e181fe092c1168ed109ea3b4c04b809d04623a7c7488aed0a7a169c45d84b11d5639fc14981e08463025c0508e92845b03fc125822d09ea0fe41e28aed168a12c424886d90f861eec1d283fd23b508b627a809701423e541e28aed168a12c424886d90f861eec56683a481ff03fc73780971c8903fe07f8ed3012e3a8a07fc0ff07f2058e04b80a11f2903fe14c83c501fe092c0bf82b91fc2024c8ed83fd02661a0c065841f0842109449688dd02c624dc2ee90751e8a2b8411c8053045a01ec0fb831d18a5058e83c8dab1e92052c57082390d4228dc1298d5d05ee19241188bbd14b60d3424d849902c50ae62e283c5012e027480383fd02661a0c065841f0572407c16682ed203a3bd47be829315c208141eb42cd9efe3bdc0a58ae1146e081426a83d70526409215cd02d1f023be40a58ae1146e081426a83d7052640aa14cd1a3012e3f42111d1bb07fa340411183a481ff0a6407f824b1cde0cbc29d8097013a392471a80470b4e38ac1ac8e4681ff0a6412580ff1da6025c050809d1d26171415c40ff8532092c16680ff07f10b763c08f1c81ff171429d82df012603642f082dd20ee082402380ff1e8d0b7e7f185e101b10b762f085e723d10b362e28097014202747ca82b98a7613c415c82930b8217842f3848f204e40842588209064d0ae629d856d0bc2123c81284d51efd0a6612585c505323f1c5ca80950ada434214cc09701423f4c7c682898bc215b2126c24d012e025486e424d9fbe02847c9424b84964774469824b814a13220a6c1db029a0ca42058b12845302740509034843732b469484750c81004e1e280128417277432d88df0b5a35ac5d44207878a39b2100c01f23dd07965ad91ee83c3081c56d40ff885a03fa0ecc9d5097d075652b920483a307148fa41cb8b9249220e4c86d23e907162e485c323e101be1048a52802701bc009892083770aa42254031806219020d3c1a703c105d60ba8376823316cc08c412d803e04b20dbc5df1669066600b847c82c326c43a3415f803e1a220a3c3d301420a620a1c173049504862d6847a822f0e5402d40198032016a02cc17300b1005e00b805a80ab3cb402a866e821b17a415a83e8820310a428b83da81ff1dbc037855c81db110c96e40df803e080202ac01f22960bcc02a804301be44744ac83e681bf010c30f895907fd015602a8043003e086a067c09d0185015602d805505da007c8a58055019e037c3fe88fb22c2444414980a102421af4174853d1919037e06787fd22c645841ac9110819f099400f841b22220176214805c8183179c2b6405b8182016406780ed229244ec06f805a81db0164067814e81bf17442e281ba819f016408b40c3a09e007c82640c18902016c02c81d1013e44f45ef82ad01be071422440a78086086a02dc0590392008c02cc81903a201642e98a9500b619b4409405b80b2174c1c485c70b9a057a02cc2dd03a2040402c805b01e2030c05380c10962120c105842d1b92)) (q (ReplayFast.packedGroup 6 0x9bc14782e900a649cc80c405384de0d8c5ae829b14260cfc1908ef50bce014c198874d088e032409388b3080a2caa01cc93b006f0264002802f201e000c017801501e20a0c468826f142600dc468828304de0ba41479273005e491201bc36316ba0a6c19f83211eba014c05d4015802a3f4404c8015005e46f200ac02f02360a0c00a803700de4014468826f000a000c14782e900fe34dc0ce81831de6027c05180391ef101fe017900511a20a0c1378363013e3de401e844b0b8a4022037c0050236005401b8099050600bc00188d104de0a3c174806f1a6e06740c18f57012602548498039807243ea037c02f11a20a0c13783630126424c01e844b041d00de7f6802f013247ea00ac11b002a01bc05480371a6e407c468828f050609bc174819d0306145c04f80a300fe340463187d080ff000c0028e911cfe3a4c01ccc1f00fd00de468828304de0d8c19d8321050609bc17481d3037e1e4c3a88003000a027c01c8ead1c920af41fe80370f6a4bc40368efb083e08e201cc28304de0ba40e981bf0f264a144688363000a145c5b48d011d4a00e474840a9805e403a037cffb000a00bc7f7851705063a6c00188d104de0ba41b18a0b1fe6027c0518f751f2200f406d844b03b634dc1288a1300fe3bc200ac099002900e601e844a802b0014097811b050605fc00a800311a209bc1b1809301fa00f401c8321071a0d8201cc03d11a20a0c137836305d20a3c001802f01b6076c01c8d37033a09440c1807f1eb900e6468828304de0d8c01e80db03b60ba4001802f03a60604225825b04b206fc4a787eb0f261fbc3a8813107fa4bc401c841f01521534037413194263a2207ec02f212d0056097811b050600bc00188d104de0d8c049809501fa0c8487a90371d76395419d833f04820a1c18783fd033a124400a87bd074903f6017800311a20a0c137836305d20a3c06d813103a634dc0ce82d7250e060c60f9097024601fc14d8f6109b61bf407e413181b600bc468828304de0d8c174828f037e1e3c9359097007a076c50981310302112c12c87eb09b504c69598d36825f02640179204823703c4085c889013226fa07ac09521d103c601781d480ef3ff4049908e805f001403b80cd005e0ad425685e3050603ea066c3170a7a0d7a017c07701b6001400f802f01e215b429d85e1091e12345328d911736043c06683f501ea007c0e8801f168e024c5a640f1805e007c07891b700ee042c141826f06120ba446e800301b6001400f8a13023600f407e844b03b634dc0ce825100fe4a1c7aa411b850601dc137830905d2036c00288dd0cd2234400f817f02360b0411e82db087234dc6d481d30162123c2868371245623841fe8e9d01263ad208dc077050609bc18482e911a20a3c69e82ed089634dc0ce81870f0a1e44933801f2461042e00f8201246503c6017801f00ee036c6c880f118fa042a078c02f003e03c43b541198d42052c3248a368217071400f81c881e301dc06d800517363644017801f01f6234414188dd0cee12841378a1319ee0a6c1aa86970d2206bc7a9848f03b614c4085834d052900be03b80db000a007c017853b091a29945cd810f019a03c41fa40cd8a761234247856d0bce007c02380cd11a20bec35687bf08ae0fba078c07701b615b42f08d910a76123c07880f591a20a0c34b867681e309d403b402f823201dc002801f02fe03c407a91c311a2000c141828f04de04c401782070bb60a6c09785c10c0634dc0ce8187092e1e2425887c1250a088c768402fa36646c48d58fc9236a00bc1588093094212c4834848f0216046a098c07701b6001408c80f101ea470c46e8669035e0a0c13788d10536364407e803d119d03d6078811900ee036c69e8645055603d4468800305060a3c0988355089634dc0ce81870f121f2c2528207075246ec21391c0826303c4176813c81eb41bc0498fd681e301dc06d8005003e05fc124813111a2000c141826f061203c450985db053604bc2e086031a6e08f460f807f01ea3d92078c2b70262092403b88dd01b60a0c468829b1b220014137830901fa10e401e8669003e0b6c6d480b1091e14341a88d3703a617cc17480f105ee094c049909485ef23841fe8ea301263ada15bc07702620a0c0018249000a284c07a82b71e9e3fd404990870d42052c51b84c70c921a8a15bc131000a0a0c03b826f06122374468824901b60a6c6c880fd007a240207ec5dd03b6112c3288d3705b2094420a84170b4a03f432041318492046403b80db000a04c417b82b713b50bde914920105ee489c910870900ba082412f8f50856f001403b80db003e0174188835b06e600bc16880030d5a1abc1e282b71c650dce7b586a10296000c2868a371cfa340425887d125021b621adcee51dc23a3c77187090412097a188c3270a1a16441884131800a046403b80db01f60e2490989bf13b63b7c02e83fd097a000c73d83c50126032c53a841f0d42052c03582390a4e04743158130849301dc3228373049203d4481424986b601dc32285cf07121714124814086e70d6c03b8645100d0d6e03b864512010d566c885f1093e19da1a6c43b06990c4681480932155046603b865f023209d62b685e101f5046632f80bd023209d42e4865f00ee036c00282bf0796485c8fe82090af61c24480825f097909d603b86450b92) (ReplayFast.packedGroup 6 0x3504320825b043503be3a68447066208943b486d70c82019c30589b88197109c1e280ca811b0fcc5fb83f0810317348c2405f80e22954206813b1652157c123808d0102017a011c0230b9a222405780f3004703bc080801500450406057801512d503be00a80af003e4552057c05d0b9a01e400a914a81131fa41c7407980ba173402e80af002a022403c801522a9022600a804300aa22fc0778095216a024c5ef8089000d03be00a88bf00aa010c049814d17bd02be02e8015140501768e680af00ba005402a80ef0f5e17842b681c680bb02bc8fe801500aa3d2c3b680c500ba040490680991ff5040602e8101240902be05780ee81ef30bc13880d717aa054c19040ef91124812076c8c5212d02be05791cc816700543fe40af8262046409a80c501da03dc000812f015e056405980c501de0be404a8ff51c7e067c94340b3800203148798e5321de067c10487b90f0a02cc40285971651056687880951ff102be198874d069e181c2968523080e128424580af0ab104be14487ae820b0344291832c81ef03b407b81c681db04d43b6801501da05e2077c0951ff503b60978001026a03140b380ed020a2374000803d029628dc25884cf098e03bc14a8721010a0a3c11c81b900c504160ac890d0412130c3849081020a1a12076ce732406488c0cf80ec82cf04bc0088166825f04d40628015025e05a48fc8feb23e647dc38480950412024c35e907f0d26097a0b4c135025e06040b386a10a1a211c2c88482825f04bc0b48181802a05e645886bc82d3059c044c8dd011105660ac8ffa82cf00547f8809305850566049908c826b06d400a80dd002a3e9409a8093209605360108011800223740a58a37099e131c14a8085002104d600a8fa5012a1af4003801511ba024c82580898d42052c2988041052a02240084131802a221a097c015000d046600a87fd06f62402076c59105a6061206ec00d226d02f600a8962805f0f0423f4015800a046405e80ed01ba00bc0bf801501ea04bc04b8119823204c2091c1ed160235040ff898104aa0a143af411982fe005405e80ed01ba00bc0f080f583da000c58085e109ea15b4441838d01e903c600486f70bc214e407884a30b762a2a06ec0dd202e171406e8ff081e31ac4250867481db001400a80f101da007c08c8fe081db03c47ff813501da0466078812e81db048c01785e303da073c17481cd040a000c09a80f1017a05fc0948ff101da19fc14982670bb6062413982130c561e240be867d0cf2059c3e0849107ee1f6c1d240ed81e200bc09181ed0bc607340768135017a073c1b2817f203a0bb411b825104aa05f430886731066232a076c135024600bc05e80ed000607b42f181cd0252073c00a817f0ed2084453685db0dfe02ac16482850d6619e408c88ca826b03c4098c0151fc104be052900e824703c480b80f1023717147f840f1802a03c400f809703c1042e5d291ee81e3001407840fd88521f343eb88710f1903c604b80f1002a475a07ac38b06b903c604b801523b6025c07880f5002a03f48f180ff80060b441e28e6e81fb005476940f581e2005406e802f03da1da476983fd1e8a04cc1e2893081db07b400480ed059903c600a91cc81db07b40ff86811ac2302206ec097002a24da05ec0bd127503262f783190a7e198c370406183da2c046a085ef09ea032403080dd05922f7453340618bde01840a240c989ea07b42f780bf086203242d5878b15d211845ee861080c314ec1cb80610f15037696e81ed1a822c0414b80f904222e5a064c5ef03da3504164800304260e2c37983dc817f14b407640bd812e00548f28015129101fe04b80a5200901be04b863d014a17247f740358b8a41fa017c0ff002b00bc00a807f0bbe01bc01a8315073901be1418981000a0ae201ac035002a0e1c037407783b6194416c40358006001405e810b006a00bc07a4035802a2a4c03f85df0b824cfc3cb8317065209ec0bd836d03b600d400a8a93062e0ca409a80f1005e01fc2ef817f023648dc06e86e30a1a0afc3a98f5c806b005499f828f062e1e5c01780f1095601fc2ef80350de202fc34a869f0d3603241d980e70a161b8c104852b0a6e062414a87890caa199c03b40f594ae03d449d40f1800a01fc00a802f05da03c407e812302d103f600a807f05da03c454985df02fe4cfc3cb831701fa0a3c14f817b02f20534328861118961be43e783f71aba044c131850d040a06243c4928507c2218a091ca93162a00dc091812784f60cca091c5df03b6112c328861118961be42498d5d082e105407785a509b2056410c806682370c5c5498c5301fb2a4c99f8797062e0ca413d836d058103260e5920880ff03ec03f80150f3202640518af31f2d01fe06480fb00fe00543cc8a0880ff00bc25f4037861600da03bd28500ee2c6c43c403984f20a0c468826f01761a546d482450ced005601c8015050612b413c807f04de0bf405d812302d102ee141826f0176234203fc01500720a0c13c807f019300bc4ea40bb8536091429085ab0d4501fe01c8283002a12b4017807f00720a0c00a84ad141102a613d81e313b901fe87480951fdd00e600a80fb03da178c01c806f805e01bc52b80a3138501be8758053812a24ea01cc313039d00de1548270802b0054017886723790056002803700720a0c00a800311a2))) (q (q (ReplayFast.packedGroup 6 0x67a01cc8f1111e16c40ae839f25ca0a0c01c4133878a28e409940c98016032203bc5dd00ed06b600f81ac837307246bd41178372045a054c5e7015107760ee829880af099402b41e18142008a03cc5e300f1069600a918e830b012c0d240a381463e2a0c1c3c92185059e3ae83030b6d056600f91d68287007c8c4410b803e042a097cc210bae0a9208ec01502a1044e83183bd2121039e13280230f9102be19c845c81570e7c01187d480f307b40b5818680bb017427a80eb049901762f7805d015617140c1406f945236dc460405d81d605d2026c2291289011634a8676804f1aec08e848c80230054057911a8017004400f804500160294013400b80161ff400a804580220e9c02681128023039c005805d09ea0044097917a8023017402286bf002a03140c28079001a004400a890a80bb039c35f805d00f2462202ec05d01ce044c09787dd10fa1014442853f0bbe01bc54585c1232618dc2c9809f0c52115c0a590608227039c005917a80bb0054062805d0085009e00a802681cf039c1b4806e81cf002c073800500de090c0b3811280df221c00a800b12960e7c0ac806e825f04bc0a181b7812e3eea0a1cec911e2463c026814305720e7a0a1c3fd00162bb425887f31e7a22ec45c404d8bbe01346e192f5009a4bf4478804d0ba2050c00f81b705721f7429f81f4836f013497e839e8287013497e814325ea1744002800e809b462402681e506d2059a026c04d06d207920b3c00b01ce090c0fc82b8809b013401691ef02b2044c5ad4159a5de0882089c2cd00110136005804d1dae10440898159000a005c00c8b4515da13142574159848648b2089c481000a005a026ced71812002c002801700322d1429e8aed098a059c25786170d56159c02640e7816e0062005c5df03c61e5c99f82d511260e1c18b80e702260a2c36e836f001604441a0832504b60a340db82310011044630a861108ea2d3a005d33f0bbe0c5c3cb82d501ce0a2c36e836f03c6005c088800b00bb177c02e85c082231e5c99f82d503f6039c0888715104208d41464111862e1e5c99f82d50bbe078c073801702b2076c1a2811082b30b542ef838d051a1bdc088c1e10b81039e0028799002a07bc2ef81e30f3212ac5498797267e0b5418b81ff04020564983895d25f6366c33080030896068c26f86f90f9e039c1e881110a16170429b82950322195403d826284031e6408041ff8f3200543d3839e83df1a1c1cf41138bbe1e5c99f82d5062e323437086f90df60a3408980050cd1044e18b811283c70c5c178853d02ce1b82066c85f000a03320f0c00b0d361b720efc0230e09075668384e082a3211c8a741158a62054408a41d180664a842cc41cb8b8a462a0e4c1c9230e10ac8c641c9885a10a48c841c7808644320e2c34b07bd06967ae809f00b606940c484bc834b21640c3c1c5034a061c044805a838b3d7402d81a5030e06d432541b983da178c0cf830c836b1a940d3c8d1034e0a9c37741a98bc202aa0d2c5c91e95067e0d28c5d02f906560ed8cf701c9012e0ca8f3d097a016c02584d111a1065600a896080970994025818d1e7a008c7a1418d80b602ec4688283031a0a9c13786770cf20c8437f82448113005479e81950112062416e8781012e3ba20cac9570096005479e8f45017723441418cdb055e0a9c05d81a70ddd062615688d0830f23d47a8408f86160c040d1404b8096007c7a9404b89ea3d640c3805b000a023c0c3805b0006062405b84f5116a3d3402580cb1c6106260c3808f016e06244ce408f83123d2c2e28ef51ec6023c04a8f2283134bbc0c3cf3d030b0054062805482db0cac02d416b843a07320a9c00502f103ce07985d31529049e0e181ef195a4b743058778806f00dc093844a821b0a8c0a941038206005c2bc8018802322ec008816a81e703cc02d41038ac2016a079cc9b0031038e16a8d2a811b107404640a981c6043405440eb984205744d8855481c705e410f822f0cd6038c1778bbb047626c418f40e382f2087c2e98ca909c502ae61089ed03da350458080e3015606940be82850415038e0f688e7175102a608185d3045e087c0798bbb047606542fc403182fa34dc054402b81b214b4466839b02da16cc219857706fa11dc23a802b01d60bf445280e31a2e00c20c1d017012a44020b6c0d902da0b1c1cd84f909fa00aa077c097014a404a00dc51908821adc1e387010a8a0ee42c5801b15f902fe3f380ef044a0cc422380bf0ae6019c408818108620a7c50f4181830210640f7843f05dd06066a081df160105e602d877502120062079cca901e505a600a83b0801f003c88a41678a86123424786af0c01040e287805a81a3005c02d80d90a4614b406884fd09f2000419583e50b82059c02881030055059e6b28613069206a20acd3070d85054e159844a829b0ef4084805a82770054891407980f200545d5413584ca008a08cc5bf17850436221853518dd01e600a9137018a47e202ec119002a17442df805d175617344e780a3166601e430f82b5105501e6052807880bb04642e8810d0eee04d402e91ac826b04343bb80a5239a2564504410d82320054086913a80bb029402e410d802a02940119129021a4472097c00511e1046608c80990ba63f0208cc5d3232503be1128c9f01de111c198845910e9040600a839e81e7) (ReplayFast.packedGroup 6 0x18401a803905361a8c2b2833f0d9e0a540ed8653009a0334122844b00ee34dc2118c1f0c810136141826f11a20a6c19f8015003e001400b83210da61bdc247816f09620e8c1a6804b0fe6072a01cc635099e28da01ac189002a4602010c01b01e623c400d80f30042005c07380348047005c00f91a9026a45f2010c021003604d407988f08037006c02b80230776013401c88dd000a036c33480cd017604d402f85c50c71017e06680bb050609bc17481af00c2001406d88d1026a007c17686a3047a02c469b848f03a6143451c88e0809b006c1dd80cd004604d402680bb121d01361dd8023007304d402f88f0804700e4011804d00e3005c3e44039802a005c01c405780ae054202fc5d300b608ac3c187ad1722006c33686a5054e0de46cc825704ba001c03380630876057c083841280af1a3c0d24039a2e2008e00b866d0279006e00d80150046431c33681568047008c336809b0281008e00d801500ad006e35e801b00b600e4050802300af026c04a8f6e8073005c1a1401b8d7a007c00d8039077a015c2e680a1238d015e00f84810119013600b8056807300e400d86bd0b9a013202bc13b220d01361bf8017003e028400840398036013201ad10b026a4472015c6b90b9a171401191128053007c44a815e804b18d40ad4021802e187a00dc021003623c2010c5d317221eb411587448037005c09a8342802f00ac01c908300f2017c0258021044a17a45b880570ed2256400b8025018a006c1ec801506f600f441d80290ee2364403180670c6a10ec2448675098e0f52010c07900be012c00b8015006a008403c8035002e005404a86bd09fe01c2010c2a10041017e03f8017002a017c010407f80723fc202fc079057604a44ac803900fe005c01280c50036171c038837b24321ffc02f819a80af015c01c921280f300942e6884b015101c601588130049015e2e5802480731734012402b804a173447f4025804a00ac00b80150d31009600b8015004a44a4015c017002a00948968017002a0c8a012c017002a007c0538017002a007c8a58017002a221c01285e9002e005402a822516e2256464f85b10056015c3208039015a123a02bcc9f060e17a41128b710ed2005c00a825b0406076c072860919ed00e6320863f0b1e173c5d8402b802e006c00a83d90d7a16c420f84890962025494e851d1f69009600b801500aa327c18385e9044a2dc42d880d300e236440ca8017002a01544ac86bd044a01c404a85028037005c00a807f004a006c02a8043007201e200dc0a50152009400d8017002a015c318802b000d006e00d8024814b00942f780d90a760c1203fc2e5002e00540a74079802e05a400a8769193e08943f38447047e0cec0938da10341017e106860505a61302012c11d002d006e00b8015004a015c03c80170036017c0bf85db0251017e052805700f201fc05482910301006e00b817f00be17bc0b4801f00362234054c0b3002d01e603c8035014a02648ee81450b9a05d2052c0970069028e26a80d680ff04c400b407980f200d404a873280f3005c0bf813f00ae017c2f78c8106262be40f38ced0651015e05e8016806b005c00a87f503d500ce2458895091900c62d285b30639005e00b8033006200d403c8097014a028c126807f029203bc0e28005000608b402b83fd019607742ec81170f3d028e051884b00f1028e0198149003e01e404b80170062000c0028091a00e3ffc7518e4505c6406203cc0350066005c01880790122178c00285c1000617648e691db1cde478c8eb8ed317120b42048c937006b005c0198161054e0c1c13840178066016c00b821d0212006409c81790bc6053400f8091013a00d40894091803e213a046c0cf225501e60a480338066223c019839f11e201e404c80a2806700cc0cc839f011a00cc03c90c5012a3efa046c03322f2025c7df4033803e46248c080330062463c2e288f1232e00140f687691e7a04cc611405d9d72025474b4033a33200cc0db801f0b9a071c018918f000624ac1fe80cb1cd100ce019801f00ba071c04682b50bc61e52046c01f00ba1b940e3405d80660e7c03c917700060e7c01980791cce001402e4079850612b202ec031231e0f1406582d102de13fc7624033873e00c48c7805d00f200cc8618003000a39441718eb880670f240508031231e109c43282830006167c8cf80330fa20254940876f1c7501e686580951f89017600f81c70d7a02543644039847e000405f402b8bde02fc015403180f200e402e8031232d01e601c805d0b8a4602018c03900ba00c44784061894219e427d848a806300e402e800500f2023401880f500c100c62f781ed039e07341cd8030811b00e402e919280f300e402e84f522fe048c274405d8bde05e403c81a90016017203cc3370bde05e40a980eb03b20234048873909e201e2048c089026d02362f78179009e06b402e40798bde05e40018c21012100e601c80790902005c0cf8167071605742f78153019206a405482cb0a5202342d984a7025e0b8407d40798902005c0cf81670bde013c0b5821d025601e40bd84d7129e03ea048c16b043a05dc0f485150326076c15182cf103610d4048419f8902017400b415d8902005c0ae819f02ce01720cfc5d907160a8c13b415d8902005c00283990bde15442ec859500ba059c1a383290386)) (q (ReplayFast.packedGroup 6 0x1b540fd8083042a019c22789a100a501ee01381430022016c000800d00b201b4153807b0daa020c10a881a80f700340a180110002009c03682a70d4a002400b871306b101b602d800d0012005c1368c2f04e209f404483210e36064a02cc00d0d4a002400b801f0c760ab401c80f7008200f4140827103aa348c19040278286007c336807f014d00460a1802700220f6402c800d04da09bc0048017054e0c8419f863b0d4a0a6c03e4027801a007c013828104fe031a013c14300220f6400686a5003e009c0d3802102a9009e02c800d0d4a002400b802700f6353c043805b1ab207f40368215070a096c68f80251aca01a40b2815e810f005c6a7800d1362112c98283650c5901ee004800d004e1a9402c801107b201bc03d8a9500fb0024197407b8b7e18543df808d05f501be03d85d300dd01ee02d8009001a009c54a8a8318ba01b415380891122076c012861704ba01a43df842280df002401385bf12aa277430a86550f7e1052036c05b032e3174044405980220f640068009002e00ec018805b00b20e4c1c58351053a03940fe87ad150609b4013895480b3003400883d90062002c66d8281003e031a005c00d0062016c022803b0d4a007c0ed8089001609bc028806b00c6057c12c80870a621d0402d87ad032e16fc03d844e80a318d4459812c80170034018805b00a20114352826906be045429380590f5a065c2df800b00ce09641308d5d0c25002e004801f1342113c005846b077e122a02cc009001a00c402d80510d4a09a408a8bb3008a00ec00b801f031e353c448825d00ce014c5b3844e80a7002400f800b08d6122c35d861680a30114352827106ea24d412e874100ce22cc0af4045807618ec15685610296038c617833c8063003401d80091362036c05d844b0346076c018817d1a3e2a54013825526d500ee18493048063002400680bb01b626c4352844b034605f401383270062149c08884150b7e185c54185ff032d00460088037851209aa008c011003e43da008c26b007600440068009002e06340294011806e178400686a501b201e4008809b0089011e2f0800d01b201e400885b30a4614b419586a50012069c0018c890a9e0f942c0860e808b003400f8481018641fc0d38a74806f007c02c8a65020a00dc08f80118bc2004406c40378bc2003402c80d90a1a00240b9816d14ca1a9400f8017016a001c068857307e21d0c10283f700da00dc0eb87b3024900de76e8edb076a3b62011c5cd0045003602f815900be0032008c041008d003601b800d002219b48f14011803e005c008917a801b00342f0856d07f100368ed91cd006e005c30c800d000a3b4c01b80170c3203fc0064037802e00dc02f81de806f05cc1de88ee8017169437440098bbe002c00f80510b8200dc00480a5008a02dc33681a713624c1c002849d07a2112c29c852f011a03e43d58271006200940c8844f0a9e0614045806f13b20f145ad40458012177c02885c1002a01f41cf86f705060114468408d800a044203ec051001200540484009814a002402f894a8013177c02885c10016005c37b800901e200140a385a7022207dc03e86dd25e6310c1b380a280fb1bdc38c868d08960a1433b40098016051c00484a10dee1a042ef80510b82007c1a985a5081e023401a849d090a04442ed810d01aa0b9c03e403780a2002c04e80b7006e069c0ba403780be473401b85df00a2027400f80a5016e025c00589b1260e2a4c002832701d200c401281db0a1a14e4292852f082a113c2a782d9030a022c12a83710a1247f4413886f017240d201bc5df00a2027405b8097001613d4002849d02ea1eac01b80f9022102960018050813b014400a800b0305025e02880150bbe17042e992db00be45dc048c39f00121bdc141836a80a3002c00b8051012e1af4048910b03c2447204bc0c500a223c2048c5cd0122005c00586bd03c2448a048c5cd00a24442046c00909421bdc97a85390812046424e40518bbe2fec00c930700b64bd42e9808d071a01440488dad035606ca028c4f500a209640418c4b0f7e3572048c00b00324c1c02d808d042a347c40d408d80320f344434047910e14b403c805f098e011c27a80170202252c5dc8d4d01ed022610a822703b501fe00f853280ab01541a7800c80f314b40824077802a05c202fc8cb012e007c7ff807702c6017c04b80790a1a14f403f8089011a027400185791ff63fb47fa80911ff1027600a8fba811b017c03f8003011902462138510811b017c0028077012e007c0484089802e3f547e6800500063f2404680cb1c7901fe04b807700be00d449d4079812e017c03b8163002e00140018079006a123c35084b1011201fc3c687f30f8e02341f18ff507fa3a9a046cfc907fa3a6203fcfcd1fda3a7c805861b1c8101e604b893a80ef025c0b1801f00ee3fac2e28289200101de0b1853b00ee169c02384f5002e017c00a809700f23f247dd8ffb1de23fe417a8711066e3fd203cc163012e1714144901680ef058c04e80971eea17141448f7e8077005c01d4057802e015a026c8dd00822b843f5804d11f9017e04b88011f55015e2e6916c806b008401a8057239a483c04b811a80af00d401085c523c2025c80b404d899e14c42474035802a19b449c802180360dec01e8021002a0624468800500060a0c8c782a904de) (q (ReplayFast.packedGroup 6 0x3c3218003001e030400080210929003e00882a70006174c54a86a500020094009816d00b61eb41158017005201a412e800f0cba190440f8da70bf1005e97780028027000c2e98a950d4a004c137801700960cac3d68021011e0cba00bc0030ba6005c027801f25ae063200fc0130006174c54a86a5003e0cd419b832e803f1f1400140138006174c00882a7053a09fc0ed821717cd004600185d31505003e2d685a50a8e04b2001c0030002042a005c00101f5000e001800100be24da001c0030016001c000800d81f60624480400b80060004004c0bd2301000e000896300be000449b80030002055c0008009019a02ec07d40098b8a000403b9196800f00044b140058b8a0022001c5c5001a000c0058265000a05fc003400d8006002c09a85c5000b00042e48005055a258c468924c800b0004002400b8142000421b4009802a00048cb40078002005c01585c5002a45ca002c0951f85000e04d8001012a1372000c00d002200b400186a50cda069c02185cd001a000c352802d034e000435e800507d621ba002c02d0006003435281a700021af4003803710dd0006001802d001a00ec0008393010500060028001000600b4006800b0502011a003c02d0b82000c002800d0012005c0c6866d0d4a009c0198059054e0644012806a800b000400680030d4a00b40d38009002e06342f0828901b2015c003807901a20104030857305020222000c005001a00b400480170006000435281a70512015c042806d054e07ea002c011000a000c00686a5005a069c00080370cda010c2e683ec800b000c00686a5005a069c0048017031a000401b866d004600441ec800500ae1af402c806d054e00940fd806b00ca081410a8089007e1b5437f82e90382185c3c7864715924a3457f400580060034352802d034e002400b818d000200dc3368053007601fa001c00d0062003c011800d026a00bc8c7802d0042004400b800311a20a0c0028d3704de0674174801f007200f402580fd0e7e07044e080751d9a004c735403d86c6005c016800d0042062c004804d0e820c841d18b6b015d007e006802d11a2005c0178021001e34dc0c583510006008c09a801f0362097401e841f00ce06e201ec00f001a00b469b835100060a0c0d8825d005e0084008826f05d2234400b818b000a008c09a918f1212243c01e873f1382012c03188b3091e12c439d83fd1d2e024c757403d8046003409a8011009239a2007c023001a04d4017918f005a00840088009002e074c00781f911a207dc0f98a0d05d20d8c0df844b032a0c843c9803d05221f3c9428051021e24242869262801f008c0068135005e00b4010800f008a17344874045805a00340178021004604d400781d3231e00248cf8011007a01140fd82a905be1af40e88080808b00b4006802f0042008c09a800f03a6463c004919f0022005c03e824f008a013402580fd0e7e1e940de4045a31e1af404a81d11f8900be004800d004604d48cf802d0022099400b85e10512170402b804500e2238c02e8055080a01cc06f806f0f9601ec03e838d0caa09641908d6504de1aec24584b1075a0eac20f802e80fb01ec0fe833b0da901ee1c086ea80e706ec46840718bc201c4202861308de0fc2038c00d004604d4144805511c501be3c9813503ae17342cc90c280ab00b402082c7091e251c4564045801a0014018c023026a23c2016c00d005a008c09a86a5073d00b60168003110d00b6022802d0046003409a8055073e00c40034059801200a6014848880ab00b4011800d026a0e7c02a807c80af0e0c1c5832118e50156006863b00aa13f41ab4055801a002400b82ad185e1c741384047801a336c0054045808a0164000866d002e007c00280dd00f6040c36885cb05e500b6022800d0022099400b802d1daa01bc055800500a900b61448045005a015c0388047110d01c6144800d004604d40c14057801a0a2401181350022002402591810cda0afc90b9215063643aa022c04500ae0164070806f8512001403d4059801a008c09a839e80af00340118135073e00b40228289004600440048a030b9225e419b804724aa440c927831b030d01162798045140600140704045801a008c09a8011001200b4501839f0b9225e4018866d24aa440c039924e80670004001800d0012005c00f826d185e09c41ba8a8303fa014419083650b7e255435d803301a201aa011c0450046005c162402780020034004801700060ab454a863b185e0dd407b81fd099e2554037867302421832011c023002e45c43368027008b005c8d640278b92008c00b80271cca45d40088017004645b41e2805722223edc0028ec3012a0b4485f8289231d009e008802700e2010a01bc05b001a158402c4027801a1a9400b81a72385008e00b8015123d00460088015003e005c0068135223e05fc0114011804e00dc013814300220034022800100f601b414e82a703f609ac042c66d0bc2103417582330c2501ee0008059001a1a94004801700fa10f4193829d054e148c0fd82eb001a00246b580f904dd016602d800d0012005c1568059087901160028010804f004400283d902860044336800d0d4a016c013807b00760114029807f85fe014403f82150112020e14e80e480ff007c031806b010a07c40af4053801a011401d866d0d4a007c1378c73022a) (ReplayFast.packedGroup 3 0x30002229a001c0050006003415680088007001c001800b11a20036000824a801700044df809914ad002600080ed013e226a003c00100060014003800d0389001e0018005000e026400081c5036a24ea003c0012409001600180151f82000400a80992325000e3378001800200540034001800a000400180090f2a444a004c00500061fea002c0030002002400291828013000c00085c50011000e005801d00be003c001800100220cac00d896c8023017c02d80110002003c4b6400b801e0064005801180060cdc01a400f8006174c3528a950022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33873 : (runProg 6 (evenMask 217) (s33873,get4 s33873 0) p33873).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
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
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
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
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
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
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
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
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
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
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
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
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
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
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  intro h9 h50 h52 h66 h74 h98 h116 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s33873 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3764,(R Z7260 u74 74),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1145,Z5182,(R Z7745 u98 98),Z1145⟩,⟨Z1943,Z5841,Z1943,Z1943⟩,⟨Z2754,Z6636,Z2754,Z2754⟩⟩,⟨⟨Z380,Z4769,(R Z7354 u98 98),Z380⟩,⟨Z1340,Z5305,Z1340,Z1340⟩,⟨Z2083,Z6128,Z2083,Z2083⟩,⟨Z3005,Z6885,Z3005,Z3005⟩⟩,⟨⟨(R u9 Z631 9),Z4926,(R (R Z7474 u52 52) u116 116),(R u9 Z631 9)⟩,⟨Z1499,Z5514,Z1499,Z1499⟩,⟨(R u112 Z2280 112),Z6290,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3206,Z7055,Z3206,Z3206⟩⟩,⟨⟨Z941,Z5066,(R (R (R Z7591 u52 52) u98 98) u116 116),Z941⟩,⟨(R u96 Z1643 96),Z5687,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2410 48),Z6462,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3498,(R Z7184 u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3854,(R Z7283 u74 74),(R u66 Z183 66)⟩,⟨Z1188,Z5217,(R Z7763 u98 98),Z1188⟩,⟨Z1978,(R Z5887 u74 74),Z1978,Z1978⟩,⟨Z2807,Z6696,Z2807,Z2807⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4797,(R (R Z7384 u52 52) u116 116),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1390,Z5366,Z1390,Z1390⟩,⟨Z2165,Z6166,Z2165,Z2165⟩,⟨(R Z3046 u121 121),(R Z6910 u74 74),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z680,Z4952,Z7505,Z680⟩,⟨Z1516,Z5541,Z1516,Z1516⟩,⟨Z2320,Z6322,Z2320,Z2320⟩,⟨Z3259,Z7074,Z3259,Z3259⟩⟩,⟨⟨(R Z1015 u52 52),Z5093,(R Z7633 u98 98),(R Z1015 u52 52)⟩,⟨(R u50 Z1724 50),Z5731,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u112 Z2472 112),Z6500,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3575,(R Z7202 u74 74),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z288,Z3874,Z7305,Z288⟩,⟨(R u32 Z1209 32),Z5251,(R (R Z7807 u52 52) u116 116),(R u32 Z1209 32)⟩,⟨Z2016,(R Z6034 u74 74),Z2016,Z2016⟩,⟨Z2837,(R Z6756 u74 74),Z2837,Z2837⟩⟩,⟨⟨(R u9 Z524 9),Z4860,Z7412,(R u9 Z524 9)⟩,⟨Z1411,Z5406,Z1411,Z1411⟩,⟨Z2215,(R Z6202 u74 74),Z2215,Z2215⟩,⟨Z3108,Z6954,Z3108,Z3108⟩⟩,⟨⟨Z740,Z5001,(R Z7527 u98 98),Z740⟩,⟨(R u96 Z1556 96),Z5570,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2342,Z6376,Z2342,Z2342⟩,⟨Z3331,(R Z7108 u98 98),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5122,(R (R Z7674 u52 52) u116 116),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1818,Z5764,Z1818,Z1818⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R Z6552 u98 98),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121)⟩,⟨Z3639,(R (R (R Z7221 u52 52) u74 74) u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z346,Z4739,(R (R Z7326 u52 52) u116 116),Z346⟩,⟨(R u96 Z1247 96),Z5271,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2044 48),Z6086,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u50 Z2957 50),Z6804,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z591,Z4903,Z7440,Z591⟩,⟨(R u96 Z1452 96),Z5462,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2240,Z6246,Z2240,Z2240⟩,⟨(R Z3156 u121 121),Z7031,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z777,Z5038,(R (R Z7555 u52 52) u116 116),Z777⟩,⟨(R u32 Z1582 32),Z5628,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2378 112),Z6420,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3397,Z7154,Z3397,Z3397⟩⟩,⟨⟨Z1121,Z5149,(R (R Z7718 u52 52) u116 116),Z1121⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5816,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2713 113),Z6594,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3708,(R (R (R Z7242 u52 52) u74 74) u116 116),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3823,(R Z7267 u74 74),Z141⟩,⟨Z1161,Z5186,(R Z7750 u98 98),Z1161⟩,⟨Z1958,Z5853,Z1958,Z1958⟩,⟨Z2775,Z6652,Z2775,Z2775⟩⟩,⟨⟨Z386,Z4775,(R Z7359 u98 98),Z386⟩,⟨(R Z1354 u74 74),Z5312,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6136,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6894,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z654,Z4931,Z7490,Z654⟩,⟨Z1504,Z5524,Z1504,Z1504⟩,⟨(R u112 Z2287 112),Z6298,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3222,Z7059,Z3222,Z3222⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5072,(R (R Z7599 u52 52) u116 116),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1647 96),Z5696,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2430 112),(R (R Z6472 u52 52) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3505,(R Z7188 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z187,Z3860,(R Z7287 u74 74),Z187⟩,⟨Z1192,Z5225,(R Z7767 u98 98),Z1192⟩,⟨Z1990,Z5958,Z1990,Z1990⟩,⟨Z2819,(R (R Z6725 u52 52) u116 116),Z2819,Z2819⟩⟩,⟨⟨(R u9 Z460 9),Z4815,Z7389,(R u9 Z460 9)⟩,⟨Z1398,Z5375,Z1398,Z1398⟩,⟨(R Z2185 u74 74),(R Z6176 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3051 u121 121),(R Z6914 u74 74),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z695,Z4969,(R Z7512 u98 98),Z695⟩,⟨(R u32 Z1521 32),Z5550,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2330,Z6332,Z2330,Z2330⟩,⟨Z3264,Z7084,Z3264,Z3264⟩⟩,⟨⟨Z1021,Z5101,(R Z7643 u98 98),Z1021⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5742,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2476 112),Z6516,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3594,(R Z7208 u74 74),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),Z3878,Z7309,(R u66 Z292 66)⟩,⟨(R u32 Z1218 32),Z5259,Z7827,(R u32 Z1218 32)⟩,⟨Z2021,Z6046,Z2021,Z2021⟩,⟨Z2864,(R Z6763 u74 74),Z2864,Z2864⟩⟩,⟨⟨Z545,Z4864,Z7418,Z545⟩,⟨(R u32 Z1420 32),Z5416,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2224,(R (R (R Z6212 u52 52) u74 74) u116 116),Z2224,Z2224⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z6965 u52 52) u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z749,Z5013,Z7532,Z749⟩,⟨(R u96 Z1560 96),Z5575,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2349 48),Z6388,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3339,Z7124,Z3339,Z3339⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5136,(R Z7689 u98 98),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1851,Z5770,Z1851,Z1851⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z6566 u98 98),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3647,(R (R Z7228 u74 74) u98 98),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4744,(R Z7333 u98 98),(R Z350 u69 69)⟩,⟨Z1281,Z5285,Z1281,Z1281⟩,⟨(R u48 Z2050 48),Z6100,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2962,(R (R Z6812 u52 52) u116 116),Z2962,Z2962⟩⟩,⟨⟨(R Z613 u74 74),Z4910,(R Z7446 u98 98),(R Z613 u74 74)⟩,⟨Z1466,Z5482,Z1466,Z1466⟩,⟨(R u48 Z2247 48),Z6258,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3165,(R Z7038 u74 74),Z3165,Z3165⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5046,Z7560,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1602 96),Z5658,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2388 112),(R (R Z6428 u52 52) u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3433,Z7163,Z3433,Z3433⟩⟩,⟨⟨Z1126,Z5155,Z7723,Z1126⟩,⟨Z1905,Z5825,Z1905,Z1905⟩,⟨(R u113 Z2720 113),Z6602,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3716,(R Z7247 u74 74),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3827,(R Z7273 u74 74),Z161⟩,⟨Z1177,Z5193,(R (R (R Z7755 u52 52) u98 98) u116 116),Z1177⟩,⟨Z1970,Z5859,Z1970,Z1970⟩,⟨(R Z2782 u114 114),(R (R Z6664 u52 52) u116 116),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z405,Z4779,Z7365,Z405⟩,⟨Z1374,Z5338,Z1374,Z1374⟩,⟨Z2136,Z6144,Z2136,Z2136⟩,⟨Z3032,(R Z6901 u74 74),Z3032,Z3032⟩⟩,⟨⟨(R Z668 u69 69),Z4936,(R (R Z7495 u52 52) u116 116),(R Z668 u69 69)⟩,⟨Z1508,Z5531,Z1508,Z1508⟩,⟨Z2308,Z6306,Z2308,Z2308⟩,⟨Z3235,Z7063,Z3235,Z3235⟩⟩,⟨⟨Z980,Z5080,Z7608,Z980⟩,⟨(R u96 Z1651 96),Z5707,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2434 112),Z6484,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3521,(R (R Z7192 u74 74) u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z262,Z3864,Z7295,Z262⟩,⟨Z1196,Z5231,(R (R Z7783 u52 52) u116 116),Z1196⟩,⟨Z2004,Z5974,Z2004,Z2004⟩,⟨Z2823,Z6743,Z2823,Z2823⟩⟩,⟨⟨Z475,Z4819,Z7400,Z475⟩,⟨Z1402,Z5390,Z1402,Z1402⟩,⟨Z2189,(R Z6184 u74 74),Z2189,Z2189⟩,⟨Z3081,Z6920,Z3081,Z3081⟩⟩,⟨⟨Z721,Z4975,Z7518,Z721⟩,⟨(R u32 Z1532 32),Z5560,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2334,Z6348,Z2334,Z2334⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7093,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z1040 u116 116),Z5106,(R Z7648 u98 98),(R Z1040 u116 116)⟩,⟨Z1797,Z5746,Z1797,Z1797⟩,⟨(R u112 Z2480 112),Z6528,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3616,(R Z7212 u74 74),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z308,Z3882,(R (R Z7314 u52 52) u116 116),Z308⟩,⟨(R u96 Z1232 96),Z5263,(R (R Z7838 u52 52) u116 116),(R u96 Z1232 96)⟩,⟨Z2025,(R Z6062 u98 98),Z2025,Z2025⟩,⟨Z2870,Z6780,Z2870,Z2870⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4877,Z7423,(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1431 32),Z5423,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2229,(R Z6220 u74 74),Z2229,Z2229⟩,⟨Z3140,(R (R Z6976 u52 52) u116 116),Z3140,Z3140⟩⟩,⟨⟨Z765,Z5017,Z7541,Z765⟩,⟨(R u32 Z1574 32),Z5581,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2359 48),Z6402,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3378,(R Z7134 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5140,(R Z7695 u98 98),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R Z1867 u98 98) u116 116),Z5784,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u113 Z2613 113),Z6574,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3663,(R (R (R Z7232 u52 52) u74 74) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z356,Z4752,(R Z7343 u98 98),Z356⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5291,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2065 112),Z6110,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2988,(R (R (R Z6842 u52 52) u98 98) u116 116),Z2988,Z2988⟩⟩,⟨⟨Z618,Z4914,(R Z7451 u98 98),Z618⟩,⟨Z1482,Z5493,Z1482,Z1482⟩,⟨(R u48 Z2255 48),Z6266,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3181,(R (R Z7043 u74 74) u98 98),Z3181,Z3181⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5058,(R (R Z7572 u52 52) u116 116),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1606 96),Z5671,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2402 48),Z6444,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3451,(R Z7176 u74 74),Z3451,Z3451⟩⟩,⟨⟨Z1131,Z5166,(R Z7736 u98 98),Z1131⟩,⟨(R (R Z1920 u69 69) u97 97),Z5829,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2731,Z6612,Z2731,Z2731⟩,⟨Z3741,(R (R (R (R Z7251 u52 52) u74 74) u98 98) u116 116),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z179 66),Z3831,(R (R (R Z7279 u52 52) u74 74) u116 116),(R u66 Z179 66)⟩,⟨Z1184,Z5202,(R Z7759 u98 98),Z1184⟩,⟨Z1974,Z5868,Z1974,Z1974⟩,⟨Z2787,Z6676,Z2787,Z2787⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4789,Z7378,(R u9 (R u1 Z415 1) 9)⟩,⟨Z1383,Z5357,Z1383,Z1383⟩,⟨Z2151,Z6156,Z2151,Z2151⟩,⟨Z3042,(R Z6905 u74 74),Z3042,Z3042⟩⟩,⟨⟨Z676,Z4946,Z7500,Z676⟩,⟨Z1512,Z5537,Z1512,Z1512⟩,⟨Z2313,Z6314,Z2313,Z2313⟩,⟨Z3250,Z7067,Z3250,Z3250⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5086,(R (R Z7619 u52 52) u116 116),(R (R Z986 u67 67) u81 81)⟩,⟨(R u96 Z1655 96),Z5726,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2457 48),Z6492,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3555,(R Z7198 u74 74),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3869,(R (R Z7301 u52 52) u116 116),(R (R Z272 u2 2) u5 5)⟩,⟨Z1200,Z5242,Z7798,Z1200⟩,⟨Z2010,(R (R Z6005 u52 52) u116 116),Z2010,Z2010⟩,⟨Z2832,(R Z6750 u74 74),Z2832,Z2832⟩⟩,⟨⟨(R u9 Z516 9),Z4842,Z7407,(R u9 Z516 9)⟩,⟨Z1407,Z5397,Z1407,Z1407⟩,⟨Z2207,(R Z6192 u74 74),Z2207,Z2207⟩,⟨Z3101,Z6933,Z3101,Z3101⟩⟩,⟨⟨Z736,Z4994,(R Z7523 u98 98),Z736⟩,⟨(R u96 Z1546 96),Z5564,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2338,(R Z6362 u98 98),Z2338,Z2338⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7099,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5111,Z7655,(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5752,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2484 112),(R Z6538 u98 98),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3620,(R Z7216 u74 74),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4733,Z7319,(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1241 96),Z5267,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2029,Z6076,Z2029,Z2029⟩,⟨Z2890,Z6790,Z2890,Z2890⟩⟩,⟨⟨Z565,Z4887,(R Z7434 u98 98),Z565⟩,⟨(R u96 Z1445 96),Z5448,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2236,Z6236,Z2236,Z2236⟩,⟨Z3151,Z7005,Z3151,Z3151⟩⟩,⟨⟨Z772,Z5032,Z7548,Z772⟩,⟨(R u32 Z1578 32),Z5586,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),(R Z6412 u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3392,(R (R Z7146 u52 52) u116 116),Z3392,Z3392⟩⟩,⟨⟨Z1102,Z5144,Z7700,Z1102⟩,⟨Z1871,Z5794,Z1871,Z1871⟩,⟨(R u113 Z2617 113),Z6584,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3672,(R (R Z7238 u74 74) u98 98),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z372,Z4760,Z7349,Z372⟩,⟨Z1333,Z5301,Z1333,Z1333⟩,⟨(R u112 Z2073 112),Z6120,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z6870 u52 52) u116 116),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨(R u9 Z624 9),Z4919,Z7458,(R u9 Z624 9)⟩,⟨Z1486,Z5505,Z1486,Z1486⟩,⟨(R u112 Z2273 112),Z6274,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3192,(R Z7049 u74 74),Z3192,Z3192⟩⟩,⟨⟨(R u66 Z923 66),Z5062,Z7581,(R u66 Z923 66)⟩,⟨(R u32 Z1629 32),Z5683,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2406 48),(R Z6454 u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3462,(R Z7180 u74 74),Z3462,Z3462⟩⟩,⟨⟨Z1140,Z5173,(R Z7740 u98 98),Z1140⟩,⟨Z1929,Z5833,Z1929,Z1929⟩,⟨Z2749,Z6622,Z2749,Z2749⟩,⟨Z3760,(R (R Z7255 u74 74) u98 98),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3820,(R Z7262 u74 74),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1147,Z5183,(R Z7746 u98 98),Z1147⟩,⟨Z1948,Z5842,Z1948,Z1948⟩,⟨Z2769,Z6638,Z2769,Z2769⟩⟩,⟨⟨Z382,Z4770,(R (R (R Z7356 u52 52) u98 98) u116 116),Z382⟩,⟨Z1342,Z5306,Z1342,Z1342⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6130 u98 98),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3006,Z6889,Z3006,Z3006⟩⟩,⟨⟨Z634,Z4927,(R (R Z7476 u52 52) u116 116),Z634⟩,⟨Z1500,Z5518,Z1500,Z1500⟩,⟨(R u112 Z2281 112),Z6292,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3207,Z7056,Z3207,Z3207⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5067,(R Z7592 u98 98),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1644 96),Z5692,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2411 48),Z6466,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3500,(R Z7185 u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z184,Z3855,(R Z7284 u74 74),Z184⟩,⟨Z1189,Z5221,(R Z7764 u98 98),Z1189⟩,⟨Z1984,Z5951,Z1984,Z1984⟩,⟨(R (R Z2810 u51 51) u53 53),Z6700,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4799,(R (R Z7385 u52 52) u116 116),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1394,Z5368,Z1394,Z1394⟩,⟨Z2168,Z6168,Z2168,Z2168⟩,⟨(R Z3047 u121 121),(R (R (R Z6911 u52 52) u74 74) u116 116),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z681,Z4960,(R (R Z7506 u52 52) u116 116),Z681⟩,⟨Z1517,Z5543,Z1517,Z1517⟩,⟨Z2326,Z6324,Z2326,Z2326⟩,⟨Z3260,(R (R Z7076 u52 52) u116 116),Z3260,Z3260⟩⟩,⟨⟨Z1016,Z5096,(R (R Z7637 u52 52) u116 116),Z1016⟩,⟨(R u50 Z1729 50),Z5733,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u112 Z2473 112),Z6508,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3579,(R Z7204 u74 74),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z289,Z3875,Z7306,Z289⟩,⟨(R u32 Z1210 32),Z5253,(R (R Z7818 u52 52) u116 116),(R u32 Z1210 32)⟩,⟨Z2017,(R Z6036 u74 74),Z2017,Z2017⟩,⟨Z2838,(R Z6757 u74 74),Z2838,Z2838⟩⟩,⟨⟨(R u9 Z525 9),Z4861,(R Z7413 u98 98),(R u9 Z525 9)⟩,⟨Z1412,Z5407,Z1412,Z1412⟩,⟨Z2217,(R Z6206 u74 74),Z2217,Z2217⟩,⟨Z3109,Z6959,Z3109,Z3109⟩⟩,⟨⟨Z741,Z5002,(R Z7528 u98 98),Z741⟩,⟨(R u96 Z1557 96),Z5571,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2343,(R (R Z6378 u52 52) u116 116),Z2343,Z2343⟩,⟨Z3333,(R (R Z7112 u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨Z1070,Z5127,(R (R Z7675 u52 52) u116 116),Z1070⟩,⟨Z1819,Z5766,Z1819,Z1819⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z6556 u98 98),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3642,(R Z7222 u74 74),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4741,Z7327,(R (R Z347 u67 67) u69 69)⟩,⟨Z1250,Z5273,Z1250,Z1250⟩,⟨(R u48 Z2045 48),Z6088,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2958,Z6805,Z2958,Z2958⟩⟩,⟨⟨Z599,Z4904,Z7442,Z599⟩,⟨(R u96 Z1456 96),Z5463,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2241,Z6250,Z2241,Z2241⟩,⟨(R Z3157 u121 121),Z7034,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5041,(R (R Z7556 u52 52) u116 116),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1599 96),Z5649,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2385 112),Z6422,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3399,(R (R Z7158 u52 52) u116 116),Z3399,Z3399⟩⟩,⟨⟨Z1122,Z5150,(R (R Z7719 u52 52) u116 116),Z1122⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5817,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2714 113),Z6596,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3710,(R Z7243 u74 74),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3824,(R Z7268 u74 74),Z158⟩,⟨Z1164,Z5189,(R Z7751 u98 98),Z1164⟩,⟨Z1959,Z5854,Z1959,Z1959⟩,⟨Z2776,(R (R Z6656 u52 52) u116 116),Z2776,Z2776⟩⟩,⟨⟨Z401,Z4776,(R Z7360 u98 98),Z401⟩,⟨Z1355,Z5322,Z1355,Z1355⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6138,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6896,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z660,Z4932,(R Z7491 u98 98),Z660⟩,⟨Z1505,Z5525,Z1505,Z1505⟩,⟨Z2292,Z6300,Z2292,Z2292⟩,⟨Z3225,Z7060,Z3225,Z3225⟩⟩,⟨⟨Z967,Z5073,Z7600,Z967⟩,⟨(R u96 Z1648 96),Z5697,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2431 112),Z6476,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3506,(R Z7189 u74 74),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3861,(R Z7288 u74 74),(R Z192 u67 67)⟩,⟨Z1193,Z5227,(R (R Z7770 u52 52) u116 116),Z1193⟩,⟨Z1993,(R Z5962 u74 74),Z1993,Z1993⟩,⟨Z2820,(R Z6731 u74 74),Z2820,Z2820⟩⟩,⟨⟨(R u9 Z465 9),Z4816,Z7392,(R u9 Z465 9)⟩,⟨Z1399,Z5376,Z1399,Z1399⟩,⟨(R (R Z2186 u74 74) u98 98),(R Z6178 u74 74),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3075,(R Z6915 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z697,Z4971,Z7513,Z697⟩,⟨(R u32 Z1522 32),Z5557,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2331,Z6336,Z2331,Z2331⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7085 u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1023,Z5103,(R Z7644 u98 98),Z1023⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5743,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2477 112),Z6519,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3613,(R (R (R Z7209 u52 52) u74 74) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z293,Z3879,(R Z7310 u98 98),Z293⟩,⟨(R u32 Z1219 32),Z5260,(R (R Z7833 u52 52) u116 116),(R u32 Z1219 32)⟩,⟨Z2022,Z6048,Z2022,Z2022⟩,⟨(R Z2865 u52 52),Z6764,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z548,Z4866,Z7419,Z548⟩,⟨(R u32 Z1425 32),Z5417,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2225,(R Z6214 u74 74),Z2225,Z2225⟩,⟨(R (R Z3131 u53 53) u57 57),Z6966,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z761,Z5014,(R (R Z7533 u52 52) u116 116),Z761⟩,⟨(R u96 Z1561 96),Z5576,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2350 48),Z6392,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3341,(R (R (R Z7131 u52 52) u98 98) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R Z1090 u81 81),Z5137,(R Z7690 u98 98),(R Z1090 u81 81)⟩,⟨Z1853,Z5772,Z1853,Z1853⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6568 u98 98),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3649,(R Z7229 u74 74),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4745,Z7336,(R (R Z352 u67 67) u69 69)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5286,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2058 112),(R Z6102 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2965,Z6814,Z2965,Z2965⟩⟩,⟨⟨(R Z614 u74 74),Z4911,(R (R (R Z7447 u52 52) u98 98) u116 116),(R Z614 u74 74)⟩,⟨Z1472,Z5484,Z1472,Z1472⟩,⟨(R u48 Z2248 48),Z6260,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3167,(R Z7039 u74 74),Z3167,Z3167⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5052,Z7566,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1603 96),Z5661,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),Z6432,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3434,Z7167,Z3434,Z3434⟩⟩,⟨⟨Z1127,Z5157,Z7727,Z1127⟩,⟨Z1911,Z5826,Z1911,Z1911⟩,⟨(R u113 Z2724 113),Z6604,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3719,(R (R Z7248 u74 74) u98 98),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3828,(R Z7274 u74 74),(R (R Z164 u2 2) u3 3)⟩,⟨Z1178,Z5196,(R (R (R Z7756 u52 52) u98 98) u116 116),Z1178⟩,⟨(R Z1971 u98 98),Z5862,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R Z2783 u114 114),(R (R Z6668 u52 52) u116 116),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4784,Z7370,(R u9 (R u1 Z408 1) 9)⟩,⟨Z1375,Z5339,Z1375,Z1375⟩,⟨Z2140,(R (R Z6148 u52 52) u116 116),Z2140,Z2140⟩,⟨Z3033,(R Z6902 u74 74),Z3033,Z3033⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4938,Z7496,(R (R Z669 u69 69) u73 73)⟩,⟨Z1509,Z5533,Z1509,Z1509⟩,⟨Z2310,Z6308,Z2310,Z2310⟩,⟨Z3236,Z7064,Z3236,Z3236⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5081,(R (R Z7612 u52 52) u116 116),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1652 96),Z5713,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2435 112),Z6486,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3524,(R Z7195 u74 74),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z263,Z3866,Z7296,Z263⟩,⟨Z1197,Z5234,(R (R Z7784 u52 52) u116 116),Z1197⟩,⟨Z2006,Z5982,Z2006,Z2006⟩,⟨Z2827,Z6745,Z2827,Z2827⟩⟩,⟨⟨Z478,Z4821,(R Z7401 u98 98),Z478⟩,⟨Z1403,Z5393,Z1403,Z1403⟩,⟨Z2203,(R Z6186 u74 74),Z2203,Z2203⟩,⟨Z3082,Z6921,Z3082,Z3082⟩⟩,⟨⟨(R Z723 u74 74),Z4978,Z7520,(R Z723 u74 74)⟩,⟨(R u32 Z1533 32),Z5561,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2335,Z6350,Z2335,Z2335⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7094,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z1041 u116 116),Z5107,(R Z7650 u98 98),(R Z1041 u116 116)⟩,⟨Z1799,Z5748,Z1799,Z1799⟩,⟨(R u112 Z2481 112),Z6532,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3617,(R Z7213 u74 74),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z309,Z3883,Z7315,Z309⟩,⟨(R u96 Z1235 96),Z5264,(R (R Z7840 u52 52) u116 116),(R u96 Z1235 96)⟩,⟨Z2026,(R Z6064 u98 98),Z2026,Z2026⟩,⟨Z2876,(R Z6783 u98 98),Z2876,Z2876⟩⟩,⟨⟨(R Z561 u73 73),Z4878,(R Z7424 u98 98),(R Z561 u73 73)⟩,⟨(R u32 Z1432 32),Z5424,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2230,(R Z6224 u74 74),Z2230,Z2230⟩,⟨Z3141,(R (R Z6986 u52 52) u116 116),Z3141,Z3141⟩⟩,⟨⟨Z767,Z5019,Z7542,Z767⟩,⟨(R u32 Z1575 32),Z5582,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2360 48),Z6404,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3384,(R (R Z7139 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z1095,Z5141,(R Z7696 u98 98),Z1095⟩,⟨(R (R Z1868 u98 98) u116 116),Z5785,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u113 Z2614 113),Z6576,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3665,(R Z7233 u74 74),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z359,Z4754,Z7346,Z359⟩,⟨Z1307,Z5292,Z1307,Z1307⟩,⟨(R u112 Z2067 112),Z6112,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2991,(R Z6846 u98 98),Z2991,Z2991⟩⟩,⟨⟨(R u9 Z619 9),Z4915,(R Z7452 u98 98),(R u9 Z619 9)⟩,⟨Z1483,Z5494,Z1483,Z1483⟩,⟨(R u48 Z2259 48),Z6268,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3182,(R Z7045 u74 74),Z3182,Z3182⟩⟩,⟨⟨Z883,Z5059,Z7573,Z883⟩,⟨(R u96 Z1607 96),Z5679,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2403 48),Z6446,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3452,(R Z7177 u74 74),Z3452,Z3452⟩⟩,⟨⟨Z1134,Z5170,(R Z7737 u98 98),Z1134⟩,⟨(R (R Z1922 u69 69) u97 97),Z5830,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2734,Z6614,Z2734,Z2734⟩,⟨Z3756,(R (R Z7252 u74 74) u98 98),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z180 66),Z3832,(R (R (R Z7280 u52 52) u74 74) u116 116),(R u66 Z180 66)⟩,⟨Z1185,Z5206,(R Z7760 u98 98),Z1185⟩,⟨(R Z1975 u98 98),Z5870,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2795,Z6684,Z2795,Z2795⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4791,Z7379,(R u9 (R u1 Z417 1) 9)⟩,⟨Z1385,Z5361,Z1385,Z1385⟩,⟨Z2154,Z6160,Z2154,Z2154⟩,⟨Z3043,(R (R Z6907 u74 74) u98 98),Z3043,Z3043⟩⟩,⟨⟨Z677,Z4948,Z7501,Z677⟩,⟨Z1513,Z5538,Z1513,Z1513⟩,⟨Z2314,Z6316,Z2314,Z2314⟩,⟨Z3251,Z7068,Z3251,Z3251⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5087,(R (R Z7620 u52 52) u116 116),(R (R Z988 u67 67) u81 81)⟩,⟨(R u96 Z1656 96),Z5727,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2458 48),(R Z6494 u98 98),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3564,(R Z7199 u74 74),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3871,Z7302,(R u66 Z284 66)⟩,⟨Z1201,Z5247,(R (R Z7803 u52 52) u116 116),Z1201⟩,⟨Z2013,(R (R Z6006 u52 52) u116 116),Z2013,Z2013⟩,⟨Z2834,(R Z6751 u74 74),Z2834,Z2834⟩⟩,⟨⟨Z518,Z4848,Z7409,Z518⟩,⟨Z1408,Z5401,Z1408,Z1408⟩,⟨Z2209,(R (R Z6194 u74 74) u98 98),Z2209,Z2209⟩,⟨(R Z3103 u116 116),Z6939,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z737,Z4995,(R Z7524 u98 98),Z737⟩,⟨(R u96 Z1547 96),Z5565,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2339,Z6366,Z2339,Z2339⟩,⟨Z3320,Z7100,Z3320,Z3320⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5113,(R (R Z7661 u52 52) u116 116),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5753,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2485 112),(R Z6540 u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3632,(R (R Z7217 u74 74) u98 98),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4734,Z7321,(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1242 96),Z5268,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2035 48),(R (R Z6078 u52 52) u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2891 u116 116),Z6793,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z567,Z4888,Z7435,Z567⟩,⟨(R u96 Z1446 96),Z5453,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2237,Z6238,Z2237,Z2237⟩,⟨(R Z3152 u121 121),Z7007,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z773,Z5034,(R (R Z7552 u52 52) u116 116),Z773⟩,⟨(R u32 Z1579 32),Z5597,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2375 112),Z6414,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3393,Z7147,Z3393,Z3393⟩⟩,⟨⟨Z1105,Z5145,(R (R Z7706 u52 52) u116 116),Z1105⟩,⟨Z1873,Z5795,Z1873,Z1873⟩,⟨(R Z2626 u116 116),Z6586,(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3680,(R Z7239 u74 74),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z377,Z4761,Z7351,Z377⟩,⟨Z1335,Z5302,Z1335,Z1335⟩,⟨(R u112 Z2074 112),Z6122,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z6871 u52 52) u116 116),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R u9 Z625 9),Z4920,(R (R Z7462 u52 52) u116 116),(R u9 Z625 9)⟩,⟨Z1489,Z5508,Z1489,Z1489⟩,⟨(R u112 Z2274 112),Z6280,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3193,(R Z7052 u74 74),Z3193,Z3193⟩⟩,⟨⟨(R u66 Z926 66),Z5063,(R (R Z7582 u52 52) u116 116),(R u66 Z926 66)⟩,⟨(R u32 Z1631 32),Z5684,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2407 48),(R Z6456 u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3463,(R Z7181 u74 74),Z3463,Z3463⟩⟩,⟨⟨Z1141,Z5177,(R Z7741 u98 98),Z1141⟩,⟨Z1930,Z5834,Z1930,Z1930⟩,⟨Z2750,Z6624,Z2750,Z2750⟩,⟨Z3761,(R (R Z7256 u74 74) u98 98),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3821,(R Z7265 u74 74),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1148,Z5184,(R (R (R Z7748 u52 52) u98 98) u116 116),Z1148⟩,⟨Z1953,Z5849,Z1953,Z1953⟩,⟨Z2770,Z6640,Z2770,Z2770⟩⟩,⟨⟨Z383,Z4773,(R Z7357 u98 98),Z383⟩,⟨Z1348,Z5308,Z1348,Z1348⟩,⟨Z2110,(R Z6132 u98 98),Z2110,Z2110⟩,⟨Z3009,Z6892,Z3009,Z3009⟩⟩,⟨⟨(R u9 Z637 9),Z4929,(R (R Z7477 u52 52) u116 116),(R u9 Z637 9)⟩,⟨Z1502,Z5520,Z1502,Z1502⟩,⟨(R u112 Z2285 112),Z6294,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3208,Z7057,Z3208,Z3208⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5068,(R Z7593 u98 98),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1645 96),Z5693,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2428 112),Z6468,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3501,(R Z7186 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z185,Z3856,(R Z7285 u74 74),Z185⟩,⟨Z1190,Z5223,(R Z7765 u98 98),Z1190⟩,⟨Z1988,Z5954,Z1988,Z1988⟩,⟨(R (R Z2813 u51 51) u53 53),Z6712,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z4805,(R (R Z7386 u52 52) u116 116),(R u9 (R u1 Z426 1) 9)⟩,⟨Z1395,Z5372,Z1395,Z1395⟩,⟨(R Z2183 u98 98),(R Z6170 u74 74),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z3048 u121 121),(R Z6912 u74 74),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z689,Z4966,Z7510,Z689⟩,⟨Z1518,Z5544,Z1518,Z1518⟩,⟨Z2327,(R (R Z6326 u52 52) u116 116),Z2327,Z2327⟩,⟨Z3261,Z7078,Z3261,Z3261⟩⟩,⟨⟨Z1017,Z5097,Z7638,Z1017⟩,⟨(R (R Z1734 u2 2) u33 33),Z5738,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2474 112),(R (R Z6510 u52 52) u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3589,(R (R Z7205 u74 74) u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3876,Z7307,(R u66 Z290 66)⟩,⟨(R u32 Z1215 32),Z5256,(R (R Z7819 u52 52) u116 116),(R u32 Z1215 32)⟩,⟨Z2018,Z6040,Z2018,Z2018⟩,⟨Z2839,(R (R (R Z6758 u52 52) u74 74) u116 116),Z2839,Z2839⟩⟩,⟨⟨Z531,Z4862,Z7416,Z531⟩,⟨(R u32 Z1418 32),Z5413,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2218,(R Z6208 u74 74),Z2218,Z2218⟩,⟨Z3115,Z6960,Z3115,Z3115⟩⟩,⟨⟨Z745,Z5007,(R Z7529 u98 98),Z745⟩,⟨(R u96 Z1558 96),Z5573,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2344,(R (R Z6380 u52 52) u116 116),Z2344,Z2344⟩,⟨Z3335,(R (R Z7122 u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨Z1077,Z5132,Z7680,Z1077⟩,⟨Z1822,Z5767,Z1822,Z1822⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z6558 u98 98),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3644,(R Z7223 u74 74),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4742,Z7328,(R (R Z348 u67 67) u69 69)⟩,⟨Z1254,Z5277,Z1254,Z1254⟩,⟨(R u48 Z2047 48),Z6092,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2959,Z6806,Z2959,Z2959⟩⟩,⟨⟨Z600,Z4907,Z7443,Z600⟩,⟨(R u96 Z1457 96),Z5473,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2242,Z6252,Z2242,Z2242⟩,⟨Z3158,Z7035,Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5043,Z7558,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1600 96),Z5652,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2386 112),Z6424,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3403,(R (R Z7159 u52 52) u116 116),Z3403,Z3403⟩⟩,⟨⟨Z1124,Z5151,(R (R Z7720 u52 52) u116 116),Z1124⟩,⟨Z1899,Z5823,Z1899,Z1899⟩,⟨(R u113 Z2718 113),Z6598,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3713,(R Z7244 u74 74),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3825,(R Z7269 u74 74),Z159⟩,⟨Z1167,Z5191,(R Z7753 u98 98),Z1167⟩,⟨Z1960,Z5855,Z1960,Z1960⟩,⟨Z2780,(R (R Z6660 u52 52) u116 116),Z2780,Z2780⟩⟩,⟨⟨Z403,Z4777,(R Z7361 u98 98),Z403⟩,⟨(R Z1359 u74 74),Z5330,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6140,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3030,Z6897,Z3030,Z3030⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4933,Z7492,(R (R Z665 u69 69) u73 73)⟩,⟨Z1506,Z5526,Z1506,Z1506⟩,⟨Z2295,Z6302,Z2295,Z2295⟩,⟨Z3226,Z7061,Z3226,Z3226⟩⟩,⟨⟨Z969,Z5074,Z7601,Z969⟩,⟨(R u96 Z1649 96),Z5704,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2432 112),Z6478,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3512,(R Z7190 u74 74),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z247,Z3862,(R Z7289 u74 74),Z247⟩,⟨Z1194,Z5228,(R (R Z7776 u52 52) u116 116),Z1194⟩,⟨Z1996,Z5970,Z1996,Z1996⟩,⟨Z2821,Z6734,Z2821,Z2821⟩⟩,⟨⟨Z471,Z4817,Z7395,Z471⟩,⟨Z1400,Z5378,Z1400,Z1400⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z6180 u74 74),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨(R Z3077 u52 52),(R Z6916 u74 74),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z706,Z4972,(R (R Z7516 u52 52) u116 116),Z706⟩,⟨(R u32 Z1523 32),Z5558,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2332,Z6340,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7089 u52 52) u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1036,Z5104,(R (R (R Z7646 u52 52) u98 98) u116 116),Z1036⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5744,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2478 112),Z6520,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3614,(R Z7210 u74 74),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3880,Z7311,(R Z297 u69 69)⟩,⟨(R u32 Z1221 32),Z5261,(R (R Z7834 u52 52) u116 116),(R u32 Z1221 32)⟩,⟨Z2023,Z6050,Z2023,Z2023⟩,⟨(R Z2866 u52 52),(R (R Z6773 u52 52) u116 116),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z557,Z4868,Z7421,Z557⟩,⟨(R u32 Z1426 32),Z5420,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2226,(R Z6216 u74 74),Z2226,Z2226⟩,⟨Z3133,Z6967,Z3133,Z3133⟩⟩,⟨⟨Z762,Z5015,Z7535,Z762⟩,⟨Z1572,Z5579,Z1572,Z1572⟩,⟨(R u48 Z2351 48),Z6398,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3351,(R Z7132 u98 98),Z3351,Z3351⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5138,(R (R (R Z7691 u52 52) u98 98) u116 116),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R Z1865 u98 98) u116 116),Z5775,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u50 (R u49 Z2532 49) 50),Z6570,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3651,(R Z7230 u74 74),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z353,Z4749,(R (R Z7337 u52 52) u116 116),Z353⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5287,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2061 112),Z6106,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2984,(R (R Z6823 u52 52) u116 116),Z2984,Z2984⟩⟩,⟨⟨Z616,Z4912,(R Z7448 u98 98),Z616⟩,⟨Z1474,Z5487,Z1474,Z1474⟩,⟨(R u48 Z2249 48),Z6262,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3179,(R Z7041 u74 74),Z3179,Z3179⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5053,(R Z7568 u98 98),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1604 96),Z5662,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2390 112),Z6434,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3437,(R Z7173 u74 74),Z3437,Z3437⟩⟩,⟨⟨Z1128,Z5160,Z7728,Z1128⟩,⟨(R Z1918 u97 97),Z5827,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2725 113),(R (R Z6606 u52 52) u116 116),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3724,(R (R Z7249 u74 74) u98 98),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3829,(R Z7275 u74 74),(R (R Z165 u2 2) u3 3)⟩,⟨Z1180,Z5198,(R (R (R Z7757 u52 52) u98 98) u116 116),Z1180⟩,⟨(R Z1972 u98 98),Z5864,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2785 u114 114),(R (R Z6670 u52 52) u116 116),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4785,(R (R Z7371 u52 52) u116 116),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1376,Z5342,Z1376,Z1376⟩,⟨Z2143,Z6150,Z2143,Z2143⟩,⟨Z3034,(R Z6903 u74 74),Z3034,Z3034⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4940,Z7497,(R (R Z670 u69 69) u73 73)⟩,⟨Z1510,Z5534,Z1510,Z1510⟩,⟨Z2311,(R Z6310 u98 98),Z2311,Z2311⟩,⟨Z3248,Z7065,Z3248,Z3248⟩⟩,⟨⟨(R Z984 u81 81),Z5082,Z7614,(R Z984 u81 81)⟩,⟨(R u96 Z1653 96),Z5720,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2436 112),Z6488,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3525,(R (R (R Z7196 u52 52) u74 74) u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z267,Z3867,(R Z7297 u98 98),Z267⟩,⟨Z1198,Z5236,Z7788,Z1198⟩,⟨Z2007,(R Z5990 u98 98),Z2007,Z2007⟩,⟨Z2829,(R Z6748 u74 74),Z2829,Z2829⟩⟩,⟨⟨Z512,Z4822,(R (R Z7405 u52 52) u116 116),Z512⟩,⟨Z1404,Z5395,Z1404,Z1404⟩,⟨Z2204,(R Z6188 u74 74),Z2204,Z2204⟩,⟨Z3094,Z6923,Z3094,Z3094⟩⟩,⟨⟨Z724,Z4981,Z7521,Z724⟩,⟨(R u32 Z1534 32),Z5562,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2336,Z6352,Z2336,Z2336⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7097 u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1042,Z5108,(R Z7651 u98 98),Z1042⟩,⟨Z1808,Z5749,Z1808,Z1808⟩,⟨(R u112 Z2482 112),(R Z6534 u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3618,(R Z7214 u74 74),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z310,Z3885,Z7316,Z310⟩,⟨(R u96 Z1236 96),Z5265,(R (R Z7841 u52 52) u116 116),(R u96 Z1236 96)⟩,⟨Z2027,Z6066,Z2027,Z2027⟩,⟨Z2882,Z6786,Z2882,Z2882⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4882,(R (R Z7428 u52 52) u116 116),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1440 96),Z5427,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2231,(R Z6230 u74 74),Z2231,Z2231⟩,⟨Z3145,(R (R (R Z6995 u52 52) u98 98) u116 116),Z3145,Z3145⟩⟩,⟨⟨Z768,Z5028,(R (R Z7546 u52 52) u116 116),Z768⟩,⟨(R u32 Z1576 32),Z5583,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2361 48),Z6408,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3385,Z7141,Z3385,Z3385⟩⟩,⟨⟨Z1100,Z5142,Z7698,Z1100⟩,⟨(R Z1869 u116 116),Z5788,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2615 113),(R (R Z6578 u52 52) u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3668,(R Z7234 u74 74),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z360,Z4757,(R (R Z7347 u52 52) u116 116),Z360⟩,⟨Z1315,Z5293,Z1315,Z1315⟩,⟨(R u112 Z2070 112),Z6114,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z6850 u52 52) u116 116),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z621,Z4916,Z7454,Z621⟩,⟨Z1484,Z5497,Z1484,Z1484⟩,⟨(R u48 Z2261 48),(R (R Z6270 u52 52) u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3184,(R (R (R Z7047 u52 52) u74 74) u116 116),Z3184,Z3184⟩⟩,⟨⟨Z920,Z5060,Z7574,Z920⟩,⟨(R u96 Z1608 96),Z5680,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2404 48),Z6448,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3456,(R (R Z7178 u74 74) u98 98),Z3456,Z3456⟩⟩,⟨⟨Z1137,Z5171,(R Z7738 u98 98),Z1137⟩,⟨(R (R Z1923 u69 69) u97 97),Z5831,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u50 Z2745 50),Z6616,(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3758,(R (R Z7253 u74 74) u98 98),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z181 66),Z3852,(R (R (R Z7281 u52 52) u74 74) u116 116),(R u66 Z181 66)⟩,⟨Z1186,Z5211,(R Z7761 u98 98),Z1186⟩,⟨(R Z1976 u98 98),Z5871,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2796,Z6688,Z2796,Z2796⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z4792,Z7381,(R u9 (R u1 Z420 1) 9)⟩,⟨Z1388,Z5362,Z1388,Z1388⟩,⟨Z2159,Z6162,Z2159,Z2159⟩,⟨Z3044,(R Z6908 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z678,Z4950,(R Z7502 u98 98),Z678⟩,⟨Z1514,Z5539,Z1514,Z1514⟩,⟨Z2315,Z6318,Z2315,Z2315⟩,⟨Z3252,Z7071,Z3252,Z3252⟩⟩,⟨⟨Z989,Z5088,(R (R Z7621 u52 52) u116 116),Z989⟩,⟨(R u96 Z1657 96),Z5728,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2462 48),(R Z6496 u98 98),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3566,(R Z7200 u74 74),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3872,Z7303,(R u66 Z285 66)⟩,⟨(R u32 Z1203 32),Z5248,(R (R Z7804 u52 52) u116 116),(R u32 Z1203 32)⟩,⟨Z2014,(R (R Z6008 u52 52) u116 116),Z2014,Z2014⟩,⟨Z2835,(R Z6752 u74 74),Z2835,Z2835⟩⟩,⟨⟨Z519,Z4854,Z7410,Z519⟩,⟨Z1409,Z5402,Z1409,Z1409⟩,⟨Z2212,(R (R Z6196 u74 74) u98 98),Z2212,Z2212⟩,⟨(R Z3104 u116 116),Z6946,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z738,Z4996,(R (R (R Z7525 u52 52) u98 98) u116 116),Z738⟩,⟨(R u96 Z1548 96),Z5566,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2340,Z6368,Z2340,Z2340⟩,⟨Z3326,(R (R Z7101 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5114,(R (R Z7667 u52 52) u116 116),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5754,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2487 112),(R (R (R Z6546 u52 52) u98 98) u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3633,(R Z7219 u74 74),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z335,Z4735,(R Z7322 u98 98),Z335⟩,⟨(R u96 Z1244 96),Z5269,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2038 48),(R (R Z6080 u52 52) u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2892 u116 116),Z6795,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z588,Z4892,Z7437,Z588⟩,⟨(R u96 Z1450 96),Z5455,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2238,Z6242,Z2238,Z2238⟩,⟨(R Z3153 u121 121),Z7008,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z774,Z5035,(R (R Z7553 u52 52) u116 116),Z774⟩,⟨(R u32 Z1580 32),Z5603,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2376 112),Z6416,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3394,(R (R Z7152 u52 52) u116 116),Z3394,Z3394⟩⟩,⟨⟨Z1112,Z5146,(R (R Z7712 u52 52) u116 116),Z1112⟩,⟨(R (R Z1893 u5 5) u33 33),Z5813,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2708 113),Z6588,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3704,(R Z7240 u74 74),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z378,Z4763,Z7352,Z378⟩,⟨Z1337,Z5303,Z1337,Z1337⟩,⟨(R u112 Z2076 112),Z6124,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2998 u114 114),Z6878,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z628,Z4921,(R (R Z7468 u52 52) u116 116),Z628⟩,⟨Z1497,Z5511,Z1497,Z1497⟩,⟨(R u112 Z2275 112),Z6286,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3201,Z7053,Z3201,Z3201⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5064,(R Z7588 u98 98),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1636 32),Z5685,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2408 48),Z6458,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3465,(R (R (R Z7182 u52 52) u74 74) u116 116),Z3465,Z3465⟩⟩,⟨⟨Z1142,Z5178,(R (R (R Z7742 u52 52) u98 98) u116 116),Z1142⟩,⟨Z1931,Z5836,Z1931,Z1931⟩,⟨(R u50 Z2751 50),Z6628,(R u50 Z2751 50),(R u50 Z2751 50)⟩,⟨Z3762,(R Z7258 u74 74),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u66 Z87 66) u74 74) u98 98),Z3822,(R (R (R Z7266 u52 52) u74 74) u116 116),(R (R (R u66 Z87 66) u74 74) u98 98)⟩,⟨Z1160,Z5185,(R Z7749 u98 98),Z1160⟩,⟨Z1954,Z5852,Z1954,Z1954⟩,⟨Z2774,Z6648,Z2774,Z2774⟩⟩,⟨⟨Z385,Z4774,(R Z7358 u98 98),Z385⟩,⟨Z1351,Z5309,Z1351,Z1351⟩,⟨(R (R Z2130 u97 97) u121 121),Z6134,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3018,Z6893,Z3018,Z3018⟩⟩,⟨⟨Z648,Z4930,Z7489,Z648⟩,⟨Z1503,Z5521,Z1503,Z1503⟩,⟨(R u112 Z2286 112),Z6296,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3210,(R Z7058 u98 98),Z3210,Z3210⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5071,Z7597,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1646 96),Z5694,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2429 112),(R (R Z6470 u52 52) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3503,(R Z7187 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z186,Z3859,(R Z7286 u74 74),Z186⟩,⟨Z1191,Z5224,(R Z7766 u98 98),Z1191⟩,⟨Z1989,Z5956,Z1989,Z1989⟩,⟨Z2818,Z6715,Z2818,Z2818⟩⟩,⟨⟨(R u9 Z429 9),Z4812,(R (R Z7387 u52 52) u116 116),(R u9 Z429 9)⟩,⟨Z1397,Z5374,Z1397,Z1397⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z6174 u74 74),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨(R Z3049 u121 121),(R Z6913 u74 74),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z694,Z4967,Z7511,Z694⟩,⟨(R u32 Z1520 32),Z5547,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2328,(R (R Z6328 u52 52) u116 116),Z2328,Z2328⟩,⟨Z3262,Z7082,Z3262,Z3262⟩⟩,⟨⟨Z1018,Z5100,Z7639,Z1018⟩,⟨Z1765,Z5741,Z1765,Z1765⟩,⟨(R u112 Z2475 112),(R (R Z6512 u52 52) u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3591,(R Z7206 u74 74),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),Z3877,Z7308,(R u66 Z291 66)⟩,⟨(R u32 Z1216 32),Z5257,(R (R Z7820 u52 52) u116 116),(R u32 Z1216 32)⟩,⟨Z2019,Z6044,Z2019,Z2019⟩,⟨Z2840,(R Z6762 u74 74),Z2840,Z2840⟩⟩,⟨⟨Z544,Z4863,(R (R Z7417 u52 52) u116 116),Z544⟩,⟨(R u32 Z1419 32),Z5414,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2219,(R (R (R Z6210 u52 52) u74 74) u116 116),Z2219,Z2219⟩,⟨Z3121,(R Z6961 u98 98),Z3121,Z3121⟩⟩,⟨⟨Z747,Z5011,(R Z7530 u98 98),Z747⟩,⟨(R u96 Z1559 96),Z5574,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2345,Z6384,Z2345,Z2345⟩,⟨Z3337,Z7123,Z3337,Z3337⟩⟩,⟨⟨Z1083,Z5133,(R Z7688 u98 98),Z1083⟩,⟨(R Z1844 u52 52),Z5768,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z6560 u98 98),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3645,(R Z7227 u74 74),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4743,Z7332,(R (R Z349 u67 67) u69 69)⟩,⟨(R (R Z1276 u17 17) u57 57),Z5280,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u48 Z2048 48),Z6098,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u50 Z2961 50),Z6807,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R Z612 u74 74),Z4909,(R Z7444 u98 98),(R Z612 u74 74)⟩,⟨(R u96 Z1458 96),Z5476,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2243 48),(R Z6254 u98 98),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3163,(R Z7037 u74 74),Z3163,Z3163⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5045,Z7559,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1601 96),Z5657,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2387 112),(R (R Z6425 u52 52) u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3432,(R (R Z7160 u52 52) u116 116),Z3432,Z3432⟩⟩,⟨⟨Z1125,Z5153,(R (R Z7722 u52 52) u116 116),Z1125⟩,⟨Z1900,Z5824,Z1900,Z1900⟩,⟨(R u113 Z2719 113),Z6600,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3715,(R Z7246 u74 74),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3826,(R (R (R Z7272 u52 52) u74 74) u116 116),Z160⟩,⟨Z1175,Z5192,(R (R (R Z7754 u52 52) u98 98) u116 116),Z1175⟩,⟨Z1966,Z5856,Z1966,Z1966⟩,⟨(R Z2781 u114 114),(R (R Z6662 u52 52) u116 116),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z404,Z4778,Z7363,Z404⟩,⟨Z1360,Z5333,Z1360,Z1360⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6142,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3031,Z6898,Z3031,Z3031⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4935,Z7494,(R (R Z666 u69 69) u73 73)⟩,⟨Z1507,Z5529,Z1507,Z1507⟩,⟨Z2305,Z6304,Z2305,Z2305⟩,⟨Z3234,(R (R Z7062 u52 52) u116 116),Z3234,Z3234⟩⟩,⟨⟨Z971,Z5078,(R (R Z7606 u52 52) u116 116),Z971⟩,⟨(R u96 Z1650 96),Z5706,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2433 112),Z6480,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3519,(R Z7191 u74 74),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z261,Z3863,Z7294,Z261⟩,⟨Z1195,Z5230,(R (R Z7782 u52 52) u116 116),Z1195⟩,⟨Z1999,Z5972,Z1999,Z1999⟩,⟨Z2822,(R (R Z6742 u52 52) u116 116),Z2822,Z2822⟩⟩,⟨⟨Z472,Z4818,Z7398,Z472⟩,⟨Z1401,Z5380,Z1401,Z1401⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z6182 u74 74),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨(R Z3078 u52 52),Z6919,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z720 u74 74),Z4973,Z7517,(R Z720 u74 74)⟩,⟨(R u32 Z1531 32),Z5559,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2333,Z6344,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7090,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z1037 u116 116),Z5105,(R Z7647 u98 98),(R Z1037 u116 116)⟩,⟨Z1796,Z5745,Z1796,Z1796⟩,⟨(R u112 Z2479 112),Z6524,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3615,(R Z7211 u74 74),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z300,Z3881,Z7313,Z300⟩,⟨(R u96 Z1229 96),Z5262,(R (R Z7837 u52 52) u116 116),(R u96 Z1229 96)⟩,⟨Z2024,Z6054,Z2024,Z2024⟩,⟨Z2869,Z6779,Z2869,Z2869⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4876,Z7422,(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1430 32),Z5422,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2228,(R Z6218 u74 74),Z2228,Z2228⟩,⟨Z3135,Z6970,Z3135,Z3135⟩⟩,⟨⟨Z764,Z5016,(R (R Z7540 u52 52) u116 116),Z764⟩,⟨(R u32 Z1573 32),Z5580,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2352 48),Z6400,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3352,(R Z7133 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5139,(R Z7693 u98 98),(R (R Z1093 u69 69) u81 81)⟩,⟨(R Z1866 u98 98),Z5777,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2612 113),Z6572,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3658,(R Z7231 u74 74),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z354,Z4751,Z7340,Z354⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5288,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u112 Z2064 112),Z6108,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2985,(R (R Z6833 u52 52) u116 116),Z2985,Z2985⟩⟩,⟨⟨(R Z617 u74 74),Z4913,(R Z7449 u98 98),(R Z617 u74 74)⟩,⟨Z1476,Z5488,Z1476,Z1476⟩,⟨(R u48 Z2254 48),Z6264,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3180,(R Z7042 u74 74),Z3180,Z3180⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5056,Z7571,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1605 96),Z5666,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2401,Z6436,Z2401,Z2401⟩,⟨Z3439,(R Z7175 u74 74),Z3439,Z3439⟩⟩,⟨⟨Z1130,Z5164,(R (R (R Z7735 u52 52) u98 98) u116 116),Z1130⟩,⟨(R (R Z1919 u69 69) u97 97),Z5828,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2726 113),(R (R Z6608 u52 52) u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3733,(R (R Z7250 u74 74) u98 98),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z178 66),Z3830,(R (R (R Z7278 u52 52) u74 74) u116 116),(R u66 Z178 66)⟩,⟨Z1181,Z5201,(R (R (R Z7758 u52 52) u98 98) u116 116),Z1181⟩,⟨(R Z1973 u98 98),Z5865,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R Z2786 u114 114),(R (R Z6672 u52 52) u116 116),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z4788,(R (R Z7377 u52 52) u116 116),(R u9 (R u1 Z414 1) 9)⟩,⟨Z1380,Z5356,Z1380,Z1380⟩,⟨Z2145,Z6154,Z2145,Z2145⟩,⟨Z3035,(R Z6904 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z671,Z4941,Z7499,Z671⟩,⟨Z1511,Z5536,Z1511,Z1511⟩,⟨Z2312,(R Z6312 u98 98),Z2312,Z2312⟩,⟨Z3249,Z7066,Z3249,Z3249⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5083,(R (R Z7618 u52 52) u116 116),(R (R Z985 u67 67) u81 81)⟩,⟨(R u96 Z1654 96),Z5723,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2437 112),Z6490,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3531,(R Z7197 u74 74),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3868,Z7300,(R (R Z270 u2 2) u5 5)⟩,⟨Z1199,Z5237,(R (R Z7797 u52 52) u116 116),Z1199⟩,⟨Z2009,Z6002,Z2009,Z2009⟩,⟨Z2830,(R Z6749 u74 74),Z2830,Z2830⟩⟩,⟨⟨(R u9 Z513 9),Z4825,Z7406,(R u9 Z513 9)⟩,⟨Z1406,Z5396,Z1406,Z1406⟩,⟨Z2205,(R Z6190 u74 74),Z2205,Z2205⟩,⟨(R Z3100 u116 116),(R (R Z6926 u52 52) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z735,Z4992,(R Z7522 u98 98),Z735⟩,⟨(R u32 Z1535 32),Z5563,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2337,Z6356,Z2337,Z2337⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7098,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1044,Z5109,(R (R Z7654 u52 52) u116 116),Z1044⟩,⟨(R Z1812 u97 97),Z5751,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2483 112),(R Z6536 u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3619,(R Z7215 u74 74),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z320,Z3886,Z7318,Z320⟩,⟨(R u96 Z1238 96),Z5266,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2028,Z6074,Z2028,Z2028⟩,⟨(R Z2887 u116 116),(R (R Z6787 u52 52) u116 116),(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4883,Z7431,(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1444 96),Z5429,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2235,Z6234,Z2235,Z2235⟩,⟨Z3147,(R (R Z7003 u52 52) u116 116),Z3147,Z3147⟩⟩,⟨⟨Z771,Z5030,Z7547,Z771⟩,⟨(R u32 Z1577 32),Z5585,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2362 48),(R Z6410 u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3388,Z7145,Z3388,Z3388⟩⟩,⟨⟨Z1101,Z5143,(R (R Z7699 u52 52) u116 116),Z1101⟩,⟨(R (R Z1870 u98 98) u116 116),Z5792,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u113 Z2616 113),(R (R Z6580 u52 52) u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3670,(R Z7235 u74 74),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z366,Z4758,Z7348,Z366⟩,⟨Z1330,Z5298,Z1330,Z1330⟩,⟨(R u112 Z2071 112),Z6118,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2994 u114 114) u121 121),(R (R Z6863 u52 52) u116 116),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z622,Z4917,(R (R Z7455 u52 52) u116 116),Z622⟩,⟨Z1485,Z5502,Z1485,Z1485⟩,⟨(R u112 Z2269 112),(R (R Z6272 u52 52) u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3189,(R Z7048 u74 74),Z3189,Z3189⟩⟩,⟨⟨(R u66 Z921 66),Z5061,(R Z7578 u98 98),(R u66 Z921 66)⟩,⟨(R u32 Z1628 32),Z5681,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2405 48),Z6452,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3460,(R Z7179 u74 74),Z3460,Z3460⟩⟩,⟨⟨Z1139,Z5172,(R Z7739 u98 98),Z1139⟩,⟨Z1924,Z5832,Z1924,Z1924⟩,⟨Z2748,Z6620,Z2748,Z2748⟩,⟨Z3759,(R (R Z7254 u74 74) u98 98),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z182 66),Z3853,(R (R (R Z7282 u52 52) u74 74) u116 116),(R u66 Z182 66)⟩,⟨Z1187,Z5213,(R Z7762 u98 98),Z1187⟩,⟨Z1977,Z5872,Z1977,Z1977⟩,⟨Z2797,Z6692,Z2797,Z2797⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4793,(R (R Z7383 u52 52) u116 116),(R u9 (R u1 Z421 1) 9)⟩,⟨Z1389,Z5363,Z1389,Z1389⟩,⟨Z2162,Z6164,Z2162,Z2162⟩,⟨Z3045,(R Z6909 u74 74),Z3045,Z3045⟩⟩,⟨⟨Z679,Z4951,Z7503,Z679⟩,⟨Z1515,Z5540,Z1515,Z1515⟩,⟨Z2318,Z6320,Z2318,Z2318⟩,⟨Z3258,Z7073,Z3258,Z3258⟩⟩,⟨⟨Z992,Z5091,(R (R Z7622 u52 52) u116 116),Z992⟩,⟨(R u96 Z1658 96),Z5730,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2471 48),Z6498,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3572,(R Z7201 u74 74),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3873,Z7304,(R u66 Z286 66)⟩,⟨(R u32 Z1206 32),Z5250,(R (R Z7805 u52 52) u116 116),(R u32 Z1206 32)⟩,⟨Z2015,Z6030,Z2015,Z2015⟩,⟨Z2836,(R (R Z6754 u74 74) u98 98),Z2836,Z2836⟩⟩,⟨⟨Z522,Z4858,Z7411,Z522⟩,⟨Z1410,Z5404,Z1410,Z1410⟩,⟨Z2214,(R Z6198 u74 74),Z2214,Z2214⟩,⟨Z3105,Z6948,Z3105,Z3105⟩⟩,⟨⟨Z739,Z5000,(R Z7526 u98 98),Z739⟩,⟨(R u96 Z1549 96),Z5569,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2341,Z6374,Z2341,Z2341⟩,⟨Z3328,Z7103,Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5116,(R (R Z7673 u52 52) u116 116),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5761,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2511 113),(R (R (R Z6548 u52 52) u98 98) u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3635,(R Z7220 u74 74),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z336,Z4737,Z7324,Z336⟩,⟨(R u96 Z1245 96),Z5270,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2039 48),Z6084,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2946,(R (R Z6800 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨Z590,Z4900,(R (R Z7438 u52 52) u116 116),Z590⟩,⟨(R u96 Z1451 96),Z5459,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2239,Z6244,Z2239,Z2239⟩,⟨(R Z3154 u121 121),(R (R Z7024 u52 52) u116 116),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z775,Z5036,(R (R Z7554 u52 52) u116 116),Z775⟩,⟨(R u32 Z1581 32),Z5624,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2377 112),Z6418,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3395,Z7153,Z3395,Z3395⟩⟩,⟨⟨Z1119,Z5147,Z7714,Z1119⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5815,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2712 113),Z6592,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3707,(R Z7241 u74 74),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z379,Z4767,(R Z7353 u98 98),Z379⟩,⟨Z1338,Z5304,Z1338,Z1338⟩,⟨Z2079,Z6126,Z2079,Z2079⟩,⟨Z2999,(R Z6884 u74 74),Z2999,Z2999⟩⟩,⟨⟨(R u9 Z630 9),Z4923,Z7472,(R u9 Z630 9)⟩,⟨Z1498,Z5513,Z1498,Z1498⟩,⟨(R u112 Z2279 112),Z6288,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3202,Z7054,Z3202,Z3202⟩⟩,⟨⟨Z936,Z5065,(R Z7590 u98 98),Z936⟩,⟨(R u32 Z1642 32),Z5686,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2409 48),Z6460,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3467,(R Z7183 u74 74),Z3467,Z3467⟩⟩,⟨⟨Z1143,Z5181,(R Z7744 u98 98),Z1143⟩,⟨Z1934,Z5837,Z1934,Z1934⟩,⟨(R u50 Z2753 50),(R (R Z6632 u52 52) u116 116),(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3763,(R (R (R Z7259 u52 52) u74 74) u116 116),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33873 ok33873)
