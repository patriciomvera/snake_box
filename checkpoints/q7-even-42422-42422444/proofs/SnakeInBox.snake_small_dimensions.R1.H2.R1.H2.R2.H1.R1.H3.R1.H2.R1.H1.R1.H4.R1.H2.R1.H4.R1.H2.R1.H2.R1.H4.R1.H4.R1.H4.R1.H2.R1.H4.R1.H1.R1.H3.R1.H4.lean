import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s40745 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 1056889) (lf 8781343815899115896854) (lf 1138821)) (node (lf 11678318759) (lf 9297861658262689251352) (lf 11678318759) (lf 11678318759)) (node (lf 2105521) (lf 9371927886321861476428) (lf 2105521) (lf 2105521)) (node (lf 14967070927) (lf 1157559260491448428) (lf 14967070927) (lf 14967070927))) (node (node (lf 86321394720901) (lf 3440943) (lf 9076536759274302636058) (lf 86321394720901)) (node (lf 8707655931444491223180) (lf 6863008536317934354460) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871693) (lf 1157554855733985288) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389500973) (lf 9076536749378697986056) (lf 8389500973) (lf 8389500973))) (node (node (lf 46731190542357) (lf 3506545) (lf 8781596025174830497828) (lf 46731190542357)) (node (lf 64324987297813) (lf 9371864810638310735902) (lf 64324987297813) (lf 64324987297813)) (node (lf 133605361377491) (lf 93469293232148) (lf 133605361377491) (lf 133605361377491)) (node (lf 2056435) (lf 7305658327697637818380) (lf 2056435) (lf 2056435))) (node (node (lf 8043618172539944263826) (lf 6198817656675055681552) (lf 8781560015069509140550) (lf 8043618172539944263826)) (node (lf 16845889723) (lf 9298086850338686091310) (lf 16845889723) (lf 16845889723)) (node (lf 16711884953) (lf 1157560355171254308) (lf 16711884953) (lf 16711884953)) (node (lf 1702428837122097210) (lf 8707773007988211138574) (lf 1702428837122097210) (lf 1702428837122097210)))) (node (node (node (lf 581647) (lf 3244301) (lf 7453232285785140805654) (lf 581647)) (node (lf 97318121808009) (lf 9371765728147973521432) (lf 97318121808009) (lf 97318121808009)) (node (lf 13826064583) (lf 9372026969911710318676) (lf 13826064583) (lf 13826064583)) (node (lf 106390194915959185433296928) (lf 6124949611188743929864) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 2080514063) (lf 3547567) (lf 8707755000186771390490) (lf 2080514063)) (node (lf 105015105904807) (lf 9371864809538799108124) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858300559) (lf 1157516373094875148) (lf 114912858300559) (lf 114912858300559)) (node (lf 1080994218401956012) (lf 9076563770976462258184) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 118208171548823) (lf 3277179) (lf 9002776811174164250662) (lf 118208171548823)) (node (lf 93696104730989123407757334) (lf 8043555127638289121320) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443449557) (lf 1157533965952270358) (lf 16443449557) (lf 16443449557)) (node (lf 139104664330421) (lf 8781559983183671934988) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 121508719730843) (lf 7822194185559232315408) (lf 9224471024023693590598) (lf 121508719730843)) (node (lf 8389107741) (lf 9371864822732938641460) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439131) (lf 1157559255793827878) (lf 121510733439131) (lf 121510733439131)) (node (lf 9372081034554964132026) (lf 891797393312530452) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 110511187435657) (lf 3522841) (lf 8707754997987748134934) (lf 110511187435657)) (node (lf 129205167055019) (lf 6346391615862070296604) (lf 129205167055019) (lf 129205167055019)) (node (lf 1663051) (lf 9372063014101892137072) (lf 1663051) (lf 1663051)) (node (lf 1990891) (lf 891787497707831304) (lf 1990891) (lf 1990891))) (node (node (lf 783713206245908618) (lf 3277139) (lf 9224470999834437779482) (lf 783713206245908618)) (node (lf 7583703087) (lf 7527046288075924013086) (lf 7583703087) (lf 7583703087)) (node (lf 8781587041621250719886) (lf 1157562552583929868) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140203907735759) (lf 8781596009781667708936) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 48929945346057) (lf 3539327) (lf 8781596026274342125606) (lf 48929945346057)) (node (lf 3825655833) (lf 8043618180232095678508) (lf 3825655833) (lf 3825655833)) (node (lf 135804653068499) (lf 765700457674129434) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204444672215) (lf 9002686725987477143566) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 87421577519247) (lf 7527109330774125920272) (lf 9224444009022999085138) (lf 87421577519247)) (node (lf 4228309023) (lf 9371927874227233570870) (lf 4228309023) (lf 4228309023)) (node (lf 9224362949183415074970) (lf 909835987185123398) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 139105067245805) (lf 891806189405683732) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13624369291) (lf 3522847) (lf 8781713111068560949270) (lf 13624369291)) (node (lf 90673421238059478307602444) (lf 6862945485923151052828) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1053955576194228362) (lf 725162012505718792) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 15906726091) (lf 7305604282303086018568) (lf 15906726091) (lf 15906726091))) (node (node (lf 79724190736521) (lf 3440993) (lf 9076563786369625047076) (lf 79724190736521)) (node (lf 12550856885) (lf 8043600158137004769310) (lf 12550856885) (lf 12550856885)) (node (lf 14027432137) (lf 1062938032275816462) (lf 14027432137) (lf 14027432137)) (node (lf 111225898279995991998988336) (lf 747674506507747340) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1270046982769180699) (lf 5829873768000938803216) (lf 7748542331546732412970) (lf 1270046982769180699)) (node (lf 16711622809) (lf 9372080991117006307372) (lf 16711622809) (lf 16711622809)) (node (lf 5973401625) (lf 1157562553523453978) (lf 5973401625) (lf 5973401625)) (node (lf 13872528070710259286072) (lf 9224110705267177717774) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1319057) (lf 9298113855443775946768) (lf 1319057) (lf 1319057)) (node (lf 499761) (lf 9371909862027747311674) (lf 499761) (lf 499761)) (node (lf 14832804045) (lf 1071967772794011722) (lf 14832804045) (lf 14832804045)) (node (lf 69827243663455) (lf 1071972167417741332) (lf 69827243663455) (lf 69827243663455))))) (node (node (node (node (lf 9463472261) (lf 2105593) (lf 6125057705276382412822) (lf 9463472261)) (node (lf 22542605918217) (lf 7895918115857467949080) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758963845) (lf 8043744299713359953998) (lf 13758963845) (lf 13758963845)) (node (lf 17114587351) (lf 1099009161767583854) (lf 17114587351) (lf 17114587351))) (node (node (lf 112711552868493) (lf 3359031) (lf 7453232287984164061210) (lf 112711552868493)) (node (lf 1433647) (lf 7527109337371195686940) (lf 1433647) (lf 1433647)) (node (lf 15906480269) (lf 1125988426656464904) (lf 15906480269) (lf 15906480269)) (node (lf 139104396091627) (lf 7453232278088559411208) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1243039680132513813) (lf 3277175) (lf 9076861023945032040484) (lf 1243039680132513813)) (node (lf 12416622757) (lf 9371873817837565493278) (lf 12416622757) (lf 12416622757)) (node (lf 1089990970819895442) (lf 111061479538708) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 68727597867093) (lf 9002758782482003574796) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1286173) (lf 7600770206279531741200) (lf 8707809067571555745862) (lf 1286173)) (node (lf 16845856939) (lf 8855419035764380090414) (lf 16845856939) (lf 16845856939)) (node (lf 52232909905995) (lf 1157518573862993958) (lf 52232909905995) (lf 52232909905995)) (node (lf 139105067229371) (lf 9002956941965119864846) (lf 139105067229371) (lf 139105067229371)))) (node (node (node (lf 1122313) (lf 3408145) (lf 9002758787979561713686) (lf 1122313)) (node (lf 11342749833) (lf 9371864807339775852568) (lf 11342749833) (lf 11342749833)) (node (lf 1477229061658451976) (lf 9298140915524447191126) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 2105567) (lf 6051171642093026263048) (lf 2105567) (lf 2105567))) (node (node (lf 43433863553039) (lf 3539273) (lf 9224263834251578359834) (lf 43433863553039)) (node (lf 131403384971407) (lf 8043744272225569259548) (lf 131403384971407) (lf 131403384971407)) (node (lf 122609439695047) (lf 1157533965281181708) (lf 122609439695047) (lf 122609439695047)) (node (lf 69826572574799) (lf 8707754990291166740488) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 118209782145171) (lf 3391869) (lf 8707755006783841157158) (lf 118209782145171)) (node (lf 101717107859607) (lf 9371765736944066543656) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003847) (lf 1062938032812687382) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135041812513849524) (lf 9076743917160580661260) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 990895282853224588) (lf 9371720687753653223440) (lf 9002956974950468698186) (lf 990895282853224588)) (node (lf 16980091067) (lf 9372026952319524274228) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356819) (lf 1157562554328760358) (lf 138003676356819) (lf 138003676356819)) (node (lf 68727732084845) (lf 945846087204503572) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 900803498022609028) (lf 3293467) (lf 9224263832052555104278) (lf 900803498022609028)) (node (lf 1053937981860438154) (lf 6862900449926877265948) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 181425459019851) (lf 88520216551438) (lf 181425459019851) (lf 181425459019851)) (node (lf 958501) (lf 6124994647185017716744) (lf 958501) (lf 958501))) (node (node (lf 927837191354310794) (lf 3424597) (lf 7748380198661611896868) (lf 927837191354310794)) (node (lf 7583703081) (lf 9297933719155262193694) (lf 7583703081) (lf 7583703081)) (node (lf 5436465229) (lf 1157507577135939598) (lf 5436465229) (lf 5436465229)) (node (lf 140203773485231) (lf 8781713103371979554824) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 84628054252200188107194376) (lf 6346364587667236257808) (lf 9003074048749571244070) (lf 84628054252200188107194376)) (node (lf 3825541145) (lf 8043699245025388494892) (lf 3825541145) (lf 3825541145)) (node (lf 135804116164759) (lf 909815645750247450) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310421687) (lf 6125012664882062114830) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8191075032088930599054) (lf 9297996761853464100880) (lf 9224480052113669275756) (lf 8191075032088930599054)) (node (lf 12819325111) (lf 8043681238323460374586) (lf 12819325111) (lf 12819325111)) (node (lf 8389369947) (lf 1062958374515998790) (lf 8389369947) (lf 8389369947)) (node (lf 139104664527069) (lf 945864778902454292) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 24740957921293) (lf 3457321) (lf 9003083047152732979222) (lf 24740957921293)) (node (lf 95119232770189) (lf 7379472334386467536924) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162635) (lf 738678858701897736) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943787) (lf 8781343808202534502408) (lf 16040943787) (lf 16040943787))) (node (node (lf 6493974569610265067656) (lf 3539297) (lf 8707755005684329529380) (lf 6493974569610265067656)) (node (lf 16308986037) (lf 7600896314765679738910) (lf 16308986037) (lf 16308986037)) (node (lf 14027399313) (lf 1098966829294845966) (lf 14027399313) (lf 14027399313)) (node (lf 16175194289) (lf 7453160222693544607756) (lf 16175194289) (lf 16175194289))) (node (node (lf 102815008792731) (lf 6641530507245635469328) (lf 9076707904856236048426) (lf 102815008792731)) (node (lf 67624193450027) (lf 9371765740242601426990) (lf 67624193450027) (lf 67624193450027)) (node (lf 8120901705) (lf 1157518573728776228) (lf 8120901705) (lf 8120901705)) (node (lf 16712130745) (lf 8707610878401625505806) (lf 16712130745) (lf 16712130745))) (node (node (lf 95119098552453) (lf 9298140877041540218896) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564857) (lf 9371927876426256826426) (lf 1564857) (lf 1564857)) (node (lf 14832738461) (lf 1107996569813041226) (lf 14832738461) (lf 14832738461)) (node (lf 115457138711704186634616894) (lf 1071986461069115412) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1155205) (lf 3350935) (lf 7748371183765775745046) (lf 1155205)) (node (lf 101716168335525) (lf 6862963498122637312024) (lf 101716168335525) (lf 101716168335525)) (node (lf 13691846788) (lf 9371909873022863589454) (lf 13691846788) (lf 13691846788)) (node (lf 17114587295) (lf 1157562559160598638) (lf 17114587295) (lf 17114587295))) (node (node (lf 112711552966797) (lf 3522875) (lf 9002758790178584969242) (lf 112711552966797)) (node (lf 34637770711055) (lf 8043618171436002656284) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523139655) (lf 141296639574028) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104127639725) (lf 9002758780282980319240) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47830836387863) (lf 3424633) (lf 9224443983734231646244) (lf 47830836387863)) (node (lf 16443154597) (lf 8855419026968287068190) (lf 16443154597) (lf 16443154597)) (node (lf 12544308438262711230546) (lf 137449758998548) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 8389566549) (lf 7748398199865981878284) (lf 8389566549) (lf 8389566549))) (node (node (lf 33537051025421) (lf 6346436645261274316816) (lf 9224317901636362715206) (lf 33537051025421)) (node (lf 4094124085) (lf 9150666020136072118318) (lf 4094124085) (lf 4094124085)) (node (lf 67626072694859) (lf 1157536166049300518) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578791643) (lf 9224434964440348983310) (lf 140204578791643) (lf 140204578791643)))) (node (node (node (lf 40134926082057) (lf 3522833) (lf 7453250300183650320406) (lf 40134926082057)) (node (lf 32438747504683) (lf 8043735262827291246616) (lf 32438747504683) (lf 32438747504683)) (node (lf 13490512009) (lf 9298276023513268551766) (lf 13490512009) (lf 13490512009)) (node (lf 2105565) (lf 7453124191697502322696) (lf 2105565) (lf 2105565))) (node (node (lf 87420906365067) (lf 3260747) (lf 8707809043382299934746) (lf 87420906365067)) (node (lf 7010555477762724118670) (lf 9371927859933582409756) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609439694991) (lf 1062938032141598732) (lf 122609439694991) (lf 122609439694991)) (node (lf 1648386740367253582) (lf 9224263824355973709832) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 963870386017198226) (lf 3506557) (lf 9224263840848648126502) (lf 963870386017198226)) (node (lf 16577454263) (lf 9372026945722454507560) (lf 16577454263) (lf 16577454263)) (node (lf 65426780905495) (lf 1157559254720086038) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827109511223) (lf 747675606019375118) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 52228882915351) (lf 8043564121643404345360) (lf 9076897073632771997770) (lf 52228882915351)) (node (lf 12684992669) (lf 9371846809433940754486) (lf 12684992669) (lf 12684992669)) (node (lf 138003407855819) (lf 1062942981353209898) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732019261) (lf 891803990382395412) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 9597722763) (lf 3440925) (lf 9002920917566147346454) (lf 9597722763)) (node (lf 26941055131685) (lf 7822131141761518780444) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314784459) (lf 141303082745889) (lf 129207314784459) (lf 129207314784459)) (node (lf 16711753897) (lf 7748308125674411048968) (lf 16711753897) (lf 16711753897))) (node (node (lf 26939175854089) (lf 3539287) (lf 9076545771971115532324) (lf 26939175854089)) (node (lf 11879702673) (lf 8043564129339985739806) (lf 11879702673) (lf 11879702673)) (node (lf 5436448785) (lf 747686058359308302) (lf 5436448785) (lf 5436448785)) (node (lf 1144046262788374702) (lf 9003083039456151584776) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 972878685320454294) (lf 7379382255796850196496) (lf 9224471006431507546150) (lf 972878685320454294)) (node (lf 12416639145) (lf 9371873825534146887724) (lf 12416639145) (lf 12416639145)) (node (lf 135804116066455) (lf 1062938033081122842) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050661371822262) (lf 6272631653468280750094) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1318945) (lf 7600977371862391160848) (lf 1318945) (lf 1318945)) (node (lf 12819292335) (lf 8043708259921224646714) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 1157559257941311558) (lf 6241820701) (lf 6241820701)) (node (lf 9445872513900345131196) (lf 1107994367903711252) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1207006483456327693) (lf 3244331) (lf 6125057707475405668378) (lf 1207006483456327693)) (node (lf 130303739125901) (lf 9371720694350722990108) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947084) (lf 765700456466169864) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 6125057697579801018376) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7674638256168252833928) (lf 3285391) (lf 9224263839749136498724) (lf 7674638256168252833928)) (node (lf 16308953235) (lf 8855274911780210950174) (lf 16308953235) (lf 16308953235)) (node (lf 1522266157846528083) (lf 1125988427059118094) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16577896691) (lf 7305604284502109274124) (lf 16577896691) (lf 16577896691))) (node (node (lf 102815008776339) (lf 7526974222785304559632) (lf 9002956957358282653738) (lf 102815008776339)) (node (lf 11585104751533025091610) (lf 9297996778346138517550) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384969) (lf 1157536165915082788) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302812229816) (lf 9224119712466432475150) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 94569275629700) (lf 5829873772398985314328) (lf 94569275629700) (lf 94569275629700)) (node (lf 1548473) (lf 9372062984415078187066) (lf 1548473) (lf 1548473)) (node (lf 8523604059) (lf 1071972170840522834) (lf 8523604059) (lf 8523604059)) (node (lf 9445881521099734106334) (lf 1108019656671526932) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 319497) (lf 3514795) (lf 9076536757075279380502) (lf 319497)) (node (lf 11879653543) (lf 7895981166252251250712) (lf 11879653543) (lf 11879653543)) (node (lf 5839118407) (lf 9298239990318203011150) (lf 5839118407) (lf 5839118407)) (node (lf 761945) (lf 1126035157578367094) (lf 761945) (lf 761945))) (node (node (lf 7527046286980976582794) (lf 3440961) (lf 8707628899397204787226) (lf 7527046286980976582794)) (node (lf 97318524510375) (lf 9371783744745506291740) (lf 97318524510375) (lf 97318524510375)) (node (lf 61028197556239) (lf 1157509776025010188) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057627309) (lf 7453250292487068925960) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 87421443301523) (lf 3539321) (lf 7305676356389798494246) (lf 87421443301523)) (node (lf 65424633159703) (lf 9298239963929923944478) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771155) (lf 747686058896179222) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664576181) (lf 8781541968785162420236) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 85837127663781805736280084) (lf 6862963493724590800912) (lf 9224434995226674561094) (lf 85837127663781805736280084)) (node (lf 4094074909) (lf 9372062977818008420398) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608357357961242) (lf 1157554857747251238) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 138004481663163) (lf 747680004065902612) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 92919001325701) (lf 3408153) (lf 9002776802378071228438) (lf 92919001325701)) (node (lf 102816082665643) (lf 9371927857734559154200) (lf 102816082665643) (lf 102816082665643)) (node (lf 1712329) (lf 9372026973210245202010) (lf 1712329) (lf 1712329)) (node (lf 1777825) (lf 9002650693891923230728) (lf 1777825) (lf 1777825))) (node (node (lf 96217938911371) (lf 3457357) (lf 9076861018447473901594) (lf 96217938911371)) (node (lf 8781505959783715618958) (lf 6862945487022662680606) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532684431) (lf 1098966829160628236) (lf 131405532684431) (lf 131405532684431)) (node (lf 1648386740299874350) (lf 9002920909869565952008) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 13745439023113) (lf 3408255) (lf 9002920926362240368678) (lf 13745439023113)) (node (lf 105015642742935) (lf 8855220876281263800364) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748119) (lf 738678859909857306) (lf 119311441748119) (lf 119311441748119)) (node (lf 1684412239320891446) (lf 7305586271203111387150) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 86441664234464075638292494) (lf 6862999522521609830416) (lf 9003074072938827055186) (lf 86441664234464075638292494)) (node (lf 4228341807) (lf 9371900852629469298742) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029675210) (lf 1157559256062263338) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419772) (lf 1071947978161569812) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 10403045515) (lf 3408159) (lf 8781596017478249103382) (lf 10403045515)) (node (lf 59927477723179) (lf 9150296715071022415900) (lf 59927477723179) (lf 59927477723179)) (node (lf 129206509461643) (lf 1157502079175065608) (lf 129206509461643) (lf 129206509461643)) (node (lf 16644636840) (lf 9076473698983914684424) (lf 16644636840) (lf 16644636840))) (node (node (lf 82209907356971112272592904) (lf 3539291) (lf 7748398213060121411620) (lf 82209907356971112272592904)) (node (lf 16174686381) (lf 6862999530218191224862) (lf 16174686381) (lf 16174686381)) (node (lf 14027448525) (lf 1157533965415399438) (lf 14027448525) (lf 14027448525)) (node (lf 1974385) (lf 9224479997138087886856) (lf 1974385) (lf 1974385))) (node (node (lf 32437673631771) (lf 7895891089861657165840) (lf 8781541985277836836906) (lf 32437673631771)) (node (lf 12416622745) (lf 8855419034664868462636) (lf 12416622745) (lf 12416622745)) (node (lf 9076770979996205891734) (lf 1098966830100152346) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2039929) (lf 8707601871202370748430) (lf 2039929) (lf 2039929))) (node (node (lf 270353) (lf 8043708236831480463376) (lf 270353) (lf 270353)) (node (lf 17114325167) (lf 8043735281518988918842) (lf 17114325167) (lf 17114325167)) (node (lf 14832853205) (lf 1157562556476244038) (lf 14832853205) (lf 14832853205)) (node (lf 2089087) (lf 1098989367538040852) (lf 2089087) (lf 2089087)))) (node (node (node (lf 112709673787531) (lf 3375405) (lf 7748371185964799000602) (lf 112709673787531)) (node (lf 130304812884133) (lf 7600842270470639566876) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832738507) (lf 1157536164036034568) (lf 14832738507) (lf 14832738507)) (node (lf 7584194605) (lf 7748371176069194350600) (lf 7584194605) (lf 7584194605))) (node (node (lf 1269907) (lf 3408241) (lf 9002920925262728740900) (lf 1269907)) (node (lf 133053122248850) (lf 8043681222930297585694) (lf 133053122248850) (lf 133053122248850)) (node (lf 120410953392339) (lf 88521021014036) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846348531) (lf 7748371178268217606156) (lf 16846348531) (lf 16846348531))) (node (node (lf 120409073901723) (lf 8043483056850111528976) (lf 9003074050948594499626) (lf 120409073901723)) (node (lf 103916399583387) (lf 7896134300734210031662) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885013) (lf 1071946882073083940) (lf 16711885013) (lf 16711885013)) (node (lf 68727731871803) (lf 8707754993589701623822) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 3154452519) (lf 7379400274593406222360) (lf 3154452519) (lf 3154452519)) (node (lf 1515697) (lf 9371873843126332932172) (lf 1515697) (lf 1515697)) (node (lf 8523604047) (lf 1157560358258262098) (lf 8523604047) (lf 8523604047)) (node (lf 9445881518900173848766) (lf 6272586621870053474326) (lf 9445881518900173848766) (lf 9445881518900173848766)))))) (node (node (node (node (node (lf 1204357) (lf 1056881) (lf 9002704744784033169430) (lf 1204357)) (node (lf 12215189671) (lf 9371648634557661675544) (lf 12215189671) (lf 12215189671)) (node (lf 2105505) (lf 9372026965513663807564) (lf 2105505) (lf 2105505)) (node (lf 17114587355) (lf 1157560360003092588) (lf 17114587355) (lf 17114587355))) (node (node (lf 95117487743109) (lf 3522863) (lf 9224110711864247484442) (lf 95117487743109)) (node (lf 8707709976289488486540) (lf 8043600157037493141532) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15906513101) (lf 1071945231127920648) (lf 15906513101) (lf 15906513101)) (node (lf 7315497005) (lf 9224110701968642834440) (lf 7315497005) (lf 7315497005))) (node (node (lf 46732801155093) (lf 3539313) (lf 9002956954059747770404) (lf 46732801155093)) (node (lf 11363716799950966136868) (lf 8043708244528061857822) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1089990970954121427) (lf 141298653020180) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1990867) (lf 7453232280287582666764) (lf 1990867) (lf 1990867))) (node (node (lf 8043618172539944263818) (lf 6346391609265000529936) (lf 9002920943954426413126) (lf 8043618172539944263818)) (node (lf 138001528610987) (lf 9371873826633658515502) (lf 138001528610987) (lf 138001528610987)) (node (lf 1794139) (lf 1125990077601628196) (lf 1794139) (lf 1794139)) (node (lf 1702429936633724986) (lf 9002920913168100835342) (lf 1702429936633724986) (lf 1702429936633724986)))) (node (node (node (lf 319511) (lf 3260685) (lf 7748380190965030502422) (lf 319511)) (node (lf 11879653541) (lf 7600896311467144855576) (lf 11879653541) (lf 11879653541)) (node (lf 14362935495) (lf 9372081013107238862932) (lf 14362935495) (lf 14362935495)) (node (lf 1827037) (lf 7305541231908302716936) (lf 1827037) (lf 1827037))) (node (node (lf 3154255887) (lf 3211591) (lf 8781541976481743814682) (lf 3154255887)) (node (lf 96218744414351) (lf 8043708243428550230044) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405666967751) (lf 765700456734605324) (lf 131405666967751) (lf 131405666967751)) (node (lf 1135037413930401964) (lf 9224137723566407106568) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 118209782161559) (lf 3309947) (lf 9224137740059081523238) (lf 118209782161559)) (node (lf 12416639143) (lf 7600842277067709333544) (lf 12416639143) (lf 12416639143)) (node (lf 16443482325) (lf 909815645481811990) (lf 16443482325) (lf 16443482325)) (node (lf 1135043461982863572) (lf 9076707888363561631756) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 846764701413228684) (lf 7895981161854204739600) (lf 9224480031222948347974) (lf 846764701413228684)) (node (lf 12685107381) (lf 8043744285419708792884) (lf 12685107381) (lf 12685107381)) (node (lf 121510733373595) (lf 1107976778603741222) (lf 121510733373595) (lf 121510733373595)) (node (lf 9298289549712696230074) (lf 1062934181702746132) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 110512261177481) (lf 3162395) (lf 8781541974282720559126) (lf 110512261177481)) (node (lf 129205167022219) (lf 6420178592157042720796) (lf 129205167022219) (lf 129205167022219)) (node (lf 50033081294923) (lf 9372081028500401651824) (lf 50033081294923) (lf 50033081294923)) (node (lf 1982698) (lf 945830694041583624) (lf 1982698) (lf 1982698))) (node (node (lf 927828394321764490) (lf 3293523) (lf 6272640672762163413028) (lf 927828394321764490)) (node (lf 3288702993) (lf 7600833264370896437278) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125297806) (lf 88520215658510) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735727) (lf 9002956938666584981512) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 31337759285257) (lf 5756068777307456864272) (lf 9002956955159259398182) (lf 31337759285257)) (node (lf 8120639543) (lf 7527172396562072010796) (lf 8120639543) (lf 8120639543)) (node (lf 122609976631447) (lf 1157518573057687578) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204444672183) (lf 9076473702282449567758) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 122606218076303) (lf 7600896307069098344464) (lf 9224471030620763357266) (lf 122606218076303)) (node (lf 4228243487) (lf 9372026953419035902006) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956382669815962) (lf 1157536168196784198) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245789) (lf 909820588183601172) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 13624500363) (lf 3178789) (lf 9003074039953478221846) (lf 13624500363)) (node (lf 97318390292645) (lf 8043537106642709839900) (lf 97318390292645) (lf 97318390292645)) (node (lf 1053962173263995018) (lf 1157507576733286408) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 15906726059) (lf 7453178234893030866952) (lf 15906726059) (lf 15906726059))) (node (node (lf 97316511015053) (lf 3473761) (lf 9224137738959569895460) (lf 97316511015053)) (node (lf 12282405011) (lf 9297978755151535980574) (lf 12282405011) (lf 12282405011)) (node (lf 16174948557) (lf 1157554856136638478) (lf 16174948557) (lf 16174948557)) (node (lf 13577380161132323012656) (lf 6051207673089068548108) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1270064574955225115) (lf 6198808649475800924176) (lf 8707773023381373927466) (lf 1270064574955225115)) (node (lf 1531963) (lf 9297969756748374245422) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 747687708901818404) (lf 5973385289) (lf 5973385289)) (node (lf 13872528070710125068344) (lf 7305658328797149446158) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1351717) (lf 8043744265628499492880) (lf 1351717) (lf 1351717)) (node (lf 466993) (lf 8855419042361449857082) (lf 466993) (lf 466993)) (node (lf 16980353237) (lf 1157555959674814538) (lf 16980353237) (lf 16980353237)) (node (lf 69827243663423) (lf 1098993765584617492) (lf 69827243663423) (lf 69827243663423))))) (node (node (node (node (lf 11074084997) (lf 2105585) (lf 6272631657866327261206) (lf 11074084997)) (node (lf 10920724719606218145800) (lf 8043492068447412797464) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14295834757) (lf 8855401038958056620110) (lf 14295834757) (lf 14295834757)) (node (lf 14967038111) (lf 1157559260625666158) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293049477) (lf 3424567) (lf 7748380193164053757978) (lf 95118293049477)) (node (lf 25841409253391) (lf 7600896313666168111132) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629901) (lf 1157562552315494408) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057873101) (lf 7748380183268449107976) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1237015) (lf 3309943) (lf 9224434976534976888868) (lf 1237015)) (node (lf 16443187381) (lf 8043735266125826129950) (lf 16443187381) (lf 16443187381)) (node (lf 1089990970954113170) (lf 141303082745876) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 68727597867061) (lf 9076545758776975998988) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15944730714125) (lf 8043492064049366286352) (lf 8781596043866528170054) (lf 15944730714125)) (node (lf 16845856923) (lf 9150566940944269787182) (lf 16845856923) (lf 16845856923)) (node (lf 52232909905947) (lf 891803996489564198) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105067163867) (lf 8781713106670514438158) (lf 139105067163867) (lf 139105067163867)))) (node (node (node (lf 1677860873) (lf 3440913) (lf 9076545764274534137878) (lf 1677860873)) (node (lf 12416524425) (lf 7896134288639582126104) (lf 12416524425) (lf 12416524425)) (node (lf 14027399367) (lf 9371927891819419615318) (lf 14027399367) (lf 14027399367)) (node (lf 1826977) (lf 6124958618387998687240) (lf 1826977) (lf 1826977))) (node (node (lf 3154370575) (lf 3162443) (lf 7748542322750639390746) (lf 3154370575)) (node (lf 105015105872015) (lf 8855419025868775440412) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405532717255) (lf 909815644810723340) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826572574767) (lf 8781541966586139164680) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118209782210711) (lf 3416479) (lf 8781541983078813581350) (lf 118209782210711)) (node (lf 135802102669479) (lf 8043618178033072422952) (lf 135802102669479) (lf 135802102669479)) (node (lf 47834326425623) (lf 1157554856673509398) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135043461982617780) (lf 8781713105571002810380) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1302559) (lf 7379481334988652527632) (lf 8781713139655863271498) (lf 1302559)) (node (lf 12685058221) (lf 9372080995515052818484) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066907) (lf 891806195512819754) (lf 122610245066907) (lf 122610245066907)) (node (lf 68727732084829) (lf 1071946878649925652) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 900812294115631236) (lf 3326235) (lf 7748542320551616135190) (lf 900812294115631236)) (node (lf 1053944578930204810) (lf 7379409283991684235292) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 120410416455883) (lf 10805583892) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712081609) (lf 6272568599774962565128) (lf 16712081609) (lf 16712081609))) (node (node (lf 1187857) (lf 3539285) (lf 8707610890496253411364) (lf 1187857)) (node (lf 7583703057) (lf 9371720695450234617886) (lf 7583703057) (lf 7583703057)) (node (lf 7583965263) (lf 725164211931660302) (lf 7583965263) (lf 7583965263)) (node (lf 131407411798191) (lf 9003074032256896827400) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 119307280507017) (lf 6420151563962208682000) (lf 9224434977634488516646) (lf 119307280507017)) (node (lf 8120639529) (lf 8855355984270085161004) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068487) (lf 1157536165243994138) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805995245751) (lf 7305604285601620901902) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8191210140627843104918) (lf 9371783738148436525072) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325103) (lf 8043699252721969889338) (lf 12819325103) (lf 12819325103)) (node (lf 6241869853) (lf 1157554859894734918) (lf 6241869853) (lf 6241869853)) (node (lf 139104664527037) (lf 1062958370958917652) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 42333143965709) (lf 3506473) (lf 9076897045045469675542) (lf 42333143965709)) (node (lf 130303739125925) (lf 8043555121041219354652) (lf 130303739125925) (lf 130303739125925)) (node (lf 59929625469003) (lf 1157515273314795528) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250187) (lf 9002704737087451774984) (lf 16846250187) (lf 16846250187))) (node (node (lf 7674566190327676371080) (lf 3178861) (lf 8781541981979301953572) (lf 7674566190327676371080)) (node (lf 16308936851) (lf 7822257243650597011486) (lf 16308936851) (lf 16308936851)) (node (lf 16174948497) (lf 1157559254183215118) (lf 16174948497) (lf 16174948497)) (node (lf 16175177937) (lf 6051225687487578062860) (lf 16175177937) (lf 16175177937))) (node (node (lf 102814874558611) (lf 6715317483540607893520) (lf 9224281857446180896810) (lf 102814874558611)) (node (lf 67624193450011) (lf 7600896323561772761134) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973286937) (lf 891802896977936420) (lf 5973286937) (lf 5973286937)) (node (lf 16712114393) (lf 8781397854696597929998) (lf 16712114393) (lf 16712114393))) (node (node (lf 99517145063557) (lf 9371927853336512643088) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564849) (lf 9298239979323086733370) (lf 1564849) (lf 1564849)) (node (lf 16980353181) (lf 1157560357721391178) (lf 16980353181) (lf 16980353181)) (node (lf 115457138711704186097745982) (lf 1108015258624950292) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1351813) (lf 3416479) (lf 8707601875600417259542) (lf 1351813)) (node (lf 92919941079177) (lf 7379472332187444281368) (lf 92919941079177) (lf 92919941079177)) (node (lf 14228717700) (lf 9298140911126400680014) (lf 14228717700) (lf 14228717700)) (node (lf 778333) (lf 1108019659557224564) (lf 778333) (lf 778333))) (node (node (lf 6346382602072256233604) (lf 3350935) (lf 9076545766473557393434) (lf 6346382602072256233604)) (node (lf 61026049777679) (lf 8855274910680699322396) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232104534087) (lf 725162012774154252) (lf 52232104534087) (lf 52232104534087)) (node (lf 130307900154029) (lf 9076545756577952743432) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3691192343) (lf 3449251) (lf 9076897052742051069988) (lf 3691192343)) (node (lf 134702591025317) (lf 9150566932148176764958) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632852) (lf 725164212468531222) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566517) (lf 7453376395475658784780) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129237069837) (lf 6420223621556246741008) (lf 8781713137456840015942) (lf 51129237069837)) (node (lf 4094124077) (lf 9298239972726016966702) (lf 4094124077) (lf 4094124077)) (node (lf 50033349713947) (lf 945847192018108454) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578791611) (lf 9003083042754686468110) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 84122371432581) (lf 3178773) (lf 7748398205363540017174) (lf 84122371432581)) (node (lf 163830319906859) (lf 8043744270026546003992) (lf 163830319906859) (lf 163830319906859)) (node (lf 14027399367) (lf 9372062999808240975958) (lf 14027399367) (lf 14027399367)) (node (lf 1810593) (lf 7748272096877392019464) (lf 1810593) (lf 1810593))) (node (node (lf 96216999387275) (lf 3293515) (lf 9002956948562189631514) (lf 96216999387275)) (node (lf 8781505959783715651750) (lf 9372026939125384740892) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405532717199) (lf 1157554856002420748) (lf 131405532717199) (lf 131405532717199)) (node (lf 1648386740367253550) (lf 7748542312855034740744) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 963870386419859607) (lf 3539325) (lf 7748542329347709157414) (lf 963870386419859607)) (node (lf 12282290327) (lf 9372080988917983051816) (lf 12282290327) (lf 12282290327)) (node (lf 103367511432038939215151126) (lf 1107974029086474262) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440148023) (lf 891790796242714638) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 34636696870927) (lf 8855220860888101011472) (lf 9224471026222716846154) (lf 34636696870927)) (node (lf 16980091053) (lf 9371864823832450269238) (lf 16980091053) (lf 16980091053)) (node (lf 120410684874907) (lf 1157554858015686698) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366109) (lf 909818389160312852) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 10403029131) (lf 3473693) (lf 9076707893861119770646) (lf 10403029131)) (node (lf 33538124898341) (lf 7895918118056491204636) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410282221707) (lf 134151224172660) (lf 120410282221707) (lf 120410282221707)) (node (lf 16644964552) (lf 8707538817509052563464) (lf 16644964552) (lf 16644964552))) (node (node (lf 26939175837705) (lf 3359067) (lf 9224119724561060380708) (lf 26939175837705)) (node (lf 16174686383) (lf 8855220868584682405918) (lf 16174686383) (lf 16174686383)) (node (lf 7583965257) (lf 1157516373229092878) (lf 7583965257) (lf 7583965257)) (node (lf 1080995317913600174) (lf 9224443968341068857352) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 7969822190145161576584) (lf 7526956208386795044880) (lf 7453376411968333201450) (lf 7969822190145161576584)) (node (lf 12416639129) (lf 8043744281021662281772) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571270) (lf 1157554856941944858) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1117028513516011702) (lf 7305649321597894688782) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 270367) (lf 8043699229632225706000) (lf 270367) (lf 270367)) (node (lf 12819292319) (lf 8855364999165921312826) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 1107994370789785670) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345000124) (lf 1126008766681628692) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1207006484530069517) (lf 3260715) (lf 6272631660065350516762) (lf 1207006484530069517)) (node (lf 97318390243469) (lf 6715398554930970476572) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124504285802504204) (lf 891801246032773128) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1941613) (lf 6272631650169745866760) (lf 1941613) (lf 1941613))) (node (node (lf 10403111059) (lf 3309935) (lf 7748542328248197529636) (lf 10403111059)) (node (lf 16308986003) (lf 9150422816960100646942) (lf 16308986003) (lf 16308986003)) (node (lf 185823237144659) (lf 1157562552718147598) (lf 185823237144659) (lf 185823237144659)) (node (lf 16846332147) (lf 8707556834106585333772) (lf 16846332147) (lf 16846332147))) (node (node (lf 120407194820755) (lf 7600761199080276983824) (lf 9076743933653255077930) (lf 120407194820755)) (node (lf 12685107371) (lf 9371783754641110941742) (lf 12685107371) (lf 12685107371)) (node (lf 16711885015) (lf 945846092506480676) (lf 16711885015) (lf 16711885015)) (node (lf 2056315) (lf 7748398200965493506062) (lf 2056315) (lf 2056315))) (node (node (lf 98967322140804) (lf 6346382606463792283672) (lf 98967322140804) (lf 98967322140804)) (node (lf 1548465) (lf 9372080998813587701818) (lf 1548465) (lf 1548465)) (node (lf 6376087583) (lf 1157555960211685458) (lf 6376087583) (lf 6376087583)) (node (lf 9445881521099734106302) (lf 1126034055449444372) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 581641) (lf 3547567) (lf 9224110709665224228886) (lf 581641)) (node (lf 101716168335497) (lf 8043555118842196099096) (lf 101716168335497) (lf 101716168335497)) (node (lf 1468220762757857351) (lf 9372026966613175435342) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 761937) (lf 1157562559697469558) (lf 761937) (lf 761937))) (node (node (lf 7527046286980775231620) (lf 3473729) (lf 9002776804577094483994) (lf 7527046286980775231620)) (node (lf 97318524510351) (lf 7527172387765978988572) (lf 97318524510351) (lf 97318524510351)) (node (lf 61028197523471) (lf 738678858970333196) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127393965) (lf 7748398197666958622728) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 100615582834835) (lf 3187075) (lf 7453250308979743342630) (lf 100615582834835)) (node (lf 11437260579666835849238) (lf 9372026940224896368670) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14832804051) (lf 1157516373765963798) (lf 14832804051) (lf 14832804051)) (node (lf 139104933028053) (lf 9002902897670079692812) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 85837127663781805736280076) (lf 7379472327789397770256) (lf 9003083073541012045894) (lf 85837127663781805736280076)) (node (lf 8389107765) (lf 9372080992216517935150) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608357357895706) (lf 1071947981584711718) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9372081034555501134042) (lf 891795194289242132) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 110511187370117) (lf 3424537) (lf 9076563778673043652630) (lf 110511187370117)) (node (lf 96218878664843) (lf 9372026936926361485336) (lf 96218878664843) (lf 96218878664843)) (node (lf 14027399305) (lf 9298276025712291807322) (lf 14027399305) (lf 14027399305)) (node (lf 2105553) (lf 9076437670186895654920) (lf 2105553) (lf 2105553))) (node (node (lf 113810124955787) (lf 3490125) (lf 9224434971037418749978) (lf 113810124955787)) (node (lf 8781505959233624260750) (lf 8043537107742221467678) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131406606491791) (lf 1157559254048997388) (lf 131406606491791) (lf 131406606491791)) (node (lf 140203907735787) (lf 9076707886164538376200) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 31337759301653) (lf 3441023) (lf 9076707902657212792870) (lf 31337759301653)) (node (lf 135802505322663) (lf 9371729710346070769708) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441649815) (lf 1157515274522755098) (lf 119311441649815) (lf 119311441649815)) (node (lf 1684415537855774774) (lf 7453160223793056235534) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 86441664369572614550798358) (lf 7822230214356251344912) (lf 9076861049233799479378) (lf 86441664369572614550798358)) (node (lf 4228341791) (lf 8043744286519220420662) (lf 4228341791) (lf 4228341791)) (node (lf 8191345281055680184474) (lf 1157560355573907498) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 1098969576328445972) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11476787339) (lf 3440927) (lf 9002956946363166375958) (lf 11476787339)) (node (lf 59926403964941) (lf 9297870667660967264284) (lf 59926403964941) (lf 59926403964941)) (node (lf 129207314768011) (lf 725157614459142152) (lf 129207314768011) (lf 129207314768011)) (node (lf 136355549610152) (lf 9224047651573859532808) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 82209907429036952849072140) (lf 3318163) (lf 8707628904894762926116) (lf 82209907429036952849072140)) (node (lf 11879653521) (lf 8043591150937750011934) (lf 11879653521) (lf 11879653521)) (node (lf 14027448521) (lf 909815644944941070) (lf 14027448521) (lf 14027448521)) (node (lf 62129856946257) (lf 6051171644292049518604) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 50029859676187) (lf 8043465042451602014224) (lf 9002902914162754109482) (lf 50029859676187)) (node (lf 16711622837) (lf 9298140892434703007788) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061472918) (lf 1157559254988521498) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440393817) (lf 8781388847497343172622) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1319071) (lf 9298086833846011674640) (lf 1319071) (lf 1319071)) (node (lf 17114325151) (lf 8043744288718243676218) (lf 17114325151) (lf 17114325151)) (node (lf 14832853197) (lf 945866983227408458) (lf 14832853197) (lf 14832853197)) (node (lf 69827243729007) (lf 1107996566926999572) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 95118293049483) (lf 3391789) (lf 8707601877799440515098) (lf 95118293049483)) (node (lf 130303739076749) (lf 8043564128240474112028) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906480331) (lf 945844441561317384) (lf 15906480331) (lf 15906480331)) (node (lf 68727060930637) (lf 8707601867903835865096) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14161240211) (lf 3441009) (lf 9076707901557701165092) (lf 14161240211)) (node (lf 133053390684306) (lf 7600977379558972555294) (lf 133053390684306) (lf 133053390684306)) (node (lf 118211795902611) (lf 141297579147284) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880275) (lf 8781388846397831544844) (lf 16577880275) (lf 16577880275))) (node (node (lf 120409073868939) (lf 8855139796094808195088) (lf 9076861027243566923818) (lf 120409073868939)) (node (lf 138001394393243) (lf 8043708253324154880046) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564368537) (lf 1157555957124677668) (lf 14564368537) (lf 14564368537)) (node (lf 69827243499579) (lf 8781541969884674048014) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1324087980348211239) (lf 7526974227183351070744) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1515681) (lf 9371900864724097204300) (lf 1515681) (lf 1515681)) (node (lf 6375989279) (lf 1157562557281550418) (lf 6375989279) (lf 6375989279)) (node (lf 2105473) (lf 7305604289999667413014) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 1204363) (lf 2105599) (lf 9076491721079005593622) (lf 1204363)) (node (lf 12215238823) (lf 6346391613663047041048) (lf 12215238823) (lf 12215238823)) (node (lf 9445588753034933305504) (lf 9372062994310682837068) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070879) (lf 1126029660020228204) (lf 14967070879) (lf 14967070879))) (node (node (lf 112709673787525) (lf 3391797) (lf 6272640667264605274138) (lf 112709673787525)) (node (lf 8707709974640019669132) (lf 9371765730346996776988) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432077) (lf 1157559253780561928) (lf 14027432077) (lf 14027432077)) (node (lf 68726792233005) (lf 6272640657369000624136) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46732801187861) (lf 3211639) (lf 9076743930354720194596) (lf 46732801187861)) (node (lf 11363716799950966136852) (lf 8855364983772758523934) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 981902380739747986) (lf 108862456250388) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2007157) (lf 7748380185467472363532) (lf 2007157) (lf 2007157))) (node (node (lf 8043618171440365453450) (lf 6862900443329807499280) (lf 9076707920249398837318) (lf 8043618171440365453450)) (node (lf 138001528610971) (lf 8043744282121173909550) (lf 138001528610971) (lf 138001528610971)) (node (lf 51133398278219) (lf 1157562554194542628) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204713140467) (lf 8707809036785230168078) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 581655) (lf 3293453) (lf 8707610882799672016918) (lf 581655)) (node (lf 101716168319113) (lf 8043618169236979400728) (lf 101716168319113) (lf 101716168319113)) (node (lf 14362984647) (lf 8855419057754612645974) (lf 14362984647) (lf 14362984647)) (node (lf 1827033) (lf 7748263089678137262088) (lf 1827033) (lf 1827033))) (node (node (lf 25840603766799) (lf 3293511) (lf 9002902905366661087258) (lf 25840603766799)) (node (lf 131403384971431) (lf 9371873816738053865500) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912858267791) (lf 1157518572118163468) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135039063399170220) (lf 7453376393276635529224) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 100615985488019) (lf 3342715) (lf 7453376409769309945894) (lf 100615985488019)) (node (lf 12416639127) (lf 8855220874082240544808) (lf 12416639127) (lf 12416639127)) (node (lf 1098999269854716114) (lf 945844442500841494) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1135043461982863540) (lf 8707809035685718540300) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 990895282853224602) (lf 8043555114444149587984) (lf 8707809069770579001418) (lf 990895282853224602)) (node (lf 12685107373) (lf 9371909858729212428340) (lf 12685107373) (lf 12685107373)) (node (lf 138003542139035) (lf 1157560355305472038) (lf 138003542139035) (lf 138003542139035)) (node (lf 9372076526007534436538) (lf 747687700647411732) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 110512261243017) (lf 3244315) (lf 9002902903167637831702) (lf 110512261243017)) (node (lf 837765199746654346) (lf 6641539521041959993372) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 181424653697099) (lf 9372081032898448162936) (lf 181424653697099) (lf 181424653697099)) (node (lf 958573) (lf 5682272789415183171592) (lf 958573) (lf 958573))) (node (node (lf 927837190414786698) (lf 3342675) (lf 7305658340891777351716) (lf 927837190414786698)) (node (lf 7583703085) (lf 8043555122140730982430) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125265038) (lf 141296773791758) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507191861423) (lf 9076743914961557405704) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 84628054252200188107210772) (lf 5829855753602429288464) (lf 9076743931454231822374) (lf 84628054252200188107210772)) (node (lf 3825639449) (lf 8043681230626878980140) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164807) (lf 891801247240732698) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775308983) (lf 9224047654872394416142) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 122606218043535) (lf 7822257235954015617040) (lf 9003083094431732973676) (lf 122606218043535)) (node (lf 8523341871) (lf 9372062982216054931510) (lf 8523341871) (lf 8523341871)) (node (lf 6241869909) (lf 945864784204152902) (lf 6241869909) (lf 6241869909)) (node (lf 139105067245757) (lf 945849385739436052) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 7453250302387237781643) (lf 3211559) (lf 9076861016248450646038) (lf 7453250302387237781643)) (node (lf 130304007577771) (lf 6420241642551826022428) (lf 130304007577771) (lf 130304007577771)) (node (lf 1053962173398212746) (lf 725164211529007112) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16846282987) (lf 7748326140072920563720) (lf 16846282987) (lf 16846282987))) (node (node (lf 114908697059465) (lf 3490145) (lf 7453376408669798318116) (lf 114908697059465)) (node (lf 16308953269) (lf 7379535385880762466334) (lf 16308953269) (lf 16308953269)) (node (lf 14027432081) (lf 1071945231530573838) (lf 14027432081) (lf 14027432081)) (node (lf 13577380161132188794928) (lf 6124994649384040972300) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1270064576834273307) (lf 6346382602065745772560) (lf 8781559999676346351658) (lf 1270064576834273307)) (node (lf 67624059232299) (lf 7600878309163263246382) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120901717) (lf 1157516374705487908) (lf 8120901717) (lf 8120901717)) (node (lf 16712130805) (lf 7453232281387094294542) (lf 16712130805) (lf 16712130805))) (node (node (lf 1315079681447624741) (lf 9371909838938003128336) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 96718788214909369626001440) (lf 9150566947541339553850) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832803997) (lf 1098989370558283850) (lf 14832803997) (lf 14832803997)) (node (lf 69826975227999) (lf 1108000964973576212) (lf 69826975227999) (lf 69826975227999))))) (node (node (node (node (lf 1122437) (lf 3219847) (lf 7305649325995941199894) (lf 1122437)) (node (lf 10920724719606218129416) (lf 8855148807692109463576) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14295867525) (lf 9150548944137946316878) (lf 14295867525) (lf 14295867525)) (node (lf 17114587343) (lf 1157560360137310318) (lf 17114587343) (lf 17114587343))) (node (node (lf 112710479093893) (lf 3359035) (lf 8707610884998695272474) (lf 112710479093893)) (node (lf 61026049810471) (lf 7822257242551085383708) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854109071898132620) (lf 725157614727577612) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057873069) (lf 8707610875103090622472) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2080579607) (lf 3375481) (lf 9003083054849314373668) (lf 2080579607)) (node (lf 12685058213) (lf 8043744273325080887326) (lf 12685058213) (lf 12685058213)) (node (lf 1744981) (lf 141303216979988) (lf 1744981) (lf 1744981)) (node (lf 8121131061) (lf 9224119711366920847372) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537051025429) (lf 9297870661063897497616) (lf 9002956972751445442630) (lf 33537051025429)) (node (lf 9224227824150619963546) (lf 9298140893534214635566) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909840411) (lf 1157533967026012198) (lf 52232909840411) (lf 52232909840411)) (node (lf 139105067163835) (lf 9003074035555431710734) (lf 139105067163835) (lf 139105067163835)))) (node (node (node (lf 22541666230281) (lf 3457297) (lf 9224119716864478986262) (lf 22541666230281)) (node (lf 6789194545579406164104) (lf 9298086838244058185752) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14564270279) (lf 9298239994716249522262) (lf 14564270279) (lf 14564270279)) (node (lf 1810649) (lf 6272532570977943535624) (lf 1810649) (lf 1810649))) (node (node (lf 5301854223) (lf 3195211) (lf 8707773014585280905242) (lf 5301854223)) (node (lf 131404458746023) (lf 9150566931048665137180) (lf 131404458746023) (lf 131404458746023)) (node (lf 113813078204559) (lf 945844441829752844) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856700463) (lf 9002902895471056437256) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 819742003801809042) (lf 3441021) (lf 9002902911963730853926) (lf 819742003801809042)) (node (lf 12819292327) (lf 9371864816135868874792) (lf 12819292327) (lf 12819292327)) (node (lf 65426781003799) (lf 1071945232067444758) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023543) (lf 9076861010750892507148) (lf 2023543) (lf 2023543))) (node (node (lf 17044242358287) (lf 7527055287578597376016) (lf 9076861044835752968266) (lf 17044242358287)) (node (lf 12685058205) (lf 8043618185729653817398) (lf 12685058205) (lf 12685058205)) (node (lf 122610245001371) (lf 1157533967294447658) (lf 122610245001371) (lf 122610245001371)) (node (lf 68727732084797) (lf 1107975676205760532) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 900812294652502148) (lf 3375389) (lf 8707773012386257649686) (lf 900812294652502148)) (node (lf 1053944579064422538) (lf 7526983236581629083676) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 129206509478091) (lf 88521021857818) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712081577) (lf 7305586267904576503816) (lf 16712081577) (lf 16712081577))) (node (node (lf 9346855575561) (lf 3359063) (lf 8781397866791225835556) (lf 9346855575561)) (node (lf 11879702701) (lf 6862972508620426952734) (lf 11879702701) (lf 11879702701)) (node (lf 5436465169) (lf 1157509776159227918) (lf 5436465169) (lf 5436465169)) (node (lf 140203773255855) (lf 9076861008551869251592) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 828750302635278472) (lf 6641512492847125954576) (lf 9003083055948826001446) (lf 828750302635278472)) (node (lf 8120639513) (lf 9371864818334892130348) (lf 8120639513) (lf 8120639513)) (node (lf 122609976533143) (lf 945844442769276954) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310192311) (lf 9002704740385986658318) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8191210140627843104910) (lf 7527172381168909221904) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 9371864826031473524794) (lf 12819325087) (lf 12819325087)) (node (lf 6241820749) (lf 1071965573770756166) (lf 6241820749) (lf 6241820749)) (node (lf 139104664395965) (lf 1071965570347876372) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 42334217707533) (lf 3162411) (lf 9224470997635414523926) (lf 42334217707533)) (node (lf 103915460059277) (lf 8855211860285916020764) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928551710733) (lf 747686057956655112) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250155) (lf 9076491713382424199176) (lf 16846250155) (lf 16846250155))) (node (node (lf 7674638256168252850316) (lf 3211631) (lf 9002902910864219226148) (lf 7674638256168252850316)) (node (lf 12550856851) (lf 7896044219945569435678) (lf 12550856851) (lf 12550856851)) (node (lf 1728595) (lf 1107974028549603342) (lf 1728595) (lf 1728595)) (node (lf 16174948529) (lf 6125012663782550487052) (lf 16174948529) (lf 16174948529))) (node (node (lf 120407060603027) (lf 6862891436130552741904) (lf 8707809052178392956970) (lf 120407060603027)) (node (lf 67623924883483) (lf 8043618181331607306286) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901657) (lf 1157533966891794468) (lf 8120901657) (lf 8120901657)) (node (lf 16712114361) (lf 9002758783581515202574) (lf 16712114361) (lf 16712114361))) (node (node (lf 99517413499013) (lf 9372026932528314974224) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564833) (lf 9372026955618059157562) (lf 1564833) (lf 1564833)) (node (lf 6376087639) (lf 1157562556744679498) (lf 6376087639) (lf 6376087639)) (node (lf 115457138711701987074490430) (lf 1126029657402867732) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 122889) (lf 3449251) (lf 8781388851895389683734) (lf 122889)) (node (lf 11342766245) (lf 7527046284777389129752) (lf 11342766245) (lf 11342766245)) (node (lf 14228750468) (lf 9371927887421373104206) (lf 14228750468) (lf 14228750468)) (node (lf 778329) (lf 1157560360539963508) (lf 778329) (lf 778329))) (node (node (lf 7526974222789667537028) (lf 3375425) (lf 9224119719063502241818) (lf 7526974222789667537028)) (node (lf 91277957943850287122137102) (lf 9150422815860589019164) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197556295) (lf 1157507577001721868) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091597) (lf 9224119709167897591816) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47832447000599) (lf 3473785) (lf 9224471005331995918372) (lf 47832447000599)) (node (lf 1098981675520925860) (lf 9298140884738121613342) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12544308438262711230484) (lf 738678859641421846) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 68727329169461) (lf 7748524300655548481548) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 51131384569883) (lf 8043537100045640073232) (lf 9003074066341757288518) (lf 51131384569883)) (node (lf 4094124061) (lf 9372026949020989390894) (lf 4094124061) (lf 4094124061)) (node (lf 67626072694811) (lf 1157540564095877158) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578660539) (lf 9076897040647423164430) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 92918464454789) (lf 3227925) (lf 8707628897198181531670) (lf 92918464454789)) (node (lf 163831125213227) (lf 9371909843336049639448) (lf 163831125213227) (lf 163831125213227)) (node (lf 14564270279) (lf 9372081014206750490710) (lf 14564270279) (lf 14564270279)) (node (lf 1777873) (lf 8707502788712033533960) (lf 1777873) (lf 1777873))) (node (node (lf 113809185431691) (lf 3342667) (lf 9076743924857162055706) (lf 113809185431691)) (node (lf 8781442908838841073806) (lf 9372080982320913285148) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131406606491847) (lf 1071945231396356108) (lf 131406606491847) (lf 131406606491847)) (node (lf 1648379043718479918) (lf 8707773004689676255240) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 963870386419851410) (lf 3359103) (lf 8707773021182350671910) (lf 963870386419851410)) (node (lf 16577388711) (lf 7527055302971760164908) (lf 16577388711) (lf 16577388711)) (node (lf 119311441748167) (lf 1157560354231730198) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826975031351) (lf 6051207674188580175886) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 52228882915343) (lf 9297942718657935556624) (lf 9224480033421971603530) (lf 52228882915343)) (node (lf 16980091037) (lf 7896134305132256542774) (lf 16980091037) (lf 16980091037)) (node (lf 138003407855771) (lf 1157555957527330858) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329366077) (lf 945847186716147732) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11476770955) (lf 3490077) (lf 9224281846451064619030) (lf 11476770955)) (node (lf 24741897609229) (lf 8043492070646436053020) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314800843) (lf 137449759055994) (lf 129207314800843) (lf 129207314800843)) (node (lf 16644964520) (lf 8781325793804024987656) (lf 16644964520) (lf 16644964520))) (node (node (lf 44531361882121) (lf 3391835) (lf 7305676355290286866468) (lf 44531361882121)) (node (lf 11879686313) (lf 9297942726354516951070) (lf 11879686313) (lf 11879686313)) (node (lf 5436416017) (lf 765700456868823054) (lf 5436416017) (lf 5436416017)) (node (lf 1144046262788145326) (lf 9076897037348888281096) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 972878685320454280) (lf 7600743184681767469072) (lf 7748524317148222898218) (lf 972878685320454280)) (node (lf 16711622839) (lf 8855401020266358947884) (lf 16711622839) (lf 16711622839)) (node (lf 8191327264458147414166) (lf 1071945232335880218) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144050661371592886) (lf 7453223274187839537166) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 270365) (lf 9298077826646756917264) (lf 270365) (lf 270365)) (node (lf 17114325175) (lf 9298086856935755857978) (lf 17114325175) (lf 17114325175)) (node (lf 6241755165) (lf 1157560357452955718) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513899808129212) (lf 945866977925742612) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1207006484530167821) (lf 3309867) (lf 7305649328194964455450) (lf 1207006484530167821)) (node (lf 130304007577765) (lf 6862972507520915324956) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027432139) (lf 1157533965012746248) (lf 14027432139) (lf 14027432139)) (node (lf 8389533805) (lf 7305649318299359805448) (lf 8389533805) (lf 8389533805))) (node (node (lf 1237139) (lf 3342703) (lf 8707773020082839044132) (lf 1237139)) (node (lf 102266796671122) (lf 9297996769550045495326) (lf 102266796671122) (lf 102266796671122)) (node (lf 185823505580115) (lf 88520752545812) (lf 185823505580115) (lf 185823505580115)) (node (lf 16443662547) (lf 6125057699778824273932) (lf 16443662547) (lf 16443662547))) (node (node (lf 102815008776331) (lf 7822122127965194256400) (lf 9224317886243199926314) (lf 102815008776331)) (node (lf 12685107355) (lf 9298077843139431333934) (lf 12685107355) (lf 12685107355)) (node (lf 14564384921) (lf 1157540563961659428) (lf 14564384921) (lf 14564384921)) (node (lf 69827377979483) (lf 7453376396575170412558) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 98967590576260) (lf 6641530511643681980440) (lf 98967590576260) (lf 98967590576260)) (node (lf 1548449) (lf 9372026963314640552008) (lf 1548449) (lf 1548449)) (node (lf 8523604055) (lf 1098993768604794962) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099733975230) (lf 6051225692985136201750) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 188431) (lf 3383707) (lf 6272640665065582018582) (lf 188431)) (node (lf 12416524455) (lf 9371720692151699734552) (lf 12416524455) (lf 12416524455)) (node (lf 118211393167559) (lf 9372062995410194464846) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056857) (lf 5239505895649074839560) (lf 1056857) (lf 1056857))) (node (node (lf 7527046286980976582788) (lf 3506497) (lf 7453376403172240179226) (lf 7527046286980976582788)) (node (lf 97318524477583) (lf 8043681221830785957916) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300615) (lf 1157515273583230988) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135039063399416012) (lf 8781415865796572561416) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 118207768879251) (lf 3219847) (lf 7748398214159633039398) (lf 118207768879251)) (node (lf 11437512784544570728486) (lf 9298275992726942973982) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 134705007206611) (lf 765700457405693974) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028021) (lf 9076689873965052117004) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 85837127663781805736230924) (lf 7527046280379342618640) (lf 9224444002425929318470) (lf 85837127663781805736230924)) (node (lf 4094009373) (lf 9371765743541136310324) (lf 4094009373) (lf 4094009373)) (node (lf 121510733439179) (lf 1157555957258895398) (lf 121510733439179) (lf 121510733439179)) (node (lf 9372081034555501134010) (lf 909809593067159572) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 110512261111941) (lf 3473689) (lf 7453376400973216923670) (lf 110512261111941)) (node (lf 129205167038635) (lf 9372080980121890029592) (lf 129205167038635) (lf 129205167038635)) (node (lf 1777865) (lf 9372063002007264231514) (lf 1777865) (lf 1777865)) (node (lf 1712289) (lf 9224011622776840503304) (lf 1712289) (lf 1712289))) (node (node (lf 113811198697611) (lf 3195219) (lf 9003083049351756234778) (lf 113811198697611)) (node (lf 3288719405) (lf 6420241643651337650206) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125297862) (lf 1107974028415385612) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192090831) (lf 9224281838754483224584) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 48929945346069) (lf 3473791) (lf 9224281855247157641254) (lf 48929945346069)) (node (lf 135801968320663) (lf 9371765739143089799212) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 747686059164614682) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204444672243) (lf 8707538820807587446798) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 86441664369572614550798350) (lf 8043591143241168617488) (lf 9224435001823744327762) (lf 86441664369572614550798350)) (node (lf 8523341883) (lf 9371909859828724056118) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029675162) (lf 1125993376136511530) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 1107976775717404692) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13624270987) (lf 3473695) (lf 9076743922658138800150) (lf 13624270987)) (node (lf 59926403915789) (lf 9371657643955939688476) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053962173398221003) (lf 88519813005320) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16040960235) (lf 6051225685288554807304) (lf 16040960235) (lf 16040960235))) (node (node (lf 82209907429036952849072136) (lf 3375457) (lf 8781415881189735350308) (lf 82209907429036952849072136)) (node (lf 16174686377) (lf 8855247890182446678046) (lf 16174686377) (lf 16174686377)) (node (lf 16174948559) (lf 1157536164438687758) (lf 16174948559) (lf 16174948559)) (node (lf 62129856946225) (lf 7305550241306580729868) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 50031738724379) (lf 9297843639466133225488) (lf 9076689890457726533674) (lf 50031738724379)) (node (lf 12416524441) (lf 9371927868729675431980) (lf 12416524441) (lf 12416524441)) (node (lf 9076798001593970114710) (lf 1107974029354909722) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393785) (lf 9002749776382260445198) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1319069) (lf 9371873810140984098832) (lf 1319069) (lf 1319069)) (node (lf 516153) (lf 9150548933142830039098) (lf 516153) (lf 516153)) (node (lf 16980353243) (lf 1157540566511796298) (lf 16980353243) (lf 16980353243)) (node (lf 69827243728991) (lf 1126010965704917012) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 112710479093899) (lf 3457325) (lf 8781388854094412939290) (lf 112710479093899)) (node (lf 6936768500368374268044) (lf 6862999529118679597084) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980237) (lf 1157540562082611208) (lf 13758980237) (lf 13758980237)) (node (lf 68727060930605) (lf 8781388844198808289288) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1728659) (lf 3457393) (lf 9224281854147646013476) (lf 1728659)) (node (lf 133053390700690) (lf 8043699237328807100446) (lf 133053390700690) (lf 133053390700690)) (node (lf 133605361361107) (lf 91270269943828) (lf 133605361361107) (lf 133605361361107)) (node (lf 2023667) (lf 9002749775282748817420) (lf 2023667) (lf 2023667))) (node (node (lf 6862900449933387776138) (lf 9297861653864642740240) (lf 7748542346939895201862) (lf 6862900449933387776138)) (node (lf 12819325099) (lf 8855364992568851546158) (lf 12819325099) (lf 12819325099)) (node (lf 16711885001) (lf 1098968479837356068) (lf 16711885001) (lf 16711885001)) (node (lf 1702429936701104218) (lf 9002902898769591320590) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 100617059377319) (lf 7822122132363240767512) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105529) (lf 8855419052257054507084) (lf 2105529) (lf 2105529)) (node (lf 8523603999) (lf 1157555961956515948) (lf 8523603999) (lf 8523603999)) (node (lf 1056895) (lf 7748326147769501958166) (lf 1056895) (lf 1056895)))))) (node (node (node (node (node (lf 9799024772) (lf 2105597) (lf 9224065673668950442006) (lf 9799024772)) (node (lf 1384489) (lf 6862900447727854010392) (lf 1384489) (lf 1384489)) (node (lf 14295867593) (lf 9372081008709192351820) (lf 14295867593) (lf 14295867593)) (node (lf 14967038159) (lf 1157562559026380908) (lf 14967038159) (lf 14967038159))) (node (node (lf 95118293082253) (lf 3424565) (lf 7305658335394219212826) (lf 95118293082253)) (node (lf 8707709976289488437388) (lf 7379535384781250838556) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906611405) (lf 1107974028146950152) (lf 15906611405) (lf 15906611405)) (node (lf 13429788193594314162220) (lf 7305658325498614562824) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 1243039678521868309) (lf 3252619) (lf 9224317882944665042980) (lf 1243039678521868309)) (node (lf 93091568025198314593222676) (lf 9298086841542593069086) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1089988771796639890) (lf 141300532297748) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 8389599349) (lf 8781397853597086302220) (lf 8389599349) (lf 8389599349))) (node (node (lf 8043618172539877081226) (lf 7526983229984559317008) (lf 9224281872839343685702) (lf 8043618172539877081226)) (node (lf 12550758555) (lf 9371909855430677545006) (lf 12550758555) (lf 12550758555)) (node (lf 67626206978075) (lf 765703206922960934) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204713140459) (lf 8781596013080202592270) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 581671) (lf 3326221) (lf 8781397859094644441110) (lf 581671)) (node (lf 12416524453) (lf 9297996766251510611992) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 9150566962934502342742) (lf 1646665) (lf 1646665)) (node (lf 1827025) (lf 5534662808028219293704) (lf 1827025) (lf 1827025))) (node (node (lf 43432789811215) (lf 3424585) (lf 9076689881661633511450) (lf 43432789811215)) (node (lf 105015105904783) (lf 8043735265026314502172) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405666967695) (lf 891801246301208588) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 7748524298456525225992) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532435) (lf 3375485) (lf 7748524314949199642662) (lf 118208171532435)) (node (lf 16577405111) (lf 9371729708147047514152) (lf 16577405111) (lf 16577405111)) (node (lf 1761367) (lf 1157540563022135318) (lf 1761367) (lf 1761367)) (node (lf 1117027414004367540) (lf 8781596011980690964492) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 8117414157133615939724) (lf 9297933711458680799248) (lf 8781596046065551425610) (lf 8117414157133615939724)) (node (lf 12685107357) (lf 9371927873127721943092) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066955) (lf 1125991177113255974) (lf 122610245066955) (lf 122610245066955)) (node (lf 2072701) (lf 891802890870751252) (lf 2072701) (lf 2072701)))) (node (node (node (lf 756688309946753156) (lf 3277083) (lf 9076689879462610255894) (lf 756688309946753156)) (node (lf 1053944579064430763) (lf 6715326497336932417564) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 181425459003467) (lf 141296371245064) (lf 181425459003467) (lf 181425459003467)) (node (lf 892965) (lf 6051207670890045292552) (lf 892965) (lf 892965))) (node (node (lf 927837191354318991) (lf 3391829) (lf 7453232293481722200100) (lf 927837191354318991)) (node (lf 3288670225) (lf 8855211861385427648542) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092016033906830) (lf 725162012908371982) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773485263) (lf 9224317867551502254088) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 84628054252200188107210760) (lf 6198790635077291409424) (lf 9224317884044176670758) (lf 84628054252200188107210760)) (node (lf 8120639541) (lf 7896125292435443646508) (lf 8120639541) (lf 8120639541)) (node (lf 118211661586583) (lf 1157533966220705818) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310421719) (lf 6051225688587089690638) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7010483411371519295630) (lf 8043618164838932889616) (lf 9076870070726705397868) (lf 7010483411371519295630)) (node (lf 8523341855) (lf 9372080996614564446262) (lf 8523341855) (lf 8523341855)) (node (lf 6241869901) (lf 1157540566243360838) (lf 6241869901) (lf 6241869901)) (node (lf 139105067180221) (lf 909835981346619412) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1155085) (lf 3424553) (lf 9224434968838395494422) (lf 1155085)) (node (lf 103915460059301) (lf 6862963500321660567580) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679437) (lf 1157509775756574728) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 8707556831907562078216) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697043081) (lf 3514795) (lf 7748524313849688014884) (lf 114908697043081)) (node (lf 12550840467) (lf 7527109338470707314718) (lf 12550840467) (lf 12550840467)) (node (lf 16174948553) (lf 1157555955648282638) (lf 16174948553) (lf 16174948553)) (node (lf 16175194349) (lf 7305586270103599759372) (lf 16175194349) (lf 16175194349))) (node (node (lf 1270064576834289691) (lf 6420169578360718196752) (lf 9002920928561263624234) (lf 1270064576834289691)) (node (lf 67624059232283) (lf 8855256906177794457646) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973385241) (lf 765702107411333156) (lf 5973385241) (lf 5973385241)) (node (lf 16712130777) (lf 7748380186566983991310) (lf 16712130777) (lf 16712130777))) (node (node (lf 99517413531813) (lf 8855419019271705673744) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564861) (lf 9298140900131284402234) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 1157559258209747018) (lf 16980353229) (lf 16980353229)) (node (lf 115457138711704186634747966) (lf 1126015363751493652) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 11074117765) (lf 3318163) (lf 7453223278585886048278) (lf 11074117765)) (node (lf 97318121824421) (lf 9297870665461944008728) (lf 97318121824421) (lf 97318121824421)) (node (lf 14228750536) (lf 9298122896727891165262) (lf 14228750536) (lf 14228750536)) (node (lf 14966972575) (lf 1126030759531855982) (lf 14966972575) (lf 14966972575))) (node (node (lf 112711552835717) (lf 3506491) (lf 8781397861293667696666) (lf 112711552835717)) (node (lf 61026049810447) (lf 7896044218846057807900) (lf 61026049810447) (lf 61026049810447)) (node (lf 1695823) (lf 88520081440780) (lf 1695823) (lf 1695823)) (node (lf 139104127639757) (lf 8781397851398063046664) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 30238650343447) (lf 3408249) (lf 9076870031144286797860) (lf 30238650343447)) (node (lf 16443220149) (lf 9371909846634584522782) (lf 16443220149) (lf 16443220149)) (node (lf 64327135158293) (lf 141303619682324) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528305913909) (lf 7305676342096147333132) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 51129237069845) (lf 9371657637358869921808) (lf 9076743949046417866822) (lf 51129237069845)) (node (lf 1548349) (lf 9371927869829187059758) (lf 1548349) (lf 1548349)) (node (lf 67626341195803) (lf 909818394999078950) (lf 67626341195803) (lf 67626341195803)) (node (lf 139105067032763) (lf 9076861011850404134926) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 40133852274697) (lf 3490065) (lf 7305676347593705472022) (lf 40133852274697)) (node (lf 1400875) (lf 9371873814539030609944) (lf 1400875) (lf 1400875)) (node (lf 1646791) (lf 9372026971011221946454) (lf 1646791) (lf 1646791)) (node (lf 1810641) (lf 7305550239107557474312) (lf 1810641) (lf 1810641))) (node (node (lf 43433863667727) (lf 3244363) (lf 9002920919765170602010) (lf 43433863667727)) (node (lf 131403384938639) (lf 9298140883638609985564) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491851) (lf 1157540562351046668) (lf 131406606491851) (lf 131406606491851)) (node (lf 69826438094895) (lf 9076689871766028861448) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 963857191877664914) (lf 3473789) (lf 9076689888258703278118) (lf 963857191877664914)) (node (lf 12819292311) (lf 9371909852132142661672) (lf 12819292311) (lf 12819292311)) (node (lf 65427317907479) (lf 1098966829831716886) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827109511255) (lf 9224434963340837355532) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 34636696870935) (lf 7600842263873569800208) (lf 9003083075740035301450) (lf 34636696870935)) (node (lf 16980091061) (lf 9297996782744185028662) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356763) (lf 909820594022334506) (lf 138003676356763) (lf 138003676356763)) (node (lf 68727732019293) (lf 1125990074983677972) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 900812294652559497) (lf 3391773) (lf 8781559988681230073878) (lf 900812294652559497)) (node (lf 1417261) (lf 7600770212876601507868) (lf 1417261) (lf 1417261)) (node (lf 113813212455051) (lf 93469293944874) (lf 113813212455051) (lf 113813212455051)) (node (lf 16174882985) (lf 7453160220494521352200) (lf 16174882985) (lf 16174882985))) (node (node (lf 26939175854093) (lf 3424599) (lf 9002758795676143108132) (lf 26939175854093)) (node (lf 11879702697) (lf 7600842271570151194654) (lf 11879702697) (lf 11879702697)) (node (lf 7583965261) (lf 1157515273717448718) (lf 7583965261) (lf 7583965261)) (node (lf 1144046262788374734) (lf 9224434961141814099976) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 972865490711134344) (lf 6862873421732043227152) (lf 9076897053841562697766) (lf 972865490711134344)) (node (lf 12416639157) (lf 8855364991469339918380) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068439) (lf 1157540563290570778) (lf 135804653068439) (lf 135804653068439)) (node (lf 1144050661371822294) (lf 6125057700878335901710) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 8191210140627843072142) (lf 8043681215233716191248) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325179) (lf 7896134307331279798330) (lf 17114325179) (lf 17114325179)) (node (lf 8389369941) (lf 1157555959406379078) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345131228) (lf 1098987168514752532) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 42334217805837) (lf 3195179) (lf 9224480004834669281302) (lf 42334217805837)) (node (lf 130304812884139) (lf 9297933718055750565916) (lf 130304812884139) (lf 130304812884139)) (node (lf 12249052440094493458444) (lf 1157516372826439688) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15772246187) (lf 9224065665972369047560) (lf 15772246187) (lf 15772246187))) (node (node (lf 7674638256168252850312) (lf 3260783) (lf 9076689887159191650340) (lf 7674638256168252850312)) (node (lf 16308986039) (lf 8043618172535514284062) (lf 16308986039) (lf 16308986039)) (node (lf 1522266157846528083) (lf 1157560353694859278) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9445818464107209818288) (lf 6272586616372495335436) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 102814874558603) (lf 7379400270195359711248) (lf 8781596028473365381162) (lf 102814874558603)) (node (lf 11585104751533025091626) (lf 8855274920576303972398) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14564384981) (lf 909817295487451172) (lf 14564384981) (lf 14564384981)) (node (lf 136905641107641) (lf 9076545759876487626766) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 98967590600869) (lf 9372080975723843518480) (lf 98967590600869) (lf 98967590600869)) (node (lf 2105535) (lf 9298276008120105762874) (lf 2105535) (lf 2105535)) (node (lf 6376087631) (lf 1157554860700041298) (lf 6376087631) (lf 6376087631)) (node (lf 140204578889967) (lf 1099009158747635732) (lf 140204578889967) (lf 140204578889967))))) (node (node (node (node (lf 188425) (lf 3482023) (lf 9002749780780306956310) (lf 188425)) (node (lf 97318121824393) (lf 7822194189957278826520) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630279) (lf 9150666037728258162766) (lf 1630279) (lf 1630279)) (node (lf 778321) (lf 1126034058066739316) (lf 778321) (lf 778321))) (node (node (lf 7527046280383705464964) (lf 3408193) (lf 7748398207562563272730) (lf 7527046280383705464964)) (node (lf 91277957943849737030778894) (lf 9297996768450533867548) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 43435743043599) (lf 725164211797442572) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091565) (lf 7305676339897124077576) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47832447049751) (lf 3506553) (lf 9224480012531250675748) (lf 47832447049751)) (node (lf 1499191) (lf 9371927861033094037534) (lf 1499191) (lf 1499191)) (node (lf 14564368595) (lf 1157515274254319638) (lf 14564368595) (lf 14564368595)) (node (lf 139104664576213) (lf 8707754992490189996044) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 51129237020685) (lf 6420241635954756255760) (lf 9076861042636729712710) (lf 51129237020685)) (node (lf 8389107771) (lf 9298276001523035996206) (lf 8389107771) (lf 8389107771)) (node (lf 67626072629275) (lf 1062940782329954342) (lf 67626072629275) (lf 67626072629275)) (node (lf 138005018534075) (lf 9224470993237368012814) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 110510650499205) (lf 3326229) (lf 8781415873493153955862) (lf 110510650499205)) (node (lf 163831125229611) (lf 9298140881439586730008) (lf 163831125229611) (lf 163831125229611)) (node (lf 13490512009) (lf 9298239996915272777818) (lf 13490512009) (lf 13490512009)) (node (lf 2105561) (lf 8781289765007005958152) (lf 2105561) (lf 2105561))) (node (node (lf 113811198713999) (lf 3391821) (lf 9003074042152501477402) (lf 113811198713999)) (node (lf 8781505959783715651726) (lf 6346436652957855711262) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609439662223) (lf 1157555955514064908) (lf 122609439662223) (lf 122609439662223)) (node (lf 13503584177088541343790) (lf 8781559980984648679432) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1253401) (lf 3383707) (lf 8781559997477323096102) (lf 1253401)) (node (lf 16577388695) (lf 7600842279266732589100) (lf 16577388695) (lf 16577388695)) (node (lf 135804250415315) (lf 1125988427595989014) (lf 135804250415315) (lf 135804250415315)) (node (lf 1684415537923154006) (lf 6124994650483552600078) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 52231030431771) (lf 9371729694952907980816) (lf 8781713144053909782610) (lf 52231030431771)) (node (lf 4228341815) (lf 9150512902146787754038) (lf 4228341815) (lf 4228341815)) (node (lf 138003407790235) (lf 1098971778372239402) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672658419804) (lf 1062940778772611092) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13624254603) (lf 3359007) (lf 8707809041183276679190) (lf 13624254603)) (node (lf 59926403964965) (lf 8855148809891132719132) (lf 59926403964965) (lf 59926403964965)) (node (lf 120410416439435) (lf 725156514947497992) (lf 120410416439435) (lf 120410416439435)) (node (lf 16107765928) (lf 9002686722688942260232) (lf 16107765928) (lf 16107765928))) (node (node (lf 44533509398537) (lf 3490139) (lf 7453250307880231714852) (lf 44533509398537)) (node (lf 11879686289) (lf 9371729702649489375262) (lf 11879686289) (lf 11879686289)) (node (lf 7583965201) (lf 891801246435426318) (lf 7583965201) (lf 7583965201)) (node (lf 1144045712696787118) (lf 9224470989938833129480) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1269787) (lf 7822104113566684741648) (lf 8707755008982864412714) (lf 1269787)) (node (lf 12416622761) (lf 9371909854331165917228) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571222) (lf 1157555956453589018) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144050111280234678) (lf 7748371179367729233934) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 270361) (lf 9371864802941729341456) (lf 270361) (lf 270361)) (node (lf 12819226783) (lf 9371873833230728282170) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 1126008769299300422) (lf 8389369885) (lf 8389369885)) (node (lf 9445872510601273245884) (lf 1071967769371164692) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 95117487743115) (lf 3326251) (lf 7453223280784909303834) (lf 95117487743115)) (node (lf 103915460010125) (lf 7527055294175667142684) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323595) (lf 909815644542287880) (lf 130306155323595) (lf 130306155323595)) (node (lf 7584194637) (lf 7453223270889304653832) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161207443) (lf 3375473) (lf 8781559996377811468324) (lf 14161207443)) (node (lf 133053390700724) (lf 9371783745845017919518) (lf 133053390700724) (lf 133053390700724)) (node (lf 185823505596499) (lf 141297310679060) (lf 185823505596499) (lf 185823505596499)) (node (lf 2007283) (lf 7305649320498383061004) (lf 2007283) (lf 2007283))) (node (node (lf 120407194820747) (lf 7895909104260166680592) (lf 8781713122063677227050) (lf 120407194820747)) (node (lf 16845873339) (lf 9371864819434403758126) (lf 16845873339) (lf 16845873339)) (node (lf 14564368585) (lf 1157554857613033508) (lf 14564368585) (lf 14564368585)) (node (lf 69827377979451) (lf 7748524301755060109326) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1368103) (lf 6862891440528599253016) (lf 1368103) (lf 1368103)) (node (lf 2105533) (lf 9372081006510169096264) (lf 2105533) (lf 2105533)) (node (lf 6376054815) (lf 1157559258746617938) (lf 6376054815) (lf 6376054815)) (node (lf 9445881521099197104318) (lf 6125012669280108625942) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 319503) (lf 3178765) (lf 7305658333195195957270) (lf 319503)) (node (lf 11342766217) (lf 7600842268271616311320) (lf 11342766217) (lf 11342766217)) (node (lf 117661570236615) (lf 9372081009808703979598) (lf 117661570236615) (lf 117661570236615)) (node (lf 729121) (lf 6051162634893771505672) (lf 729121) (lf 729121))) (node (node (lf 1171471) (lf 3522881) (lf 7748524308352129875994) (lf 1171471)) (node (lf 131403519221927) (lf 8043699236229295472668) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405666967755) (lf 747686058225090572) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135039063399415980) (lf 9002776794681489833992) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 100615985504407) (lf 3244411) (lf 8707628905994274553894) (lf 100615985504407)) (node (lf 11437512784544570728470) (lf 9372080983420424912926) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 16443416787) (lf 891801246972297238) (lf 16443416787) (lf 16443416787)) (node (lf 136905641074869) (lf 9224263826554996965388) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 121506572230797) (lf 7600833256674315042832) (lf 9076897071433748742214) (lf 121506572230797)) (node (lf 8389107757) (lf 8043618184630142189620) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139091) (lf 1098969579348983846) (lf 138003542139091) (lf 138003542139091)) (node (lf 9372081034555501002938) (lf 738675003700232212) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 92919001391241) (lf 3490073) (lf 7748524306153106620438) (lf 92919001391241)) (node (lf 102816082649227) (lf 6198817663272125448220) (lf 102816082649227) (lf 102816082649227)) (node (lf 1646729) (lf 9372081016405773746266) (lf 1646729) (lf 1646729)) (node (lf 9445732885817342951584) (lf 747672307484491784) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 113811198828687) (lf 3227987) (lf 9076897047244492931098) (lf 113811198828687)) (node (lf 3288719377) (lf 6862963501421172195358) (lf 3288719377) (lf 3288719377)) (node (lf 8191291231262545068174) (lf 1125988426924900364) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192090799) (lf 8707809033486695284744) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 31337759301641) (lf 3506559) (lf 8707809049979369701414) (lf 31337759301641)) (node (lf 9076653869361651826838) (lf 7379535393577343860780) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631495) (lf 1157516374034399258) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775538391) (lf 8781325797102559870990) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 86441664369572614550765582) (lf 9371765723749927010320) (lf 9003083080138081812562) (lf 86441664369572614550765582)) (node (lf 4228309039) (lf 9298140897932261146678) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956933029609626) (lf 1157562554597195818) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792886373586534460) (lf 1125991174495322132) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 11476885643) (lf 3490079) (lf 9224317875248083648534) (lf 11476885643)) (node (lf 90673421238059478307651596) (lf 6346436651858344083484) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 981897982156300426) (lf 141296371138568) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16846266603) (lf 6125012661583527231496) (lf 16846266603) (lf 16846266603))) (node (node (lf 82209907429036952849055752) (lf 3408225) (lf 9002776810074652622884) (lf 82209907429036952849055752)) (node (lf 16174686353) (lf 6863008537417445982238) (lf 16174686353) (lf 16174686353)) (node (lf 14027448465) (lf 945844441963970574) (lf 14027448465) (lf 14027448465)) (node (lf 13577380161132323242064) (lf 738667307118788620) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 50031738740763) (lf 9371630615761105649680) (lf 9224263843047671382058) (lf 50031738740763)) (node (lf 16711622825) (lf 9372026947921477763116) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 1125988427864424474) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445950812216) (lf 9076536752677232869390) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319065) (lf 8043735258429244735504) (lf 1319065) (lf 1319065)) (node (lf 516145) (lf 9298122885732774887482) (lf 516145) (lf 516145)) (node (lf 14832853149) (lf 1157554860163170378) (lf 14832853149) (lf 14832853149)) (node (lf 69827243728959) (lf 1062964968028782612) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 112711552835723) (lf 3506477) (lf 9002749782979330211866) (lf 112711552835723)) (node (lf 8707709976289488486564) (lf 8043591149838238384156) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629963) (lf 1062938031873163272) (lf 130306960629963) (lf 130306960629963)) (node (lf 62129722466349) (lf 9002749773083725561864) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 29139004497941) (lf 3482023) (lf 8707809048879858073636) (lf 29139004497941)) (node (lf 1482805) (lf 8855355976573503766558) (lf 1482805) (lf 1482805)) (node (lf 120410819158163) (lf 141298384551956) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315731) (lf 9076536751577721241612) (lf 16846315731) (lf 16846315731))) (node (node (lf 8043492070650799079562) (lf 9371648630159615164432) (lf 8707773038774536716358) (lf 8043492070650799079562)) (node (lf 12819325083) (lf 9150512897748741242926) (lf 12819325083) (lf 12819325083)) (node (lf 14564270233) (lf 1157559255659610148) (lf 14564270233) (lf 14564270233)) (node (lf 1702429936701104186) (lf 9224263827654508593166) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 100067236446375) (lf 8043483061248158040088) (lf 100067236446375) (lf 100067236446375)) (node (lf 1450145) (lf 9298140910026889052236) (lf 1450145) (lf 1450145)) (node (lf 14967070935) (lf 1099008062255956076) (lf 14967070935) (lf 14967070935)) (node (lf 1056893) (lf 8707556839604143472662) (lf 1056893) (lf 1056893)))))))
set_option maxRecDepth 524288 in
private def p40745 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x122435252bf87fa0fdc1f7831505f20bdc95ec0f9071901ee402880b1786133c4038bc700ce18c420183f7257a2a1403d808b253a069295ec5d30ff60e843df892f102e22e423952bb871a13fa6bfc80510122f144038bc7101610041fb827d0d3e1a943208653080e1c8c5dc87091afd4ae66d98cb304aa35da959c80507ee18c420181a9150a32ec687818b2566356a95bc63108060fdc0d452b3900a18c420183fd07ee06a454292b3000e004c18a8d7f256b0e1c17a4d7f9b7232ec402840107ee4adc6bf52b39976201431d840308020fdc95a805f00b203b49598203137e084c034827d16794ade13e825516794ad66d0880508020fbc02f80591b7233ac158828b16d14ace67588050c76100c2008c8501de03344df52b18e020e2c07c82fca55f36cc6fe828d1b314ab66ec84951c212e2637b8b88a55701640c352a99016201c32e869ca54f0e2c0be52a5884a372a951c1c102fd4a8643888bea53f014c94ec0f9000d4a6e2a38424a53303ec02c8006a52f164427a52959016201c949c6630d394a46402860d0c7d05d61e6817503994a3e16a81e704594a369468397072629ba946ca67073e2a5a945c8010abe17b431052718c522014938416f87de18a40e6416b82de05ac003528983ba0692934c62124d22382943c6210fd224d446e52858de6190a941c2cd0505060e2bb85248303060c0028180a503136c300927d24e618fc225927f8aee105293ec5d90bb6105293dc44b097d49e644b83e4a4e7136c939863ea4ef112c2465265a4ca0f9293ac6f10ea149ce21684bea4e312fc26286670da149be10c833ea4db014c049526b903623a2934c76124cf205448848e59256231a45dc81911ca188243fc5d30d0a0984239887f11ce22ea932c895126b24dc49a5263a20e164c87e52619256221292fc16724bb22fc422c9071089496e32f86a2a4b30e0419692578e020bf292ac65f0d41361664e8c9b0809360e16a83ab03ce09f2443cd831b0a1012428c1df02a618dc2024307833a0c1c4288913110d494e37c8642a4a319b4321524f87560b54202414d83be0532926c65f0c85492e67e8cff080944566c38d890809442e88a86452215492642388f110e5340e23384449a033404681840490cb11144328234a48f0cb4202415383be054a0e3c1db079a071a922c447248722bc45f5241909248fe46d8922a47b19bc321523b8cd2190a91cc66f08c948de3369236911b24dc44652378712093291ac6650c8548ce3f787568fdb1ff43f652319256213a917c8030dc648b61f288fd11fe226a915c92b11f148a645f891f920e247a913c05504d2024a912c6fd0c85233649b88cc92371bf43a948eb923623aa911c865088d30664058807100a307c3558c18a44318c431480fd01f216f290fc40107de199c33782b2a43b0034003521b8c76100c200808901d900ee01d92198cca482a452c8db1149485e02891f69023204443b52158892219411b52138a8e04d2908c665241f202c40286ce915f241c457520d8a4a2ee201dc03b24171c0432151fb9016201c8fd5209802211f420a52079016201c20083f700ae004423e869d04fe026a084c18b02ca04244218833923620ca902c18b02c9230e46d88c2918323c44605203885e194a900c28d046547fe70a91fd9016201c3228e0323f711ec34e51f98dfe190a8fbc011000d47ce0c58108a3c7007c0138cd89bcf19246f348639236218a8f0c0191901207e48d881ea3b3009c6e14d3b8e6630725c4c809100e0c443924b67901e1122432c875101f236c459480d85c21d4201dc807100a190432f866b0cda203c3cf8d3b0c6218a42dd858303ee0fbc20082b30c82202c404803b1b6637f41468b67089222b4406886501fa476417e4b6783ee202c40283fd07de123c24a8dcb23c2109470185471a560cfc18c8b670d522da201dc6310c5216ec320803b171219146dc4b899012201c5c4403b9a7618c431485bb03ee0fbc20082b30c822024403803b0c8a2e2470551e1901220142a2874ea3ab014407080c498c7191470544ff81fa0bf201dc6310c5216ec2c186411012201c8ea803b004e478439184ff05f900ee31886290b7600ec05d84370032008c63140bb90162024329403b8c7618dc314840307fa03dc2a38423084a04c409a84c30176001c01d8154a3ab0a348ea880d10ca202c40491d9862e478c0fd51d590de22b411984471016201c33f8685172534ee31886290b7619046ef8809100e19146f38b898a3e1c8a407c1f70cda19ac32f86411012201c3cc880f1bbe19146f387250622479a407c64106c634ec8f991d5101e2e228e9c6451c292e268ec8e0a901f07dc1f7840105660a348e58875101e22cc01180271712474c07e91e123ba34c43228d2aa3c347846e84b89901620145c48b8f0d5211228ead1d51b7147d607a8006a3e7190440488070e4a0c448f451f184ba11b48f7c18b00e947b600491eb80a2001a8f4c1f723cf202c404840107fa47963298655087e08b269dc809100e354c3228d5b0e4a0c443238d3aa3c7081c32a48a3923a228a438c90710e1474e2c991d2a3c319146e551df8e9e0cdc2aa51dd8c82476e2a3850aa3b319146fe51d78cfe1a1461b51d58c8a36ca8e9cdf70c8a37ba8e8c023004e34828e7c91d10c947364058805054a1b428e5c28d046d) (ReplayFast.packedGroup 6 0x32cc03480cd1542338c0d382a3048a05a406042c59012081c16241b983724b3a162c80b0ca906e6404880b0372194a130c2c50cfa0e7c13086e5245621ea0dccbb900ce078c4028807180e202c60181b90052010c4eb81d90596135c06f8829102621ec1818ba103ce2d3433e839f04c10c0e40281b9008a28a44048c05100e301c385830283732ee40078805101230144038c070c6e18c420183f703721c14385870917422fec0f38307034a1494029861381fa001a183c63b0806100404e809b00a203ba0dccbb9001e019c0f18809100a30144038c070c7618dc201840107fa4b5c4eb80ef00a206e4550809b0bae0e840f38ba1068e0c1c07f92cc860f075418341b98c76100420180ef013e2ee403381e316ee20144038c071016300c3fd86370c620ff41fb8087169a0b1433e839f18a23204130887910fa207440b8857125e055468581a50f7e28a409c81570c2634ac0dc81c116014b5e5dc800f0c62100c1fb80cb25ae079c04e809725b7014c0d252d7900a18dc20183fd17424b34181c809100a30141a38807180e0e6c0f1856d25ae204c4428302a5b30f9444c881512221d8a96bc809100a30141a392d58ff64b4e4878762a39b19a48e652d18c76100c200804301e12ee6402863108060fdc9678bb903522a82967c80b10121952966c15514512ee64028bb917422ddc4038c071016300c31d84030802079c0f58229169a03c459489d6979b202c40482150ca92ee65bb8809100a30144038c070e162ee45c48e00977320144038c07101619d46014b7796ee2f34403880b0d4a20249628bb296ef2f345dc880710161a944028809180a301c5d092cb0e162ecc13592a903e608547058db9100a10041f782b31b420a345bb4bb3900e202c5d986a4a597202c40488070e4a190434e52bf901220146028807180e0ff41fb87050e160c545d04bf9909e24ac41c4bcd901220146028807180e2f3438592bf17412f36403880b0d4a09c40338673100a300c3fd863b0c5210041f7869d2552197c3308bcd1542021c4eb81d90596135c3728901103220bc06d809f056e130c5bb80a917f12f364028807180e1fec318862907ee0fbc0ea85d707421efc498881910aa066c0ab838d0b7e2f340ae8c0091fb205c47e52bf900e202c352827b178b0ff41fb8bbd8e0a0c525dcc80710161a943398809100a301460387fb0c6e100c1fe83f71772022c550800902aa2ef45148ba10ada0d3496487051787003c18a4bbd901220146028347100e301c38586730ff618dc20183fd1772022c5508155259215b45144bb98ce620244028c05100e301c3fd86370c62100c1fe83f71766002c0f68ba102aa06a4385834714522a842b692c8976710041fb929504f92e760048286967b10041fb828700aa09fa594c189049e19f4034809d19652a1640588090caa01143294a21884e02ea4dfc1e306290f8631b840307fa47d40a8407b80f602ea048c809100e1bdc391407b900a202c5e1807b1766133c4038bc70cf6174c4048bc50ff60ff41fb809100ce11cc45b88b91026205c47c892f0dca0f8416282c90f7e2cf459487050e162e74269c1e706290246402807b1766134c014863b080610040788a85137d01ee048807b14423804203807b100a202440386370c521c8c37886f51c0637bc2178dcb0aa614a45de4a21900a20245e28807178e1c242038bb8812320144058bc3100e2f1c33e8b3d257e134c0148809178a1fec31b863108060ff41fb840717721c242b285cf0ec6243c40988c70a2a0554510810101212a16402880b1786201c5e3867b00f632cc03592b715094b0e030800689a74afc96684d2a57f20144048bc50c6e100c1fe834d259e4b0a642c07f000d134e4028809178a2ee42b28807178e1c244058bc3259619ec5d9867d167a01ec3fd840107ee1d8c4888815105610fc95f8c85137e0b2c39584d3258a0a1a269c067011226fc0ec84d2a59701ec96552cf86960d34594804514414b3603d880510162f0c4038bc7080e2ecc33d92cb887e32025d8c2cb09a7135c06f407b80f620144048bc51016201c34e84d30aca15a45dc8407176137762cb8ddca5670b2c26b86e4a41b0e6c3df44d3a566202c403807b0d3a1a7c402863108060fdc90684d301232a1404881a889a719cc4028809178a202c5e18807178e1fec31b840307fa175c1d087bf259224a41f1834b069a204c5948a2111f20554372804509a62ec2906c80510122f144038bc70c6e18c4382870924194b261d085d70ec61efc48792c7925624a2961c15514414afe31d84030802022407852b380f632ee381864290831bd4321461b9036210203dccbb0c36190440386630cbe4afc38288050ce6202c24486a500f62eca6bfc03d000d32ee3318d7f0c3720144048bc5100e2f1c383861b19762e24687461b83c619cc402880b1786201c5e387fb00ce09ec59e82c5073e098443d887d1026205c47c892f0f7e186c3724cbba566190433988051012202c5e18807178e1fec318840307ee06a454285d707421efc494881311f232ec39180bb080e1a945d981e7099e2ca416486e4997720141fb8631080632ea959c641100a20245e28807178e18c420183f7173a1c9438592c31a1e32ee65d81a925662a1407c818b1ab54b160f38654a587197c33186411016201c95f92c184f6)) (q (ReplayFast.packedGroup 6 0x6fc0228b1b0242054a068c80510162024620831b0ad22fd42af8c2f0c2a20e40b58a3b068e225c42c880718860e840ea80770ff632540908123163601ec1e083e5037e0b1c0688b31008a316218dc805101620246208347100e310c38592d482db1fec3b1416b868e07542b680ff028901de40388051016310c4048c4100ce0c6c51d81d70ada0d343998ba900ee350c03b8011100a202c5948b1b063628ec0eb863108060fdc0d2815700a605ac1cd800717da249c0b683bb103a30e442b85f303750e6e40388051016310c4048c410e662ea4385839b00221fec029816b000e2fb40b68c390b921de43dd40779016201418d8a3b16522c6c0888c2f02161ccc5d4801100ee18dc318862908060fdc40c855701fa001c028805325ce03fc67d81ad198920664048805066a1bf43a8473380ee0ff41fb8bcd062a01dc5e688051012202c620831b14760d342b688070ff61c1437b87630e460c1c329890f102622dc21792e3080e206407a82e325ca01ec93a87329033201c402880b188605a42e9801100ce18ec318840308020fdc003921700aa014c0778819034a0274239867304fd21a647f8868a4eb202440292748e672014404880b188218dc3148d350aae1cca971c809100e147c37a8722a5c303cc969c053000d20ee489883a96532ca48fb91d18c52100c1f780f501f2072a6a1cab30bae03fc0ce8bf9028933ae44c83e49653100c0288b2880ef4b8c675807723e9346e40992d280ef202c4038805080610041f7805500a2014c97082b102de2e5458d80a513da01e403b81690d4a06e46d991d11b3133ae402880b063628ec68d8d4325c24b8c003880718862024620863108060fdc9728ba90e1633ac68780ff01f24b9e0d28ab299d70c6c68d8805101628ec6a192e125c6001c9728809100e1c9440588050c6e18a41fe83ef0de21bd419f855719d54b9640588050c52100c1f782e301f201ec0e5810f16354b8e405880908020ff40078009045a1952970c807100a202c62186310c520fdc1f7805500a2014c02b8cd300760e342df8cf317da1de461c4d439a362014405831b147618a420183ef013e073c58d810f035a01ec97091f700aa014c6a191d11a7d4b8640588050c62100c1fb82e301f22ea40d28cfb01fe2aca96fc4370091346e96e8d1a85d70bac0fa52dd9016202490152db89724b5e2178420a3a3202c402840107de027c14582b11729346e8e88d1aa4e3202c402863b24e21b52966c1d70292037c915c83b122620aa675cc2f022a01ea666c59718712066402880b0c76100420180ef13da18a426684d1183605a423e84be8637483407a92bf241a042c033880b100a202440386310c52100c003805500a2014c02b922b02de2acc58d8ccd19d60c6c03d8123185e17dc40c815b02b230e45f685bb05c21c0c3924d5b851e367240cc807100a202c62183a10bae07543fd83f707de066c4268855103a206442b893103761eec1dd8773071a2fb218dc807100a202c62183a10bae07543fd86310c520f0418d819b109a215440e881910ae24c40dd87bb0be61dcc2df8c3886370f044028809101631041a1880718860e842eb87fb0c6218a40ad8c390b7e1dcc01d87bb0636249c444c937111133ae40388051016310c1d085d7080605bc58d810b101231043fd86310c52356c675815b036630e42df877300761eec6d089270666207403d888906860c6a666c8051016100c0b78b1b100e310c4048c410c6e18c431487050e121c2c6108ba90a4a1c0c66681350a160ccc17085bf17da00ec0ac8d3e999b2014405840302de2c6c31d862909f2151c61c84bf02b6306c6668d4b092e351a95fc63708060ff40048154a45718c420183f725b5483620183fd0c6e0542623c917180b239c41f42c185821b92601cd8d1b5a0a346e74bfb80ba001a0cec3a1033913264058805099e132460d4bb98e1648325d0cda11a620ff41f7833f1c2a0c6403d4b779016202440387230c821a7a59ec83b12262382416c817105923de47b8b2d926e215a482c91d12092ca6029816e95432a840dc467f80ee001a0dcc80b100e20140dc867f18852c0607889ec95432cf400347338e6630ba514c809100e201462287331869275e310876324ce238233fc67f16c106e64058805037121ee40588090cb506e633d868516bd05a640588051806201c603867502d206e443cc43f08210c1e4058809043e19520dcc30302d206e45bb863108060fdc43c80f5000e2cf402981a5060d21e65bb8c81100a10041fe83f707de34ac4288a29073f04e4685430382d206e45bb880b100a300c4038c0707ee10041438b4d0606275c59492b715410c0e0dc8b77101620146018807180e0fdc2008287169a19f495c81690c76100c076805b000e201495b8aa116ee202c6018807180e0fdc20081b9050e2d3433e8cb31a16062c07c8d5282d306e45bb8805100e301c4058c03101218c4201840107ee05a41818287169a19f46598c8103522a8403489d7006a00dc32d430382d206e45bb8809100a30144038c071016300c3fd863708060ff40338009257e320462381550cfa28a45a6856d069a020c3b189d712320b2c26b80df058b206c4184169802200a41fe8401037220141628b2d045a00045bb8807180e202c601863b0c62100c1fb828701e22d344eb867d2572) (q (ReplayFast.packedGroup 6 0x27b42058bf5005e316403581210605034606780610172042c40388051016310c1d08189101231043fd86370c52100c20083fd07ee0fbc2c180d10c2a17bc2f985ed18362c6c61781cf095a15542ad80fb0df61cb40c28007001a214451d834d0ec21d4448782e110262ea4442870b01fe0c12068c583019e01840c480d101f20612068c583019e01840ab80b90216062440588050c6e18a420183fd07de03e40bf81cf02a2034451d80ff02022ea461082e105d201ec08a8c2f1012201431b86290ea2156c25684210233102c00340d18172042c03b880b100a18dc20183fd02a232440688a3a819f02e408580771016201c402862908060fbc0e58b1b019e30e40ad85f31932157c51d810f00f6034407f8ba90232358433582e10f41046640388051016310c3bc82e117d903464028809101631041a6856d100e310c1d085d703aa01dc3fd863b080610040cc884f102620e446f81490c4200a406a8b00819f02e40858805101618dc20183fd077e033c402880b07de18a405c810b0806072c58d88070c6e18c4088810f185e01ec08c80d1184213e42de85570cd61d2c3ce4119900a202c067831b02323084068c10119f5033e402880b07de18a405c810b0806072c58d83f702b22fb4067844f1842157c51d810106861dcc1c6806301a2001a2afc0b902164832227c80510160fbc31480b90216100c0e58b1b02b22fb418d863707fa0f8608c83bf82a228ea08cc80510160fbc31480b90216100c0e58b1b0c6e04440878c2f00f613e408c8556819f201440583ef0c5202e4085840303962c6c0ac80cf17d90d0e40388051016310c1d085d7101231043fd87090aca1eec49680d3902a232428a40d1900a202c1f786290172042c20181cb163605645f681af01a6308400680d081a7201440583ef0c52042c20181cb163618dc31883fd02a228ec0888c2f09f20e242de40d1900a20244058c4108060ff405c810b0c6e054451d834d0c76100403b80f113da201c62183a103aa1fec08f80d11026324462f889701a60f92090c80b100a0034204840d17ea30840688120819f042c40588050c6e100c1fe82ed00f60544067431b87ee0fbc337866b071904663a58642819f043c51d40b9900e20144058c430742175c4048c410ff60ff41fb80b9102624a406781190ce62ee43df8bbd1751046618d80cf0172204c03b880b100a18ec318840107fa0fdc1f78287091a2d7c1a183bf1b0a095c652806307c2487408f81191842101c5fa43e180ee03d464a43bf86862014405807707ee1004067828716be18c431d831b091a100c034825b04ba27b46b48d1701e2018c1cdc0f524390d0e402880b019e02e44098929100e310c1d085d7101231043fd8bb90f7e2f145d4431b819e01dc405880508020fdc0b4831b050e2d7c0dc806f19650c6e0678077176505de031800682a701dc40588050c76100c20083f700d601bc0bb40cf819e10fc0a9417793da2d7c076828302eb016c0034153819e08a443d40cf9016201405c8813023e30844278153019e2014405840307fa18dc0aa8a3b01fe2ea431d840100ee03c44f68bf510f604640f3806916bd054e402880b0c761004201807701e227b44038c430bae07540ce806b0606101c5fa8121900a202c31d8401080601dc07889ed0c6e0ff40aa8c5f005e28ea08fc8051016231c4038c430bae202462087090aca1454068c80b100a18dc20183fd0202034208cc805101618ec200840300ee03c44f6863707fa316401780d182aa28ea067cbcd100a202c31d8401080601dc07889ed0172204c45b884f100e310c1d085d703aa18c4314840702d201ac268819b194211bc0ab803b088233042df8ccc8173201c402880b18860e840ea80771012310431d8403080220e448780cf175202e451d856d069a051c0a28029020203c461089ed005a00bc5988bf501a2078c0f38b5f00d20b0c203816909a221fa068c7fb07fa0fdc08f40b98c6e100c1fe815100ee2014404880b0c76100c20080b913da03c401f80410cb502e64028809101631040688c2f019e2ea409080b90696046459840b9900a202c0678ba901a230bc44b81d5100e20144058c4307421fec48788091882157c09083e511be18dc20183fd07ee055408c80b90016047e18a87050ec502e620183fd0c6e0554065804b07c22014404880b1882157c4038c430bae075403b87fb0c7618a405c8b1b0bee0f0c3108b9509a213341818c1b017a113c21884be8173202c40286290806047c03d83b7077e2fb45ca80b902e9046620183fd0c6e055401488051012202c620855f11be20a44038c430bae07543fd804500722fd426a8621251603742fb8c39013e2c6c08c816f02ee001a090c0771016201431b840307fa0b1c16182bf16622d7c5ca8d830476055401c83e081a320144058897100e310c1d081d5101231043fd8121023a048c58d807b06860f041f288051016033c5d488090c6e100c1fe815501a2054c4f6803f0cb5054e03b880b100a0b1c16182bf16622d7c5ca80391b0608ec00340d190162014020804513da0b1c59840cf912e216441c8807100a202c62183a103aa01dc4048c410ff618ec2018401068e05ac51d831b0c2a157c2b48c2f17ea48340908123163601ec1e083e5037e027c07689ed01a2202c402863707fa0f7c16380cf1662) (ReplayFast.packedGroup 6 0x307c0138d0d097e1b2c67f91cd179a481a414c4cf100a201c31d8401080603bc4f785d50c6e01dc4048c4500ce0ff40aa8a3d103a2fdc008880b18be162432a481d8ada135c16581d9005e037c2148831114222a23a5c1cf039a004497045d580220696201863107ee4a7c0d2458980fa201c40283fd07ee2ad408080ff18462eac203831503ce0272297c07d100e2014201863107fa0fdc0d48315156a03fc5d544cf887e02ea237c807100a18ec31486a70936131460f42c18c7618a420083ef0581113e5d5870f18450b0626282b9100e201460f807717361ab44038805183e202c5cd86d50152339a0b5c8e7105d034616584d701b501f63828807100a2024622880b0ff6100c31883f700fa05ac05d82c103522ad42278a3d069a15b43b18911122620ac47d80d125a21952068c1d5005201dc40388050ff610041fb89ef008e0b2c26b92b30452034406f444f950a01f2160c07d100e20141608a8514790b06033807d00521c1440388051012311403b87fb03ae0d342b687631222244c41582c1176227ba160c80900fa02ec40580430ca905ae006807c81a301a4339828716c101f640388051012311420183fd0c6e055451e856d069a1c143fd8763122e239c41f81d70582042c0a380bb1222244c470890f125622dc31d863108020fdc971809100fa101c603844f035203c455a89ef02d600b40358bab1666034408f444f80ee133c40388050ff6100c318862907ee019c97081a5156a1754310846f088216ec61f85890b1a353a03ec807100a02ec04887fb0e0a100c1fe863702aa28f44048c450582042c3a5863107ee308c20a8101156a06940d4807d089d0b0605d82c10123102c04842c1a5ba02ec403880510123114382840307fa18dc0aa8a3d069a1fec2b687631222244c47d8077101618a41f792e30aaa2e2437b87250e46101c60384cf103614bc5e3833f05c619540fe8b9b058219cc550481b901220143a748178a52154c61a48158a8e04ba08fc80b100e047c0b4444f9012201c37b80f9089e1c8a409c00d08621042297c807100a28a42978c348e97075c1a6856d028a311c3b147338bae0e843df8199126215a647388548acb1bc4321455f88620132297c1151a69132637b864288e708f4321415382a62ac454c815f14b9054e0a98af702b62fa2227c40d000d0f860af8d60877f206c43041b988621082067c80b100e05a435281b9019d0d0e1a58303a45a1b920a9c15d02b22c5a090c36d0469033e402840107ee32cc14180b9817225fc03789a8817301ac0368a70816310bc209407790162014318840307ee01dc05881a9156502c603b8805101618ec201840107fa0fdc1f780b9021602c4078885113da28ec067816900d6316409c8c90823f1a940dc8cb281a310041fb81e71b064a5414340cf900a20244058c4108020fbc1fb83fd0172042c0588851147618ec201807701e227b44038c4301a2033c384870b18422ea42038bf510f600bc62c806909a62d7a067c63b00ee033c318848d0ce62014404880b188210041f783f707fa02e408580b110a228ec1a6856d100e310c3fd92c881a318ec03b80cf0c62123433988051012202c620840107de0fdc1fe80b9021602c44288a3b069a15b420180f113da201c62183a10bae07543fd86370c521c1497187bf1252204c46f890f0ebe1cb42ab8c2f0a5a14bc6578c7d01aa1882058c0cf100e20144058c4300ee202462087fb0c7618c42af8a3b0ada0d34090870501620c0c2468673259102c609081d5100e20144058c430bae0e8401480d11842047c058819b00ee10041fb806f16be054c5c4828682db0a8c100415380ee119c0908b89176504860ea8807100a202c62185d7074200a40688c21023e02c40cd80cf00ee18ec31b86310c52100c2008525001a03f40908169082201ac218815313da4aa407684bd000e306c02c8d4b1a8e12546ab4121900a202c01480d102423082058c805101600a40688c2100ee02c41818121880e28845fa40b1900e20144058c430bae00a40688c210abe28ec4048c410ada18dc318816d0e0a149407e800d10a6205c45c884f1026237c06781d500ee1fec31d8629080610042338411086204841a1806b02a627b495480ed097a001c60d84c9016218842fd8b1a8687119c31d862908e632cc26492a909790486402880b100e310c01480d11842047c31b86310e0a0fdc006852501fa033c03b84010ce61ea40dc812102a60a0c660866d070e16d43d0416d909e204c48788051016157c51d8809188215b41a6816c8243352c2368c98823f033c05c810b1016201431b86310c52100c1fe83ef02ae072c58d815902b62fb461c85bf0f320f82068c0cf0172042c40388051016310c1d085d7101231043fd86370c6218a420183fd07de1c242b280d102ae072c58d815b187216fc2dd877309da1eec49688151192144c08083be81a32014404880b1882201c62180b902160e842eb863708060ff41df856503aa0d34080814917f20662067c11f019e202c40280d11872018490e85b72441047e067880b100a034461c85b72442202c402811f0242308208fc8051012202c620840107de0fdc1fe80b90216214451d834d0ada201c62187fb0e12346c08f4121819e01840038805101610041f783f707fa02e40858851147618ec201807701e2)))) (q (q (ReplayFast.packedGroup 6 0x8140e6823f025a2ee40034bdf8c6218a43b985b90c6e154c6098d91092a2f7a5dec2a3040905be31b86290aa61dcc61084030c7618c425e85b917ee2ea419980f5040a04d409882a302de017c1c38bbd03092fde31886290ee616e44028bdf14e212541c38deb17ee1f6c6154bdd8ee6202440388050c6218a46188c330eee1dd45ee8c2719330e1c2de4a2998422ce2510ca211476201c4028a28976f07040038bb702fd06a602d80c88117017c201863108020ff41fb83ef070e03e417e8187030a0cfc0e080070572091404581a8992b07040be812f177b2ef40034c9180be10041fb80bf0896001c0be9295011607b41434c7d81f218c41fb8185000e022c414403d88020ff41fb822d050e00f49704c5f8c8a3682610c805101619a436882a9239a317c6108cd298bf201440586690da20aa48f14c478b2a13d2620c6fd23be1d42604c807100a1c046044c358b2a13da5dbcbbd02592c2658480a513b91cd601c812c8e5f2024402872f1a7601ea397c72f0e6a2eda617c4030c761004077800901d930a62d98464984735b43248dd0921323c4484492191e224824dbc9b7014e2b5a5d8cbb118212ffe6ec8bff1c35304e6098da4984300846c64c1f9b1a126c6ce4c1d87ee0fbc01d838c97f3302c5fc8dce98372df433e8b80982f305c14582931b69305e6ad8d88982736342948d94981b1ea403e4c0b8932126c6e14c0987121e72603cd8d063234825ffc5291bf52ff6314863b013e13147088dcf1bc62ff424b8bde97fb373c2948df297f3125c6f14bf797ee37746a74bf78b2a16446a54bf59016201c03b8c370eee2f8a5f0c58309ed2f7e4038805181e30443ba8c0894e3201c4028a7114762f843ba8bde97db164c6044bd78e0e37425eac67500ed2f4e3ed8782978f165c2244a71900e20145388bda978b19146fb4b29a57e100c31d840116512ef695f92b6977300e40aa4bb5804e36a25d5c17901912ea65af8bab1ba92d7e5d48b5e96f330745bf86ab182d2a66405880515322de25d9c25504692ec65da873118192eae6e3852d1a412ea629485311a4d2e56199813496c3009c88a4b5f9bf214ac69a4b3d8f0648a427b4b39804e367259bc0f3038204d2598c911101620145e986ab17ad21de43b878311262492594c03301e12c065b7877717252ace403880517062e043bb877524292a863ed86b8953330443558c0a923b070406448ed923a23b2542c0271bb129c66148777185528ee3bd877900f928a65108c150eee304a510c807100a2f445eb877517a927b6402807d171e1de45b949d19012201403e89b38e0e2e624d8c6a91366029c569489796721aa459b43e18802027c1f782b7088218c431483f7071a16fc1f0889716d62f4414788fa912f110431886290b7e100c04f816f093223ec57780af16d90f8622086310c5216fc201809f02de201c40288c9051e126444b8b8317022dec3bb83e0935b11b412d8928930f2d043bb8b5a925b0d8c2c18929a44608d2488c6af0d5a01da47dcd570b2e3842464cd5706da3842463c9ad13a202bc4c348b99152262c05789b09153029c0548ad0912f202c4028b09160a1aac56748858b2e1f6c60a487f97fe2ff433e8b4890f70754080834902911c5e38b864290f30b5c07648618d6a111440788f290af180c3fc4855865e0bf41e6812c90a313ac16f80ee909f136493d483f89c2176c31f46e390061b8a41cc4e901d920c639085e30fa520be403835b0e3a1dc2414c1dd0351207611c928290370b5c141474b880a0c2413e470f8dfa175607e850a8a5f0e843de44cf8df24932227c00d10f102ee09183530175102e31186270919069e2b8860709b618fa0d2c65d0dad047e1a6856d0c422cf40a240cf80ae117a05dc57502a101f608f809f100e201403b880b10121fec201863b0c6e18c420083fd07ee069405d805100b2016c02e81a7156a075420580f113de0b2c26b80cf0ce64acc48088e7105e0374068806b180e01f40aa8a3d005e04045fb84071845033e31d863108020fdc141848d019d102e21f865280fb047c0d280bb00a2324403e8d0f100e2014318805907ee100c0d38ab500b62024622863b0c6e10041fe80f102aa317c4f78a3d005a00bc035806916662fdc6038b61080e360c22741a580fa201c4028809188a100c31d86370c6210041fe83f7001a004400981a901e20c540aa8ab513de2eac51e80ff1a1e317c387802f1846102c5fb40bb800e069403e8807100a202462284030c6e0ff405d8d0f087e055451e84cf18461c3c5d582e301ea47445e38cf7021e2c7a0d2c807100a100c31b863107fa0fdc05d843f02aa28f42678c2302022ad40d281a8899f01f431b863101fa1492237c2a30499047e96e811e8697015400342c18df6206a11dc34b0419047e03e8807100a100c31d86370c6210041fe83f7099e03bc4f7846f0e9605540d48a3d156a1754080852f184602ec2038525180e03f45e6806b000e0b0408f9271255208ec941474b88de2014403863b0802100c26780ef13de18dc1fe8155147a004c29785d59922317c0668cc488df201c40284030c520fbc237874b163d162623e8057012911be40388050baa019c31d84010806133c07789ef1012311403b86370c520ff40aa8a3d002220745fb8829005a2ccc2c48cc51a0e0294053846f1736) (q (ReplayFast.packedGroup 6 0x1eda3dec7ff0f791b8640186e09123228444848839142220a449c8e711ad217e473885e9097224c4254837912620da413c893104d212646d8848904b236c412487d91fe21f2467c913119d229e48988a69117244c44548d59256235245bc92b116d234e49b88d2908f23c44234821920e2082310c8e90c412386471862091bf238431048dd91be188244ec8dd0c410f9644e83e49137226c1f241bb83a606ea0dec1d3037903760ec80dc837f074c0df484f8c02213a42bc80510ad20c6403883090f3078443c483983c220e22c4c0110b11301e0098412903b0e9440e40d183b203425ffc80325652ff61ab928e97ef003c9134bed92223062078c1e101e103ae0f080ea81d3078407440ef83c203ba076c1e101d9068e0ee81a2839f076c0e741cb83b6072a377c80b0ddd05560ef8154829f077c0a7415183be05425efc66123f51f5e40387d68ff320143fc477190121dc25eec0f723b907260ed81c8839b076c0e647f7900a1fda3fac8050fe91fce40287f28fe320143f847d5900e1f523e9c8070fa51f4640387d08f9f201c3e74bb980aa303a428c1e110a102ee0ef80ba9763018c91c4ba1807a36b244cc20b07ca2264433c91310cd227e1f2862124d6227a44ac89507c92c3e1f288a1113d2a660e080c294530144070809693cb403483a891d81e60704955488589721092263c44709ea119c28684148983016448e44038a520b062c882bb88920ad692184f6847f0a4c14791188233131c31384c080f70ad41f582ba807b00f440c807b13ca198c6e586450232374203dc03d00f61bec91e8809007a201403d86fb0ea20b042a48c21101618ec31484bd047e195418381fd184e100c31d862908020fbc02d8c31018a072c07880fb242d08fe4f28663004e36643228da102332e248f3408b8df6190a01ec07b181200f45e6807b07fa0fdc07e870313ca19bc11f92e3062a0bea01ec07b1842201431d862908020fbc01e8dcf1bb237546c687db0e06190c3378119097a336415c8bf905262e0a01ec03d0cde279201ec8091016279432a86530cc6190403d8c210c6218a420083fd07de03f408c82b9011616fc02f838705f60bf4122833f03ce00f2045c9e50232190431d8c210c5212f4402808b004e36946d48d9d1b2234fc6698c1f1109046603d80fd1012202c32a86530c8218c4314840107fa016c08c85bf070e0bec6bf800703d608b208cc05b1012202c329864100f6046428449e5997601ea269c1fd0ca905be3978e150c92360203dcbed182605bc6ec8c211b9e2014201863b0c6e18c431483ef1baa154c3ed807d00ee01ec26980630cde28a42628cd908c2119423d85bd1b962a6433e8ba9039e2d5c6088b0f2436029c4f24a29880618ec2008ba080f7308431d86310c5210041f784d300c619bc03d84c505722ffa03dcc2102de37646e78dd50fb601ec07a84d30cde018c31b86290aa6202c40486311772001c63e85bd17ba118a03dcdd507fa0fbc19f8c0700f5134e0b78c211bb2373c6ea87db00ee01f431b86290aa6371c4058809100e201431d8631097a370c2dc8ca10b2230ac66c8ba900b603d400386750ca6372c204929282df304c5d884d30cde05bc5144bb18c76308431484d30cde12f4404880b0caa194c32088050c6e016c5d8874f0ea2155409581290186001c00892d09763016c31d8c210c52134c33784bd1012202c32a865314520a8c61880c525a2474490b4a298c5218c4269866f0b7218ec61084bd0c82022c5148bdf1761134e60984d29773018c201863b0c6218a4200846108ca16f407981c1000e4b3c061808517712a66405880901e63312269ca99179a18a431d8c2109a61314318840107ee05bc031846108ca16f49108387049611ec143808f000d05be314863b1842131431b8553080618c41f785b917fa05bc5fb8e1b17621cbc02f838701f20ccc0e7818697fb18c431485b90c6e154c7068bfd19cd2a662698c2107de100415c86290c7613143188a9900c62ffe2328c9904992a662698c2107de100415c86290c76131431b8553188238445ff8bf7153131066578a2889a7100c31d840100b6134c5d0c2a3177a11bc124820105da310410f80070182020c07844d39982016c31b86290aa6202c404863107fa0fdc1f78ba108ca16f49108387192a092c19f86550c860bd437b84d29743330431b86290aa631f45d08bb498fb016c1fe83ef070e03e464a824d04960cfc63e8c9105e92e865148cc100b6202c40486310c5216f42318ba101ea33160038bdd8812194a5d0c6290c6e154c5d48bdd0c861bdc5d087db23fd2e8603e870717413306610863b0c5212f46608bbd08de30c4620c4030c520fbc6204cc18c6218a42dc8c2100b628a46578bb1070e31f41254caf8c5218ec61084bd17bf009c5ef4ca19bb2371c40286310c52370c2dc8bf90b223052620c3870666072a618c05b05460322613c02500423322237c05b08dd2eae5d584649827202440286370c523102604c66d23f12ec631d8629097a37b49568bb097db19b46044bb18c5218c42dd86370aa637b46fd8bff17da3582397c72f101220145d848b38f0648fc4594c0f8cc609c41254bf797f2125466e4bcf900e20146078bcf0eee30425dcc03501e108fe07e8703080618dc318862907fa0fbc1c385bf0a16156c1998bbd0406) (ReplayFast.packedGroup 6 0x8147a9835104320dec2d7441ba4d6119c227846d070a191c6be8d4b0d4e110420d887512161a0c119823505120a3c1b18205062e1cec3578be11a6a0094771927180363972771d2711db616bc771527180224b8400d8e469a6b39d483a8f530b5e229600b900c883722944618d350835109e77b8c4120e9106e20a840f0022109c20d8ef6a4d711b423383850c8e35f46a5852919fe3bdc00892e1082a41d4286859309ea22fc648887106c61a0c11a4d4b8d4e19cc396842f1b1233742108527091e181c6a58445115a241491c82890402081410c8317240f1ce43ac8eeb8ca6387e26e86ee9a97149c276846708da113c208840f002214342b78eeb1c3e155c27988bf10e222bc22480150d06160c76d8d4b0469478e45688ab116222d448288eb1182204427982330a1a0a2410283170e721cec3ac86ab240e1c8a708c4491b3b490c27a4d7d9b3a1cb432391e304b635f47088cc5243243ac83e802124f5384634191e29afb13b421792dd1b123374210848f0c0e384422288b1118235f46bc907d1df600449708d7f1dbf18d42ab4d7d885e1084303852725ba199425192851afa13cc286850f0826004476f4d7d9afa35fc77e51f78c8a3d728f1d1e31b3a0e14323926b198a19148fb802124e241f493dcf5b004a006c80a8e7d001a24da938c665250a3d741578201043e493a935d1e30c8e19148fb8467089e49ac3329244a4d7119c2279285249f006c73f5245803639f2903c7a70d0d47de8758c2921d9478e6ce83850ce6191c2178421091e384422288ad116a241440882330512081418b820104321ce43ac865309ba48643774e11885e119c2369207089e104425c80111db6005470f4d9d8c8e149c2948d891b3a43aa6e3c64521d90a7e14f8ccd843208020cfc17f03ba067c31f4be18b2633324f2d243089119e6006804a870b48641178be10c8e478c8fb89e51c22331433c8875101e1114223848f092a126483a8f53004601648068ddd038213041c280c305a20aca33cccc5051a08cc11b83630cf2218424a84991ea6371c22380231bb9371e45888c10046371a708c28d08ce11b43418677046621bc43a88ed11861ad424a84431dee384427749e5a3ee14a42969245249e21d44078445088e12642c185931ea641d41c589e4a49f0a34294852d248a08cc11b825b0cf20d8c77b8861002212647a98ddd088e22c4460801909ea39d4286843f082549162948467089e36528fbc28d239a47dc91fd2232473111443088b50cf2489e4088232a44710bc64c521b801a10c4209520d885610828fbc4670d0619dc119886f10ea23b446186b5088613bc28687a1885e103a3cfc7a10c821e7a8f1c64723c6009c87545af80b2130448e81c10b5e030426f84bca3c7191c3968645221a10bc9038d7b1af213b43398d8919ba108483e860723c6096c8fb8efaa3c7123c22288b51022181c2178d7b1af21104432823306c60a2c7ad84a51afe478c29d891d0b4a18fa903c46708da10440088efaa3bb0a3c1194be1a432191c8668be1218a125429491dd088a22c44608d85003613cc738850d23ff003420951dd9b0a47728fdc8c11a692f8690c86471ac643346b286730e5a473432290cf085e362466e842120e2181c8ee8be104b63bd48fbc0111afe13642084be1891e111445a881111622304303842f1ac63594276844110ca08cc1b1828f1e9e12945f08d7f123a478e2ab862d23bf1484246840ea3bb119c236841100223bd28e6c5271b1138462868e0d802210526f5c01b1c91106e24a841a856b0ad42234ddd8b06164c4f24dd190be0f925d5cbab1215371e7a98be113c936b600f8f529b3b1994322928521d9365600c8e749b1310bc2114d85887e006c7384d7f8022104c208856f0bc218fa6b0c6570ca6356e1af8d578ae61dc26a5c3631239351e32390c49a87004c2338443082a14342774d3f8026230c40784c78b26131a69dc3d1080934d628684f28f0b0ddc17d437b86f61e12189c313042207ca693c4e501dd1e161c284048bd71e1432143b58bd60ed44144d2186c608d268dc90f258e1eea687c29f1a1b083c1004d07819a01ca67fc5290a5a403267dc44919ef149c247842499bb164c2108423091e149c666c449248623fa664c05903821304061829d01e133162c9924511fd33064128874995f0abc1004ca18512081264cc48f08413256199820499231c0407a833305f931f619992b09883014c8fb4c298cca4a12613c3a50505308645d893e983f130448e828906c608da60ccf6d18270c446074c1180261052607c7010716300e07c82fa9757230c27949b1802607d249bc05901e6001a495c41b088a109c233841092271f6439b49078e0203d417e48ff8b2613da478c6e1068723f447042c985920d0a3a5c3ab0e9523a60308baa87c31abc4d841d7845e0f8208fc1d7023d239e3ff92c88e67075439942618ffe0982471c061185121ee2b3887a90ab03d442a48db801a157a297c7ff0a5d235e01e8c02833b07540ce48a186ae493a3b1c8010ec51d864008760833707540cd419983aa06623f4c7fd0fd11fae3fe87ea8fcf1ff43f340d983b203623afc8010ebd1ee63ff87b881bf076406f40db83b2036a36fc8030dbd1b9640186e48293075c0a4414583ae05120a3c1d7028d1eee3ff87ba8f7f1ffc3df47b78ffe))) (q (ReplayFast.packedGroup 6 0x21c15683132282004c32291bf25c208a400c8ec0862737cc6f8821523f6080c1e88645237e004c18981f303e2350e1d582cd08090ab604382ad06f6199494292bf004e4baa690c7a50f3a177494f42ad8cca021c1bd8645250a450c6fa8df7042a0ab2451cd4f1a9a1012156cd0f002607c40f9820104060eac156834f0809021e6bf9219010e0dec60f88a292570c448cd48a3803e009c690408786f6004c60f8d3b010e085411492e6810f004c3398c1f1a7614a411781f103e6093c1d5823310de21d44518905101e230c69f892b0042123c6a192e5088e0b349418583010e2f34101831707a20d3c39c84050eb218f43778654810f0b347b5908f056601641e583d70186021c0c04d3b9b9a373c895821523f607c40f98203059a0eac1a78d3aa5eb1bcc39087a2a5db006c7484f7b8c8a35623c2c701061a1e126bfcf7b1afe4bb41bd828923f64504013918aa5e70d64978c57b02a14bbe16c86eea5db0a24975802706f647ec33292850c8a450a975c665250a19148c64f7b86f60a248fd8d7f24323dec010802725c94ba690b82fb06ee0a0a972d1fb1ed614a48fd92e5211e3314233844f25cf006c74752e5802647ec49b8025204d3dee895828b1a433dec1bd8d210046410a970c31103e534860098937214634fc43a86450e0203d48cd83111a414b260129028a56f499c3b14f878f6a172444f4d21802634826bfc28906f619cc22091fb256e4b246f88df322820a2c7c3801325ae362421784a5096e301c2088d7f25ab178424652c986f630a495fc4a300264b7496b8d89085e12d460384110ade17843228df50c7d4ade60f837aa4cb1bbc927c4dd084147ee10a8200983f004c6c48c1f085e149c45891fb180d48e693287ea9a4307d417d824f1a41489e18882f8a3c715c430585569ebb139443c4efd802e407a775c00f23d535e611484370cad35ce29384229937364c31f437b8c8a35cc1bd86471af2326c6be8495093243b428f80fd1ada35ac77592c923c53b6e91388b499370dec07e8c9a9c1b40341008017043e39d26c2c0252011326e6bc864706f635cc144828d051e326c3228d851db612544888d6b21da383428f890b101e478a76dc6ff088a22b44828e0d04020814321821f062e3b6c28f924e9db71bfc28485070f16149c39c801b0eb21c8c73f4e0d8dfe43b428f82050c86142428383170f16149c39c87590e45361686290cf0a3e361400d8413001a39c264dc64508ce11b42278e0d1936004490b841501ee147c88180171cfd326e37f8c9b193a3bf428f840f256e2d1a706cedb1c1a3d72903c51f168d3bae7a992171ded35ce6bc8d7324720dec6bc86a70ce61cb41448201040a0c5c775842f1b124b5c10c8527091e11144568905240d3bae3398467085e3624208840f000613e496b86ff0a1216bc28b851f083a4a5410c8eeaa47319141bd86471af248e495f52c9916a096c91352bf9aca358c867842f25ae147c2098003259148e61468d73a44635f21bdc6471af20dec6b990e7092a35f4144828d2192080410f910d803639e26bed2390cee1a0c35a82331aeb204447a4d738c8e35e41bd910d219210bc210848f1ae635f41198683247135ce6c4842f0842181c24785271ae635d4353867305120a3c10082051eae086418b84a50dde35fc3298ef90eb211b439c923f888a203c485510d8c8e35e41bd828d1afa08cc341923e9afb21d4407842f183e1084008848f1df211b491c4d798c8e4afc6bc90eb1afa1914886851f003639f48ffc43f23fd02762a3929b0846136c04e52c9a51e136420752bfa4f635f21c2c01b0709027621185af086a340a04cc09d00020262947c6ff0a12141c29a8d02a3c71bfc94791e2a56f10e421e8d02a5671e8c3ce83d510ad1e6e3d2879b07521f5a94fc3af0fad4a561aa87708947128c906529381fa0bea6bec37b0c8e4404332837b1af9307e2178c1f08414a3e28485070ae210e4681528b804e439a8f1c509081e160c2338446a207191480b4d798c8e440c37f864524f635e46bd910d0a3e10bc6c484210826103c29a800309b2478a93dc6ff246949ae37f8433086a340c2d785090a7e147431f51e39a061422706c51f1c19440e1bd91010cca35f632292852205352e21784109a6b147c20a422b84561dc25a3cb470a11340e2cf85a90c7d307e2478d0308212d5e008841096ab147c2838b47800610522d7c6ff0a15109e10e8200883708741948202870b00547a9437b883616bc66283851afa191c21384950042111445888c1004a48e400d828909ee08041028583043e0d4410c8c6b18d2391c72e8e2906f62472213c41b0b5e0e143238d7d1a96191487686f31a963314213825b00ce41d435384ed0ce61104117872d23c61114223848f0932160c7a98c1f1a6a0a24155829d04660a0443a88c309e614345a3840b0aba1fe45ab86a916aa3b8e27186ee968f2d1c207843d0ab134d602c8201018a032410f821901e2070c14084e50aba2d1a60fc05901e6307c0e0817f10ea06244128074884f41d407c84268b5f106c1c286471afa352c29385290a5a33fc2d78593088e22d44088d35046e37761448c949a6b0d8c64845af9ada35ac220907501e6109c12d85af046648e443a848f0932203c7a98447166e13046ee8329053a0dea2d7cd6d1ad61a9c144828f0402) (q (ReplayFast.packedGroup 6 0x1cde1df86208e5f003420842e78fb61cda0ebc21303e105be4058809100e10041fb92dd0ca600f421f816f0d3e1a74244827d179a2f5c5da416f85ce2f7c96e803d03ae10041f7865d05662f3447d81d708024b7401e83ef0cba0acc5e682e702de308c24a8a211af505be40488050c82202c32a81d708024b7401e83ef0cba0acc0fe8751179a2f7c31d8629097a0adc32f82e70ca610fc0b78809100a1d4401e863b0c6e18a41fb83ef0ab6154c07b921719924aea173d2dd007a202c4048653087e19545ef81d7100e18ec31b86310c5210041f792e316ee373c5fe8d8303fa122493a92a90d3a154c15b84bd0cbe485c17380f50b722ea45388ded1c364ab43974de38cba190a6eccedb0889373e40488072596101c3954b779016201c352840716ed370e404880718761ddc5f24dbb87ee0fbc95e4b99973236d26d4c80b100a10041f782b3056212cc3674cf39016201425586ce90ef21dc11b4cd9979a0aca65bc6610c8532a63318642964f198c138805504912c964058805164e2c943548b22824b04940e54b019016201c5804c2f8c7610040768c2f25a526de4028ca9136e2e0a654c80512222c22645c03701e131d696388dc98df01640be808101812d9e5b3887496f3119c2868c10969f2d3c4058809100a2de262cc6a91725075e96e81d696d72db43bb8b8c96732dac405880516722dca605cdf90fb637ea5cccdbf0fb636ea5b7c38704992ce63548b6e91f7379c6b848d7910e4b3c5e682291b52006464548c98b220ad20ebc8d7261a373c59c930d17be235c6f1803d1b6a202440586550ca618ec31484bd100e18c420083f707de2f346bd81d717f2339c5cc8cb725a209f412a80c50d3e016432f88fb119216fc1c68b409733235c9868bdf03ae2fe4673863b0c5212f45cc41d7a61a235c5e68d7b060e2f7c6f188091016194c31d8629097a00f4403840107ee302c13e848900221a7420a8b9901de197c0eb4c0b9016201c352840716ee28863248e0a91af202c404865317be18ec9868629097a00f4403840107ee288421f88d7179a09f43528897080e2ddc6058ba11ada09546544c0b9816006c62c825518d5302e6b486491b71235e40588090ca610fc46b8bd7804e2e4600d8c6e91af4c3440588090ca62e445ef843f18ea18ec31484bd100e235c6058b8116fe197c9428bd698eb12545dacd8d003231d25b0c499092a3362559c03d08020ff41fb83ef18162d846698ab31769334e147828d19a5302e5d088d715663762510c809101619543298a21087e202c403840107fa4b041164a219722202c31d930d0c522f7c25e880708020c1c24480110d3a105432f8b9901de28845d08cd91bb2302c1478ab2944318ec31484bd007a12540ebc1d70022370c62041d78c520fdc1f79305071a28846df81d719e5370e31883f7000a025463cc0f925112e66028921723a203225c8cbdf1b86009c6c88307003631e244bc80b100a225a5a8c8fd12792d3e488880b101220145c886a917312cee32f9284912f2d3c44b8b3a969f24444058805169e1aac5a8530f8cc2015c2408460a61b202c402865d0da14c2e32e86cea613198423043e38d9a1fe20ecc1d911c2237c416883b01ba0f8c0a45307800203b407582db00994c162ec85bea607004c2085301886a108c2b98652a5ff0b4c377407b80f60adc1678202a5fb0f5c0e64045808a0d740aa52fb8dfe16d407d8508a5f3002c11492e0a5ef032406192eb85a203c27a4c019004639326bfc0f505f5307e24a84449257021c1bd801312561a0c60f8f4903e608a46bf828d1afa1254974c0191d4d3d263228f49051a35f424a831123193d2618891429aff449c64dc01b1d15307e009892b25ba4b5c6c4842f091e181c60384111afa15bc2f084d9051a326a60cc02520451a0e1bd8087002624ac60c868292571a9c339822f042a2f348fd820303e207cc14482cd069e0f441d58d7d056e1014141848f1127076c0f0805101851a0e1bd80870c8a35fc60f801325ee08a4111892b051a35f424a88930466093c12d868303ea3d2400380f506224114852852d19893d261888f1b00a23df2449c8751a7e224a495c37b0026021c339822f25d607d47a492e90a5212545f0892aa5d33a1c07a8017257d3d2697c8529092a2f849748f48a5f33d8c974c70125d14bde322801303e207cc12792eb051a35f4119849510ea34fc18890a4a5d74bac294849517c20c4484852eb862244b2973c01b210d30661bd8087183e004c60c92e580b24a7260ccd7f0c8a4b9424a8d7d05120a348fd8c18a5cb304c7be52bf9bd6407a94fcf37004a3d8a923ce2b00363d8a8dfc60d097937de03a8827904e22d26f8c6f3244d35fe24c8d4f851e35f269dc12d0aea0552495d0870036397a449c0191cc113ee3dd92c724f1021e1bd801306f6353c04386730c8a224c3398441045e13ec00f892b01fa1e1437f81f503e64a4c60782d525d2089c60e838119ca1012449c6ff0c86110427d88930f3203f4284851f229a08540f982e1040524ae013892a91271bfc69d802101fa4a4c18482fd062245347c98e0b1c1247ec14e8d7e89f74b5c6c4842f0c0e301c20884fb0a36136424692170985223e1b885991126223a6bfc0fd0f0a491a6a7d27b010d35362da80fb0b5d0c4e16a8282855b072c064408786f6) (ReplayFast.packedGroup 6 0x274209ec2c900fa235c3d4816f01221bf4701803d027a13b440286370c520a24957820505ca0ccc2ab8d2b0a5a1c4c5d242c981221bf446b816f01220c6c6fe86f70c8a0b2218dc8d701221f6c18d86f71c290c6e46b87db012219048fe803a859323ec70a413d81221c0c09e816f012237bc18d82c8827b01f403b816f027a19d46f7431b8de22f12164cc0b1be507966fd8b1482d3056c54b413d8e06024201ed2dd0079024601d923d0076024409dc6670c8502460b781691b6602446dd88d702de201c40286370c620ff41fb80f501fa474407c92211a5637bc68581512512354c1b6859502a628945f38dc315221c1c09d813d11cd02460b781691bfa36cc46b803b100a02440f28289255e0a3c4888dcf1032338c701805d0fb6081400380c506662ca401a8d2b145e0e7c64041e58076190c048816f02d237f446b8db318a220143fd840107fa0fbc0f2836306d20d9417e831b05662d3c5808bf90eee27b45c1845109960b2459287071c022e24227822c863705bc6fe88d710320ccc70187db25ba01dc0b78d2b1c06314440488050ff618dc3148dcb0ab614c45e78c33170e132c0fe82c9165d079601d8643012205bc0b48dfd11ae36cc314840107de08dc437886d120a218c22c88191c061f6c43b85830c7634ac0f28ce3056e073c59889b7185e0c6a0f2c8d702d205bc40c8e030fb6079418b873b0a4e14c495241e580760174003816f02d20be410182ff03d6081c6bb81e5242e2dda31dc03b0c8610041f7833305fa081418d82b700c22eda22cc03b0c8605bc6fe840107de0acc6cc8b310636008c69584c1003e338a226cb7116e61dd45b64091891e05bc0b48dfd11ae36cc01d8809100e2014321845501222e24700844d179a487c957823310de23b431d8b8d172e2a8451d870d1c062dc44068b62889b05bc0b480911712380401d864308aa113446b824f112e11645e6863b82de00ec4048805243e4abc4d988d710121dd43838b8a88b305bc659803b0c8611346fe88070c76100403e87db1c06206490f8d99255e009c5ba8dcb00da12b407689b4812305a401d864308b205bc6bb880b1012192470086530122001a0b4c1690076190c3338bfd02d200ec32186671712318a44bc03b0c620fdc02b800f01364a74944487fa58a09fa33bcb510dc505a632188d702d219dc3ba8bd48cef1a9c03e86771732202c40488970ca62014404874f0d4e10041fe83f707de0acc88a8bf9004e10745d046778d4e00ec405880708020fbc43f889705662fe45c9844d0cee2dd244bc81911ae01f43ed8bcd182921fe46b807d0fb605a451d85830076202c40386370c520a2414686ab051e2fb45f58dbb10fe206467784ad1baa0814199855b185a142c5af487f9012201c4028da50ea20b8462f41698d4e00ec405880708020fbc3218169181a20646bd82b310fe2e2444b8bf908aa2e343558c3697f32fb462c489791ae1ea469880231b4121fe353840107de303440c82b31af6190c5fc816f07ee09fc43f889704ae345c0118d64981b235c32181690fb6303460ac6471b01303646b81690fb62e248e941698d4e00ec0b7880508020fdc1f7807700fa05a433e844d08a230545ae891104fe33645c74bf98076190c353816f100a10041fb8c1d181a2e645c4807700fa05a413f867d17f1307640c864523ce2e246dc4bf988a22d72580cb0100ed21fe01d844d08aa21fa46bc16f1c0e10041fe83f707de191c46b4bf5895a11925d4c5fd078e4a1a5c8c6a90d5637625c0c6f924a12df629384f696c32a7c57e815917952d6e07d85b502fd2d2612d8864958b2904562815d157d2ace05380a51bb129b633d8a6c90a7066c068882d10a505a66df816890ff202c403887f16922d6c33d8b5890ff093c405880723ae21fa01dd2dd00752a1600981f08d0b247c43882350d0a1e02183c36d046d00ee405880917521954114830702de00ec55991e080770c1c01d8a84956735c4183803b15662ea45c8880b10122e0431886290b7e1954114803d183a201c5b0836d0b2e2f9c33a8bf496c300646334ab380760c1c0fb803d1ae2202c402863b0c5210041f784bf05621b545b08b7d156636d25d4d1e9060d00ee1838ba9007647a25d4c3071ae218ec31484bf24222d845be8b81804e2e825bec03d03ee10041f782b102de202c4038ba9004e2df45c08dcb0cfa334a5b0cd7116c22fe4673403b860e00ec5c8c05900264a72183c3071b1a2024405865523ce08a45c84c6b9b9600846714307860e05bc6358c810036372a635cbcd18d635b63238d6c98d72f34183801b0c8e31aa62fc72518bd334e6ec867b16f92ea61178cd3175135c66c88bcd1ae205bc3238dde9533016454c4d919b224b748ec4dfb97ce05645574df980be03e40c3487f9016201c43f4ded866604b2514c0091451379e2c984f49b9f05bc1448201255d316603e880b100e31645c04dbf80ee19ec03e4d7b9012201419b87509ad31f6c59e4cc980c216cc2314adf95da2b7c08a8a06994b1dd457b4c9d80c6092a611c08501e130366df8b99181a36e259cc06304992cc65988b38982f015c23e846097fb191c6bd4bdf8f6a227a5ebc68504652ed6134800f03e12ea660b8ce696ef4ae45bb8d6904b632725bbc25704ba32920ebc00b03ad29c62078a218022123247dc7db1c15))))) (q (q (q (ReplayFast.packedGroup 6 0xd64992c57b02a94c8e33486d2a6431fd461487f8a63f04ac98ec60b039530363378c0ca6370b5c07853198a42148c0b7531788f6118a98ac66905520932989c42309b61092988c3b3059a09f292fcc350b2a497a986c46309b21192984c65f0de61f043d152e38bb6123296ec01101254b4e1f983eb02f20e32968c43108454a8e001800125454b3e1c38b76a59718443fa52c586221bdc39452c1801605d295ec0fb11c616cc320850aa5770a9c14d813ca5731c8c1ad8728a55f03e4956c2fb069e0bf2954c47d08bd1e6e335879aa54f1154225845719e52e4e1e481f5172607ca51dc4d90dfe18c437f85af14761422952c51708254a763338464a45313d49148780a51f225c3008462a50f1bcc9285281864e0c2c17b5275885e195a939c0f9254d49ae04c921f04fd48ae0018094a4430acc060521f83c207740078094a42314b46b4520f8a4e04ba8fec1e103b6030a8f4c1e103b6479e25680c296a303e45a8481583b6077c07b8814a3c31d9439251d9833206ec596884ca3af20ec67551d38bfa0f1c0de51d187421eea76dc6f705f1386e24780c29c2b009c6534e1186a6080a6b2c4df1ac9382e1ab834f0405381e007827b03e9380e1ba813c9c0301640e0891d01e637f60be8df38bbe20a26f7c047009a13a443c4ded9b1e0c64691428581ea04d409685750aa61c0c17c83a309fd0a0614083f30509377e1a781f29bab0134023857109d205ba6e7c2cb09ae1b8a2aec34d0ada051c91580dc8ab3157431285589b9715c42a945cd89a2173446f4dc3803e00547434dbf81fa1c0c6e182fd038f071c1e681cd0a8636fa6e1c70301fa0f4c5c481cd1b7f18142854dbb8c82081410182f905fa0f2c1678357061e04f26dcc5770ade108a6dac53f084909e6311862f098509d613c8275027909ce1398277027936ce1ea86090e9a1fe26d4c3af1061369602e84ad08c1235e21286d30daa199446b4da18cce12cc2304d99867208126c8c60109893636109800b23f607cc0eb8d8184060f441a7803a9af70f6c30881cc9aef17743ea41eb83d608026b8c24b049a099c13182a1027935b610a8355040508e611c91fa8c7f09a4124824b0c7e31e26b2c2d1016e03b26a9c57d0af2301a6a1c66f07a20f2459c4d318f3e1e9437987d69a57004c031866f18c607d40f8824b0746327268bc60d1a170f543fa4d0380c619bc6798c0c99fb069c3038c070ade05ba679c013082a118c98185770c02176426d816e99df19bc6068bb119cf10842128ba58bfe2e92671c60b25f931e60078269176a317c63c81f499b316447084cd380be092a667cc750f753206125824903e207d463183a3190131e61d18c78996719a41244c9d8cde2ddc1248c81879631e6167813c98d717a44144c678bca20a2631c1f506ae07c2112c00b044a07ca62fc269001e2ed41ab81f498b315bc2ad4c51909622d2619c00b04263072617c2af040930b62f0816e983b07c41d581f2982b08541014c0d80c61182605c59109ed2ff626c84c297f318343fb43e38c1a0f8a5f6c35d02592f5610d81fe9733016c1518669173211ba5e7c52917c12f362d885ae978b09341d28248976f087c1004ba58ae20fda484c499089123be48488ee972f08045cb824c9743018c3378b39173308045cbc24907922e4e1a88b74971709345ba824897130f4c095860b039d2e1e30786110dad2dde3378c9c96eb0b541d2813c96e7165c3c14b71842a196241bc4f5106e23125b1cd1518c22d3e0f081df169d2d7e69e818b19f92d3e0058b4e96af076c0ef8dec96a3076c0ee838702f92d3e1098046945707840ed8a09854603024acc1e103b6077c5158959014e2822598c7030a0d2cbe34f86a1075e2ca62f387d2964b006c0138e8896030a941024a698c16072251dc56f13db181c0b749d18b62118a4dbc70105f526d61e6860502f2072a4d9c31105ed266e38082f892df0144070800914520254488c3b125111d7e02e866b08c5187e2b784f90aad13ee30c861d0c3e1ddc1de84fa868f0d1c385875e91af182446b48fb818e0314305812b07a601640e548d787aa1d343fa48a18cde093412483a505ae0a1a44bc47b2611218e1d9869b0fa916062c0836102a920fe41f806b00de266a41fca6900da25ba3aac5810aea1d5240cc58102a1203634686bf0ddd202e37788098faa201e3328805a50a1f5a3fdc55108491c6638c83af0c8619943ea474b8b621bfc23180050a111c362448b568c7f015412483cb049518ee373863707b21b3a31bc6e70da518c62ed85e10a1118a604d809505ae03ba245c65d0916132e37386a088b308741958202807700ec6a14405807649aa04ec03b0139067e01d819e880300ec94743fd8076340a1fbc03b107d069e01d81a687df00ec3a5439f80764a0218dc03b11410b2601d927282df00ec31f413d80761012048c3ad18f101f61328248807b00ec1248201040a09941a88404807700ec01e80778cd6482a01ec03b0122190401e880b100a01dc3688da9179a01f4048864100ee00ec6798d6d00fa00ec0488641007a202c40280770da236a490784b30042191c5e68cce80fb024432080770076483c2598cf302de31aa03bc0910dee0b2403e807702de04f433a8e00827b235c164807d007a10041f787a9027a0c6c159816f179a19246bb431b8592) (q (ReplayFast.packedGroup 6 0x20ec1f2816b119a2be43278b11112a2234587893312320fd4319836f0fae233e382876286df03641ca815901ae076c0ee83f507fe282c58a852f0f761c2c33e8adb158a079c13f822f06dd233601784d51113052443fc18b01bd1ece0ed880310022c443268b1281b30c840f081db03a207741fa863314aa25e41dd80d9155e1f5c3d9871d0e3629fc5538391068a040c2b38c4b0fce298c3268aab059633ac41d8149005e194454e47e7805a0b1c8eb81488f67077406c8aaf06422ab41a6856d03ba2ab4400863307ea1f543eb86f30e0a076c52a83bb03c225e40e8863d07fe30a43b186ef12322aac1658b0f07260e445358a7f063e1e94336887e863f18ac1f687870aca4c8206cc1db03ba29541dd81e112f20c8431e87a7072e0364556834d0ada0c7c3cf87b305860afc1658a6b14f62aac36192ee8f671e9c3cf856d069a1ffc31581d107da2c3c48c87610e5a1fe43d8c6650a671c043d1431f83ba076c06b862b07da381418f87f502a6076c0ee8a550bfa1ffc0f0897903a214cc55582cb09ae2c3c44f89190f661d8a299c1db03ba29542fe87ff03c225e40e8863d07fe1bbc35387eb127624fc4a09267161e1d8c15f87b314f622ec36284cd15450c7e3ff81dd03c225e406b81db03a218f43968761121a246449a8b0f05860afc1658a6b14f62aac97786c30d4e1f9c0a941478dfa045e07e82fd0e9a1c3a06cc7a7064203643cf80d71c0a07740f08979022e2aac33e8a6b027e3224017802d153a1944531413f887e07841fa83ff03be013c02482291739045e0ee81e112f2077c326864b14c60456027802d191103663d386390c560fec1f680d90ff21fd43b886650de61e8a06cc3970ffe076c0ee8a55077607844bc832101ae074431e83ff03be1cb43a18741150604cc08783411a6e1fbc3778aab05962254444831e81af18ac0ed81dd07da077c3b980d90fea1fdc09f873d0e861d0409980d7028e0db4190811502b22aa454181170a6504560ed81df02662b8458681150a6748ec68e414783b6077c099863307ea1dcc3ea8aef17ce2f6c5d681171a521ea43b28d2e81af1dcc31583ed0fea1cb43fb863307ea1f540ed81d103be161c2ca858f0f56281c0b487ff01ae056c5398adf15da158446f88cf0a65035e3ff81db03be04cc0f081d103ba29244b68a81151e043c1a083c10ac214cc69488d1119a1ec430d8895113a035c0a347ab83b607746d8413f81b218cc1fa87730faa076c0ee813f0f5636c60af815d0ef2296a3d5c7730c560fb43fa872d0fee07840ee8a950f5629cc0ad896d09ae133454986c115151eae3d58a0695e707840ed898505962bc254ac1db03ba2bcc0ad8a9482d3076c0ee816894e707840ed898509ae133457886c115d1281e0ed81dd03be27dc0ad8a068f57163c2c385f783a207621b5c0d10316051209fc7730c560fb406c87f50e5a1fdc31983f50faa076c0ee813f06ce0dac3d585f70f5f2ab40ac8b128bef0c8439681e103a20774400834d0ada1d8448689151232222447e8b0f0f5e07646d881590bf617dc0d8897915462aa418f82bf0d9a1d345394db18d4e07840ed898b1b9e0afc58886c315a11ebe35381e103b61ebc0ac898b1b9e133458886c116051ebe35381e103ba25e46e784cd15561b0455147ab86da18cc1fa87730faa076c0ee8a0b155e1eac3d78dff1b6219a42b24a0b82b2175c58a432183b607740ef8a0b02b227fa0ecc801069a15b4934413f8d4e07840ed81d103ba077c57789c717ce2a445128be50ffe175c1a6856d0ec2245448b88fd1b9e2f8c3608bd10bf6133445d40d98c660fd43b987d503c2076c0e881dd0c7a077c0a987fd26864d0457789c717ce2a4451285fd0bae04fc19082c305960b1c15f898717c62cac22692ef0c9a193c3628be517922f442b6802f09aa029c47081d9105a062c06c432183ba2a4431983f50ee61f545f385d70742076c57785fd078e077c51281e1138e1ff40e88321161e24649a38be326922f943258bc909aa15ac44f53498c660fd43b987d517ce077c512856d0e0e1d8a9a3c1d1161e240c0f08dcf138d0c860ed8aef0bfa077c51281e1138e1ff40e88349069a2cac5f2864d17c6135c32886e3179224042b588ba827f18cc1fa87730faa076c0ee815326864d045488be70bae0e8457785fd078e077c51281e1138e1ff431581d10c7a0ffc35386ef17c61aac16584d70d5211345e89347064212f4261809f2692238444e889f105a2cb406e813f037d4d262b0856b17b610745e4534783be28940f089c703b62bbc0e883ff07da0acc15b809f268a2eb40fe8b2b005a0d246e4c0dd105a226a190c63307ea1dcc3ea9343268218f41ff86a70dde2f8c35481e1138e0b2c3ed81db15de07745488be707420f1c0ef8a250ffa07441f68dc9057207dc9a38b2b03fa2eb40878341112a22241905347859600b41a488989b932f44353933f0c7a0ffc3778be323d20a8c33a8dc9004e365a9a2c10f068237440df534383b607743bd877703c94d060ed81dd0eea05a60b48af4a67f18ac31e805b00c6130a99ec01101294cee6a48c9708da354299cc66524494cde2178cdca66b11f40088c1708c636941cf8410a6670d3c19f53319b7205ba997c2cd050d24462ef8910a65b03e41ba82faa6570dcc17d800504954ca64228162a64f) (ReplayFast.packedGroup 6 0x1d640f081dd12da2a4c26b81d10ca61d8c48b88bb0b8e17145448407151904fe0f081dd01b2056c4b681151526135c16581db035e054c3fe818f0be6281c06b81d102d21e7c2e48e050cfa299c09f8a95069a15b444f88bb0f6a245c3b1413f83c207744b6813f191200bc0168a870ca229821b5c6770fd506de1fa86330cca34c208ac1db03ba06bc0a987fd031e078406c815b12da17cc50380d70c7a0ffc0ef86ef0d4e06c43f581690f3e24ec49f89410b92381493381b7152a1934325811514c106de0f081dd12da07441a6856d0ec622ec3da84cd161e2a2c15f86c514e906be0c781e103ba03640ad896d0be6035c31c83fb03b6074431e83ff035e2a4c37786c30d821aec0d88a751516031c0db8169057e02942668ce119e21ffc3f78c2919da1dc46748a950eb61d745ef41af83ba03640ad8a0701ae18e431583fb03b60fb40ef836b035e2a5441d87e5150204cc0878d370fde17d20d7c6a703c207740ad896d09ae0b2c40185f3140e07442b681af03ba17240d88a9686d703640ad81dd031e18ac1f687f90fee1cb41b58a9506de172454b8787036d0dbe06c8a0703c207740ad896d09ae17cc2fb436b8c560fb43fc81e103ba056c4b684d70596200c2f98a0703b607441fa863303be20ec3f28a8102662a3c08783411a5215843b287d71a5e3e1c0b441b783ba0fd431985c90b8a2a5c54681b38e2e1f5a0d7c8bb12021b8a0c7c1e103ba03640ad896d140e076c1ef83c7036606bc1e183c102a629d454086c310762a4c54a84d70056157206cc1db03ba0364577818f17c606dc1e383c302a61b0c5b641b783ba036454881db15de18f41ff818f17c61bbc0d88dfb0742175c35381df144a0dbc5f2856d069a0f740f089c701ae07440db81530bfa1fac49f894111762c3c26682bf17a21b145b641b78c7a0ffc37781e1138e076c57781d10d861b045b68bd1057e17ec266889e836b346c3b141b187ea18cc404418f83be0364512836f17ca15b41a683dd03ba2a440f089c703b62bbc0e883f50c660ffc16584d7023e37ec3ea87d70de6063c0a28399073a06340c88b9f16824b340168b2b03ce494413f418f83b62bbc0ee83c7063e054a0a2c1b109ae0b2c44f83e5031e064c0b58c0501a206b40a241b1859606c208fc2cb0ada0d341d0811f036306dc0da81b107ca05ac602836a823f0e842eb84d7059615b41a6889f0c4206cc0d782c501a2062c08f436f87ba03640ef8a2503ba2a440f089c703b62bbc06b863907f607441fa86330fce0dbc1a48341068a2cac5d68b9f0c9a20ec5f1815309ae17f430e87d70ee219446fd872d1792175c2b58ba88c3b077c51281dd1522076c57781d10e0a1c7c38e8bd91bf617442b38cce87bb03640ed8aef01ae07741fa86330ffa1ffc62a81531bf61e1c402436f81b220bc3f3836f03be28940ee8a9103c2271c0ed8aef01ae07441fa863307fe0f9493c8ceb02d6301430c92c710ce2f2430e8b2b005a21ec5ec83dd0fae37ec32585d70a5e08345f181e309ae19f406f8b4100ce0a1a30ec0d9105e1f9c1b7861c905f076c57781dd078e0f040a9883b17591f9e0ee80d91522076c57783f50c660e641d08b9f105e37ea30ec1df144a077454881e1138e07441f286190ca22f2230ccc0502d615ac46643dd8e0a1c6c6fd85d70f750dbe0f089c7058e0b2c595864d17c5036606b81e103b607440ee832101b205641ca898b06de185430e86190ace15842b5856d16162c3457c8b1307ba1f940a987e7107a2c3c16382cb1576193c588483d83b60d243288aba8fcf18e41fd81db128224cc3f4872d0ee21c1438d88948fcb18e431583fb07da1d042fad3210ee10f760ed81dd076e0ef4570883b02a50dbe0ed80d902b207844c583950642035c1fd81d103ba0fd41b78abb005a0b1c1a483dd02a617d4588880309ae1ecc1db8ae110762c4c3f292cd01be03fc4158adb24ce219c3b1823b0e0a26fa3f2c349058e00b40ed81dd07ea0ffc033806903162b140a48287107a078c434823a8f670d24163802d07ca1f9c0b5887e8beb07840ed898b03a218f41ff86ef0d821b0c58180c715a2133445483b9189237221eec321069207840ed815913160b1c016839503a218f41ff87fd077a1f9c58783e5031625040b580df0c2e135c3f58b110d4e1bba1b7c1db01b205640f0898b0642035c0e881dd07ea18cc3d9836f07ba0d041a6834515c22c4c56d864d1622135c41d81530fca1cb43a28b0d0bea1fa449f88bb141620be38e87d68fcb076c0ee81591076054c0f0898b09ae0e5431c81d1105e4a545058b150f3e1c1470c87bb125e24c447e88bb0fca373a41dc6390c560fb43a1932125290dbe06c815903b6035c0ee836f07720edc1de8ad115c2054c0fe86c3162229cc58a883b0d922a7431583ed0a661fd254ec7ef150719d4702483b8c560ffc1f6883a94e70fd431987d511a30c7c3eb483b8ff21fdc15986f90cda1e8a361c63d07fe1b0c377436f81b205643d981e103b6262c06b81d103ba0fd431e863307fe0dbc16182bf05962b145688b11101a1bbc32786a70d8a1b0c57c8b0302a634c426a85f90faa1fac5058c2086df03640ac87b303c2076c4c583950642074467583e5107605ac4668af906de194458948958f762c521b7c0d902b2076c19081e1131607443d9839519d6))) (q (ReplayFast.packedGroup 6 0x74444e889f126a0d041a687e9148e29643969294835f077406c80db02be076c0ae81af148a18cc1fa87d714b60e5c2e4819d03c2258408a8a5709ae0b2c40181df13e2035c31581d10c7a0ffc1f687f90fee076437c87a311ba2384335866d258e20b43de867b0cfa2934562848d04fe019c0f380df005a28fa0d7c0db03b603640af815d03ba18cc1fa87d714b60e5c2e4819d03c2258408a8a5709ae0b2c40181df13e218ac0e883ed068a06bc3fc872d03b2237c44f9267076e0d1c523883b14b107660ee81db03be27c42b0856d14a61f9452c41af81b2036c0af81db03ba057431983f50fae296c08a8a5701ae1e7c54140d1833a077406c80db02be07840ed815d12c2045452b84d70596200c0ef89f101ae074438280d114b617241cb87bb126222ec2b385610ada29445298a590e3e1f945228153068a13ea068c705033a077406c80db02be07840ed815d12c2045452b84d71006077c4f881d101a21c743908a5914a20d342b685c513ad034631983f50faa06740ee80d901b6057c0f081db02ba258408a8a570596200c0ef89f101ae074431e83ff07da29141c88345035e054c69883bd0cd619b41f28b0f02d625043f586ab14860adc04f80d100ce12341418a4d00da2b120d7c63307ea1f5437987870c85067606c80db02be07740ed815d0c560fb42f685f10b1a162c2f78a5302a6293c10581dd01b2036c0ae815f03b60fd4319819d072e0e4452d8a450e321f5a0cec0db01b2057c0ae81db03ba17c40a985ef149e1b3452183b90d4e077c4f885ed14a61f9452c834d03c2258408a8a57027f135c16581d1245d045606c80db02ba057c0ed81dd0c7a0ffc37781150be217bc0a986c1149d045606c80db02be057409f811503b6077431e83ff0dde06c452d83970b921ffc0f0896103be27c406b81d11176237c498886b114e1eec0ce8a4b005e10a20cec70503b6077431e83ff0dde06c452d81e112c2077c4f883fb07ea192c3278a59147e1c2c01682c7047626fc522413f83b6077c0ee89f10ad615b4525864b14b1045606d81db01b2057c0ae81dd0c7a0ffc37781b114b60e5c3ff86a703c225840ef89f101ae074430b84cd09aa293c525818f0d8a192c0a98a4314b20ef415f834d2471036e06c80d703c2076c0e881dd07ea18f431983ff140e0454524898506de04fc54a834d01b6185c26b84cd15e22ba4377818f0d8a202c3538153159a05a41e282bf074248e206dc0d9140e04fc54a856d069a0dbc0ed81dd022a29242e581e1130a035c0e8863d07fe036c0a985f11176188449f82c50c36067437786a70fd60f7c46683dd15ca00b43278ab8833b0364503813f152a15b40e881db03ba045452485cb06de036c0a985f11176240448b834d03c2261457887630c8a2ffa06dc0d9140e04fc54a81db03ba045452485cb0c5607441f6819d01b61fe439681d881b70dbc06c8a07027e2a542b681db03ba045452485cb03a20674310861b058a22ec48b834d03c226142ae8ae90a2a1b0c0d88acd0ec605a415f80a90e12233406d8aeb035e2b9228ac1db022a1a9c1b780d9140e04fc54a856d03ba29242e581d1033a22ec48085148abb1a9c1b780d9140e04fc54a856d03b6077408a8a490b9607440ce88bb1202063c28acaf115e61b8a1eec61b058a22220d9c7ef0c7218ac1fa86330aa6156c37f80f70f4606cc284420b8ff21fdc3a3820b078319ac321420b8c5618f425e85451bb5067608a81db01b217bc574818f15e617b45768a07027e2a542b6834d03c226140ee8a490c560fd431e863307da06743fc87f70e5a1d1c3b089170c322b9420e91bf0cd606d62b287d70f45067608a8af303b62bc406c8a07027e2a542b6834d03ba29242e581e1130a035c35381b11b9e05a448088f9074205ac96381b50a5e1c14384870b0cf619f45758ad915ce0674562418f8c7a0ffc36086ee827f0dbc0ed811501b207740c7820b027e17b42f88aed0fca054a1b7c1db022a035c0ee83f50c661ff43ff8c5502a6234457a420b83b604540ee80d9140e035c2b385610ad62bac5768ae50fca054c0d7864b15e6076c57887e5031e07844c2862b07ea18f431983ff07da077c3288ab9005a0d2406f882b02d6219c480820b041a1b8c0fb81e30d4e1aac3548acd15d20acc20e933f097a19bc5bb8d3108c60a1c644808f008d06be0ed81e1130a0774524806b080e2b9a0c7c1db03c2261426b84d515e2192c572413f81b2076c0ee81151492172c0f08985140e074445d88dd0c4224c4435923111ca0b1430d813f15e219343258ab915ca0b1c1a488cc827f03640ed81dd022a29242e581e1130a281c06b83f50c661b64165813f0e0a1f5c0b4852f0cf619f45738ac5031e2bac0ce8ad9068a23342038ae4833b076c0f0898507f60fd40ce806701be00b418a81e7157106761fa83ff050e079c2038656831f076c0f0898503ba29241fa83ff02021c540ce8ad900ce0a1c0f181e7157200b41a4820c827f076c0ee8a4907ea18cc8e88af50fae1c6c57581010a29045606c8a0703c2076c0e881dd07ea18cc0ad85f312da06bc0a987fd022a2a4c26b813f0faa1f5c69887050cd6063c54a871b0e3a2a3453e85c50ace040c46e8d0911ca164c289418f83ba03640ad81150be6076c0d781530ffa18cc1fa813f0fae1c14503834d0ada) (q (ReplayFast.packedGroup 6 0x7841fa86330ee61de43ea89d481b71d9432940d783b607740c080d11aa2035c0f0863d0c6606c424640d783b607740c080d101ae35443378b3901b634f41518ccb035e2d3c00a8c6481b70ffc3378b3900c60fb40fb82b923d2009c6a240d78cde2ce45d881db03ba060406884ab054a35140138d3c817b036c08a80d7017906c65fb81af8c8e34e206bc7870c660fd440240bd81ae06bc1ca811501b602f40ed81dd030203446a8862b03c20fb40d88d550ff21be43d1866b0cda35246a081b5041619ec11d8ccb063e0dae02891fd091e06746ec431f83b60fd431e863307fe12341418ac0847712641478dd8841718ac0f081db07ea18f41ff8b15131a2b242e5828300ce214c04f849909862c1a0dac39503c2076c1ff83ed0cfa08c412d8b15131a2b542e58853013e0ada0d8c0db03b607740c080d11aa219943d186f31ef506be06d81af0cca14cc0d881af81ae076c57785cb03c2261408a80db017a07740c080d11aa218ac31e863307da35543fc818f0cd619b43c38d491a822bd41d0867b0cfa2b9c432848d0932019c429418f8df20fd431981b4822b036c05e80d701a2076c0ee818107ea18cc0db8d310f3e3554335866d022a2bdc35581af159904560ed81dd0302034405e80db036e35541fa86331a6219b433580d703c20ffc1f68395031e172c08a898f04160adc04f885300ce01a41418aca841735040ed83f507fe2b5c14682311a7a2b2c8fd827e822b35046a48d51022a35520d7cd550d5235046a481e103b60ffc1f682b7041626248fe8051192e4cec0d7420b87fe0fb4159863307ea1f5c32086d90c5618f425e842f24ea194c0fe871d05ed06be0348b90831f35446aa8d411a92076c58b81158d561aa46be40db81a2076c0ee81810c560fb46af80db022a1fdc09fc13f0ef21ddc58b413f994a2bba08ac1db03ba06040688d5f1aa2036c3d48d590c560fb408a818f15de2b343ba813f15ed063e31581db07da1de43bb8ad1162e04fe3fa86c90ac904560ed81dd030203446af8d5101b61ea46ac862b03c20fb409f87790eee262c58b80d90fea0454581413f83b607740c080d11abe354406d87a91ab218ac0f083ed15de26143ba80d915ee2ba43fa81158d8e159206dc1db03ba06040688d5f0c660fd43ea80bd01ae18ac1fd83ff07da2c5457a877b072a2c7c3fb87f50d4e036c08a83b9076e0da456a8ae31a821b343a6870f1762228c2c88d48822b076c0f0813f1319036e0ef81db141e0d041a68ae310762c7206cc28903c2076c24780da817b03440ed81dd030207841fa863d0c660ffc05e87d51abe03643778115162a2bd44c6877b163e1b0c360831f01b62b5208ac3ff0c7a076c31983f5017a1f5406881dd0302357c06c86ef1aa218ac1f687a91ab2063c5778775022a2bda0c7c62b03b60fb43bc8777162e04563fa86bb0ac903665788b110ef22c6205ec1db03ba06040688d5107da045405e87d901b20a243618b050d9a0f8c6aa823b0df21e9c35b87a311e623d4335866d101e20446a48d4117ae111206cc0bd022a076c06c8acf031e2b4a06cc0bd022a035c06881db03ba06041fa863303be06bc06c831f141a2c6410587d6868f040467c431f83b61b040d88b06835f02f408a80d103b607740c0862b03c20fd431e83ff07da1bbc3fc8af1160a1be411d87a70f4619ac33684c3035e350211dc1db0c7a0ffc377823a858b026464b40bd822a03440ed81dd030218ac0f083f50c7a18cc1ff81b71a621bbc6aa866b0cda2bc45828d41098602f456981af818208c40288283158d02f66a481e103ba0a2405e886108ce4cf499d411581a2076c0ee818107ea18f431983ff07da123c0d782c5036e34c43778d550cd619b45888b1b0d5e35245698443056e045457f42c5891e07840ed863d07fe0b1437786c3018e332c18f898d01522b5218fc3f50c66201a162c1db04770fd431988d11631036e06380da84171c6456e81d981fe33e20d7c48f01a2076c0ee81810c5618f431983ff07da1e9c3cf80d90dde35543fc8b110df21e8c3358d490886126457f8ccb022b224c24640d98f4e1ec206bc0d103b607740c081e10c7a0ffc5248a5512c2035c52b86ef0362296c3bc8d5f0f3e1b0c360811481af076c0ee8a55149206040688d510c5618f431983ed01ae355406c8a5b0ef219ec33e8d5f149a29043cf87f90df21e8c335866d1a9212346a0807f035e123c24c91fd199506be31581e103b6077431e8a4f1bb2130c0cec289018103660ed81dd030203446a880d71aaa0fd431987d50fae0c7c52e8d310d561aa4335866d1a9235f46a040d783ba076c068818101ae036452d41159486031c52780db8152332a06cc63307ea1f5433287d703ba076c0ef89f10e321c5c5228a51020633e206bc1db03ba2954524818101a21e9c3bc87b11abd03460f081db03ba035c06c80db02be05744b0811514ae0b2c26b819d01a21a9c0d78153077a0daa0d7c0d10d4e06740ee80d901b6057c0f081db02ba258408a8a5709ae200c0e883f50c6607646e78901117617242e28a5b14a21f543eb87870e2d03460ce81dd01b2036c0af81e103b605744b0811514ae135c165880303be27c406b83f50c6603443eb8a5b0b920e5c0d781530f3e0ef4702867b149a082c2b3856b14a2101c525420b83b6077c0ee89f10c72) (ReplayFast.packedGroup 6 0x27ac3bb89e901a220c41a389de81a3077c0f0895b03ba25e40ed818103b226f205ec0fd252620c4284407f83b607740c081e107ea18cc0688d5101ae35040d7807f04ae34e408b863d03ba082c0f0807f049e076c0c080d11aa2035c6a082571a72003c04980571a9201443158111036e077403f820b03c2076c0c080d11aa2035c6a0825900ce06bc05e81df13b2270c4b989550be60eec2e581148223076c0ee818101a2082c03f824f03c2354406b8d4104ae34e4007809300a2332c02b8d4909320edc6aa407f8416019c0d780d7017a076c0ee818101a2354462681e103a20fd41ff81df036a09fc03f8467243e015c0288d49199611a423581b312f2256c4e38111072a0eec1b5819b13b2213491885fb092e2cb446e8d450376204c0a08c64836701fc23380d707ea0ffc0da827f01a2076c0ee81811aa2082c90f80571a9230440d7862b07f6078431983ed088606cc3b985910faa228c0c7851f0fee1fd46ac86fd0f52190c36389da836703440ed81dd0302082c06b83f507fe06d413f807f08ce487c02b8d49088635442358067035e02f40f081df1abe0dac4b989550366270a1b5c0d707ea0ffc0da827f01a2076c0ee818100fe35441058467243e015c6a480511a8218ac31e81b78772130a0d9c3bb0be60e5408ac19b109a2cb408681ba80ff06bc06881db03ba06040f0807f1382274c08a897106e2357a03fc0d707ea0ffc0da827f035e03440ed81dd03020784319807f022f1f546af8111022e063e0c787790eea272a0c7c9c90ef627ba08bc11101a2076c0ee81811abe18cc1fa87d50c560fb43fb87f50dfa06bc06881db03ba06046a8863903c218cc0ef818f1ab21ea44be895d022e33e4292810113c1063e1fd83f507fe0fb432186671a921644451851f0e461f94281411181a2076c0ee81811abe18cc1fa87d5035e35440f089c713d21ddc3d489eb1ab21bdc18889b310761c9203fc1b5041601fc08881b706d618ac1f6866b08ca06cc0c787f8836719ac0d781e101a2076c0ee818107f60fd431983ff07da1fbc2558d5d1a8a06cc94289e30fae14a43d186ff11450dae08881b7036a082c03f80d703b607740c080d11aa235046a48447116a2044119836f06d635521eec1db03c203021b7c28903c2076c11d80c1199506de0d780d103b607740c080d71a8207841fa863d0c660ffc0db8d3113d61bbc6aa866b07be279a088c773036a082c06b83f507fe09fc03381af03b607740c080d11aa2350405e81e10c6604444b6823506de0f7443683a1036e34c44e588eb0d0e355433583df972235221eec1e103ba25b43b983f50c660dbc1d088d113910dbe0f081dd12da172c0ef894f0be618e4319819b109a234c2cc84ed19f203fc08089b9138a0c442924111817a1dcc1058067035e03440ee81e103be0eec088836f1285044610580d103b607740c081e1022216246a4411181ae0fd41ff81b504fe06bc06881db03ba06041fd81e10c660fb41b883dd022217242e2858512fa25d4451851f0fad0f760f081dd07ea18cc1cb839112fa25a418887d682230dc405e83bb0be61dcc068888f017a0eec0d780d103b607740c080d71a823544626862b03c2074431e83ff07da13b40888b2d07ba1bbc6aa897b04762e4436d86dd268a25fc44e896b0ff215843a6897687bb076c0ee818101a2354406b8d4107731a9c1dbc1b706d71fbc0438d5c822306bc06881db03ba060406b8d41017a18e431581e1037a06ec11d810b022235541b5897686e302f41dd87730416019c068836f8b960e540cd884d111a0dc20dac20b00ce06bc06881db03ba060406b8d41017a18e431581e103be02644a48999134a259423383bb0be606d42e5839503361dcc4268b2d11a606f40dd859b0b3208ec085811109da35544d1836b836e1fbc2ab420b835e03440ed81dd0302035c6a08d5103c20fd431e863307fe325c141825b0416123499d899c8417076c0ee818101a206bc06b83ff07ea0a0c6a88d41192e096c0f08999134a06d43b98965072a172c05e85f3077611042cd88d911220dc20dac1e107ea18cc3ea8d5f0ef2269a0d7c0d103b607740c080d7017a06bc0da8d49041601741b7420b88ce07840ee83f50c660ffc1f6846308be19ac33387d51abe2fe49358d411aa207840ee83f507fe325c141806b04b602e4535877514dd06d623381e103ba110499d8011012a10440288ccb085e00846a241af83b607740c080d11aa2035c6a080bd03c206bc127825704b634e464b800f012601441b741af81a2076c0ee818101ae350405e81e10c7a18cc0d781b51a921234559836b199506d60ee80d703c20fd41ff81b50b120a0a0dac1af03b607740c080d11aa20c7c1db820b0772077c0da8a108773077c508800d081231940178b3e876f077c50d83b7001a1024632802f16890ede0ef8a1b036b06d40158c6486df0284665431f83c207742c4420b817a17cc1dd844103b607740c080d11aa2035c6a0820b199606f402e885910ba47a446a882d1a8a0c7c0ce823310da23ac34382cb09ae006c06e419d80ba07840ed819c863f17243bc859a841703440ed81dd0302325c6a880cd18ca00340dac6471a7206c611481f0835f03440ed81dd030206bc6a840d783b607740c080d11aa2035c0d7c6471a72004c208844f085e319400d8d44822b)))) (q (q (ReplayFast.packedGroup 6 0x76c0ee81811abe03646ae862b07da1fd403f80b91a82198c0f0863d08de332c09f8289167202f46aa84c30fb6063c584413f80fe076c0ee818101723504331846f0c560fb406c87f5027e0a9405e413f83b607740c08ccb0c560fb406c87f51aba01fc05c8d411772325c6af81e10c7a35543ed818f154223cc407813f1a92130c22289dd00d62a920c7c48f09322ec46a4414183b607740c080b91a82078400f8ccb00b6386c0ed81dd030202e46a0807f0cc6016c125826b1a72357c06c8d5d262a3554126828902824c5c6a44141954223cc40783fb07ea0ffc1f68449088a164432484671146356437a9206827f076c0ee818100fe02e46a0866300c64c5a06cc1db03ba060405c8d4100fe198c91240d7804a3512068c1e103b62c0c4ec80a516f502e605c80d700fe18ac1f680d1037a1fd2068c07f017b197437386d08173035c0ed81dd0302357c31583f50c660fb43fb80bd01a21f4c09f80b9028211343bd80d88283355431583fb03c2076c1fa863d07fe0fb41478ccb018e06746a484bd0182164400288a30df6151428540b983b607740c08d551aba1f6c05c80d9889a1de45cd40b983b607740c08d551aba1f6c11783fb03c20fd41ff83ed01b20a3c1468ccb1a7a06746a48205018208042c88317000a01444518c970e06142c17d85271b061cec05c923e827f076c0ee81811ab2355431c83fb027e35743b887db187a1c1c61f413f83b607740c08d5903b607740c08d550dfa04fc5c78b17051a06d419a8d3c827f076c0ee81811aaa04fc1478b6a827f076c0ee81811aaa1f843f18c4d03a2077c09f844d15de28945f382bf051a1eb49a28d3d066a2eb209fc1db03ba06046aa807f0eee2e3411886ab130e30dc346922481af08bc0ed81dd0302357c1fa863307fe0fb40cd80bd01a21f4c0a080d70ef6063c6aa82b70fb6027c09f418f87ea18cc0cd80d10fa605040ed81dd0302357c05e80d70ef61ddc03f863907f619740c78c3b244a1dc20c7c6a707ea18cc0cd80d10fa605040ed81dd0302357c05e80d70ef6077c3bb8a3706ca0da4626807f0ce607441a68199186e0b2c26b922d031d0666373807e827f06646ae40d786ca0da40ed81dd03023564117863907f604fc3b880d70ef21c1c61e40d783b607740c08d5d189a01fc31c862b07f607840e883f507fe0fb40ef8c3f147a2ad458f8c450b9617cc2b6834d01ae1c0c45185911a9206bc15b805d23ce205c6a241af8ce61a9c37381af1885035e1ff83ed03b2077c51e8c4d03a207dc06b84ff03fa2ccc01682c7113104fe03f81db03ba060437e813f187e06dc1ff83ed03b104fe37e807f03b60ffc1f68779027e06d419a81d99bc60aca0dac1df1472076c0ee818105fa2f0407a810f1a2505060ed81dd0302357c0cd80d107ea18cc3e9822f00fe0ffc1f6814117d22fcc0da86fd037a0acc0dbc33509fe035a0dacd590c720fec3b881b68283076c0ee81811abe066c0688d5907ea18cc3e980bd0c720fec0a08d5d0ee21f6c3ee81d90eea06d2105c4b3253907660ed81dd03023554626807f0ce607440ef8be7152e289c5f785cb0ada06bc3738bea8283076c0ee81811abe066c06883f50c661f4c05e822f189a01fc0e883ff07da077c37e81d90be21dd454b8a2715ea0f1c0de82b70566027c912833502822ebc161839d26890766117807f07fe0fb40cc809f056e06f632e9224836f1c1c5f8419b8c560fb43fb87f50d9248920ccc72d045e076c0ee81811abe0fd431983ff07da077c3ec80bd01a21f4c0cc83690eee28dc58a85fd037a216c42f888b127e1fb435382b303ee0cd45df8341063906660ed81dd0302356403f86390c66077c5778a91144a2f9c1e385fd0bae1eb40de8859246206640cd810100d201ac5ec8b4117961494349808a836b2f9c3838be481a31bdc06841b39aea1ae20c7c2cb0dc103460c7807f017a076c0ee8181036a06cc321868b0d1a03445a041b5831e01fc05e81db03ba06046af8de3045e0d940ed81dd030206dc3bb807f07fe0fb46aa87db036a35743b28751066a34f4159828d171a1a2432141b780fe1c140ed81dd0302313433983f507fe077c51c8ab10c8606dc61f85d70e661efc07f8931174e15a4188819b00ce01a413e8b5c836f01fc0ed81dd0302078434786911802026405c8c96836b076c0ee81811aaa06cc3bb87db1aba190c0ed81dd0302355403f81b7036a08c43558b590d2230da0dbc1db03ba060403f86611a920784223844908ce1aa461b8aab0d2201ac16241b5845e076c0ee818107f60fd41ff83ed116222d44608811046606d4159833509fe1d5c5be88a2836b093c03f81db03ba06040f08b8d14f61a3c03482c4836701fc0ed81dd03022fa45f186430cc219746a48d550d561aa490a41af8596135c478418f83b607740c08d5f0dee01fc0c780d787f60fd41ff83ed01ad063e07e851f0a11050603f81db03ba06041fd83f507fe0fb4330865d1a9235542c88235114621bc07e84ff120a142c18b83350a4e357408bc7db0e750456330811180ae120423140d1849e07840ee8099192e01b40348a88817b076c0ee81811abe07841fa863301a2063c3e986f700fe0fd40ed81dd0302357c0f080d1031e0fec1ff83ed017a035e4518591196e3522068c1db03ba06046af81e107ea077c4bc895b138e) (q (ReplayFast.packedGroup 6 0x1fda06fc1db03be07744f88a59069a15b4382876303ba07840ed89610ce6243c48a92c711fa044452d869517fe295a06ac02f00fe036438280b90ce607840ee8a07152a15b41a680d512da037c0818a890ec6243c48a92c711fa2ffc549869502d204462e487b68207076c0ee8a490be607844b68a07069a15b440081d109a2171c4eb40df83b6077406a8a490be607844b680b9140e00bc54a834d0ada200406c870503a2161c06f8a8909a2275a06fc0b90b0e076c0ee80d5149217cc0f0896d140e00bc54a856d10020364382807f0ce6074406f890f122e4b1c45d84d715261a5434c8169251a1efa06fc0b9140e00bc54a834d0ada233c06c40d58172281c0178a95069a15b4400807f0ce607840ed81d102b6172c4c280d502d2037c2cb858f02062b9c34a8af109ae0d0c5ff410389a201ac46e88b708e1037e0ed81e1130a01fc06c93090e0a02e433981dd0ec6245447e8bff15e21a5434b809915ce2b140368cbe81ab02e4503802f152a0d342b6807f01b21c1433988e6805f01fc06c93090172076c0ee802f01be281c081815b036e054c06a934102222bac0808d108223076c38f8ad901fe344206ac1db03ba02e403f930901be040c0ad81b702a617c43fe81e1130a172c503870503a21c6c38e8aeb15b2159c080834501a9040e05c80df140e01fc98487050ce607840ed81d103ba25b452481b70be6054c3fe811f0e361c745468a7d0b8a159c1a2810301ab34442cb85951a12144c330811111962394647861b11ba03540a4411f83b6077452483c70be607844b68a0703be05a49a085c90f6e249c497893511fa1fa43f5872d0d4e2ffc549864d0c96083453040df80fe4c2438280b90ce607840ed81dd03be05740af896113e206dc0a9877b0be20ef406f8a5b072e1ee4493892f126a23f43f487eb0e5a1a9c5ff8a570c9a192c1068a3e81bf076c0ef81dd13e21c6c38e8a51148a040c688402f80fe036498480b90ce618ac0f081db03ba0fb4017832101be0644401811f0fea054c1de825912f20b2c5ff8193120623e49638231072e0e440ec8aae84b3200c05c83210e0a01fc33981e103b607440ac839513160b2c5ff890311f22c3c963834515b61c740f28a0b0f7d08c638281d103ba1ee45878aaf068a076638e8a7e8327076c0ee80b900fe4c240db815314aa0eec190870503a20d9c9a1871b0e3a2a9c53f8345020649e4930830481bf00bc03f80d926121d9406f419183b6077455581591621037e0ed81dd017218ac1f687f502a60c8403f81e103be1b9c326864b009e037c0ec802d0062273a06fc1db03ba298c0ac8aba805f01fc06c93090172076c0ee81b702a600bc5f18765046100be0ed8aef03ba02e403f80d9261206dc0a985fd0ffa20bc0f089c703be2894548867303a20b2c26b8bff1202240c0b58191165619445e4802f0ad6037c0c988ba832300b41a480df03222c3a118c1e1138e077c512807f0dce19343258b2b041b013c01681d99912321c3ed8c82836f18ac1f681b58fee1fd409fc65d0ac9047e3b280d987f60fd431983ff07da04fc3e9811f0c9206dc0f287070e2606740da888701b20c545cf40d987f618e43b880b900fe076c0ee934306da054c6b387430e7a198c06c419d817206745f241b5823e0fd4319813f0fa606dc0f287130ffe192405c807f03c2076c0e881dd03be06d40a981d9152228944e3882f173e0e841068b2b0ca208a41188bc9005e3222106c2c7005a0d2444d8869041908c60f089c703ba2a440f286510c9a079c5e48be3130e1354034826083b3076c0ee80b900fe04fc1fa86330fa606d40a9934303b106d61fd86390ee218ac1f681b483b30fec31c87710e5a0fd4319813f0fa606dc0f287ff017201fc31581db03ba0fb40de80130fee07640a941e58172076c0ee81e483b30ef405c832100fe19cc0f081db03a20e5c0ec8159141614bc4c58927125e24d447e87e917fe185430b8b110f66193455d41d9817201fc33981e103b607744bc8a550bfa1fa449c893d258e23f43de8bff0ba62aac5b0864d0d3207c20dbc11f07ea18cc09f87d3017201fc33986390c560fec0ed81dd07da06dc3d5815d02be296c1cb85c90e0e1ef452c89270ee224d439681bd0fee054c2f883bd0fd106de08f864907ea18cc09f87d3017201fc31c83fb07fe0fb40b48707152a1dc40db888707f618e43b881bd244a0764981844f085e322400d8dd683b3198c6de8e0f002607741ff83ed0d2612240f88cbf042a369c159828d1a22062c53a41b7817201fc31581db03ba0fb49a08153036b1fdc39e8de2823f04fc70b83f50c661f4c05c807f0ce618ac0f081db03ba0fb408f86610cc619746f28db70fee165c1b681531522271c5f383a10bae1efc49788fd17fe2f8c346868b130e02640348cb8823f04fc70b80b90c56076c0ee83ed023e1fdc70481530fb64894709411f9c2e314c1fa86330fa602e403f86390c560fec0f081db03a207741f681df0dce190c37e87030fea1dc46fa81530b2a4d0c5f18be515de2a4451289c7023e2f9a0d7c495179d06760ed81dd0f5d066e2958be08333076c0ef8003025d063e02b8462827f1c0409f40b980fe02e40a0c701249904fe03f865f0f461e9432f85ea81b30fec1fa82f705fa0014125826b062902e60ed81dd030202e40a08d3c8173) (ReplayFast.packedGroup 6 0x101e1528669080d0efe37887b8837f1fb40df83bf12811ee63b287268f6f03d47ce47b584d207d23a7c7650e9d0966114843704b2157a094c12904051ece001821504060b8c0f947b18eca07d40c9c72703261c923d7c70124a1096612c86588f5b47ec10a81f31b0207c23d5ce0b00751ea625c82af11ae30ba0d4c2a3080d05c60d481708b0b199c2c247958cd647e23c4c0f501f23fea3bdc0f91ffd1de607a80f91fe91dd607e90588ec303f482547198a4e30d20d4c4b90552221409381a882e305c438c475d896e12940b7475b8a9612dc21241b5836a012a3a6c593118a22d467d88fe8e9716dc2314747802e38a23a1c3b30f391cf6070809482e30b1c15484b902e206a2399c43719b91c76461890a899b0b14266471b895a0b146774719800a12e41638885055203241e6931c8d57001425986aa8e2b26d40d444cd9b4a12b421084cd08491c1e07e87068e27143c27a470f88da47c4385c827088d1c262338a288833106447f407584b601d2383c0f520211b8e12d82348dc303d482b46dd81ea40ca36dc60f03951b363f787a48d8f20cc8f946c383460e9c1d8c3b104951b0616382a9096623a235cc01b004a395a35bc02719351aae3558464826f0cac10240cb826e032c02446ab858e0aa44da80c88d370e24125419d833a012a34bc6230c5e12f233bc677008d1a4e00d8691804a3942344c33517791a1e19a87528cfb0cd4102467b87ae072a33bc14d02a215fc02545e98126025c2f492888c77180498246378a8e108a310c38d05f9187e23284610bfe176c2de461d8126349c04d455f8006157a30dc1dd03c2024a30cc3a303c9185e23086010b79185619a81fe8bef0cdc95845f587a200ea2f8c6350ab517be1ec87508bdb0f2409e45d5895236d22e9c21f040517261e485c88b9b119498689ec86530ca45f682028b930f2c10245c786a605422e2c0950762025a2e1c3d7039d170629a84350845166e1ec87f68b3317743e7458b81fa162a2c7c593088d163615282008b170cd417c4587843e01322c2c4ab0ad71194673846082930ccc0a4456981fa0be22b3c36d2395158621a853b0845157616682b88a6717642f084628a5f0e240ec45158b620d8451d84648a27160c1db44ff870e300a27dc551084513462de802e899b2e9423244718312093c04d403d8cc600f2235c3c91c05067e029819e88d3015c99a444d80c63272221c3cb18f110a603188a0880f2e5c10243e599e611820afc4d902bd057637a815c87c70d446ef43df88f64a3a1e3c2a104010ef65d0820487770a6468643b98cc24c5a1dbc7030ba90e860108dc2873310f495242eb80060baa1cbc05d23cd0e5607b91da87271bdc940439180ae4aa21b8c65d0c6d0dbe5cc8c2e86d717fc30f4367859a20321b2c65d0c750d8633589d08693016c515434781ea2d5a1a2c05b14110d0e335874a86831be491943218dee26ca18ec3871bf10c1602f8b6e832b19bc0ca410381ea040a03fc3cf00fd0c0e1e9931e858f016c98a42c580ba47a2161c3db25950afe5a78d8c84c3017c5a8425f81fa2cc212cc361103108c62f38862841b19bc59c40458afe01120f2c70309fd07663819292836f07c4000824a836b001c02480f3033b0d740a8419580c6118a0c9c3b30323178c3ea418d85fa05a61d1831482bf136c208415d8a3e141c0acc0030825054e1b992ba829303d417c41458b86188c2e0411f874a0fac1be827c82230cf410241038dfa0cdc17c40df8dee1c9a06cc5dd0fa5035616682b081a70ea43c487d28173003c13d81f080ff1e5430187f6805f02e403f81e103b607440ee81df01b21c14984802f01aa067440080df02062bbc51289c7036e15b40a985fd02220e741cc8195031a0e845a08b9f17ce1c8434d8bd91796034c2e6411181aa076c0818aef03ba02e403f80d9261206dc0a983c7005e06740ef8a25069a15b40f089c710021c140e8811116820b0c96c411181aa040c0e880b903b62bbc0f089c701be077c512802f033a20041a681dd00fe036498481b702a60f1c2b6814517c617f438286730d2e1a640f28bcb0bae1efc2688c748207037c01780d5033a01fc06c8705017219cc190856d069a040c47381e4820702e406a81d100fe19cc017819d01be0e54190834d03c2076c0ac898b03ba036498481b702a60ef4081819110021a5434b8afd158a026403582c3197e226c1b6887d04bd040e40082cb09ae0c0a06fc02f01aa0674400807f01b24c2438280b903c2076c0e881dd03be2a444bc89ff14aa15b41a681b702a617f406f8393072e0e445358aaf14fe1a6c3908a9f154e4adc2e640df8206076c0ee80d514aa02e403f80d9261206dc0a985fd15220eec017819d03be27fc1a6856d03c225e440087050ce6074408882c30596037c535819103ca1a643dc8a9f258e13442e988dc822320040e892d88207076c0ee80b900fe036498480d5036e054c5488a55077600bc0ce81df13fe0d342b688010e0a07441b3934325b2037e0ee81e112f22a4405c807f05860b2c53586970321035603f80d9261202e431581db03ba0fb406a80df0ef606d40a940df817203540ae81db03be07740af89f1005e29641a6856d100207844b0807f01b24c2438286730c5607441f680df149a13442e38763122a245c47e88bb17fe17c452b81530dce))) (q (ReplayFast.packedGroup 6 0x9fa047c08f19092b1600f801d1a312aee00b8c7a9573008c6634ab5802a007c6364aaf8c5618cc32180770e0616f2556c4b305652a9601786390c56076c1fa863d07da2a92555c01f19bd2a9e6c980231a492a961c680f9033d2a8e31581e103b618f406080c3055e12f254fcd2d1a3a08ec6634a9d8c56076c0ee86330b7616e43cb817c952f18e431581db07ea18f431983ed0e021c0c2dc802f05e6067c1c64a95952a373466b823b1b552a565478a9380423352547ca8d19ca334414684951bb12a3624b823b1bb20a2c6cd4a8b8dfa0be2544c3cf07192a1e37b9226950717842924a818422080a53fc6070aad037e18880de933b1c0c07e83cd133929f61bf8059134529ee52a815094eb004c4ee8b7503e929ce6b2804e8c330cd430c858a94d70edc4ed856f0c0e156a3e8c33514c5178e3e887d70b3e178c4ed4a6780ba0322531c203059e0812530c65f2565297610b8a5b853a080252cc7d11aee20dc3ea48578ff2215c30483b694af0d642b44a558aea15ec2834a5385b603c2528cf651ed612547b14a4d8ade178c0b74a4b8cbe199470f4a4980a6015c2df4a4787a20f2c1f483e7062a1bdc17e4a4587a604c40e44a4386ee26da447ca43213a223c8be4a43948646442cb909e9487164c2c890a8947f0b4436a4a3d80ae001a51dc00b03e10b5e16b827c92ff13ac4bf4a3780aa09a41224a2b904220d24bdc6f7062225ea514c2d703e1289e99488be944b17942924a1b875a20a2507c3ad18cd20de28e89788bdb0d3c2f6469b8a1e20dc8f945f5869e1a6c2fa9236941b0cf4101417180b605c40034a0b8dee0bea504c2751039281e199820293ff10e432b49ef93de420c83c859120ed27be93185970b2a43ca4f6c34909ba06a4331816d04321bba4f5ccff0a5643ba4f4c66f0351279e99884c493c319bc031837d054209324eec01303e51fa63f491472116165c89947e98fd216542c890888fd31fa484a49db8e0603f428445cd8a6617324ecc44b254e4c1460849d789ba1b1497f444b8bb6112c2df49d580c619bc12449d38bb616fa4e8c31103dd273e07e89ce8aa31bf42a883370ead273e2a483370269269e4d3814493970d6c3a849c98012001a4e3c0f50651271634c92ee93871bf419a8756938303d45ca49bf83ca4ccc0ec49bd915a23b455043b180be0ec40be49b9891e225a4dac32506b204b24d9c5590aae15c421049a78b7a176c60649a583b226dc0a249a381f205f44cec3d305f92666133830d049619040fa800305f51b6e06086db018915a63818568931f0a1c331824c931b1bf417e498b8dfa1c043f94987866607fa4a0c38700be0912441c8831281261637e923a92ff0b7c076497d86fa0e243fa497b97260bea4bcc6f50a1125de1e882d302790d9e10a81ef06ce47ea29dc53b02aa04b24b8c6e712db1a8434e83b30bc61f4a4b5c6f50a3e141a2e6c56f0b9925762ec856f0bfe05ba49fc93f0825256e012901c92ab4c349488464929f0d3c1aa8724927f10545d28508927b181c261493b882610442b78c2c886710cc9278652927311f4208493389d24c6a046c08d18d522ee00788ba9263000c637438380b60e0a360c6670d8114563358514826f016c09b458b8df6162a34dc66d0d350f7e33083de925f003496f488b8dea2d523a5c0610e950dbe02f888a86930d241b748f385aa0ecc14141a98692016c0d4413785460d2409b88f2924f00747aa4917886e196248ac2150171243e27392ee920706e49688437043e181c32c85730aad0e0e33683828c7f015431f48fd8cc611ba47cc229001607ca47ac05b049523ce0b682a3116e2e2a478c6e706e20d9406a82b1165e0b3c0f748eb895a1092474c4ad0841133602e84cc91cf1f0492d47e381ea1f8a470c6e70ca5237e07a900e91bb03d481e48d980423cd246ac0f5208d234e07a902e91a3192482248cf81ea3e6a466c0272185232e1b1846e87070d24151846f02da09241c1821d16e91d2e335874a918b3ce40798f4a917707cc0fa821104e522de19d82ab040922a645491570cde45fa454c6630cc2454a451c4e31145166e10287510ea618242cd48a78cb2228e16e86ee9143006c74146ab8cde1aaa44fc5291ad1226e37891e091331bc43b28722912b198433386ee8f7f1efc14a88831265224e00c8e96900b44a46c588052189224637e923c911f16548c3477d8fb61df2175c66304d60bac321488d8dee48ea445c66304de0de412548898b261122443c31103e921fe30487f090fb1984264487b851a16541b6886d8fb621da435c3111c0d21a614483068ef703d43bd48678dce195a431c01f1ead218600c8ebe90bf005c745485d88ce202a42dc01f1ebd1f2e00a8e828e571f2c3954853802e3a0a426c0171d0120f614783069077164408b871d09ed157e00c8e6284b3193c352411d84b24b44114811d0abd20c610a81f0905f31b400f8c5a905b005c74d482b84d607c2413c023218d122e138848a903319247614817835a059a406c6492385201633188049017164c6ce858e9013168c23148078032399a402c003000a09ac6404803802a3a52400ce470fff005479a47e98b2644f23f3c0f520b91f9607a90228fc703e47fb47e18c121fda21ac4350ed6194a3eec0f520411ef607a8f988f7703d480546298bca18a23dcc0151c91) (q (ReplayFast.packedGroup 6 0x23ec0f68557084a123c2618ad5005e0d8c90c87fb05062b7c6f1865d040a1bdc06986c50d3a119c56d88650e612b6e66d801518ed2b563158633243216e20f6c0a304fe0fd41ff83ed01fa1c0c56a8201056e378c141800f03da001a56bc3fb07ea0ffc1f68d09242a340256ac0a3042a09fa567c499051e2a8247dc0a3068e09fc0f188fb16c6256600d8d1e91f709fc051834711f618e4315855b0c7a12fc5a7802518e6335c6e98d051b8a04e42968958952b005c68f4a9398ee04e468448fb84fe18e405183470c56156c1db8a930e0603f400388fb15292a7e54f8d22952b0ffc1f6820103da0ada47dc70304fe079c0ec88fb0c852a4e38183f507fe0fb400782831bc60adc8fd48f1842a07fa398ccd5002a31c21f0c01718e107b654a86428147028c0f68a9307c2000413f862b07ea18cc1ff81f324321fec2dc8283005e0ba46f143e184fe028c56781ed000a0f8431583f50c7a0ffc0f38731143e48645528a9d0506016432e84bf11e12b3e37b8a9509912b3619b812c958f119c4944ab99b1e361c6cb80871b452a4e1f0823b03c2076c315863d097a0ffc1f682b3018e29e20f6c70304fe028c002800107c207840ed81df03da04b417c81e7008e2a4c68c801718d92a4e0138d1f002e31ca47dc17b0f322a720f6c1e103b618ac31e83e101461c0c65d8a95097a0ffc1f682b3018e001412788fb0a162a4c1f680a303be076c002812f03c218ac31e83e1097a0ffc15980c70c6629243cc89b7157233440f68d9a957307840ed862b0c7a0f8425e83ff07da0acc0638ab903da009c6e64a958c560fd431983ff1bc619941418a4915492a4e54980270c5618f425e8d8f1b0e2b1c6cd4a938c5618f425e8dab1b822b1c6e648fb83c20ffc1f682b30c5618f41f084bd11f629e411dc01f0042362a06ac02719a1028e1f086390c5607840ed81df0476028c06a80c123fa1b2c07a812d025e0cdc65d855281ab0f8406a8a8d9b16009468c40d587c2009c0118d1e8147028c66d83e100423702051c27f07c20fb406a862b0c7a12fc54680a314f333440138cd68147028c24b8989803e362a051c24f131229e40518dd894f326bc233921f152926be0ed81dd14f20294527498983c2076c4d780ab13112a361f08a8c84770f84315863d097a47f411d8a8d952636aa11dc27f151a09ec315863d07c212f48fe83ff07da0acc12781e103ba24b411d8ac71b9a366c6728cb5092e0a2c5674ac784760ffc1f682b303c207745668ac719a232341468acf94f201ac4d74ac787fe0fb415981e103ba2b1c53c89af152b01ac547ce15193d08ee5478cd704763732546c27f07ea0ffc141800f03c2077404a84670c5618f41f084bd23fa093c5468a951b5d2a365678dcd1bc22a346724acf925a08ec5478cd6925b363c00f8cda87c307840ed83f507fe0fb4567828307c2014456c922087c324b454e83e124322b6c6724acf925a050454ec62b07ea18cc1f68ad6925b0f840ed83f507fe077c07c8add15aa24b4141865d1bc6486491287030dee2b7c54e812d00b22b3c66d8cc319e2337c5708ce8925b09fc12786390c5607840ed81dd0c7a003c02991eb012a067c0be8cd5125a336a56ec0f907c209fc12786390c5607840ed81dd07ea18f41ff83ed013e035400f8d8f1b0e366c5718283001e014c04a8add033d2b8e1f683f507fe0fec925862b0cba378c90c92250e061bdc3fa8da71b26367c0d28ae18a1e123c66c4adf8c5618cc90c8de30b720bbc0174add82fa24b6233892c95b7007c6cd4ad983c2076c25c80c295ab07840ed83ff07da0acc672805901812a7631581db03ba18cc0bf85b9153a49323fdc62b0c6616e455243e18c560fd431983ff07da2b541f0805100b20a0c3fd87030c86197c56bc38d0b7e00ba3fdcad507c201641ff83ed07ea0144141862b0c6616ec017814107190f8656a8005049e0f8413f86a70c56076c31e81df098633546688cc3051a008c1198cc710de21d440a87fb025e04b448288c319be33b4293831709e61ce4286850f0eb2037c6744ad587c209fc1ff83ed0d4e0acc0f081db018233440118cc701ea2b4e009800687c318ac353863d013e130c1f087fb15892a5e92682828f231e4c3c8802e87c318ac31e86a7013e130c54b83e125de1a343218acf8c7218ac381855708492a5e315863d0d4e027c26183ff07da0acc0ed81df102a03d409681ed0e62287c0688a970716007c6c78d930b22369a54bc01f1b1e364c2c98d3c943f18ac31985bb071616e2398c62b0c6600bc4db85b883db2b1c13f824f03c2077c0f681e7008e2a5c1198875101e0b8400f802f1b1e160c48443e187da18ac35387f9158e18f404f84c307fe0acc13f824f0c720fec0f081db03ba077c19f83e1143e26bc53c8acf17062d940878d23153e34cc233806b0e621f6c6498b7f1a6e22e46f88770958f0fec1fa83ff07da2b5254bc62b0c7a1a9c04f84c307fe0fb415983fb07ea36bc638911509320a4c569427f83c207741fa83ff04fe09f45638011012a014c5648a9724990f861fd83ed067e07840ed849907c237a46f68b6895ab0a3c149911495a707840ef8a1f135e00b45914ad1887e1c3245cc1e103ba001491540d183c2076c45c80d0959b125424c8cd695972d9c1194ac98c5618cc2df8aa4958f0ffc1fa827d0912) (ReplayFast.packedGroup 6 0x16ec2c989df005628c2104c6330e0a18e4276852523fd081e2c480a283f72d8c56240a7805a006405341f98c8e34a20f6c199005a2a32052c0a503c2076c1a2802d151a02940ccc023005a009c68f40a583be02940f0892e814b07840ed8345014a006401680171a31056e380838905f9050e1c481e481ab00b454a40a780463182052c02d18c207840ed8345004631b2016c0a7068e03540a180a501ea00b402d815b000d035600a80a6814b029c05283470032362a053c0a501ea0d1c01680a71b1631cc0068175003e335a053c1e103be029c0ad80d5125e0d1c55a415b8002076c0ef80f5025a205401681e101820b144b382ef159903560ef81e1125e316a053c0a7005a03d4003805b068e20ba053c4371399029600d8021068e02940138c6c814b003407a8347005a05d406a402d83320d1c0ad802d00a224b40f081dd0332028c016809908ce056c028863d0c56029431c81db01ea067c0ef812f0a4e0d1c0538d3d19a200846c58815198a364a053c1e103ba0664051802d0132119c0ad80510c7a18ac052863903b603d40cf81df025e149c1a381ed102a009c05341ed803e332c6628cde805b0d1c0168c9f153600b41a38c9f033203d4052802f03b6077c0968027194e2054177827f0ff6493411d415b82b603d41a3802d000e07b40088c9e83db004400c8c5682b707840ef892f068e00b48fa8009151d00b61a3802d07360d1c0168001087e2732018c1db03ba1cc2016c1db03be066407a8031025a029401783ff07da00b4159815b03da31dc636827f05de321c0138c73102a378c63d87fb0d0631fa0f6c3ff07da00b415981df03b6066407a8031025a0294017801904fe0bbc0f68ad90036362a0f6c6a700b2378c55c8a9c82b70ffc1f683fb07ea056a016c1db033200c410380a3014a0fec0f083f507fe0fb40608059005a056e88a801918e100b60f081db018e123c1ff83fb045a00b46b1801918d100b60ee825502b600b46368c6518ba062c0fc8a64805b07840ee81df04122d7c4b2802d13e5056e017836303c2076c0ee8b21156e297c4c8806b02b621946a44031933e00c462d8347028700646684031933e081c0cc80a3014a042c1fd81e103b607440ee83f507fe0fb40ef8347056208b40188c4f222a31c46b38209019a26544b189471302264c4c885cb073a056c2f982bd052247640dd81431ba100c61ff820707f6267c1a3822d07da0ac415a819901460294017836303c2077c0f68d6318d2009c14580cd1ad6264c4a58031085e26aa0f6c1e103b6077412a823510ea20940f68c6d0516265c55e8a6500d62aca0f6c2550c5607840ed863d03be03340fd8d07130625244c880af08ce07b401884bf085e20fa15ac2070332028c0f083ff07da36bc66d8d6f068e0ac46c7828b03f6267c63b423b995a32ac65e8ca30d0632c2103c199014603d4052802f03b6077c00981f505c204b20ccc0a5005e0fb41fa819900c20e340ed81df01ea04b417783c08333029401783ed07ea076c0ee80f502fe0e3433581df025a0bbc32140a583c2076c1ff83ed068e08ec052805d01822ab406140a5868e029440a80a7004e02941a388151482029e4c48cd6814b03d40ed81df241e03d431c862b03c2077c052819904fe154c4978347014e007c00c8c5a83f7033412a8996814f2ad466840a581ea076c0ef80a5062e04b2052c0f504fe08ec07a8a3d07fe08ec07a83f5014a0a0c33092c3155d029607a83ff07da0d1c158823b014e334464f80a508ae001a052c0f5014a114c00340a7856a03d41ff83ed068e0ac411d8583000e116c22b801f19be335427b88bd239e241439d87d9014e0a3436b8ce4814f07840ef81fb0032081c0238c5a814b07840ed81dd014e231c0528b3500d229da052c0a501522bea15ac3471b46007c676423b81ea0d1c2c186390c56076c0ee863303be028c11d85bb0b72287c93992b112ce01640298337025e154c293892d056a14344b0850d152d2a6e00f8c8c952f160c55584ef117e22bc911844892c30ffc1f682b11b26334464f84ef117e22bc4b042b58b062a5c15a8d92952f160c00f8cdf056b2a6c15a4961888e112424780a6847708ec40a8703068e07840ed83ff07da2a5c06080c312c20aca54bc1db04761c0c1a3862b03c218cc1ff83ed00b216fc54b80c7246a0aca54bc8150e0618ac31e8a9692c325843214a79862e0d8c0f2423b868e205411d8a789537119c20a423b868e205411d49cd83c2077c024483f83c2077441f8a9b139a01a45a14acd8482190a54bd235097929be0ed81dd00be05fa536c47b0821103620685089483008466849af80c205f227dc42f09f5267e0f081df001a10fc024497394da29ba4b3c003000218ac0ed81dd0c6600bc0be85ba92c318ac0f081db0c7a12fc36580c08d771d4435d865284ff076c0ef8acc814f07840ed827f014e25840378983015e265a4b0c1e103b607744b380af12c1029e0ed81dd00da029c0358a4084ff07b403589ae83db07840ee899f00de25ca051c0a303da09fc47dc335182907b60f688fb153a2a5c13f8013253123ee54b81ed04fe0fd41ff86ff01fa23ea54bc0a303da1fec380827f0f660fd41ff88fb9dd62a5a3fdc62b03b607743198a9d0b7203e4398c05902fd07b613f80a3169e093c31c862b07ea18f431983ff068e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7740f085890056008c1f683f5071a00ac1fd81dd07fe077c64f924b18da2d7c052813913ed0ad60f081df125e07b2145c47b0cc21a7213fc003081908ee3a2872283f715146c441f98cc24892069c0d30d3d06c601581e103b6008c00b816b068a31b20b5c16b005501b60f081dd03be06c44f9806d128506c60ee81df13f607840ef8a1500d2254a0ccc00b036105ae00b801d18b5040655181ec81bb01746d040d5804a00aa068c22f03c2076c1628a9d195603e402c8031018603042c1848f05124852053c02b004a035463940a59b0e34f41b68da6813300bc31581db03ba18cc2de85b901f226ba039c01d005501be00b8c6480d71984351402b80de01ac001807308ce00b40158d2f0c560fd431983ed1a6a03e404c838d09a1026603b806f005a01cc233806b1172324c0158d2f1a46028c23688e71a5101be01681e103b6077c13f8cc7068a3464053892f033101ae01682b500d60294016802b1a5e348c03984670c5607840ed81dd0c7a028c04c8c9308da34a44738a9d0ff6016428f888b081e030c20e84bd0dea378a035c02d00d6004c13f8bfb198d01ae0168d1500ee0c7c0b580d100e6119c016862b07ea18cc1f68d3700d616f40178195071901ae016831f02d60344692806b0a1a324c0ed81dd00c205fc13085831a3a13d412a92a101b901ae0168c9300e6119c0f083f507fe077c6088cf500ee07e4035806f0316344c130827d129204044d040d1805a00ac6978c9300e6119c28f80d1068633d46088d13031607e60168d15192601cc0ee83f50c7a18cc1ff923d0c86347413e8661112a095469487d512e505ae016802b0dee34ba06ec02d03b6077411a812106c605f468940d181f60a2a054c2a5196501ce01680730569021e12a823280e700b40548c93010e348c0f081db013e01741628d1f01a20d1468e80c101860a24157848f1a5a0ba400d8255046621bc43a88ed104a1ad403984d7059603740b5890103f219cc37240d1805a021c69182c5068d02a60168087063e348a043c02d005634bc2208087014602a406892850cca197c008861b00a20c043c6878b005d05ee31e863316761232068c0a9005a00ac6978c29005a00ac69780a90de6110431e863301a2493424640d1805a34b406880a90882021c0518d1d02f618f41ff865f0dde2d2c5c88791169905ee016802b1a5e4a1405440d1805a324c05480871a3a00ac697825b167634a2054c441010e028c0168d1d005634bc0ed81dd153a02a45528c9301f205fc000823b010e02a4017802d06c634dc68e802b1a5e24a42c88d250a3e276a054c08708822a740168d1d014618ac0f081db03ba18cc0ef85830b72111c07d88ab116a207c40880d102fa08245248cc7192607ec12a82331a0e01cc6308ab301522b04561892f109d0346016802b1a5e18ac31985b90dea2a740518d1d03c2076c1b1817b046a08dc14480d10182331a11dc255110e3452068c02d03c207741478d2d01a24b7464940d1805a096c6f18d28810f00b40528cc7047600b406880871a6e00b401592871a5d0346052802d005634bc22388ad11da4a1c0168d37198e11040158d2f0c5618f41f682ef1a5a130c3fb80d109320e7469940d18c5618cc3788643084a15142dc802f048203421cec1e103b61f6c5848aa085df00b4015888d1a5d0a4637b8ca8840f1bd46544087805a160c2cb85911a26349407d8a6e805700b41fd81e103ba0fd4382802b0522324c0438bf70629021e0f081dd005a0a44649870500560bbc1038057014602642338d2300a2014c54e8d1d07ea18cc24487d71a520c043539339010e34ca180c02d1a52348c6638d1d0c5618f41ff83ed1a5a2a7c26186ef056e12641478c1a85df0fec1fa8bc2840f07840ee82070c350a46016827f198e00ac38283fb07ea0c540f18291058a0ba60168d1f0332006c1804291805a348c1488d1319ea00ac13f8cc705fe0bbc2c185930b2e00bc6928d3706c60ba44ed80a50a1a34748f9883510e208d412d924d1a510d1e0cc8d1885df00b469182911a2633d438283fb00560fd418a806705fe18f431982ef1a5212342368c11088e143436388aa85df0d1c0f382ee868f004c0f8882b01450bbe0168013036220c40538d1885231c141fd802b07ea0c54009802d04fe4b9466341fb805a00540fd428b83b60774145402b805a07840ee827f198e00ac649801100a20bbc04a8d15091207e2104c1db03ba0a42015c067068e00b4033820919ea07840ee81df1a26062c4b489f500563184497864903320c065b18d18841300b413f8cc70412349467a83f507fe0fb41808d150e0607641a3801303ea11cc1c680a3050616c423d875e868f00b41048d2507ea0ffc13086491a2a004c0fa80a3050616cc03083b885df00440ee81e10b1207d45fb80a2856b09fc66342b183c207740ef894d020225a213fc02d03c2077c00a827e852301640be428b8b6601840bf427f98c224bc11dc0211a3d08260168cf50e0a18e431984ed0a1e1494104827f047647fc630423b8a1e00b40f081dd019a324c2c480110476344c93680a30c922fdc68a427f83c207740ef89bb12ea03fc4ab42098c661c1431c84ed0a4a00b467a850f198e0824630828b1a260984607827f0ff50a2e0168c61047609fe16289588477055c276802d0c56078431981df1a46) (q (ReplayFast.packedGroup 6 0x151c17484ad09521414299839c8bdb136c08745d1a03e40ac29490228b9f19247ca45cd8ae623822e5c489082916ee324906a8b0f29140e6458590ea21240b2456b8c921d8a2b1d0af2166164486045158a2a097412a90988a2b3bcc12b8eee8a231804212402f825e04d42bd802e89af273c2a480d502f20eda04ed29b072a151c04e85610c02114c98985a1021d0f6e302860b076d04de26a861107b604dc1a487f889ab18441ed84d18cda19a43fb43b1870e0bf21bcc379076112fe24c89bd089111ce3ed836d051a21da235c36d10ed02c600192d71b1202c40af86070595086e10b821b020911a637c86650d99116e21c841088af181c20884d907f506ce14787db036608da229c5070c76142a226c6f50a3e0ffa221c6ff2499103600481990452047433f8407886e012a202c56f0aa5100633584cc87ff0ffc283402b805625ea1ffc02b127d0ff601587aa87f700ac49d43f7805629321fac02b12ed0fbe01585cc87db00ac4aa43e5805617d21f0c02b13b10f76015895c878300ac50443bd805617b21cfc02b14e90e7601589e686d700ac45d434780561eb21a2c02b080d0c7e015863e863700ac2b5430180561d72177c02b0a290ba60158584859700ac98c42c9805611a20a9c02b02a509ce0158272858b00ac23542bb805635c213ac02b04e90ac60158dd484c300ac95d425980562e4a121c02b1b7509060158b8a847700ac226420b80562dd2104c02b088507b60158cfc83c300ac69541df8056340a0eec02b19dd076e01583bc83a300ac1f2403d805600f201dc02b007506c60158404813b00ac04e41a7805610020cfc02b07f9065e01583f682f700ac0d3416f80560fba0b5c02b073d04f6015831a823700ac164410f805605ba082c02b0279040623a810100021182080c42b08ea104207fc47b0f41035e2e9858702360d4c97840d5866e2632068c05d0415028e044931a8133004c0f893030d32195a037c05d07bd01b66d4825880d301640e192f6806304bc017c35302a900b62188636805700b401581e103be0094018402d80de076c0ee8059005a03e40bf402d8b06035401685271b120262016c099005a07840ef892f058a05aa016c02d00de076c0ee802f00b22d6c0378059005607840ed81df002e030c2478069125e0402034cc7b057631da017c02f005500c600b80d7133e31ca016c02b005a00be017801d19ad00be0ef81e101ad00b6037802f01f600ac0f081db03be01641048363005a00c44978a93018603042478289242a06c4120403180de0164080402d80de0164080802f1b1201bc02c81e103b6030414480c3091e03ec018820915b201fc1b1809f005a15141b58501083a03fc0518ad7242e01b403480d1194501b660384ed00de055c1fd81e103b607741fa81df12ae257c4a88945128617442b181050562474c18a88590e0a2394288406980de055c0ed81d103be01b40cb8069140a287450b8a130ffa17f48e9856309aa1cda036c06f02ae076c0e881dd0c7a18cc0ef8a0313e227f44fc806d0ffa17f48e9856309aa1234596889d0c86173c3478a0081ff01bc02c81e103b603ec018850101822b3410440d7925e05aa017c02f03be0784016862b0c72155449786330b7201bc07c803102d500be31586330b72077c519802b03b62c340878bbb03ba2aa40f089e3005e01bc31c862b0c7a0bb41708261033e2e8c05180ff16a601a464740a788f6225c0008410814b00345fd406f80de02664cf80a680e712ac96b406f80de01cc0098099005e00b46c4836b0161026603980a50c8601bc31c83fb0c7a18cc1ff809913620c443b8842f2606194c44a868b0dde123490c86691591029603980130c7218cc37b87030a4a02c204cc3f507da08f41c68077014501ce315802d0c7201bc03985571b1101ce1fa83ed00e632ec04c838d153a00bc22a92d6813332ec039806f0c7218ac1fd863d0c660ffc334866f0cc61bbc2df89db0a3e1dc490140738e0601cc4ed851f0c860fec31c806f0ee218f41ff865f0cca1bbc901407381fa0fec1fa85b119761e644d283150a3e02c4217801102f6103a037c06f03f601cc03783fb07ea489405280d701320c5206bc0fd0dfa25ac28f85090f321e2c11d81e4814b01bc2c581ec8133489403980770cda028c009883103d901be04c802b01ae026401581e103be24bc0374099805601cc01686390c56078431981df0132090c2dd802f154e02942aa892f1575090e039866b24a5026637e8073078201cc31586330b764ce4017802b005a18e431581e103be02640118d8f014a1554497801718ed0266017838906c600ac31581e10c7a077c2c98099091e12f44978241242a0a2401180170cfa31b2120c3e1005502660178389005a18e431581e103b60ffc1f68099018e0acc05292d70aa9029637e89c30f26190a04cc02b003a0ffc1f682b7004619f46684073805607841fa83ed03be029404c838d244a090412183dd00e6009466b892f03610ad624a8bc6814b0fd41f680a5005e0e3401789db0a3e0ad44c283b701fa1bf431e83ff244a32a411e82430dde0b2c170874513620fec1ff91e485971bf41fd83f505f22b4c18a42b587f60fd419a858b244a0c5412088f0814b03f437e862b07ea18cc1f685bf014a0cd491e8620814b18ac31985bf11220ad431586330b7e) (ReplayFast.packedGroup 6 0x268e1bf89a287c318041f043c187960f02502c4e114092a7607c92b48e9f1bc43a748e78dfe239a26bc0f509ad0ec607c83b08cfb176c33e444b8c02112a4ccc37313311e861a887a0953712e4210478f87521e3a4acc6fb12b1252e2ed894a81ab03d406a47538eca1bc439183af077d09ee3a986090ea102e6386848904f602e4703864f24aa01b65428013082a01b49814a97820a09cc1118a84952b002c0bb4a8197f6001c0248057260d2696001845681b710444d280db0eca189c453498d8006001406480c3150226349754a9393f60f72547c573021d02c632380b0951b19bc60b4a81800a136c97b4a7789ca1234042841281d703ac02446cf8c0e18243674a75804e3d3a537c6491c71299626e84c294bf097412a917694af15c4274810e949b19248ad4a498c9244e2158c6eb021d03ae087857501da03ac16d82b0948b0fcc1594a419256462251fc027207d17462e88a3f225e14ac8a24a3f8a5a14c48934a318c8e40922d7c19f0b5d289e30283cd02f207324efc3cb00751d5e4d785ab021d01fe07e833701aa152403f87568b17162c19a89de8eaf1c0c3ab4a1f8fde2a22441c5ff0ab618b42df485782860f94297433b80be0e1c182888304950cae19d832b02091c86185830f0209051e2da92fb181e0e2c958872125ea1e7c1ea8665028e215a4e2c66b0b6211723c3c47b24fe29b22f5c7870bd522e600188b90845161627189c4895704841b68584873b1c6c031866102020ee41ef889701fe12ac2ec839c943b113c8ff843f033223e4114808925e6013a104cbb904122c9a50bc2a900b6092405180c4942b014407086da942713a420847c392c2261a04cc229087e02623e0c7c10f8612323cbc0d10f2e0b1a22bc42f08ad19ee061867b0189282637d8de287870014000844c815f0f0c05745e78bce1a3c3ea4a05806e308a3c7c78f1aed02361d6808c940703e401545418ae213842a088990bce043a500c0f70e060ccc4fec9df05f117362b885cc93f7189c31a855493f305ec20849f788ea043a4fac01f1c5927ce00086010c0a03224f8c76501b619644f3c2dd0459278e2b489df937a07924bcc51f12f1040624e810093b301bc02e82cb0942225a4e6c7530ea20f3c3f049bd94c60814705863c93770fe46ab8d6105ba1962177c05d05dd26be2858509135714fc488c51b021d025e04a8911012d136e26d84e90185269620980db09c60b2a29ec6f10eca1d4c29e854f021d2686250846088af108c22b8420933f108c53f8420932f183c05f85c29273004449c427f8a3e1bd4207827f0825265607b8539029604c24c9c6cd123a26461d38828931b1394208463b81ea18ea4c4c013068d184602b861083ab03d437e81310b021d4a094c1290845074e0ea81d30b26289c47f4983895a4b5a279c52909e5260673d86451cfd25ee1558d9892ef125c6a7491b866a246a4bac0fd005525ce59b8969825a14f40aa4967820a09cc4b2c22303e1258e1918a8092c30c2401d4079843e01e230dc425241a186a4afc60512be16f40a2805d017e176c230495f8c0a4bf24a1c7011285257602e8bf492b3000c2a2c54512af142c4aac50712a7109498986010bb236e408749518afe15ec209494d826e35ea03ec66300f90ef61d183bc9297180426c810e929315f43b848b98c0e0fea42ec00d25a247fc40981b90ade1784303815f021d02c6058917910ba447c00188b890bb008c42e48b9868e192486d40b18162009442ec0f52069035e286885c816302c48ab4079840210fc00691ff089e035c02584e5000e02cc03c88b8928f0a740ff45c794f615ec2e38a56928b22fc4578c990891250e1c4892f85f624bc17e493f8b6611f423a847900c2145c08784811277182c30792bc8903061c0bf83a718d5045608a930f0c0212040088a6d02be10542bb927d021d12ae25581dc925f0d3c1068b771a8600ea172c2e105ca4aca496c04d25e2301a415c05f0cc609ac415824b049207d463182cf0c790ce66cc833907ae04b2494c4eb09ca1a92480c06305dd1b960bf86e5030923c647890530a8e4612478c5450a9240f2473c5b10a110fbe1db83ef13b5239617e82f50c8204f4125488381f20bec957803a8fdb1c0402f92b107ca13fa2fec2dd06a204120dfc7ef0cca1b42057c5fd015e1abc0df42958fda220c14a44d587b21b2426a82b28f4b0e043d283d505f9231e31a85730846131245dc3e707e60ada45cc2d101d922d621792d71b121584303849d0596043c23c840e913b0f643fa48958a36276a34ec69d26221a82443c0272141216632390a0909f191c856483f8c8e42da417c0191d49205600c8eb08ff7117c3fcc00108290d7e901927506be1eb66ab8d888f5715c408747a18792082a3ccc6030b7113be46184ee805700ac543479186be04123afc2df147d1d7600184108e831dac08747379afe0cfa398c155021e0d4c30381348dcb0f340e746cda54624da051c4e501451b1e3a08d568d331a6433f915704ba3c3a34cd0e91dee096c86a467f84ae095478b467d89b249da31fc6fb0a82142a31ec3a30796041231dc3330dee090c32146398dce4c2a25ac4b5084918ce44b83b902d629b2315c517021d18866ad86568c3748241ee83908c23199c2fac47d03a1137e26f8a528be70fcc1f3824b048a19a415c42e9a61a))) (q (ReplayFast.packedGroup 6 0x42221e0c21512c60c444ba89d103b2003c1e091fa832f2c2c0ae888b0e9e180c0cb4341876e097c03f8337139e0d042cc4b3980364272268c4d1167242745a0c0790036398a3c9c3c30c25134659c909d004e42221e7c751079e1e4c2688a8886030c042104b3f8c9242ba4fec70313f92ce659c9077167b004c22b4b39a1562ce429a8649215e269428f8979085e4b5c4a5840e9673192485590af134a25aa59ac027213909662b4825903b1151637d85449227238431c87591225167e2cf8836808f485c10b821b001a001c08281ff06b2011a0cec9bd05f101260ce8048966715ec2bb804887db1bfc246851f0a2e19ac1f6879a966349bc08245058a8e03dc2824a8f8bfe2a3a596c0271f9d1eae2ff87aa82a318d40a84b2b8c8e41920c3cdfd030d1fc60128e48860314d4180460d8c1a1fc2589d0a7234616548c74a558c8e3aa22c3c587025d18ce57286328e9318343a4471990ea1f6446187191385291613588f49427119c286844724864a5a4fccd8925ae149c24782c087970f2c15947cf94aa053a2ccc3db260912763e7859911290ece2a380f700610d4e0aa814f06a62caa0cac3b3050635dc0ca442b8856127421043a9879629141c6419187520642053c4dd09ce029a350c51f111605ec207409b8022026a06cc66105160ee406c86a0812f015c28d8b2d13f22c4c509809693f3146c4fc4b2d8b6627e61db89f907212b2621c840e92db19844b644a189422b2206cc3b301b1071607b8543038a00ba4abc70301fa255a595c0f724252c8e2bb857104bd2c8600880570c652c7e31186250a492c762ce889495fb146c23f810f08c62bf4002850a893f199c2308463093e11fa58dc51b135616bc3ab8453083d10b628b842d081d00c601881349057004c415462b876e097c2d5862a9633003494c408585b61394042803501e12c564ce81ca9627145c23f4b11831612aa585c51f0dea140a557c47d00c203ec24049118ade24423fdc7fb0a7e14d44fb849d083a26ac20747fba41a14fc29a89f7135611fc3fd425d84ba3c9412a90fe84bb096c12e8ef8947b0b5461340cf819e0b760088a3c84770b74327926484171c0c4978aaf06e60df4105823a8877003421d80e500912c2631786350a4a2c1e215840f09b24832582c42f114d2c0e0808573021e181c96b49c5a3de3f222f6c9f70a3627142f6841095ff10bc13f4a6d90ea20948f742ad8cf603c497583eb055927de23c89f6902f0db41839249102d0f7633080ff08f604041ee83b908ba000420e8a6c95fb17fc303845c934301744d0472f890610ec3974afb926e016426080c305a2322a57cd2d70ac20c0257bc26b13612bd637f84870a36167c5a34af38906116a578c6ff021e067c2a1850a95df197404a83710dce0d9415482750d3921a61b6886895db03d40e08059123a05f417a83ad1be52bae323909890d3165459e47498e92342a36bc59506da30d459e88bf0fb221c443486d695530bf41d182f884bb097412b8f1088ff169c554447788fe11dc087498f8c92400a4b2c96502090f261e883c907d60f9c4c78244841f083c108810495d3198c0d44ae781ea0ccc1214ae580ba11ec3c383b9082a49f44ec85248d5f1bdc121829f06460cb4082872105f60ea439442958d5e0a52392c6f30f8a1c92571c413150610423c8c2d50f2113c62c9894509e12b861be81048c7b017406e80d10966176c26080c9038a16f214dc29b054e00ec31e88f4848f0dcc1d5824695bf0a641b98104948715e412f48398c0e030a2a6c54d0a211e8e2d3859d0c56097a03ec37300b601f4082479f80c60fba3a5c53f0a3a043a059c7210f31011e000804d008e02cc16888388bc71c0417e87a30f3e19946d945b781fa178c1d78a42811b000c000838b181e1d2c2db808d0309251e19a8b00842f085c4a34add93b603ec0ec8a0f03092b6e24b84029267002451e485190a20be2021c04312652b661ab863c807f00fc09645fb81123d720ddc5fb03752b5e1ac815495ab01640644ac7806e13a40784aaf86a20d5c2b44aa586a22a92546c66f151a128429945558ae21552265c3eb155d025632e84ca8127024c04a824f158d266e24c828f242901d6236818b00e91e66521899b0c530c8c082461b858605f40c385df0f31033e001800508fa482449c861b019e204c6dc842b095a12a4314810e8c370b2422a861a820f006c0138e70819701c40658106959b03d45614533800a482449c8c170a6615dc564c4b1021d2b1601390749587008c8064ac1804e434255ec02721912aee01287068a6f146429b850295730db40d94ab781ea40520a6cab302992ad683c90730d0641da557c2db0db529a64d984248f731ee40118aae8f731ee479b80191c4d1ee600f801d0f71072653481c90c1e1092559c35d1c212abe00e80171c552ab624c8be093cb27943894aab8b261c4a451c6591146194a453c8a70ca52aa62ce810e90a326f417e42df90a20b7c2758a9b0ddd14ee29d8134954f1ba432a43d3800a04c2092c3d302492a9616781fd04592a8e19e8134953f0bec12c8a8a942f057c9064295878a0a52496c00d12590ba607b82e8918f19a450b457d8afa231a2e3c7030b8d01a6313806893d7042c4f549718cba25c2036c06d13611e9638087a4927f03ec49f409d81ee02724dac0f51369) (q (ReplayFast.packedGroup 6 0x2b9c2688887121626ee03c8025002e3982485cffb200e2d2c8008de3121518660dd89bb139e2c3450080790c31273e0dd90791402219e7fa801710cd26ee21680b303761bdc3218ae70e96427c0128ffc8e97147c3a5478ba17e1924840442d885a26ec4e780b3107e1e2a4e7c0b3137613b421681bb0dee190c33886f70c862b9c21789a5139e14844cf478b93f606ec37b885d0c862b9c3c549bb885a02cc4dd883f10ba275a4ddc44b167e41e2216c0b309a210b44dd89fb1b124b5c293848f0c920b0486049fb89da13444f7907f085e3e7c4a28712937710b42768a17037510b6059885d13ae06ec4dd864921660d7c381842c93af06ec83c8e5d1402005c7fa49bb8896285a43bc0790c92429400d8e6a90cf01e472e46198c9218623c5cad91fe902ce26881bb033a02cc380924d0f16213e853802520091e2e4dd884f15d60dec01290a081671c0492680b310ce06ec0ce84ed0e022174268924d13761e2c5758683002e399a3c5cab520f502ce0dd84d101661e2a433c86721011e2e380924d13f603f4380924d033a190c3c58877107e420243bc701249a20fc43b49bb9ffe0dec7fc478b8a3e25ac4bc85a90f16156c2b98722816713440dd89d7137602cc4ab49bba12e42d449590b081671c04217864325ae02cc1af89bb149527ee84b90b506f642c24ebc9d7249a2cec37f8b0c93af420483c86ff249a213a01ec6630546016c5de8b27178a0f2401e49c9853a333248bc0f5122d263e10f8bb7086e06e44eb865684770d24151805b02da2ef42138c95000e086411d832d16624c0436d8373133e09140418ac68f532a6c3d4864f195d245e20d8561066632542e981550261186673580172005185607e83350c32251c0f287f506fa1da40828adf04321852459c33502b5067607a870106660674648474b94022ce23a4c05513911abe10f89168363128c42085c101fa255c3a586ae8167170407e925912ae06c42cf853f0842043c26e8657043202ca2b1c749160110364598448837706ec4c79071081a158a1f2c3e502b51036403840d13a7421c0128ff6939b26d418a45378df618b431285bf0a6d263e0dd89cd13a62d1c27d8023131d274e56284fb166927360dd8807081a1242489c8590c8e00947ff490b8c8e3ffa443c59920e9013621f804c900f217421783568feb1bf44e682fc8d9f149c6054599804a3fd22c0c0d5066e2732277c6fb1951124601180271ff50d062a48340837706ec849907109a2160472f885d087e47fc843850d0922422c2948599212a1fa42018b4b09de191c247908f1216244c84644918376160472f843f20e212440ae85628b0306ec26885812116166484a87e925ce0d96217894506c9166683886490c8e424459d908c8b0306ec97381bb20e2124422585638c924242248c1bb212613442218c0913f506ee0dd80191cda217401390a686cb35cc60541bb93a6221c403858109da051426886490c8e20fc86085630b3242942018adb0a522d2c24784911e9a42f431c83650cba0dc437387d905861fd414482a90d9e008c0dd909a8b3321745a0458189a2201c44389d30b02191c00c8b4d0b221664509d1ff1426113a2ccce611cce2d2c1b48e688b03191c42e8581062e00647378e6706d22d14734458190ba269421786f709da3b6c17e8aa9061616643b5871f0b02103c2338d89133e2154293838d0522232485d49d3910e201c57f8b4f168d057628f827f02ba103c2ff89d295ff217457f8b42969f2d3c013909e969f147c8ff8019004e3982216c643134a10bc34586eb085a2c6c2074aff90ba112c00c8e64889710bc28f8aff25ae112c2074b4d804e42a25a5c49508052d168e6883a91ef191483f48878032397442e8ac490cf191c85c480791ee219c443885d100d20fe324883e90cf2cec5a28b468457219c11588e0968f192401390a4968b21745a1c649168300647354b3f8c8e42c2586c6492165221e3238886834f2c1c0d348078c8e201a47bd08109a221de90587af0cbe213a36fc3711a2e02f21b4c6f71bc506ee43b8c25161a0da436f88f703752ce64ed888304bd2cd60118ff495b3005c72e49fba10a0dec84649559e9639848f68ef087cb0e241f282fa86030c04211484f909e41ca1cac547072a03dc4aa484f86f641ea0d8c0fd03611d26152855f817a1d241b84131825a338c09844d189a2004c1a3855e8e83085460a91fb07a2258c13a89d08d772834088810301aa086456c44d1a0ee2cfc3a084d08d0f1d9437883350c761a1c13d89fb0aaa1aec45347418abe01e47318b390a971d943788d890e8210cc22c854b04320cac165875289a341dc59f84d1213a2d042af44d1a0ee213c2af84d109da285e217863b0992267c29093010d16103a3a0d2d71b12181c217820124ea19644eb84dd0e820b2c4f8c487081d17be92c80b286570cac08285ef0409279e37e833510a1273e35784c89117087c21b88668fef1c8450545eb801a10c42f5404d801a01340a58ae28bd7108c50b854b07f50d5e37887650aca27c432c83e906a20d5c13d87510d76226c2f587f6881b1bf407a80d502060cdc5548643079e1d9420643cf84f60f3a2afc55f2112217459a474f8536093203ec15306fa01f22ccc65913ce194a206c769062902d6003800b045206e42068d79080e02d44bf455f8abe) (ReplayFast.packedGroup 6 0x10ec08749ed93da26ca536d1ed1e4128ae75d91ed1e451e2600c8e40810f021c3c48023004e269407e80f5207d1dee323877a8337066c05147898046009c04389a514561e2406b80f5003239323b0c0f50ec128ae013808700ee26944fdc02311b91b3601389fa8903016490e43ed8d9a17944c9434f988210bc02c81c115f2169424086cd0bca103a043c647010e0fb460792b1069e28aa40cd217103128ae00c8059243a008c62088191ca527b60e08afa869f197c1a787011bc6494c1728b3b169920661c58c0f00b2070470083ad24e5021e03b83ed010e016c90e8819034e009c00c86490c8e3ab459d8ea890330fb45a7808700b6487433680191031021e0138086938b47cc51591ee910f192478d4087938a49ec03b81a7169e028c1f68b1b14da224c043864723262cec4434087851a006490b8e411c46021c2368ea9167627b2536c1a724f600343c98b59110e113c233800d0f2647b40d3828d00462d840438ee715ea2b12043c25514da021a5b0c1a70c923f3a5acc00d0f26069c5264b1ba2a63f1c5ac8b1a938b009c03b80a307da2d3c5b089c524322d8c3238141236d2d8e00c92171d4e3a6c71292d702820a3412a848f1d7e11b46ec49c590ba113c8f6915508ce3c5412a91ed1e2a48648c5920110ea20944e24b61a2fa217458d42878dd20a1a58dc01900463acc37f8b1a96bf191c8cb47d780321f5a5aec01108ad06fe37481be969f009c5a7807701464cdc0a089fb00ee2d6e06b80a296af00645ab4b4f80ee009c0a0864700322d3a5acd217089e48647898467230209548f78cc124012d5e0118e4e81b710fc00680da918b1d9418a487780b60f921f6c877003e0fb40018457004e008c4624b559d2e2e047574b53803238c23a1c0191c6511a633286f90fde1d0c234491785720f5c0c348778282009c00f807707da028c0a38917003e01dc1f680a30c8e3de43f6887694c329841d7831496a3191c32491c488f3191c3249178828f35342da8147181e4ac41c585e3069e0c543e385b687db0fb423c801f004603dc22186471e79222624a888887db009c1f64af5801a1bfc3978af507fe145c30a43ed8032007c23c807707da069c71743ed803e11e403b81a723fe147c1f64b1b9d4a0274727402f805e141a0d3c4430dfe190c0fd842f0cca069c28f851706be2c6c3768e1f25ad206694288188faf192475c479d8c92414206bc44f01ae47fa234c7ef0df21994234879d0bba1f5a5a7d17f10ba3ad223cc02708f12d363e3831493eb191c8b144078c8e101a4ddc6492351101e32491b881cf00240dc92d1080e181c07384c29223191c3248f8c87cb1c041f2447988f2244423c801f137601dc42e842f00323374718487790ba07dc00c87b913ea38d471884fb0d0638ea23cc479003e2cec43b447980ee007c23c93371676140e3248f8288f3007c59d83ed8c923df20bdc6ff0b6219ac002800306c211941f684790a0605ec209416b802205ac49c4b478c8e41025a2c64722ad023603080f901192d0e00f80231e712d06079921c967f000422b408d811a001a463c4b3118e037259cd1f71eb12cd600f8f50964f00948054b0d814a3652581c01915ff007c7144911803e245a0e6c3e903990fb637f83ec8bc319248b843ed88ea178423d85b1122200141f649118b6225e45e689110f3718243cd4af18c6a18b4039839d160a2c0c6c449f5803227d2575d25d02c914ce23e89a10a652b9e00c8e2e831f004423e8c17031e05ac20847978cd61e5a56cc6490c8e4652563c00d15c92b163238f16956b00647564a4b8c8e008c8204a178046234a4fdc64700323aa24f6c6491d59275e23d844e939f007c4ddc6471ef1245e3238f849227007c7bb490b804640fa47bc6472311221e324919a90ef19247c448678046394241fc64923191e5e3cb86428f17016c1548cb28e9f0c9417c4293852612fa30cc0f7242d185607b8af086ef0ddc08245cb801a1e4a11dc0110b9506ee02d91f48353016c03e874f03b102ce3ae92d502b1028e0dd80a3035202cc11d89470dfa0cd42cd8219085b1d9c1adc33513ce080c001865115c508ee0dd80a30352185405942198de21862051c1bb016606a411d80a3037606a405984d104320d6c21688768e970a2425f442d852218ec489435ba106420483a8f4715b641e210cc1bb035202cc381874b195220fc10c43458ee24a541ad82f8843323dc83d40a3837602cc03c816d177a087410c805b05460cb4199810504821b6c1b98641048a09b41d5804301461d7417d423b88ae00041a292d71b12181c11d85990986245c2258ede84774b5c4d28ae913da08ec225835e835306a421680b3037619b494283830c9242940108f4c835302cc5c080b30cda4a140dd81a90b330d7c6c4845725ae13740008607068a130a216c0b3037601e472e8383085902ce0dd878b0166166230cc7650b3516664dd8ffb00f2006c72240b389a2219c3c580b3037601e40fd86190b31219e433878b016606ec44386f9249a244a443c6f9249a152c41f486783761e2c433484f934a279a3c5c0b30d7606ea30cc9f9200e005c73745999ffa005c732442d802a3d1a059c0b3085a1864427878b037621dc26881bb20ea420c56d8b4b1e8e41f461783330b31213e0598619085a06ec37b864315ce213c37b81bb0c86)))) (q (q (ReplayFast.packedGroup 6 0x1e48868a73248a01e4450852900f21f6c434927094e7006c7404a5b846201e44a44a3b846203e4030921d127e25ce07c841b066618ec4ab820514c622ec15b831506fe0bd24abc0f90d63106c19981c11a762cda118c6b100ee08c2358c07712e623c44458957119a009c35849ad80461c1a358d07121921ac4868423182d2227206dc00d087e113c06d88a30ece2b8a0b4c231020603543b4876502d125ce01390d292af22740308b41020d252600d8e729117222c03c8a01127f006c0128e4691e3009c866488b81fa0084013801b111522760138d84912b420441e8f5e8c67000c00286328efb3d1c0528e5c8edf00847ab46b18a521a863ed88688b5f1f6c358877d0db21e9c14543f788f60f0c58e86a0812f03f403085b30a16025c50089db076e2b741fb893f06ea20a422f86070dc9127e381849e8a33145c2d7449f8a320c2c3b7872688ef11dc24f488b9e9e0294738487fa22e0db48404547864e151a350c6a1112d1fee3229012823f01744ea820d0852047c36d47cf81f2040c19b81c1136a25ca2b7d2eb1531142e2d989db076e15bc030851b127e142a04bc47d012e48223dac66100ba128423b84608a933d843ed8f5e8a17128422f407f81fa1c0c2a4807f0a151e962c887db1ad233dc20647a3802e4042357c01921910976323913e84af006473c41b584ae097490b8f8481cf1834073411b966606d2024c00d0862148402484e5023503ae0068431005a4b442108607133e18d407546378b2212fa0dcc1b90c1b4b442e987450d5d175602c802d1532109406181c3136503ae2ba862d01d5170617f8af686a7191c89a41b981ce02769688437037202742e941fb90c64322073c02d25a210dc0dc888b1206174c10f8bb70246039c53940b7803a4042016c1fb06a600b496d80b6833f067c3d245b78b2e0db44d645878b2e0db4902454786160be22a2c0190046391a28ec0172059141600b9054834303f402c85a106ea06840c245018e06147418787288897214419185f914b60412180c257024102ee14e84cb0401027610f8bb70176027213fc00f0f69069e3238ece816f069c01685c1169a10bc6c480b706021514280827e872b0dc444e86388603112c05bc02d0b822d342178d8925ae225420780b706010ba643f860d084908863ed8b7282e3088451d40b7890e134a04ec0b7009d00b60168171013900b601682e901ee151c04e80b50ac20e5498986370baa11fc2c38505264e01140f942e98b6601845ee82e886cf03f438187ce805b02740168171816a0d9c3dc412f802a3a2204ec94902e202747aa8503034e04ba0b8c353013a105c0b88957003a23c21a9c42b0ff61e8c1db41718e5a1c0c0d3817106a616da4a4c07302e10fd60bd8bcc87df16cc03083ee872b000c0008547072a4c4c31b929b0c8212a417485b307ea11fa493c9490ca917ce493900e8a7f0bf45c48180896b0be45548279862a0fa41c6411b81da0fe416d92f111b500b608d802c825f0d4c29f411b8a8e12d408d402d805a03dc2a393132536046c2e082790c1e17cc09746bd8dce0d7a1a9c6f506a516de1af8643085e1af42104353889617042db41cd80463cd208dd29b0c6e03dc2a3802d0b82046c2c38353039a05520b8c1711b11256600b8ecc8bc70c8c1968799020a0ebc172431d870e017c18e89991bf916de25185448aff0c8c1968d0f058a041418682fa878303f438181471a9a49341e045138cd206c21fac57f0b0d0f0660985b5071616dc2f141b383660a3c2938513097d0d9e10a85c1182a08041a389590e060f044b18643169e10cc32a8367061a0fd208ec00f005502d608e800b016929963239008879f19041e745ed8a2e17b2522c51715f91ec637887b082e31fec0b843f78c460fda2c0c66f15e108c637e8580832b08c40ca45f986a22cc204bc011012d0a562fc829484bb08bc12e49fd88f625b206cc47b01b1132e16784ca93571bf454f42e985d24a6a124c6230491206607a8818834f26940d348ef81ee2bd20d4c6630351201e2a58806893b16dc24e48d785422b7a44ac51713551e7e2d98aae8f3349643cc457d8c4a15f22e3c0fd0b8d14462ff8510828f03e40a347578cc629121a0c4d7068101ae23d806a841703f410547318cde1e7a35fc4f91525021e0f180868be71cc40a741d5866e07522a2c0fb0ead020e334808282e307ec0b8453594ca4b5a269c35f160a387c1fc8770883b1924834433b862a0eac2f941b187620cec1e88304813b1c0c220809d03622d920d9c49911de29e40d943f781fa168444a89da849317741fb89da836303f42a289fd12ae14d4381824903620d14269841d1ac21af432144d38842134c32786430d7e0802269c4d311ad092622080fd0a8a0922477c11711de2b3a4d7c28f097d1d5e3ab85a1135d0ece187932c823700b42e083b30c1e046a5b4cf4f16cf00547384b6590ba1ee23a3c01d0e8d2d8e24c81b296c33d3c5acc01d20112d3e3b89295043a080a41bc0fb106d22562f286e4906f168441b411b8236168444a498f959e35d48ee453f9b124b5c28f853f160e130a445c88b131d09266c48171a5ae14fc13c8bfd09861374350835e810705c425c8a9b00b60aa499180c50492139c01b808326352d36252920c963703d480c4afb81ea391a562c0f5201929b65368eb68877) (q (ReplayFast.packedGroup 6 0xe161c28e74913b4354878893f001a4b94572889d117124fe8738fa71cea24fc4a1c017158924fe87889e7242e43bc77b893f20ea0db42ca88b2927f39d449dc6b1114923c631381ca85df0bbc335853302f5238e0c1841491b74cdc3ae48d980323a02194c1c1067a2a8c194896891af007c86248cd81f64872465c00d089922e66e390e88b67017c01685b2886310c445c921c8a2319bc256895d0a22269a459d20524822f4a450c0d721c9227600690e720ea16547d38ae514f2435477b8699162120e600e900c8f9700543e546e5907200543724889803e3d8241cce29003a391a3e5c0191e9d1d7673b8019218d1b9600b8f348bbf201c87c41598032431208dc0191d0503b62ef85b880c32cd4861404980c210ac0068b410862033c00381590eba046c02480ed15c60b6c2bd88da8adf3d8400f90d28ac310ac6c4856125ad152e03080ff085610bc4d28d8925ae2c14254856f0afa155c08789f70a96168c2078a250dc903fe1ee83b912a603fa2b7c42b1b12158645a84fb0ac20f7426944c18f963d82172c0191ced0ae62b784c0848f21dc33683e707e6091c1d782b911660b9226dc4db1cf91ed602d91f501fa1c0c1c384ff03824abc48e817d0b42286c1d682611261066e1f4819a8f3f261c4e388d6827b0a8c1d884ff12820cb409e816c8677017c1c384ff255e0cea0e3c79f166e1e7c023811f14ea03f43818149066607941d88aa9038e27044e3812d0a720c542e581548f3f011c02d811f01fa4874083804700b6047c07e921d05a224fa3bccbb7127d16ce33785b28edf03dc5fd445b890a116a222c53908891aee21c87aa8c4b0fdc55e459d80c60ee41ef847b0b3a1ed428b8af0869700441a5460f803a3d822d9c5b311c6332498684c512761e7a1b0c017201d066e1fc83251065056e31286070c1e00c208fc11f02b6009455b415b823e066c08f804700b64874922411f823e056a159c48f18562534618411f804a03d402387070ef2047c4a58b3701ea1a2444e411f81ea18cc46c804701ea2a3408f889c82b7011c159836110ee056c7ab899b06661aea1b0c2b3008e00944a187ed0146056c43b83610ede0cdc79a801f20111dbe4bb8af7179e20e21b0c9430fda028c1c488b31922252a159c2b306c21dba35dc01f21910d86023805b15810ace01282b3008e233402d8a7485670acc02383610d761bf419a8219195228ea1b0c36100be016c44480a286c348741b042d186662ef2159c0250565047e337846f05460e1c08f42b3808e19bc91282b308f60b4422781068efb0e1c4b942d1808e018c159889707be0ee420b82d102ae16f431789e909890b46031921d127e018c90e802100362b7c358877c8567011c15988f10cde018c90e88a12032442432282d0914322842ca889f11962b7a159c949008e19bc15990131fea06c437b910285672bd483d864505652bd60238063243a1ac456f4aed8dee06c254cc4c1153201a4975862f0b72264a560d21d22192af644b83df1577036405384c493e719bc03183e707e60ae45e24977892a126c7aa497380be485c0e0891d06f237f2444c889004206bc7aa494ba03206bc8074949808e23c603188cda43a041a206c7db0b2e10321dbc9db18b20eda284c86d06c638040ec83ad02f90fb61f68508911300847af485b9dfe47b47af483990b64342419c7211db50f2e0e0803282970ccc2e94033825a04d40a580331072154a088c33d022228341e58a6300720ce40e082b687970cf439a8a0c85a318ec88942b38c7641fa071c1c114ce2a6416882b306fe0f4457640cb926e07040308a671532020407183cb02f9011e02380ca89cb00044f98b150191136e00b9014888b043c26d840f046313944a58a988197032c03c88f0833700847ad40cba48a011e11880cb21ae125402380fd0f7603e40cd90d8808f032c222883321b2009c01290c3008e402a419c2310196435c24a883301462f3c870802520161aec4664833888a032c2408b30888b2524065c88909da2aec444823112e62af40518ac115ea22740138495068243444bb8f4f23da3bd47d2818b001a10fc8ff844f0a1a119c22288ab103e20cc0654977836625dc86988ef21952bd603c8972808f172c381814906662aa418a83e907f22f5402382b6958325cc1188b6a957b25cc4448b1900f229d24b9c107127e2804444c88912e603d45a74973804a006c57d488995ea08c44b9888900f22af24cdc0252021222603c8b6d014622242c988b1108e00945608027201203541b1899b1e9e485c57e4ac1892a2f3c5604b6d913a003449b8a7492e725cc88649e58146441c4f787db081b0db42064973820e2bd449f823112e61aec24a8fad16962f3c7d78c7d014525ce11886bb092a18ec4b980a30b262f3c4f2911296d701e457b4b4f80f2227259bc021004a3cd253ac02114e92bd61188af515ed2cce012900e966300847a84afd9dea48147d24af7804e431a57ac01b00f239da1b0d10d1142006c73b8b4b1d010d0e23d86610dfe0d841a18a450002189c2f64af1887a103a56fc021003638a2557c635087a2a7e3b588a695270cf410c4a7988fa4824291896e94e703ec2d989789477440c809488b8c8a437a118c417111608c451d86fd066a190c03b866114b71a1c216859a896b12d417e4a3b947608c44458a5b00ee) (ReplayFast.packedGroup 6 0xe240ce884f05320c662178d8925ae267c303853526010a66353804907120674147c701249a2d3414741dd8d4e01dc02441db81ea05dc031866f03b60c6c19981310952080c01c831883930b940e68049071207741bc80a3028a27bc7aa90c7109e43ec17487db0532403c0e481ad162d0a6607a8c9506660a8414c88330b310de61c4804905ca0de45b0884f0cde018c18d839d085619bc0ed92ff09924c0426943798ac20e2218cc0f503b60ccc09892fd156614ea0eed0fd0982018c0ee842b08610b961bc81cd0712012428880a3266e1444051805b21fa0b94807831921f61bf465490f50c8a177a18cc319022f14b408b8c3485cb03d490e82e486f307341c480490a22028c1649337218d0b264278ae905462d3464a828f9b122c1496b857314fd095e2a680ec839b0e240e6804904ae2174581425781f2485c240854500be0e1c07c877d03823804320817d075a4cb2071c0e301f2076c33789e1259e077414c83fd132e2a741bc8628839b01241c481cd21a6095c7a7828f218e126466c850d24362d9a147c38713e60ab433792cf041a0b249974257a1a61c6c4fc90c6839b012402f80f9243a04f437280e380be0e1c07c8333192a080c15088e4813b095c86440618dee214419683b30895012602490d9220e0e24030907906da02747ab883d10de21cc476892101c6441427d80b681c70a3c3ed8b630efe1acc87987a70db219d414590fe813b01240308389013a032e864885d04ad027686c884f220a0274879922313c9027625680bb10ba033c4758421131a03d48f1406180920274864806110c5027602480611eae03e423780b680c3012407c84811cf21abc07c84811cf20d843d14049813a032c03083dd07120274065804901c6007c1468f470b2a11ac3ec85490aa207321eec389013a032c024888901c7434c8388f4f06da1654147886d102e434427d90088093032c04e804900c20e242b780e30467217411940e38b223d3c14784bf21a213ec5ac4049813a032c071804905eb007c7aa4049819602741c4804904650ab61ee8d8884671f2c57f40e38712431c7a7804916cd032e1c480cb01c61104075d3370145038e065809d0712038c4c190d681c70e24075810b01c608cc3ad8b4d0236209a119c02321a241c42ca823681d70e24075875b169a13ec807811b895a017442e80cf055903ae1c480e301d608cc42e811a84673fd443d901882370e2408d823308e62362119c5610145046e2b089ee81d7431c2b0900881c7434c42e811a8197032c07189f90711038e04e90d301f2120408d40cb8712027406580231306431a065c09d01f2032c80484810032391a065c389013a03e4240921701c6032c54c40e3895a1d72065c0f90196038a04ec38901d6110404e82f513de152c119884f0882028c3a688110ae2225488b4571846e14b45568f6085eb03e44f3846f05ea438c7a890e12016126429682c085eb03e423789e705ea3d7c00e901885eb03e423785710a5a16b43d2883b06c60c5c17a8205148e01ea2d6c60f0ae33cd480d8397851e18da04ec0eb07120e5c04e854b93f2438a04ec3890466269422080a313de027c4f3874d1096027443f8fad240a216c426409d813a08de1b6921084671104051823301ea406c427836d0f4a2c6a119c9e70466406c80c836d0f4908ce3a6881119ba0ccc64a820310a20a2432786410dee0c1c11b823306c6093c17a8b2f22150e5e1cb80ea813b0274429439787120d8407c89e70902485c1cb854b091e213429682c110a5152e212806913650e5e1b089f920350d8697280f90d620ccc0e08735040503ae1c48361072e03ac7aa90fd21ae028c4f7828f06da11ac40b886d0fb2403c2a890fa81d70e244d2838906c211bc4f380cf01d61b921cbc36101f211bc1cb85f288df0ccc64a807b0b92291c17a43978a960e221b0c38906c20e5c23790fd21ae028c4f788df06da213c90890fa88df03d447584ad08de12b421084cd0c8223ac19a88b704061f84328875088df26cc305845f895a2174067898c872f279c05d90fd21ae43ec05189ef06da1f6c23592110512325480740bb93ce2fec26688eb095a0174320842110a215c419983030aae02ec1cb85ff140a117a1b0c08106c1045e38e811686c303e424086b106c239da040c0f913ce016497284cd11d612b432084210baa21442b880370666155c2d681c300d202040bf4389838e24ec8728389218a24fc00c8e75038e41d406b90e68713071c44e894321aa19b41c48c9108de403400e8f5292930dec8744943927622740e3894b158a071c49d90e5113a252487784cf01b6250a4a4c1c71291252e87289e721de25261bd814121d1250e00b8e74927701dc44ec1c721ce0acc862893b113a41d406b8d94913b071c8628dad038e2274862493f81f2006473a84811b5924ee0e382b3218a36b415981c721ca43145668b0c913b03e42408d948567071c44e82b31ea601e445cc0151ce90ace87390f121ca164445c90d50d1243bc3ed813d028a24ec08589eb0ab20acc160493b85a2403209ec2a3027a190418248b980f216447d38e75117241d41b68943242e279c77b88b321dd22e673a80f9127522760e3889d00f2071c4f48384913b43c487390d5113a3d4c1478385001a22e483a836d0b2a21b440b90ef158a279a45cc0f92585))) (q (ReplayFast.packedGroup 6 0x1f7c12982510bae1efa123c01b1da5077626881dd236a3f6c2ca806b242e3c8a0eec1dd0b2a0db444f801b1d6d090e4e481ac828f05341028851146a0aac4c5403f807e0abc5db81468437191c36f8fde842f005c7634147807e058401286b10c92006c35c83690c8e394a088c09720d9030e012879d06d2191c826403f80b2487401f81470d25025e4e480e2807f00cc10088b700b20704194833d141a0444551821b007e153c06184bd0d2e13642dc85c5012d080602c86b106660f2c972414782c200cc02c921d1392051c10b89e701c60094100841d169616ea10bc1471392038c012879c84170094100c01b1cb5077600d8ebc82c3047c6178333055e1de20a7c67f02c1027632391bc8067279c019406b84aa2c42019c14f014a0274019903f002e3a9a019c09d242e2fec042814f039a2724019805d04160ee41ef847b112e160c2de848f0bba1764145806b081e1b64127827d0756192c32781dd0e56080446882890a5a13dc45e88bf11da21c435a919d22b20484851420b829e00cc5fd8085242e073434c817e83bb429c589915d23463f445888f1c82ff191c0b0cfcb22ae3c5c8509199031605620a7c033013a15645fd8085013e485c052814f038e19240b086610992009482d4161850205820a7c0a5242e2fec042814d038e19240ee828102fe053a0eec66109921ae20bfc64705020724294817f03ba07ee012903483bb1a840ee417f9ffe14547d1817f1ccd07768338ecf1fda3cbc09c82551431027620d89c90066485c0528333040a21441558641020a027425880bf0509072685c8f2d22f63fac8e4818b04aa05662ca84aa8287193c10040e389920724121403397f602140ac81cd00661924323918d02864622019c48117f602140ac803301c6076e82180171d55038e4f381590902485c5fd8085039a01740ed8661077211ec44b814301c6160c247843d081e143427a88bf123e22f44768649233e16bc8d041db93ce05640198481029a485c5fd8085039a15641408699168e191c8cb8ea91f9614b40bf41cd856643aa0e4c32d064606b2019c9e700ba2fec19981c100661ac20acc1590cc213245fd8085038e051c24081b58c921ae20d6c2c50fed0636493865682ff04e450c414f8c8e2d447f491c71e5641847648aaf0a52297c0a74161838e191c203905722da3f7c8dd8ebf155e14c40da814f8272053c50c415997f602140e38481028e191c012801b1ca5051e19985d30d6104460888328810b017425982af010a03720a1c661242e120423d80e313b22bc2098c21702090466290840e8203005c76140e380ba038c25884a113ee2022071c05d00d227dc23040cb804a19243239062816f18d43b380ad887a229a04ec05d08ca11842ed85bd0c0a0272042c0c5010a0802055c5bd013b017431384b125ed025e0e08059123a26440bf40318c4618b42a9803080931a9c0e38049005a03f47d38097028e41d404e8143120214bc42b887721ca091c02a8f531b7e04640d18ef70932062c00f8a4f218a06b4199900c813b012401686a7038e025c04e90c500ee439486a80e3004640341a090ef005a23bc4a4409d80f2027204bc049005a1a9c0e380b71ea6235c04b8049005a1a9c0e380b71ea643c47d380fd015a41d46df80cb21ca165c45c89090e92279c4588ef721de211c0c584bf0156058a065c70301fa00b4497820b0f3e20e2056c097009200b435381c7016e3d4c8788fa70e0603f42d9838700be0ec48728119255e28041968335093229ec80687f321de1f6c4668a2f027239d204bc049005a1a9c0e380b71ea6235c0658049005a1a9c0e380b71ea643548788fa701fa279c87781b321ca24cc77b809720ea0db441e818b157221d4056884902c1032e02480b7005a1a9c0e38384816f012407e80b700b64874024802d0d4e071c73a809d02b102de024802d0d4e071c8788fa701fa435405b907506da0404862856710ea212407191ed1dee032c9024101809200b435381c721e2435405b907506da3e9c07e858b21de02748f68ef71166032e2cb80a521c902de35381c7009200b486a90f1016e032c86240e38d4e012401681c71b29032e14680590d4e071c024802d0e0603f4011900d0c320fb40e084d70b06142487740b7816e012204ec049005a1a9c0e3809c816f00b435381c701fa120404ece7514022292024c0cb016e4324431804900b6032c05b90c9013a26b490e40b781961a9c1c4804902023d5c05b8015037239e205bc0cb0d4e0e2402481011eae038c0ed80b682031a9c16440cb80921ebc09886a7039a040405180cb05ca0e243998b0282631a9c08080cb05ca0bd2080c6a7071201240e6866f0202018c217889109920e742c084d30c3e107a065c6a70392073422080a307121ccc35382e5019603d43a387ff15f5032e35381c9039a0b941c4844101462da466e8747100232541998203008a04c2024c6a70712217406582990d4e0e2402484fb0f710126065829903f61a9c1c480cb05320774024842f1b124b5c29386070a6a130c329835f160e1c7c2868c0f014613c43ae40cb8d4e0e2406585eb0d4e0e240658049099e0a643808b4d085e36241ab89a5160a1da43a2818d05f1032e353838900920a3c35383890532032c353838910ba1a9c02481dd07120a6440c88db01450a660ee86a70092) (q (ReplayFast.packedGroup 6 0x2c42ca836d113e2caa08bc037022e051a0a5c025206d051e07a8647004a418208bc03701ea045c32381fa822f03e408b859506da227c32381c9066a081414483070e3211aa092c03300062b940898037024a051a0a1c3350b36194410141258066000c5728113006e03d4092413d988e4a840904125804a191c8334117804a1dea089c2af185e0344259866714ce05cc5c381248223016c15186db09be294c4788c30820301e474b40bb8c924682042c08517f5025e08f90e6810318040344061916e272422c8753020900ce019803f85a204f402d82a3177a05b4213832d09960904082864106e60bec1d58244806f047c0e6403380661ea401b89e7007e0ba40308fa91fce3f147f08fe51faa020405181450201020632480971fc5018601987a913ce0ba401f803700c243648ba916f22e645843ed8081014605142cb80bb037240cc74d814d027228e205dcc95066625ec14e88330bc102061b09033090220b2030c0330f5200fc01b8061238244048d380810146165c142408186c2416424080171d81018601987a9007e00dc0248061014605144f382e9010202ec2cb806b0202485c79441018b2e0db43ed840d10da123c35682890842050c61c40bb8176417c42e821681773254199897b053a20cc4064081807e0204825801703723aca040c03f192a0ccc4bd829d106626ea030c64909020d844e480e30202416a01bc0330f5200fc03080a3006e020499b8fc28103279c99b8fdb1fae3f743ed859508d608dc1448c951f3900de019803f00c2028c3d4803701024cdc4f3916522d245ac32491670dee214418b8333022e40c2040c0a30f524cdc4f380810b2a01ac05d814b022208dc00b8a6c8223005c51540bb86da16544f38c95066625ec144829d10660c1c4398649124246c45e991ae810302ec42e808081773254199897b053a20cc32491b280c300cc01b806113f202ec24080170c92025c76b40bb86c219240884061807e06e401f80bb06c2005c4f3864900c23ae205dc36113ce192403090508103141475e403780661ea402490dd22223eac4f3803f21ee164401b80a306da1d344258811240a0c1c77d828923da325426d40378b221ea4887836125ca405429682c1002e302c2478e7d128a00dc2ea403f810202ea019c9e7006500e600b8e96806700cc01f803921ce46448aa8fc90346028c447806b0225068e01f803921ce068c19683230c92090c8c641a390a21bdc41f4113a42e3c5201cc033007e00e48af90d51f82454c8ae8113014605140d18c2f066640bc324852d002e456c6058e97117e0da48f6882122ae47c478741a3a2be16448ae8fc122b21f6c324915b242e1bdc787818b11660d8c50582fd061e0cb40d187f31561044e86a8649012e456a01cc03f0066091c01c82af185e044c051888f066606947e88fd31f8e3e6c296814e834b30bc196833301460abc32481ad00d60a2c100814f0a5a3c748f681da829f0db46058cc517c221a492f88bf0d0a123c3ec81ab034a0324028814e851740f47898017142a3a920d6d1a106d2051e3239198822700e461782af084e00cc01f8247022630bc1968333055e109c1478649028e411c8cf81ad14ba076e00b8eae828f30bc1968059055e109c0a3852d0582123c3238ad5018a0b0c3af81a5035a46520a3cc2f065a0ccc1578427208a0a7c0d64113865a0ccc82480170c923ac48d08a5d035900e6019803f048e0a2c01c80a3111e0db40898fcd1fa208dc4368ddd1f35044e03581130666051c0ed91ed1e31051e0a382370403485c773411386da051c08992171e31051e90b8f1c822732844364039851600cc01f824704020a3c2ac8649052e044c00b803909023aaa089c097233d00e62c880590fb614b4908883b02260d8c18b861b028e080c51a8039000d0a5e04b88d0851f192404b9182851700fc12386492342094c31d904884a7005c03c8eb0848f07341578c2f0666383201fc9e7007d086e012905e83a7203c4618419178d052e90b8ee8807f074c01f814b21b1077632386df22d9052e0128649206618ec8b8403f806600fc0e980a303ba091c0a582af176e30bc12982af0436485c2cb806b003638920a5c28b0296165c8f6828f05023f940358f28851f3f840358f2682970a2c012814b20bd0a2e129828b00363b12145c59705020a167f0806b242e3c9a140c4950819094e00d8ec6848f006c012904b02963aca0eec11f185e0ccc4cd41d380f200cc01f81d3014607740a2824704a609461288c2f062e0abc3538593013e07dc29488ff117a241439d8739066615640a68b8514660f142b6834d052e2204933856a84a30944129c01b1d4109465e7849500363a72123c01b1d3107760e9811f185e0ccc59341d3806600fc0a2816103ba0abc0518bb7015f30bc1998caf065a0abc0a680c30ab2074c12380af0a56006c72c40af86da164c5f08cc511fe2e14434925f091e22fc3ec80af0d0a06944ac42479db2005c83741d38b260c5c3538529179e074c47f8b851466123c24988bd117e2414438873b0e7219243ec87fd078a15b41a686d50ec617f44868919071e24d458787eb057a04820eec033007e058403c81dd0146027c0fb8247003600943248e590c763b52123c5930a522f3c47f8495117e2114438891f0c92191c123836d10d20c1c090878102ca) (ReplayFast.packedGroup 6 0x4b5c2178d8902d6181c5fe81190c76155a03dc20500f622ec2e4832b118a0bda07fc42b167e4b5c217884f0ac203fc4cf857d114d06b6380923500ee01e40d6819d028700740a141ad833a213c18c412388f6197409181ac846f11b45a4421f8a5630d210ec51b0b620fd43cd85ec843703ec961421780be2d02105c6471f0a3e2c7c88b4b004a3e3c5498f3c8403006c71941fb802e3cea0eec7650dea1c8c3a98a5883b710f408c41c98c9207220e9c01b14dd073633388408393191c76541b98036389a0d6c55f0409069600a8e7c831f199c0c740a9854a163458080a90f4209320d1cad9025303641ef8897014e1b9c26241238dce1a72027c02d0c1a4b4410f85d3086e240c0948123009e195c499897e82ff00442264173802a3a9a0b6c0491cf905ae0168d8925ae2c2449e4161800a305c23e816b08c5053e0248faa829b0054752414b8c92005475641478c8a3aa20a1c0151c9904de00e811f802e38ba08bc59700d5044e75880172091044620787230d1e190a065c1c102f902160898084812f1144564847e806700cc0a08097134a025c4278033012e1ea45a689c9085e362496b8b051c3e17bc31040c3809243da04bc033070600cc0a08097243200ca04bc0cb018623dc04b40c38222032c07a80c28223032c04b8033139217bc20340cb806648640a080cb022e2d1408880cb022e00cc08f87010c862d7c3438146823f1cb4065811101ea045c0198077028614b409b8ad8822300cc08f81110e02378a08fc033023e04420a1d03d208e0dec8204111819600cc08b89c90bde2b62065c0cb028200ca065c03302221c0432180f5022e032c0a14147866a03d400180b706b62b8c48d827b0aa9050e324864702860cd434385d30d71032e01980f50a52032c09bc9c90e02051c15587210296080c18b8323026d052e38081fd043a0ddc17b41478e0208142138317065a0b8c09bc1050f8a1c9439487590a1a2eac39c4111806604dc088819d0cca32bc61789e724b2272437385f90f321f1c1d5869e826f00cc088811f8cbe047a088c1170066044409b4143804a419209bc19d0195047e4f387011392178c4284111822200ca08bc03302c2012490c90ea822327242f74101949a4352059c003098d02c600b8ea88087047c01b403d968a435201bc04921d500ce01b8033016203e407a82a3000a00f45de816d084e0bb419684cb048a1b6c082826d0222010c07280b2816327a401bc033134a00da04ec049220100de01b8033022e02c41578c2f05e20bb419a8de3013a077486c409d806603d42ac80f9006e028c04e836d0202191c3708025231104060a290e70e0e27bc882853117b5027601b809d220d02c601980370162455401286dc816300dc04b8117006603e405180f5016204048c5903f22fa3f24447806b1e2a191c8c4870d026e463c37e8142826f0db4206886d091e005c14491d51d4d040607a8137066a0814144830710ea203c0a382b50201051e012904a826f0404012876105021f9a08bc0370066044c04b800315ca23dc019803700062b9408980970c8e00943704101804a1dd2061c0790d2502c610d9190806f00dc4d28032815f01248884037816200cc07c814501ea0014057834905461a2401b85590186223c0a38101022e005c0a6814b0a5a1f6c1608c2b091e04dc6184117845e46048c2921106c6191c454824c8203191c01e9040818700cc05880af069200dc34480f901ea028c08b80c3004a1a2407a86490c8e04045a5906b05224192080c349007a4182061c0250b2a0d248279053113e191c1b188fd209902be058803301f203d4057888f014605fc06182af185e0bc419683351bc604041238b47002e2d140a7852d1d5e3f4450a806b1e39040687886490359030e01980f9016202bc051817f111e068c061801702e60cd4102828902020c1c23588750fb2230c36789c282e7005c0a68101002e08dc0a540c3806600dc07c80a3111e03d446988cf00d63b9c06188cf00d63b9c1b6904311aa191c5e99041124624942448849102205ca0d1c033015e03d4129904882ff00cc07c80b1015e028c44780f521ca461c8a98fc700d605fc1578c2f065a0a2a0bfc0b1015e439401980f9111e461c7e380a322a601ac78988dd230208dc8c280c3a44a1bf40d18670815f00940198117018605fc05880f9034a028c07a8c2f066a051403c80af04a240ea0d2c117018600cc07c80f50162028c01281d310ea006c0d28335040a0a2418380791c9506960d280d71ca906965a580791cb105fe2c880b1006603e40a280f5006e028c61782ed066a156401287bb20320db467f8bda818702c401980f502fe030c01980b1034a00943db41a5804a045c01980f9016213442ca817f01ea40c4827836d00d6227c774864720a6413437e81a382861c320bfc033016203d45994117806603d408b414d80f23aaa0a5c0791d5d051e323803d233104963848446822f01e410540b193d200cc089803700062b940928117028e11f4904850d0296165462388bf108a21c40b980b0829703e442c4147822e00cc0018ae5022600dc34c80f900062b940bf41178066044c0018ae5024a00dc07c80f5022e14cc23e9209127219042868143028e05342ca8c47117e2114438814b02e7000c002836d024211c40b2414d804a40020a3c0250ef6))))) (q (q (q (ReplayFast.packedGroup 6 0xea61d483b3818e0eca1eec01307fe146c0f6845287b3098c11189d0879700647114171820a09d40b843c59d52208403a43b7804e224a1d9c0650c25014e029800f070e266462f83b1146e0c641e88104874f03f4381832f07020bf21c2c0fd0e060cc41c2439d801e09641848966872b04843408780871303f41c48199011e113a1c7c05123e90e2601680fd07050e161bf82fc87073bac13d437981f62c644658f7c809702640058229033210fc60e881b00950dde04c80da86c3393473089371c5d087671a86451c71049e5fd845f024e23aa0bdc17b089a087219acb3b0669087637f834302f60874473435b8c8a3f2a1a6c4b301ba034411882b886931644389433d890e148c20a43358de6147c2268d35082603dc0bd840b09c24b8c24687c1161618b439187650ab50cae330847b03a10ca6009844c863b387c7718c0c8637009c489431984c607c41678244862f09ac0cc42f5804e20ba178c01f0e850bb6479889a85d300647528ea90d063a9a172c7ef0df21994690846903e90b8e32a890f0cb10b762c78b791bcd0b2602b82c884fb09f47bc42d1a31a19148c442c98cd617d215bc04d05090ace8d4864523490a9613a89648547009c5a1429f803e38c214cc01f16a50a5e35e840684f7007c13d428f9d7e1914761428b8ed21cfc363864305131b543384285845210fc496427d8c8a3df213dc02715cd0136114804c84e31aac0ba426d8c1623aa129c02d0a21094631a8a9e823710ac08d424981e60fb2123c02d1611090e016899e848307244c040cb81e6032a118c635046108ce4888b38843300b41db420b80a21cf2102c7cd0a01080e07c831c840300b45354137804a04da0b0c53302c107ee378854683a718bc12441ad838e43aa0d2c033219101ee0f1807a806700cc02141a38086068c0d28a751ea506960d1804304663d3a0d1c043003e0084862885d16cd067607c80a2831f1644509409b8cc6026a0b9c73f1b11026e008805509122ee4138841501361a8c2f283a70fa505ae333808a829b12bc5d8412987ee03a623d86e712e21fe406c40d38dce19a45dc82710916034a01bc1c7005a00da066c7031bc5013e33383ee8087010c03d80cd009e213c7a980e9038d03362c5804300f600b47a981c724f6010c03d80cd005a3d4c38181c70276010c03d802d1ea61c0c0e38de31eb2280407e812923ed033603d8043005a3d4c0e38a010e06378c09d814d1671010e03d80cd009e213c02180cd009e213c07440cd940201ec00e84ed004203320a5cde321d10336808802d2019013e03d80cd009e3d4c00d80791c510336027802100f201ec1c2404f819a01ec02780491eb5013e03d81c7006e013c03d81a500f6012208fc1c7006d03fe024901480f701ec07f811f029628043248f410b9606e20a5c11f01fe01ec016814a823f009403d80ff005a19247be85cb023d053607e802d106e05fc4bc896b0b56156c0a1c6351646477a094c02d12f2220c4b540ff804203fa091c02d07ee1984312847b000210544b680a7148903fe03d801d002a278c016833300f23932073c6f7247902ee3378aec80f701e403d80bb0252080203dc0790176105c03d80e701d31bf46f186430d0e03a2073c0bb01fe01ec073812902460da42e783691bc61c0428186491f2e100c24780250c720e547a082c30c122702091c647122218ec0b540e781ce008448886672416063c091864281cf1bdc09d407b81fe01ec05d814d01ce00840128f430c9218ec7ca40e7828600840a0864901ce05cc7c9863b004a3cfa0b9cb4b004a3e5c31d8f4481cf05040738f830c7607ea0a1c0210c8e050c0ce816b804a3cf20a6c1290176053433084c903a50536094814d0c8e244431d8f3c829b009405d40ff8176105c07f86fd066a190c4a38ca90f5e296a07fc0bb01fe48643348021247613242b1891081ff02ec07f8021003638ea07fc0bb01fe1ebc094864902860a447c18f9716963e4a0a1c6471222082c7c04129804202ea07fc7af082e018c33784c90252008448840e79c6e38f45a58e30809f013c07340bb817603fc0a1814b9e72192431d8f7c8287005c03c8e2e81ff03fc42780cc81d31bf43218335040a1b242168750817702ec03c80e90c76052a074c079028500e601c902e817702ec07486fd244a0cd410282030d921b2c3a88651084103a605d80cd885e362496b80cd133e325431d86c506bd033622b842f094601cc3168db90b9a29c205dc0ff017601e40b940bb81d202ec03dc3350dfa1f4422c807a817703fc0d680e9019a02ec324814d233618ec00e9042829b05342c8801d121222b4476816b0c76456c567919e82d7411c4d7902e829b01e40a640bb82d618ec05d40e981fe03a43248647231a0a448c440e9819a03fc0d680e9066a1bf465482190b3602dc1ad40e98c92191c074919b0522464a074c0e9045e068c2c8801d04820ccc31d82050e96467a120d045052241020d1d18311521322074d1a105224662066c0ff019a07e456c86872449033607f81ad034619243238241019a466c43e9192819b090c03c801d048e03d4199863b05ba0814531919f1d5a3c6c45d82b701d209f43ed8255019a0f644d44247a08a21f48204243888222a4264915a848305ac31d91a0834703fc0d680630cde13240d1416b803a412207fc84f01fe) (q (ReplayFast.packedGroup 6 0x2561ec83110dee2a1c505837d06e604144a7876d0322037a048c66304d61b9c04a8b2f0d3e07d459480011331015e311860510520372029c04d00a60c5c02b8b3d04f5015e026805304d61d5c03e8309044e07ba02ac38719a5014e029822500da0ada029c01300a6013402b81f702ee03d410d82530f71014e026805300ae018c4cc866f04064b3c182826307ae04144b08a9d06a22772029c055133209a4007831f04fe317c5da864100a617a416d810506fa28dc15383d10c3a03bc17e862f0121015e026806d0026015c1348055063e2ed462f89990c82014c0678a97044617a4077837d04c228da02bc013009a015c54289b118c60c3459e8223020a06041be824500b609ea0c1c15f0979015e026826304ce004c0858105167a015c0c0c2a704f5015e009810b030601340368b3d028e086c1318267020a0df400980f501aa015c197818107a609320c1c95102a906066e584050825049e320823d05ed03761c380f900be0612067c63508722b8a02bc64104c608f4082832f05f90136067806d009a015c00986330055033e02b83110dee0134067800f25c207d40c986511271033e02b81f706221bdc4ee818113620bb4113832106260f9c39b4057809a049c02b800f019e01b4904847d12722c7c0e8857703060e24512862f0722037410588130989033e0268611009a01cc0678195037b009c50b41958096013403980130705033e0ca800f019e1bdc188886b00564b840fa80f504ee064c16e8361019e0654007802b01ea086c97c80cf809a0654067805708fa003c0369209127215dc51281d107120e442c481830c5e2c7c30884c501c20e3c10d4195824e0c440de804d00da004c0f689b113ba00ac501824f05aa03d43198195258a143408d813d0921049e02580dc8237009c011904881bb013406e8013055a046c00f80190439046e0938bfb25ca046c136845e870b009c3c4434d804e205206ec013070902ae333834d01a2037431e85db12be02aa1c2c38501ea086a1c4c45124fa238c2084385809a0e0e5fd827a86c31ec4328824285bb18b42bc87d5258906f60de81ed05b90d6e07a83498032219a16ec2dd037b01340de80cf037a0134007806d2412184449c8b1f030618bc93e85e50722162426280e1063106f6025804d00da00640de805d003e38ca0decec3065606f21a2c0191d650b7603682dd00160c6601392e885bb01b401580f5004e242a168c59509a109f600c8ec2844b0c24112410b8612089c0f9404d8026009c085804d0056285c0f6c013134a00aa026cb3d0216009c03680191d2e013450e804a8217009c085801325c208a40f6410b80da09f4026801308ae042c17a428b803e3dd2085c27d00da01340854283908a211c0e7c8bf11620b72085c27d039e009c00984570f1203d41c1810b102a004c00c8e231d5a0d2400f88bf06c221142c3427d967a009c13e8a1d1e9109f6025821b804e3d220e7c027002601b40e7802b01ea269448541ed802600ac07a89a51e91073e0f680b9039d07b602580270032004c03684571d4d073e013806d0026115c16841bd8c8a3afa0c0c9b1147a27720b8c6fd01f20bf40c28181066201640e74147963e102c20a410998ce31ac20a406d8e060e24084817b028e01b41c3805f04064abc4ce810500260c620a3c0fd0e060e2c97d85b51a9a2b7463381ec80db0424009821b002609641848703021205ec1c480fd07fe319c28d814702e204240a3801300d9051e1c4804b01fa1c0c00983ff0a2e25d40de834504b204240bd838918ce4c9c0a3801304b20c2438180fd07fe146c0bd827c828f004c4ba8027005a051c0119044828f051c3229040837b04241c4808b037a19c20a3c017028d05c6397862b06b605c4141406d8e0605ec1c480fd07fe319c12c830900d905c61bf817080db146c993806d054a2bcc1bf82830c5501b6009825906121c0c07e83ff0a360d6c315848300da0a2c13a435b802624dc12c83090e0603f41ff85170a3613e42a1853f021e0dfc241827500d909f613e862b08721044271865b04460414145c99d065e04ca13ec013126e0964184870301fa0ffc28b851b02f613e42a1853f021e0dfc21c827d02090a0e07e8703005a1afc56e81ed80b214fa0dec1bd0e0605ec009825906120e1408280fd07fe146c4ba82230dd22a1455389ff250618ac0f6828a833f17e419f81ef07f20a0a0bdc30d265904260848c090712004c084817b004e096417f870301fa0ffc2868975005a067c852915b1f9e3c6c8c191f30032008c41a8ead208a208447780752329067e1c48013021205ec013825906120c3438180fd07fe145c28d8975005a067c0118ffb074e0d0430a8105068a10e413ec6ed0446196a0cfc109033e0e24009810902f6009c12c82ff0e0603f41ff850d005a012c1ad83cb23e6006417a8835078a3a5a084c027002625d408483b3005a007c309805b04f90426013801304b20bfc38180fd07fe14344ba8389005a0ea4852915b23423f3c78d836d0212007c2cb8f7d17f6460a1d4c38903ee0ea41ee43eb8b2e0db408443dd804e00b41c4804b0032051a1d4c703196e02641d4419f8cbe004c12c8309061a1c0c07e83ff0a2e2bcc0cf82a487671c0c65443a980260964184830d0e0603f45798de3054a0fac4ce80f107ba0ea40f283d10765) (ReplayFast.packedGroup 6 0x24e00f80931dba05fc7be80e5809a02ae32481a2812701340d180871efe3ccc7ba8117014619241bc827a8083120c564402f8126010401780f5015618cc0138a4a8157009c05589fb01ea021c10d818f023502ae07a890a8127010402680f503210206049818902ca12ac423824f11620492020c02f0082020490b80e5014a009c09a825500ba021c0558019069a3aac757828d240221bc32388ed1d5226e455040ab814a021c05541358c92191c78d887d1e2d0396043809f01ca04d42408027111e04fc7e380d71f4104fe043804d027e028c03580d7230d04fe0148f1301ae255209ac027070a021c1e5801904360bd41a68031022e398208cc59105a1039604383190902009c8be8fc91e2a464408b909e806307040184081a42e0392018c031132602042dc40e5809a047c01780e500ee0294055c0ab04350396017814b0902039402680a3004e2282072c04d2515010602080a501ca08bc03b821b0dfa040c19b80d5032e0c3c544838d10aa1d5456b40e5814a013403b822f0436040c06a8119037d0106017816b02e2485c04381fb0dfa08bc026819502060cdc06a8197061e0d8c544838d148e21541e68755026a05542a7800d0082031c247815f03060b2c09f841508ce009c34c864710ca45fa020c00d01ca01041fd4195810e0134013821b0902223c051802302363b9c0358f9a82e315940ca8103066e03541878171032f12043e7416ba42e08bc026816b032e021c0cf810301aa06fe1d18278833f021c01380230922046c81e8ee7022e3e6a0cbc6fd045e013408f819502060cdc06a83a3062a287c4e54195809a06460138ac282d70134240821b0233040c06a81c107462732017c0fd005e05ac4bc851f0322046442083f70cce2abc04b4119810e232c37a822f0232378c366411992d625e42ff83c30a3e05fc46586f5023216fc0ae88830c5a081431886970bba066c39181550c962154264838d020a19c40f286a506060b3406441198bfe0f0c28f86f5009a07dc41b81950c6a2c8c29c85730286127c25e81190e461a541da865b134608b452982cf137e4b4c06341958bfe043c2ad823115910646465814b80320652017c02f0e06065c0528703196e052a0c0c517081d052e00c81c8805f1c0c0b5804d005e06048f681bf009a028c0a581910c92067c01391831e36045c8d0419f9fde3f647f98fcf05023fc20c8c703004e06420a5c04d0e06047c0cf8645004e052a0cfc04d033d0606026816b0e0606040dfc087246a047a0c0c0190301067e01390ec83030134381802f014606540c086491d723b5476b8ead05023b420cac04d004e39d20c0c04d033d00be0c0802f0c3206520cfcde3048100be24080590e0600bc10d41919bc62b620c0c4810e06064430c8703009a060408f804d0e06005c80b8de30ff50646240819109020164017c249038202042d0802f09f211120c8c04d023e06046f1804d002e28ea0c0c04d023e378c0c8416b82d606020cbc04d0276047a0b5c05d02d60034309416b82d601fc10d41818302021c0269339023d06060c085cb032e000c4bc896b0a3e077402681f706ae226421c87c90f55065e28f8d3508264a6429b8541032d06060c0804d023e0d040cac023004e23420c0c181001a0d0410d4191809a26020c0c18100a2184a0c0c6fb1bc60d0407e86fb07fe086c227840b0b8e146c28b843a82ef09840644089811219e20a3c199045223e48ff843f25de051a0b8c765079d053637a923a828f1c7c32d40b78b0a00b405b835e8213169c0a640ef8ede09c2067c43f0452066422785fb0cf102de00980b7085e2b8a05ac0f71dd5023e50e8199089e03dc047405381ea014a056c02722a9014e184874e809b014c0a0804c80db0c241f182f880a7014c03b804c80a701343d7806d00a60c4447c8b3d076d01b6026921900a602b40368013021602d415b83b6815b013490c806d06ee1cb4026921900a601b400980b715c610bc013801916a9014e056831111f2013403680cf167a014a056c06d015a037611282b6815b004c08580ad009a48640368053016b352c1af81851dc502b605680b509f60bd205acb57015b004c056804d016a042c06e80f501aa13ec06f878506c6041411181f1049e08d443a88c3004e00641c28e6115563ab206ec457043502b602692190026013403692b1064e03e40c0870102f6041411181f104e617dc1c58109028e05c42d280ac816b01b405a831111f20d6c036804d016a033c18888f903ee00ac5438a0b0f0a003c1b18381033e066c082822313a2093c11a8875104a0d140268c1300da00647218ebf1cca01d471240cf8622226c1df80ef0f8a1c5c3c68393020a088c4ee40b580da0acc0678177016a01b401380dd231d033e0368019051d02b6067810f1aa602b20c2c22303e20b640c6417782ee013400588f9033208940c2806d06ed0616172838113be09cc0df816e82ef004c0bb806d06b505de085804d0f0a0604082822302ed06061c0833124ad05de00c81f1009a486403680cf004e4bbc93a8ea680a7006402940ef8e020e0419882f681bf0e04197890681bb01340368a40812b164c34d4053804e0ba4757404d80a60c4437b804d07b2025413582eb0cc627449958a0b044e2b8204ac053062223e402686f7012a000c07a92e103ea064c3b583610435))) (q (ReplayFast.packedGroup 6 0x6c00a912d0e3600a2091d14913ae0ab474880d9803644b2053c02d225a008400d802500523a44814800d0edd01be094866108f6275c1fb802d00de00a406c8123000200143c3841513fa094c05384c502b600543f88e8680df198423d8b1d134201bc087843d041902260448103218d0226524812f0052022474480172042006c892842f15f2148c4f88352825f022409741038026115c11980898112446c006885d224a0084014802503764082044c103087e113c56891350c8e431c0cc82290111040e08190c703de089497c82b682072174892823f22663c0c12a80250fba0084014848109a240847d9844f23fe119c28689c523de0bfc4118103118213cc89d423f949200b489285cb164908ce592912483df08bc016912500962c920f6c015005107ae010802883cf08fc89541b98372449424c912a8373126c24b9136803b007401441b7838e43120c2c01d004600a20a3c185031a0b4c0f5411d8c6a1dc45b8411b92c60cb451481048157084c5034065862208543d991fb03de047440e8a0a805302ac0f3818300ca491c0db80288157491c032c85d089e06e411980650156060c0f6847b08ea3da40a3811a83db07b47b24065837208cc03284cf01b506e60dc885d253d08ce61493390052060a0dccf7100ca3d9c0dc818f1ec906e607a885d1ec610fc22791ff001a019423d84751ed206e412441ed9ec601947b38f6f1ed647fc227850d08ce13cc9218c1e83cf07b40f38f6883db01947b386f7196e3d940a089f91ee1079e32381ed034506e620b82411c56191c97c81a2805300a471580ab8c8a19247b48099034500a61208705167e091c0148f6500e6099c19580aa80531c14123842f134a00a40328f671e62143c22080171e6e1084247815b19b2130c90c8f70836f13ec5b240e5836e06e40c1828d01ca01920ebc105129e20ca0dcc5cb036f00b413c827b00c9067e38180fd0a3e25ac4bc84390e46074c3d541899aae290c3b841838306010c7b6818900863db442e80191c7106260138f7c8307013400983471ed90366156847b112e036426e81dc82a3258c109815103ad04de10a83bb04d6198c0db8c1501bf0ef40f7406580ca03f401681891ec501960168f631eda192432281a31ed202640c14045808a010c13f802d1ec6009479b82411c5623bc00680f7089a08ca022c04504fe00b47b180251e6e03dc1208e2b11de0ca40cf8f68808b1e5415f8c09005a04dc07b8013000e019406f804503ce49643e1404581ee1bfc00983ff0a3609b4242930313ba0dac022833881bf037c54240658782019209bc13703723ce2146c2bf008509fe0268087034502160428042846f08dc88c426d81ee185429c826c83e707cc0aa425388ba13f412942799312010a120c01b048107ce1ac835d03e509961d08f628153018c054420d88f606020a9c00d073227dc227410981f2017c182838700aa0dbc5dc8265122d034602d86c104620aa406884b302121394062842902a611dc192899482a7054c03e826f04c208320a9c9d502a62dda13bc05b00fa093414d82fa84e70b1c1798642807f00cc01f804284e3012486641518cee37bc0a8887881bf1c0406f8c9102920e8c107426d8dfe1464283408d811a4242115d1ff087e23842bc822a807f03f401f400f801e0d1a134c0590189069e01990c2815f0064134885d085e069c057426984d2217400c8291005e3a8a134c019085e02bc42e86491dad099e1af8b050dde0fe43d640af809a02bc54d81a28063485c01842538a4a2a0c93e845c84932b8c2bd8a80848300547b1423d847a016c7b3423d804a1adc1cd9022846f013486a808722bd08d68cc808721d108c615482c70f2e12cc068863d0e290876105821d204a0d0c319822da03e049400d8f37014a392210eca65045e0b2410e8401203e006c0258e48843b0874102c4170409089e3198a30843b407c105c85d0f7200b481189a50416407496d92d7095a408490b8ee513f240b42478b3d169a36240a09025160a0dec11b902b06c61d1492b420b934a00b48118b650e3640844fc8877205908160928f3684073a3400b902483f7191c0b84125804204920eec4631b2211820e8c47f0c7d072630b8462837f3a343228e90833f19147b64173885619bc32181731609065e3239148832b191c894419181e600c20c4c8cb0307006c715417180363a320afc063112e0f7c1a183f70b3a2aea0a5c0251f31049600e901e81c31924896408186e20a1c369400981c20024028859706da0202017c02f16ba052c092802f10ba00640af416b89920624338415f82d605c40af82550c8e1924043801f1c6e38f471a8e3924021bdc43a8cb711860a7c3678d8882e31924043822f1b124b5c5a68607095a05c40c18189885e1324165840f13e21a2c21a810e83074b5c2568eb913f23b5a0b8c671099207220b5c6470c92006496d801f1c6a0da471c415f803e38720a5c02f024a21740a5802d05e1052e3238649005a00641a48ec31d7e04fe57c842f0a4627c2092c02f024a0134024804d10ba04d600c8e7c815f01340574125805e0134049d2db034500be049802f003e0492074c13b0dee03a2092c027024a3de423d844f04f5024e017809301ea0a8a092c04d0237191c0d14093805e009c049801f1eea3ddc02681a3010e3dfc00c818f1c5d) (q (ReplayFast.packedGroup 6 0x14340bb912d1676336489841778172052a0abc1150112164c45f88af089212240088157067a1bdc6f181b91ec625bc1c781ba82cf2b44743415d8076029a0adc0a721890556046814b011a08240a1414b8c9243120a1c645225104ce0d2802d218901a601685d500d2108421284e913d904ae25c85d48223013418a40f7802e02647434053805a3ec401d808d00a6052a071c03b01b1025e00983990df6190c07e830d07fe0414152851b044607c416c896104c627fc08781d10c7e180c2d485ab07c20a22029c0530c8a03347db40538e0603d420b86490c8a047c7db80130132014c12c8af307320ffc992830d0a360a94087832f133a150c09940619ada1952022c21b032d010600b8ee6807b022401791528077010428f830f0dea01143b9803b1646097c2b98723081e179c321403b80c203dc07180410616147c4ed858304be17fc07e832902fe172c02287730dea00b42ad8155012e2154390803b03ca04b41b181ab02f2289c96980a3247601f408f803d004e006c7478e2111663a4a01ec15b02ce210c40f801905ea388c8f88ea88077010428f825f00c203dc4ed85ff005a156c37a830b0b96055442a80450ee6025c07e817f061e37cc2c1879306520f0c170812b02fa057405185bf0812067c32581d30c8600ec088923b0286056c017803c82b7066c0444143804e006c5928e211d1a16dc7424111805a19c434b8177022100ee185830f005a033410386a50d2e0b5c01d80c502230e8407240e38222038a020c51f13b6097c37a87290e4e07640e98a8f00821e3a071c5cb005a01841c28e3e80c303f4194851f13b6097c0228773005a279c02189c90c76038c44181cd00c104462e5802d003604441c28fb0822318ec00b8f9a81ef03f419485cb06ae1d940cf406187ee2abc04b40458dea147c016804501ee056c0e180fd12f2141c0bf83290bfe0184441855b106e2c8c2b981110285044e016811280c3018402141c381fa21045398b1d02b603dc1e186f50a3e25e4283832908a2169c22a8043081e295c33d415b8c7603de022815b078600b489881c301ee078690e81df80363a5204bc51f012e21020e1c15b008a00b48988185804a40b2022c15b0b9606140228279005a0e820ddcefd1d0d06160c280110f25065e0128dea830b147c37a802d066a000c4bc85070b3e1aec0168335000625e42c182ef0a3e4bec00980a30b3e2cec1e1840f14ee19f40628197011206140cdd1291e023ec438790c4830b00b419a800300260f0c177851f081e167c59d8a7712f219f4062819703f606120cbc29d0bdd0616016811f055e041a0adc02d009a056c043927b023d056e01680270a3e47fc40a4139a046217c42e812f804a449a07dc0f5033503ce4ad911881bb19240db406f868601ba06cc645011902de6a39128814f1924046c08d005a44b405392ec816b03ec2d581c32555029e04680f3219e023c01880f30096433a046c0f3219e0374748808d212203cc867801325ca07b2046c0f3219e02348a680b5011201cc05380b7225902d6018912101b2452407990cf011a453405a91430b2634fc43a8923243245441b68394816b03648a48031224200b4896812f22a216dc78481eb0062448407990cf016a00240dd412f811a49ec8a640d981e6433c06c80991d21036606c808d229a197407990cf002600c4890802d10ba378c8a18e91002a005c01490290972221449b852721221b5c380915081e703cc748812f0052036404692db229904be09c80f381e60224053808d229a03cc0448073225a065c56381ea81e703cc8a1808d229a065c32e808b045503ce0cb808d229a063c079822a811b056c896808d011204bc7488015130600a2046c15b225a023409181de82b7006c748812f8246450c046812f219e191c06b844f030a4522091c02d225a04bc867864722920094010801b205200a474888ef02464542079c4cf22a102360469029004a005c896885d1d210236848808d02b644b407981ea82b703cc01491510d4e00c4890802d09f6450c8a783970ac20222079d15102b644b4016914301e627e404440f381e6485c240842b095a0ae20adc0f309024bb2046c0312242424409786a7011a1c041c58c0f256217dc04492af229e0dec5309148825f04bc0ad418588f60222097c01b1d22037400d8e91011e00c400d804b1d21048e0189121014e0224016912d1632424415a836d0b2e22c44238fbb240a002478440b7803603747484031816e048c84887ed00be0e1c018912d005a04bc81481850052247412b80ca830b00c4896885d02730054748412f830a048c84892e5002e00347484031824642443f6915101f20e1c02f812f016e0224018870303b206c46548513255e3eec19d8315093a45343da921d07e60eac1d6849520520d9c748894102fa04e426a8997145a28bc3bb8a228063105c09190910fda454407c8387016e02248a180252052085c06a914f15b600c401441bb9d22005c814412382463a440dd81231d22036405b808903bf4cdc8a14123816e02240f0914303be0034010812300510786006802d01fa44b40ba81ea83bf1ccc89641bb805a0362097c12f02b72cf4896412f83d6004c091c1bb259102de0ad90cf025e40a405b8025225902de03981230ce6056c86781df016e07820adc647024504be07a8a951d22) (ReplayFast.packedGroup 6 0xc0c341cd800620ca0e4c0030901070e001853e837b000c1a741bb800615fa0dcc00310ed06ae001921c833f000c3fa419d80060f920cdc0031551065e00189aa8327000c54541858006114a052c003014905fe0018a0a8057000c015417d80060ffa0bbc00314f505d60018bfa82d7000c9604137800647b2097c003136d04b60018c408213000c0ba40fd800604b2003c003000d03e600182fc81af035c07c80fd034903e606b80a904ba03a6001806301ae02a408483e501f20694324808d01d202ea084c0a900dd03e6031832a815302a401f40d781f2035a030c21100c103e627680a90065035e07e80d701f102ee00180bb0dee018c1f2866f055a11ec1dc81c90c5e17643e481dd257209da07ec00300c62b4a07cc4ed034608c413840f581e600ec04686450c92452c07e90d281e703cc86980f5167a44c207ac0f321a604dc0ef40f3800603d404480f322620084014812b1e1a3efc07c800d02ea448c12a810881f303e4079c12f01ea05ac07940f582ee000c0f080f482ef03d402e81ea81eb03d4898416b845e4b5c96d84a5096e05ac0534151815605420a3c215028d05ce0dc8a5082bf00b40af4045882e01120b2c0190481049600f812481df03bc11841618022116a065c05901950566039856082070134081413d80064ab209cc09f034504de09b885d226104de001800b004200a48f68175009504be014885d100504ae0019216824f37dc223410980061104240844f212a1fa4233870b23dd03f604c812a81e7448c0799095024e022407e914702124cdc89840fd81fa04ae74a802d003644c2093c66f021244c4156842b00e605cc26482668213077c07ec003001a05d4014885d004244c207cc1df226103ce0799131004a40b410b81de81e7217474a80f309f61472079c0f90cc6452c59e80f281f3000c075805f01f20dbc1c3830509921af40c38109017e4b5a07ccaed085e21741af82df1d2a091c133812b03d903d642e80731d2a158428e40f38c8e434a075c0030695037e041827081af19bc061c6490c861bdc04640b38066431203ac0d7011100c60d180830185002600d8e84800b013404381c6800702cc0018075134a00c4004800501ea237406b821a8167009c0044003934a000c004800501ea03f43198647004e410203ac00303c60672018c0f501fa001400489a5147d00260028137001203d401889a5203e01d4139820480eb001407a8137134a407c01880fd0fca1f8c0019027244a40ac0d78227011100c607a8005026e000c00486631461000e018804d000a04dc07a80030416042c14292be8063001400480f50092068c03a9014800b269409b8023000a03f40974005800a00c41488008800b008c09b800501f2037c04480eb0165037e01886f7247a0022059c025004600c437b80b3026e00140ca8270800b008c01886f7016604dc00480f501f203f4001800505d6266418892e103ea037c91e86430fd2051409380f30326022416e879106620f541b0864d0ab217440128c25058230ac354912a81e704dc06f8023134a009489840df8f5e0022059d23b001100c60118137001200c400184570c9219140128137100a002203ac66904e5002607e800302ee037c07a89a501e6269406f80f501f2274c09c80df01ea01d400480b3243204f40448025204e06bc912902a827b02cc00480df01ea009410e40b3801204e406f80f5016616540c240b380ea037c07e80b3027a18cc0b081591f7e062c7864159801204e406f836d02b21ef47db8ee1043e4a84371415981be03d40c580251dc904f60598009134a037c07a808902b2062c09e816502fa3b920b2c025001104f600480df01ea0612059c0090272037c07a80fd027a18cc059413d801204e406f80f5027a02ce044818506da02cc0b2415982fe002209ec00900ea04e406f80f502c204f47728f0d06da2bac10f413d8012037c07a8025205a065c812400980ea269409c80df01ea03f480f8fb1027a44c42ca8009011218cc0b0819b225104f69058075934a04e406f80f501fa04f480f8fb102b2022400491312432197c8948683225e005c06d8e868013002489481151e02161c08b8845108e073c862400980ea3c0400b8e87001200720acc0df134a04f47d8813901ea03f4319866b225244c42ca8159188e1434904819b9e02062c0cbc25b095505661b6901f117e21144388017240a0c047438f01143a431209ec0df027a05620bfc0df02b300943de413d934a04e406f80f501fa00940ac8ee5027a02240be902d2432197c81381af2056036c0cb417d808a0024102413d81ea037c01281591dca04e407e8633043a4824812902d0a1a16541b6813d0d0248a20acc0250272037c07a80fd031605f40448633043a4094816825b02b105f63208075204a493432e902d02f3409c15a8c510b0d02ce4228847117e22c405940758b2601d4236870a827304dc06f80fd01ea04e209bc0fd026d05de1a38032826f1ecc01940df8006115c01781bc81530eec031866f026e0854054831d02ee305406f8b7682ef085432a82391ada0aea0b3c5971165045605c90c5022a055e59d80a6822b44c40bc8167017243148938115011216440bb823b0a1a004427a80a702ae421c49b8efc82f302e40ae90c482ef2c847b180b9218a05dc0dc836901c105de59080890476)))) (q (q (ReplayFast.packedGroup 6 0xec037858b016a00e40388de3008e03864b18013042a190c418868d031901be037803900e20024038806f016a026486140b580de057401c802101ca009400d81e30e0600ec22180710c923a7c81c81c9016901be0138039807600e4026802d00e200bc080403f8256010a01cc06f0072245401f40b58666073a01fc06f008604ac01cc06f01c2110401f8039016a028c070803f016a07642218363005a162c381803b1bc6047c0748887176621cc324892123364684110919e81d301c4016915f1e1e45747e0816722b102d60ec844300e215a4196838d074a26c201cc06f0b161c0c321803912c61d0410a818d0d1a2a1201cc0cd00de280401f802d00e2038422087030886010c05189c91c16278c19682e102de02440bb811f00f2044c01c80b50082388a05ac36d04aa045c55f8a11021a3e6a01cc071005a00e201fc03f0646278a01fc70301c203dc02180fb0b1600fc1f9932d061e066c0d0837507560ebc0c480b501d204740fe8659031a2c8c158411d84d224a45db80f081d3110401680cd097a1bac074403f8e0600fc08280f71392010a074c443005a03a426c825f1b521a9207dc03f02920ccc4ab81c1136a066c09840f78e0603dc01fc37f007d03de381817b12c609d41078a8481c301fc01680e113124392070c1e301c101fe3308cba80df03ec037802d141201fc07b901e80df03ec08e806f02050476016912f00e244642219131019a44ac0d9802901f61c0c009809902fa2bcc1cc8e870a36043c00b81c5203d03ee276815d026503e609b81ea81bb007c06e40ef8aea07ca074c6270be100de6f1803681a30a741558104819700b402280cb00164a62065c125054600a204dc02d11060802048c3db039501c604880ef01d2037c066803b01a203e4003804d08821c0c07480df0cc606c405185970c92021c016919f2336026c14980711e3603940b380cb035103e60748649000e021c016803b234103be07484ef01bd02f605e82870da103b6006810881d706ac6ca40e9800e0134016811f0e0648ea068c007004e001c026802d01c203a40d180d1017503a603b80df025202ea070c02d21ca192401d918281bf00b401d8ad881a3001c02680d121c9032e1b1813c8177001c026866f00c6032c0d1408b88f6076a031c08b00c6001c38d815f13ae02ec3248027156a001a06ec6490305018e031808b007602ea031c0dd00ee018c55e808a81bb0ab404540cb899a047a045c08b012219bc003804d0196029406e864702d903762668ea881970244003804d0346191c0658f7910ba38d2065c01f000d02a61938769033d02460138006811700640034071807600b4003804d029e1924596403f865a03e2003c00700e200fa003c001000e00fc1dd896313320414150837d078e07a4122407d89ce1bba038c347000d00fe01f800680c3018410a818d121e0474977406180c235b44878b70800f01f40548089011603d42c8809100e200ac001805b03561bdc0038417247605c432381b6812300a40108006811703bc003407d8116001c010823c80e3029c03881a300b606ac083800680e303a4003c091015201f400380a301124cdc03840038cc61bdc0e983e907f20fc409e830b039a000c1b183550f4e1c9c2869228800f01f4038800701be068a003c091000e032c05480890fda03d403891cd1191001e02f8007001a03ac7108015005201c41c3805f00fa192404686f702fe0c3c1d8813d1c020f24403833e819701c402f8007001a03ac05480890fda022c23680cb1d1a005400b8029204a13ec03440cb8522029a048c7af011601c40488029002a02de42e8e8a812301f404581a501d63c14054808900e2016c0d58e8b1f6a024400b902300d2422c3f4870f0c9244fc148808c80d30e1c034891d019612dc076409181161bf4654825c80fb2cf4038c09100e200ae009802a80e302dc0488b3b00e2119c05480890116449c04880f500fa000402d84150a1a33641b4817280fb022c05480dd028a3ec408a8f01210e062c04491270b26198c04886c3000e00347438165002e407c0708a9101f601f2070c007001a3a1c00b901f02ca198c04883630496093413780fb04c1037608a80a90cc6022c048805f02821594050c007001a3a1c0b280170322407a038cfb1022a3c04331808b224e02440388aed210d01c605480890b26062c2c78127115622c4127881f108e01c4902816306c6028447a8028812302a4044808d02aa3c0406e846d2252024405480890116449c04681551e0203742369129210e164c7d880e10d36170486240dd8116449c04680dd0a1e3ec206ec0a90112022c893880b210e02340a1808d012320ac0a5408b811600b401d809100520e8405380cf2189024601d808d011613b402d800700261924099408b80360374334808b012205343c5808d0c8a19240a98e710456432a0a9c26b02d63a32048c09102a61bd404686450c92068c13580cf1d19024606e81530dfe1bd404686450c92068c0cc80911d19054e91d80dd83ae00b406e80e9804203a401440ef804206e401440e980b6035e009800681a3231c077813701a102a606b80a90e62169c0a940a981d202a40ee8e8d0152035c01680e9003644a20eec0a901c6035a0ebc03b0119000e00181d683a7000c13b41d1800608b20e7c003096901b6001806c830f) (q (ReplayFast.packedGroup 6 0x44a2029c00b0086191c0304043805e0014001800b0066455411b8053031e0eda020c00300b60104021864722ae2b441db405b805e0102021c00b0256068a020c005001601840198647022a44a2007cf0100b6001400580331e023bdc0438f1f1e2a063c1e5400b801e01340218f010016388c0328040808701340218fb1000a0134021806300560234009912700e2022403692e5210e164c1418587012a481402e80f480db01340218265001e000c025400b801601b2021c04312c6003c001801300560854418818d13ba0b640b7832d182901b60368150801f02e4026800f225201e601580d880e30014220803d009a004c4c48e8700560234322912900df2b940b24063809a000c4c4911880c30014059405b805e014e01e8003076d00f60018079001a014c0ba803c80a7033c03c80530346273c0ca405380f2113c23d828b0111000e003804d0006068c02d80ea8007001c037864700e2018456c8053232e1bdc073923b22fe464c2c882931ef200640014061800e013403880631bc60da4069822b00c209ea031c0070c9201bc01a8063052246848c1818f156901c600289850c8e001c01a804d244a05a4331904101b602c2037c005000e006475380ed0635014e0268234809f01bc02781370006001c025404f800a01bc02780030066022402981c916b501be00280530006013c03780331d263a1c0028033011239c4324808d0dee191c7468de31d1e2d2c0a080f280df014c001804f13123a4c0448e87002600ac085808d0a52035c09580591cbe06bc5e78cc50c8a3a3c247846715de3a32032c3331829014e0028003009e019474580531d4d01b60028033001601b2032c137000e012c0028065000e00cc0d29145011244744958157227d01960e48137000e012c032406d844a084c0558c330cee034408d81fe80cb00140038033034a028c044911d1e0a03d408b8fb4800700140178003015a000c0768005063101863c58669058e0aa41d28081017a12ec4be4003809e0184001805b0356009c7524003804e013c030805b0356013c030805b033a013473a8eb10b221924756800314a9018601783b703ee0184013803c80c300bc0fb8027031e08da02ec36305fe04ba029c033182a0ccc348404f80ba014c01781ab009e0eda029c0a500a601847388649011a191c43e8e8c80c3014c02e832b005606fa029c005006601460098174809f001411880ba808f4b5c49e8d888087001447d8032807f063c044403b800a03e435b4035837209fa016c005131200ca002c035005a0014324803b0305001600f800502ba00b601a81a3009a0014014802d006f033c1d04035807e010c01a804d006e01c401d888a808700bc01a4037806a013401b802d007e009c874403f806a00dc01380de806b00dc0028035007e0574865403f800a038a01ac12b000a00ec0468645000a00dc038802d00de44a2002c0050e06278c01f81bb000a00fc1e089e30646162c0218caf055e016497280470586013c06286d5006a13ac0958a52809f00142c58a0113c60c8c01f8043195e0abc972804707b608642d084a7021e2c8c027803714420602023c05915aa0304253803505b6294c1628930807f278c19680051402162c0488053010a010c65782af00c200fc0238bb700a100fe381803e80c349ec002405393c60c8c1968053073e0762029c9e3065a0c8c18681050b160c440a340478c5e189c2df8218800b01840f28569137a014c023800500c207941c08703033600dc038806d00ca0e74037c04b02e101960298047000a00ec032406d80a6011c00280e280cb029c0e34047806e01c402386711975011e01d8053008e01340e3802f006e01c423c404780a60084014805d00a600dc038803b011a191432480a5008e3a34009801723ea4092030c05300ca071c01b807100760184017847880c3014c03281c7007601840534065806e00ec009810b04b20c340328105012e088c0c482e303e101960308065009a01c4025803b011a0cbc322803704050196026806100260964186810b0076023401b8a97011e0cbc322820280c300ec2c583230312018402189c9065a28043818037005a01e4032405380da278c029406d80a6162c02980790076014c1918061008627241968a010e0600dc016818900cb190c0958065154a01b4078806f01221b6c028805d0402180425e406f806e01c428583c10ce101b601b86270872086445186530822387c275826909c9014606380c900a2294a032c18d00fa1962030c037042a01940308a8480a700dc01680532256013406f81ac80a700ec029804d006e00b406f811e80a700dc01691290c8a048a01cc07b005100de01d806f005e00dc2c5808d0c9200e401b858b00de00bc05c8a0904e100e601b858b00de00bc02980890682023422180f50072009477286492012032c5048f9902f23fda029c1f9006d00fe04d8184806f00dc38180e100f2378c01c8071008e28040da40378e0600fc03f806f005e00e422180f5011200dc009825902fa0bfc029850d0a2e146c066806d016a0fac847909301322bcc0d98025021e03940e28ff680db00fc3818037002609640be8a0f00da1c0c009817d0a36145c12c830d15e60a94087862b06fe29f42d581c2807f02e401f803780de00bc04687030c9200da05acf071e160a04776406f8e06) (ReplayFast.packedGroup 5 0x1c026809d10ba1bdc00e401f800a0a5a00ec64904f900663a2819b0222064a00bc009001a001a00ac005002a1904182838700be061c02b85c3017e29a200ac38700be001c02681f7076204f41e4833e801f01cc05d400b80be001c02681f7153a13fc1e4864100aa15741824009805a0054007800d00520034000812b000a002c0d3804b0011003e0058019009a005c0074019800a002c59e81a6802b002c04f8139019e013400a8e84802f002c024400f81264372005c00f002e0064156800b08f1006600281e30066000c0078017010e02bc4fc885d00323a6200bc00503c600cc0068002801f00140f180330006008c00281e30066000c0068005001e3dcc81986470c9245b409f9170801f00140f18033003e000a006c0270001002e37b81e3085e201c00588b502760944121400b93ea00140f180330006021c4fc80ae8007000c005803d002e0074324808d0dee0224001800103c6190c3b28025001a028c00780d5066e066c1e7400f8c8e001c80e90251dca045c26780f4801b003400b808900060004323800f01ea00840c780390f9e011201ec649011a1bdc00180010c8e3edc6f180251f3205047dc80170112000c000800d03c603d40b48b4b1f7900760018001004204ac01c4017800600040f18649011a1bdc03b813b004a002c0b481d08007192404686f70006191c0ac8cb7085e4094474801c8007003432381e30112000c42e842f1d1a108c96b8cdd002a005c293848f014600e481282c1037a03d2001c089001a000c0a0836501e9000e044859100050036002800d0112191c89f866101850036002800d204600f40008017016d00f60028c19001b0014323913f007a0004324808d0d6e002c006872f066e0cf429e403d800a191c89f803d22820da4053403d814e001422081e3007a028c0208b5d1e0901060028fb50c8e44fc003911d022e000a01ec00509f64514323913f000e44740a0812d01ea3c1412a898f027e00e2007c1410bee4092005c0010042006c02780388007050407a4001800a002c0198003008644640308041001e016c07a8fb10002110408b80a3007a01640e48e870142005c3e7901e807b0014021800b0066014c894805d000644640308001224e016c07a8041001e110437b8de30b22095401c817303ce2b2a000c005001600cc0218061032a0014021800b006602247d8805d00c2016c07a800322320104007806300020ee444b858300d6421c2d1803d0072022c250403d800a002c019803d0741018e0028043001600cc01e8e8700de022202ec005001600cc021815a80b70014005804300c200cc05380050016010c01980531676))) (q (ReplayFast.packedGroup 4 0x4c22b8005001a0134016801b1e0a00ec000401b80120014006802d00ce012c00984570d6e0002008c01100332cf4006401180020034026802d002207aa00ac00d009a00b403c401180a2003600281a3005a003413892db00020694007933921a6041c01680a5007d003600681a3001e13ec96d802301fd003e00780010022068c024885d25b604d400780010022068c01692db04e1004606b800f167e0002007c011001e0024026802d002a00a400bc1370095005604f80ce8023003c0138005034602940e480a3005a01d40d2400f800e00bc20b802d0036013c1d08028801700bc0034009845e001e00b8009003a007c0088b0710ba001c0b08035015e091c5a6800f08661c7c005811906ca0a62008c009002e007400f885d000e003c01a804d00420424008842f015e36242938025002a2c143ac857300621bf40548807003100c60028007006a013412180690232028c27b8cdd117a241432391ab05ce46b200ac85d000e01340848011006a02bc012842f001e198c1489225002a028c66e87d6802b00140078007006a01a41b78014804b001c007804d13f200c2010c00f008d007e0048017000e013404181a3111a037200ec009002e001c026801d010622344c2801f03450076002801d1952001c026809d10ba191c430401d800a) (q (ReplayFast.packedGroup 2 0xb400881031a7e248c43a8593009a003c396812106da0c1c3c18781057a0a543888cd88027002400a801d001e0034009804d005a007c49b908d03aa065c184830d01aa0cdc07782a5079a03f200fc02d001200640228000802f00ac00640098012007400b800c803b0064006802d009a00dc014401b801a) (ReplayFast.packedGroup 1 0xb005a000c0028009002a007404f80190002003c006802d009a005c0468013000e03cc37c924d02e1001e003801b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40745 : (runProg 6 (evenMask 217) (s40745,get4 s40745 0) p40745).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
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
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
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
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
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
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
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
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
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
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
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
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h74 h89 h98 h115 h116
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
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
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s40745 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R u48 (R u32 Z3283 32) 48),Z7303,(R u65 Z20 65)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4919,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1656 96),Z5810,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2429 112),Z6680,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z284,Z3539,Z7409,Z284⟩,⟨Z1144,Z5127,Z1144,Z1144⟩,⟨Z1960,Z6012,Z1960,Z1960⟩,⟨(R u50 Z2752 50),Z6804,(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨Z472,Z3831,Z7548,Z472⟩,⟨Z1327,Z5284,Z1327,Z1327⟩,⟨Z2121,(R Z6186 u74 74),Z2121,Z2121⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6962,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z667,Z4768,Z7772,Z667⟩,⟨(R u89 Z1505 89),Z5564,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2287 112),Z6396,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7147,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3375,Z7324,(R u3 (R u1 Z101 1) 3)⟩,⟨Z1027,Z5001,Z1027,Z1027⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5849,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u48 Z2471 48),Z6718,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R u3 Z305 3),Z3620,Z7456,(R u3 Z305 3)⟩,⟨Z1185,Z5164,Z1185,Z1185⟩,⟨Z2007,Z6052,Z2007,Z2007⟩,⟨(R Z2783 u114 114),Z6827,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z545,Z3870,Z7575,Z545⟩,⟨Z1385,Z5322,Z1385,Z1385⟩,⟨(R u98 Z2176 98),Z6260,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2991,Z7012,Z2991,Z2991⟩⟩,⟨⟨Z707,Z4806,Z7795,Z707⟩,⟨(R u32 Z1535 32),Z5624,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2328,Z6440,Z2328,Z2328⟩,⟨Z3155,(R Z7193 u74 74),Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z185,Z3439,Z7365,Z185⟩,⟨Z1083,Z5058,Z1083,Z1083⟩,⟨Z1871,Z5870,Z1871,Z1871⟩,⟨(R u113 Z2515 113),(R Z6755 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3703,Z7487,(R Z347 u67 67)⟩,⟨(R u32 Z1210 32),Z5213,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2026,Z6100,Z2026,Z2026⟩,⟨Z2821,Z6865,Z2821,Z2821⟩⟩,⟨⟨Z574,Z3886,Z7614,Z574⟩,⟨(R u32 Z1419 32),Z5459,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2227,Z6302,Z2227,Z2227⟩,⟨Z3031,Z7065,Z3031,Z3031⟩⟩,⟨⟨Z761,Z4850,Z7829,Z761⟩,⟨(R u32 Z1578 32),Z5701,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2346,Z6570,Z2346,Z2346⟩,⟨Z3189,(R Z7229 u74 74),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3467,Z7388,(R u65 Z238 65)⟩,⟨Z1121,Z5077,Z1121,Z1121⟩,⟨(R Z1920 u97 97),Z5966,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u113 Z2713 113),Z6784,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z380,Z3760,Z7510,Z380⟩,⟨(R u89 Z1281 89),Z5253,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2067 112),Z6150,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2864,(R Z6904 u74 74),Z2864,Z2864⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4751,Z7660,(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1458 96),Z5508,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2249 48),Z6348,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3077 u52 52),Z7094,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4887,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1633 32),Z5742,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2385 112),Z6614,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3225,(R Z7274 u74 74),Z3225,Z3225⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R u112 (R u96 Z3309 96) 112),Z7307,(R u65 Z62 65)⟩,⟨Z992,Z4931,Z992,Z992⟩,⟨(R u98 Z1751 98),Z5823,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u112 Z2433 112),Z6690,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z289,Z3572,Z7415,Z289⟩,⟨Z1148,Z5139,Z1148,Z1148⟩,⟨(R u98 Z1969 98),Z6026,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2762,Z6810,Z2762,Z2762⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3855,Z7559,(R (R Z484 u2 2) u9 9)⟩,⟨(R u89 Z1335 89),Z5291,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2134 u97 97),(R Z6202 u74 74),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2958,Z6968,Z2958,Z2958⟩⟩,⟨⟨Z671,Z4776,Z7777,Z671⟩,⟨(R u89 Z1510 89),Z5577,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2306,Z6404,Z2306,Z2306⟩,⟨Z3138,Z7155,Z3138,Z3138⟩⟩⟩,⟨⟨⟨Z141,Z3393,Z7329,Z141⟩,⟨(R u116 Z1031 116),Z5028,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z1844 u34 34) u52 52),Z5855,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u112 Z2475 112),Z6734,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z310,Z3660,Z7460,Z310⟩,⟨Z1190,Z5178,Z1190,Z1190⟩,⟨Z2014,Z6068,Z2014,Z2014⟩,⟨Z2795,Z6851,Z2795,Z2795⟩⟩,⟨⟨Z554,Z3874,Z7600,Z554⟩,⟨Z1394,Z5362,Z1394,Z1394⟩,⟨Z2203,Z6274,Z2203,Z2203⟩,⟨(R Z2997 u114 114),Z7020,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z723 u74 74),Z4812,Z7800,(R Z723 u74 74)⟩,⟨(R u96 Z1549 96),Z5649,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2333,Z6448,Z2333,Z2333⟩,⟨Z3163,(R Z7208 u74 74),Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3447,Z7369,(R Z189 u67 67)⟩,⟨(R Z1091 u81 81),Z5062,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5883,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6766,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨(R Z352 u67 67),Z3710,Z7494,(R Z352 u67 67)⟩,⟨(R u32 Z1219 32),Z5220,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2032 48),Z6108,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2828,Z6874,Z2828,Z2828⟩⟩,⟨⟨Z591,Z4736,Z7624,Z591⟩,⟨(R u32 Z1430 32),Z5476,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2231,Z6318,Z2231,Z2231⟩,⟨Z3038,Z7069,Z3038,Z3038⟩⟩,⟨⟨Z772,Z4857,Z7848,Z772⟩,⟨(R u96 Z1599 96),Z5712,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2351 48),Z6582,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3201,(R Z7258 u74 74),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z261,Z3512,Z7392,Z261⟩,⟨Z1127,Z5092,Z1127,Z1127⟩,⟨Z1927,Z5974,Z1927,Z1927⟩,⟨(R u113 Z2720 113),Z6789,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z400,Z3764,Z7534,Z400⟩,⟨(R u89 Z1287 89),Z5260,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u112 Z2074 112),Z6158,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u116 Z2873 116),Z6924,(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z647,Z4755,Z7665,Z647⟩,⟨Z1481,Z5531,Z1481,Z1481⟩,⟨(R u48 Z2259 48),Z6356,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u116 Z3087 116),Z7102,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z921,Z4896,Z921,Z921⟩,⟨(R u96 Z1644 96),Z5746,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2389 112),Z6622,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3234,(R Z7283 u74 74),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3328,Z7313,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1017,Z4955,Z1017,Z1017⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u114 114),Z5827,(R (R u98 (R Z1761 u97 97) 98) u114 114),(R (R u98 (R Z1761 u97 97) 98) u114 114)⟩,⟨(R u112 Z2437 112),Z6700,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z293,Z3596,Z7420,Z293⟩,⟨Z1165,Z5143,Z1165,Z1165⟩,⟨Z1978,(R Z6036 u74 74),Z1978,Z1978⟩,⟨Z2769,Z6815,Z2769,Z2769⟩⟩,⟨⟨Z519,Z3860,Z7563,Z519⟩,⟨(R u89 Z1342 89),Z5303,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2157 u34 34),(R Z6230 u74 74),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u50 Z2963 50),Z6975,(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z679,Z4784,Z7781,Z679⟩,⟨(R u32 Z1520 32),Z5581,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2312,Z6420,Z2312,Z2312⟩,⟨Z3145,Z7166,Z3145,Z3145⟩⟩⟩,⟨⟨⟨Z161,Z3399,Z7335,Z161⟩,⟨Z1044,Z5037,Z1044,Z1044⟩,⟨(R u98 Z1848 98),Z5860,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u112 Z2479 112),Z6740,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z328,Z3666,Z7469,Z328⟩,⟨Z1195,Z5186,Z1195,Z1195⟩,⟨Z2018,Z6082,Z2018,Z2018⟩,⟨(R (R Z2808 u51 51) u53 53),Z6855,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R Z562 u67 67),Z3878,Z7604,(R Z562 u67 67)⟩,⟨(R u89 Z1399 89),Z5414,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2209,Z6284,Z2209,Z2209⟩,⟨Z3006,(R Z7040 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z737,Z4821,Z7815,Z737⟩,⟨(R u96 Z1559 96),Z5671,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2338,Z6474,Z2338,Z2338⟩,⟨Z3167,(R Z7218 u74 74),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3454,Z7374,(R u65 Z221 65)⟩,⟨Z1096,Z5066,Z1096,Z1096⟩,⟨Z1905,Z5934,Z1905,Z1905⟩,⟨(R u116 Z2674 116),Z6772,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z359,Z3724,Z7499,Z359⟩,⟨(R u96 Z1235 96),Z5230,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2045 48),Z6118,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2835 u115 115),Z6878,(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R Z614 u74 74),Z4741,Z7631,(R Z614 u74 74)⟩,⟨(R u96 Z1444 96),Z5487,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2235,Z6330,Z2235,Z2235⟩,⟨(R Z3047 u115 115),Z7083,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z777,Z4868,Z777,Z777⟩,⟨(R u96 Z1603 96),Z5727,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2361 48),Z6592,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3206,(R Z7263 u74 74),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3521,Z7398,(R (R Z269 u2 2) u5 5)⟩,⟨Z1131,Z5101,Z1131,Z1131⟩,⟨Z1948,Z5982,Z1948,Z1948⟩,⟨Z2731,Z6793,Z2731,Z2731⟩⟩,⟨⟨Z405,Z3823,Z7538,Z405⟩,⟨(R u89 Z1296 89),Z5264,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6166,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u113 Z2921 113),Z6937,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z656,Z4759,Z7670,Z656⟩,⟨(R Z1489 u25 25),Z5540,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2273 112),Z6372,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3101,Z7106,Z3101,Z3101⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z4904,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1648 96),Z5751,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2404 48),Z6638,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3258,(R Z7290 u74 74),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3337,Z7318,(R u3 (R u1 Z91 1) 3)⟩,⟨(R u116 Z1022 116),Z4960,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u3 Z1783 3),Z5833,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u48 Z2461 48),Z6710,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z297,Z3616,Z7429,Z297⟩,⟨Z1175,Z5147,Z1175,Z1175⟩,⟨Z1993,Z6044,Z1993,Z1993⟩,⟨Z2776,Z6821,Z2776,Z2776⟩⟩,⟨⟨Z539,Z3864,Z7569,Z539⟩,⟨Z1380,Z5308,Z1380,Z1380⟩,⟨Z2165,Z6242,Z2165,Z2165⟩,⟨Z2979,Z7005,Z2979,Z2979⟩⟩,⟨⟨Z694,Z4802,Z7790,Z694⟩,⟨(R u32 Z1531 32),Z5585,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2318,Z6432,Z2318,Z2318⟩,⟨Z3151,(R Z7175 u74 74),Z3151,Z3151⟩⟩⟩,⟨⟨⟨Z181,Z3433,Z7340,Z181⟩,⟨Z1070,Z5050,Z1070,Z1070⟩,⟨(R u116 (R u98 Z1856 98) 116),Z5865,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u112 Z2483 112),Z6745,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z340,Z3675,Z7481,Z340⟩,⟨Z1199,Z5197,Z1199,Z1199⟩,⟨Z2022,Z6090,Z2022,Z2022⟩,⟨(R (R Z2813 u51 51) u53 53),Z6860,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z567,Z3882,Z7609,Z567⟩,⟨Z1403,Z5427,Z1403,Z1403⟩,⟨Z2219,Z6294,Z2219,Z2219⟩,⟨(R (R Z3023 u51 51) u57 57),Z7059,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z746,Z4827,Z7824,Z746⟩,⟨(R u32 Z1574 32),Z5692,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2342,Z6484,Z2342,Z2342⟩,⟨Z3180,(R Z7223 u74 74),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3462,Z7379,(R u65 Z231 65)⟩,⟨Z1104,Z5070,Z1104,Z1104⟩,⟨Z1913,Z5956,Z1913,Z1913⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z6777,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨Z375,Z3741,Z7505,Z375⟩,⟨(R u96 Z1242 96),Z5236,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2058 112),Z6136,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2840,Z6883,Z2840,Z2840⟩⟩,⟨⟨Z621,Z4745,Z7656,Z621⟩,⟨(R u96 Z1451 96),Z5499,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2239,Z6338,Z2239,Z2239⟩,⟨Z3052,Z7090,Z3052,Z3052⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4878,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1607 96),Z5733,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2375 112),Z6600,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3211,(R Z7269 u74 74),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z277,Z3527,Z7404,Z277⟩,⟨Z1139,Z5107,Z1139,Z1139⟩,⟨(R u98 Z1955 98),Z6000,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u50 Z2747 50),Z6799,(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z3827,Z7543,(R u89 (R u65 Z449 65) 89)⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5272,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2110,(R Z6174 u74 74),Z2110,Z2110⟩,⟨(R u113 Z2930 113),Z6952,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z660,Z4763,Z7679,Z660⟩,⟨Z1500,Z5560,Z1500,Z1500⟩,⟨(R u112 Z2280 112),Z6386,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3115,Z7140,Z3115,Z3115⟩⟩,⟨⟨(R u3 Z942 3),Z4911,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u96 Z1652 96),Z5795,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2409 48),Z6648,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3262,Z7295,Z3262,Z3262⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u48 (R u32 Z3284 32) 48),Z7304,(R u65 Z21 65)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4920,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1657 96),Z5813,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2430 112),Z6684,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z285,Z3543,Z7410,Z285⟩,⟨Z1145,Z5133,Z1145,Z1145⟩,⟨(R u98 Z1962 98),Z6014,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u50 Z2753 50),Z6805,(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨Z475,Z3832,Z7549,Z475⟩,⟨(R Z1329 u25 25),Z5287,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2130 u97 97),(R Z6188 u74 74),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6963,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z668,Z4769,Z7773,Z668⟩,⟨Z1507,Z5565,Z1507,Z1507⟩,⟨Z2295,Z6398,Z2295,Z2295⟩,⟨(R (R Z3131 u53 53) u57 57),Z7149,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3376,Z7325,(R u3 (R u1 Z102 1) 3)⟩,⟨(R u116 Z1028 116),Z5004,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5852,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2472 112),Z6722,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R u3 Z306 3),Z3644,Z7457,(R u3 Z306 3)⟩,⟨Z1186,Z5167,Z1186,Z1186⟩,⟨Z2009,Z6054,Z2009,Z2009⟩,⟨(R Z2785 u114 114),Z6828,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z548,Z3871,Z7577,Z548⟩,⟨(R u89 Z1388 89),Z5332,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u98 Z2179 98),Z6262,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R Z2993 u114 114),Z7014,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z718 u74 74),Z4807,Z7796,(R Z718 u74 74)⟩,⟨(R u96 Z1546 96),Z5638,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2330,Z6442,Z2330,Z2330⟩,⟨Z3156,(R Z7197 u74 74),Z3156,Z3156⟩⟩⟩,⟨⟨⟨Z186,Z3441,Z7366,Z186⟩,⟨Z1088,Z5059,Z1088,Z1088⟩,⟨Z1873,Z5871,Z1873,Z1873⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R Z6757 u74 74),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩⟩,⟨⟨(R Z348 u67 67),Z3704,Z7489,(R Z348 u67 67)⟩,⟨(R u32 Z1215 32),Z5214,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2027,(R Z6102 u74 74),Z2027,Z2027⟩,⟨Z2822,Z6866,Z2822,Z2822⟩⟩,⟨⟨Z579,Z4733,Z7615,Z579⟩,⟨(R u32 Z1420 32),Z5464,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2228,Z6304,Z2228,Z2228⟩,⟨Z3032,Z7066,Z3032,Z3032⟩⟩,⟨⟨Z765,Z4851,Z7831,Z765⟩,⟨(R u32 Z1580 32),Z5704,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2347,Z6572,Z2347,Z2347⟩,⟨Z3190,(R Z7230 u74 74),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3488,Z7389,(R u65 Z239 65)⟩,⟨Z1122,Z5083,Z1122,Z1122⟩,⟨(R Z1922 u97 97),Z5968,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u113 Z2714 113),Z6785,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z382,Z3761,Z7511,Z382⟩,⟨(R u89 Z1283 89),Z5256,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u112 Z2070 112),Z6152,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2865 u52 52),Z6918,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4752,Z7662,(R (R Z640 u5 5) u9 9)⟩,⟨Z1466,Z5519,Z1466,Z1466⟩,⟨(R u48 Z2253 48),Z6350,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3078 u52 52),Z7098,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z883,Z4889,Z883,Z883⟩,⟨(R u32 Z1636 32),Z5743,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2386 112),Z6616,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3226,(R Z7275 u74 74),Z3226,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R u112 (R u96 Z3310 96) 112),Z7308,(R u65 Z64 65)⟩,⟨(R Z1014 u52 52),Z4932,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u98 Z1753 98),Z5824,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u112 Z2434 112),Z6692,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z290,Z3575,Z7416,Z290⟩,⟨Z1160,Z5140,Z1160,Z1160⟩,⟨Z1970,Z6028,Z1970,Z1970⟩,⟨Z2763,Z6811,Z2763,Z2763⟩⟩,⟨⟨Z512,Z3856,Z7560,Z512⟩,⟨(R u89 Z1337 89),Z5293,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R Z2135 u97 97),(R Z6216 u74 74),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2959,Z6969,Z2959,Z2959⟩⟩,⟨⟨Z676,Z4779,Z7778,Z676⟩,⟨(R u89 Z1511 89),Z5578,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2308,Z6414,Z2308,Z2308⟩,⟨Z3139,Z7163,Z3139,Z3139⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3394,Z7330,(R u3 Z146 3)⟩,⟨(R u116 Z1035 116),Z5030,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u98 Z1845 98),Z5856,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u112 Z2476 112),Z6735,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u3 Z317 3),Z3661,Z7461,(R u3 Z317 3)⟩,⟨Z1191,Z5183,Z1191,Z1191⟩,⟨Z2015,Z6070,Z2015,Z2015⟩,⟨Z2796,Z6852,Z2796,Z2796⟩⟩,⟨⟨Z557,Z3875,Z7601,Z557⟩,⟨Z1395,Z5368,Z1395,Z1395⟩,⟨Z2204,Z6276,Z2204,Z2204⟩,⟨(R Z2998 u114 114),Z7027,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z724,Z4816,Z7808,Z724⟩,⟨(R u96 Z1556 96),Z5652,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2334,Z6458,Z2334,Z2334⟩,⟨Z3164,(R Z7211 u74 74),Z3164,Z3164⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3449,Z7370,(R Z190 u67 67)⟩,⟨(R Z1093 u81 81),Z5063,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1899,(R Z5887 u74 74),Z1899,Z1899⟩,⟨(R u116 Z2671 116),Z6767,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z353,Z3715,Z7496,Z353⟩,⟨(R u32 Z1221 32),Z5221,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2038 48),Z6110,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2829,Z6875,Z2829,Z2829⟩⟩,⟨⟨Z600,Z4737,Z7626,Z600⟩,⟨(R u32 Z1431 32),Z5477,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2232,Z6320,Z2232,Z2232⟩,⟨Z3041,Z7073,Z3041,Z3041⟩⟩,⟨⟨Z773,Z4858,Z773,Z773⟩,⟨(R u96 Z1600 96),Z5720,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2352 48),Z6584,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3202,(R Z7260 u74 74),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z262,Z3514,Z7395,Z262⟩,⟨Z1128,Z5097,Z1128,Z1128⟩,⟨Z1932,Z5976,Z1932,Z1932⟩,⟨(R u113 Z2724 113),Z6790,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z401,Z3810,Z7535,Z401⟩,⟨(R u89 Z1290 89),Z5261,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨(R u112 Z2076 112),Z6160,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u116 Z2878 116),Z6932,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z650,Z4756,Z7666,Z650⟩,⟨Z1482,Z5534,Z1482,Z1482⟩,⟨(R u48 Z2260 48),Z6366,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u116 Z3092 116),Z7103,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z923,Z4897,Z923,Z923⟩,⟨(R u96 Z1645 96),Z5748,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2390 112),Z6624,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3235,(R Z7285 u74 74),Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3331,Z7315,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1018,Z4956,Z1018,Z1018⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u114 114),Z5830,(R (R u98 (R Z1762 u97 97) 98) u114 114),(R (R u98 (R Z1762 u97 97) 98) u114 114)⟩,⟨(R u48 Z2456 48),Z6702,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z294,Z3613,Z7421,Z294⟩,⟨Z1167,Z5144,Z1167,Z1167⟩,⟨Z1988,Z6038,Z1988,Z1988⟩,⟨Z2770,Z6816,Z2770,Z2770⟩⟩,⟨⟨(R u3 Z520 3),Z3861,Z7564,(R u3 Z520 3)⟩,⟨Z1348,Z5304,Z1348,Z1348⟩,⟨Z2159,Z6234,Z2159,Z2159⟩,⟨(R u50 Z2964 50),Z7001,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z680,Z4785,Z7787,Z680⟩,⟨(R u32 Z1521 32),Z5582,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2313,Z6422,Z2313,Z2313⟩,⟨Z3146,Z7167,Z3146,Z3146⟩⟩⟩,⟨⟨⟨Z178,Z3412,Z7336,Z178⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5042,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u116 Z1850 116),Z5861,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2480 112),Z6741,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z329,Z3668,Z7471,Z329⟩,⟨Z1196,Z5189,Z1196,Z1196⟩,⟨Z2019,Z6084,Z2019,Z2019⟩,⟨(R (R Z2809 u51 51) u53 53),Z6856,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R Z563 u67 67),Z3879,Z7605,(R Z563 u67 67)⟩,⟨(R u89 Z1400 89),Z5417,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2212,Z6286,Z2212,Z2212⟩,⟨Z3009,(R Z7044 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z738,Z4822,Z7816,Z738⟩,⟨(R u96 Z1560 96),Z5679,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2339,Z6476,Z2339,Z2339⟩,⟨Z3175,(R Z7219 u74 74),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3455,Z7375,(R u65 Z225 65)⟩,⟨Z1100,Z5067,Z1100,Z1100⟩,⟨Z1906,Z5943,Z1906,Z1906⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z6774,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨Z365,Z3733,Z7500,Z365⟩,⟨(R u96 Z1236 96),Z5231,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2047 48),Z6120,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2836 u115 115),Z6880,(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z616,Z4742,Z7652,Z616⟩,⟨(R u96 Z1445 96),Z5494,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2236,Z6332,Z2236,Z2236⟩,⟨(R Z3049 u115 115),Z7086,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4871,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1604 96),Z5728,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2362 48),Z6594,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3207,(R Z7264 u74 74),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3522,Z7399,(R (R Z270 u2 2) u5 5)⟩,⟨Z1133,Z5103,Z1133,Z1133⟩,⟨(R Z1950 u34 34),Z5994,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2734,Z6794,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z443 65),Z3824,Z7539,(R u65 Z443 65)⟩,⟨(R u89 Z1299 89),Z5265,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6168,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2924 113),Z6941,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z657,Z4760,Z7671,Z657⟩,⟨(R u89 Z1497 89),Z5541,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2274 112),Z6374,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3105,Z7111,Z3105,Z3105⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z4906,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1649 96),Z5752,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2405 48),Z6640,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3259,(R Z7291 u74 74),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3339,Z7319,(R u3 (R u1 Z92 1) 3)⟩,⟨Z1023,Z4961,Z1023,Z1023⟩,⟨(R (R Z1786 u33 33) u51 51),Z5834,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2462 48),Z6712,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z298,Z3617,Z7431,Z298⟩,⟨Z1177,Z5148,Z1177,Z1177⟩,⟨Z1996,Z6046,Z1996,Z1996⟩,⟨Z2780,Z6822,Z2780,Z2780⟩⟩,⟨⟨Z541,Z3866,Z7570,Z541⟩,⟨(R Z1381 u25 25),Z5309,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u98 Z2167 98),Z6244,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z2984,Z7006,Z2984,Z2984⟩⟩,⟨⟨Z695,Z4803,Z7791,Z695⟩,⟨(R u32 Z1532 32),Z5586,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2319,Z6434,Z2319,Z2319⟩,⟨Z3152,(R Z7179 u74 74),Z3152,Z3152⟩⟩⟩,⟨⟨⟨Z182,Z3434,Z7341,Z182⟩,⟨Z1071,Z5053,Z1071,Z1071⟩,⟨(R u98 Z1857 98),Z5866,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u112 Z2484 112),Z6746,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z341,Z3677,Z7482,Z341⟩,⟨Z1200,Z5203,Z1200,Z1200⟩,⟨Z2023,Z6092,Z2023,Z2023⟩,⟨Z2815,Z6861,Z2815,Z2815⟩⟩,⟨⟨Z568,Z3883,Z7610,Z568⟩,⟨Z1404,Z5430,Z1404,Z1404⟩,⟨Z2224,Z6296,Z2224,Z2224⟩,⟨(R (R Z3025 u51 51) u57 57),Z7060,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z747,Z4831,Z7825,Z747⟩,⟨(R u32 Z1575 32),Z5693,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2343,Z6488,Z2343,Z2343⟩,⟨Z3181,(R Z7224 u74 74),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3463,Z7380,(R u65 Z232 65)⟩,⟨Z1105,Z5071,Z1105,Z1105⟩,⟨Z1917,Z5958,Z1917,Z1917⟩,⟨(R u116 (R Z2680 u114 114) 116),Z6778,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z377,Z3756,Z7507,Z377⟩,⟨(R u96 Z1244 96),Z5242,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2061 112),Z6138,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2843,Z6887,Z2843,Z2843⟩⟩,⟨⟨Z622,Z4746,Z7657,Z622⟩,⟨(R u96 Z1452 96),Z5501,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2240,Z6340,Z2240,Z2240⟩,⟨Z3055,Z7091,Z3055,Z3055⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4881,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1608 96),Z5738,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2376 112),Z6602,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3222,(R Z7270 u74 74),Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z281,Z3528,Z7406,Z281⟩,⟨Z1140,Z5110,Z1140,Z1140⟩,⟨(R u98 Z1956 98),Z6002,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2748,Z6801,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z450 65),Z3828,Z7544,(R u65 Z450 65)⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5277,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2113,(R Z6176 u74 74),Z2113,Z2113⟩,⟨(R u113 Z2933 113),Z6955,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z664,Z4764,Z7680,Z664⟩,⟨Z1502,Z5561,Z1502,Z1502⟩,⟨(R u112 Z2281 112),Z6388,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3121,Z7141,Z3121,Z3121⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4912,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1653 96),Z5801,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2410 48),Z6652,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3264,Z7298,Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R u112 (R u96 Z3300 96) 112),Z7305,(R u65 Z28 65)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4922,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1658 96),Z5815,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2431 112),Z6686,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z286,Z3564,Z7411,Z286⟩,⟨Z1146,Z5137,Z1146,Z1146⟩,⟨(R u98 Z1963 98),Z6020,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2754,Z6806,Z2754,Z2754⟩⟩,⟨⟨Z478,Z3852,Z7550,Z478⟩,⟨(R Z1330 u25 25),Z5288,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R Z2131 u97 97),(R Z6198 u74 74),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2946,Z6964,Z2946,Z2946⟩⟩,⟨⟨Z669,Z4773,Z7774,Z669⟩,⟨Z1508,Z5572,Z1508,Z1508⟩,⟨Z2300,Z6400,Z2300,Z2300⟩,⟨Z3132,Z7153,Z3132,Z3132⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3378,Z7327,(R u3 (R u1 Z103 1) 3)⟩,⟨Z1029,Z5007,Z1029,Z1029⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5853,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2473 112),Z6724,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z308,Z3649,Z7458,Z308⟩,⟨Z1187,Z5171,Z1187,Z1187⟩,⟨Z2010,Z6056,Z2010,Z2010⟩,⟨(R Z2786 u114 114),Z6848,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z550,Z3872,Z7597,Z550⟩,⟨(R u89 Z1389 89),Z5336,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R Z2185 u74 74),Z6266,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z2994 u114 114),Z7017,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z720 u74 74),Z4808,Z7798,(R Z720 u74 74)⟩,⟨(R u96 Z1547 96),Z5642,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2331,Z6444,Z2331,Z2331⟩,⟨Z3157,(R Z7202 u74 74),Z3157,Z3157⟩⟩⟩,⟨⟨⟨Z187,Z3445,Z7367,Z187⟩,⟨(R Z1089 u81 81),Z5060,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5872,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u50 (R u49 Z2527 49) 50),Z6764,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨(R Z349 u67 67),Z3706,Z7492,(R Z349 u67 67)⟩,⟨(R u32 Z1216 32),Z5217,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2028,(R Z6104 u74 74),Z2028,Z2028⟩,⟨Z2823,Z6867,Z2823,Z2823⟩⟩,⟨⟨Z588,Z4734,Z7616,Z588⟩,⟨(R u32 Z1425 32),Z5468,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2229,Z6314,Z2229,Z2229⟩,⟨Z3035,Z7067,Z3035,Z3035⟩⟩,⟨⟨Z768,Z4852,Z7843,Z768⟩,⟨(R u32 Z1581 32),Z5706,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2349 48),Z6574,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3191,(R Z7231 u74 74),Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z244,Z3500,Z7390,Z244⟩,⟨Z1125,Z5088,Z1125,Z1125⟩,⟨(R Z1923 u97 97),Z5970,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2718 113),Z6786,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z386,Z3762,Z7531,Z386⟩,⟨(R u89 Z1284 89),Z5258,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u112 Z2071 112),Z6154,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2866 u52 52),Z6919,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4753,Z7663,(R (R Z643 u5 5) u9 9)⟩,⟨Z1475,Z5524,Z1475,Z1475⟩,⟨(R u48 Z2254 48),Z6352,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u116 Z3080 116),Z7099,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4893,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u32 Z1642 32),Z5744,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2387 112),Z6618,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3228,(R Z7276 u74 74),Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3320,Z7311,(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1015 u52 52),Z4933,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u98 Z1756 98),Z5825,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u112 Z2435 112),Z6696,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z291,Z3589,Z7418,Z291⟩,⟨Z1161,Z5141,Z1161,Z1161⟩,⟨Z1974,Z6030,Z1974,Z1974⟩,⟨Z2764,Z6813,Z2764,Z2764⟩⟩,⟨⟨(R u3 Z517 3),Z3858,Z7561,(R u3 Z517 3)⟩,⟨(R u89 Z1338 89),Z5298,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2136,(R Z6220 u74 74),Z2136,Z2136⟩,⟨(R u50 Z2961 50),Z6970,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z677,Z4782,Z7779,Z677⟩,⟨Z1516,Z5579,Z1516,Z1516⟩,⟨Z2310,Z6416,Z2310,Z2310⟩,⟨Z3140,Z7164,Z3140,Z3140⟩⟩⟩,⟨⟨⟨Z158,Z3395,Z7331,Z158⟩,⟨Z1036,Z5034,Z1036,Z1036⟩,⟨(R u98 Z1846 98),Z5858,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u112 Z2477 112),Z6736,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u3 Z318 3),Z3663,Z7463,(R u3 Z318 3)⟩,⟨Z1192,Z5184,Z1192,Z1192⟩,⟨Z2016,Z6074,Z2016,Z2016⟩,⟨Z2797,Z6853,Z2797,Z2797⟩⟩,⟨⟨(R Z559 u67 67),Z3876,Z7602,(R Z559 u67 67)⟩,⟨(R u89 Z1397 89),Z5389,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2205,Z6278,Z2205,Z2205⟩,⟨Z2999,Z7029,Z2999,Z2999⟩⟩,⟨⟨Z735,Z4817,Z7810,Z735⟩,⟨(R u96 Z1557 96),Z5658,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2336,Z6460,Z2336,Z2336⟩,⟨Z3165,(R Z7213 u74 74),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3451,Z7372,(R Z191 u67 67)⟩,⟨(R Z1094 u81 81),Z5064,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1900,Z5895,Z1900,Z1900⟩,⟨(R u116 Z2672 116),Z6770,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z354,Z3716,Z7497,Z354⟩,⟨(R u96 Z1229 96),Z5224,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2039 48),Z6112,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2833,Z6876,Z2833,Z2833⟩⟩,⟨⟨(R Z612 u74 74),Z4738,Z7627,(R Z612 u74 74)⟩,⟨(R u32 Z1432 32),Z5480,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2233,Z6322,Z2233,Z2233⟩,⟨Z3044,Z7079,Z3044,Z3044⟩⟩,⟨⟨Z774,Z4859,Z774,Z774⟩,⟨(R u96 Z1601 96),Z5724,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2359 48),Z6586,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3203,(R Z7261 u74 74),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z263,Z3517,Z7396,Z263⟩,⟨Z1129,Z5098,Z1129,Z1129⟩,⟨Z1934,Z5978,Z1934,Z1934⟩,⟨(R u113 Z2725 113),Z6791,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z403,Z3820,Z7536,Z403⟩,⟨(R u89 Z1292 89),Z5262,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2083,Z6162,Z2083,Z2083⟩,⟨(R u116 Z2885 116),Z6933,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z651,Z4757,Z7668,Z651⟩,⟨Z1486,Z5537,Z1486,Z1486⟩,⟨(R u48 Z2261 48),Z6368,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u116 Z3093 116),Z7104,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z926,Z4900,Z926,Z926⟩,⟨(R u96 Z1646 96),Z5749,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2402 48),Z6628,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3236,(R Z7286 u74 74),Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3333,Z7316,(R u3 (R u1 Z89 1) 3)⟩,⟨(R u116 Z1019 116),Z4957,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u114 114),Z5831,(R (R u98 (R Z1763 u97 97) 98) u114 114),(R (R u98 (R Z1763 u97 97) 98) u114 114)⟩,⟨(R u48 Z2457 48),Z6704,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z295,Z3614,Z7422,Z295⟩,⟨Z1173,Z5145,Z1173,Z1173⟩,⟨Z1989,Z6040,Z1989,Z1989⟩,⟨Z2774,Z6817,Z2774,Z2774⟩⟩,⟨⟨Z522,Z3862,Z7565,Z522⟩,⟨(R Z1359 u74 74),Z5305,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2162 u34 34),Z6238,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2965,Z7002,Z2965,Z2965⟩⟩,⟨⟨Z681,Z4794,Z7788,Z681⟩,⟨(R u32 Z1522 32),Z5583,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2314,Z6424,Z2314,Z2314⟩,⟨Z3147,Z7170,Z3147,Z3147⟩⟩⟩,⟨⟨⟨Z179,Z3415,Z7338,Z179⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5046,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u116 Z1852 116),Z5862,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2481 112),Z6743,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z330,Z3670,Z7472,Z330⟩,⟨Z1197,Z5192,Z1197,Z1197⟩,⟨Z2020,Z6086,Z2020,Z2020⟩,⟨(R (R Z2810 u51 51) u53 53),Z6858,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z564 u67 67),Z3880,Z7607,(R Z564 u67 67)⟩,⟨(R u89 Z1401 89),Z5422,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2217,Z6288,Z2217,Z2217⟩,⟨Z3018,Z7054,Z3018,Z3018⟩⟩,⟨⟨Z739,Z4824,Z7817,Z739⟩,⟨(R u96 Z1561 96),Z5681,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2340,Z6480,Z2340,Z2340⟩,⟨Z3176,(R Z7220 u74 74),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3456,Z7376,(R u65 Z226 65)⟩,⟨Z1101,Z5068,Z1101,Z1101⟩,⟨Z1911,Z5951,Z1911,Z1911⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z6775,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨Z366,Z3735,Z7503,Z366⟩,⟨(R u96 Z1238 96),Z5233,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2048 48),Z6122,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2838 u115 115),Z6881,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R Z617 u74 74),Z4743,Z7653,(R Z617 u74 74)⟩,⟨(R u96 Z1446 96),Z5495,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2237,Z6334,Z2237,Z2237⟩,⟨(R Z3050 u115 115),Z7087,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4874,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1605 96),Z5730,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2363 48),Z6596,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3208,(R Z7265 u74 74),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3524,Z7402,(R (R Z272 u2 2) u5 5)⟩,⟨Z1134,Z5104,Z1134,Z1134⟩,⟨(R u98 Z1951 98),Z5996,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u50 Z2745 50),Z6797,(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3825,Z7541,(R u89 (R u65 Z446 65) 89)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5266,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6170 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2927 113),Z6946,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z658,Z4761,Z7672,Z658⟩,⟨(R u89 Z1498 89),Z5557,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2275 112),Z6376,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3108,Z7137,Z3108,Z3108⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z4908,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1650 96),Z5785,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2407 48),Z6642,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3260,Z7293,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3341,Z7320,(R u3 (R u1 Z99 1) 3)⟩,⟨(R u116 Z1024 116),Z4965,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1796,Z5836,Z1796,Z1796⟩,⟨(R u48 Z2466 48),Z6713,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z299,Z3618,Z7453,Z299⟩,⟨Z1180,Z5152,Z1180,Z1180⟩,⟨Z2004,Z6048,Z2004,Z2004⟩,⟨(R Z2781 u114 114),Z6825,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z542,Z3868,Z7571,Z542⟩,⟨(R Z1382 u25 25),Z5310,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2168,Z6246,Z2168,Z2168⟩,⟨Z2985,Z7007,Z2985,Z2985⟩⟩,⟨⟨Z697,Z4804,Z7793,Z697⟩,⟨(R u32 Z1533 32),Z5597,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2326,Z6436,Z2326,Z2326⟩,⟨Z3153,(R Z7180 u74 74),Z3153,Z3153⟩⟩⟩,⟨⟨⟨Z183,Z3436,Z7362,Z183⟩,⟨Z1077,Z5056,Z1077,Z1077⟩,⟨(R u116 (R u98 Z1858 98) 116),Z5867,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u112 Z2485 112),Z6747,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z342,Z3699,Z7483,Z342⟩,⟨(R u32 Z1203 32),Z5208,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2024,Z6094,Z2024,Z2024⟩,⟨Z2816,Z6862,Z2816,Z2816⟩⟩,⟨⟨Z569,Z3884,Z7611,Z569⟩,⟨Z1406,Z5453,Z1406,Z1406⟩,⟨Z2225,Z6298,Z2225,Z2225⟩,⟨Z3026,Z7063,Z3026,Z3026⟩⟩,⟨⟨Z748,Z4833,Z7826,Z748⟩,⟨(R u32 Z1576 32),Z5697,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2344,Z6490,Z2344,Z2344⟩,⟨Z3182,(R Z7225 u74 74),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3464,Z7381,(R u65 Z233 65)⟩,⟨Z1114,Z5072,Z1114,Z1114⟩,⟨(R Z1918 u97 97),(R Z5962 u74 74),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2708 113),Z6779,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z378,Z3758,Z7508,Z378⟩,⟨(R u96 Z1245 96),Z5243,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2064 112),Z6140,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2844,Z6892,Z2844,Z2844⟩⟩,⟨⟨Z628,Z4749,Z7658,Z628⟩,⟨(R u96 Z1456 96),Z5502,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2241,Z6342,Z2241,Z2241⟩,⟨Z3056,Z7092,Z3056,Z3056⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4882,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1628 32),Z5740,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2377 112),Z6604,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3223,(R Z7271 u74 74),Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z282,Z3531,Z7407,Z282⟩,⟨Z1142,Z5116,Z1142,Z1142⟩,⟨(R u98 Z1957 98),Z6004,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2749,Z6802,Z2749,Z2749⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3829,Z7545,(R u89 (R u65 Z452 65) 89)⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5280,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2115,(R Z6182 u74 74),Z2115,Z2115⟩,⟨(R u113 (R u89 Z2934 89) 113),Z6956,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z665,Z4766,Z7769,Z665⟩,⟨(R u89 Z1503 89),Z5562,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2285 112),Z6390,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7142,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z967,Z4914,Z967,Z967⟩,⟨(R u96 Z1654 96),Z5807,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2411 48),Z6676,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7300,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R u112 (R u96 Z3306 96) 112),Z7306,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z989,Z4926,Z989,Z989⟩,⟨(R u98 Z1749 98),Z5816,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2432 112),Z6688,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z287,Z3566,Z7414,Z287⟩,⟨Z1147,Z5138,Z1147,Z1147⟩,⟨(R u98 Z1967 98),Z6022,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R Z2758 u53 53),Z6809,(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3854,Z7551,(R (R Z481 u2 2) u9 9)⟩,⟨Z1333,Z5290,Z1333,Z1333⟩,⟨(R Z2133 u97 97),(R Z6200 u74 74),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u50 Z2957 50),Z6967,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z670,Z4775,Z7775,Z670⟩,⟨(R u89 Z1509 89),Z5576,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2305,Z6402,Z2305,Z2305⟩,⟨Z3133,Z7154,Z3133,Z3133⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3380,Z7328,(R u3 (R u1 Z104 1) 3)⟩,⟨(R u116 Z1030 116),Z5010,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1818,Z5854,Z1818,Z1818⟩,⟨(R u112 Z2474 112),Z6732,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z309,Z3654,Z7459,Z309⟩,⟨Z1188,Z5173,Z1188,Z1188⟩,⟨Z2013,Z6066,Z2013,Z2013⟩,⟨Z2787,Z6849,Z2787,Z2787⟩⟩,⟨⟨Z551,Z3873,Z7598,Z551⟩,⟨(R u89 Z1390 89),Z5339,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2189,Z6268,Z2189,Z2189⟩,⟨(R Z2996 u114 114),Z7018,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z721,Z4811,Z7799,Z721⟩,⟨(R u96 Z1548 96),Z5646,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2332,Z6446,Z2332,Z2332⟩,⟨Z3158,(R Z7206 u74 74),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3446,Z7368,(R Z188 u67 67)⟩,⟨(R Z1090 u81 81),Z5061,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5874,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z6765,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨(R Z351 u67 67),Z3708,Z7493,(R Z351 u67 67)⟩,⟨(R u32 Z1218 32),Z5218,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2029,Z6106,Z2029,Z2029⟩,⟨Z2827,Z6868,Z2827,Z2827⟩⟩,⟨⟨Z590,Z4735,Z7617,Z590⟩,⟨(R u32 Z1426 32),Z5475,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2230,Z6316,Z2230,Z2230⟩,⟨Z3037,Z7068,Z3037,Z3037⟩⟩,⟨⟨Z771,Z4854,Z7844,Z771⟩,⟨(R u32 Z1582 32),Z5707,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2350 48),Z6576,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3193,(R Z7257 u74 74),Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z247,Z3510,Z7391,Z247⟩,⟨Z1126,Z5091,Z1126,Z1126⟩,⟨Z1924,Z5972,Z1924,Z1924⟩,⟨(R u113 Z2719 113),Z6788,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z392,Z3763,Z7532,Z392⟩,⟨(R u89 Z1286 89),Z5259,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u112 Z2073 112),Z6156,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u116 Z2867 116),Z6923,(R u116 Z2867 116),(R u116 Z2867 116)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4754,Z7664,(R (R Z644 u5 5) u9 9)⟩,⟨Z1476,Z5528,Z1476,Z1476⟩,⟨(R u48 Z2255 48),Z6354,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u116 Z3086 116),Z7100,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z920,Z4894,Z920,Z920⟩,⟨(R u96 Z1643 96),Z5745,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2388 112),Z6620,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3233,(R Z7277 u74 74),Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3326,Z7312,(R u65 Z67 65)⟩,⟨Z1016,Z4935,Z1016,Z1016⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5826,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2436 112),Z6698,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z292,Z3595,Z7419,Z292⟩,⟨Z1164,Z5142,Z1164,Z1164⟩,⟨Z1977,(R Z6034 u74 74),Z1977,Z1977⟩,⟨Z2768,Z6814,Z2768,Z2768⟩⟩,⟨⟨Z518,Z3859,Z7562,Z518⟩,⟨(R u89 Z1340 89),Z5302,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2146,(R Z6224 u74 74),Z2146,Z2146⟩,⟨Z2962,Z6973,Z2962,Z2962⟩⟩,⟨⟨Z678,Z4783,Z7780,Z678⟩,⟨Z1519,Z5580,Z1519,Z1519⟩,⟨Z2311,Z6418,Z2311,Z2311⟩,⟨Z3141,Z7165,Z3141,Z3141⟩⟩⟩,⟨⟨⟨Z159,Z3397,Z7334,Z159⟩,⟨Z1042,Z5035,Z1042,Z1042⟩,⟨(R u116 (R u98 Z1847 98) 116),Z5859,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u112 Z2478 112),Z6739,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z320,Z3665,Z7465,Z320⟩,⟨Z1193,Z5185,Z1193,Z1193⟩,⟨Z2017,Z6076,Z2017,Z2017⟩,⟨Z2807,Z6854,Z2807,Z2807⟩⟩,⟨⟨(R Z560 u67 67),Z3877,Z7603,(R Z560 u67 67)⟩,⟨(R u89 Z1398 89),Z5407,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2208,Z6282,Z2208,Z2208⟩,⟨Z3005,Z7030,Z3005,Z3005⟩⟩,⟨⟨Z736,Z4818,Z7812,Z736⟩,⟨(R u96 Z1558 96),Z5661,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2337,Z6462,Z2337,Z2337⟩,⟨Z3166,(R Z7214 u74 74),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3452,Z7373,(R Z192 u67 67)⟩,⟨Z1095,Z5065,Z1095,Z1095⟩,⟨Z1901,Z5907,Z1901,Z1901⟩,⟨(R u116 Z2673 116),Z6771,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z356,Z3719,Z7498,Z356⟩,⟨(R u96 Z1232 96),Z5227,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2044 48),Z6116,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2834 u115 115),Z6877,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R Z613 u74 74),Z4740,Z7630,(R Z613 u74 74)⟩,⟨(R u96 Z1440 96),Z5484,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2234,Z6324,Z2234,Z2234⟩,⟨(R Z3046 u115 115),Z7082,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z775,Z4863,Z775,Z775⟩,⟨(R u96 Z1602 96),Z5726,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2360 48),Z6588,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3205,(R Z7262 u74 74),Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z267,Z3519,Z7397,Z267⟩,⟨Z1130,Z5100,Z1130,Z1130⟩,⟨(R Z1946 u34 34),Z5980,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2726 113),Z6792,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z404,Z3822,Z7537,Z404⟩,⟨(R u89 Z1293 89),Z5263,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6164,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2890,Z6934,Z2890,Z2890⟩⟩,⟨⟨Z652,Z4758,Z7669,Z652⟩,⟨(R Z1488 u25 25),Z5538,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u112 Z2269 112),Z6370,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3094,Z7105,Z3094,Z3094⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4903,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1647 96),Z5750,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2403 48),Z6636,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3248,(R Z7287 u74 74),Z3248,Z3248⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3335,Z7317,(R u3 (R u1 Z90 1) 3)⟩,⟨Z1021,Z4959,Z1021,Z1021⟩,⟨Z1765,Z5832,Z1765,Z1765⟩,⟨(R u48 Z2458 48),Z6706,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z296,Z3615,Z7427,Z296⟩,⟨Z1174,Z5146,Z1174,Z1174⟩,⟨Z1990,Z6042,Z1990,Z1990⟩,⟨Z2775,Z6820,Z2775,Z2775⟩⟩,⟨⟨Z531,Z3863,Z7566,Z531⟩,⟨Z1360,Z5306,Z1360,Z1360⟩,⟨(R u98 Z2164 98),Z6240,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2978,Z7004,Z2978,Z2978⟩⟩,⟨⟨Z689,Z4799,Z7789,Z689⟩,⟨(R u32 Z1523 32),Z5584,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2315,Z6430,Z2315,Z2315⟩,⟨Z3150,Z7171,Z3150,Z3150⟩⟩⟩,⟨⟨⟨Z180,Z3420,Z7339,Z180⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5049,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u116 Z1854 116),Z5864,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2482 112),Z6744,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z336,Z3672,Z7480,Z336⟩,⟨Z1198,Z5193,Z1198,Z1198⟩,⟨Z2021,Z6088,Z2021,Z2021⟩,⟨(R Z2811 u53 53),Z6859,(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z565,Z3881,Z7608,Z565⟩,⟨(R u89 Z1402 89),Z5423,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2218,Z6290,Z2218,Z2218⟩,⟨(R (R Z3020 u51 51) u57 57),Z7055,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z740,Z4825,Z7823,Z740⟩,⟨(R u32 Z1573 32),Z5684,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2341,Z6482,Z2341,Z2341⟩,⟨Z3179,(R Z7222 u74 74),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3460,Z7378,(R u65 Z227 65)⟩,⟨Z1102,Z5069,Z1102,Z1102⟩,⟨Z1912,Z5954,Z1912,Z1912⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z6776,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨Z372,Z3739,Z7504,Z372⟩,⟨(R u96 Z1241 96),Z5234,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2050 48),Z6134,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2839 u115 115),Z6882,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z618,Z4744,Z7655,Z618⟩,⟨(R u96 Z1450 96),Z5498,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2238,Z6336,Z2238,Z2238⟩,⟨(R Z3051 u115 115),Z7088,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4875,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1606 96),Z5731,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2364 48),Z6598,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3210,(R Z7268 u74 74),Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z276,Z3525,Z7403,Z276⟩,⟨Z1138,Z5106,Z1138,Z1138⟩,⟨Z1953,Z5998,Z1953,Z1953⟩,⟨(R u50 Z2746 50),Z6798,(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨(R u65 Z447 65),Z3826,Z7542,(R u65 Z447 65)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5267,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6172 u74 74),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6950,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z659,Z4762,Z7678,Z659⟩,⟨(R u89 Z1499 89),Z5558,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2279 112),Z6384,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3109,Z7138,Z3109,Z3109⟩⟩,⟨⟨Z936,Z4910,Z936,Z936⟩,⟨(R u96 Z1651 96),Z5788,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2408 48),Z6644,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3261,Z7294,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3372,Z7323,(R u3 (R u1 Z100 1) 3)⟩,⟨(R u116 Z1025 116),Z4971,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5837,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u48 Z2467 48),Z6717,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z300,Z3619,Z7454,Z300⟩,⟨Z1181,Z5160,Z1181,Z1181⟩,⟨Z2006,Z6050,Z2006,Z2006⟩,⟨(R Z2782 u114 114),Z6826,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z544,Z3869,Z7573,Z544⟩,⟨(R Z1383 u25 25),Z5312,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u98 Z2170 98),Z6258,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2988,Z7008,Z2988,Z2988⟩⟩,⟨⟨Z706,Z4805,Z7794,Z706⟩,⟨(R u32 Z1534 32),Z5603,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2327,Z6438,Z2327,Z2327⟩,⟨Z3154,(R Z7188 u74 74),Z3154,Z3154⟩⟩⟩,⟨⟨⟨Z184,Z3437,Z7363,Z184⟩,⟨Z1082,Z5057,Z1082,Z1082⟩,⟨(R u116 (R u98 Z1860 98) 116),Z5868,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u112 Z2487 112),(R Z6751 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z346,Z3701,Z7486,Z346⟩,⟨(R u32 Z1209 32),Z5211,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2025,Z6098,Z2025,Z2025⟩,⟨Z2817,Z6864,Z2817,Z2817⟩⟩,⟨⟨Z573,Z3885,Z7613,Z573⟩,⟨Z1411,Z5454,Z1411,Z1411⟩,⟨Z2226,Z6300,Z2226,Z2226⟩,⟨Z3028,Z7064,Z3028,Z3028⟩⟩,⟨⟨Z749,Z4848,Z7827,Z749⟩,⟨(R u32 Z1577 32),Z5700,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2345,Z6492,Z2345,Z2345⟩,⟨Z3184,(R Z7226 u74 74),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3465,Z7382,(R u65 Z237 65)⟩,⟨Z1119,Z5073,Z1119,Z1119⟩,⟨(R Z1919 u97 97),(R Z5964 u74 74),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u113 Z2712 113),Z6780,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z379,Z3759,Z7509,Z379⟩,⟨(R u96 Z1247 96),Z5247,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2065 112),Z6142,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2861 u52 52),(R Z6903 u74 74),(R Z2861 u52 52),(R Z2861 u52 52)⟩⟩,⟨⟨Z634,Z4750,Z7659,Z634⟩,⟨(R u96 Z1457 96),Z5505,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2248 48),Z6346,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3075,Z7093,Z3075,Z3075⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4884,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1629 32),Z5741,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2378 112),Z6612,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3224,(R Z7273 u74 74),Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z283,Z3533,Z7408,Z283⟩,⟨Z1143,Z5122,Z1143,Z1143⟩,⟨Z1958,Z6010,Z1958,Z1958⟩,⟨Z2750,Z6803,Z2750,Z2750⟩⟩,⟨⟨Z471,Z3830,Z7547,Z471⟩,⟨Z1307,Z5281,Z1307,Z1307⟩,⟨Z2116,(R Z6184 u74 74),Z2116,Z2116⟩,⟨(R u113 Z2936 113),Z6957,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z666,Z4767,Z7771,Z666⟩,⟨(R u89 Z1504 89),Z5563,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2286 112),Z6392,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7144,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4916,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1655 96),Z5809,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2428 112),Z6678,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7302,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40745 ok40745)
