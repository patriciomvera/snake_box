import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s17217 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17248337958) (lf 90117) (lf 90117)) (node (lf 4094074909) (lf 16375513170) (lf 4094074909) (lf 4094074909)) (lf 565285) (lf 3309935)) (node (node (lf 82209907429036952849072140) (lf 9126985736) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 126458200178887) (lf 68727597867061) (lf 7822131141761518780444)) (node (node (lf 270367) (lf 1071934784022134798) (lf 270367) (lf 270367)) (lf 7583965263) (lf 1153060609606779068) (lf 8043708244528061857822)) (node (node (lf 7583703085) (lf 1098989367538040858) (lf 7583703085) (lf 7583703085)) (lf 138003676356811) (lf 3359007) (lf 9372026965513663807564))) (node (node (node (lf 2617434119) (lf 1319020) (lf 2617434119) (lf 2617434119)) (node (lf 4228243487) (lf 108857154650162) (lf 4228243487) (lf 4228243487)) (lf 16174882985) (lf 3506553)) (node (node (lf 14295670941) (lf 135249057988616) (lf 14295670941) (lf 14295670941)) (lf 1486230763086635018) (lf 1684412239320891446) (lf 8043600157037493141532)) (node (node (lf 1368103) (lf 7247970326) (lf 1368103) (lf 1368103)) (lf 185823505596499) (lf 9445881521099197104318) (lf 9298140892434703007788)) (node (node (lf 64324987412517) (lf 90167201644580) (lf 64324987412517) (lf 64324987412517)) (lf 16980353237) (lf 3326259) (lf 137449759055994))) (node (node (node (lf 1006739467) (lf 141300398391364) (lf 1006739467) (lf 1006739467)) (node (lf 1564849) (lf 9076689904751377694788) (lf 1564849) (lf 1564849)) (lf 1957999) (lf 3539327)) (node (node (lf 32437673615371) (lf 9076689871766028861448) (lf 32437673615371) (lf 32437673615371)) (lf 59928551661581) (lf 66528440393817) (lf 8855419025868775440412)) (node (node (lf 11879653543) (lf 891820483057057814) (lf 11879653543) (lf 11879653543)) (lf 103367511432038939215151126) (lf 3293443) (lf 9298077847537477845046)) (node (node (lf 93696104730989123407855638) (lf 1098969576329019430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 17114587343) (lf 3227975) (lf 1107974028415385612))) (node (node (node (lf 112160656195725) (lf 141303753916498) (lf 112160656195725) (lf 112160656195725)) (node (lf 4899512325) (lf 1098989367538106442) (lf 4899512325) (lf 4899512325)) (lf 9372026984762366017742) (lf 6862900447727854010392)) (node (node (lf 1302559) (lf 134149814779916) (lf 1302559) (lf 1302559)) (lf 43435743043599) (lf 9372081034555501134042) (lf 7896026205547059920926)) (node (node (lf 103365704188044) (lf 1107976775717404698) (lf 103365704188044) (lf 103365704188044)) (lf 14564384969) (lf 3522833) (lf 8043708259921224646714)) (node (node (lf 12416639145) (lf 135253084520516) (lf 12416639145) (lf 12416639145)) (lf 1810593) (lf 3391829) (lf 141303753916438)))) (node (node (node (node (lf 2483101701) (lf 1157559255793827878) (lf 2483101701) (lf 2483101701)) (node (lf 8389107741) (lf 16375513196) (lf 8389107741) (lf 8389107741)) (lf 1892519) (lf 3482023)) (node (node (lf 114908697043081) (lf 909801896485797896) (lf 114908697043081) (lf 114908697043081)) (lf 119310502125765) (lf 139104664576181) (lf 9150296715071022415900)) (node (node (lf 1319071) (lf 7453367389375915655182) (lf 1319071) (lf 1319071)) (lf 7583965257) (lf 69826975227999) (lf 9150566932148176764958)) (node (node (lf 91882494582086001678942224) (lf 91270471270436) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1126021967399051466) (lf 3260711) (lf 9298140914424935563348))) (node (node (node (lf 13745036271623) (lf 17248993398) (lf 13745036271623) (lf 13745036271623)) (node (lf 12819325103) (lf 111056177938482) (lf 12819325103) (lf 12819325103)) (lf 131956832010408) (lf 3277179)) (node (node (lf 47832447000599) (lf 909801896485994504) (lf 47832447000599) (lf 47832447000599)) (lf 129206509478091) (lf 140204444672183) (lf 7600896313666168111132)) (node (node (lf 1324087980348203014) (lf 13288128534) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 134704738771141) (lf 1056893) (lf 7600896323561772761134)) (node (node (lf 12685058213) (lf 9002902910864219226148) (lf 12685058213) (lf 12685058213)) (lf 8523604059) (lf 3473717) (lf 88519813251080))) (node (node (node (lf 5033287691) (lf 108862456348742) (lf 5033287691) (lf 5033287691)) (node (lf 1548465) (lf 9076707919149887209540) (lf 1548465) (lf 1548465)) (lf 69826438094895) (lf 6862900443329807499280)) (node (node (lf 10404224882845128286218) (lf 78074720927756) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 121509793849541) (lf 13872528070710125068344) (lf 9372026939125384740892)) (node (node (lf 12416524453) (lf 111057922768918) (lf 12416524453) (lf 12416524453)) (lf 135254830153943) (lf 3416479) (lf 8855401025763917086774)) (node (node (lf 1107989974287311014) (lf 13556596786) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 778329) (lf 3457353) (lf 88520216379406))) (node (node (node (lf 25840603766799) (lf 137449758998636) (lf 25840603766799) (lf 25840603766799)) (lf 13691846853) (lf 9372022478413690945710) (lf 8043618169236979400728)) (node (node (lf 34636696870927) (lf 882782498282045452) (lf 34636696870927) (lf 34636696870927)) (lf 114912858300559) (lf 9298289549712696230074) (lf 7527109338470707314718)) (node (node (lf 11142328850567662002190) (lf 884762) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 1794139) (lf 3408153) (lf 8043735281518988918842)) (node (node (lf 1531963) (lf 13288439878) (lf 1531963) (lf 1531963)) (lf 2105553) (lf 3539287) (lf 108862456250394)))) (node (node (node (node (lf 4630814725) (lf 1157562554328760358) (lf 4630814725) (lf 4630814725)) (node (lf 16980091061) (lf 137454926381166) (lf 16980091061) (lf 16980091061)) (lf 16577781959) (lf 3277175)) (node (node (lf 1286297) (lf 9127215112) (lf 1286297) (lf 1286297)) (lf 119310502125705) (lf 139104664330421) (lf 8043537106642709839900)) (node (node (lf 1351717) (lf 909805195557945358) (lf 1351717) (lf 1351717)) (lf 14027448521) (lf 115457138711701987074490430) (lf 9372080983420424912926)) (node (node (lf 16174686381) (lf 111061680865316) (lf 16174686381) (lf 16174686381)) (lf 6241869853) (lf 3457321) (lf 9372081014206750490710))) (node (node (node (lf 40134926082057) (lf 141300800766002) (lf 40134926082057) (lf 40134926082057)) (node (lf 17114325175) (lf 134148203888690) (lf 17114325175) (lf 17114325175)) (lf 16040943819) (lf 3473789)) (node (node (lf 10256777044239291965446) (lf 8781532959386884407304) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 128656686547147) (lf 140204310323415) (lf 8855274910680699322396)) (node (node (lf 126456052433063) (lf 15972810774) (lf 126456052433063) (lf 126456052433063)) (lf 14832804037) (lf 2105597) (lf 9371783754641110941742)) (node (node (lf 1499191) (lf 90167201906724) (lf 1499191) (lf 1499191)) (lf 8523604047) (lf 3375425) (lf 1107974028146950152))) (node (node (node (lf 24740957921293) (lf 1107994370789785670) (lf 24740957921293) (lf 24740957921293)) (node (lf 2105529) (lf 1071964470836559940) (lf 2105529) (lf 2105529)) (lf 140203907735783) (lf 9371765723749927010320)) (node (node (lf 10404369013426501148682) (lf 738667311950757900) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 121509793800333) (lf 69827377979483) (lf 7895981169550786134046)) (node (node (lf 59926403915789) (lf 1108019656671526934) (lf 59926403915789) (lf 59926403915789)) (lf 5973401673) (lf 3547567) (lf 9298140897932261146678)) (node (node (lf 3825655833) (lf 16375513138) (lf 3825655833) (lf 3825655833)) (lf 729121) (lf 3293515) (lf 10804740118))) (node (node (node (lf 81605370723245044522893318) (lf 1157562559563251828) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 1468220762757857351) (lf 13577380161132188794928) (lf 6346391615862070296604)) (node (node (lf 52231030431767) (lf 107761669537806) (lf 52231030431767) (lf 52231030431767)) (lf 131406606491851) (lf 68727732019293) (lf 8043618172535514284062)) (node (node (lf 855780697969049742) (lf 108856349179930) (lf 855780697969049742) (lf 855780697969049742)) (lf 52232909840411) (lf 3522841) (lf 9298140900131284402234)) (node (node (lf 12752224443) (lf 13556662346) (lf 12752224443) (lf 12752224443)) (lf 1990887) (lf 3408225) (lf 17248321572)))) (node (node (node (node (lf 4764803079) (lf 13288874054) (lf 4764803079) (lf 4764803079)) (node (lf 4228341807) (lf 107757643006002) (lf 4228341807) (lf 4228341807)) (lf 16711999657) (lf 3408249)) (node (node (lf 1745053) (lf 9127477256) (lf 1745053) (lf 1745053)) (lf 13490495625) (lf 1135043461982617780) (lf 8043564128240474112028)) (node (node (lf 99517413531813) (lf 1071934784022609934) (lf 99517413531813) (lf 99517413531813)) (lf 14027432081) (lf 140204578824415) (lf 7896026213243641315372)) (node (node (lf 168229171789875) (lf 134151425392676) (lf 168229171789875) (lf 168229171789875)) (lf 14832853205) (lf 3211569) (lf 9372081032898448162936))) (node (node (node (lf 92369178460297) (lf 135250735710258) (lf 92369178460297) (lf 92369178460297)) (node (lf 466993) (lf 891820483862380612) (lf 466993) (lf 466993)) (lf 68727060930637) (lf 3383707)) (node (node (lf 972878685320454280) (lf 891787498513547272) (lf 972878685320454280) (lf 972878685320454280)) (lf 51132458688581) (lf 9372063017957968363702) (lf 8043681221830785957916)) (node (node (lf 10920724719606218145800) (lf 107756703334422) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 65426781003847) (lf 3219847) (lf 9372026952319524274228)) (node (node (lf 30239992635415) (lf 11140956198) (lf 30239992635415) (lf 30239992635415)) (lf 14967070927) (lf 3506497) (lf 1157516373094875148))) (node (node (node (lf 81000834017446539126980612) (lf 1157560357721391178) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9445588753034933305504) (lf 108858899578950) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 140203773485231) (lf 9372080975723843518480)) (node (node (lf 10478164998020239958042) (lf 111060070252556) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 990906280989720716) (lf 1702428837122097210) (lf 8043564129339985739806)) (node (node (lf 846773498580074636) (lf 90167201529882) (lf 846773498580074636) (lf 846773498580074636)) (lf 8120901705) (lf 3408145) (lf 9372080996614564446262)) (node (node (lf 3825541145) (lf 13154009156) (lf 3825541145) (lf 3825541145)) (lf 1827025) (lf 3227987) (lf 141300398063638))) (node (node (node (lf 113261375897743) (lf 630578720125583368) (lf 113261375897743) (lf 113261375897743)) (lf 118211393167559) (lf 16846348531) (lf 6862900449926877265948)) (node (node (lf 122058542678175) (lf 130851414065166) (lf 122058542678175) (lf 122058542678175)) (lf 8191291231262545068174) (lf 114852675792889672658288700) (lf 9371783745845017919518)) (node (node (lf 8781505959783715618958) (lf 909835981346619418) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 67626072694811) (lf 3375389) (lf 9372080998813587701818)) (node (node (lf 4094124085) (lf 135253487173706) (lf 4094124085) (lf 4094124085)) (lf 892997) (lf 3514795) (lf 141298250907684))))) (node (node (node (node (node (lf 90119) (lf 1157532867514368038) (lf 90119) (lf 90119)) (node (lf 8389107765) (lf 16509747282) (lf 8389107765) (lf 8389107765)) (lf 1958119) (lf 3408241)) (node (node (lf 82209907429036952849072136) (lf 882780298318888968) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1646665) (lf 66528305913909) (lf 7895918118056491204636)) (node (node (lf 270365) (lf 1098956382189010958) (lf 270365) (lf 270365)) (lf 5436465169) (lf 1153060609204125884) (lf 8043735266125826129950)) (node (node (lf 3288670225) (lf 1107996566926999578) (lf 3288670225) (lf 3288670225)) (lf 1126021967399051466) (lf 3490079) (lf 9372062994310682837068))) (node (node (node (lf 4764917767) (lf 2105452) (lf 4764917767) (lf 4764917767)) (node (lf 8523341871) (lf 108858899480626) (lf 8523341871) (lf 8523341871)) (lf 16711753897) (lf 3539321)) (node (node (lf 116560313417880) (lf 137448081276936) (lf 116560313417880) (lf 116560313417880)) (lf 1486237360156401674) (lf 1684415537855774774) (lf 9371765730346996776988)) (node (node (lf 10846928735012546469894) (lf 11006148630) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 1744981) (lf 9445881518900173848766) (lf 9371927868729675431980)) (node (node (lf 11363716799950966136882) (lf 882795692421578788) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 16980353229) (lf 3375413) (lf 725156514947497992))) (node (node (node (lf 1812045835) (lf 1157559257807093828) (lf 1812045835) (lf 1812045835)) (node (lf 1564833) (lf 909834882371895364) (lf 1564833) (lf 1564833)) (lf 69826572574799) (lf 5829873768000938803216)) (node (node (lf 50029859659787) (lf 909801897023062024) (lf 50029859659787) (lf 50029859659787)) (lf 100344237589254090412032012) (lf 66528440393785) (lf 9150566931048665137180)) (node (node (lf 12416524455) (lf 909834881834975254) (lf 12416524455) (lf 12416524455)) (lf 135804250415303) (lf 3318163) (lf 9371864823832450269238)) (node (node (lf 135802102669479) (lf 1107976775717978150) (lf 135802102669479) (lf 135802102669479)) (lf 14966972575) (lf 3260743) (lf 1157562552583929868))) (node (node (node (lf 112161730035853) (lf 141304022384722) (lf 112161730035853) (lf 112161730035853)) (node (lf 5704884293) (lf 1107996566927278154) (lf 5704884293) (lf 5704884293)) (lf 9372026984762366017710) (lf 7895918115857467949080)) (node (node (lf 17044242358287) (lf 135249326424076) (lf 17044242358287) (lf 17044242358287)) (lf 61028197556239) (lf 9372081034555501134010) (lf 8043600158137004769310)) (node (node (lf 846773498580074636) (lf 409626) (lf 846773498580074636) (lf 846773498580074636)) (lf 16711885015) (lf 3211543) (lf 8855364999165921312826)) (node (node (lf 16711622839) (lf 137452107808836) (lf 16711622839) (lf 16711622839)) (lf 1777873) (lf 3424597) (lf 137449758998550)))) (node (node (node (node (lf 4630585349) (lf 1107976778603741222) (lf 4630585349) (lf 4630585349)) (node (lf 12685107373) (lf 16509747308) (lf 12685107373) (lf 12685107373)) (lf 16577847527) (lf 3506545)) (node (node (lf 7674566190327676371080) (lf 74774038659080) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 13490512069) (lf 139104933028053) (lf 9297870667660967264284)) (node (node (lf 1319069) (lf 882783597793673230) (lf 1319069) (lf 1319069)) (lf 5436416017) (lf 115457138711704186634747966) (lf 9298140884738121613342)) (node (node (lf 11879702701) (lf 11006263332) (lf 11879702701) (lf 11879702701)) (lf 6241869909) (lf 3309863) (lf 9371927890719907987540))) (node (node (node (lf 13745036271621) (lf 17249026170) (lf 13745036271621) (lf 13745036271621)) (node (lf 12819325087) (lf 1071967769371164722) (lf 12819325087) (lf 12819325087)) (lf 136354878521512) (lf 3391869)) (node (node (lf 47832447049751) (lf 74772294025224) (lf 47832447049751) (lf 47832447049751)) (lf 129207314784459) (lf 136905775308983) (lf 7822257242551085383708)) (node (node (lf 100617059377319) (lf 13556596758) (lf 100617059377319) (lf 100617059377319)) (lf 14564368581) (lf 1056889) (lf 8043618181331607306286)) (node (node (lf 16443220149) (lf 909817291930681380) (lf 16443220149) (lf 16443220149)) (lf 6376087583) (lf 3506485) (lf 88519813513224))) (node (node (node (lf 5033385995) (lf 141300532609094) (lf 5033385995) (lf 5033385995)) (node (lf 1548449) (lf 1071964470836346948) (lf 1548449) (lf 1548449)) (lf 1648379043718479918) (lf 7895918111459421437968)) (node (node (lf 10404368998033204142090) (lf 9395453964) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 112713566560397) (lf 16712130805) (lf 6862945487022662680606)) (node (node (lf 11342749833) (lf 1098989367538040854) (lf 11342749833) (lf 11342749833)) (lf 135254427492550) (lf 3449251) (lf 9298122883533751631926)) (node (node (lf 135252682408119) (lf 671794) (lf 135252682408119) (lf 135252682408119)) (lf 778321) (lf 3195211) (lf 1098966829294845966))) (node (node (node (lf 43432789811215) (lf 141304022384748) (lf 43432789811215) (lf 43432789811215)) (lf 14228717765) (lf 1974385) (lf 9371864807339775852568)) (node (node (lf 52228882915343) (lf 9529638926) (lf 52228882915343) (lf 52228882915343)) (lf 122609439695047) (lf 9372076526007534436538) (lf 7600896314765679738910)) (node (node (lf 97318524477583) (lf 15972810778) (lf 97318524477583) (lf 97318524477583)) (lf 51133398278171) (lf 3424537) (lf 8043744288718243676218)) (node (node (lf 67624059232283) (lf 134153707094086) (lf 67624059232283) (lf 67624059232283)) (lf 1712289) (lf 3359067) (lf 10805198874)))) (node (node (node (node (lf 1006706695) (lf 1318962) (lf 1006706695) (lf 1006706695)) (node (lf 12684992669) (lf 135256305746036) (lf 12684992669) (lf 12684992669)) (lf 16577781927) (lf 3309943)) (node (node (lf 1482905) (lf 107761266884616) (lf 1482905) (lf 1482905)) (lf 13490512009) (lf 1135043461982863572) (lf 8043555121041219354652)) (node (node (lf 29139809902597) (lf 9002920913168100835342) (lf 29139809902597) (lf 29139809902597)) (lf 16174948559) (lf 140204578889967) (lf 9371765736944066543656)) (node (node (lf 16174686377) (lf 11006525476) (lf 16174686377) (lf 16174686377)) (lf 8389369941) (lf 3506473) (lf 9372026973210245202010))) (node (node (node (lf 110511187435657) (lf 17247649842) (lf 110511187435657) (lf 110511187435657)) (node (lf 17114325167) (lf 135247849734194) (lf 17114325167) (lf 17114325167)) (lf 16846250187) (lf 3506557)) (node (node (lf 10330573028833030774806) (lf 9002893888271801679880) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 128657491853515) (lf 140204310323383) (lf 9150422815860589019164)) (node (node (lf 1384489) (lf 16375513110) (lf 1384489) (lf 1384489)) (lf 16443416773) (lf 2105593) (lf 9371765743541136310324)) (node (node (lf 31339772796951) (lf 1125990074984267812) (lf 31339772796951) (lf 31339772796951)) (lf 6375989279) (lf 3408193) (lf 1125988426656464904))) (node (node (node (lf 42333143965709) (lf 1126008769299300422) (lf 42333143965709) (lf 42333143965709)) (node (lf 1450145) (lf 8781560015069509140550) (lf 1450145) (lf 1450145)) (lf 140203907735759) (lf 8043618164838932889616)) (node (node (lf 1286173) (lf 9224110704167666089996) (lf 1286173) (lf 1286173)) (lf 990906280989769924) (lf 69827377979451) (lf 8043555122140730982430)) (node (node (lf 11068532865973856010252) (lf 1126034055449444374) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 5973401625) (lf 3383707) (lf 9372026953419035902006)) (node (node (lf 8120639543) (lf 16509747250) (lf 8120639543) (lf 8120639543)) (lf 106390194915959185433296928) (lf 3342667) (lf 141298250317846))) (node (node (node (lf 95668115996815) (lf 1126035157578367094) (lf 95668115996815) (lf 95668115996815)) (lf 1468216364308684806) (lf 1153054011731607728) (lf 6420178592157042720796)) (node (node (lf 86441664369572614550765582) (lf 111060204470286) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 122609439694991) (lf 68727732019261) (lf 8855274911780210950174)) (node (node (lf 1071961176731410598) (lf 111055640870938) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 67626341195803) (lf 3244315) (lf 9371927876426256826426)) (node (node (lf 137451705696443) (lf 13556875338) (lf 137451705696443) (lf 137451705696443)) (lf 1990891) (lf 3440993) (lf 141298250432548)))) (node (node (node (node (lf 1543626759) (lf 17248600134) (lf 1543626759) (lf 1543626759)) (node (lf 4228341791) (lf 1071964470836232242) (lf 4228341791) (lf 4228341791)) (lf 15503794345) (lf 3424633)) (node (node (lf 1745077) (lf 9127690248) (lf 1745077) (lf 1745077)) (lf 7969930299079227113608) (lf 2023543) (lf 8043591149838238384156)) (node (node (lf 11544101029) (lf 9076897040647423164430) (lf 11544101029) (lf 11544101029)) (lf 1522266157846528083) (lf 140204578824383) (lf 9371765739143089799212)) (node (node (lf 168229171806259) (lf 135250937036836) (lf 168229171806259) (lf 168229171806259)) (lf 14832853197) (lf 3195187) (lf 88520216551438))) (node (node (node (lf 109961364504713) (lf 141303753916466) (lf 109961364504713) (lf 109961364504713)) (node (lf 96718788214909369626001440) (lf 891820485607211076) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 68727060930605) (lf 3441023)) (node (node (lf 32437673631771) (lf 891787500258377736) (lf 32437673631771) (lf 32437673631771)) (lf 59928551710789) (lf 9150697582724241866934) (lf 9371864809538799108124)) (node (node (lf 10920724719606218129416) (lf 108856349179926) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 47834326425623) (lf 3227907) (lf 8043618185729653817398)) (node (node (lf 65424633258023) (lf 134151559610406) (lf 65424633258023) (lf 65424633258023)) (lf 17114587355) (lf 3522881) (lf 10805673996))) (node (node (node (lf 95118293082253) (lf 17247862866) (lf 95118293082253) (lf 95118293082253)) (node (lf 1613893) (lf 1098987168514850886) (lf 1613893) (lf 1613893)) (lf 140203773452495) (lf 5829873772398985314328)) (node (node (lf 85837127663781805736280076) (lf 9395912716) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1695823) (lf 1702429936633724986) (lf 6862999530218191224862)) (node (node (lf 103365905588388) (lf 1107975676205760538) (lf 103365905588388) (lf 103365905588388)) (lf 5973286937) (lf 3440913) (lf 8043681238323460374586)) (node (node (lf 8120639529) (lf 13154222148) (lf 8120639529) (lf 8120639529)) (lf 2105567) (lf 3277139) (lf 10805411862))) (node (node (node (lf 9346855575561) (lf 7231763262812585050120) (lf 9346855575561) (lf 9346855575561)) (lf 1035945575865450695) (lf 2007157) (lf 7379409283991684235292)) (node (node (lf 999903581619609742) (lf 134149948997646) (lf 999903581619609742) (lf 999903581619609742)) (lf 8781650092566125297806) (lf 114852675792889672121417788) (lf 8043681222930297585694)) (node (node (lf 1071961176664227982) (lf 108858899480602) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 67626072629275) (lf 3391773) (lf 9372026963314640552008)) (node (node (lf 4094124077) (lf 137452510462026) (lf 4094124077) (lf 4094124077)) (lf 892965) (lf 3539297) (lf 1125990077601628196))))) (node (node (node (node (node (lf 141837671120900) (lf 141298384912422) (lf 141837671120900) (lf 141837671120900)) (node (lf 4094009373) (lf 16778215506) (lf 4094009373) (lf 4094009373)) (lf 2023655) (lf 3441009)) (node (node (lf 82209907429036952849055752) (lf 891787497707847688) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 40136939708425) (lf 68727329169461) (lf 8043492070646436053020)) (node (node (lf 270361) (lf 1107963581577969678) (lf 270361) (lf 270361)) (lf 7583965261) (lf 2089087) (lf 8043744273325080887326)) (node (node (lf 7583703081) (lf 7248429082) (lf 7583703081) (lf 7583703081)) (lf 122060556427466) (lf 3211559) (lf 9372081008709192351820))) (node (node (node (lf 4765048839) (lf 17248927854) (lf 4765048839) (lf 4765048839)) (node (lf 8523341855) (lf 1098987168514752562) (lf 8523341855) (lf 8523341855)) (lf 136355549855944) (lf 3219847)) (node (node (lf 30238650343447) (lf 882780298319118344) (lf 30238650343447) (lf 30238650343447)) (lf 1486237360290619402) (lf 136905775538391) (lf 7379535384781250838556)) (node (node (lf 1324083581899038726) (lf 409622) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 64327135158341) (lf 2105473) (lf 9372026947921477763116)) (node (node (lf 11363716799950966136868) (lf 7453376408669798318116) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 6376087639) (lf 3391797) (lf 1157502079175065608))) (node (node (node (lf 5033271307) (lf 1157560357318737988) (lf 5033271307) (lf 5033271307)) (node (lf 2105535) (lf 8781560013969997512772) (lf 2105535) (lf 2105535)) (lf 69826572574767) (lf 6862891436130552741904)) (node (node (lf 50031738740763) (lf 909801898767892488) (lf 50031738740763) (lf 50031738740763)) (lf 114912724082885) (lf 113643749955258445950812216) (lf 9298140883638609985564)) (node (node (lf 11342766217) (lf 909835981346619414) (lf 11342766217) (lf 11342766217)) (lf 1108007568621101254) (lf 3326211) (lf 9371873831031705026614)) (node (node (lf 135802505322663) (lf 13153894450) (lf 135802505322663) (lf 135802505322663)) (lf 17114587295) (lf 3293511) (lf 891801246435426318))) (node (node (node (lf 918828892453732493) (lf 141303619682412) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 5704818693) (lf 1099009158747635794) (lf 5704818693) (lf 5704818693)) (lf 9372026984762365821102) (lf 8043492068447412797464)) (node (node (lf 34636696870935) (lf 137448349712396) (lf 34636696870935) (lf 34636696870935)) (lf 61028197523471) (lf 9372081034555501002938) (lf 9371765731446508404766)) (node (node (lf 1433647) (lf 13153894426) (lf 1433647) (lf 1433647)) (lf 14564368585) (lf 3277079) (lf 9298086856935755857978)) (node (node (lf 12416622761) (lf 111063962566726) (lf 12416622761) (lf 12416622761)) (lf 2105561) (lf 3359063) (lf 1318938)))) (node (node (node (node (lf 2483134469) (lf 1157560355305472038) (lf 2483134469) (lf 2483134469)) (node (lf 16980091067) (lf 16778215532) (lf 16980091067) (lf 16980091067)) (lf 16040911047) (lf 3539313)) (node (node (lf 7674638256168252850316) (lf 90169080578056) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 110514274869385) (lf 139104933028021) (lf 9371657643955939688476)) (node (node (lf 1319065) (lf 7453376396575170412558) (lf 1319065) (lf 1319065)) (lf 7583965201) (lf 115457138711704186634616894) (lf 9371927861033094037534)) (node (node (lf 11879686313) (lf 107763145932836) (lf 11879686313) (lf 11879686313)) (lf 6241869901) (lf 3326247) (lf 9372026969911710318676))) (node (node (node (lf 22541666230281) (lf 141300398063666) (lf 22541666230281) (lf 22541666230281)) (node (lf 12819292335) (lf 1107996566926999602) (lf 12819292335) (lf 12819292335)) (lf 136355549610152) (lf 3416479)) (node (node (lf 10256777031044749778950) (lf 7453367386077380771848) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 1053962173398221003) (lf 140204310421719) (lf 7896044218846057807900)) (node (node (lf 126455515512999) (lf 671766) (lf 126455515512999) (lf 126455515512999)) (lf 16443449557) (lf 1056881) (lf 8855274920576303972398)) (node (node (lf 16443154597) (lf 9076707901557701165092) (lf 16443154597) (lf 16443154597)) (lf 8523604055) (lf 3359031) (lf 141296371859464))) (node (node (node (lf 1155085) (lf 1098987171535028294) (lf 1155085) (lf 1155085)) (node (lf 2105533) (lf 1098986069003223108) (lf 2105533) (lf 2105533)) (lf 140203907735787) (lf 8043492064049366286352)) (node (node (lf 10404369013426501156891) (lf 90169349013516) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 121509793849485) (lf 9445854497302812229816) (lf 8043537107742221467678)) (node (node (lf 6789194545579406164104) (lf 1107996566926999574) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1108007568621101254) (lf 3482023) (lf 9371909859828724056118)) (node (node (lf 135252279746726) (lf 884786) (lf 135252279746726) (lf 135252279746726)) (lf 761945) (lf 3244363) (lf 1107974028549603342))) (node (node (node (lf 43433863553039) (lf 1126030759531855982) (lf 43433863553039) (lf 43433863553039)) (lf 14228750533) (lf 13577380161132323242032) (lf 9372026936926361485336)) (node (node (lf 52231030431771) (lf 90169483231246) (lf 52231030431771) (lf 52231030431771)) (lf 131405532717255) (lf 2072701) (lf 7822257243650597011486)) (node (node (lf 105015105872015) (lf 16375513114) (lf 105015105872015) (lf 105015105872015)) (lf 67626206978075) (lf 3473689) (lf 8855419042361449857082)) (node (node (lf 67624193450011) (lf 135253218738246) (lf 67624193450011) (lf 67624193450011)) (lf 9445732885817342951584) (lf 3318163) (lf 141303619682330)))) (node (node (node (node (lf 1543577607) (lf 2105394) (lf 1543577607) (lf 1543577607)) (node (lf 16980091053) (lf 891820483057057842) (lf 16980091053) (lf 16980091053)) (lf 15503777959) (lf 3342711)) (node (node (lf 1745049) (lf 108860778528776) (lf 1745049) (lf 1745049)) (lf 14027399365) (lf 1135043461982863540) (lf 6715398554930970476572)) (node (node (lf 3557105701) (lf 78072574001166) (lf 3557105701) (lf 3557105701)) (lf 14027432137) (lf 140204578889951) (lf 8043618178033072422952)) (node (node (lf 32439284441139) (lf 11006738468) (lf 32439284441139) (lf 32439284441139)) (lf 6241820701) (lf 3457325) (lf 9372063014101892137072))) (node (node (node (lf 110512261177481) (lf 17247862834) (lf 110512261177481) (lf 110512261177481)) (node (lf 516153) (lf 1126034055449444402) (lf 516153) (lf 516153)) (lf 8389533805) (lf 3539325)) (node (node (lf 84628054252200188107210760) (lf 9076680864566774104072) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 128657491869899) (lf 140204310192311) (lf 9297996768450533867548)) (node (node (lf 22542605918217) (lf 16509747222) (lf 22542605918217) (lf 22542605918217)) (lf 1098999269854716100) (lf 2105585) (lf 8043618184630142189620)) (node (node (lf 65424767508503) (lf 9076897052742051069988) (lf 65424767508503) (lf 65424767508503)) (lf 8523603999) (lf 3440961) (lf 1157562552315494408))) (node (node (node (lf 42334217707533) (lf 1157562556476244038) (lf 42334217707533) (lf 42334217707533)) (node (lf 2105521) (lf 9002920943954426413126) (lf 2105521) (lf 2105521)) (lf 140203907735727) (lf 9371864802941729341456)) (node (node (lf 33537051025421) (lf 9395650572) (lf 33537051025421) (lf 33537051025421)) (lf 8117504253868195217548) (lf 68727731871803) (lf 6715398556030482104350)) (node (node (lf 97318390243469) (lf 11006148634) (lf 97318390243469) (lf 97318390243469)) (lf 8120901717) (lf 3244301) (lf 9298276005921082507318)) (node (node (lf 3825639449) (lf 108864805060676) (lf 3825639449) (lf 3825639449)) (lf 1827037) (lf 3391821) (lf 1318934))) (node (node (node (lf 113260302041231) (lf 1157562559697469558) (lf 113260302041231) (lf 113260302041231)) (lf 1468220762355195910) (lf 16577896691) (lf 6641539521041959993372)) (node (node (lf 122608365592719) (lf 9530130446) (lf 122608365592719) (lf 122608365592719)) (lf 131405532717199) (lf 68727329366109) (lf 9150422816960100646942)) (node (node (lf 1071953480082833550) (lf 7248166938) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 67626072694859) (lf 3277083) (lf 9298239979323086733370)) (node (node (lf 137451705696443) (lf 130855440597066) (lf 137451705696443) (lf 137451705696443)) (lf 16242262246) (lf 3473761) (lf 882795697723179044)))) (node (node (node (node (lf 2617368583) (lf 17248632906) (lf 2617368583) (lf 2617368583)) (node (lf 8523341883) (lf 1107993268392067122) (lf 8523341883) (lf 8523341883)) (lf 16712081609) (lf 3449251)) (node (node (lf 14295474329) (lf 130851011411976) (lf 14295474329) (lf 14295474329)) (lf 1663051) (lf 69827109511255) (lf 6863008536317934354460)) (node (node (lf 12080971941) (lf 213014) (lf 12080971941) (lf 12080971941)) (lf 185823237144659) (lf 140204578693311) (lf 8043618180232095678508)) (node (node (lf 1482805) (lf 137449960325156) (lf 1482805) (lf 1482805)) (lf 16980353243) (lf 3277107) (lf 17247862817))) (node (node (node (lf 109962438312073) (lf 141304022384690) (lf 109962438312073) (lf 109962438312073)) (node (lf 1564861) (lf 8781541999571487998020) (lf 1564861) (lf 1564861)) (lf 62129722466349) (lf 3473791)) (node (node (lf 50029859676187) (lf 8781541966586139164680) (lf 50029859676187) (lf 50029859676187)) (lf 59928551710733) (lf 9372058511608756486326) (lf 8043708243428550230044)) (node (node (lf 92919941079177) (lf 111055640870934) (lf 92919941079177) (lf 92919941079177)) (lf 65426781003799) (lf 3260675) (lf 9297996782744185028662)) (node (node (lf 65424633258007) (lf 891803992932794406) (lf 65424633258007) (lf 65424633258007)) (lf 14967038159) (lf 3547567) (lf 141296640294924))) (node (node (node (lf 112711552868493) (lf 141303619682386) (lf 112711552868493) (lf 112711552868493)) (node (lf 46734412161093) (lf 9224471024023693590598) (lf 46734412161093) (lf 46734412161093)) (lf 140203773452463) (lf 6862891440528599253016)) (node (node (lf 10478164998020239958028) (lf 9396125708) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 61028331806791) (lf 140204713140467) (lf 8043591150937750011934)) (node (node (lf 96768634421388) (lf 909818389160312858) (lf 96768634421388) (lf 96768634421388)) (lf 8120901657) (lf 3457297) (lf 8043699252721969889338)) (node (node (lf 8120639513) (lf 130855037943876) (lf 8120639513) (lf 8120639513)) (lf 1826977) (lf 3293523) (lf 134151224066070))) (node (node (node (lf 44533509398537) (lf 7305550239107557474312) (lf 44533509398537) (lf 44533509398537)) (lf 126457663258823) (lf 8389599349) (lf 7526983236581629083676)) (node (node (lf 999903581619609742) (lf 135249460641806) (lf 999903581619609742) (lf 999903581619609742)) (lf 8781650092566125265038) (lf 114852675792886373586534460) (lf 7896125284738862252062)) (node (node (lf 3288719377) (lf 111056177938458) (lf 3288719377) (lf 3288719377)) (lf 104576584825608357357895706) (lf 3440925) (lf 9371900864724097204300)) (node (node (lf 4094124061) (lf 884818) (lf 4094124061) (lf 4094124061)) (lf 958533) (lf 3211631) (lf 1157562554194542628))))) (node (node (node (node (node (lf 872488965) (lf 141298385125414) (lf 872488965) (lf 872488965)) (node (lf 8389107757) (lf 15972810860) (lf 8389107757) (lf 8389107757)) (lf 1892551) (lf 3457393)) (node (node (lf 79724190736521) (lf 9127018504) (lf 79724190736521) (lf 79724190736521)) (lf 12101460473106039078920) (lf 139104664576213) (lf 8855148809891132719132)) (node (node (lf 270353) (lf 7305793436785970806798) (lf 270353) (lf 270353)) (lf 5436448785) (lf 69827243729007) (lf 8855419026968287068190)) (node (node (lf 7583703057) (lf 134148204101658) (lf 7583703057) (lf 7583703057)) (lf 137453853442267) (lf 3227943) (lf 9372026966613175435342))) (node (node (node (lf 1122313) (lf 17248977012) (lf 1122313) (lf 1122313)) (node (lf 12819325111) (lf 1107994367903711282) (lf 12819325111) (lf 12819325111)) (lf 136355549855912) (lf 3244411)) (node (node (lf 47830836387863) (lf 891787497708077064) (lf 47830836387863) (lf 47830836387863)) (lf 120410416455883) (lf 140204444672215) (lf 7527109337371195686940)) (node (node (lf 1324087979945549830) (lf 13153894422) (lf 1324087979945549830) (lf 1324087979945549830)) (lf 12544308438262711230532) (lf 1056895) (lf 9372080991117006307372)) (node (node (lf 12416622757) (lf 891802891676336164) (lf 12416622757) (lf 12416622757)) (lf 6376087631) (lf 3424565) (lf 738678858701897736))) (node (node (node (lf 1812062219) (lf 1157562556342026308) (lf 1812062219) (lf 1812062219)) (node (lf 1548473) (lf 9002920942854914785348) (lf 1548473) (lf 1548473)) (lf 62129856700463) (lf 8043483056850111528976)) (node (node (lf 50031738707979) (lf 9224470989938833129480) (lf 50031738707979) (lf 50031738707979)) (lf 114912724082829) (lf 13872528070710259286072) (lf 9371927859933582409756)) (node (node (lf 11879653541) (lf 111056177938454) (lf 11879653541) (lf 11879653541)) (lf 122060287959238) (lf 3350935) (lf 9371900852629469298742)) (node (node (lf 104465954168998) (lf 13288128562) (lf 104465954168998) (lf 104465954168998)) (lf 9371950412022486253726) (lf 3342663) (lf 88520216166414))) (node (node (node (lf 1171471) (lf 141303753916524) (lf 1171471) (lf 1171471)) (lf 117111747322053) (lf 9372026984762097385646) (lf 9371765728147973521432)) (node (node (lf 52228882915351) (lf 7453367388276404027404) (lf 52228882915351) (lf 52228882915351)) (lf 114912858300615) (lf 9372081034554964132026) (lf 7379535385880762466334)) (node (node (lf 61026049777679) (lf 13288128538) (lf 61026049777679) (lf 61026049777679)) (lf 14564270233) (lf 3326231) (lf 9371873833230728282170)) (node (node (lf 16711622837) (lf 13288226886) (lf 16711622837) (lf 16711622837)) (lf 1777825) (lf 3424599) (lf 2105370)))) (node (node (node (node (lf 4630618117) (lf 1125991177113255974) (lf 4630618117) (lf 4630618117)) (node (lf 12685058221) (lf 134156391448686) (lf 12685058221) (lf 12685058221)) (lf 16040911015) (lf 3252619)) (node (node (lf 7674638256168252833928) (lf 738665112927502344) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 14564270279) (lf 136905641074869) (lf 6862945485923151052828)) (node (node (lf 1319057) (lf 891790797048430606) (lf 1319057) (lf 1319057)) (lf 14027448525) (lf 115457138711704186097745982) (lf 9372026940224896368670)) (node (node (lf 11879686289) (lf 108862657576996) (lf 11879686289) (lf 11879686289)) (lf 8389369947) (lf 3424553) (lf 9372026971011221946454))) (node (node (node (lf 40133852274697) (lf 108862456250418) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819292319) (lf 7248429106) (lf 12819292319) (lf 12819292319)) (lf 16846282987) (lf 3441021)) (node (node (lf 10256777044238889312262) (lf 882780299258789896) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 119860593524939) (lf 135805995245751) (lf 8043618171436002656284)) (node (node (lf 126456052383911) (lf 884758) (lf 126456052383911) (lf 126456052383911)) (lf 134705007206597) (lf 2105599) (lf 9297996778346138517550)) (node (node (lf 1098981675520925860) (lf 9224281854147646013476) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 6376054815) (lf 3350935) (lf 1157559253780561928))) (node (node (node (lf 15944059559941) (lf 1157559257941311558) (lf 15944059559941) (lf 15944059559941)) (node (lf 1515681) (lf 1107993268392181828) (lf 1515681) (lf 1515681)) (lf 132507192090799) (lf 7896026197850478526480)) (node (node (lf 10404369013426366930954) (lf 738667310205927436) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 114912724033677) (lf 2056315) (lf 6862963501421172195358)) (node (node (lf 1417261) (lf 134148204101654) (lf 1417261) (lf 1417261)) (lf 135254830145734) (lf 3514795) (lf 9150566945342316298294)) (node (node (lf 135252682399910) (lf 15972810802) (lf 135252682399910) (lf 135252682399910)) (lf 1056857) (lf 3260747) (lf 1125988427059118094))) (node (node (node (lf 81605370723237347941498886) (lf 1157560360539963508) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1630279) (lf 13577380161132323012656) (lf 6198817663272125448220)) (node (node (lf 34636696838159) (lf 9529868302) (lf 34636696838159) (lf 34636696838159)) (lf 113813078204559) (lf 68727732084845) (lf 7896044219945569435678)) (node (node (lf 131403384938639) (lf 16778215450) (lf 131403384938639) (lf 131403384938639)) (lf 52232909905947) (lf 3490073) (lf 9150566947541339553850)) (node (node (lf 67623924949019) (lf 137452242026566) (lf 67623924949019) (lf 67623924949019)) (lf 1925351) (lf 3375457) (lf 135250735710234)))) (node (node (node (node (lf 2617319431) (lf 13154656324) (lf 2617319431) (lf 2617319431)) (node (lf 4228341815) (lf 909834881834975282) (lf 4228341815) (lf 4228341815)) (lf 16175128777) (lf 3375481)) (node (node (lf 1482909) (lf 111059801817096) (lf 1482909) (lf 1482909)) (lf 14564270277) (lf 1117027414004367540) (lf 6862972507520915324956)) (node (node (lf 2751766533) (lf 1098956382189273102) (lf 2751766533) (lf 2751766533)) (lf 16174948557) (lf 140204578889919) (lf 9372026945722454507560)) (node (node (lf 168228903354419) (lf 130852890460196) (lf 168228903354419) (lf 168228903354419)) (lf 8389369885) (lf 3359023) (lf 9372081028500401651824))) (node (node (node (lf 110512261243017) (lf 141303619682354) (lf 110512261243017) (lf 110512261243017)) (node (lf 516145) (lf 7453376426261984362564) (lf 516145) (lf 516145)) (lf 7584194637) (lf 3359103)) (node (node (lf 10330573028833030774792) (lf 7453376393276635529224) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 1679437) (lf 9372063017957968363734) (lf 9371783744745506291740)) (node (node (lf 10920724715757726105608) (lf 16778215446) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1761367) (lf 3195139) (lf 9371864822732938641460)) (node (node (lf 34638307680279) (lf 107763280150566) (lf 34638307680279) (lf 34638307680279)) (lf 14967070935) (lf 3473729) (lf 738678858970333196))) (node (node (node (lf 42334217805837) (lf 111061479604298) (lf 42334217805837) (lf 42334217805837)) (node (lf 2105505) (lf 9076707920249398837318) (lf 2105505) (lf 2105505)) (lf 132507191861423) (lf 9372026932528314974224)) (node (node (lf 51129237069837) (lf 107761535320076) (lf 51129237069837) (lf 51129237069837)) (lf 990906280989769868) (lf 69827243499579) (lf 6862972508620426952734)) (node (node (lf 103915460010125) (lf 909817289648668698) (lf 103915460010125) (lf 103915460010125)) (lf 5973385241) (lf 3244303) (lf 9372062982216054931510)) (node (node (lf 8120639541) (lf 111063828348996) (lf 8120639541) (lf 8120639541)) (lf 1827033) (lf 3195219) (lf 2105366))) (node (node (node (lf 927837191354318991) (lf 76974940848136) (lf 927837191354318991) (lf 927837191354318991)) (lf 1468220762757849094) (lf 16846332147) (lf 6715326497336932417564)) (node (node (lf 122056529404046) (lf 9530343438) (lf 122056529404046) (lf 122056529404046)) (lf 8781650092566125297862) (lf 68727329366077) (lf 9297996769550045495326)) (node (node (lf 1071961176731410574) (lf 909834881834975258) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 50033349713947) (lf 3293467) (lf 9372026955618059157562)) (node (node (lf 137451705696443) (lf 134153975529546) (lf 137451705696443) (lf 137451705696443)) (lf 958573) (lf 3490145) (lf 1157532867380150308)))) (node (node (node (node (lf 4764852231) (lf 2105426) (lf 4764852231) (lf 4764852231)) (node (lf 4228309023) (lf 909835981346619442) (lf 4228309023) (lf 4228309023)) (lf 16712081577) (lf 3473785)) (node (node (lf 14295670937) (lf 134149546344456) (lf 14295670937) (lf 14295670937)) (lf 50033081278475) (lf 66528440148023) (lf 7896026204447548293148)) (node (node (lf 12081004709) (lf 111055640674326) (lf 12081004709) (lf 12081004709)) (lf 185823505580115) (lf 9445881521099733975230) (lf 9371864818334892130348)) (node (node (lf 31339638579237) (lf 891802890870865956) (lf 31339638579237) (lf 31339638579237)) (lf 14832804045) (lf 3309875) (lf 141303619682337))) (node (node (node (lf 900812294652559497) (lf 141300398178372) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1564857) (lf 9002902928456405270596) (lf 1564857) (lf 1564857)) (lf 68726792233005) (lf 3506559)) (node (node (lf 50031738724379) (lf 9002902895471056437256) (lf 50031738724379) (lf 50031738724379)) (lf 44535388872717) (lf 2039929) (lf 8043744272225569259548)) (node (node (lf 11342766245) (lf 5503336470) (lf 11342766245) (lf 11342766245)) (lf 65426780905495) (lf 3285391) (lf 9371846809433940754486)) (node (node (lf 65424633159703) (lf 9002902911963730853926) (lf 65424633159703) (lf 65424633159703)) (lf 17114587351) (lf 3211591) (lf 1157559254048997388))) (node (node (node (lf 112711552966797) (lf 135250735710290) (lf 112711552966797) (lf 112711552966797)) (node (lf 5704851525) (lf 111057922834506) (lf 5704851525) (lf 5704851525)) (lf 140203773255855) (lf 8043483061248158040088)) (node (node (lf 990895282853224588) (lf 130851279847436) (lf 990895282853224588) (lf 990895282853224588)) (lf 61028197556295) (lf 140204713140459) (lf 6863008537417445982238)) (node (node (lf 103365905588364) (lf 1098969576328445978) (lf 103365905588364) (lf 103365905588364)) (lf 14564384981) (lf 3490065) (lf 9298077849736501100602)) (node (node (lf 12416639157) (lf 134153572876356) (lf 12416639157) (lf 12416639157)) (lf 2105565) (lf 3342675) (lf 141303619682326))) (node (node (node (lf 82209907356971112272592904) (lf 639585921125171208) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 126458200129735) (lf 68727597867093) (lf 7600770212876601507868)) (node (node (lf 1318945) (lf 78072573739022) (lf 1318945) (lf 1318945)) (lf 5436465225) (lf 139105067245757) (lf 9371864810638310735902)) (node (node (lf 3288702993) (lf 111057922768922) (lf 3288702993) (lf 3288702993)) (lf 138003542139083) (lf 3490077) (lf 9298140910026889052236)) (node (node (lf 8389107771) (lf 15972810834) (lf 8389107771) (lf 8389107771)) (lf 958501) (lf 3285391) (lf 11141390374))))))
set_option maxRecDepth 524288 in
private def p17217 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17c32886a305fa076c0eb871315721cca12ec5350a6614c424983f10849061621c825d108100de29785350ea614c43ac80370e8610e40c2874704da098c42041858a5e14d43a985310eb200dc3a184390a661d5c3728300806f00dc0c28865060a14bc299853107ca0f6c24c849308ea219c42d846d10820a2c425834506721d32236c401035a1fe2182c037030a0c0629785330eae14c43ac8525060a026c04c87330d46075c57a41858a5e14cc3ab85310eb211fc240846d0e8d00de01b80270a5e14cc3ab85350ea614c43ac83e907be10ec180871b15de19440c282d9009a017c35182fd0e8e0c1407586e5890211b604d8732860b14bc299875706ba025433340eb8a6214bc3ac8209072e14d43a9830d030e041c29987570a4a095c07542fd8a6214bc3ac8209072e14d43a9830d030e041c29987570a4a095c23f835501d7132430c861b0a92152c2bd855b0be6036c04083d301d6019c56f86e4830b14bc2988759060214cc3ab852504b6099c3a3847f06aa0e4c26486190a92178419340f18a6214bc3ac852507b6095c122839704120f4c11d80f101f21b9201bc52f0a6a1d4c298875907d20f7c01b843b08721c6c3a18301030a2bec16c804d00ba017c32886a3020e061c1cb820905fa15642a4857b01b90c0629785330eae0f9412881dd060a2acc33341858a5e14cc3ab874706aa14c43ac847f0a6a1d4c01b84390e8610ec38d852504aa0934264861b0a96156c0c28aef0f5e19440c3849909260bf41f88aed02c5061629785330eae1d1c1aa85310eb211fc29284c90c36152c2ad85350ea600dc21c874308761c6c1f483df030a0bf414c82d885fb013402e8651020e2be201bc52f0a661d5c29a87530a621d6429287ad05260a640c282fd0c0a152c30d8305006e1d1c23f8355099100de29785330eae1eb41828293053214d43a9818505fa18142a5858f10820c041ae8667006e1c4c200813a860b076c0ee8713006e199a180c7ad05260a6429785350ea6061417e86050a96186c2b5879d0a661d5c29887590a4a1324263848115fa1ccc05a8af085fb14bc29a87530a4a0fa41ef83db08e211b41828301061a11043a187450ca20b6404382fc830b06140c38713006a194257ec49b0a5e0f941ed829310960d3419f874c95f714bc29a87530a621d64133874308720a643d64af9861a021257bc187061a11c257ac209072e132427e861915e718b43154af1813e199a577c3e904ae095402e808e8837106c1fa45718aa215c2576c119084d2bae1f98ae488cf0e5c06e446588ce0fbc23240df87be095c12680de95d301241504ae78642176e00285db0bfe14f256ac40d05012a7e29a85330a5e102c56a84608b1b163454f827495cb14cc2988ae3835a1252570c18d023205321dcc31507712b7e12283db01f52b3e1e98acf0be52b761e9850d0c6e17ba56dc5a503492b6623b83f48773099c14d43998b7e09d2144c31107720e6414483ed054e0d94136439987320e6c1364ad78b6608ea56ac3f3096d0a26188828907d92b26564823a85f311d425c40f7821203da144c28905f12b4e23c84b695a315442fd4acf898e2b362a5861a959718b42f045f78a9e17dc1e94ac98b6218de31c86368ac718942b14ac78c5a16922b9c60f0ae51fd63fb87f504b12b161aa83269587090411e815e8ffb0ccc0d74159823205623fdc7fb0ffa0962560c10d15660f9412c4abf8232056a55ec0dd034a15f430e85a6957711e41fa4ab98232083c0d74ab78746140a409c9cd07ee2742400c815102609623ffc7ff1002096255ac32114d329a42b1436787ee26aa05cc10d06ce02e2559c10d01712ac62e685d8955f155c2e04aad80e2161e2c385578c1e155a555c40b07e914e62df85390b960a82288c5270a212aa6316857a954f14b4237823b0c0e18242db4aa58bb2189e30786268bcb18e42f24aa3835a047a2e2c5890acb17fc2b245438bda17122a0c0050a861502539ca7304e5151e2a3858c9543163413b8a9f8a8e171a54ec5c50bda162a54dc5bf0a72172c1524a9994fa09da54bc339152b09dc549c32114fb16fc534c6250bad173630785cc890714c42978a7d090629bc273484f8376066a241c84f090629f41fa847714d12a46165826c94d71fc41fd8822909f120c4278a69906e0fdc41a484f8a620fc424185330926125419981ad105a10043f9448394fa14c4297848307e22a423a5c199151a0c7a3a4c5ed0bb914fe2ff85da89072a4c23b847914d22a5424188650242091412881c910de14d4299853107ca0f6c1fc8843084a0a2c1a2884f06721d2421a874a89072a54090824504a207241b485350a66120c29f858907ee0ff44208425084e0a2c0998a6a8b3b009409344838a6614c42ce85db032e120c18f4a95837621bc1fb8866952729f4298852f1523093412281f109c52a3e190819b151b17742f6859e8eab00740b381288907120c242875494d7049c0128a6a951716142cd4a8983721f82543c1a103312a162ff859c95070a8c540c0050b9a183c29d45d18bda174253fc04b054929f6298852f07e610cc53784e507be0f6c1c24a7b87ee209a53cc2df14ef0a9453ac27714e729b42e54a7184ce0b4a535ca6b109d29be126824503e129b631285be94d70fdc4254a6990ba0fdc42d45858c4a1612533c2df04ed) (q (ReplayFast.packedGroup 6 0x1f841a4846c8ad718742b5462d8d920e5c2a880eb016516d62da823a8c370f6c12b824501f1181e0fa8776838f14bc29a856f0cda1f5c29a852f07b6095c128824501f21c3c05281c7006d181608280b7010a17262b5861d0ab516ce1bd87928b5b14c429785350f2e14cc3ca847f09021e3404f87388b0318e42d6456f809a095c298852f0a6a1e5c29987950a4a0f7c1ed8245012a024c04880f90f1a1ce424c86c90e1e0e4c23f82030f3e15443f6857f017a153c3c986330ac30e1c26784f88abb0fa41ef857b0aa2013416c45598bf215ba2a8c20901b9153603285ee887b15ac30e85f2830315342ae40658c721602031c09d00c6060403243058a6614c42978475096e12e424a833703620674143c31d151a065a032c05b061200dc0328475040e0f941ed8349050e0c12032c06506122b9421e85330a5e104425c443d80b610f4103430984a209140e34065813a018c02d85350a6614c42978181061211d420284b9092a109c0d8819d035a04cc03282fd100e212c41a802508cf049c2c48a85032d0c2604e80630302016c1f283db04a209141a281c9006e0c1410382878a6a14cc297846681e31544420406380c60f941f4829b0a6a14cc298842d084a0a1c1f88ae280c7016c29a85330a6209441228407084e15840318309092a11d4422855904ba072407888028ab3210421ec06505f90c2620385350a66109c128825500c621041268245035a0fec3fa42fd8a6a14c429782fd087a1e5a031c05b0a6614c42ac8495014206b403280630aa20954126816305fa0c222acc47507f215622b0c05b0a6614c41ef83db106a20b415d840110621fcc0d68aeb092a0acc23b83868ab3081c09f855188021fe2103c83510ce0944122820688e3211415d885888cf119c21c879508db127c3c744678a6614c42978799093e1e42050c5330a6212540508492887f0f4c2648acd0be510f621e8726861314c429785350f2e0fa412b8255049a023c0b186590e4e015421e87bc85fb14d429782fc860b20ec544880c860314d4299842c85fb10e421f8724812f14cc2988099012e1262143c5350a660fa41f2825504a2053414d840908490276199826c80b714d429787810a621e1421a805b0ff20a1c136809c850f016c3fc809d00b614cc29787830a621e14131873709020ccc432426384a209343fe4185853209a20c0c5350a6610240a2842681df15442b0409d8802210202fc25500b614bc29887850a6a1e0412681630e3e10ec411405b8a5e060402f852f0a661e0c298878500b6120423f87370efa0464050806280b7017c02681110a6614bc3c185310f0a027432a805b0d76018c1cb820902321cdc0eb81031579016e02f852f0a621e1429a878100b61c7c21d8aa310c9027629785310f0a14d43c0809d02321c7c21d81ad10c9027629a852f0f020c340c3810700be013408885330f0614c43c285250e6e080c0eb80ef0cd606942d285a70a92152c2ac85b30afa020411d809d08ce1aea04ec0670a6614c42978257013a2b7c24c86ff01d21fb207ec5250c321322077c5330a5e1e0c1ae81d70a621e1410185350f020c340c3810700be0134088852507b6095c12281a50b4a15242ac85690b660204059823b00ce03bc07e86fe806b0fa412b8255006a023a02fc5330a5e1e0c29887850a6a1e040c2873704c60a1c08c805f0e3e1aec21d8865014211fc3be42878a5e060629987830a621e1423e85350a66109c1318181106d098e2978185035a1cda02fc52f030a1cdc29887850a6a1e041f4825704aa04640a5871f011e017c32a425d8a6a14cc204813f084d0616299852f0f0614c43c2853504a209140ce8481030a219424a883507e211d42138867027e081e0a78806830b14bc29887850a6a10d43c0418184a209142048405101221bc0a7c1c901e306ec01b40eb8af618b42b440d38a9a181a032c255049a056a02fc0d3029e10ec02880650f7900de29785350ea600dc39f83090a661d5c2988759030a1c6c21d8525030211c4303854d0bea16dc302854b0ad6081c43284810e6603ac33381dd020a017c1ac80a1016603c435141858a5e14cc3ab80370a621d6412a824d030a1204399815b0a6a14cc08c842c830b14bc299875701d6199c0ee82070a6a1d4c01b873f06b20c2429887590a4a0fa41ef8865099210e430f87430a9a172412e8287030a096c16c425d8a5e03ac33380370e7e009c0178aef0ca103ae02f852f0a661d5c01b873f06b214c43ac852504aa0934131825d013e027439986a30406075c26480eb0c32058c2a4811115b5097602f852f0a661d5c298825d0eb1098e103805f0a5e14d43a985330eae14c43ac871b0876219412ec481013e1cca103c05f0a5e14d43a98533006e1cfc18485310eb2149423d842507e2125412e871b030210ec10384710c06152431584fd072e0284351425d8a6614c429a8037084a0fc424a8409085a11ec02f852f04aa09441268ae10232009c0b18af1030b013429785350ea614cc3ab80370e7e0d64184852503ba132430d854b01d604142ad86a300b619440c3808481d7013429785350ea614cc3ab80370e7e0d6429887590a4a2bd407584390ca201743a1405f806e09ac298852f0eb214cc3ab874708fe14d43a980370e7e0fa41ef8251030a1d0c16c804d04ba219421d871b00ba) (ReplayFast.packedGroup 6 0x134439e443d89ae135404b439b8a62016c3af84d10eb90e4e38e84d30e410e26224844700650df6035806d0db10c5608181d9016d0c1e017817f00a218120c7c48707e902360c7808c86030c541cd83ec85ff14b423741e78a62079c24684cc85fb082427d42d587aa0f6416b425787a6153407940dd83ba0d741e9843d0165025e298852f04ae0f7c1ed824d048a07c407c87790e22018c06e847909c6025c27242c38b1a049a160c28b0581076e0ed813a858314d4299840708490afe165806084c717e42af41d3830e0c3404041c78666056614c826a81d711d406fc40507e90376298852f0a661e641f283db04a209141a481cb0f2200dc24f80ab0fc1036e146826881b311d418283230925029e2fc857e813311d41fa405f80be1b1c35b80c50d19017e02f86f9017a1dca04bc4330709023e13382d880c71f9c41581ef1029017e05f80bb0e19015e145826a806714d429780970066037c3644033812e14c429785350f2e14cc3ca83e904ae0954128824d048a015c0478ac10cae19b4019805b00a61e94016871700c61efc240873900be0bf43de405f84aa09340ac403387d2025c01983df05ad015e2978535004e017c3c680a70cda14c43cb839704120264299879506ba015a053c099006614c429785350f2e08241cb8103012e14cc3ca852507d20f7c12a824d0b5a027c39c80d90afa15fc2a5854f0b4e18cc06e84fd0222058c0e94099806614d429783df07b6095c122809880bf00cc297853507be0f6c12b824500be026607c870f017a0e143c9405f8a5e14cc29a879506aa14c43cb847f006608241cb8103012e14941f483df01b215f42bf854b0a9e178c319832709fa096c16a805b00c60b043df40578206077405b80eb01b100d6126824503e500ce14e85350a5e00cc3c9852f0a6a09141ed825701f21c3c1d580bd0a621e5c10483970206093406c85790aa617ac1be84cf09aa181a019c5310a5e14d43cb8209072e040c01980350cda16b406c87ed0afe153c3198098806b14bc29a824507b6015c12b80f90e1e14c41f283df014e02943c78037006a0e1c1a48433095e138a01ac1c70a5e14d412283db00ae095c07c870f07ca029c052878f006e036c1a440338a5e14d412283db00ae095c07c870f01761ddc07385310f2e08241cb85330f2a14941f2824d03ea133c019878d0136025439c866d0902075c1ae80a709f21e3c31583490a92126c30c84c4806714c429785350f2e08241cb8103012e14cc3ca852507d2095c12a847f06aa13e4315862f0c6615242a5854f0ad217c42f1857f07a60c9c2a882bf00be0a9c3c3830305fe195c3bd808f006a00cc01387170cda076c05b41c7849a091421981f681b7101425783f4813308241cb852507be0f6c23d856080af02642a4857b038e208c2978535012e093412a805702c61c940a887f080af036c04c85490bc214c429785350f2e0e5c04b85330f2a0fa41ef805705b2096c133878d08fe2b1202bc05b00ae02642a4857b038d015e04b85350a5e0954126805702be1c920e9c2d705fa016a06dc0db02960c0206ec48103ae069206dc0990a9215ec298852f0a6a1e5c1cb8103012e14cc3ca83e904ae0954047865703a6120439c855100a21c9408c83010a5e14d404c854901ba036c3c641d38a6a14bc04c854901ba1e34315857b0a621e5c10483970a4a13e4267852f0a6a0fa412a8257012e023c32b85310f2e08241cb810307be0f6c2a880d900a6017c16c8333070e21741bc879281bb14bc29a83e904aa095c04b808f0cae17842bd85310f2e0e5c08185330f2a0f7c23f83550aa20c9c029825b01b9071e29785350a621e5c07ec20901430e5c05040db84ba14bc29a83e904aa095c04b808f0cae02642a485d50af614c43cb8209072e040c1ef83db01fa096c133805b00a60c1c06d87b90586120c14e87c3071216ca07ec52f0a6a0fa412a8257012e023c32b80990a9215ec298879704120e5c1ef80a100a6037616c805e8143040c06e40998a5e14d408185330f2a15a404c866d06ba077405940998a5e14d404c87390c3214cc3ca853104a209142d6809f0fbe1e341aa80a103a600dc0e584750925028612885ad048a14bc29985350f2a1494262849b039611b401b40998ad214bc29a85330f2a026433680a106aa02543c640a18a5e14d4299879503ae14c43cb848101f902660eb810306ba02ca04bc5310a5e14d43cb85330f2a01342b7866d020a0d740ee80990c5a0264298852f0a6a1e5c299879501421ce424080970fbd0266298852f0a6a1e5c299879501421ce4240861b0e1e15bc33681dd06ba01342928251048a029401b81cb0936131430c85490af6068c04c86c8834704141cb8550813314bc29985350f2a15bc33681dd06ba1494298879701421ce4240861b0e1e029401b8251048a072c24d84c50c32152431585a5040609340d1809701321fb43c6839309f2133c0f78606835f18242c840a184a202840e3824d04ba06ba050c52f0a6a186c38785330f2a15bc33681dd06ba041429887970a4a0944122847b035a018c1318651014a00dc0e5849b08ea131430c854901421b241cb855c8ca31f4c20087d884c714bc29a861b0e1e15bc33685330a6209441228263092611d40e58037014a11b217cc5330a5e0be2236c52f0a6614d43ca83e507b6))) (q (q (ReplayFast.packedGroup 6 0x162c00c80d90a86111c13a42f78a6614d42a68427026609740a588110f6a005c09381b105f21c6a103c86b07f21c7a0fbc3b5044a2b72078c6710da602fc3674035806a14c429783df07b629bc1c284e4806b00d4415406387ee21c202dc55d104500de39b805a806b018c01a80f1058200dc1fd87f6806b03c401a83f900c60b041fb8842806f0fe4078403581e2018c12e830905f20fa41ef82c105a6133c40e853107b60e0c01a837503ee218402d846f09a21d0201ac06304ba0c2417c83e907be0b04169881d006a0e6c01b82bb08e2200c0dd882c806b133c01a40f1899e207429983df07b60e0c42d837501e2097417b883506120364433846d040e1d3c01b849d0b190bde40e885b06ea0f7c26783db0706018c16088410a6214bc1f28865066a0c943c5878909a600d43b440f180c60b0407840d98a9a14cc29880d883ef216c15d883e80c71d0c090854d0a6a14cc12a8245084e1094099828300c605940b9874505b6206c01281250b16150c3088337153e15ba031c48307b61d0c0fb83e908ca110417b80630711119629a852f0e8a0b6c23288248e8b20743a184830a6a153429984250506206c41587e7004a09cc025837b1535120e241874384aa094412682450ffe0974535473f8372065a39ec77101761b121cdc53100b61dfc269839a8e7303840b280788e6f00cc21c80968e27141c2a546df8dde1b7c054866087130e24389473385960ac2394c2830e511cb627b85b08e530b8400f8a7315d117b602585ec8e4f04f408d448785b6121a182c5330a6211d424983230a9a207c18288148cd704cc33547178e2e2092230c54d0a6a14bc12a824502e605c417a846080e3038c038472582ce0074092472195e616da38fc2c1108d1c6e4088875037620f2389c7290a6a14bc389873080b3010402c47179056141c414471388861cb20a7c8290a0e09740a7463d81a618f2096c13d025908e608385bb0b7206042b58083047202da109c21302bd1c4627e82728e1f0a0c214470d897e128237fc2df05411be609f8655025e04740ef822d039515ee010857a8dcb0f0417b46c989f22bcc56b46c78846125a35dc1bd0335032e29e857501951ade0d6811c8d47083c0c58258881b103413e468d8376065a336c19108e519ae0ce811c8af7047424b8133097e049c250857b0b11195620486548ccf13dc1c785b0839f007c0e746598042049a312c33d037e189232bc3390c21195609f812c8ca32b24287408d8632023231cc2b704d91386542853c841b13ac270820d0a051786108850283c7078c26641cf85c217820e6c1cf047e07322f0c5e104e518be16f853914cd0c4e18984728c5b2ac418f462b885e2b620a0c141025917ae1bb85ea8c53176c18e4625804202c230ec1bf004204a2273c407051609f2272c4e707e61392307c4070c1d09c616f82708c37158c05845838b0608ea2f8c2db0be1184601282748c1f0a2c13f4609866609aa303c31d0bff0a0c2fec32304d517ee00f82e114ea0a822fcc26904da0a0c191827514fa0c72009c0130a81146e23b842f09d613a428d84ff04b117d630c8af309f117ce01182748be3141423445ef854a0cdc16d82808bdb0ddc13e827f05b60cdc2f5c2a5156216fa2aac2150a050166009807b000e14ec2aa80588bcf082c0af45e38bee18fa2f0c2a10bbb0a0c15b826887330e6429b45af803e16ba2eac2bd054116fe1bb83208b5f0b8413b455181a616ea183c30b060d037608280dc862b0d5c18a42fd8a520bf2081c1030aa1132629584c8898f14ac263450d8a4e1432287c5270a1d142e293850a80ff041c03f44c58a561312042c107010902060838080816f041405b40b3820a02ca05ac105016913e629484f889f714a427d45838bf2160a002c5af000916862d785a08acf16bc2b345778bda15da2cac6090b2916f630e85e68aeb17fc2ba45558c1e15520c4c62503110f4e2fd83d28b7717d41e945b98be60f4a2dbc5f107a516662f783d2847716e411d45458b6e08ea0c4c599031100162a280048a6f14dc0024083820e020a079c10101e50236087808c83a7041c0e943b98a5a2bda1b2c365077116ce2988ab68117043c04540f9821203e2239c53508e5140e29885028a4714bc29144cd8a66133207dc10901f5148629785208a3f14bc28f45018a62140217cc54d05f1163e30e858e8b6308ec1e98ad10b7516b62d8823a82f708ec2de85ba810f021c039400386720dd40bd8003054a169e558832082f70ce41ba8a9482eb05d4120817a8b2f18e42cb45a58596058a161c0250585164600f8a768a7b14f4002458d83d22a3a2bfc379064115f6370806b0c9d14ee29d80048af717fc30845798bfe18a22b7c56f1051111e42a844710e907de1268245090607da2b7c81f0672206a223c33910c500de223843d0a6200dc22384d30ea1158654082a48abf0ddc54b455d812e154e21a80328a9f012c1bd82a4890f0094243454d8a9a102412a824504a2093424187fe8a9b100c2028409104a20ac4148507029d152e26d8aa5064115262f685dd06410e261c485350a5e1d8c22287668a4b09dc27ec0050b7e189429b43998c4a0e620a7c82904aa0914128824d0ffe053c40044af8c4a17f224fc2db0549121e550812888df20140dd883288db201c43381bb1069111e29880370e76) (ReplayFast.packedGroup 6 0x1b040c3830d02f616c431184f50991053e084810b0d0a0ed4294810f0c8e03fc1f5825308e61104287863b0c7e1904566817b099205f427a86990bee115c18186bc816b14a4085810f0c8e00dc08480ff07d6126c26386170c4618dc0bd817f02fa061c34986990d8219b422a84410a16017a03ec4ed072601f427280370216043c32380390f6600bc01686b908461a4201cc10f021a02d42118038816b043c086803a815300fc01687b280fb13b41f383dd049e090c03e85230a3e1334217847709d101f6084810b0d0a0e4c25486a1014a1f5201bc3dd0216090c26780370a3e053c25484a700fa02d41c980a901761afc35080ab0fa902a608486e30e0a02a43ea40b582120f8412584cf0a021bc43b8876b0e7602ac3ed84ef09961f7203ec4cf07ba090c28f849b0a420f841258501021203fc086836d06f20dcc0f581ed01b214a403e80bd075e1b7c37783530b7216f41a0407d8a52042408780ff021619e4322869d0d5a02940e8821f06a60d043ed85e90bca13cc2b885ad0b3201f405a41eb8212042c26a414f806e0f8412584cf0a020424085814f03d6135606280bf09aa1a2a0f5c4cf07ba090c28f849b0a42043c08584b503d60ebc05e8645061a0c0c35884530d5107ae0f581ec89a3043c0848649030e1bca25ac10902161bd405e86b281b3042408580d8875f043c0848649061a0c0c37984530dd507b6084810b021a197405e866083d70dcc1b681c181fe08e20a7c4cf07ba090c01b851f093614841f0824b0a020424085814f03de07ac0f684d103821b0c05d870883830e4c24d810f01fe042c29581dd06ba131c30b861f0c461604069817b09ae08e427880bb07660ebc07386470d7a1afc0e0817d08be12d434a44f18882043c084864d086e05f438384550db1135e220810f0212134c05d864d086e0c0c38384530e01134e220810f0216191c21b83030d82114c35e44d187c2092c26785010212042c23e86c509e2208223ec0bb072e1c2a1c9c1090216043433280bb0cbd08e629581dd06ba2b3a0a7c441021e042407f810b021a1bc432987710d5e19a43b78529072e07741ae84c70c3e188406984370eda114c3b083b3060617da01bc3e10496133c280810f0212042c1f5810d00be149c0a784d10de2194c3b886af0cd20ed41cb84d308fa05fc0c3818302fa0e4c3b68715006e19b420f842108ae1dbc3ad876106ba00bc185806b047111f608586af07c2092c26785010ee20e5c10481090de20ed4112810d0cd2043c329852701fe135c0bd86230a361db423e876f083a1d6c185835b0b6111f61f0824b099e14043b8810d0cd20d7423e84c88a3703fc0bd860d021e10dc32944d782121bc41da810d0cd2043c329852701fe07640ee87150ede107c3b6830d08460bfc3ad860b06b617da269c3e10496133c28081090216017c0a784d10d5e1dc410486f1076a089408786530a4e0fac129844108e61db42228187061a00dc0868669021e194c08486f101fe094c121817302ee019c269873b02561c5401681d90107020c0c0854489a702940e8858301e5053e084810b09ae134c0a744d18212042c26880d981b21bda138c2df04d609b414182b70a7209c20bcc23308ba05e42098522820b0edc1a34101820a040419d80ac89c3147c17c8522865f011c002432986520cbc02d440d95aa093420644c5804a001224ec04b0bd50d16146827e854b174c152420d88660832113c227023e0d1408e448988620ad2241c33d151d11c619d81b9151d11be087810905de01d2236c81707f22082232c4cb092911862b585b4889f082427c444789c2066a0efc1e503be04ba0b0c29304f905760ae824902c110f600f82e10a4910de0c3830d05fd0d3e0ee835d016a1724041434b869e0f5c1a5441780d20884079415783ba13120aac15502ae00d21f6c2ef05610fa62098aba87cb0cec18e4033825e08b40ef8032873b0e7428043df89ca13ac23b8502849b0edc12643db8e4213e21e8c13d041d0f16207816f02610f0e1cf805a841f046c107811c87370f042904389867217aa126c36104990e0e17182a4868b0784105433587860f14234420b831a082c01a4309821e043409e8038860b02c413b85670b8d0c062058513096d0be6217840315b10bde1e683cf07a2134c10e86c88583075c24084c4855708542804289889e11ca12ec4730a02105c217825995b2140a12ac48904220fd42178500838711e455541438286070c097403380661a8a128c0330a3509360198300848b00cc144405b80660fb201ac2590067120c41183fb006a00cc1f985350a5e153402d846308c209743f841f3803e09ca02dc1f300b5081e1b482db056907ce41180330e2e11d453d414f8e7a1c2a06cc0bd0d6900ce0198822806f1cbc39884d10e5500ce0198036812f2bb40ad40638c7a0bfa01bc0d90a9a0fd2019c54d07ea018c019803709a2154a01bc09700c600cc21e80350a6a14c4126824503e61dd42218765055210dc3af403387ee1534299852f040e12dc2208063006a15342978255049a1c5c0198097006e10ec0a783f502b60aac3914207840e0fe42ae806307ca0f6c283884505820d12103c305104d036601a84311049018e4358063040e2154435854d0a6a14cc12a8251049a0914212828307f20fec42387fb05320bdc3da8863107a)) (q (ReplayFast.packedGroup 6 0x25c0ab84b10966185c356869d00ca02ac20b406b805201f41d580bd03da0f74085824b07c2094c121806b0a46148424d8083096a0d74059838f0d6a140c26f847b012e055c25881790966185c35680670d3a019405580f2816701f40f6810f021602f4322830d07560702041c3dd0486148c087810b017a191418681870a5a0eac0f680ff04960f841a081db0d3a1ab405281d10fb60d4c26585030fba199c06c406b821e042c05e8645061a14b41d581ed01fe110422c845d08be1aa40358097010612d41a081db0d3a1ab4052835304ad020e1ae8082812f042c12583e1071e0e2c35a86ab031e140a041c10f0216191418681870a5a03fc015c5f70c160bfa014c10f021601f405e8645018607b401b8109046e089407480e50442087c02f86970d3a086c1a086b1096a0c341a78029005a00ac2a0868f0b1604ac091836d101e144c0e4407d8212042c03e86f101661db404182250442017c10d872a8107042c03e86af02121bc41f5825301661db423980b50e7a08241cb8441021a19a4041876f06ba077404b810f0ca600dc07f80d700be0ed4287863f0c8217dc0bd830302fa1d8422b872a81af0fac1298473021e194c08486f101fe086c229872b0ec205f41d983030b6103562fa84c8816b092c1f0850105f2140a059c10d00fa19a4041876f06ba077404b810b0d5e043c32981090de203fc12583e104a6061c18680dd0e7a140428180b50166080410280d50e6a1c74302802d157e1c5205ac1090de2042c11280b500bd02ce076830d030e16c411d80d704c615640e980e3016503b60c380ec81bb061c1ae81dd04120374076c0ed01ce08ec2ac80b281bb08241cb830d030e0d740ee85b101ca0372041c09700fa0434334810b0d5e043c32981090de200dc1f3824f01fe092c1f081e7010607640e881d50e2a1cec39a841f06821db402f830d076a060c28184cd08461cf424d875b072e0d6c0fb4183821a19a408586af02121bc407f847b091e12343b4873d072a0d5c1ed409780fa042437880370216092c1f583e104a614b429385290f421db402f873d09be11cc2288258810701f40f581e701060434334810b0d5e043c32981090de200dc07f824b07c2094c11d8ad70b6a098c2ac80bb15e6163c3ad81830e2a00b418a8769012e140c39e841d072e0bf409d876d02220c3421d80850e3a01340b1418380fa07ac0f38083030507ae08486f10216089410f805f06821cea0f3c10b00fa1abc08486f104960f8410082090e6a079c39e4183821a19a4087865301fe08ec05d84230eb502ee2ac835b02fd025e23d848b0e7a0e5c27c4083821e194c0c181870e2a107c3b6407d806e043c08480ff02160e4c03e80bb03fa193404183c9079e0f341ab835306b60d7438187050df61c2404b81db00be07ac0fd817b0306061c36684210e0d07ee08481d908461b320f5c3e7049e042432086350a1a126c266847b091607ea0edc3e707ba093c121814f894e034e27084cc812f04240858217043a1b8c1a0805e8107042403e80bb021e19340fe839301fe042c04b86cd005a060c0ec80d300be020c383852d061a053c10b86e306821c2430281d9030600b4084810b0496094c026805101e202dc0b1856d022206bc0ed414f83b2053a041c10f0212193407f83eb04a611cc229821b0e0201dc36c830306fa08643cd808281a70e4c0ec810f021202ec32681fd01fe149c10e814e812f042403e80bb021e19341c9803701fe042c12583e1012e07ac11a81d103ba075437187090dba107c383830d0682017c069849b09561c141d6850d0c7e17dc23e81e7891a140a069c109021602ec1a0805f021e193418681fd07ce03fc0f381e308fa1c2c272847b10e613e4318863301a617dc284843686830f9c1ee8243095213840f141eb80fa02ec0848037021607ac10c8217043a1b64371805f0256086c38383410e160db41d781c9849e090c0e443af8a260dce21a886886db094c12181728683092c1f08501051302d4281421b87d6094c22a847283d701f405d8097021e0424326803701fe042c12583eb07c2094c0f5817d030e1b64383828908e61084220845708aa1bec380805f07be0c2c1d885010a1e11f42f141eb80fa02ec04b810f021219340fe839301fe16d42b5817f0df607ac211870883f713e438541eb80fa02ec0848393021e193407f809703fa16d42b5817f0df61084383817b0c6a188c12583e103d6140c23d84c883d701f40fe80bb006e0424085824b04a611f438582fd09f2120421d86dd157e03c20bfc02f016d025e084852d0a561c1c20f870880fb042c12583e1021a01f43628503012e05a6246848b0145053e016818308c202da04bc10b00fa1b141c986c303ba0d7408586c30a560f8412585010a0611dc23d81090d0a086c087864701fe0fac12982f9099211cc31186c1030e05ec0fd81f90d261a6c05a84eb07de025a05ac3dd0486137c07584e080fb042408586850436043c323839307d613b40ff807d0d8607741ae80b509ca053c0bf817d030e1a4c34c86c108aa19b20a7c4ed09ca0d740ee85290216043c32381090d0a0f7407f824302f616b4311860d0b2e131c24d85230882134c55386c108a6115435e869900d605a205ac10b021200dc1ee824310d202d428f805f0212042c34283b50a52043c32380ff029e) (ReplayFast.packedGroup 6 0x7fc27c86330bee0d5c1a9835d0d021a0c344848f03b619d402f81d505ed00e623d802f021601f401480c5021e042405f864300561a1c186852d021a196c07f8039091a1244344868103ba0d741c5843e80730f841258501005e042c03e8029018a043c08480bf0c8600ac34381870a5a043432d803701fe0fac12982430cea07e40ea803900be0f7c10e8433047605ec13186410a1e1114339817700ce074c02682d702be19f402a80f080730f84125850108ee137c1fa402f80fa00a4062810b021202fc1ee8243074a0ea41b8836f0d06017c035810b00fa00a405f80c502120e9c33f83a900be092c1f0845b005e07fc0fc868b0cea0954281402f805201f406280bf0212042c1d4805f074e19fc22f867304321104086865b074a1a0c0ed868903ba043c321802b0d0e0c340c380ff154d00ae03e8029017e0314084810b07d6094c239802b07520e9c02f84530cfd00ae03e8029018a02fc01c802b0212042c1f5825308e602d434581ff071e14a40878643021a196c01b83e7049e03fc2fb83d30c6615c427c847b00ca19ec01780690d12107c266803f0f66144c272406982120434085865b03ba02da032c0390212042c0878643021a196c20e84210d1219bc0ee802d016d00e6084810d0216196c1ad835d0cf61074344402b8052042403e80c5017e042c1f5825308e602d434581ff0a5211040878643021a196c01b80ff07960c0c185867f0cf600e422b841d00be19cc344821d02fa0774328402980fa00dc087810901fe042c12583eb07c2094c0f680290cf2192403b802b096a077403283cb061a0c0c18586f30dd61b9c239803908ae0974220805f0dae0364111817d04121942032c07d03da00ac25a835d03ba01dc084810b005219e41c8810f0c9203fc032805f07520f4c2b8806902fe020c373802d08421b2a034c07d03da00ac25a835d01fe042408580290cf20e4403b806500be0ea42fb860b0c42077408786490de613241fb83b880cb01f40f6802b096a042408580290cf20e441ee80ff048601940348523093608e2034c07700fa07b401584b506ba042408580290cf20e4407f806507a615c407785f70c4207740878649012e1bac047821b016a1b5c26480d902fa01b423f817f01021bb403486e6811f0424014844100ee01f40f6802b096a0d740858679072203fc03285f70c16023a04bc44100ee01f40f6802b096a0d74084810b005219e41c880ff00ca17dc3058039011f1bcc26882fe810715c405b406b8a46148425884ad10ae10cc1fa40658052042403e83a70dd600e41d286ef03da00ac25a835d03ba043c32483dd04960fac1f0824300ca148c290849b095a131c31080bb0dce09e4372843301d6140c274406580520424379807d03da00ac25a835d03ba042c33c8391021e192401b8441080602d421b80d90c16180c10480a715e6035417e847f090210e421d86ed0db61ba403280f080730fac129845308e500ae03b8109005201f4085803900d600ac1d283a90dde076c02f4077821200a401b810b04960f8429385290f42017c14486f680d70424014810b00fa07b41ab835306b61bb437786e703b6017c034841d09a204243798039021e1924129824308461b2c01681d9010a156c131858f0c1604e417f8121088211140b986d680d304240878649021619e41f583e1009a014c04786e8807304240878649061a0c2c379841d0dcd00ae03e8109021600a433c8391021e19240f680ff0bee16dc1e986330b262aa42b8802b0de6107c20e86cb0dce07640bf402b80fa042408580290cf20e44087864903da00dc1f3824f04960fac1f0846b030e00ac23d8503099a036420282fd087210ec37480f100721bb403286db03aa068c0bf804d011e1b9a032c109021619e41048065009a0282032c24b07d60f84129816305b204641338428807304240878649021619e41258253090a040c36d804d02c6044408c86cb005a076409d402b8212042c33c824b07c2043422786f702d2140a014c07d0216092c1f0810d0052140c0158169096900ae085807d017a01941d581090056017c29383e1049600a4281847b0a020f7c21981ed03ba0d741f784bf021e042c32286b1061a03fc1f583e1084a132431085f7071a0e2c3538a710d5500a6087810b00fa02f432280650d620c340c381090056017c2938029075607b401b80ff01b213941c78869007212d40ee835d0b6217dc27b8621099100e6087810b0c8a00e43d9802f005a1a94211868e80c7018c28740658212042c015805f0a4e00a4087807d017a19141d581ed006e0fac129810d08e6110405a850f01b2139431d863f0c820e3c4348acd00ca12d420f841d01521a3a032c10f0216191407f81dd06ba13242fb84f7060605ec354817d08ae1a5a015c029021e042c03e80bd0c8a0eac01b83e7049e042407f83eb04a600ac358847304361144229844d016a1a5c3548077012e03640be806906061f243e785290a260be43e684cd0f9612d426084c30e5900ae085807d017a07b401b83e707ba093c1218065005612d41a0869d014a1f8c28980d280571104087810b017a191418681870a5a0eac0f680ff06ba00ac085838f016a1ad2032c07d017a042c03586970052043c32283ab03da0f7412583e10486148c2908083093612d41ae80b3071e1ad428184df08f6)))) (q (q (q (ReplayFast.packedGroup 6 0xcf4049831c8017086400a800b07f2086c0f5897e8017086400a800a812706e4104400b87f2282c100804b0016024c44d420182220fe410081e70015086610c821d87f226e210dc3f914c6024c462800b8376002c00b85410b16167c10381268433005420a86f8842f0e14014413f827e04720d5c04b008e244200ac015025b0fe44fe4015802a002c096410186ee18b4080412d88020fe444d83f90126265200ac3fd080207d420881df002a0fd423a807787f2282200ac41107f200540fd843107e628244ca81ab035a2a8c2658076802b104400a80270259005620883f9002a226a096c3f9025a27ca0ffc0210372111a096c04b07f2226c1fc81ff0042265409689b8802b0fe40f5801513e607fe1bb800503fd08061fc89590126222a0ffcae70ba617ba0fac3f912d1077e1fc892e817f090c1f0824b03ea02fa0eac0470036038c100853c817b09f405e828083570fcc0ef81d5099606ac0ff849281a30de40f780470036038c068853c83ff14041ce81fe83ab0fcc1f78217099609e40ea84b6842f132c016842b03260c4a104c5d70bbe16142d08659040f19ac346420587e206b42bd42018aca02c20ffc3a3055d04b6184812c83fb11d40ef41fb88662aea0efc4cb092d02f623782ef017a0fb20c5c3f508ee26d209ec4cb096d04ae1bd82a28127052c08e8093025504be265811f092e01de03b8494825b0f44096813d0e4e04bc08e818b045a077c01a40338caa04fc08e8033023504e6219813881e710c407941f78e1a125a0f6c01d065d079e0f3897e83d7012c4f9417d82fa066a0f3c04b12d104ee1bb85df0ba616fc19b828105b629fa030c30f00c104e609c838106fe04ea068c57501a1078e3a4861282730ad409c82b283bb0d0c148827e83b706e43aa41d983de27ba0eac4bb04620e6a0e9c15100b10406025810082d3012c1708169054907461708590839f0b6c03c41c982e6066a0e1c33b0b7d070605880c50335068e01184fd0285063e53982a0830f174c37f4183808600120bfc14314fa0f920bec0d10aee167a0bdc1b1078905e619f81bd016505de00f80470a8103a60dc80e882e7186c2cd40e9816215942b185c30bae03a20b4c01f065d058e2e385df01d105860dd82c281830cec549814281230ce413a40898bae2a3c2b180c1016101860448161012201820b0c089062200ea0abc02302ad02ee1bb804b0175056e19d802304ed055e19d8a9907c9051601185db07c903be1bb80ef0bbe0c6a0a1c33b0be504ee069805b05ce0ac209cc2eb01a504ae149803c82470cec0118a9482332a3418e40d3858e034a081c2330a4104061bb82a281ff051401e40f385da0ad420682b081e3068439f40ef80960012076c1a10d1903a613b820706410396149827e81bb0ddc0258a8281b3066c26d81b10a0a12f206bc33b01ab07bc1bc8a8e81a70b3402d40bf870e00a205ec24d056902ee2ed831e816f01240e7406b86ae01aa034c52d00d102d6024843c8167008c18240ab80960e22054c0490bf50296014825081430d6c183406d861e01b204cc0230201025e21781c2805b1014016408f880a050a042c4790601020e01281248103101c0b0407d87460aaa03bc21507421402036c31104d101ae05b8327159615a2034c30d0aa20ee2033c04b06ee2b9a032ca8b024d018e19d849c80bf104c1fa405589ba0fd2026c40b013100e617a8488806f141c251402980521f92017c14b023500b626584248057169c1514029821e0424085803700fa00a406280bf0c8600ac3438187061a00bc01684410072017c10e8062807300b4220802f021601f401480c5021e042405f864300561a1c186852d01fe092c1f08065080610dc30585f7071e0e2c34586810a02140c26f818e805b0f74121803907de00b402680eb0a450136016847b00720fbc017810b00fa00a4062810f021202fc321802b0d0e0c340c3852d021a196c01b80ff04960f8402f83df043a1404345838f03fe13e431986350812101c2fb817b101e214c1a9835b03b20744161402d807200bc085807d005203140878109017e190c0158687061a061c296810d0cb600dc1f3824f04960f84281802d0d16017c1c781ff043a01341ae8405099a1a2201cc02f021601f401480c5021e042405f864300561a1c18681870a5a043432d803707ce093c12583eb07c200e4281868b071e07fc016805f09ca0874434886d0872110c33e867f009a0d5c1a9835b06ba1a04341867b0d12099c26684a505a60aa41fa404d82120434085865b07ce03fc2cc85b10c6e07440ee850d0cee1a2424d81e2805b042c03e8029018a042405f80550cea0f8412585030d1607fc1c7802f021e190c0158687061a061c296810d0cb600dc1ee80ff07d6094c12185230a42019423c84e90b6e16ec2198af3030213ec21c843b0cfa03c416b815b009a0464042802d0cdd0156014810900fa031405f810b07c2092c281868b03fe0e3c017810f0c8600ac343830d030e14b4086865b07ba03fc12181d500aa148c24d80650b7216c45668217058219dc1a0868880cb042c084810d0cb60d4c1ae868303b61a2202ac07d00520314084810b017e0f8412585030d1600ac343803709ca0dca01cc02f021601f401480c5021e042405f864300561a1c18681870a5a043432d803701fe11ec01c868b071e) (ReplayFast.packedGroup 6 0x6ce00e861d01c62ab20b6c021037204a42e280b082ab0ce42cd859f14da1d2410b4029877a09a41878028827325fc1fd8956821f0fe44d8410d88022762049c4330125042e136826b056e1ca2014c02902d9042601481b681ff00a40d940f380520952069c0290271032e01480d2819300a407940bf80520ca2050c02902a901ee014822680b700a412240538052016a01ac029006900ae1ba802a80a3189439c861c809f025407f403b80920b8400f84fd03e500a605f8029019603243f482050faa008c236810b021e077415f804f086600ec3f5800502c500a606581dd00521f54236810b021e0afc027803b021201440f580230a4a0b6c03a405181922062014c0cb07ce0f74064834d03ba11b4085810f057e013c0e4805100521f5400d803b1092088441740298faa038c00d846d0216043c15f803b067e00a41cc81d5036a0424087864b021a198c12582530142057c36840518faa0724071846d0216043c0ee82bf009e032c1f383dd01920d3401d810910a21f0401481eb03aa192c029807b00a21bf43d886d103ae0c240f341c98faa11b4085810f03ba0afc02784330196032401d87c50f9a008c19f800502c61f1a027c04f0fc90326125824303920f741f08385080e0f741f380cb069211b41458269054e09ea027c0430f7500ee236821308da013c064800d000e00ec3d340c9809e11b43db800900761e8a027c7bb0192032c00387ab0f521f541f383dd049e090c0e583490f620cf40de804e819710140fc40c988da043c086829903a1013e087810b0d3e013c32740298faa006c29e857501c6032401480ca84470cec573421b867a2b9a065c01b01c6032a10bc6070121084e087810b057e0772105c0450ba9079e0f3880a840b1f4419f87ee84070b8c11941f983f202fa0ffc2df031d07e60fd81dc817f0f7405f403b821e043414c803a83eb102c25c844d084907ae19d833f10bd079e0dc883883bf06e419d8165090d07761ee824b07c2090c0f8821683af092c12985a483a3052c01f402986d207a401441c983e200a20e2c7490ba217bc19041b786560cc402d41b3823a082c08f41a5831a084a0cac33d0639062e2fe83e48313047c08d819d0266119a0b0c33902c1060655a80b082ff0fec4dc4173891e10aa0b6c26b04d20d7c1e1415393ba059c4db410782ce273a020c0411199039e02481d080d3041c03440e5882605b2067c41103b9031e20380e4818b063410a815e80ef0ff403b40c38802087a044c023067606e40628089018e030c0e440c58372008c19d853d15ce03140ff40bd88120802053c14b0239024e17780bc8067086c019400f801e077a041c5c30b8e2a142a3868d032a213a019c02514da161413982230105003e007803307f225d2007c09306760ff40078033019e10040a981810b3e184c0de86bb0942065c0eb81f9034a2b1c30c84c906b20d540bf400f81260ff4019800f019e0fe405380e70866079a073c3e90311033e04980330802054c2c5859f03462552049c0e70067003c019843304a20fe40f580a6806700cc007840107f20ff406781530b16167c0c5809302e62682053c0cf00460cec053862882e7003c4e8847715b206b408e814b0832125c191817f050a226a049c09302e6270c0d1899a831706bc0074173881208e40c540c58aca0314058407f804601fa049c023067606f41108089018e030c0b986ba8113008c19d8089064100ce007823108020fe41fe81af01260c8c01981b3144e289419e8ad9133e26f40df8204836726f40dc81b2812708c4007840107f20ff45118093006704842048ad90065024e04989bc836727ac23b83f50366263c19e8204812706cc049898e836727b40d7c4051575046619c8119063a175c2ef85850b42065434641a38372065c0cd8195833a065408e81330b39046619c8119109d05b60e2816d026100ce4df89a9109a00ca0c4c0eb12bd03f618b80fc830306044b0418386ea0b7c091400f801e07d20c0c23912b5054e2a187490286097c1f24137885603f60c9847281cf08c41fc897a819f0994130817e814f097c0d1400f801e0fe4506407f8096176c0e1400f87f2273403f800f0802029c09f892281330ce4389407f87fa0964007c401014e048412881ef06f20cec19085df0b4206642eb85630132008c00785d90c4e15cc06a81b7036608dc2a584d90a4e080c1fe807e819b11d423240a784a2095c0ef81ef06f208dc19d802308e20c8406a85d70bb2177c0d981b70ae6189c2d0800f033210042b18099067611ec1bc854b09b2149c101807f834a168c2d485ab158e18dc0c081af0b2a029c56b80fd019e033402380e70a220fe409180c102a60b742248443050a01fc09b8188801f003c0c1425784ae0ff412cc3f9129d095e1fe825103de0de423883f9138109562048032827f06b409f4251846209361fc89e8847711d426584928473102437c405f88ea017a11bc1bd090508d62c5872484670ddc53f4231801608b61fc89cc844b29a418e422382661c3a005c00b0259088619e81bd0a7a2b9c2b28a850162031435d400b8802002c10fc3f91329086e235844a8017101c005420981c6059c36a401583761d52005c00b002a077c10481b907f2086419e83fd141225a406a8201141908661fc8a0a841300541fc86f9137108062198ad88127)) (q (ReplayFast.packedGroup 6 0x266a044c98b00530324014809f011210044ec832b03d5027e219809f05620ad41c080ca813f0bcc10880cb03a100a601480c9011210cc02d809f0022276204fc433004a08bc2a0858b0b3e23d40d780cf05f20052044c4330052054404f8025011206e419d81630a8e044e2d086590226065a04fc0c90866027c1444151819210cc04f81ca819303241fd88dc819300a40648433035e09bc090815d13fa272c501892d039a0d2c0a881bb067e1c62064c029001a010c0128433098a03240d7815281d3009407442018a861d2410040e98676038c074420587f627f2100c2c1046106ce1ff8a0082a70fec50540f787f6276a069c32302b1033e4e58a0301da280200ac9cb140600544ff40c98672058a049c33915cd00a61048029019e00240088433080e2b64049805b01920ffc45940c981a60a3c20383e301920aa406340cf8412091c049802901a6032407b843300b6033c20088f1008e0932067c0c7019e003c19b88f113c209e44934029848e08240a9800d00120814014887682a708241238093047e03240a9820107fe06ca126c89313ba08d447841b3913e23ec11a8a0e82a703dc1048247012610cc0a9801d15b201b447d83fd11e1054e04082db00da031c2198ad9012608fc29e853f0a82162c06481fb024209340a989e111e206cc493424d866e096447d8a13141e1d540df8932848f101c104423f8086011c464409f85961ccc1598381013d016e16587330566016c134422387fe22fa104c3fb13d1079620083fb147503de07b840703c907d61fd891483cb0fec52c4175849a275207bc43303ea2b640f28093086607ec56c822301a60f5c07b823f048e04840e68441024205d4501892d03760822111c9cb0446091e1ff89168447011c111858b002a280a111c01d044508fe1ff8a30846b04d4009823484770fec51742238a82004c008800d10f200a447442058022003446b41f588662b640fa80c907fe29920fac43315b207961ff8a5a83c30114465405788ea015a0cac04905c2007c0c740578996015a0c7c3330c1209b414182b7031d061e2ee80c082d70dd42b0414182d605020b9c023044504fe04e833304ae091c11d4139898a061a019c4af006504c6141860882070a2c304400385be000a075c3ff040903361fd8984805b0ab4016813f0271015e20984b904aa040c098402d854a015c01682ad00ab06b419981fc805b255c153802d038e0a92016c91f12ba255c444813500ae25cc0dc8173054e101423a84cb01d600b4215823f03c2079412a84b903ea033402a852082e70a944ae897d05060a2c4bc833b0585015e02b82a502e625f44ae898312e6020c036897882e7255c02b82a502b20ccc15340579306015c157408381060b1a02bc2ad12ba222400b8973054a25744be8173026609242c585430e920b1c4bc80570646065448f4173854a25744be811d033a1a342cd8a6d058e25e41458057080e05ca163c119058317fc32b42bf8c5217fc1cc42af9112255c4ae8135002e25f44c182a512e609242c48a850d1a06844c08609050605841458978855b26041fb897e855704cc35b42a5854a25da154c363026d0a9e1ff8980854b0fe44bf42978a2e00d2148c3fb140d07e61db81f8851b06e414242898802249a142c0251542167213bc3fb1175098e012833d14da158c2c2827705b60142108c2e904c501f603e85010422047a0c6c18d0bcd09fe2038ad8806f184c01b40e78676039a13ec95504f70fec4b4415182a2236a13cc1bf03a909d609689d884cf11dc27f849484cb0ce42d741db82ce076c2c3801a811b0174046408b8632022a131c2f300a5043e10a8263021e268a131c00f042a2632038c33501ed006e023801b00e1071602583770389098607180da81fb10ac07e8424826f04dc212415382a623c2117c04711e903e611780f884bb232c46a81ef11c90966192831c8367011c0d94029851a00a2095c04b025504f623a813c80f706b403d4257899611d4249821103f9095625d83bf097100c6536801900621842129c3fb13e502be0b78078806316142b180af00621962128c3fb11ed093e1ff89ea820f041c477422987f627320b8c22902e207c2125c4e90776138a01fc29902b2029c0a5803e80ab137c02a409f84da09a41888108807f027c01f42498376049a009c0090025091e1d18500848b0f641f18346832710cc156414d87fe227a016c4cb07de00b421581930299090e1fb889e84731004449418b85160a4c449414382860a0c0c54225867a08943124029868a00a413e423186720c72113c9fd04430fdc50041bd80920e0a06dc1bd067a0602036c0c702b2036c040835f073e0ef40368052842f085c5048227044226e2113c9fd001e276c4978227066e0cec30789e8844f24bc11381b91399089e4fe8323063a175c2c28217141224bc32c813307fe265404d811c844303cc1ff8994842f085c4fe413d880a04f210bc00f0666276a080c323056e0402027c299009e05620b8c23d049205c20f9c2e103e5085630784e7051600a2109c11d007a027c13541d188660742102c3fb130d07e61b0805283d70a5c13541e7848e079a0a7c247047a053a0f3c2490422085408f814c83bb07bc45141d787fe246a0e8c37f0565072e20089c4839327144f181ef12c906de4ca83f9131906d6465815112d1) (ReplayFast.packedGroup 6 0x1c4cd8339057e010c4aa4037931626244cb8029133a033c09f899b0376264c19c8201006d033e4ca80cd87ee2662065c3331521031e17280470e2102ee31c82a2812b16842a3809480df02ec0374095840e092203bc04b0129019603b8064817f032c0db40b58a061392059c89300122632058c5d1025502560f7837b02f9024e0a988f6811324bc1fb893280fb04740d2811e80e3069c08e406f86f6153c0f785cf150a15e406c406d85b6153a033c475025d01461d1807c80670d8c0a7402780960782000c111000100760f185be802b09c41918156800b005c0944001840a0014000801504fa0024080806e800b000400880f68003001400a801d000209f4012804b098a171c2e980510a82167c0364001803a0014000801500e2019c0dc833b004e04d408a803300dd019e033891c80e3019c012807107f62482033c025025100760868005002a003c13e802500960ddc049801d012e2782002c27d002a00040028067042a279a033c00513ce002c4ec4005800a019c10a8129002e04e2002c00f000a00244ea8407031617b2000c0010475014616f86ff0bba09ca000c00107fe2742010c33d0b7e12742eb82db0ac61614028400180020054492833b004a0be44b18377009629e44e740018002003c00a8095016208540108009011225c2010c01504fa085401080dd056e09a41368295064602fc0778337144e145409e40b1801e03da04ac0b10129000600a8001124a02cc13185d7038609f2059c1cb042a271a058c215127502560078938810306f44eb407186760afa037c3fb113501b64ff82f9012e033a034c04311b1019e10a80090202225200ec04b098a174c00e83fb08022942002c04b03ca101c08b813b000a005c11c406593be0fdc4ed4001800209f2030c3fb10fd00f60c78a00807704c44fb403381a60a1a013c59d050a162c14f8548802b00a4129401387f60ffc50440018052004c0008015004e07d401988eb0372070c2eb85df0b0a044a019c37700960094019803b1202025c482403b804a29e419d88ea80670ddc025833914f2240417c8166804f005400081f5004a012c00285d306ee024c1fd801d12320be404b81d6803b0b7c119401b85be158200ac8f30003005400d82e1003a0004496819700da27fc04b8a028003007417080090022286449f88ab01c602cc519809700010076170802506ee01bc0738a9712620be404b83ff12a1006e00a80090022009400d8a291486230c14c8159128e182404a81b914c200f4078813300c9006e00a8009002209bc090801b13ae007421782f90806025c01380e3067606e41a581cd02da1b840b28070804f00944a5894d02aa03b200ec9f505ca076c1fd89488037285c454801b127a056404b80e3064608945164015808e009400285c70ba6094c0b48015003a02dc4ec401d93fe00ec05a835105c20094023853b0aae00142e985410c0201a200ac0970029006e5158a29127a0b9400d40138052009c200801300c20024019800900390186200804b00c2005c0028067042a101c09d890a80cf243c094890680c3100400e8033842a242c08b887a803b243c43e8101120d004e01480270802012c00e8033026a002411a80130b16018410a840701020924033828105b602c45258097149d02c600e804b000a174c11940818096286450d8377012e287410d893880c30074004840100c204a44f34033803a00a40138401010200cc10a80cd01b622bc49380c701c6065c0dc8337149602c417c8563149a166c07840db842a00741bb806f022e22c404b888304c222d2066c8a5022e286205dc337093900ce04080890176033401988b8819b00741bb806f020222f404b88c104c2221205dc01d14720ddc0378a3d1282025c07180db148102264538a1502022882040c081042a019c063889280cf007419b806713b1020600e804b000a174c03089e7040602ec1918159117a0be41114061809600142e98a3904060ffc51e82f9147d009e0de8027121208544864027837a00740238061004e04d411a80130b16020410a8a1f14a6092404b8a56810300740d58a17012e09245244061837a02240068061042a2792030c1bd115a28dc4738081018e01841de82fb05f20332044c047003a15042cf8089042a22dc50f8299128a18240788a54811322b451b8a17018e0cdc0448942837b003c1fc8a5e835722b411a8a44832f0b8c0ed40b3867e06fc0594179845a27120b3c90307ee23fa036c0e302f100ce1ff806d0532182452d400185c200040c282b70542172c50189ff080a00ca0adc0971141006e0b3801b155e056a09cc277020306140808158822f0a4c20385ec80df080c2e58585022e1c92034c167027206f4225806f05720aec1b88068802b06ac012853d150a0054217840315b2033a00ac0250a6e161400a416986ee05a20b1c2e50067059c019415387ee23ea094c0bb064609b415b80dc81d30af406e40cd87fe291a044c1b903a900a60148089132500a601480890199032e20080f6811302244aa827b0113032c04480e9005210cc012892303720cec0b185670a8e16840588129038203840b281cf024503a6074802911d9037e23c843301bd03a60658089005210cc07489228197054c065415d8866016a0a9c02902a308544c740cb801e00a44c640c9919a001c446409f812e))) (q (q (ReplayFast.packedGroup 6 0x10c08f811d008a15540c6836509ca0f040c940438242004c000800d007e0a0c2198031001206bc01183d7099a0e041ea8025033a06a42f08043048214740af83df041a046c0f4817104560fc4099842108c6011c2e185c7150a151c0928199020d011e012861104e60cdc16d83c6808b01f405c80a2807f10cc0188009035e008c1eb84cd070200bc134803f0b660e041ea8433008614741ef820d02e20fc407e82f108d1010e0f8803509d2051c08d819107e2109a01fc23d0352083c0f38033049613941f8851901f900c623b860908361ada016c9f707ee27ca00fc03f13d1004e0098111003e00b2009c0310026071c10a803107f6004c4e689fd113627a4304813f026a0a0c0b08a0a808318bc05488f88077001c022812905be25aa00ec9c911aa224400e8962805b08544f48a0d139a27f449781b9067603544b44023804609a413682950211009e0348027005900760038128800b26ac00e8005111d00c64ca801f803e00f41108039042a00f401883f713a227ac49981b9067603544b64031807a00ec1fb8a5d12a600c4463403982960a641094031867606e4018859b0bae068c54e8142803f007c02180cd132600343048283131e00dc01c83690081010e00f80cd133a04fc4c986090506010c4d689a50cae0ce42e1853f0afe00b2021c60905060dd44c780418182248a01fc3f713d500be0c2802f011a00fa01ec3330c121adc04e81ad0846014424c403b87ee28d2019c00901fd00ae1df803280130524038400380060022006c8ed001a00aa00fc103019d00364c980091312033c006801f0052264200fc0bf019e04fc4c880cf003e00dc01e80411336010c0e380c880470b141648011821207ac0294009801223b4004821f0012263402780091326002400880230076011c491403b80122642008c03b0021011e05b827c8077008c004803d006d004600480c9001200ec008899300460b84024801f001214ec2e6829d02d6036a008c0230076012400f80090a76173402388cf002226c2023c023003e00ec024853714da0024132809f006d00ee00489910012010400489930046002400f80370862010c4ca899b00be033200dc2e10abd0046170820a801302fc0278008801b065405f40098452006c00480610036008c00680090022225c059819502990036004800d002202cc43b83ff0196227a00dc2510046011c026827d0802007c19785d3003600ec0258169140900ee4f889fb01a224aa00dc253003600ec0b489fe8037007c02b801b050618244ec404d8046011c13e83ff13ee05a45004047817e008c023804d01d60ccc548826d056e06d402c88ca809b007c19785c7002618241998283152209b415b8057009a236c0e989fc809b007c048805b0862013450581d311c5016e50381d311bd015e00f80c6808f221c02d814d11321824141847b003e05dc2cf832f0b8e096c0488057033e220400f80470a7a15940718173028a0cec1b5806b0159016e443801f018e0a0c304814c80af06640ee815b1139012e170854e8037012c1bb801a807b10c402d403b881e18aa011c0230057043c4c740238412085405f401d911e001c4684003800602fa00cc00701d1000e10a801d0032264c001840f0c5606ca00cc019003b000c011840f0c560074127898e803b000c1e281b100f205bc207862b085e025c0098991133625544918377003a17c4091402381ca008c10483fb0026085c50389f3011e0b7c50580ab12d1008e00180e5017a004a00ec339003a128a001c0230006043402b4023842a000c4e58003005609f402b8023078a06c450289f103de00ec0cd402393ce27fc4f8892d00960b7c01183ff0079015e0018992807701dc2cf80e10ba201b4057402b800601e400cc20501cd000e05f82150132003c00189d5001e275c4e289e304fa249c19d818301aa05ec4ee40038132000c1e281b1003227944e389ef06ea259c02581d900ee066c070859f015e174424f40198006035c04c827d00562724027889100120064094402b84fa0f140d8802b06f203540f7833b0336167c2e88749063e0c8c13682b7025624aa015c3c5036205bc4fd8377126e0cec03f80dd151e003400480e103ba021c12e400381ae0264076800313ca271c1ba8967009607bc01581a1125227ac11b833313da09b402b82b7016100ae0cc874b0b3e0c8c2e880ba800703b406b809904fa000c4e489cf03062492001c3790076012c01589310006104c03783ff08ea24ca01dc92b01820ffc01d40ed93de02644fd8a1105be25bc0258015126d035e4c780d704f90266076822901da0824076807901de026407880ec81330a441fd89690132282a078c3ff07f6085c0478a0881df0fec50640ed81ca01e60b7840f078a0bd42188079066a03e2034c04b00d1015e2cf8a87033627ac0d8805681cf00dc4d340e5806e263a047c0e501ce023c12b803481af00dc4ce898b078a06c406b8922800724ac49a8937000624c2073c40902810376011833b0301036e4d789b30416234a037c2df00dd03662028428808b0114003856081330de40f7809881a70a6c09b4037817e00dc4cb40b786ee039a015c33b06ea061c01540638b8e174c05b4037932600dc4c8892305be018c4aa401586760052021c339057d00de01b80cf06662a444668993009e02f4446813f0032) (ReplayFast.packedGroup 5 0x1c0d68067014e1adc099800113c2224c0dd8017024e162454281c9033500260008274800f0024003822c8013001c00089c4800f001c096800700022762003c0070016001c0048001001a00444f0892700422592008c4110002249c4b281c50372162c32c82ab00c900360048001001a000447889dd124e065c4b2400d85f20192004c00700020024219827f00c900260008080800f0014000800702ea1adc09981ad08ee00040128275001a27840dd811906720254191861503ed001e35b8147029606b423b8009080a07f42658007065a021428984b900f60414052400d8432046412f8160800f10140fe84cb065a099c01a8517027a0914069400580ca00060038005002600040a84007800a004c0188215003d00160038013000a00c44094005800a001e0098001006e0be400080ce800b004c00380050062089c0098031004a022400481b9067606242fc80a100ba0b3c168801101ea01d40ef8072800b004c000800500620be401b40058026003413e8029000226644c9800502020d9a002c3f700090036017801301be004c04b8027004a00b401c8227001a25ac46f801d1139003616f8015125e090c1fb88e1003225b2003c02b0026001c012815d001a23bc4e489cb12c6006c4e9400d8026001c0ae802b0002003404b8055080a23bc01189ca8057004c000800d005600c623b83330c121adc0d686c68057004c000800d005600be113808314260fdc505402b8126089c0098097080a07ec011c023141e0fdc503402382c60b942e5802307ee25b411989f6804725a411989f2803b0ddc01d4007806200ac141802300260004006802f004a0074019803f03e60b8403185c10a8e16842e681a3123a07b41198899000e236a01fc9f1010627e2019c8f5010623f2018c01300020034017802b0062008c04b8055004e00940168033013609b2019c28304de0adc1b2810b03fe23e2018c405052a002408f811d008a063406284230662042428a8ad303f21392015c013000200341358331065609a43048023005e002409082d505ae0e1418b803100561334216842507de0fc427481e70a0500ae018801300020034134826b0662008c16b831705aa0e14304800901b2051c01581a9052e02d2015c013000200341348097080a03f4018826b0662008c16a83850c12047c2aa84e509520b5c18b80d9028e057c0158ac301f604cc017808b056e009c0198097004a085c1108089067606e414683f70afa01044894033804a007600e89ca8063004c000800d04d600c40f8824102be026c08f4031847a06a401940238242004c000800d007e008c1c083d5086600c4017800904de)) (q (ReplayFast.packedGroup 1 0x600180011372001c0058008800703cc00140078222000c003817e80170fdc4dd8031007900260018988800f000405f4005801200040bc8005001e) (ReplayFast.packedGroup 0 0x7000a000c10e8000800f030c000c007000600044db80051319)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17217 : (runProg 6 (evenMask 217) (s17217,get4 s17217 0) p17217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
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
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  intro h21 h50 h73 h74 h85 h116 h118
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u75 := (R u74 (R u73 (R u65 Z434 65) 73) 74)
  have u77 := (R u74 (R u73 (R u65 Z437 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z440 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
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
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s17217 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z6404 u21 21) u85 85),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1531 32),(R (R (R Z7670 u21 21) u85 85) u105 105),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u50 (R u49 Z2532 49) 50),Z3824⟩,⟨⟨Z377,(R (R (R Z6767 u21 21) u75 75) u85 85),Z377,Z377⟩,(R (R Z1817 u67 67) u97 97),Z2959,Z5066⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7124 u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2038 48),(R Z3208 u118 118),Z5287⟩,⟨⟨(R u32 Z1216 32),(R Z7465 u77 77),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2335,Z3460,Z5813⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z6474 u21 21) u85 85) u118 118),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 Z1580 32),(R (R Z7698 u89 89) u105 105),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u116 Z2673 116),Z3863⟩,⟨⟨(R u74 Z504 74),(R (R Z6827 u21 21) u85 85),(R u74 Z504 74),(R u74 Z504 74)⟩,(R (R Z1894 u33 33) u53 53),(R (R Z3023 u51 51) u57 57),Z5133⟩,⟨⟨Z936,(R (R (R Z7302 u75 75) u77 77) u118 118),Z936,Z936⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3261,Z5501⟩,⟨⟨Z1316,(R (R Z7517 u89 89) u118 118),Z1316,Z1316⟩,(R u112 Z2386 112),Z3561,Z5951⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6552 u118 118),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1645 96),Z7739,(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2787,Z3886⟩,⟨⟨Z632,Z6854,Z632,Z632⟩,Z1943,Z3055,Z5183⟩,⟨⟨(R u116 Z1022 116),(R Z7353 u75 75),(R u116 Z1022 116),(R u116 Z1022 116)⟩,Z2212,Z3325,Z5678⟩,⟨⟨Z1383,(R Z7624 u118 118),Z1383,Z1383⟩,(R u112 Z2435 112),Z3645,Z6094⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z6648 u105 105),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u50 Z1728 50),(R Z7800 u105 105),(R u50 Z1728 50),(R u50 Z1728 50)⟩,Z2834,Z4926⟩,⟨⟨Z724,(R (R Z6979 u21 21) u85 85),Z724,Z724⟩,Z1990,Z3152,Z5252⟩,⟨⟨(R (R Z1146 u85 85) u118 118),(R Z7421 u77 77),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,(R u112 Z2273 112),Z3399,Z5727⟩,⟨⟨(R u96 Z1444 96),(R (R Z7650 u21 21) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2480 112),Z3708,(R Z6288 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6440,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1535 32),(R (R (R Z7679 u21 21) u85 85) u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u116 (R u113 Z2605 113) 116),Z3830⟩,⟨⟨Z392,(R Z6785 u77 77),Z392,Z392⟩,Z1846,Z2979,Z5070⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z7129,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u48 Z2047 48),Z3228,Z5304⟩,⟨⟨Z1224,(R (R Z7489 u21 21) u85 85),Z1224,Z1224⟩,(R Z2345 u77 77),Z3503,Z5845⟩⟩,⟨⟨⟨Z146,(R (R Z6488 u21 21) u85 85),Z146,Z146⟩,⟨(R u96 Z1600 96),(R (R Z7705 u89 89) u105 105),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u116 (R Z2677 u114 114) 116),Z3870⟩,⟨⟨Z522,(R Z6831 u89 89),Z522,Z522⟩,Z1900,Z3032,Z5140⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R (R (R Z7334 u21 21) u75 75) u85 85),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,Z2176,(R u48 (R u32 Z3280 32) 48),Z5534⟩,⟨⟨(R u74 Z1350 74),Z7536,(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u48 Z2404 48),Z3568,(R Z5986 u89 89)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z6574 u105 105),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1649 96),Z7746,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2807,Z4773⟩,⟨⟨(R Z639 u9 9),(R (R Z6889 u21 21) u85 85),(R Z639 u9 9),(R Z639 u9 9)⟩,Z1955,(R Z3078 u52 52),Z5189⟩,⟨⟨(R u116 Z1030 116),(R (R Z7372 u75 75) u118 118),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R (R Z2238 u75 75) u105 105),Z3331,Z5694⟩,⟨⟨(R Z1408 u89 89),(R (R (R Z7635 u21 21) u85 85) u89 89),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u48 Z2457 48),Z3656,(R Z6150 u118 118)⟩⟩,⟨⟨⟨Z308,(R Z6686 u118 118),Z308,Z308⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2839,Z5007⟩,⟨⟨Z738,(R Z6994 u105 105),Z738,Z738⟩,Z2007,Z3156,Z5259⟩,⟨⟨(R Z1172 u21 21),(R (R (R (R Z7429 u21 21) u77 77) u85 85) u118 118),(R Z1172 u21 21),(R Z1172 u21 21)⟩,Z2295,Z3433,Z5733⟩,⟨⟨Z1466,(R (R (R Z7655 u21 21) u85 85) u118 118),Z1466,Z1466⟩,(R u112 Z2484 112),Z3724,(R Z6314 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z6448,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1558 96),(R (R Z7684 u21 21) u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u113 Z2615 113),Z3855⟩,⟨⟨(R u74 (R u73 Z486 73) 74),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u74 (R u73 Z486 73) 74),(R u74 (R u73 Z486 73) 74)⟩,Z1853,Z2991,Z5083⟩,⟨⟨Z883,(R Z7145 u105 105),Z883,Z883⟩,(R u112 Z2061 112),Z3236,Z5312⟩,⟨⟨(R u96 Z1242 96),(R (R Z7504 u21 21) u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2352 48),Z3512,Z5862⟩⟩,⟨⟨⟨Z161,(R Z6504 u89 89),Z161,Z161⟩,⟨(R u96 Z1605 96),(R (R Z7715 u89 89) u105 105),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u113 Z2719 113),Z3877⟩,⟨⟨(R Z538 u9 9),Z6844,(R Z538 u9 9),(R Z538 u9 9)⟩,(R (R Z1920 u69 69) u97 97),Z3042,Z5144⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R (R (R Z7339 u21 21) u75 75) u85 85),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,(R u74 Z2180 74),(R u112 (R u96 Z3306 96) 112),Z5541⟩,⟨⟨Z1360,(R (R Z7547 u105 105) u118 118),Z1360,Z1360⟩,(R u48 Z2409 48),Z3614,Z6022⟩⟩,⟨⟨⟨Z261,Z6594,Z261,Z261⟩,⟨(R u96 Z1654 96),(R Z7759 u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2818,Z4848⟩,⟨⟨(R Z644 u9 9),(R Z6954 u118 118),(R Z644 u9 9),(R Z644 u9 9)⟩,Z1968,Z3108,Z5216⟩,⟨⟨Z1114,(R Z7395 u75 75),Z1114,Z1114⟩,(R u48 Z2247 48),Z3339,Z5700⟩,⟨⟨(R u32 Z1419 32),(R (R (R Z7640 u21 21) u85 85) u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2467 48),Z3668,(R (R Z6234 u75 75) u77 77)⟩⟩,⟨⟨⟨Z326,Z6708,Z326,Z326⟩,(R (R Z1786 u33 33) u51 51),(R Z2866 u52 52),Z5058⟩,⟨⟨Z743,(R (R Z7108 u21 21) u85 85),Z743,Z743⟩,Z2017,Z3166,Z5263⟩,⟨⟨(R Z1195 u85 85),(R (R Z7435 u77 77) u89 89),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2310,Z3439,Z5745⟩,⟨⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z7660 u21 21) u85 85) u105 105),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,(R u113 Z2512 113),Z3759,(R (R Z6356 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R Z6458 u21 21) u85 85),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u32 Z1574 32),(R (R Z7690 u89 89) u105 105),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u116 Z2663 116),Z3859⟩,⟨⟨(R u74 (R u73 Z492 73) 74),(R (R (R Z6822 u21 21) u85 85) u105 105),(R u74 (R u73 Z492 73) 74),(R u74 (R u73 Z492 73) 74)⟩,(R u116 Z1860 116),(R Z2998 u114 114),Z5110⟩,⟨⟨Z920,(R Z7163 u118 118),Z920,Z920⟩,(R u112 Z2071 112),Z3251,Z5448⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7509 u21 21) u85 85),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u112 Z2375 112),Z3546,Z5872⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z6526 u89 89),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1636 32),(R Z7734 u105 105),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2748,Z3881⟩,⟨⟨(R Z616 u75 75),(R Z6849 u105 105),(R Z616 u75 75),(R Z616 u75 75)⟩,Z1929,Z3047,Z5152⟩,⟨⟨(R Z1014 u52 52),(R (R Z7343 u75 75) u89 89),(R Z1014 u52 52),(R Z1014 u52 52)⟩,Z2203,Z3320,Z5649⟩,⟨⟨Z1374,(R (R (R Z7573 u21 21) u85 85) u118 118),Z1374,Z1374⟩,(R u112 Z2429 112),Z3618,Z6052⟩⟩,⟨⟨⟨Z270,Z6624,Z270,Z270⟩,⟨(R u96 Z1658 96),(R (R Z7777 u105 105) u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2828,Z4903⟩,⟨⟨(R Z694 u10 10),(R (R Z6974 u21 21) u85 85),(R Z694 u10 10),(R Z694 u10 10)⟩,(R Z1976 u118 118),(R (R Z3130 u53 53) u57 57),Z5230⟩,⟨⟨(R Z1142 u85 85),(R (R Z7406 u77 77) u118 118),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u48 Z2259 48),Z3393,Z5707⟩,⟨⟨(R u32 Z1430 32),(R (R (R Z7645 u21 21) u85 85) u105 105),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2474 112),Z3701,(R Z6256 u75 75)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z6724 u105 105),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1796,(R u113 Z2930 113),Z5062⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R (R Z7114 u21 21) u85 85),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,Z2025,Z3181,Z5267⟩,⟨⟨Z1199,(R Z7453 u77 77),Z1199,Z1199⟩,Z2314,Z3451,Z5752⟩,⟨⟨(R u32 Z1520 32),(R (R Z7665 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u50 (R u49 Z2528 49) 50),Z3763,(R Z6384 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6412,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u32 Z1532 32),(R (R (R Z7671 u21 21) u85 85) u105 105),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u116 (R u113 Z2602 113) 116),Z3827⟩,⟨⟨Z378,(R Z6769 u75 75),Z378,Z378⟩,Z1818,Z2962,Z5067⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7125 u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2039 48),(R Z3210 u118 118),Z5293⟩,⟨⟨(R u32 Z1218 32),(R Z7466 u77 77),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R Z2342 u105 105),Z3465,Z5815⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z6476 u21 21) u85 85) u118 118),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z1581 32),(R (R Z7700 u89 89) u118 118),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u116 Z2674 116),Z3864⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R (R Z6828 u21 21) u85 85),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,(R (R Z1896 u33 33) u53 53),(R (R Z3025 u51 51) u57 57),Z5137⟩,⟨⟨(R Z957 u17 17),(R (R (R Z7308 u21 21) u75 75) u85 85),(R Z957 u17 17),(R Z957 u17 17)⟩,Z2136,Z3262,Z5502⟩,⟨⟨(R Z1330 u10 10),(R Z7524 u105 105),(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u112 Z2388 112),Z3563,Z5954⟩⟩,⟨⟨⟨(R u1 Z199 1),Z6560,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1646 96),(R Z7741 u105 105),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2795,Z4751⟩,⟨⟨Z633,(R Z6856 u105 105),Z633,Z633⟩,Z1946,Z3056,Z5184⟩,⟨⟨(R u116 Z1024 116),(R Z7354 u75 75),(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z2223,Z3326,Z5679⟩,⟨⟨Z1395,(R Z7625 u118 118),Z1395,Z1395⟩,(R u112 Z2436 112),Z3647,Z6100⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z6652 u105 105),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u50 Z1729 50),(R Z7810 u118 118),(R u50 Z1729 50),(R u50 Z1729 50)⟩,Z2835,Z4931⟩,⟨⟨Z735,(R (R Z6980 u21 21) u85 85),Z735,Z735⟩,Z1993,Z3153,Z5253⟩,⟨⟨(R Z1147 u118 118),(R (R (R (R Z7423 u21 21) u77 77) u85 85) u89 89),(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R u112 Z2274 112),Z3424,Z5728⟩,⟨⟨(R u96 Z1446 96),(R (R Z7651 u21 21) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2481 112),Z3710,(R Z6290 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6442,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1547 96),(R (R (R Z7680 u21 21) u85 85) u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 Z2612 113),Z3831⟩,⟨⟨Z401,(R (R Z6788 u77 77) u118 118),Z401,Z401⟩,(R u116 Z1847 116),Z2984,Z5071⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7130 u105 105),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u48 Z2048 48),Z3233,Z5305⟩,⟨⟨(R u96 Z1229 96),(R (R (R Z7501 u21 21) u85 85) u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2349 48),Z3505,Z5846⟩⟩,⟨⟨⟨Z152,(R (R Z6492 u21 21) u85 85),Z152,Z152⟩,⟨(R u96 Z1601 96),(R Z7708 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u116 (R Z2678 u114 114) 116),Z3874⟩,⟨⟨Z531,(R (R Z6832 u89 89) u105 105),Z531,Z531⟩,Z1905,Z3035,Z5141⟩,⟨⟨Z967,(R (R (R Z7335 u21 21) u75 75) u85 85),Z967,Z967⟩,(R u74 Z2177 74),(R u48 (R u32 Z3283 32) 48),Z5537⟩,⟨⟨(R u74 Z1352 74),(R Z7541 u118 118),(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u48 Z2405 48),Z3569,(R Z6002 u105 105)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z6584 u118 118),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1650 96),(R Z7750 u105 105),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R Z2810 u51 51) u53 53),Z4778⟩,⟨⟨(R Z640 u9 9),(R (R (R Z6934 u21 21) u77 77) u85 85),(R Z640 u9 9),(R Z640 u9 9)⟩,Z1957,(R u116 Z3080 116),Z5197⟩,⟨⟨(R u116 Z1031 116),(R Z7374 u75 75),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R (R Z2239 u75 75) u105 105),Z3333,Z5696⟩,⟨⟨(R (R Z1409 u75 75) u89 89),(R (R (R (R Z7636 u21 21) u85 85) u89 89) u105 105),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,(R u48 Z2458 48),Z3663,Z6158⟩⟩,⟨⟨⟨Z309,(R Z6688 u118 118),Z309,Z309⟩,(R (R (R Z1762 u66 66) u97 97) u114 114),Z2840,Z5028⟩,⟨⟨Z739,(R (R (R Z7056 u21 21) u75 75) u85 85),Z739,Z739⟩,Z2014,Z3157,Z5260⟩,⟨⟨Z1180,(R (R (R Z7430 u21 21) u77 77) u85 85),Z1180,Z1180⟩,Z2302,Z3434,Z5738⟩,⟨⟨Z1476,(R (R Z7657 u21 21) u85 85),Z1476,Z1476⟩,(R u112 Z2485 112),Z3733,(R (R Z6322 u77 77) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1559 96),(R (R Z7685 u21 21) u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u113 Z2616 113),Z3856⟩,⟨⟨(R u74 (R u73 Z488 73) 74),(R (R Z6819 u21 21) u85 85),(R u74 (R u73 Z488 73) 74),(R u74 (R u73 Z488 73) 74)⟩,(R u116 Z1854 116),(R Z2993 u114 114),Z5097⟩,⟨⟨Z897,Z7149,Z897,Z897⟩,(R u112 Z2064 112),Z3248,Z5362⟩,⟨⟨(R u96 Z1245 96),(R (R (R Z7505 u21 21) u85 85) u105 105),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2360 48),Z3514,Z5865⟩⟩,⟨⟨⟨Z185,(R (R Z6508 u89 89) u105 105),Z185,Z185⟩,⟨(R u96 Z1607 96),(R (R Z7716 u89 89) u105 105),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u113 Z2724 113),Z3878⟩,⟨⟨(R Z588 u10 10),Z6845,(R Z588 u10 10),(R Z588 u10 10)⟩,(R (R Z1922 u69 69) u97 97),Z3043,Z5145⟩,⟨⟨Z989,(R (R (R Z7340 u21 21) u75 75) u85 85),Z989,Z989⟩,(R u74 Z2182 74),(R u112 (R u96 Z3309 96) 112),Z5597⟩,⟨⟨Z1363,(R Z7560 u118 118),Z1363,Z1363⟩,(R u48 Z2410 48),Z3615,Z6026⟩⟩,⟨⟨⟨Z262,Z6598,Z262,Z262⟩,⟨(R u96 Z1655 96),Z7772,(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2821,Z4854⟩,⟨⟨Z671,Z6958,Z671,Z671⟩,(R Z1971 u118 118),Z3109,Z5217⟩,⟨⟨(R Z1120 u21 21),(R Z7396 u75 75),(R Z1120 u21 21),(R Z1120 u21 21)⟩,(R u48 Z2249 48),Z3341,Z5704⟩,⟨⟨(R u32 Z1420 32),(R (R (R Z7641 u21 21) u85 85) u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2471 48),Z3670,(R Z6240 u75 75)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z6710,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R (R Z1788 u33 33) u51 51),(R Z2890 u118 118),Z5059⟩,⟨⟨Z749,(R (R Z7110 u21 21) u85 85),Z749,Z749⟩,Z2018,Z3167,Z5264⟩,⟨⟨(R Z1196 u85 85),(R (R Z7436 u77 77) u89 89),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2311,Z3445,Z5746⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R (R (R Z7662 u21 21) u85 85) u118 118),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u113 Z2515 113),Z3760,(R Z6360 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z6460 u21 21) u85 85),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u32 Z1575 32),(R Z7693 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u116 Z2664 116),Z3860⟩,⟨⟨(R u74 (R u73 Z495 73) 74),(R (R (R Z6824 u21 21) u85 85) u118 118),(R u74 (R u73 Z495 73) 74),(R u74 (R u73 Z495 73) 74)⟩,Z1866,Z2999,Z5122⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z7170,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,(R (R Z2105 u9 9) u33 33),Z3252,Z5453⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z7510 u21 21) u85 85),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u112 Z2376 112),Z3555,Z5883⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z6528 u89 89),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1642 32),(R Z7736 u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2749,Z3883⟩,⟨⟨Z621,(R Z6851 u118 118),Z621,Z621⟩,Z1930,Z3049,Z5164⟩,⟨⟨(R Z1015 u52 52),(R (R Z7344 u75 75) u89 89),(R Z1015 u52 52),(R Z1015 u52 52)⟩,Z2204,Z3321,Z5658⟩,⟨⟨Z1375,(R (R Z7575 u21 21) u85 85),Z1375,Z1375⟩,(R u112 Z2430 112),Z3619,(R (R Z6054 u21 21) u85 85)⟩⟩,⟨⟨⟨Z287,(R (R Z6636 u105 105) u118 118),Z287,Z287⟩,⟨Z1712,(R Z7779 u105 105),Z1712,Z1712⟩,Z2830,Z4904⟩,⟨⟨Z695,(R (R (R Z6975 u21 21) u85 85) u105 105),Z695,Z695⟩,Z1977,(R (R Z3131 u53 53) u57 57),Z5236⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R Z7409 u77 77),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,(R u48 Z2260 48),Z3394,Z5712⟩,⟨⟨(R u32 Z1431 32),(R (R (R Z7647 u21 21) u85 85) u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2475 112),Z3703,(R (R Z6274 u75 75) u118 118)⟩⟩,⟨⟨⟨Z354,Z6738,Z354,Z354⟩,(R Z1812 u97 97),Z2946,Z5063⟩,⟨⟨(R Z774 u77 77),(R (R Z7115 u21 21) u85 85),(R Z774 u77 77),(R Z774 u77 77)⟩,Z2027,Z3182,Z5272⟩,⟨⟨(R Z1200 u85 85),(R (R Z7456 u77 77) u118 118),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2315,Z3452,Z5785⟩,⟨⟨(R u32 Z1521 32),(R (R Z7666 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u50 (R u49 Z2529 49) 50),Z3764,Z6398⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R Z6424 u105 105),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1533 32),(R (R (R Z7672 u21 21) u85 85) u105 105),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u116 (R u113 Z2603 113) 116),Z3828⟩,⟨⟨Z379,(R Z6770 u75 75),Z379,Z379⟩,Z1822,Z2965,Z5068⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7126 u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u48 Z2044 48),Z3211,Z5298⟩,⟨⟨(R u32 Z1219 32),(R (R (R Z7469 u77 77) u105 105) u118 118),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R (R Z2343 u77 77) u105 105),Z3500,Z5816⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6480 u21 21) u85 85),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u32 Z1582 32),(R Z7702 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u116 (R Z2675 u114 114) 116),Z3868⟩,⟨⟨Z518,(R Z6829 u89 89),Z518,Z518⟩,(R (R Z1897 u33 33) u53 53),Z3028,Z5138⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R (R (R (R Z7332 u21 21) u75 75) u85 85) u89 89),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,Z2144,Z3264,Z5505⟩,⟨⟨(R Z1333 u10 10),Z7531,(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u48 Z2402 48),Z3564,Z5956⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6564,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1647 96),Z7744,(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2796,Z4757⟩,⟨⟨Z634,(R Z6858 u118 118),Z634,Z634⟩,Z1951,Z3075,Z5185⟩,⟨⟨(R u116 Z1025 116),(R Z7362 u75 75),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R Z2236 u105 105),Z3327,Z5686⟩,⟨⟨Z1404,(R (R (R Z7633 u21 21) u85 85) u89 89),Z1404,Z1404⟩,(R u112 Z2437 112),Z3649,Z6134⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z6680 u118 118),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u50 Z1732 50),(R Z7827 u105 105),(R u50 Z1732 50),(R u50 Z1732 50)⟩,Z2837,Z4932⟩,⟨⟨Z736,(R (R Z6981 u21 21) u85 85),Z736,Z736⟩,Z1996,Z3154,Z5257⟩,⟨⟨Z1148,(R (R (R Z7424 u21 21) u77 77) u85 85),Z1148,Z1148⟩,(R u112 Z2279 112),Z3427,Z5730⟩,⟨⟨(R u96 Z1450 96),(R (R Z7652 u21 21) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2482 112),Z3716,(R (R (R Z6302 u21 21) u77 77) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6444,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1549 96),(R (R (R Z7681 u21 21) u85 85) u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2613 113),Z3832⟩,⟨⟨Z403,(R (R Z6794 u21 21) u85 85),Z403,Z403⟩,Z1848,Z2985,Z5072⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z7137,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u48 Z2050 48),Z3234,Z5306⟩,⟨⟨(R u96 Z1238 96),(R (R Z7502 u21 21) u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2350 48),Z3506,Z5849⟩⟩,⟨⟨⟨Z158,(R Z6496 u89 89),Z158,Z158⟩,⟨(R u96 Z1603 96),(R Z7710 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u116 (R Z2680 u114 114) 116),Z3875⟩,⟨⟨(R Z534 u9 9),Z6840,(R Z534 u9 9),(R Z534 u9 9)⟩,(R Z1918 u97 97),Z3037,Z5142⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R (R (R (R Z7336 u21 21) u75 75) u85 85) u105 105),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,(R u74 Z2178 74),(R u48 (R u32 Z3284 32) 48),Z5538⟩,⟨⟨(R u74 Z1353 74),Z7544,(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u48 Z2407 48),Z3572,(R Z6012 u118 118)⟩⟩,⟨⟨⟨Z247,Z6590,Z247,Z247⟩,⟨(R u96 Z1651 96),(R Z7751 u105 105),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2815,Z4779⟩,⟨⟨(R Z641 u9 9),(R (R Z6947 u21 21) u85 85),(R Z641 u9 9),(R Z641 u9 9)⟩,Z1959,Z3101,Z5203⟩,⟨⟨Z1036,(R Z7375 u75 75),Z1036,Z1036⟩,(R Z2240 u75 75),Z3335,Z5697⟩,⟨⟨(R (R Z1410 u75 75) u89 89),(R (R (R (R Z7638 u21 21) u85 85) u89 89) u118 118),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,(R u48 Z2461 48),Z3665,Z6162⟩⟩,⟨⟨⟨Z310,Z6698,Z310,Z310⟩,(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z2862 u52 52),Z5053⟩,⟨⟨Z740,(R (R Z7083 u21 21) u85 85),Z740,Z740⟩,Z2015,Z3158,Z5261⟩,⟨⟨Z1191,(R (R (R Z7431 u21 21) u77 77) u85 85),Z1191,Z1191⟩,Z2305,Z3436,Z5743⟩,⟨⟨Z1482,(R (R Z7658 u21 21) u85 85),Z1482,Z1482⟩,(R u112 Z2487 112),Z3756,(R Z6340 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1560 96),(R Z7688 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u113 Z2617 113),Z3857⟩,⟨⟨(R u74 (R u73 Z489 73) 74),(R (R Z6820 u21 21) u85 85),(R u74 (R u73 Z489 73) 74),(R u74 (R u73 Z489 73) 74)⟩,(R u116 Z1856 116),(R Z2994 u114 114),Z5103⟩,⟨⟨(R u50 Z898 50),(R (R Z7153 u105 105) u118 118),(R u50 Z898 50),(R u50 Z898 50)⟩,(R u112 Z2067 112),Z3249,Z5368⟩,⟨⟨Z1255,(R (R (R Z7507 u21 21) u85 85) u118 118),Z1255,Z1255⟩,(R u48 Z2361 48),Z3531,Z5870⟩⟩,⟨⟨⟨Z186,(R (R Z6516 u89 89) u118 118),Z186,Z186⟩,⟨(R u32 Z1628 32),(R Z7731 u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u50 Z2745 50),Z3879⟩,⟨⟨Z590,Z6846,Z590,Z590⟩,(R (R Z1923 u69 69) u97 97),Z3044,Z5146⟩,⟨⟨Z992,(R (R (R Z7341 u21 21) u75 75) u85 85),Z992,Z992⟩,(R Z2183 u105 105),(R u112 (R u96 Z3310 96) 112),Z5603⟩,⟨⟨Z1370,Z7564,Z1370,Z1370⟩,(R u48 Z2411 48),Z3616,Z6028⟩⟩,⟨⟨⟨Z263,Z6600,Z263,Z263⟩,⟨(R u96 Z1656 96),Z7773,(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2822,Z4875⟩,⟨⟨Z679,(R (R (R Z6971 u21 21) u85 85) u89 89),Z679,Z679⟩,Z1972,Z3115,Z5223⟩,⟨⟨Z1133,(R (R (R Z7399 u21 21) u77 77) u85 85),Z1133,Z1133⟩,(R u48 Z2254 48),Z3375,Z5705⟩,⟨⟨(R u32 Z1425 32),(R (R Z7643 u21 21) u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2472 112),Z3672,(R (R (R Z6246 u21 21) u75 75) u85 85)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z6712,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R (R Z1789 u33 33) u51 51),(R u113 Z2921 113),Z5060⟩,⟨⟨Z770,(R (R (R Z7111 u21 21) u85 85) u105 105),Z770,Z770⟩,Z2019,Z3175,Z5265⟩,⟨⟨(R Z1197 u85 85),(R (R (R Z7439 u77 77) u89 89) u118 118),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2312,Z3446,Z5748⟩,⟨⟨(R (R Z1515 u77 77) u89 89),(R (R Z7663 u21 21) u85 85),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z3761,Z6362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z6464 u21 21) u85 85),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 Z1576 32),(R Z7695 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u116 Z2671 116),Z3861⟩,⟨⟨(R u74 Z498 74),(R (R Z6825 u21 21) u85 85),(R u74 Z498 74),(R u74 Z498 74)⟩,Z1871,Z3005,Z5127⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R (R Z7295 u21 21) u75 75) u77 77) u85 85),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3253,Z5459⟩,⟨⟨Z1307,(R (R Z7511 u21 21) u85 85),Z1307,Z1307⟩,(R u112 Z2377 112),Z3559,(R Z5934 u118 118)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z6532 u89 89),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1643 96),Z7737,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2750,Z3884⟩,⟨⟨Z622,Z6852,Z622,Z622⟩,Z1934,Z3051,Z5167⟩,⟨⟨Z1018,(R (R Z7345 u75 75) u89 89),Z1018,Z1018⟩,Z2205,Z3323,Z5661⟩,⟨⟨Z1376,(R Z7600 u118 118),Z1376,Z1376⟩,(R u112 Z2432 112),Z3620,(R Z6084 u118 118)⟩⟩,⟨⟨⟨Z289,(R Z6644 u105 105),Z289,Z289⟩,⟨Z1723,Z7795,Z1723,Z1723⟩,Z2831,Z4910⟩,⟨⟨(R Z697 u10 10),(R (R (R Z6977 u21 21) u85 85) u118 118),(R Z697 u10 10),(R Z697 u10 10)⟩,Z1983,Z3132,Z5242⟩,⟨⟨(R (R Z1144 u85 85) u118 118),(R Z7415 u77 77),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,(R u48 Z2261 48),Z3395,Z5720⟩,⟨⟨(R u32 Z1432 32),(R (R Z7648 u21 21) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2476 112),Z3704,(R Z6282 u75 75)⟩⟩,⟨⟨⟨Z372,Z6739,Z372,Z372⟩,(R (R Z1814 u67 67) u97 97),(R u50 Z2957 50),Z5064⟩,⟨⟨(R Z775 u75 75),(R (R Z7116 u21 21) u85 85),(R Z775 u75 75),(R Z775 u75 75)⟩,Z2028,Z3184,Z5279⟩,⟨⟨(R u32 Z1209 32),(R (R Z7461 u77 77) u105 105),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2319,Z3454,Z5801⟩,⟨⟨(R u32 Z1522 32),(R (R (R (R Z7668 u21 21) u85 85) u105 105) u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u50 (R u49 Z2530 49) 50),Z3820,Z6400⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R Z6432 u118 118),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1534 32),(R (R (R Z7678 u21 21) u85 85) u118 118),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u116 (R u113 Z2604 113) 116),Z3829⟩,⟨⟨Z380,(R (R (R Z6781 u21 21) u77 77) u85 85),Z380,Z380⟩,(R Z1844 u52 52),Z2978,Z5069⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7128,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u48 Z2045 48),Z3222,Z5303⟩,⟨⟨(R u32 Z1221 32),(R (R Z7480 u77 77) u118 118),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R (R Z2344 u77 77) u105 105),Z3501,Z5834⟩⟩,⟨⟨⟨Z141,(R (R Z6484 u21 21) u85 85),Z141,Z141⟩,⟨(R u96 Z1599 96),(R Z7703 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u116 (R Z2676 u114 114) 116),Z3869⟩,⟨⟨Z519,(R Z6830 u89 89),Z519,Z519⟩,Z1899,Z3031,Z5139⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R (R (R Z7333 u21 21) u75 75) u85 85),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,(R Z2162 u10 10),(R u48 (R u32 Z3274 32) 48),Z5508⟩,⟨⟨(R u74 Z1347 74),(R Z7532 u105 105),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u48 Z2403 48),Z3566,Z5974⟩⟩,⟨⟨⟨(R u1 Z205 1),Z6568,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1648 96),Z7745,(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2797,Z4763⟩,⟨⟨Z638,Z6882,Z638,Z638⟩,Z1954,(R Z3077 u52 52),Z5186⟩,⟨⟨(R u116 Z1028 116),(R (R Z7370 u75 75) u105 105),(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R (R Z2237 u75 75) u105 105),Z3328,Z5692⟩,⟨⟨(R (R Z1407 u75 75) u89 89),(R (R (R Z7634 u21 21) u85 85) u89 89),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,Z2453,Z3651,(R Z6142 u105 105)⟩⟩,⟨⟨⟨Z300,(R Z6684 u118 118),Z300,Z300⟩,Z1749,Z2838,Z5001⟩,⟨⟨Z737,Z6993,Z737,Z737⟩,Z2004,Z3155,Z5258⟩,⟨⟨Z1167,(R (R (R Z7425 u21 21) u77 77) u85 85),Z1167,Z1167⟩,(R u112 Z2286 112),Z3430,Z5731⟩,⟨⟨(R u96 Z1452 96),(R (R (R Z7653 u21 21) u85 85) u105 105),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2483 112),Z3719,(R (R (R Z6304 u21 21) u77 77) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6446,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1556 96),(R (R Z7682 u21 21) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2614 113),Z3854⟩,⟨⟨Z405,(R Z6801 u118 118),Z405,Z405⟩,(R u116 Z1852 116),Z2988,Z5077⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7138 u105 105),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u112 Z2058 112),Z3235,Z5309⟩,⟨⟨(R u96 Z1241 96),(R (R Z7503 u21 21) u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2351 48),Z3510,Z5859⟩⟩,⟨⟨⟨Z159,(R Z6498 u89 89),Z159,Z159⟩,⟨(R u96 Z1604 96),(R (R (R Z7713 u89 89) u105 105) u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2718 113),Z3876⟩,⟨⟨(R Z536 u9 9),(R Z6841 u105 105),(R Z536 u9 9),(R Z536 u9 9)⟩,(R (R Z1919 u69 69) u97 97),Z3041,Z5143⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R (R (R (R Z7338 u21 21) u75 75) u85 85) u118 118),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,Z2179,(R u112 (R u96 Z3300 96) 112),Z5540⟩,⟨⟨(R Z1355 u89 89),Z7545,(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u48 Z2408 48),Z3613,Z6020⟩⟩,⟨⟨⟨Z258,Z6592,Z258,Z258⟩,⟨(R u96 Z1653 96),(R Z7752 u105 105),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2817,Z4843⟩,⟨⟨(R Z643 u9 9),(R Z6952 u105 105),(R Z643 u9 9),(R Z643 u9 9)⟩,Z1963,Z3105,Z5211⟩,⟨⟨Z1095,(R (R Z7389 u75 75) u118 118),Z1095,Z1095⟩,(R (R Z2241 u75 75) u105 105),Z3337,Z5699⟩,⟨⟨(R (R Z1412 u75 75) u89 89),(R (R (R Z7639 u21 21) u85 85) u89 89),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,(R u48 Z2466 48),Z3666,Z6166⟩⟩,⟨⟨⟨Z323,Z6704,Z323,Z323⟩,Z1765,(R Z2865 u52 52),Z5057⟩,⟨⟨Z741,(R (R (R Z7107 u21 21) u85 85) u89 89),Z741,Z741⟩,Z2016,Z3163,Z5262⟩,⟨⟨Z1193,(R (R (R Z7433 u21 21) u77 77) u85 85),Z1193,Z1193⟩,Z2308,Z3437,Z5744⟩,⟨⟨Z1485,(R (R Z7659 u21 21) u85 85),Z1485,Z1485⟩,(R u113 Z2511 113),Z3758,(R Z6342 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z6454 u21 21) u85 85),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1573 32),(R Z7689 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u116 Z2660 116),Z3858⟩,⟨⟨(R u74 (R u73 Z491 73) 74),(R (R Z6821 u21 21) u85 85),(R u74 (R u73 Z491 73) 74),(R u74 (R u73 Z491 73) 74)⟩,(R u116 Z1858 116),(R Z2996 u114 114),Z5104⟩,⟨⟨(R u50 Z899 50),(R Z7155 u105 105),(R u50 Z899 50),(R u50 Z899 50)⟩,(R u112 Z2070 112),Z3250,Z5414⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7508 u21 21) u85 85),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u48 Z2364 48),Z3536,Z5871⟩⟩,⟨⟨⟨Z187,(R Z6524 u89 89),Z187,Z187⟩,⟨(R u32 Z1629 32),Z7733,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u50 Z2746 50),Z3880⟩,⟨⟨(R Z591 u10 10),Z6848,(R Z591 u10 10),(R Z591 u10 10)⟩,Z1924,Z3046,Z5147⟩,⟨⟨(R Z1013 u52 52),(R (R (R Z7342 u21 21) u75 75) u85 85),(R Z1013 u52 52),(R Z1013 u52 52)⟩,Z2189,Z3319,Z5624⟩,⟨⟨Z1372,(R (R Z7568 u21 21) u85 85),Z1372,Z1372⟩,(R u112 Z2428 112),Z3617,Z6046⟩⟩,⟨⟨⟨Z267,(R Z6602 u105 105),Z267,Z267⟩,⟨(R u96 Z1657 96),Z7774,(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2823,Z4900⟩,⟨⟨Z680,(R (R Z6972 u21 21) u85 85),Z680,Z680⟩,(R Z1974 u118 118),Z3121,Z5224⟩,⟨⟨Z1138,(R Z7403 u77 77),Z1138,Z1138⟩,(R u48 Z2255 48),Z3385,Z5706⟩,⟨⟨(R u32 Z1426 32),(R (R Z7644 u21 21) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2473 112),Z3699,(R (R (R Z6248 u21 21) u75 75) u85 85)⟩⟩,⟨⟨⟨(R Z350 u69 69),(R (R Z6719 u21 21) u85 85),(R Z350 u69 69),(R Z350 u69 69)⟩,(R (R Z1791 u33 33) u51 51),(R u113 Z2924 113),Z5061⟩,⟨⟨(R (R Z772 u75 75) u77 77),(R (R (R Z7113 u21 21) u85 85) u118 118),(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,Z2024,Z3176,Z5266⟩,⟨⟨(R Z1198 u85 85),(R Z7445 u77 77),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2313,Z3447,Z5749⟩,⟨⟨(R (R Z1516 u77 77) u85 85),(R (R Z7664 u21 21) u85 85),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,(R u50 (R u49 Z2527 49) 50),Z3762,Z6364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R (R Z6468 u21 21) u85 85) u105 105),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1578 32),(R Z7697 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u116 Z2672 116),Z3862⟩,⟨⟨(R u74 Z501 74),(R (R Z6826 u21 21) u85 85),(R u74 Z501 74),(R u74 Z501 74)⟩,Z1886,Z3009,Z5132⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z7299 u75 75) u77 77),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3260,Z5480⟩,⟨⟨Z1309,(R Z7513 u89 89),Z1309,Z1309⟩,(R u112 Z2385 112),Z3560,Z5942⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z6544 u105 105),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1644 96),Z7738,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2754,Z3885⟩,⟨⟨Z628,Z6853,Z628,Z628⟩,Z1937,Z3052,Z5178⟩,⟨⟨(R u116 Z1019 116),(R (R (R Z7346 u75 75) u89 89) u105 105),(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z2209,Z3324,Z5671⟩,⟨⟨Z1380,Z7602,Z1380,Z1380⟩,(R u112 Z2433 112),Z3644,Z6092⟩⟩,⟨⟨⟨Z293,(R Z6646 u105 105),Z293,Z293⟩,⟨(R u50 Z1726 50),(R (R Z7798 u105 105) u118 118),(R u50 Z1726 50),(R u50 Z1726 50)⟩,Z2833,Z4916⟩,⟨⟨(R Z721 u77 77),(R (R Z6978 u21 21) u85 85),(R Z721 u77 77),(R Z721 u77 77)⟩,Z1989,Z3133,Z5247⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z7420 u77 77),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,(R u112 Z2269 112),Z3397,Z5723⟩,⟨⟨(R u96 Z1440 96),(R (R Z7649 u21 21) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2479 112),Z3706,(R Z6284 u75 75)⟩⟩,⟨⟨⟨Z375,(R Z6743 u118 118),Z375,Z375⟩,(R (R Z1815 u67 67) u97 97),Z2958,Z5065⟩,⟨⟨Z777,(R (R Z7123 u89 89) u118 118),Z777,Z777⟩,(R u48 Z2035 48),Z3191,Z5284⟩,⟨⟨(R u32 Z1215 32),(R (R Z7463 u77 77) u118 118),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2329,Z3456,Z5809⟩,⟨⟨(R u32 Z1523 32),(R (R (R Z7669 u21 21) u85 85) u105 105),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u50 (R u49 Z2531 49) 50),Z3823,(R (R Z6402 u21 21) u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17217 ok17217)
