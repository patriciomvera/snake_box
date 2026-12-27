import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s26375 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 6198817661073102192664) (lf 22541666230281) (lf 22541666230281)) (node (lf 105015642841255) (lf 137449758998536) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804653068487) (lf 11408850956) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372081034555501134042) (lf 1126010965704917028) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 963870386419859607) (lf 7600815248872875294748) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4094124077) (lf 1062938033081122842) (lf 4094124077) (lf 4094124077)) (node (lf 6241820701) (lf 1107963581577854990) (lf 6241820701) (lf 6241820701)) (node (lf 3211543) (lf 9003074050948594499626) (lf 3211543) (lf 3211543))) (node (node (lf 270367) (lf 8043564129339985739806) (lf 270367) (lf 270367)) (node (lf 118211393167559) (lf 9529573384) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726091) (lf 11945787412) (lf 15906726091) (lf 15906726091)) (node (lf 3375445) (lf 135255768875116) (lf 3375445) (lf 3375445))) (node (node (lf 105015105872015) (lf 9298122875837170237480) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125265038) (lf 16778215432) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121131093) (lf 1071941381091786778) (lf 8121131093) (lf 8121131093)) (lf 9297843639466133225488))) (node (node (node (lf 1946296333) (lf 8855193843688383250456) (lf 1946296333) (lf 1946296333)) (node (lf 3825655833) (lf 130852689133580) (lf 3825655833) (lf 3825655833)) (node (lf 5973286937) (lf 1071967769371164684) (lf 5973286937) (lf 5973286937)) (node (lf 139105067245757) (lf 1126034055449444388) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 50029859676187) (lf 7822230220953321111580) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091037) (lf 945847192018108454) (lf 16980091037) (lf 16980091037)) (node (lf 8523604059) (lf 111060204470286) (lf 8523604059) (lf 8523604059)) (node (lf 3359007) (lf 130853829984306) (lf 3359007) (lf 3359007))) (node (node (lf 100067236446375) (lf 7527109338470707314718) (lf 100067236446375) (lf 100067236446375)) (node (lf 6107553867) (lf 115454224138248) (lf 6107553867) (lf 6107553867)) (node (lf 139104127393965) (lf 891795194289356822) (lf 139104127393965) (lf 139104127393965)) (lf 3539297)) (node (node (lf 11879702701) (lf 9371783754641110941742) (lf 11879702701) (lf 11879702701)) (node (lf 14027399313) (lf 1062927584632881164) (lf 14027399313) (lf 14027399313)) (node (lf 2023543) (lf 135250265948186) (lf 2023543) (lf 2023543)) (lf 6420178585559972954128))) (node (node (node (lf 113260302041231) (lf 8043618169236979400728) (lf 113260302041231) (lf 113260302041231)) (node (lf 33539064422427) (lf 1098966829294845966) (lf 33539064422427) (lf 33539064422427)) (node (lf 67626341195803) (lf 1108015258624950284) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578889919) (lf 9002956955159259398182) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 33537051025429) (lf 7822320292945868685340) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325175) (lf 1071954578654478386) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 82465788182548) (lf 17114587295) (lf 17114587295)) (node (lf 3195187) (lf 9003074066341757288518) (lf 3195187) (lf 3195187))) (node (node (lf 102816082665643) (lf 8043744273325080887326) (lf 102816082665643) (lf 102816082665643)) (node (lf 14832738507) (lf 1071950177184858120) (lf 14832738507) (lf 14832738507)) (node (lf 140203773452495) (lf 7748398205363540017174) (lf 140203773452495) (lf 140203773452495)) (lf 3449251)) (node (node (lf 133603213631667) (lf 8043699252721969889338) (lf 133603213631667) (lf 133603213631667)) (node (lf 48933972369429) (lf 1098960780235292684) (lf 48933972369429) (lf 48933972369429)) (node (lf 135805189939383) (lf 801734195516096548) (lf 135805189939383) (lf 135805189939383)) (lf 7527055287578597376016))) (node (node (node (lf 46732801155093) (lf 6420178592157042720796) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911276699) (lf 891801246972297238) (lf 105015911276699) (lf 105015911276699)) (node (lf 138003407855819) (lf 693632410356760590) (lf 138003407855819) (lf 138003407855819)) (node (lf 3219847) (lf 7748542331546732412970) (lf 3219847) (lf 3219847))) (node (node (lf 52231030431771) (lf 9150566931048665137180) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548449) (lf 16375881844) (lf 1548449) (lf 1548449)) (node (lf 1925351) (lf 129749620129812) (lf 1925351) (lf 1925351)) (node (lf 3162439) (lf 9076870052035007725642) (lf 3162439) (lf 3162439))) (node (node (lf 129754989985965) (lf 9150395800859894513704) (lf 129754989985965) (lf 129754989985965)) (node (lf 131405666967751) (lf 1126008766681628680) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153054011731837104) (lf 9076743922658138800150) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3506557)) (node (node (lf 134152768102578) (lf 9372081014206750490710) (lf 134152768102578) (lf 134152768102578)) (node (lf 47834326425623) (lf 129749620129804) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315055288) (lf 1107983372787269668) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 8043708236831480463376)))) (node (node (node (node (lf 1188972293469110281) (lf 7379409281792660979736) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 135801968418967) (lf 88521021014028) (lf 135801968418967) (lf 135801968418967)) (node (lf 8191327264458147414166) (lf 1125993373518610444) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9298289549712696230074) (lf 1126015363751493668) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13745439023113) (lf 9297915703657241051164) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094009373) (lf 1125988427864424474) (lf 4094009373) (lf 4094009373)) (node (lf 14832853197) (lf 91268994875406) (lf 14832853197) (lf 14832853197)) (node (lf 3326231) (lf 9224480015829785559082) (lf 3326231) (lf 3326231))) (node (node (lf 1319071) (lf 8043591150937750011934) (lf 1319071) (lf 1319071)) (node (lf 1035945575865450695) (lf 909809593067159560) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16040943787) (lf 13556596756) (lf 16040943787) (lf 16040943787)) (node (lf 3539285) (lf 137454926381166) (lf 3539285) (lf 3539285))) (node (node (lf 8781505959783715651750) (lf 7527082324569524437036) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465169) (lf 1108019656671526920) (lf 5436465169) (lf 5436465169)) (node (lf 7852433461) (lf 7453232287984164061210) (lf 7852433461) (lf 7852433461)) (lf 6641530507245635469328))) (node (node (node (lf 42334217707533) (lf 7600842268271616311320) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416639157) (lf 88520215658510) (lf 12416639157) (lf 12416639157)) (node (lf 16711885015) (lf 14093533196) (lf 16711885015) (lf 16711885015)) (node (lf 9445872513900345131196) (lf 7748398214159633039398) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3959676955) (lf 8043600157037493141532) (lf 3959676955) (lf 3959676955)) (node (lf 8523341883) (lf 1107976778603741222) (lf 8523341883) (lf 8523341883)) (node (lf 6376054815) (lf 8781596013080202592270) (lf 6376054815) (lf 6376054815)) (node (lf 3195173) (lf 9003074055346641010738) (lf 3195173) (lf 3195173))) (node (node (lf 126456052433063) (lf 8043618172535514284062) (lf 126456052433063) (lf 126456052433063)) (node (lf 129207314800843) (lf 137447141048328) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135037413930401964) (lf 1062931982679572502) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3375473)) (node (node (lf 11879686313) (lf 7896161322331974303790) (lf 11879686313) (lf 11879686313)) (node (lf 1522266157846528083) (lf 108856348934156) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1684415537855774774) (lf 9224434971037418749978) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 7822131135164449013776))) (node (node (node (lf 9346855575561) (lf 8855337958876459368472) (lf 9346855575561) (lf 9346855575561)) (node (lf 67623924949035) (lf 88521021014036) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626072629275) (lf 693632409685622798) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445881521099734106302) (lf 134151559610406) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 51131384569883) (lf 7600977378459460927516) (lf 51131384569883) (lf 51131384569883)) (node (lf 516157) (lf 1062958374515998790) (lf 516157) (lf 516157)) (node (lf 106390194915959185433296928) (lf 10066509844) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391797) (lf 9002956974950468698186) (lf 3391797) (lf 3391797))) (node (node (lf 1053944579064430763) (lf 8855419026968287068190) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 15906611405) (lf 909824986230177800) (lf 15906611405) (lf 15906611405)) (node (lf 9372026984762366017710) (lf 9002776802378071228438) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3187075)) (node (node (lf 133053390700723) (lf 8855419042361449857082) (lf 133053390700723) (lf 133053390700723)) (node (lf 12544308438262711230484) (lf 765696601867108364) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 9150697582724241866934) (lf 11408850980) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 8855220860888101011472))) (node (node (node (lf 1237015) (lf 7379409283991684235292) (lf 1237015) (lf 1237015)) (node (lf 138001528610971) (lf 17248206870) (lf 138001528610971) (lf 138001528610971)) (node (lf 9224371956933029675210) (lf 84671925010446) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3482023) (lf 9076707904856236048426) (lf 3482023) (lf 3482023))) (node (node (lf 105014032031895) (lf 6715371534432717832222) (lf 105014032031895) (lf 105014032031895)) (node (lf 9445588753034933305504) (lf 1126029660020228204) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 958573) (lf 11140382740) (lf 958573) (lf 958573)) (node (lf 3293511) (lf 9224480033421971603530) (lf 3293511) (lf 3293511))) (node (node (lf 61026049810447) (lf 7896026211044618059816) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532717255) (lf 1071967769371164680) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577896691) (lf 135249997512726) (lf 16577896691) (lf 16577896691)) (lf 3408255)) (node (node (lf 30239992635415) (lf 88521021014024) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748167) (lf 137447141048332) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827377979451) (lf 13288128548) (lf 69827377979451) (lf 69827377979451)) (lf 9371900831738748370960)))) (node (node (node (node (lf 352269) (lf 8043492068447412797464) (lf 352269) (lf 352269)) (node (lf 135801968320663) (lf 93469293232140) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 909835981346619404) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732084797) (lf 16509747236) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 84628054252200188107194376) (lf 9297933718055750565916) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107373) (lf 1318948) (lf 12685107373) (lf 12685107373)) (node (lf 16980353237) (lf 9224119712466432475150) (lf 16980353237) (lf 16980353237)) (node (lf 3473689) (lf 8707773027779420438578) (lf 3473689) (lf 3473689))) (node (node (lf 1315079681447624741) (lf 7822239229252087496734) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 126458200178887) (lf 1107967979624251400) (lf 126458200178887) (lf 126458200178887)) (node (lf 9224444023324234301610) (lf 1108000964973576212) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391835) (lf 9003083094431732973676) (lf 3391835) (lf 3391835))) (node (node (lf 8781505959233624260750) (lf 7896161321232462676012) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027448525) (lf 675618010907656204) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028021) (lf 97866870046746) (lf 139104933028021) (lf 139104933028021)) (lf 7600761199080276983824))) (node (node (node (lf 43432789811215) (lf 7600878297068635340824) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416622761) (lf 747686058359308302) (lf 12416622761) (lf 12416622761)) (node (lf 14564368537) (lf 1126015363751493644) (lf 14564368537) (lf 14564368537)) (node (lf 2089087) (lf 108862791794726) (lf 2089087) (lf 2089087))) (node (node (lf 120409073885339) (lf 7822257242551085383708) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341871) (lf 11409825834) (lf 8523341871) (lf 8523341871)) (node (lf 14967070927) (lf 130851414065166) (lf 14967070927) (lf 14967070927)) (node (lf 3211559) (lf 8781560015069509140550) (lf 3211559) (lf 3211559))) (node (node (lf 101166882300070) (lf 9371783745845017919518) (lf 101166882300070) (lf 101166882300070)) (node (lf 128657491853515) (lf 11140382728) (lf 128657491853515) (lf 128657491853515)) (node (lf 69826438094895) (lf 7305658333195195957270) (lf 69826438094895) (lf 69826438094895)) (lf 3539313)) (node (node (lf 16174686377) (lf 8043618185729653817398) (lf 16174686377) (lf 16174686377)) (node (lf 120410953392339) (lf 135247849226252) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204444672183) (lf 909818389160312868) (lf 140204444672183) (lf 140204444672183)) (lf 7379454313390888255504))) (node (node (node (lf 82209907429036952849072140) (lf 7896161310237346398232) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 94905178124558541550600218) (lf 141298653020180) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733439131) (lf 1107963581577723918) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056895) (lf 9224471006431507546150) (lf 1056895) (lf 1056895))) (node (node (lf 990895282853224602) (lf 9298086840443081441308) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 499761) (lf 17248632906) (lf 499761) (lf 499761)) (node (lf 1826977) (lf 10334978068) (lf 1826977) (lf 1826977)) (node (lf 3350935) (lf 134153975529546) (lf 3350935) (lf 3350935))) (node (node (lf 1417261) (lf 6641611585233067819048) (lf 1417261) (lf 1417261)) (node (lf 61028197556295) (lf 1107983372787269640) (lf 61028197556295) (lf 61028197556295)) (node (lf 9372022478413690945710) (lf 108861718052886) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3277179)) (node (node (lf 64324987412517) (lf 7896161336625625464904) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206611) (lf 1098962979258581004) (lf 134705007206611) (lf 134705007206611)) (node (lf 113643749955258445950812216) (lf 1107978974740693028) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 7822239221555506102288))) (node (node (node (lf 47832447049751) (lf 7895918118056491204636) (lf 47832447049751) (lf 47832447049751)) (node (lf 138001260044443) (lf 88521021095962) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224362949183415074970) (lf 801718802353258510) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3375377) (lf 9002956957358282653738) (lf 3375377) (lf 3375377))) (node (node (lf 105014031999119) (lf 6420241643651337650206) (lf 105014031999119) (lf 105014031999119)) (node (lf 1745101) (lf 108856348868616) (lf 1745101) (lf 1745101)) (node (lf 16040911047) (lf 801734195516096532) (lf 16040911047) (lf 16040911047)) (node (lf 3260747) (lf 135254024044626) (lf 3260747) (lf 3260747))) (node (node (lf 97318524477583) (lf 7896107275837910876200) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405532717199) (lf 14093533192) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846348531) (lf 747682203089272858) (lf 16846348531) (lf 16846348531)) (lf 5829855753602429288464)) (node (node (lf 93696104730989123407855638) (lf 111055640731656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 945847186716147724) (lf 119311441649815) (lf 119311441649815)) (node (lf 1702428837122097210) (lf 1107994367903711268) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 6198808653873847435288)))) (node (node (node (node (lf 614415) (lf 6641584554839210524696) (lf 614415) (lf 614415)) (node (lf 9076626847213796245654) (lf 115459526115340) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401625) (lf 1107994367903711244) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658288700) (lf 1126029657402867748) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 118759605141657) (lf 7600842270470639566876) (lf 118759605141657) (lf 118759605141657)) (node (lf 12685058205) (lf 1157518573862993958) (lf 12685058205) (lf 12685058205)) (node (lf 16980353181) (lf 97866064740366) (lf 16980353181) (lf 16980353181)) (node (lf 3391773) (lf 115460666966066) (lf 3391773) (lf 3391773))) (node (node (lf 161631833489447) (lf 9150404802561591132190) (lf 161631833489447) (lf 161631833489447)) (node (lf 14027399367) (lf 93461307228168) (lf 14027399367) (lf 14027399367)) (node (lf 139104127639757) (lf 16778215444) (lf 139104127639757) (lf 139104127639757)) (lf 3440993)) (node (node (lf 7583703087) (lf 7896026214343152943150) (lf 7583703087) (lf 7583703087)) (node (lf 14027432137) (lf 765690004797243404) (lf 14027432137) (lf 14027432137)) (node (lf 1135043461982863540) (lf 9076743924857162055706) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 8855139796094808195088))) (node (node (node (lf 5301985295) (lf 9150404799263056248856) (lf 5301985295) (lf 5301985295)) (node (lf 16711622825) (lf 909815644944941070) (lf 16711622825) (lf 16711622825)) (node (lf 1794139) (lf 16509747212) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186097745982) (lf 8781559997477323096102) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 981886983952629915) (lf 9150422815860589019164) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325087) (lf 891810593559330866) (lf 12819325087) (lf 12819325087)) (node (lf 17114587351) (lf 8781713106670514438158) (lf 17114587351) (lf 17114587351)) (node (lf 3326247) (lf 130855172161606) (lf 3326247) (lf 3326247))) (node (node (lf 101166882300070) (lf 7896134291938117009438) (lf 101166882300070) (lf 101166882300070)) (node (lf 12249124504285802504266) (lf 801734195516096520) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 140203907735759) (lf 9002758787979561713686) (lf 140203907735759) (lf 140203907735759)) (lf 3309943)) (node (node (lf 168229171789875) (lf 8855401025763917086774) (lf 168229171789875) (lf 168229171789875)) (node (lf 133055269994707) (lf 891795194289242124) (lf 133055269994707) (lf 133055269994707)) (node (lf 140204310421719) (lf 1071947978161569828) (lf 140204310421719) (lf 140204310421719)) (lf 9297915697060171284496))) (node (node (node (lf 114359947894926) (lf 9298122867041077215256) (lf 114359947894926) (lf 114359947894926)) (node (lf 103916399583387) (lf 88520752660502) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245066907) (lf 7453160223793056235534) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105599) (lf 8781451913285289263146) (lf 2105599) (lf 2105599))) (node (node (lf 34636696870935) (lf 8855401011470265925660) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564849) (lf 1071972170840522834) (lf 1564849) (lf 1564849)) (node (lf 1777873) (lf 108856349065236) (lf 1777873) (lf 1777873)) (node (lf 3473729) (lf 9003074068540780544074) (lf 3473729) (lf 3473729))) (node (node (lf 130304812884139) (lf 7379508369780556333096) (lf 130304812884139) (lf 130304812884139)) (node (lf 61028197523471) (lf 13288128520) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192107217) (lf 9076707893861119770646) (lf 132507192107217) (lf 132507192107217)) (lf 3391869)) (node (node (lf 134702591025331) (lf 7896161339924160348238) (lf 134702591025331) (lf 134702591025331)) (node (lf 1098999269854716114) (lf 108856349065228) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775554745) (lf 11945787428) (lf 136905775554745) (lf 136905775554745)) (lf 7822320286348798918672))) (node (node (node (lf 1252047979033116695) (lf 9297870667660967264284) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 9224227824150619963546) (lf 891801247240732698) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389369947) (lf 9529753614) (lf 8389369947) (lf 8389369947)) (node (lf 3522833) (lf 130853293113386) (lf 3522833) (lf 3522833))) (node (node (lf 8191210140627843104918) (lf 6715398556030482104350) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1468220762757857351) (lf 129749619933192) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15503777959) (lf 11408850964) (lf 15503777959) (lf 15503777959)) (node (lf 3227987) (lf 9076897078030818508882) (lf 3227987) (lf 3227987))) (node (node (lf 96218744414351) (lf 9298086847040151207976) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125297862) (lf 1126015363751493640) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315699) (lf 909811792090529818) (lf 16846315699) (lf 16846315699)) (lf 7379382255796850196496)) (node (node (lf 135802102669491) (lf 1318920) (lf 135802102669491) (lf 135802102669491)) (node (lf 122609976631447) (lf 1098969576328445964) (lf 122609976631447) (lf 122609976631447)) (node (lf 139105067032763) (lf 1062960569982205988) (lf 139105067032763) (lf 139105067032763)) (lf 7379400274593406222360))))) (node (node (node (node (node (lf 40133852274697) (lf 6420178589958019465240) (lf 40133852274697) (lf 40133852274697)) (node (lf 105015642841239) (lf 88520215609356) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976533143) (lf 1062942977795899404) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372081034555501134010) (lf 14093533220) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 117659959230615) (lf 7822176177757792567324) (lf 117659959230615) (lf 117659959230615)) (node (lf 4094124061) (lf 1071945232335880218) (lf 4094124061) (lf 4094124061)) (node (lf 8389369933) (lf 1125977980355772430) (lf 8389369933) (lf 8389369933)) (node (lf 3227927) (lf 9076861027243566923818) (lf 3227927) (lf 3227927))) (node (node (lf 270365) (lf 8855220868584682405918) (lf 270365) (lf 270365)) (node (lf 127007486189767) (lf 163848) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906726059) (lf 13288128532) (lf 15906726059) (lf 15906726059)) (node (lf 3391829) (lf 137454792163436) (lf 3391829) (lf 3391829))) (node (node (lf 131404458746023) (lf 9371927866530652176424) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092016033906830) (lf 1071986461069115400) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528305913909) (lf 1098962979258662938) (lf 66528305913909) (lf 66528305913909)) (lf 5829873768000938803216))) (node (node (node (lf 5167620109) (lf 7895981166252251250712) (lf 5167620109) (lf 5167620109)) (node (lf 3825639449) (lf 134151224066060) (lf 3825639449) (lf 3825639449)) (node (lf 8120901657) (lf 1098989367538040844) (lf 8120901657) (lf 8120901657)) (node (lf 139105067180221) (lf 1126035154961088548) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3959660571) (lf 8043591149838238384156) (lf 3959660571) (lf 3959660571)) (node (lf 4228341815) (lf 11141390374) (lf 4228341815) (lf 4228341815)) (node (lf 6376087583) (lf 8707773007988211138574) (lf 6376087583) (lf 6376087583)) (node (lf 3490079) (lf 134152364916786) (lf 3490079) (lf 3490079))) (node (node (lf 1035927981531660455) (lf 7600896314765679738910) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1486237360290627659) (lf 294920) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1135039063399416012) (lf 909809593067274262) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3211631)) (node (node (lf 11879702697) (lf 8855337970971087274030) (lf 11879702697) (lf 11879702697)) (node (lf 16174948497) (lf 1098956382188716044) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511255) (lf 137449289236506) (lf 69827109511255) (lf 69827109511255)) (lf 6715326490739862650896))) (node (node (node (lf 113261375783055) (lf 7600959361861928157208) (lf 113261375783055) (lf 113261375783055)) (node (lf 67624059232283) (lf 1107974028549603342) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626072694859) (lf 1099009158747635724) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578824415) (lf 9076743931454231822374) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 51129237069845) (lf 7896107269240841109532) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819226783) (lf 1107983375673507890) (lf 12819226783) (lf 12819226783)) (node (lf 761945) (lf 765694402843820052) (lf 761945) (lf 761945)) (node (lf 3277107) (lf 9076861042636729712710) (lf 3277107) (lf 3277107))) (node (node (lf 129205167038635) (lf 8855401012569777553438) (lf 129205167038635) (lf 129205167038635)) (node (lf 15906480331) (lf 1107978974740693000) (lf 15906480331) (lf 15906480331)) (node (lf 140203773452463) (lf 93468555034646) (lf 140203773452463) (lf 140203773452463)) (lf 3473785)) (node (node (lf 102266796671155) (lf 8043708259921224646714) (lf 102266796671155) (lf 102266796671155)) (node (lf 51132995624981) (lf 1107967979624251404) (lf 51132995624981) (lf 51132995624981)) (node (lf 9372063017957968363734) (lf 891806189405683748) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 7600842263873569800208))) (node (node (node (lf 1243022086335823893) (lf 6641539521041959993372) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 138001528610995) (lf 909815645481811990) (lf 138001528610995) (lf 138001528610995)) (node (lf 120410684874907) (lf 6272586617472006963214) (lf 120410684874907) (lf 120410684874907)) (node (lf 3252619) (lf 111062083518506) (lf 3252619) (lf 3252619))) (node (node (lf 86441664369572614550798350) (lf 9298140883638609985564) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515697) (lf 16510099574) (lf 1515697) (lf 1515697)) (node (lf 1990887) (lf 130849265975316) (lf 1990887) (lf 1990887)) (node (lf 3211591) (lf 9224444004624952574026) (lf 3211591) (lf 3211591))) (node (node (lf 1433647) (lf 9371756729744811786280) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 945866977925742600) (lf 114912858267791) (lf 114912858267791)) (node (lf 9445818464107209818288) (lf 129752439291926) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3539325)) (node (node (lf 134153036538034) (lf 10805583892) (lf 134153036538034) (lf 134153036538034)) (node (lf 65426781003799) (lf 130849265975308) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153058410180837560) (lf 1125997771565187108) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 7896161305839299887120)))) (node (node (node (node (lf 1188989886728962057) (lf 7600770210677578252312) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 105015642742935) (lf 10804822028) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571222) (lf 909824986230177804) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372076526007534436538) (lf 15838576676) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 31337759301641) (lf 6862963500321660567580) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389107757) (lf 93469293232164) (lf 8389107757) (lf 8389107757)) (node (lf 16980353243) (lf 8707610878401625505806) (lf 16980353243) (lf 16980353243)) (node (lf 3375385) (lf 108863597101106) (lf 3375385) (lf 3375385))) (node (node (lf 1319069) (lf 6863008537417445982238) (lf 1319069) (lf 1319069)) (node (lf 117661570236615) (lf 945838390622994440) (lf 117661570236615) (lf 117661570236615)) (node (lf 16846250187) (lf 1071967769371164692) (lf 16846250187) (lf 16846250187)) (node (lf 3359063) (lf 135256305746036) (lf 3359063) (lf 3359063))) (node (node (lf 8781442908838841073806) (lf 9297978762848117375020) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436448785) (lf 1126034055449444360) (lf 5436448785) (lf 5436448785)) (node (lf 139104664576213) (lf 91269800181786) (lf 139104664576213) (lf 139104664576213)) (lf 6715317483540607893520))) (node (node (node (lf 42334217805837) (lf 7895990173451506008088) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639145) (lf 725162012908371982) (lf 12416639145) (lf 12416639145)) (node (lf 14564384921) (lf 1062964968028782604) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513900345000124) (lf 93469628776486) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6107160603) (lf 9297978754052024352796) (lf 6107160603) (lf 6107160603)) (node (lf 4228309023) (lf 1125991177113255974) (lf 4228309023) (lf 4228309023)) (node (lf 8523604047) (lf 9076743918260092289038) (lf 8523604047) (lf 8523604047)) (node (lf 3227941) (lf 9076897060438632464434) (lf 3227941) (lf 3227941))) (node (node (lf 1384489) (lf 8855274911780210950174) (lf 1384489) (lf 1384489)) (node (lf 1053962173398221003) (lf 801731996492808200) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1957999) (lf 1098960780235407382) (lf 1957999) (lf 1957999)) (lf 3457393)) (node (node (lf 11879686289) (lf 8043618184630142189620) (lf 11879686289) (lf 11879686289)) (node (lf 185823237144659) (lf 111055640625164) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204444672243) (lf 765703198936973348) (lf 140204444672243) (lf 140204444672243)) (lf 7895918111459421437968))) (node (node (node (lf 44531361898505) (lf 9298059816646293913624) (lf 44531361898505) (lf 44531361898505)) (node (lf 67623924949019) (lf 91270269943828) (lf 67623924949019) (lf 67623924949019)) (node (lf 104576584825608357357895706) (lf 78067741655054) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445881521099733975230) (lf 135251071254566) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 85837127663781805736280084) (lf 8043699236229295472668) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516153) (lf 1071965573770756166) (lf 516153) (lf 516153)) (node (lf 1827037) (lf 1107967979624251412) (lf 1827037) (lf 1827037)) (node (lf 3359031) (lf 9076743951245441122378) (lf 3359031) (lf 3359031))) (node (node (lf 128654538801323) (lf 9150566932148176764958) (lf 128654538801323) (lf 128654538801323)) (node (lf 1062970472298815690) (lf 945853783786012680) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 8855513644349823500462) (lf 9076563778673043652630) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3195259)) (node (node (lf 1482805) (lf 9150566947541339553850) (lf 1482805) (lf 1482805)) (node (lf 14564368595) (lf 801725399422943244) (lf 14564368595) (lf 14564368595)) (node (lf 9372063017957162926262) (lf 1062942977795899428) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 9371756716550672252944))) (node (node (node (lf 30238650343447) (lf 7526983236581629083676) (lf 30238650343447) (lf 30238650343447)) (node (lf 102816351084699) (lf 1062938032812687382) (lf 102816351084699) (lf 102816351084699)) (node (lf 8191345281055680184474) (lf 8781343811501069385742) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3514795) (lf 9224281857446180896810) (lf 3514795) (lf 3514795))) (node (node (lf 122606218076311) (lf 7379454321087469649950) (lf 122606218076311) (lf 122606218076311)) (node (lf 14295867593) (lf 1108016361022341230) (lf 14295867593) (lf 14295867593)) (node (lf 892965) (lf 1062940778772611092) (lf 892965) (lf 892965)) (node (lf 3342663) (lf 129756465823826) (lf 3342663) (lf 3342663))) (node (node (lf 61026049777679) (lf 7822257249148155150376) (lf 61026049777679) (lf 61026049777679)) (node (lf 113813078204559) (lf 1098989367538040840) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332147) (lf 137449020801046) (lf 16846332147) (lf 16846332147)) (lf 3506559)) (node (node (lf 65424633258023) (lf 91270269943816) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415315) (lf 765703198936973324) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727731871803) (lf 1062958370958917668) (lf 68727731871803) (lf 68727731871803)) (lf 9298122862643030704144)))) (node (node (node (node (lf 614413) (lf 8855148807692109463576) (lf 614413) (lf 614413)) (node (lf 7010591510958326464662) (lf 97867339808780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 13288128524) (lf 1777753) (lf 1777753)) (node (lf 68727732019261) (lf 16778215460) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 119309428007063) (lf 6715398554930970476572) (lf 119309428007063) (lf 119309428007063)) (node (lf 12685107357) (lf 2105380) (lf 12685107357) (lf 12685107357)) (node (lf 14832803997) (lf 7748398200965493506062) (lf 14832803997) (lf 14832803997)) (node (lf 3490073) (lf 8781560004074392862770) (lf 3490073) (lf 3490073))) (node (node (lf 1368103) (lf 7896026205547059920926) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 891797393312530440) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 15838576660) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 9076897092324469669996) (lf 3318163) (lf 3318163))) (node (node (lf 1450033) (lf 9298122878036193493036) (lf 1450033) (lf 1450033)) (node (lf 14027448521) (lf 693632409685573644) (lf 14027448521) (lf 14027448521)) (node (lf 136905641074869) (lf 108861986488346) (lf 136905641074869) (lf 136905641074869)) (lf 7822122127965194256400))) (node (node (node (lf 43433863553039) (lf 7822239225953552613400) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416622745) (lf 765700456868823054) (lf 12416622745) (lf 12416622745)) (node (lf 16711885001) (lf 15838576652) (lf 16711885001) (lf 16711885001)) (node (lf 69827243729007) (lf 9076689888258703278118) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 120409073901723) (lf 7896044218846057807900) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341855) (lf 1062942981353209898) (lf 8523341855) (lf 8523341855)) (node (lf 17114587355) (lf 134149948997646) (lf 17114587355) (lf 17114587355)) (node (lf 3227943) (lf 9002920943954426413126) (lf 3227943) (lf 3227943))) (node (node (lf 101166882300070) (lf 7600977379558972555294) (lf 101166882300070) (lf 101166882300070)) (node (lf 128657491869899) (lf 1062940778772611080) (lf 128657491869899) (lf 128657491869899)) (node (lf 1648386740299874350) (lf 7748380190965030502422) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3211639)) (node (node (lf 16174686353) (lf 7896134305132256542774) (lf 16174686353) (lf 16174686353)) (node (lf 133605361377491) (lf 82465788182540) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775440087) (lf 945847186716147748) (lf 136905775440087) (lf 136905775440087)) (lf 7600815242275805528080))) (node (node (node (lf 82209907429036952849072136) (lf 8855392002071987912728) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 103916399648939) (lf 1318932) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733373595) (lf 5682272792713718054926) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056893) (lf 7453286339975785627690) (lf 1056893) (lf 1056893))) (node (node (lf 120958896832669) (lf 7896161312436369653788) (lf 120958896832669) (lf 120958896832669)) (node (lf 96718788214909369626001440) (lf 1071967772794011722) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810649) (lf 91262015537172) (lf 1810649) (lf 1810649)) (node (lf 3375425) (lf 135253487173706) (lf 3375425) (lf 3375425))) (node (node (lf 59926403915789) (lf 7600842277067709333544) (lf 59926403915789) (lf 59926403915789)) (node (lf 43435743043599) (lf 1125997771565187080) (lf 43435743043599) (lf 43435743043599)) (node (lf 111225898279995991998988336) (lf 111060741341206) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3309947)) (node (node (lf 64324987412501) (lf 8855392028460266979400) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443416787) (lf 91262015537164) (lf 16443416787) (lf 16443416787)) (node (lf 13872528070710259286072) (lf 1125993373518610468) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 7896026197850478526480))) (node (node (node (lf 1252030385236410391) (lf 8043492070646436053020) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 7010609527555859234970) (lf 747686059164614682) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956382669815962) (lf 891790796242845710) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440913) (lf 9076743933653255077930) (lf 3440913) (lf 3440913))) (node (node (lf 122606218043535) (lf 6862963501421172195358) (lf 122606218043535) (lf 122606218043535)) (node (lf 14228750536) (lf 111055640559624) (lf 14228750536) (lf 14228750536)) (node (lf 16040911015) (lf 891806189405683732) (lf 16040911015) (lf 16040911015)) (node (lf 3391821) (lf 137453047332946) (lf 3391821) (lf 3391821))) (node (node (lf 131403519221927) (lf 8855337967672552390696) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609439662223) (lf 1071972167417741320) (lf 122609439662223) (lf 122609439662223)) (node (lf 16577880275) (lf 765696601867190298) (lf 16577880275) (lf 16577880275)) (lf 6198790635077291409424)) (node (node (lf 93696104730989123407757334) (lf 111061479538696) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415255) (lf 11140382732) (lf 135804250415255) (lf 135804250415255)) (node (lf 1702429936633724986) (lf 1126008766681628708) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 6641530511643681980440)))) (node (node (node (node (lf 352283) (lf 6715371531134182948888) (lf 352283) (lf 352283)) (node (lf 9076653869361651826838) (lf 141301337702412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385289) (lf 945866977925742604) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792889672121417788) (lf 1099009158747635748) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269787) (lf 7895990175650529263644) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 801732003941990438) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 8707664921597154050062) (lf 1826911) (lf 1826911)) (node (lf 3473693) (lf 9002956961756329164850) (lf 3473693) (lf 3473693))) (node (node (lf 161631833538599) (lf 9297978755151535980574) (lf 161631833538599) (lf 161631833538599)) (node (lf 14564270279) (lf 97859890610184) (lf 14564270279) (lf 14564270279)) (node (lf 139104396091597) (lf 747680004066017302) (lf 139104396091597) (lf 139104396091597)) (lf 3473761)) (node (node (lf 3288702993) (lf 9371765740242601426990) (lf 3288702993) (lf 3288702993)) (node (lf 16174948557) (lf 909805195020582924) (lf 16174948557) (lf 16174948557)) (node (lf 1117027414004367540) (lf 129752707727386) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 9297861653864642740240))) (node (node (node (lf 43433863667727) (lf 9297978751853001097240) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622809) (lf 945844441963970574) (lf 16711622809) (lf 16711622809)) (node (lf 67626206978075) (lf 16778215436) (lf 67626206978075) (lf 67626206978075)) (node (lf 115457138711701987074490430) (lf 9002920926362240368678) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 119859250954395) (lf 9297996768450533867548) (lf 119859250954395) (lf 119859250954395)) (node (lf 17114325179) (lf 909824992068845618) (lf 17114325179) (lf 17114325179)) (node (lf 14967038111) (lf 9003074035555431710734) (lf 14967038111) (lf 14967038111)) (node (lf 3424553) (lf 134153707094086) (lf 3424553) (lf 3424553))) (node (node (lf 12349472937) (lf 8043708244528061857822) (lf 12349472937) (lf 12349472937)) (node (lf 100344827939109294114947084) (lf 909820588183601160) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203907735727) (lf 9076545764274534137878) (lf 140203907735727) (lf 140203907735727)) (lf 3342711)) (node (node (lf 168229171806259) (lf 9371909859828724056118) (lf 168229171806259) (lf 168229171806259)) (node (lf 133055538430163) (lf 909809593067159564) (lf 133055538430163) (lf 133055538430163)) (node (lf 140204310323415) (lf 1098969576328445988) (lf 140204310323415) (lf 140204310323415)) (lf 6420241635954756255760))) (node (node (node (lf 114361021759633) (lf 9371909843336049639448) (lf 114361021759633) (lf 114361021759633)) (node (lf 138001394393259) (lf 747686058896179222) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003676356811) (lf 7748308128972945932302) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105597) (lf 9224173771055123808298) (lf 2105597) (lf 2105597))) (node (node (lf 52228882915351) (lf 9298122869240100470812) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564833) (lf 1108000967859552338) (lf 1564833) (lf 1564833)) (node (lf 1777825) (lf 111055640756244) (lf 1777825) (lf 1777825)) (node (lf 3506497) (lf 9076861044835752968266) (lf 3506497) (lf 3506497))) (node (node (lf 103365905588394) (lf 7822230227550390878248) (lf 103365905588394) (lf 103365905588394)) (node (lf 114912858300615) (lf 1062958370958917640) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192107185) (lf 9224281846451064619030) (lf 132507192107185) (lf 132507192107185)) (lf 3416479)) (node (node (lf 134702859460787) (lf 9298122900026426048596) (lf 134702859460787) (lf 134702859460787)) (node (lf 1761367) (lf 111055640756236) (lf 1761367) (lf 1761367)) (node (lf 136905641107641) (lf 1062947375842476068) (lf 136905641107641) (lf 136905641107641)) (lf 7896107262643771342864))) (node (node (node (lf 118209782210711) (lf 9371657643955939688476) (lf 118209782210711) (lf 118209782210711)) (node (lf 9224218816401005428890) (lf 909815645750247450) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241869853) (lf 1062927584633061390) (lf 6241869853) (lf 6241869853)) (node (lf 3178773) (lf 134151828045866) (lf 3178773) (lf 3178773))) (node (node (lf 8191210140627843104910) (lf 7600842271570151194654) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 179225630408775) (lf 135247849160712) (lf 179225630408775) (lf 179225630408775)) (node (lf 1108016365720617126) (lf 1071950177184858132) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277139) (lf 9224471030620763357266) (lf 3277139) (lf 3277139))) (node (node (lf 131403384971431) (lf 7896161319033439420456) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191291231262545068174) (lf 15838576648) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16309182643) (lf 945840589646364698) (lf 16309182643) (lf 16309182643)) (lf 7600743184681767469072)) (node (node (lf 101717107859607) (lf 130852689133576) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 1107976775717404684) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204578857147) (lf 1071967769371164708) (lf 140204578857147) (lf 140204578857147)) (lf 7895909108658213191704))))) (node (node (node (node (node (lf 40134926016521) (lf 6715326495137909162008) (lf 40134926016521) (lf 40134926016521)) (node (lf 100617327796375) (lf 10804690956) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 1071950177184858124) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372081034555501002938) (lf 1071972167417741348) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 117659959279767) (lf 7895963154052764991516) (lf 117659959279767) (lf 117659959279767)) (node (lf 8389107771) (lf 1098966830100152346) (lf 8389107771) (lf 8389107771)) (node (lf 8389369885) (lf 7453232281387094294542) (lf 8389369885) (lf 8389369885)) (node (lf 3277079) (lf 9076870034442821681194) (lf 3277079) (lf 3277079))) (node (node (lf 270361) (lf 6862999530218191224862) (lf 270361) (lf 270361)) (node (lf 127008023060679) (lf 135247849226248) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846282987) (lf 1098987168514752532) (lf 16846282987) (lf 16846282987)) (node (lf 3424597) (lf 134156391448686) (lf 3424597) (lf 3424597))) (node (node (lf 131403384938639) (lf 9298239969427482083368) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 1108015258624950280) (lf 1712209) (lf 1712209)) (node (lf 8389566517) (lf 1107970178647621658) (lf 8389566517) (lf 8389566517)) (lf 6198808649475800924176))) (node (node (node (lf 24740957921293) (lf 6715398552731947221016) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825541145) (lf 135250735710220) (lf 3825541145) (lf 3825541145)) (node (lf 14564384981) (lf 1107996566926999564) (lf 14564384981) (lf 14564384981)) (node (lf 139104664527069) (lf 7305676356389798494246) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6107144219) (lf 6863008536317934354460) (lf 6107144219) (lf 6107144219)) (node (lf 4228341807) (lf 1062940782329954342) (lf 4228341807) (lf 4228341807)) (node (lf 6376054863) (lf 9002920913168100835342) (lf 6376054863) (lf 6376054863)) (node (lf 3522847) (lf 135251876560946) (lf 3522847) (lf 3522847))) (node (node (lf 126455515512999) (lf 7822257243650597011486) (lf 126455515512999) (lf 126455515512999)) (node (lf 120410416455883) (lf 130849265975304) (lf 120410416455883) (lf 120410416455883)) (node (lf 1135039063399415980) (lf 945838390623109142) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3244399)) (node (node (lf 11879702673) (lf 7822347324439237607470) (lf 11879702673) (lf 11879702673)) (node (lf 8855378520966094717072) (lf 84664140333068) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1684415537923153974) (lf 9003074042152501477402) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 6862900443329807499280))) (node (node (node (lf 927837191354318991) (lf 7822320290746845429784) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 67624193450011) (lf 1125988427059118094) (lf 67624193450011) (lf 67624193450011)) (node (lf 50033349713947) (lf 1108016358136594444) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578824383) (lf 129753513033766) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 33537051025421) (lf 8855337961075482624028) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325167) (lf 909835987185123398) (lf 17114325167) (lf 17114325167)) (node (lf 1056857) (lf 909809593067159572) (lf 1056857) (lf 1056857)) (node (lf 3309875) (lf 115462277578826) (lf 3309875) (lf 3309875))) (node (node (lf 129205167055019) (lf 9298122870339612098590) (lf 129205167055019) (lf 129205167055019)) (node (lf 130306960629963) (lf 1125993373518610440) (lf 130306960629963) (lf 130306960629963)) (node (lf 140203773255855) (lf 8707628897198181531670) (lf 140203773255855) (lf 140203773255855)) (lf 3506553)) (node (node (lf 133053122248883) (lf 8043735281518988918842) (lf 133053122248883) (lf 133053122248883)) (node (lf 64327135158293) (lf 84664811470860) (lf 64327135158293) (lf 64327135158293)) (node (lf 9372063017957968363702) (lf 909820588183601188) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 7822203192758487072784))) (node (node (node (lf 1243039680132481045) (lf 6715326497336932417564) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 105015911211163) (lf 945844442500841494) (lf 105015911211163) (lf 105015911211163)) (node (lf 138003407855771) (lf 7305604285601620901902) (lf 138003407855771) (lf 138003407855771)) (node (lf 3350935) (lf 8707773023381373927466) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614550765582) (lf 9371927859933582409756) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515681) (lf 16778535034) (lf 1515681) (lf 1515681)) (node (lf 1990891) (lf 134148203511828) (lf 1990891) (lf 1990891)) (node (lf 3227975) (lf 9076897073632771997770) (lf 3227975) (lf 3227975))) (node (node (lf 25841409253391) (lf 7379517376979811090472) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967695) (lf 13556596744) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153054011731607728) (lf 130851950936086) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3359103)) (node (node (lf 134153036562613) (lf 137449759055994) (lf 134153036562613) (lf 134153036562613)) (node (lf 65426780905495) (lf 134148203511820) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056315) (lf 909835981346619428) (lf 2056315) (lf 2056315)) (lf 8855391997673941401616)))) (node (node (node (node (lf 122893) (lf 7822131139562495524888) (lf 122893) (lf 122893)) (node (lf 135802505322663) (lf 17247272972) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076770979996205891734) (lf 11945787404) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072701) (lf 15972810788) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107210772) (lf 7895981168451274506268) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107741) (lf 111055640756257) (lf 8389107741) (lf 8389107741)) (node (lf 14832853149) (lf 9002758783581515202574) (lf 14832853149) (lf 14832853149)) (node (lf 3408153) (lf 9002902918560800620594) (lf 3408153) (lf 3408153))) (node (node (lf 1319065) (lf 7379517371482252951582) (lf 1319065) (lf 1319065)) (node (lf 126457663258823) (lf 10066509832) (lf 126457663258823) (lf 126457663258823)) (node (lf 16846250155) (lf 1107996566926999572) (lf 16846250155) (lf 16846250155)) (node (lf 3424599) (lf 137455329034356) (lf 3424599) (lf 3424599))) (node (node (lf 8781505959783715651726) (lf 8043618180232095678508) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436416017) (lf 1126035154961088520) (lf 5436416017) (lf 5436416017)) (node (lf 139104664576181) (lf 9076545766473557393434) (lf 139104664576181) (lf 139104664576181)) (lf 6862891436130552741904))) (node (node (node (lf 1171471) (lf 9371756720948718764056) (lf 1171471) (lf 1171471)) (node (lf 12416639129) (lf 725164211931660302) (lf 12416639129) (lf 12416639129)) (node (lf 14564368585) (lf 1071972167417741324) (lf 14564368585) (lf 14564368585)) (node (lf 9445872513899808129212) (lf 97867675353126) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 50031738740763) (lf 7527109337371195686940) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341879) (lf 891806195512819754) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 9224317870850037137422) (lf 8523603999) (lf 8523603999)) (node (lf 3309861) (lf 111063962566726) (lf 3309861) (lf 3309861))) (node (node (lf 22542605918217) (lf 9150422816960100646942) (lf 22542605918217) (lf 22542605918217)) (node (lf 119860593524939) (lf 891803990382395400) (lf 119860593524939) (lf 119860593524939)) (node (lf 69826572574799) (lf 1107967979624366102) (lf 69826572574799) (lf 69826572574799)) (lf 3482023)) (node (node (lf 16174686381) (lf 8043744285419708792884) (lf 16174686381) (lf 16174686381)) (node (lf 185823505580115) (lf 115454224007180) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204444672231) (lf 801731996492808228) (lf 140204444672231) (lf 140204444672231)) (lf 8043492064049366286352))) (node (node (node (lf 44531361882121) (lf 7896134288639582126104) (lf 44531361882121) (lf 44531361882121)) (node (lf 67623924883483) (lf 141298384551956) (lf 67623924883483) (lf 67623924883483)) (node (lf 121510733439179) (lf 909805195020632078) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445881521099197104318) (lf 137450094542886) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 85837127663781805736280076) (lf 7896134290838605381660) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516145) (lf 945866983227408458) (lf 516145) (lf 516145)) (node (lf 1827033) (lf 84664811470868) (lf 1827033) (lf 1827033)) (node (lf 3359035) (lf 129755928952906) (lf 3359035) (lf 3359035))) (node (node (lf 128655344107691) (lf 9298140884738121613342) (lf 128655344107691) (lf 128655344107691)) (node (lf 1695823) (lf 11945787400) (lf 1695823) (lf 1695823)) (node (lf 9372026984762365821102) (lf 9224137731262988501014) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3219847)) (node (node (lf 33538661834773) (lf 9298140900131284402234) (lf 33538661834773) (lf 33538661834773)) (node (lf 134704738771155) (lf 909811792090447884) (lf 134704738771155) (lf 134704738771155)) (node (lf 9372058511608756486326) (lf 1071950177184858148) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 7379517363785671557136))) (node (node (node (lf 47830836387863) (lf 7600770212876601507868) (lf 47830836387863) (lf 47830836387863)) (node (lf 138001260109995) (lf 1107974029086474262) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029675162) (lf 9224065669270903930894) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3547567) (lf 115460130095146) (lf 3547567) (lf 3547567))) (node (node (lf 105014032031887) (lf 7895963155152276619294) (lf 105014032031887) (lf 105014032031887)) (node (lf 1679561) (lf 2416017416) (lf 1679561) (lf 1679561)) (node (lf 958501) (lf 1098969576328445972) (lf 958501) (lf 958501)) (node (lf 3457353) (lf 130855977467986) (lf 3457353) (lf 3457353))) (node (node (lf 97318524510375) (lf 8043618178033072422952) (lf 97318524510375) (lf 97318524510375)) (node (lf 131406606491851) (lf 1107996566926999560) (lf 131406606491851) (lf 131406606491851)) (node (lf 16443662547) (lf 9003074039953478221846) (lf 16443662547) (lf 16443662547)) (lf 3539327)) (node (node (lf 65424633258007) (lf 97867339808776) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748119) (lf 891803990382395404) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827243499579) (lf 1071965570347876388) (lf 69827243499579) (lf 69827243499579)) (lf 9372080975723843518480)))) (node (node (node (node (lf 221199) (lf 9297870665461944008728) (lf 221199) (lf 221199)) (node (lf 9076653869361651925158) (lf 108862456250380) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401685) (lf 1062958370958917644) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658419804) (lf 1071986461069115428) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 118757994471574) (lf 6862972507520915324956) (lf 118757994471574) (lf 118757994471574)) (node (lf 16980091067) (lf 134151224066084) (lf 16980091067) (lf 16980091067)) (node (lf 16980353229) (lf 93468018163726) (lf 16980353229) (lf 16980353229)) (node (lf 3522841) (lf 9002920932959310135346) (lf 3522841) (lf 3522841))) (node (node (lf 30239724216359) (lf 8043600158137004769310) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101460473106039095304) (lf 10334978056) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 8389533805) (lf 16375513108) (lf 8389533805) (lf 8389533805)) (node (lf 3375457) (lf 9224471044914414518380) (lf 3375457) (lf 3375457))) (node (node (lf 3288719405) (lf 7600878309163263246382) (lf 3288719405) (lf 3288719405)) (node (lf 16174948559) (lf 78067741605900) (lf 16174948559) (lf 16174948559)) (node (lf 139104664330421) (lf 111061009776666) (lf 139104664330421) (lf 139104664330421)) (lf 7895909104260166680592))) (node (node (node (lf 3154370575) (lf 7896026202248525037592) (lf 3154370575) (lf 3154370575)) (node (lf 16711622837) (lf 801729253887852558) (lf 16711622837) (lf 16711622837)) (node (lf 14564270233) (lf 15972810764) (lf 14564270233) (lf 14564270233)) (node (lf 69826975227999) (lf 7748542329347709157414) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 102265185861787) (lf 8043618171436002656284) (lf 102265185861787) (lf 102265185861787)) (node (lf 12819325111) (lf 1071950180607967274) (lf 12819325111) (lf 12819325111)) (node (lf 14967070879) (lf 135249460641806) (lf 14967070879) (lf 14967070879)) (node (lf 3260711) (lf 115462009143366) (lf 3260711) (lf 3260711))) (node (node (lf 11812544678) (lf 8043699237328807100446) (lf 11812544678) (lf 11812544678)) (node (lf 1679437) (lf 1071947978161569800) (lf 1679437) (lf 1679437)) (node (lf 140203907735783) (lf 91269531746326) (lf 140203907735783) (lf 140203907735783)) (lf 3252619)) (node (node (lf 1466419) (lf 7896161326730020814902) (lf 1466419) (lf 1466419)) (node (lf 1089990970954121427) (lf 747680004065902604) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 136905775440055) (lf 11140382756) (lf 136905775440055) (lf 136905775440055)) (lf 7822176171160722800656))) (node (node (node (lf 82209907429036952849055752) (lf 8043744270026546003992) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 103916399648923) (lf 137449758998548) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245066955) (lf 675618011847245838) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056889) (lf 7748434245155675324458) (lf 1056889) (lf 1056889))) (node (node (lf 1302559) (lf 8043735265026314502172) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 1107996569813041226) (lf 1564861) (lf 1564861)) (node (lf 1810641) (lf 93461307228180) (lf 1810641) (lf 1810641)) (node (lf 3408193) (lf 137452510462026) (lf 3408193) (lf 3408193))) (node (node (lf 90673421238059478307651596) (lf 7822203205952626606120) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 61028197556239) (lf 909835981346619400) (lf 61028197556239) (lf 61028197556239)) (node (lf 13577380161132323012656) (lf 8707773012386257649686) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3342715)) (node (node (lf 64324987297813) (lf 9298113886230101524552) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443449557) (lf 93461307228172) (lf 16443449557) (lf 16443449557)) (node (lf 13872528070710125068344) (lf 891810587452260388) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 9297978747454954586128))) (node (node (node (lf 1252047977422454807) (lf 8855148809891132719132) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 9224227824150620029098) (lf 765700457674129434) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241869909) (lf 909805195020763150) (lf 6241869909) (lf 6241869909)) (node (lf 3457297) (lf 9224317886243199926314) (lf 3457297) (lf 3457297))) (node (node (lf 7010483411371519295630) (lf 8043555122140730982430) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1630279) (lf 115454223941640) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 909820588183601172) (lf 16577781959) (lf 16577781959)) (node (lf 3162451) (lf 9003074072938827055186) (lf 3162451) (lf 3162451))) (node (node (lf 131403519221903) (lf 9298059825442386935848) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405532684431) (lf 1098993765584617480) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880243) (lf 801725399423025178) (lf 16577880243) (lf 16577880243)) (lf 6420151563962208682000)) (node (node (lf 101717107957927) (lf 111059332055048) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976631495) (lf 1062940778772611084) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204713140459) (lf 945866977925742628) (lf 140204713140459) (lf 140204713140459)) (lf 6715317487938654404632)))) (node (node (node (node (lf 614427) (lf 7379454317788934766616) (lf 614427) (lf 614427)) (node (lf 9076653868811560468630) (lf 1318924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385241) (lf 13556596748) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792886373586534460) (lf 1108016358136594468) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 2080612379) (lf 9297942725255005323292) (lf 2080612379) (lf 2080612379)) (node (lf 12684992669) (lf 891803996489564198) (lf 12684992669) (lf 12684992669)) (node (lf 6376087639) (lf 108861181181966) (lf 6376087639) (lf 6376087639)) (node (lf 3490077) (lf 9076743938051301589042) (lf 3490077) (lf 3490077))) (node (node (lf 100617059377319) (lf 9371765731446508404766) (lf 100617059377319) (lf 100617059377319)) (node (lf 118761216090310) (lf 108856349065224) (lf 118761216090310) (lf 118761216090310)) (node (lf 139104396091565) (lf 765694402843934742) (lf 139104396091565) (lf 139104396091565)) (lf 3490145)) (node (node (lf 3288670225) (lf 8043618181331607306286) (lf 3288670225) (lf 3288670225)) (node (lf 14027432081) (lf 945833992576417804) (lf 14027432081) (lf 14027432081)) (node (lf 1135041812513849524) (lf 130852219371546) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 9371648630159615164432))) (node (node (node (lf 113811198828687) (lf 9371765728147973521432) (lf 113811198828687) (lf 113811198828687)) (node (lf 9150418326558640242840) (lf 10805690382) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 52232909905947) (lf 1071986461069115404) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578889967) (lf 115459861659686) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 119859250970779) (lf 9371783744745506291740) (lf 119859250970779) (lf 119859250970779)) (node (lf 12819292335) (lf 11946696754) (lf 12819292335) (lf 12819292335)) (node (lf 17114587343) (lf 9076861011850404134926) (lf 17114587343) (lf 17114587343)) (node (lf 3457325) (lf 135253218738246) (lf 3457325) (lf 3457325))) (node (node (lf 1400875) (lf 7896161313535881281566) (lf 1400875) (lf 1400875)) (node (lf 14027432139) (lf 945849385739436040) (lf 14027432139) (lf 14027432139)) (node (lf 132507191861423) (lf 9224119716864478986262) (lf 132507191861423) (lf 132507191861423)) (lf 3408249)) (node (node (lf 102816619602099) (lf 8043681238323460374586) (lf 102816619602099) (lf 102816619602099)) (node (lf 133055538446547) (lf 10066509836) (lf 133055538446547) (lf 133055538446547)) (node (lf 140204310323383) (lf 1107976775717404708) (lf 140204310323383) (lf 140204310323383)) (lf 7600833256674315042832))) (node (node (node (lf 29139004497941) (lf 9298239960631389061144) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001394393243) (lf 765700457405693974) (lf 138001394393243) (lf 138001394393243)) (node (lf 122610245001371) (lf 82472901722126) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105593) (lf 7453376411968333201450) (lf 2105593) (lf 2105593))) (node (node (lf 34636696870927) (lf 9371909845535072895004) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548473) (lf 17248911468) (lf 1548473) (lf 1548473)) (node (lf 1712289) (lf 115454224138260) (lf 1712289) (lf 1712289)) (node (lf 3522881) (lf 9224434997425697816650) (lf 3522881) (lf 3522881))) (node (node (lf 1062952877965025450) (lf 7896017203845363302440) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 131405666967755) (lf 1071965570347876360) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057660081) (lf 115458787917846) (lf 132507057660081) (lf 132507057660081)) (lf 3441021)) (node (node (lf 103366442524850) (lf 9371909876321398472788) (lf 103366442524850) (lf 103366442524850)) (node (lf 52232641470487) (lf 115454224138252) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153058410315284696) (lf 1071954575231434788) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 7600977371862391160848))) (node (node (node (lf 100066162573463) (lf 6641584557038233780252) (lf 100066162573463) (lf 100066162573463)) (node (lf 9224227823600260169882) (lf 945844442769276954) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820749) (lf 1071934784022020110) (lf 6241820749) (lf 6241820749)) (node (lf 3195157) (lf 135251339690026) (lf 3195157) (lf 3195157))) (node (node (lf 8191210140627843072142) (lf 7822203200455068467230) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 179226167279687) (lf 78066667864072) (lf 179226167279687) (lf 179226167279687)) (node (lf 16040960235) (lf 1125993373518610452) (lf 16040960235) (lf 16040960235)) (node (lf 3293523) (lf 130857722298476) (lf 3293523) (lf 3293523))) (node (node (lf 105015105904783) (lf 9298113868637915480104) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781587041621250719886) (lf 15972810760) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9224480056519836713138) (lf 10335059994) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 7822104113566684741648)) (node (node (lf 135802102669479) (lf 134151224066056) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 801734195516096524) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204578660539) (lf 1098989367538040868) (lf 140204578660539) (lf 140204578660539)) (lf 8043483061248158040088))))) (node (node (node (node (node (lf 40134926082057) (lf 6862900447727854010392) (lf 40134926082057) (lf 40134926082057)) (node (lf 135801968418983) (lf 88520752545804) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571270) (lf 1107978974740693004) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372081034554964132026) (lf 1108000964973576228) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1253401) (lf 8043537106642709839900) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 1107974029354909722) (lf 4094074909) (lf 4094074909)) (node (lf 14832853205) (lf 7748380186566983991310) (lf 14832853205) (lf 14832853205)) (node (lf 3293463) (lf 9224443987032766529578) (lf 3293463) (lf 3293463))) (node (node (lf 270353) (lf 7822230222052832739358) (lf 270353) (lf 270353)) (node (lf 127008023109831) (lf 891795194289242120) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943819) (lf 945866977925742612) (lf 16040943819) (lf 16040943819)) (node (lf 3490133) (lf 135255903092846) (lf 3490133) (lf 3490133))) (node (node (lf 7010555477762724118670) (lf 7527055302971760164908) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436465225) (lf 1126029657402867720) (lf 5436465225) (lf 5436465225)) (node (lf 68727329169461) (lf 1125984577425539098) (lf 68727329169461) (lf 68727329169461)) (lf 6420169578360718196752))) (node (node (node (lf 42333143965709) (lf 7379481339386699038744) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639513) (lf 137449758998540) (lf 8120639513) (lf 8120639513)) (node (lf 14564384969) (lf 1126010965704917004) (lf 14564384969) (lf 14564384969)) (node (lf 139104664527037) (lf 7453250308979743342630) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 50031738724379) (lf 7896026204447548293148) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341791) (lf 1071947981584711718) (lf 4228341791) (lf 4228341791)) (node (lf 8523604055) (lf 115458251046926) (lf 8523604055) (lf 8523604055)) (node (lf 3178789) (lf 137450899849266) (lf 3178789) (lf 3178789))) (node (node (lf 126456052383911) (lf 7896044219945569435678) (lf 126456052383911) (lf 126456052383911)) (node (lf 129207314784459) (lf 135247849357320) (lf 129207314784459) (lf 129207314784459)) (node (lf 1080994218401956012) (lf 10066624534) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3285391)) (node (node (lf 16174686383) (lf 8043708253324154880046) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 2416082956) (lf 1728595) (lf 1728595)) (node (lf 1684412239320891446) (lf 9076861018447473901594) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 7526983229984559317008))) (node (node (node (lf 113261375897743) (lf 7896107267041817853976) (lf 113261375897743) (lf 113261375897743)) (node (lf 32439015923739) (lf 88520752545812) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626072694811) (lf 1126034055449444364) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445881521099734106334) (lf 130853024677926) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 51129237069837) (lf 9298059818845317169180) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325151) (lf 13288874054) (lf 17114325151) (lf 17114325151)) (node (lf 729121) (lf 945838390622994452) (lf 729121) (lf 729121)) (node (lf 3326259) (lf 8707809069770579001418) (lf 3326259) (lf 3326259))) (node (node (lf 102266259734699) (lf 9371909846634584522782) (lf 102266259734699) (lf 102266259734699)) (node (lf 15906513101) (lf 891810587452260360) (lf 15906513101) (lf 15906513101)) (node (lf 9372026984762366017742) (lf 8781415873493153955862) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3539321)) (node (node (lf 133053390684339) (lf 8043744288718243676218) (lf 133053390684339) (lf 133053390684339)) (node (lf 102762974726248130400632852) (lf 747682203089190924) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372063017957968232630) (lf 945849385739436068) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 8043564121643404345360))) (node (node (node (lf 1243039680132513813) (lf 6862900449926877265948) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 138001528610987) (lf 10805755926) (lf 138001528610987) (lf 138001528610987)) (node (lf 138003407790235) (lf 7453178238191565750286) (lf 138003407790235) (lf 138003407790235)) (node (lf 3449251) (lf 8781559999676346351658) (lf 3449251) (lf 3449251))) (node (node (lf 87421577519247) (lf 9372080982320913285148) (lf 87421577519247) (lf 87421577519247)) (node (lf 1450145) (lf 1108015261510713452) (lf 1450145) (lf 1450145)) (node (lf 16242262246) (lf 137447141048340) (lf 16242262246) (lf 16242262246)) (node (lf 3260743) (lf 9224471026222716846154) (lf 3260743) (lf 3260743))) (node (node (lf 61026049810471) (lf 7600878305864728363048) (lf 61026049810471) (lf 61026049810471)) (node (lf 122609439695047) (lf 1062960569982205960) (lf 122609439695047) (lf 122609439695047)) (node (lf 1153054011597390000) (lf 134150485868566) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3383707)) (node (node (lf 1499191) (lf 88520752545800) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 135247849357324) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827377979483) (lf 945864778902454308) (lf 69827377979483) (lf 69827377979483)) (lf 9298113855443775946768)))) (node (node (node (node (lf 221197) (lf 7895918115857467949080) (lf 221197) (lf 221197)) (node (lf 135802505322647) (lf 91270269943820) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061472918) (lf 1071954575231434764) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732084845) (lf 16375513124) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 84628054252200188107210760) (lf 8043555121041219354652) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107381) (lf 111059332055076) (lf 12685107381) (lf 12685107381)) (node (lf 14832804045) (lf 9076545759876487626766) (lf 14832804045) (lf 14832804045)) (node (lf 3424537) (lf 111062620389426) (lf 3424537) (lf 3424537))) (node (node (lf 1319057) (lf 7600878300367170224158) (lf 1319057) (lf 1319057)) (node (lf 126458200129735) (lf 1071939182068416520) (lf 126458200129735) (lf 126458200129735)) (node (lf 15772246187) (lf 14093533204) (lf 15772246187) (lf 15772246187)) (node (lf 3539287) (lf 137455463252086) (lf 3539287) (lf 3539287))) (node (node (lf 8781505959783715618958) (lf 7600977387255553949740) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965201) (lf 78066667864076) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028053) (lf 93468823470106) (lf 139104933028053) (lf 139104933028053)) (lf 7379400270195359711248))) (node (node (node (lf 25840603766799) (lf 7379517368183718068248) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622839) (lf 88520215789582) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 1108000964973576204) (lf 16711885013) (lf 16711885013)) (node (lf 9445872510601273245884) (lf 7748524314949199642662) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6107389979) (lf 7600896313666168111132) (lf 6107389979) (lf 6107389979)) (node (lf 4228243487) (lf 909820594022334506) (lf 4228243487) (lf 4228243487)) (node (lf 14967070935) (lf 129751902421006) (lf 14967070935) (lf 14967070935)) (node (lf 3162407) (lf 8707773038774536716358) (lf 3162407) (lf 3162407))) (node (node (lf 10920724719606218145800) (lf 9297996769550045495326) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 128656686547147) (lf 945847186716147720) (lf 128656686547147) (lf 128656686547147)) (node (lf 69826572574767) (lf 1125982378402283542) (lf 69826572574767) (lf 69826572574767)) (lf 3506545)) (node (node (lf 11879653521) (lf 9371927873127721943092) (lf 11879653521) (lf 11879653521)) (node (lf 185823505596499) (lf 163852) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204444672215) (lf 891803990382395428) (lf 140204444672215) (lf 140204444672215)) (lf 6715371526736136437776))) (node (node (node (lf 44533509398537) (lf 8855364980474223640600) (lf 44533509398537) (lf 44533509398537)) (node (lf 94905178124558541550665754) (lf 93469293232148) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139091) (lf 9529622542) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445881518900173848766) (lf 9003074048749571244070) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 85837127663781805736230924) (lf 8855364982673246896156) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1056831) (lf 13557309514) (lf 1056831) (lf 1056831)) (node (lf 1827025) (lf 891797393312530452) (lf 1827025) (lf 1827025)) (node (lf 3506491) (lf 130855440597066) (lf 3506491) (lf 3506491))) (node (node (lf 128655344124075) (lf 9371927861033094037534) (lf 128655344124075) (lf 128655344124075)) (node (lf 61028331806791) (lf 1071954575231434760) (lf 61028331806791) (lf 61028331806791)) (node (lf 9372026984762097385646) (lf 7748434234160559046678) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3244411)) (node (node (lf 29140480991253) (lf 9371927876426256826426) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832804051) (lf 10334978060) (lf 14832804051) (lf 14832804051)) (node (lf 2039929) (lf 1098971775351734308) (lf 2039929) (lf 2039929)) (lf 7527091316375616405520))) (node (node (node (lf 47832447000599) (lf 7822131141761518780444) (lf 47832447000599) (lf 47832447000599)) (node (lf 138001260109979) (lf 1125988427595989014) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029609626) (lf 765690004797423630) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293449) (lf 8781596028473365381162) (lf 3293449) (lf 3293449))) (node (node (lf 122606218076303) (lf 8043537107742221467678) (lf 122606218076303) (lf 122606218076303)) (node (lf 1745097) (lf 93461307031560) (lf 1745097) (lf 1745097)) (node (lf 16577847527) (lf 1125991174495322132) (lf 16577847527) (lf 16577847527)) (node (lf 3490121) (lf 134154512400466) (lf 3490121) (lf 3490121))) (node (node (lf 97318524510351) (lf 7600959370658021179432) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439694991) (lf 1126010965704917000) (lf 122609439694991) (lf 122609439694991)) (node (lf 16443662515) (lf 9076897045045469675542) (lf 16443662515) (lf 16443662515)) (lf 5756068777307456864272)) (node (node (lf 65424633159703) (lf 108862456250376) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 909818389160312844) (lf 135804250415303) (lf 135804250415303)) (node (lf 1702429936701104218) (lf 1098987168514752548) (lf 1702429936701104218) (lf 1702429936701104218)) (lf 5829873772398985314328)))) (node (node (node (node (lf 352271) (lf 9371657641756916432920) (lf 352271) (lf 352271)) (node (lf 9076653869361651925142) (lf 111061479538700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401673) (lf 1098987168514752524) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672658419772) (lf 1108015258624950308) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 972878685320454294) (lf 7527055294175667142684) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685058221) (lf 765703206922960934) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 8707628892800135020558) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 9076707909254282559538) (lf 3375389) (lf 3375389))) (node (node (lf 161631296618535) (lf 8855256897381701435422) (lf 161631296618535) (lf 161631296618535)) (node (lf 1477229061658451976) (lf 91262015537160) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 68727060930637) (lf 16509747220) (lf 68727060930637) (lf 68727060930637)) (lf 3408225)) (node (node (lf 3288719377) (lf 7822239238048180518958) (lf 3288719377) (lf 3288719377)) (node (lf 14027448465) (lf 747675606019325964) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982863572) (lf 115459056353306) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 8043483056850111528976))) (node (node (node (lf 5301854223) (lf 8855256894083166552088) (lf 5301854223) (lf 5301854223)) (node (lf 12416524441) (lf 891801246435426318) (lf 12416524441) (lf 12416524441)) (node (lf 16711884953) (lf 16375513100) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711704186634616894) (lf 111061815083046) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 119857371906203) (lf 8855274910680699322396) (lf 119857371906203) (lf 119857371906203)) (node (lf 12819325103) (lf 1098971778372239402) (lf 12819325103) (lf 12819325103)) (node (lf 14967038159) (lf 137448483930126) (lf 14967038159) (lf 14967038159)) (node (lf 3309863) (lf 129755660517446) (lf 3309863) (lf 3309863))) (node (node (lf 12349415590) (lf 7822347315643144585246) (lf 12349415590) (lf 12349415590)) (node (lf 59928551710733) (lf 1107976775717404680) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507192058063) (lf 8707610882799672016918) (lf 132507192058063) (lf 132507192058063)) (lf 3277175)) (node (node (lf 168228903354419) (lf 8043744286519220420662) (lf 168228903354419) (lf 168228903354419)) (node (lf 119861130461395) (lf 765694402843820044) (lf 119861130461395) (lf 119861130461395)) (node (lf 136905775308983) (lf 1062940778772611108) (lf 136905775308983) (lf 136905775308983)) (lf 7895963147455695224848))) (node (node (node (lf 114910844559503) (lf 8855401009271242670104) (lf 114910844559503) (lf 114910844559503)) (node (lf 138001394393267) (lf 725164212468531222) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003676356819) (lf 6272568603073497448462) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056881) (lf 97867943788586) (lf 1056881) (lf 1056881))) (node (node (lf 17044242358287) (lf 8043744272225569259548) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564857) (lf 14094180434) (lf 1564857) (lf 1564857)) (node (lf 1810593) (lf 97859890610196) (lf 1810593) (lf 1810593)) (node (lf 3440961) (lf 8781713139655863271498) (lf 3440961) (lf 3440961))) (node (node (lf 130304007577771) (lf 8043564134837543878696) (lf 130304007577771) (lf 130304007577771)) (node (lf 61029271330887) (lf 945864778902454280) (lf 61029271330887) (lf 61029271330887)) (node (lf 13577380161132188794928) (lf 9002920917566147346454) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3375485)) (node (node (lf 93091568025198314593337364) (lf 9298122893429356281928) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443482325) (lf 97859890610188) (lf 16443482325) (lf 16443482325)) (node (lf 136905775554777) (lf 909824986230177828) (lf 136905775554777) (lf 136905775554777)) (lf 8043618164838932889616))) (node (node (node (lf 1252047979033067543) (lf 9150296715071022415900) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 9224227824150620029082) (lf 801729254693158938) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241869901) (lf 945833992576598030) (lf 6241869901) (lf 6241869901)) (node (lf 3490065) (lf 129753781469226) (lf 3490065) (lf 3490065))) (node (node (lf 8191075032088930599054) (lf 9297933719155262193694) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 47834058006599) (lf 98312) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 945849385739436052) (lf 16577781927) (lf 16577781927)) (node (lf 3195219) (lf 9003083080138081812562) (lf 3195219) (lf 3195219))) (node (node (lf 105015105904807) (lf 8855364989270316662824) (lf 105015105904807) (lf 105015105904807)) (node (lf 131406606491791) (lf 1108000964973576200) (lf 131406606491791) (lf 131406606491791)) (node (lf 16846315731) (lf 891797393312612378) (lf 16846315731) (lf 16846315731)) (lf 6715299469142098378768)) (node (node (lf 101717107957911) (lf 115459526115336) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653068499) (lf 1071947978161569804) (lf 135804653068499) (lf 135804653068499)) (node (lf 139105067163867) (lf 13556596772) (lf 139105067163867) (lf 139105067163867)) (lf 6862891440528599253016)))) (node (node (node (node (lf 614443) (lf 7895963151853741735960) (lf 614443) (lf 614443)) (node (lf 1515577) (lf 2105356) (lf 1515577) (lf 1515577)) (node (lf 8120901705) (lf 1062960569982205964) (lf 8120901705) (lf 8120901705)) (node (lf 139105067245805) (lf 1108019656671526948) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 32437673631771) (lf 6862999529118679597084) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091053) (lf 909818394999078950) (lf 16980091053) (lf 16980091053)) (node (lf 6376087631) (lf 7748542316153569624078) (lf 6376087631) (lf 6376087631)) (node (lf 3522845) (lf 129754318340146) (lf 3522845) (lf 3522845))) (node (node (lf 127005875314855) (lf 7379535385880762466334) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 111055640756232) (lf 1663051) (lf 1663051)) (node (lf 132507057627309) (lf 801723200399769622) (lf 132507057627309) (lf 132507057627309)) (lf 3514795)) (node (node (lf 7583703057) (lf 9297996778346138517550) (lf 7583703057) (lf 7583703057)) (node (lf 16174948553) (lf 9529573388) (lf 16174948553) (lf 16174948553)) (node (lf 1135043461982617780) (lf 134150754304026) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 6346391609265000529936))) (node (node (node (lf 95668115996815) (lf 7379535382582227583000) (lf 95668115996815) (lf 95668115996815)) (node (lf 1531963) (lf 1071945231530573838) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 1099008059235991564) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204578889951) (lf 8781596026274342125606) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 15944730714125) (lf 7600959364060951412764) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292319) (lf 1062947379399721010) (lf 12819292319) (lf 12819292319)) (node (lf 14966972575) (lf 9224434964440348983310) (lf 14966972575) (lf 14966972575)) (node (lf 3162419) (lf 137452242026566) (lf 3162419) (lf 3162419))) (node (node (lf 3154485291) (lf 8043735266125826129950) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323595) (lf 11408850952) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773485263) (lf 7453250300183650320406) (lf 140203773485263) (lf 140203773485263)) (lf 3424633)) (node (node (lf 133602945179827) (lf 8855337977568157040698) (lf 133602945179827) (lf 133602945179827)) (node (lf 1744981) (lf 1062931982679457804) (lf 1744981) (lf 1744981)) (node (lf 140204310192311) (lf 1125991174495322148) (lf 140204310192311) (lf 140204310192311)) (lf 6715398548333900709904))) (node (node (node (lf 46731190542357) (lf 6346391615862070296604) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911276715) (lf 801729254424723478) (lf 105015911276715) (lf 105015911276715)) (node (lf 138003676356763) (lf 8707538820807587446798) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105585) (lf 108863060230186) (lf 2105585) (lf 2105585))) (node (node (lf 52228882915343) (lf 8855419025868775440412) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548465) (lf 15973228654) (lf 1548465) (lf 1548465)) (node (lf 9445732885817342951584) (lf 294932) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3547567) (lf 9003083075740035301450) (lf 3547567) (lf 3547567))) (node (node (lf 1062952877965025450) (lf 8855247895680004816936) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 114912858300559) (lf 1098987168514752520) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153054011731837136) (lf 8781596017478249103382) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3473789)) (node (node (lf 1098981675520925874) (lf 9298239993616737894484) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 65426781003847) (lf 294924) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302812229816) (lf 1098976173398310948) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 7822347307946563190800))) (node (node (node (lf 117658348617879) (lf 7379454319987958022172) (lf 117658348617879) (lf 117658348617879)) (node (lf 4094124085) (lf 10805788698) (lf 4094124085) (lf 4094124085)) (node (lf 8389369941) (lf 1098956382188896270) (lf 8389369941) (lf 8389369941)) (node (lf 3293461) (lf 137450362978346) (lf 3293461) (lf 3293461))) (node (node (lf 1318945) (lf 7895990176750040891422) (lf 1318945) (lf 1318945)) (node (lf 179226167328839) (lf 78067741605896) (lf 179226167328839) (lf 179226167328839)) (node (lf 16846266603) (lf 891810587452260372) (lf 16846266603) (lf 16846266603)) (node (lf 3342675) (lf 134156257230956) (lf 3342675) (lf 3342675))) (node (node (lf 131403384971407) (lf 8855401018067335692328) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092566125297806) (lf 16375513096) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007157) (lf 1062934181702828058) (lf 2007157) (lf 2007157)) (lf 7895891089861657165840)) (node (node (lf 135802102669463) (lf 135250735710216) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 945849385739436044) (lf 135804116164759) (lf 135804116164759)) (node (lf 138004481663163) (lf 1107996566926999588) (lf 138004481663163) (lf 138004481663163)) (lf 8855139800492854706200))))))
set_option maxRecDepth 524288 in
private def p26375 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x142048c10501210236082808c811f041404746198ca6186230ec6530c39185632986148c37194c30d45538cae154a34fc6df0d3d1b4638f86ee8d471c7c35146c78da21b1a344c6d10d111a1e38986868cff1c4c33f466f8e2619ba35ec72d0d791c363a0870c8e0b1d0438247118eb61c42379c75b0de5132638d84c88e2b1c6426446db8e2e132236cc71509910b4e36d82d28d431b6416940e38202038a029c10700a5039608080e48cb31964350465b8cb63ee232ec65d1ef119c632d86708d3b041c34e465f8cae3e8202dc10f00b50166087805881a3042c06840fd821203f207cc10901f1159632f85648ac7197c2b145618cbe15822afc65f0abd02660868098812b043404a46d78a023cb2317c65b0c5d178e32e85e28c9f196432745e18cba17822efc65d0bbd177632e85dc81ef042407b40fb821203ea326c6590c99192e32c864a8c93196432446478cb2191a316c65b0c5918ae32d862a8c53196c31446bb853a3dfa097c12f05a61b5c3a086ba8dbb0b4c26487210db93ffe2758ecc8da71b4c1694ffd85a61b7c36e4ffb81ce01027fccde9070713c41ba831086fb0f7c7fa41918706133c1be418b83160b640c84ff782f2011a7fac4431e753fce19980b3008d3fc61ac8f3c9fdf14347f6c57709cd3fae0bc8a929fd305e40944fe782f2139c0e081289fcb3c7c3604fe388723f8611f8f2a9fbf0f9417f4fdd9f6e02da7e2c4e108c63f127edc1e503893f6623183328e6f0bfc2d386e70e4f1c9c39b47518e4e1d427ebc2ef07713f5613581c89f8b138c7e24fcf89c613847e247359f9e0bfa392c7350e493f4e2228f3c9fa318cc2f94fcf8dca3f3631987350e4a14ca7e5c1630cc13f2610280849f8f17cc7a583ae9f8b1d341984fc381ce02127e0c0e701793efe1f083ae8cc7198c39246fd8e261bf41d74f3384923cca56ec6330a652a4e07380468e9b0bc41dd47238e9a1c8a481cf4302351f265498adc8f8314b43e4803112051e9e3e087dd00761e9a3e3cfbf0f5a00ec3e34fbf806200cc4804fbd8206017c11280908b17162c2734767853a3eda069c4db09a60a6406946a18966193a34bc20303920ae403e4671854218b2168c0e30d421d9c338869700a20b440664fbb8732122426f45558cae15527dcc595092218aa24bc4971f6f042c0694fb58aea0ef27d9c28d0c353d3621384b70726137a67fc4fd0aa1273e27c84f1031d033e0818289004a033a4a7c1d103aa33fa498c179029d19de38f86768d3b067c1c780508ceb121433a869d0c3923961fe807e917b138418740cb890a0a3430e80cb0d3b1d8438f869c90f715a427346a58d4a239445e80ad10f51a964a789310142273a336c66d0d49155e7a68556929f029c04f894e8ccf199c38283c88d33041434c468f8e821a3a7d8c6d705a51c1e082809100aa19ce34787410ce519ae33587068d971d9c36546938e3e1a4a33ac28d019d19a633486749f5f1d9c35046958d2a1c1234cc0910d32033a7d6c5a90d821cce3a687329e530eac79481b69f5704647d4c6b50d8606da7d3c4c90baa1cfc38c46798cda19e234cc6990eb61a32395c6690e553e9627c8fa38276049a376c72d0dd93e860cf838f0aad3e7e14684850baa187439e87598eb61d6234ac7410eb9153e33686948a9b153c270854c9f3b09ac0e14f9b8af209bc0e44f9984923caa7cbc4f106213d0607380b68d731ae47a082fc9f2b07a43304891835204ea445c88b050a0a04448488b91160a2c45d4f91884e3e427c9c4c90c6e1d9438a4f9187260c0418e4f8f8346047409c4f859f0a11aa7c6c0330062200a7c5c56b09cd3dde32f8f768acf197c2b34f89901600bc41446d58daa0b4a7c3c0711061172e1c985cb09bd3e161db83b90aee11ba7c1c3250695172e18d837a8b8f171c27185ca9f0315d40e347218cda1c8239fc6670e7d3dfe085849701a11c0e3ad87028e3b19ac38e84c88ecb1d9c3b24f7d864a11aa340c74d0d013dee70484451c011b263ad86c89ef310cc2f04f77873e159a7bac4ff0a51283613182010af20722505ca0d14160ba27b9c1a9052e056a7b8c57109cd3dbe28684e69edb13fc7b5c4f909cd3da614b81a905d103d608480f49ecf13fc2734a4d949629341744f65821204344004a99952e2a641744f639c4213a470c4f39875e294679c8680949f293c52882e8812f043404b4f6182120ae407a4f5f89e2139a7aec50f09cd3d6e28484e69eb314247aa4f578a1e0cca7aac4ef09cd3d4e2868f528d9b1d9c3664f5384da053a7a8c50509cd18ee328863a9e9f195c2aa8f4d85a61cac39686d89e971be43a7c7350e9d3d262ba84e68e171d9c3854f478d6a1a1639386848dd31c4c3744f458d4e1aba332c6650d713d0e35c82ff1e83199437546618cc2046a792c1eb1e4a3cda79fc6e305fd3cf61ef8f3b85fe0ebc371c6e31e731d3437b4f3783d606ea3a4c57909cd19ee3a4867a9e6b07ac799c3df1e553cc60dc8f2907593cbe38986fc8df71c9c37d4f2d8cbe196c1a185229e570ebc0dd8f298dfa1c4c3624f2782d6046a358c1190cc31ac433086c10375019e05f80669e4b046c78c86c08d4f1d2435346c38e4e1b0a791c3fd06213c861e98596952713ac5494f1f8e9a1b8a331c11b0cc61aca78ec4e51e370ff41de4f198e9a1ac278bc35105fd) (q (ReplayFast.packedGroup 6 0x1ac3bf5149953e07bc5315147838a0a3c0e44673833e0e3c2aa4411844e108c047867300a5103620884cd08194516213840688fb0e2c23e87149f1f08ac7c751438af645140e48f619ec20ae407d83f9228545162bd82bf21d203ec8a1c4b50779450627284e10252049c0e281c9056e068c11881db04f544fe2168425061d44f626584d506fd44ee16084b90b7e193a32dc29b0cb544e61b5832ea26f0c442a5854d0a0a42ea81bd105206e15927bbcf77206e159a89ac1a721a244148674f7989e63de2899c4f71ee144c62838371065d44be1058128a25b0f841d5512b89620e02894c48b0c59449e1cb805a9eff13cc7bf51258c5a1672891c4ef0abd446e24a911aa24312cc2fe864aa23f143c16282bb029d438628782bd21c14476302860b0ad618ba88dd0b50c5a0a540a65119897a445e160864aa22b0aec32551138a1e0cbc7ab830d06221b7e25786dea22312ec833510fa0ee1862886c5090295442e2498fb6a2130eec883c425081d44161cf8564a20713cc0c28128a203110c1d750ff897a1932837c4bd20dd43f611b807ca1f713e4094400b8112002a872c1790a1213cc8728930a1f3118480e50f7829e0a440a550f5877241ac1de50f382da06c409246df884e1b7a12dc15904b60532878c341063609f2877c50f21db13e40a790e5824a052c15a822b21c943ae0a790e5029543a615f807b097603f2873c50f029943960d4829104f5438e092812109c2438615a814e949729cc05f8a4aa10704240869082a1bf0424085826b01694376087810921b705e401f487d89ea21f286cc3e11e75435e13a80b4901f043c084810d109a1dfc018880ea1ab15ec1dc50d3892a18aa0c8d0d1072a15941bc8191036612fc01f50d1872a14f40d38564a19f13e418650cd89c214a4292839b0ac9432e03c82ff0d121baa864c425218f12dc13e4f7f8a9215447bf8124a18b15e40e350c3857212d405980f8a18315e40e2505780b606940a544c788521782262c4250762102a261c4c3098a131c2f482a920ad42fe1ff8573077142f611c85e2a17712e416085bf0c9542e6287814f02960a4485bc1ab02c141c61a19070a16b0a7c290862ca16710dc11d8098a16306cc02d50af886e10ac2e350ad884e10d404150ab886e025a4adcf8b0c5d21f62028310903320644ad805f10f942a62c6829b09ce1414316504d88c20cc2817c5711ea9408e244848f07751b5e36b904c9f771b5c8174f4d8dae408a134c6d704d11b7e36b8fba8b971b5c7a644df8dae1b7a174c6d70b9509f636b84de84f71b5c17441e384f60b5413e41e183c60b740f042f987be0be22afc5650abe069c853c1570295429636b814b024a04a40ab822b05d1428e21c834d0665428621c8f56a13f05ac330509da10a253245dc0a11175268628384e6933f267c4d085e71339426e1b583329f2712b41598f92a1330acc31c5097895a0acc36e50959fae0c3a849c87100d61fea848c86500da1fd2847c1e707b63da2846c5711edd23d623280b691e7217c47a80a711e5422e286827102991a6e334869a8f93155439587428daf1b5c3e4508991d225a4036881a922f143448b5087880a0852842c9cd013e238a841c20500f91cfe39f8714a1030534198823f087217c283fc6331f8d2b4623183309217249c485806f100d287e0f589028daf1b5c5688013143d41f627e84e6a0f715ec0e450798a06139a83bc7590db5245e138814e906f20dc0368916a0eb09ac0a7507389fe3e2a838c501065d41be2a2864ea0db08bc2f0506b890e11ba834c03d20cd062e0c5818d0346049a833c2c301f541962bb84650775418e02390618082417e0d2805aa0bb3f940db4a6994d2299c174505b8a6216a282cc07d0856026282bc61920ab1d6436a505388ca4072828c1ed0375413e07c8046a09b0a5c0d082e8a09713c41864a1b9436286417450498ad61654304504783d606da822c40700fd410e39386b4a08301f42158406a07f1cfc2ea503d83660e8c2b3503b87c607bc03c503987be0bf281bc395061940d618983db061d40ce1e983baa0630d447ef502f8aee0eec1dc83e920450d861b08606a05b182430182c10cb140ae3058601052a18ba10ec22f0bbd086610e82d7043140a62748d2aa04f15dc7a84f8982c63e22812c3170dda1322811c44f08ae137a810c6090c5e0b54327501f87a60ee280ec5770779406e18982f2a0330b641718216a02f13a463f5015878a0eaa809c1ef0235181e18c830c8c0b181c2728604a0230e5c1bc500f87aa40361a582f2a0171a0403c46a38d460b4a804c34d1f111b3e35186cea00f15e42828f5ea00b04ac093500381ce00fa800c22b042d3ef62798fb98a0a3e2a134c25d04d13ece0db8061075509a613482e8854312641508fb69f43141427987489f3f0afc07e4f8d87be0f8c6904f7f872a3dfa7c4c6310aa13dfe0d885669ef306140924f69878a074c7944f2d8af208140e4476b8e3a1daa3e0c57904de071a3adc72d1b691d062748e488e5b13ac72247218aa61c7e39584c885a3040c168471b8a621f0233ac1030ce91c663298f9e8197040c06547179f1a3e22389c41d1f791bbe3298fb28dbf08c47b445d58caa17522e9c6550ba5033608180cc8c6f194431b46398ca218e22e8c6550ba1185e329861680ab041c02a4051820e) (ReplayFast.packedGroup 6 0x17844e5411d821224a425682b3021a210408787d70ca2136c17280ff0442089c11189b1139626ac04589c9071e17848ca85a10b6e271431d89c7082a1daa045c4dd05ce159a029c4d705c21794316810902161a942f485e7116a2734242828d125212b4159810d1082043c3eb865109a203fc26e82e70a56158c4e4852f033e0e3c296899f13860474097837906fe00b40f984c90db21b743348faf00a6022c07241f3883210844e38301137904760868841021e1f5c084892901fe0b9c16d8189031a00b435189b1023a25b4000822500a619a4350412f89ae0b842f2862d0bd2179c26e82e70a56158c4e4852d021e1f5c0cf852f0c660424494810b116a273414684ad05660434420865101fe0b6c28a818f022604bc4b6811d136201ac11086d30d9607ca097c19f0002089409745158a56043c3eb84dd05ce158c4e4819f021622d4146810d1082042449480ff005a458c0bc86a3136214545648ae7154a19844818abf00da082453546a380d6088435180e48bd3042408585ed0bd242722f3c1090216179c45dc8bb125d2a0653d8a09066e2a028d1c57503914686114821aa33f44fc13e519d834205828cdc17902494666284854a80f701ec25d80f8a32f143c1975195846a164c2f151938356016a8c8c3d507ae09f28c7c34306614626284817f029d3e5e7cb86df2095461e1089102a30b0c3c1c98310a2f70a5c0ee5177853e06840ad517386620e4419950c989fe15ac30f8608a03b12241a550058a6e3e561ca85649e9709ac8734a598982192a523cfd908c613941de4a4182fa05bc13d4a138b2e08d42ce4a0b838e08a40e44a07847e05324dcc3910aee408c2bb901d21920eea475c50706651eae22186e3875a3d2c2f846cfa0e212c419842518a1e0b54133911f2239038e15382510d9e038a010c4d70216042426888eb074e0084235846922c209c405a43a9847e3cc2010c43911d6461401086e3077e0d3417282e105ce0b6c4dc83a907c229a2371c2db05ce042c17282e10dc6282c01088eb0212043421c8a050f56462c8bb80b521be08fc50981cf03721b1479783af07b60f8403f8a068f571b8c087802105ea46141a688eb074e136c2688109021a00fc0b187ab00fe01f41ed840703ce08444818a0e8f571b8c0109185069a23ac21c90d9140d1b8e8c28021069a23ac21c800f0f5626e437184db074e0bd4268840905ca043c08482e7021a436c0988a4121be29c45398a4913d2295c09683e10112207a520c2e505ce04c408582e1021a077479d83e114b629645238a5f1f2a073c40c49b982120434517807e8f570424085810d231645dc86f80b5142608fc8bd87aa8dc743644dc43a985fe1b8c1d44a2f87b63cea3d5c00d05ea0e9c26d84d1081228ac1f087ab1e55008e0b18adc804300848c380230042461c51788eb22ee462c86f8a1322e613e48c2832905ca042408582e705b6043421c81cf200a0f1405a823f03721b1479783af07b601fc09d84e7024e085c2b48a23001a2902802c3ad1e621bd437f823f0d4e1b1c87381b702a2079c8028110945f0b9417082e705b6282c0068a2ea30f043c084916321b6461a530c3e320fd1f3e0e084e6804728140068a288043461419283292312008450a800f230e29e486f918506520c948c48021157245cc0878109021602d411f803f021204340b1866103ce07a403e8a6080434614192832922720da40108a3f001a2882010d185064a0ca489c82e705b60da40c788eb05ca043c084810b021a10e48bb814f047e462c86f8a13231e280c8438a2b042607a47959091004600843e7508785ca042416d810d00fa421c03f518f82120434006816b0cc23c940f381e9144a281c2028080a317462c006918d802a28228c5ca03001e28b28c4ca9d227228c40068a0ea30f2ab40088a14a30b45b451e800d1439460e279817b0a9545de8bb8a11002e280a4dcca07002229724a1c109021a26e44a1806b10ad251e084810d1376251c035885aa3030f8c795517f87b601fa8bec109021a202c0378938a2f701f403f81e707b63caa8bcc3df07c229b28bbc011001a28ca3d5c10f0212042c08687aaa2eb0424086821100f945ce50a800d146d45c61f081e91ed1285e1f081e91e55284e509800d14691eae84980210f5523ae50b916f22e1207640e806d11d545c656b846314fd45be0078a1ca2db043c0848040a2cb043c084817f06e201128b1c10f02122aee1b58040942f2aec8b18a39001a285a8b1cabb002600645014abb821e04248b08abb02fe00fa55dc4d1021e042426e8abb06f2010255dd16105ca043c084810b05c20b9c16d803f21ba058c55d8013003a283c50d8a0911ca281c05a90df047e45928b0d16322c145ae0e781b89f2b279c0968a589577058c084810b159a2a7c4728a63142e003c53d80b521be08fc7ca8aba91cb042408688e4a2d345a4557801b14f545a600e801f14e9459e0f48a9ca2cb3e545095163803e004450b51619422004c5574fb1821e042401f469b8d1e3ec2066c28d0c310146066869b00a1457e0de807ca2bb15bc0e2515b869a01024b2c109021a23ac035881c8f9b043c0868965105e00043e65159845a049a8abc2310452049a8aac4e5052e0a6c294515384f6095410b515182f20604139514f81ce3f048a6c0b5229712347db47ab8f56))) (q (q (ReplayFast.packedGroup 6 0x159c08480c30a56037402982cf01b619e4211810b10ce11ec07f80c70e3a1cbc495853b0aa9031e02981090186134416d849d087e10f424f89271246067429f854103e6031c32585b909cd031e31e80c683e70da456740c789b6134417084d7080e15dc30480c70775067626882db01c3193c32685bb0b72038428584e681c3134426e837907f62b3206dc0dd0212030c029810b01c2067406d849d0942249c29686a481bb042406184dd05ce195c06e419d8212030c02982cf083a108449282ef123d0386084810f0f4a137417380df871e037206dc0530212042c061886708f603fc38e86db0ec21c0c06d40dd8ace24aa06dc0530212042c061886708f60b3c02784db05ca036c2bf85e281b70424085886705c2135c066892f0c5e163c492805f0791036617084d70a0a4472063c58b0c5d030e055805380a6137417380c303e503162569098818704340298841033a272c21182270ac6042c45a810f0fae042449482e501fe0b9c0cf838f0186023406080c50e0e000409d896c81870434420810f0fae042449480dd01b20abc1558411133a26c40008f8f12d9023606d838f033e1b7416980c3018e19dc349869d01ae023206dc19f01c2037c06d82d30cee1a4c351419d8ac6014c08688410216043c3eb81091252013c26d83e70b560894110822312da26c44d5808b033a2724352838f095a42f40868841021622d4084892901fe15fc2c98591138a4214240841d221d158e02981091252013c08582e109ba135c17386570ca2194c4f289c90d4a42142fa85630a6a256a2d5c0530b7e0f9c2d5810d1082042c45a810f0fae0424494804f09b60b9407f82d30daa1a4c3ac85b112da000438989c50b5e178a2d8c0530b7e0f9c2d5810f0fae013c04585b1071e27222dfc1091252042c15982ab0d4a06744d843e78216014c45a810912520b8426b8287051a26ac1f390848b630434420810b116a042449484db01fe0b4c36a86930eb242f42d789c50902107402f86dd01b602322d7c57f0b1e421424286188b57043c3eb819f01162722296c4db05ca16bc2f042a38212042c15182a9122a067435243e78b2218ba165c4db05ca17820cec4db05ca16c42f040a38afe1752029c0a3025e0b94087810901fe042c17084d705ce21cc3cb82a700a6238c31782cb0b22163c45188d504fe088c030841d13c6067409d8886833b00040ce869b01210b2e26b82e10216014c471862f021221cc153812f09ba0b9c470856711be0b2c1408161111d0b2e085810f0f2e067c21182270caa15fc123c0ff048b3ff43a385d480a704240858873054e04bc142805311c218341138423048a1814329810b021e1e5c26880ff09ba0b9c16d856711be067c1c78ffd0e8e174c7a785a10a56193a122c04f15c907c62ba81c90b7e3ed2029c60d009e014c3028ae480a7183426d84d105ca0b6c029864f0c96177c282856b0c11014e14286530c1a04240858873054e043c3cb812f009e03fc26e82e7021a16842d585b10b5e22a4040806b044229bc31e86090ac6143446f8a5d033e091c36986cb03e1013e268810902160b6c08685e500a6192c32684ef048a16ac2d885af0102013c165824d025e14b404f88d7115201c41f3452d821204340408915128201bc1f3cf5b14b90b2e084810d09ae0b842f2862d021e03fc08584dd05ce24a43eb89cd116a21044e389b10ca6121414684190952088415585671392067c1c786dc809f179426882db0c96168432684d705c218b408480ff021a10ec223844105960b3c3078653009e0284296890b124e106438a870d07cd013e3298109021a020408780ff0216219c3c688a5116601ac11082ab08320f9c535870f0e16184c2a786d30db2013c04742cb8212042c2e8424580a6135c17085e50c5a042408582450596174605680a70bd621e2165c5e509a20b6c32585a10c9a043c08586790596174429680a10f1a0e3c1c488b70a7222ba2e8c2cf0846089c26b82e10bca18b43078653088210ec08780ff02161374173871d0e8a159c2e886110dba14ec050878d033e22da29dc10f02121e940cf892a8597135c17085e50c5a183c16784d105b61934295864b0b4214ec16546798212042c49680a11171183e084810b117514ee087810b0a5a0284157878d112a0e3c29d88b68a5b043c08487a5071e0e24495853912450b3e084810b021a1fdc050880685970b3416582cf088210ec08480ff0216137417384230e3a1d1439785670ba2183c2a9892b014222da122c5e509a20b6c029864d0a56192c2d084d705c218b4087810901fe1374173810d0ace1cc412289290fae273442089cb1392194c14682270846067c1c7852d0cf2153c7fe80dd01b21a8e34e80bf01190916087810901fe090c122812f013e252c4a687ad0d462522398c10f01fe042c08688b511c623843cb87fd11be090c12286a38ca6089c211819f071e3ff4296c7470e62174430785528a2b238404f894a8993027c242894c825f0424085810d1022027c3fe411d8caa089c211873f0ba5014e26b82e10bca18b408781090216137417386a50bd2179c3eb8053023a067c0f9411d821622d426b82e10bca18b44e68485051a042449484ad0566194407f84dd05ce04747fe876d0c76168409781f38ace2722097c0ff021a210408787d709b60b941c786dd0846) (ReplayFast.packedGroup 6 0x89c030878d0122028c45685d50e7a1d0c3ac872b0cbe22dc28d860f08f21852051c1090216219c251810f0f1a0b3c11384230caa03fc1c584771f4d0246084810b00c2219c251810f0f1a014c167804d0cf2108c32a804f0a2603fc224843b012222b41c586db0de60ce2048c05308760424085806110ce128c087878d059e013433c84230caa0b4c2bf804f0a2603fc048873d0e8a1d6438e838f116e146c28f860f11161872048c053059e013433c82270846028c169406180a60b3c0268679044e108c32a804f0a26043c08480ff014211ec3d280610c1e02442248441014e248428d892b071e1c7c32f40a78716009c36d86f306750246084810f0f4a013c16990c90afe014c289810b0baa1d0c395865f1256146c28e892111e600a4513406180a60b3c0268679044e108c02782d30afe144c38c404d809e0b4c86480530212042c0eb80a7059e018405084110d4a01342f38091093a2492048c1090b26241402e8a54809b04240858053009e432405380610142104435284a10ca2043c3d2847b059e15fc07f858f0b222494482841d00be088c026406180a6029c167804f219215fc289810f021203fc085878d10ce104425186a50ca20a8c2c785911162227c23a841d04460184026ca55088e0f1c3848703140a153c36d804d01210a8e084810b10ce0acc25184db05ca183c2f3847905961852053c04f219215fc029851309b60b94084810b014e02b420886a50bda128415482a310f20a1430b82cb8eae1d9431b85a10bc10a8e084810d02161fbc2c7859110de218c0308a5483af136c17285e100a6106416584210cae04bc02782d3219215fc087810901fe042c21f809f05061eb4151819f08221a9425385e90496163c2c8893f1212017c11181d6894f04240858053009e432404f84110d4a0a8c14185a1025e15fc28980ff09860f9c264861d0eae1d8c3b28ffd0c6e088425389150b6e2502261c1090b1e24fc24ec05f14a910fe169805308320b2c2108657009e4324087810b0f2e067c57281090216014c02790c908221a9443982a7025e15fc07f82430bd2092c2c7859111aa228c111806103af1b5436481d68597013c16582d28843042408588df013e2522165c4210595106602782d3059615a420c84e70a02140c8b0443d940227fc31989fa88431374173856901b2159220cc10d1082042449485b30b6a271c040806d14cd104626882db0c9a192c2d684fd10f50abe02982af13950f9e029810902164272169cae109da2a42157c10902161452155c109021a01fa120c4f709cd087630486050ae241ba06fc0df150907ce2b69032833b058c0a7411d821e042449d87e1005e269a070c4ef10f5037e2768a7081bb0dc447540db8aea036627e8f54818f067c2a940c3833e0e3c39040b98c6616a2045c3df143d013e02780538212042c05c8a7e809f136c172810f021203fc08582e109ae04340278053018602b405387ef0f06022c43a8657071e031c06d852b01ba1a9406c82a90c5a18e443c87690eca11e414287590db21864211857f0bc621da06ec0db0a56031c0858053018602b40878109014e1e0c0458875071e195c07f82e109ae037406f86730e5e1c7423c847510f221bc316862f0bea162a06fc10b021e04243c185430a822184022886d006628f206dc1090216014c06180ad014e04343f784d105b6036c06f864f0b7616f4040887110ca01bc53340df81b6138402782e109ae447457240db818e042c02980c3015a043c08480a70f06022c43a838f033e195c08687ef009e0b8426b80db0c5e21e423c828501be1a9430282a915d2145c43580e1083a108443782eb10d10386084810d02161fbc26d80ff0db21b743b28221044e18dc43288770b42087206fc10b00a6030c0568109014e135c170862f10f20a1423c80c7021e1e0c0458875071e195c02784d101fe137416d864f0c9a03742b886090db6142c3ac861b0a2e0d2c43540dd8216042408687ef0832108c438852d10ed036e063810b00a6030c056810f0212029c3c1808b10ea0e3c0cf8657021a1fbc02780ff0afe036c43c8479050a18643b0871d083a1064211886f10e221dc2c9852d10c61a9411184c281b7031c0858053018602b40878109014e1e0c0458875071e067c32b810d0fde03fc17084d70c5a15ac06d85910b2a21dc43784e71ede089c21184750bea1c7435282a905a6090455840db89ae0b8431680c70216014c06180ad021e04240538783011621d40cf8657021a1fbc02780ff09ba0b9c16d886304fe088c06d86a5223a0aa4285850d05a63ff433b876d0c7214bc430818d005a1a741a5815f10d600a447940db89ae0b84316856b0bea139a063c053018602b40858109014e134416d849d094210fc21e849f10e21a9443680e10216014c06180a7015a042424f886d09421a9417084d70a82031c142827f10f2218c854862e818f030c02980ad014e042408584a10d4a127c436854510c20a94295810d0fde1274438852d10ee089c0878783011621d41c7819f01fe3d3a061c10f0212137417380c30f4a037c0458053059e036c33c842301fe042408580c310ce11ec06e80c70d4a128438e872f0e8a089c08787a512561754274865e818f014c16780db0cf2042408580c310ce11ec26880ff05b6031c0ce864f0b4204720cec4dd05ce)) (q (ReplayFast.packedGroup 6 0x11ac026489f8a0221ea44ac50310f5223e0088c1c8d3b1a74032488b803a005464f488788a60cc2379c1e904921bca24cc2db09ae0b8413b849890ef0d1422982a28907074c241487587e20c2a439c1e903da390a437c30d08fa0c4236ec6dd0b8521ae39380b890d3142c199486789aa133c1cc846d065921960098bc68edb09dc026466d8032004c5cb463b9b7a15a46dd40e58c760394336876c90c710e415148418a163dc223ed16306d611f489c48118376058c11f819e900f15e47a847fd88a60cb23f0c5791edd1f5e0f781188f5b455c36b47a58a1a3e2a3cbc6010f1b0aec327444186ea061422091028ed705e421d47698b3a165c3b3c235098d14fe283853e8e8f142c7f6474589ea42323a1c1d31bdd1cfe0e981b68e7b007400d8e528e630dcc1b1827c8e4310041b983108e3f119c1984719801e2e6a38ac01117991c3e1ba81851ef21c3633880428e17052c11f8fca8e0f3cbc39c46cfa2c61b3a381c36b22c6444a33ac6b70d8a19d408d46f382ce19820cec19d02351bbe86180468dbb172416090fe8db30c9486786df05011b560f680b88da70fbc18746cfa2720dac867847d05011b2e15c80f88d930c841d746678cce06ea35ec01100362f2a352cccd001e2e9a351c23f231119e606b86788d4312fc07c469d8cf61afa14ec29d02991a6e1e2912c8d270f940f690ca8cf30f9403c467788ce0cca33ac19d037519ce094822b024919c60d7861a8a67058c31885328ccf402c360465f9e7e0eaa32ac1fd025118e637586ff0a2d18760bc80c88c370494094822b0275186637b8f2b0d0202a403c461783da3eb2215c6c70ea9025621580948c2709b40a64611899613541bc460f840e3fa22fac3e105fd17b66cf801b1cf517ae16180f88bd30f8417e45e782f604a22f1c3fd061d177e0968b008ba743a405a45d186660cbc257848908d90db61b6864a8b7f0cbc258846c88f313541c04101820211e22ddc2bd0dad034632c8602816302c406845b9856a09ea2d8c129200204922d5c2b50b5516be16a82df05ba085c7d145ab856e43ea068c29301a1164e2fc82950c5516461999173218d163e0fd90fd024d158e15b81288aaf319c635835118c9155616180fc8a9f02d4237454582f643da29fc36906663e5c197453b840a0712296c2070389146e0d0818e891f121c24783308a2f0bfc85183ae8a2b09b40cd44c988c20aa44dc8332898b09ac0e344c3880a0c3a253c6310be5067611f819c89470d3485044a187c2127612584471e551266236804c8907092c2238f3088fb1b7c199447b8a06429223cc651212d11de28790808187041c0614473856a454a238c1011f2511062789136887f0c64878443ba1da43ea211c28d0ce910862b6901e88330d0c367441189c2448a1f3c505205d0e2e0bb90e28677464c82b4339a1de43ea065c6530195031e1c780c685a714048c741378af60ef209ac13705c604d2167c50923050b2e8729102855f12bc262425b8a1a096a154c50b20990a9e24286ee8547143c19840618576018203dc2bf00f50a1e14e8496850b10bc8ca428189f20c42123c2c714b1091627c830e84870e8c8584227847642aa111c2bb2241075e24a90b4833f143c0a7419b8af6071a0cbc4930ecd05ce24c867082ab0d640b58902825f094c52040ff88e6132c23840d989e605cc09440cd8e4a1aca064c4f7042204a2060c57504120712053c56f0b350246245862a811b06c480240618bfa12cc326405382fe0112027c4850c390136029804f021e042407f810b021a0b4c2bf90c9009a01841578655014e033449488410fae024421186a5095a0234144828701920304146898d135627342ca8521138a2704333847c811b018408480cd1252042c029804f05a6432404886a505660134157810d1082089c211810f0fae19542bf80ff011a26340cd8244811b018406680ff00a60424494810f0fae029c0868841009a0abc32a82270216013c16990c901221a941598423011a2724256857f0a26147428f83e71382121430e838b20ed0336053804d00c20abc32a804f05a643242bf80530a26043c08480ff02161374173812f013e0a0c11387ad01221a9415480d9084205541f385e9099203343ab87630aca1d947fe852b032e18e448084ab21a224ea0aac05300c203fc0278513009a0abc0538283025e089c0878109013e1eb408582d32192024435282a901b2108432a851b0a3a24d447980270336289c350824d0d7a055206cc655033e0e3c2ab40a7809a01841578655009e0b4c864857f00a6043c08480ff0216043445a87970ffa21cc211822701221a9425680a705020a1413f888f11c6228c29085951196235481f847c814f0364084810b00c221cc029804f05a6432404886a5095a22d4153804d055e04343fe82270846043c3cb86550afe144c07f81d70336067c053888f08420f9c28f861711961d641c584830db5075e32a824681b304240858053009e0b4c864806101221a9445a8873054e0134157810d0ffa089c21186550afe03fc12185e9048a029e085810f0f2e22d4029804f0336067c447851d0841024626882db014d018602782d32192014c268810902160b6c03080910bda1a94053c64d0c96028e2b480d88123013c16990c915c90186026804f05a615fc0298513021e042c16786790846) (ReplayFast.packedGroup 6 0xf6c0f387888f7705ac56f41df81420bd43f98109021a06d424c807d00fe17044208109021a06d424c807d00fe17043d288a281430424086807d0f76077c0508ad7036a042408681e70fe601fc1ed85c10f12217a3f9c4db09a2042408690448f771fcc0f387ba8fe70424086807c8f77077c56b8109021a45fc56284d109ae1e2453c846b088a3f8402641df81422b5c0da8109021a421c03e807f07b6079c0ef47898212042c3c441df89f206d4084810b03be1e2605a8fe3016d077e3dd84988143294c05081df15ae0424085810d00fa01fc0f383db036e1b1479783af087202da06fc109021a01f4847807e8143037c56b80a103bf073c0e98a94814306d417082e503be135c26d83d9021e042c173810d01420f144fe88a10fe61e24000813b1031228605f8a228143042408588a1120e028404f8f3090bf22a424c47bd8932042408582e105b6435a3ddcf8b0f4a142c451449989a212623cfc4db09a2042408584d7009a02d47c28f7708d6103c28283b31ebd00ae0088a32805304240868ab4804f043c08487bd004e00a4015879f00761eea014c10f0212042c3c3803b0f05009e084810b005200c4013885e8f7b1ef40138f808f7b043c08587bd00561e424d9c5711ecd24e61f083e515b5203e26884dd06f60424569880f136601ac49c4f9789e641f241cc839106a168c41e4f9383d207bc5614f7185ca0b9c09c4ab5841201f20b2c16515692b4e5698ac51ee22b2a569c35306b22b4a7c7c1e915853e36037807110053e06084810b113200bc4364f7789a20b8426b82db1eed26564ca87bf006223e2451c4d105c2135c16d88a29ef728cc00d8a2c9eef09e4237804c8a9f1344084810b05c2135c16d82750a9e0132414c2e505c20b9c16d882895ab0b84173815a8e371c6c3e189f88e370b9416d821b021e04241aa871b15aa45244cd495389b6137418e482982d205ac54c47c3821e043441487c30002254a7bac0d70f8f04248be890e823b043c08487c702393dc61a88355146d3db626881090216135c05b80b504e211a2451c27311453d4610884069e9f28c400a8a729e7f296479cc4f51e913c9e05a846c9c7f1344087810909ba00fc020818506f135e615d8278999b135418e411f89c6047c0e249e38af60ae44f1462f826e29ac21284b7081d18a6314862f089e124453544c78bc2131c21783b898d7049c0d1812898cf18a4894873f0c5919663278659097204da296c5750a5931960d7805a981715940518566857f0af415b82d705aa07940ee856f039103de15f808301ed2f3604180f88e23095c862444b8db61c442254bcb834a15325e3c4e10a452e6e0d5815a972f084c10b84f702492ba65748931015e09ac10b4ae98426086c13590751f021b5c0a64ae78d0201ca572c2991f6d26f614c910a8e7f0f444de45b9845216e234ec167022d184e1e281d30d3a1cfa2ddc2290c2616ec7a94acd8c3e13fc86486030966121c2354483878a120a564c56f038d182e286860a957f142427990f30a912ac65588d871af6110c6bc4ab19ef611242238df4954b3e341f08df0950b143c7f3893094e3467c1c04a6f8a1e097c0bb814e94d715ec1dd499f891e267a533c50f02952976244846e93ff27fc07f49c783ea163c50f89c694b341ec8d0819a94ab3ce403c429d853a02d250fc1f7046601f2500c40d0816109c18649ff88da12248cb49fb8336431407f49e5816a278e15f81c88d4300fc3508042939b15ec0e249cb82c2140c0a749c9874615924e3c4e3038927161028120938709ac0a349c18aea3d624dec56d077526e62b5859d0b2e10cc11a85e09363022403249ab8a4e148c14f89a7892218aa4cfc4250b2126762438425095e09f24c6c5db086e020c03f82bf0429256e114822f0b3108ee21b823b0bc1253611f85f0929705940b48e3e9277068449d494989ea21ea253c74f094d204635b86c51022046a433c39310cd1c3e278870e8187195c06144718ca211c2264c50b0991108e3298422922b13dc48a460f89ee183a32ac4f70ca9179e27985e68a8b14242a2493f8ae614b2309c50d0c2510662808418898713d426142cba1ba0b2a49dc0bd0586063a49ac439047e035405e492f887202f2496c17b09e60492494cfe9233624c405782b520011dae0d88f768ccf15ac7b64619a1ba1daa148c29104e5180630f8600815f13dc0bc90dd0caa24a2055c3e103d2186405780ab0ccd22ce0f4849c81530f8c45986c520a202a40578f38815302a481d492b8a0624c2494d19b02f22454875486f86d621ba493c36b0621249630f8f749247187c292492186a23f4a458c56b11611c7e285871e8cef142c33b461987c218641d7491f89ee423248ac20d030204a2485c44306a24362484c4f71e1d128e25183ae920b141c070490187be41fa479c5011cc523ae2b48f58848315a412048e383da4602470c61f0a4517be31985ee91770f8c45d48df8032003460548d58a06056412c814c919712e432348bb83de1c1a45cc56f09cd22de271861f2192180c86682d90cb11c2e385814c8be713840a5816f219910ae21585f2916b08fc79b48b387c622ca163c2c70c9d22ce3438f2f207602ac1d747978c3e1e5c86448b18c3e1672457c0d702d623e2456c1eb1e4d22a62858f8a8e0f110c05c8707075d229604480769147)))) (q (q (ReplayFast.packedGroup 6 0x1264285857105b6009c26882e109ba0b9c7ae8f59013a13d41c0818f20e22062015c02905ca0b6c0138213014a136c268802b0932228c04e908d0ae23d6427a84090f8e28c45168a37147602ac51a402b85c20b6c015827302670084026402b80420b6c170804d04ee02740138fef09ea15cc7ac82e705ca04cc51e81df1545009e26882e109ae0b6c27b80df0ae6009c7ae891f0ed9009e27b80df0ae6139c17082e705b609cc026802b0a020c9c283832902be45b4013402b9eee0f9c27b80df0ae6139c27f802b0fe30fec84a402b89ba0b8416d8273009a407456a84d105ce0de471f8027831a1e8c013802a8edb11bc3b647c795a6134426e837f014a04343e3880f00e201b44184355814a0b9408482e105ce0b6c54f8a7315322a9c1aa80d702d223ea3f0c633128d0cde47f806b1055054e19b815313111f7627a8f668fb728e42248a448fa7043c08587dd131e009446447cd887243623a2c2e705b6458c3a2424d952e29cc1268aaa8f7729d40b38a828f5f013426881090216135c79347a3a31a280a181c5010a5104761d682fb077e406a054c17b2219029601480a48007000c27183051fae0b9c16d84f9013a13c40c7891709ea00a4172878b0426000c18283030f5e3d5c7a780a9023a1e8c53f47af89a2135c23582ed232d1e8e01487a314ca111453147a3821e04247c98f7501ae1e9c01987a2815300a45158a35145a290c0548a3a8f17027417382db1ea6273c3f0474586d2063a001c003048a13e409cc02909b61344846878a800727e401482e505b604e417082e70f76000c5344139813a0b9c16d8f53200e063a001cf71038200a417282db0426000c55e802905ca0b6c10981c1027207b43a28aa88007043c08680028273043c08481e9027223a43d7803112cd1eee04e8a3c80071f343d7800310351e2e7f7840a813f13d444a409d813a458c04f413980520b94087810905b604340da81e90426206c47487af00da000c4b483010f99029617282e105ce0b6c534409f959e004c50e409d85ce0b6c172802905c229a44148ac7013e043c08490db0052136c26882e502160b9c09c81c10fe22a443c5840911ea29fc010809d014a23ba3c5c78b07c22b5c21084ed15c11e2e087810d0f6e000c40f409f813e254c414810f0212436c17282e702721e2c3dd81c10212043440e47bb821e04343ed8847000225c23c5c95300520b9416d878b042617043f0478b85ca0b9c09c87bb0382259204fc829158e043c08490db0052136c268840f0f161adc3628739100a027c3e98f93153607b455447d3821e042486d82e505b600a410d8896813f2014087810921b60b9416d8029043614342f28897021e042486d82e505b600a410d802d027a042c3e9823f029e46240b1811b15362aa455383e50b5206dc48988a70c6a09fc04f80e28fa70b9416d802904361f4c0dd8ac28fa7043c08683e520a21f4c41a8a9b00020462402c10f0212436c286802914da296c402811b02c63d4c0a788b514bd2016014810f0212436c17282db0436225c42f478b821e042486d88290dd21e2c402915b05fd225e2bc826d0391201617282db0052086c402884110be0f947c78aa890bf00a45368a5b03d6297a420c26d20f51e2e374810f0212436c17282db0052086c3c5810f021a1f4c41a800305f91e2e374810f0212436c17282db0052086c085880511ea1fd43c5915b05f520160149179127229923fac02914ae0f94543478b8212042c086878b0fea0274402478b821e042408580030f1602743d148298212042c41488f513d22104136885f00992106084810b105223d44f4884110bf118400e89f2908300a44f3810f0212436c4f589ed03d2013411f8fcb007d20a601489e7021e042486d89eb0a1a27dc010804d047e09b413889ed13d207a40dd86c7003a27cc8b189ef07c218e23f8c10f021604343c280030fe100a68b7802881430efc86a40298052028486f8a7e8143028455e46b98d72046a3f9c4d1021e042426e916d007e05fc1bc4029805245820e0c7f31545059641481648053008402688410212043403f802905b6136c268810b05c202dc13c850b06620ccc0e08369080e0bc453547f3825a2a420e0c021009a0b6c17081090216210405b82790a160ccc086807d038201fc3f984d109ba0e0418384e690830084026810902160b8416d80b704e51fce010804d021e042408582e105ce0b6c01f804106e2062484180b722a11e9e08781091329009e08781090216009c3d387f3130e009444b47f3805e00cc49947c3803629e23ddc4db05ca1374173831d02721f323c4ca37153a1344087810909ba0b9c16d8acb031e0e040b589948a9f051427342ab8a0e14242a740a186f61e2405081b505ca042416d810d055601f41ff82148f13028447281b505c20b6c3c48021009a09cc13b82a30aee1d323c4ce3f23150dee084810b004202da0efc2e705b6063c26884dd06f62b4c4fc87bb0f8502860508ad681bf126484688411145028605080df0f1229240078a0481432b8405082f503be1fca40cc16102951ef6096811683bf077c2b481b50212043403e807f0b8220643de8f5d1ed92066084810d03be01f403f85c122ea02843c487a507ce2a84086810900fe0f6c03e81e7021e0b9c16d8ad90312055401f8a3a8f130424086807d00fe) (q (ReplayFast.packedGroup 6 0xc88941d580060ce20e0c00308750636001847a830f000c36b416580063eea0afc0031e990576001826882a7000c2e541458006137a0a1c00305d104e6001827c8267000c13d4131867a0cba087c00306162674199410980060d9c1b4827d09220422086c00306860bcc18d8319083214fc169827d0916042629180df8a5206b488240a586d641c204ec20923450176077906280a7039c7e1804d80fe00ae1168098805313fc89940278d8e18e2001c37b000500861fd84208007000c010802714f200745624027814a134426b809d004211bc01384db0052000c20782db05c2013413b8137047e3ddc0878109127201745448a8714f629f4221837d20fe0d3454180530055017626884d7013a0084237802709b600a4001840f05b60b840268277026e029449c801501be0172085d093114d037e0108003013a00543ed87f31eed017616d82e1013a134426b802108de013413b8f77004e136c0148003081e0294172810f0212042c08688551282235c03589b7043606f486d89ad00ba28a2010c02700422a1c0078a248043000c56380df013a009c26d802909a2000c20782e105b6008400d800f009a284413b8213026e286206fc10f09a20b6c013809d0c96136c0148003081e02941728109151229e450487f52316004453a90db22ca086c3f08a82813b050c04e400381be0b8409882db000609cc02682e702b60b940148027042e029426d84d1021e042409984f909e205140c4840b060e00fc23081df02be28f42b38f93115d04ce17282e70276037c170813105b6000c139804d0052009c10b84db09a2049c0e0815d08160abc1d9846102660c0427384dd09ae13fc806413381be0b8409882db000609cc02684d10052136c01382e5042e043c173813b024e07040ae840b08c20ecc15785e102b607740848041030e1e7c273859b0c9e0cdc2b38f7b09fe054c0b4871a81bf04c416d8003004e134426e82e70c963ddc09982ab09e20da406f854680070b6c014802705ca04c410b84d105c2135c173800304ee0134237819f21ce46748388fa50e89000e17282e7000604ec09381c1027205761aa8498828b009c27c8003049904ce09884d105b6009c3259163021e00a41728217014a0b9c0c690fb1ef604cc0b28f930f7e266c3d18049087904c6013802909b6134417282e7028a102c0ae813103aa07041aac355014905760ae84d10052136c01381450816043c172810909ba0b9c86d84f9050204ec30d812702f60dfc287878b0f9e1eba0eac4d10052136c20582e505ce0b6c10d8131093207060e089f882bb134401484db004e051420581d502ba401c1264499814a0424086908886ab0d54038806f1ec90d560528109021a207c03588ec849b0b9416d802904361344173864f03120cdc1aa85a30bee1264297824c8b470b6c268864f014a168c4a389990a5e2b7a2d1c4db05ca178416d84d10c9e04242ff88f9123a246429785a315d517fe26d82e50bc20294086806d10722b8a1aac0a5021204341aa883712850cde26e82e70ac909360528109021a093419b4499814a126455345f7814a0424086894700e201bc40b456794422a0c553876d147d12660f78aea86ab0294084810d128601c40378812849b0294084810d1f1905760a281d50af205720eac2e105b609e43d74145804e00a417082e705b6075412684e1028a09e47bb8a5922c6141c0c6861a828b093427081d5004e00a426882e505c2135c17382db0a1e11bc0268a6b028a0f4c0f289cd0276049410d424d83aa15ec01384db09a20b9417084d70bc209340f2842107a6139c1dd8597060e11bc8389128849b15ec013802905ca0b6c4e68f6b043507562bd802700520b9417082db049a0134535826d07a607944e6821b02bb3dac285916882a7135c26e834b05ce0b840ae82e503ca0b6c5578a8b156e28445278ab303aa054a126c57b004e136c17282e108c209342ff85f713f607941e985e10b2d09362bd802709ce136c172857b0bc200a417082db09f23cfc10d85f9139a3c840f2415f821e042417382db031201141aa8a30804f009c0af809d9412462c008809d14e9057e01381438036003c8c5809d1421009e013857505c20b6c0a187af04f2057c7a48f5d028a3ec4015415f82861ebc27a8a7f05b60b8413c84d109ae11b4007815f049a084c50a424d85b60b8413c87f30055084e05283e11eae289c1a684471e75057e17282e105ce0b6c50d4143804e15d417282e105b600840268a6b026e09e41e981430b823f6a0a1c027009a270409b83fb0aea134426e8f491eba41e40a1814506f23ec451e801515a61d3454087d3141104ce16d82e104f20294172810b05ce04345078a4d13d6292c12680890fed02ae1a185010a4500ae0158015003a28e2015ca7b003228b2013c02b015615cc01384ef1341037e8388566804f0b6c01382e72316037c0c48fb081bf0b8416d809d04ee04ca055c02905ca0b6c0138213014a136c26884dd05ce12640af83e70312037c17a84091f623dec1c081df1eea0d6456c8aa701562b0206fc15f0056037c8b187c31559037e01380df00520b9416d8213014a2ae48b387888edb0b9c16d8189014a043c084810b01ae05943d08861004a23c20efc2e705b6062401482e5042602945168a7314ee1eec0f487a681bf13d406f415f8056) (ReplayFast.packedGroup 6 0x25c3d480c50206017c46e889b119a229c43882b121260392081c82b106a207c080c1150bed031667b801f1a0d015649284ff0c3e14941cd856b1162015416f828f0aca180c29a84e680ab22c42b5861f0b2e13fc292894509ce15ac30f85970bae10a421984370826249424484ff0a4a0e6c45882350a2615fc2f282230c0602c402a8133200a0ccc2c38565057214ac06289db13ba26444d489d110a2234c4ec89b5127a0a340ca84850201031645b80c50206236c46e88c30ff6223444d88cd114e21c4145819502030e1c11081008207040c02f884710b6216442686510c2a12ac3b04055832606c40d381b30f5222dc02a89d7132621644c087eb11b6089400380250512017c34c40558ca618543ae875f0ec61c1433483c700aa1fec44688851136041414582251ffa0ac446e405580be211c411877f103e00941c680548f53276c3d489dd132225ec4d4885111a6194c1458225056241541534945846a13fc2b5860121920aec14781330ab6139c2d685e1099a1e5a47ac23513ae23d432e48b7890211fc46d40c5878e1c0433587650ec218544a280c513c109ce2b282d90abe09ca111c4ff0c3e14941118535116d24fe2d684e6926713d41fd83089083244c22c813880c308241ff8060850b24fc10384f7126501864e6857b026e435414280608f7f12bc20784d308dd145642083390a29083613590750f7e05320fec20d03fa04ca32cc1d903b604ca0f8c46520ca1f041378f9b0b2a412430282c10a0a07c432c499d896a2f32215c42b20a1266e1fd836709ea137c18749998ae60ef21b4c7030a0204c4169841920e204341b4848705d11b660bf814b0db2010a4cac4f90249263e2318ad1065a13941b3835b07760ef407e8425092604e2488c1eb023117ae02085eb008520f60968ce8902f20f40388816908b34ac68f81d319811fa61c686da8fa301b403789108f53041c08187928ac70ad42b146438c7e190c2f082e30ac91df60028001108901ae3f487a90efa1f44158806b01c926260968b3e930f391c0968b7c8a33125428c862c8c6f17e489442b3856618da4b4c299092d259e73b84eb1b9125962bd8205126607124a9c36306320c2a4a5c33d02711726217828520da0712030d07b0b92171c2778060928f12c425a8046928742cc04149398c4e165c8aa859e8c0315ac27f86008fe315cc3f84933923a41ea098c35b0261247e20c82af06be41c248ecc6b0252455c2c3491987fa00ac86a4913877a0eec483c3f5079e04e2369c341067a0d9c10984f50da604e226ec56d0bf2137247fc4e50b3523ee271859a91f30e4c1d0804091eb15c427384f5063923c61af832e91df12fc01e855491db0f4c2b6874d05e523a67a08fc105263eda472c083216617221d5c3df0755160e1ef873705fe197c2c1905c91af12bc23748c9873a149a45acfc3115f01f41f980988e2b007c00d8714914712d4451846d01fe00f4244832e914712d4833481d8af220723f8c4f50fe122861dc8311230a12c4243913f0271217e28190a686670a3c199485589620e4409c483983460b8c16c850d049920de2018367061520a60b88120895b13bc256481d84da206e0e387f70391204e7ef8fe520a1203e2b983bb077211341f58138900b118c19e8341079604e440084bb897612fc5234801817a02dc149849686ab118c7e783410e9a0bb418784e507d20d521b4c4f106d2077a3fbc229033e439c8708186837f06f40df902c8feb13e409347f3807e168c02340fd816e03f405d47e1a0ca11948458271032e02ea3edc27123111f4e09b837b14d51f3e7ef83e50dce1c9c36a47c78392070c272814502991f0e10290fa8f7f071c50581868f7715e47cd8339098915260d8822b026514c60d88c0b217912b631e85050a910396256803b0a6203923d7c2c50c911eb613b81e3056e052a3d3c3cf05e60edc26a84d306021db23d1c52322ee149a3d0c4eb1b491e7e2768e8c8f1704b43c4c1eb01f51db618e82f28e8b109c09c4731896611a2027c28d009d12ae25583870e391c6e081848520ee0a9a36fc1b122090b360d98bca8593071c10a40fd857203f2028c2cd0592014236cc39d23251b5e36b86d9103e01c440d46d980d601b44b446d791da200403788e88c2f0ab431b45ff87223e0a2fbcc87129638a22c3c28f056e04ca1d6c6c30df61d440dc83ad0b0e17c22e5c17b0a12053c27985e7056a06322ddc3cb027108762878677122e119c138821c8b7307bc1f280768b470e5c632459185be0b540a681470a12063a2b3c0f101ce00f40a790f704ed151e7e7917307fa0b6c1b58367076e123c174453f8c2e414226fc433072604e226ec3b10b39136e6988d3b07be34ca07dc1cf1f5503de07b80fa80ab001402a44d789f20a048c284b1027110c627183b8805701fc042843100551346073807e899326c40448ae70cf9126600f801117dd124625a84bb026d11ee0f4847382363d1c03c429d84b20a7221fc6c10dee3eca21ec50b10dd10ee7a181168007000c57443b380061eb21bdc003133d0d5600185908673000c2dd433780062672199c0030b710ba60018a7085cf000c36c42e580061cc2170c00309910b6e001853e855f000c8c8412f800604ba155c00308e509f60018a4084f7000c36f426980064502126c00321d5084e001843e83bf))) (q (q (ReplayFast.packedGroup 6 0x204002800700aa01bc5864055800e2bdc05f8b14800b0114081810b000a2c02027c61f09fe148c01288b10ad6139c2cb802f0ece01ac11a80330bc2104c26684d3137208ec2bf860901560152000c05f0ca6013c00081150ef1017e425805f13a900063ae875f0d1e1cac063884913a60004389407180e2023c3d8897512e225cc4b784850185023e04780cf071a194c027871b0ebe1cac063897f094a25da047c7b70f66025c3dc4071910221fc3c28883110a22242528387020e02c202ac28721aa06d4036829709fe144c2f2846b01363e6c48b82c1037e0514099852b09e62e6c0c9821b00d201c404781070196220443f8883110a015444440cb819e032c146804f0eae1d7c366872b01ca031c02f882081cb25ac4aa82a5049d033e4be898112f2261424080c2811f1e143b987b50f72017c0b44071834e01c4082808f01ca195c08a87910f1e1e6c3c98795094a033a08ac05f0fc61f7c3f387d9094a0452072c79900be1f92047c2250002023c345868d0d221b343ac86ed0e56031c072838d062a065446782f711b10656153805f13bd03964df89a301ca2312038c10300e21df4002884b108e2124421847f0187129406141038efe1dbc3bd8779012e1e02038c10310ae21743ff8853109e2124329847f054e12943ac807082070e3c2a987290e5e1b343688317107e209c3fc80e5854a0a0c127406b8066187c01788b10ad6165c3b3823509fe148c012806b0c120c9408190d509ce03942a0902d1f35040e4588025052e15ac30f81030b2d01ae019856b0c3e165c4588235005e178426682bb0c9e150483e40338ad622c430f8597046a009427f802f0ece178426984cd0c061804035803305b2055c14890d5015611aa067c387020101ae30f84ff0ad6180c4588025052e165c11a826f03b900ee32080318c06098c0ee402f916215ac30f8597004a0a5c11a84ff0a46175c018802f02661904019c02511620a5c2b5861f0b2e08d409984ff0c06099c0ad4031867e0d1409c845b0c7e1802017c025034212b40d581a902ae0b642b5861f0b2e175c27f82410b42148c4588349068e04e431f86030c02117c42a804b096a1aec14881bd1e92021411384f5008a0654018802f019e01bc019884d1f0e202a019c28900be2762017c10b00d6017c4368791005e2262018c045006600ec067810b00d6017c43080310f0d00ee022806f0076042c02f806a8077088c2ab4033808a00cc11080ce8067042c035803b0066017c3c14221808a01bc1108089021631a4111c0bf173d088659f8017160106560ca86d7034f2c0c41e8cde82031054058c65308fe02c2072c4ff0c12180c259846b09a6135424485e10a4618f4062c1ad0ac902c636d87590c2901c608384170fd101b6162818680ab194c23f8615094a0e1c83b404b891212bc09c4025924a01b430084891162187c27f856b0c060154292839b0b2e08d4289857f0bca41cc08085e110aa04e42d08c0b0a6213d42da85b30936117c25a845b0326069c0d98045018a09b40588227010a009403880cf021601ac08283c10786017c07286530c2a1d5c3ae87610eca1a3c38e804b0f060acc3ce404b80960e240478225110101ae0358221126e00bc4d24221806200cc47e406b8fbe01ac3e2410b8e2e1dec3b8803b0ee9033e62c801f18ad01c611083c1078601bc02f807110b62164426877f0ca2033a038c8170ca2042c03884710eee0e24418410b8ee2205440580cf87121c6a037c10b212201c403787ee804b17940ca8221004a042c1f08ccf003633ca012c2350bc216841cd85e5019e105420d841d11ea208c3bf80250845033e09c849b019d08863d487d1101a01c441941959986007c662416988fe0f2434a861481cb23444738879113a22ac15680e4819f033c45b848108fe21e403888aa819f0f2438087090cd61d9434f87610c2a05a40ca8221019e239c30b88aa84431fb430b87d4832b262c03888f682d3264c3f580cf11b504062b5861f099a24940368601091213fc3018055074e0314137834308d503162b5861f0b2e01b445884ff032a180a036c92509fe187c292839b0ad6165c458806d091212cc09c85d70446139a036c92509fe187c292839b046a15ac864828f057604cc2ad806d127e1e5a02ac4ff0ad60154273406d899a190a02ac4ff0c3e15ac2cb80550c12180c2d6822280ab22c4147856b0c3e165c27f852500aa0f6c492839b046a144c2f28945091217f4058822121aa06f4137826d04c604cc2ad81b1034e06cc113899d010209cc02280c51aba0f6c36b806d00e201bc2f0880304820402062c3db133a43542b5861f0b2e144c2f28169212201b409c849b08b60314144881710661ddc418883b0ca20e2420a871a8513017c3e8406d882610cc0364273891212c47be4227886e089c04284b5027105a686a899d008a020462d8cc71abe35040b48825132e017c4494221916215ac30f8597032b0a3c081c23503b901b6036807100de202c40487ef012e2052036d091020612a40368817105e20c441d8651022b0e1c38d4103921e243448d8097894a0e1c329871a80ab249427f861f0a4a0e6c2b58597116208d428989450912015442a815f0272117c25984b5095e116c301828f016241cc2f085a104820f9c60585310b6a064c0d381b304e601142f2826d010a) (ReplayFast.packedGroup 6 0x11f405c434986920bca1e4ca0d0791081e2ba82068e2f1964564471387c207a4794471187c607bc4528f470fad16e60b7814e887f04bc12f843e87f702242dc439187f60fd41f483d30a420e4409c47098af61c161fe88a11e351c061e981f30842167425784dd0ddb122c23746dd889e1cfa36dc34d0f991b66135809c8017046435b866f0d0e002c81a88a48daf092435846d183d607a46ac4115895e0452366c12d01f51b2e25787448d7710a42eb898c8d3f0a3c13a4699825a2c42323c3e905c912f625e86468d2b3d0c08c469189d62d6a07bc0f700fd0dee2b983bb06f62662298c4f30a6116262c285890dc50d6e13581c286330c641ad86528d1f101404240df81be2f1a346c2df031d17de2fb8ad08d1715cc4078455077501ae15b806b04f119ae1ca90708cd30f4c210815305e516ee28080ab05a616ec29346578a0226aa1e3c35f078d16ee14f8090826316ec0984653865e138418645619f2a41c42b04431886204922c9c46315a20cb478e85928ca315ec152442d885a109c86a405980b20e5c8384645889a1e9c1964643805612fc25a84c08b770f2c2a0c31b05e504c632181310b760aec1b385408c87172c27283b9117a0c6431483bc8c2b185489c404d809a021211ac4e30c12178416e82352249182627188fb0c12165a320c573077518fe0d7839d00b503e64f180f88c6f078c8618f56885718cc215462987960aea30bd09b0c2b13844934609853618b2300c4f50ae6266c36e45ff82d63c922fbc4e507751756126814b21ee0b640b045cb8b960fd41f4819706b60c0448382f28b970fd41f481970b76138430383f507d2065c15d832c8b7704c415d832a8b5b0aec09c90230659164e1b5898e8b0f17ac058830c8a4315b43b4848b03e511f639c868711490e4618c82f30722181a019d02b00664082200c50b0262426c1b5913908fa12bc23385210a9d025e20080968acb059c255455787a6154e0ee859a8a9f17ac02d905f05b2413a0cbc3411295030e0cb80c2866f14040868131066e0b4a2a0c7a7027114d61798393065d112e23a844a8a6315b483e452da0c22a4a294d1390912426a290c36b106e0cf418583f10271136e1e9800089af15dc09c815f07f20ef2260cf1b07fa138c18841c381ce3f0405a81c30532452a152c4f907720a941de44b9801a3002259c3af14a2229215dc45505750d161a2833f027112ae0f79013208616a2254c00d002a2e92252c2bd056a0b6416a89cb028d126e281861884d30814134448589d63baa0e4d13101ba0dc42448a93008e03cc236418783d620420bec57b21f6153c0e4416f82de05f40c385870299120624886ca88ff05b4129813288e7100c258831088e3071c0e48a5904520b540f2446b88aa11342dd90d481430f6c050443f84a6217c09943c98cb20f2221bc5790392182430285052275108e314829b0e21107613787c10e3e119c4b480ba882b42ec88c8310882729ac0cd89bd01750d4e1a9837c85630ac40e243ef853e14848ce438984660262115c22b04622732143c2d9071100e614381c4806f00dc2398039219500de1f786eb006e0bfa1f7c665006a046a1e6c3591fbd0f2638890c103ea04ca123c247016a02f42468730878f0dbc09c43b5879a0fac1da43c185a224c41a683a3847e204a1cdc6d50e721ccc3438077887e01da1ccc4e91c150e3e18d83e9061d0e360f481ed1b790e260d786a086cb08dc8ac4217825219cc30d82d9042d0d8616b813a862f0f8c0f68078862b0f1479843098d8206da17bd11f0c990b462878f571fee430c49842c785c60b740b082c18f5a053215dc44d02710ae6278856b20f90ace1f78308840f14b410382b1923a0722156c0771e8e046a153c21101090a96243913f09ad0a5656680008523142436c410f86d6043a02ec4cf00b90a360348aa4836713fc0d9428b8a8a172a144c26113c90a1e118889085070e6402d427b891217fa086c501021909ce2788360849f05b455f423b86ea412a113c2950c6d089624488548447122c2c9422189820b1a0f0c4f50e41014602882d0836715ac3cb41a782da217a0cad1351329001e78f800705f9064e0be814e82d3006c00f8d88822b10a409c410b975e004467c40079e321a0403b80070231041e0f48810820b13a46fe4103827604d411590fa82030e741a5408f83c2023a072c4b709721542067c4eb192d032e1ac83531dad031e13d839f0a4d030e1508528817f0e8c46440b1884e0e8409c403180820ddc018409787de04e2047c135047900ee01d8e8d129e3752038c6230c0501be0d989c880db13b4785406b85be062202fc7c90ba9015626d80551c660f84721405587c60f94717404f9ac207ac6a7403b8076073c0e88d0480771d0c66c403186ca04e2012c2c5056e180a000c02511620a5c2b5861f0b2e08d400081ad026613fc01d8645006100ee012800111620a5c2b5861f0b2e08d40d6813309fe159426c803b0bc100ce25c878c805f18242598602800b06fc81682b50429000630f88b1004a0a5c2b58597046a077403588b10ad6187c2cb8235004a00cc036802f0bc2104c26689b90ece08ec27f8523052e144c2bf85e509ce0a1c02782bb037a09bc13681450c9e2f345cd852b09e601c40d3800500021fe43c788c5117e230c46388c1020a0e3c2528100800b)) (q (ReplayFast.packedGroup 6 0x33c76243a9877215dc78d844f07fa254c26b425b877e0ea20c8c88104b604b40c881cf109506460c88827019e215a425c1910e27004c5d7425b9096064442488271102033c58181cf09da13ac5bf8b7b04b600041df801d0e261e044448b0c909706442f9c8271102033c27684eb109604b42f981cf10af00743c089172116058c0a888568be7340c68985f31a29212e5ac8b7f16f617ce3ea82b9004a21720c8c84b05ea2124413850d1102033c5b2812d09da13ac7688ecd0f4a000430f83bf1a12073c07d871303d6354c76988eb183a17cc17881570a4627240c88ffb1123003c3c0484b9102033c7568b65025a342407d84eb03d6212a446c01f19f12226138914e910b14b45004881904e0ce44404827819e209c441c01f111d209e43188269103033c43fce8f10f3004c606487180223032436c01f10c7004c6004861803e3a3a42fc4ed1acd217600e878090b713ac6a248599f52046a110c2210c05022e1a8808a90af045c7a2811090ab3d0424988e890a707a407d485180262eda296c0e70a59117e22f80ef016d21362758b849093033c424884c909f007c650484d99421bf60098b9e8d2b046434a86b706421bf2425cecd0faa3b4a424c019019e211e0068c1c9087035449745438a86182a41fd14d017920f60968b4c907700647ff48378c3e188c0f24835802e398a327c4eb09da3aa2017c271122e24ec84540258c3e15ac27f8271122e00bc301864f09fe15ac30f8024886f13ac2768f10884713ac2768e8083e3414c23281f10f823e6c1378437045207943118422806f0f8401b483389d6317a26bc3cb09ad20c601583b8905f13c4813419d8cca1b1c0ce482b87ca07bc8654827819e398a412c4eb1d21208e2758e64903f13ac40f482189da3b2240fc4ed1de9205e27584ed1975205627584ed1db106760f5819d1e6d203e2758ca2901b13ac5b3480b825a2dc23ffc4ed19651f762768ea28fab15c43ee47a789da3b4214ac56b05291c6600e80150e310fbe25b83070701033e0678bdf0022033c1f787d5019e35f2302c01117b10fbe10e8dc884a331840068bc4819f033c38f834304a20b1600887d684a3033c38f8343043a259a067c7d5019e00445e740cf8faa033c6c787fb1b1e1dd4285834311e2157c27680ab0c3e367a10ec4670e3e09c448b908b07de08741628604819f1f543ff871f06860d0412880cf0f9a005c3d340cf8e3e0d0c1a082510022003406747ff979e0034634425188ce1c7c48b908b04a21ffa404c4ed17a1200e0088b928fff0fbc10e47fb86e20a4489847d58faa1fe60078bde8fdf096c099827d10bd1fb61a1907105a617e47ca85228fd713d443747e9a02e31ea3f3c517030d1f960cb88628fc7003c00a8b948fbf13a46ef45179e5e1ba41ef85168fb30d3421c8f3c8faf13ac61947d5801e116c27684eb186e1e5c619411d86860b4c8388439069a04723e8c4eb1d3d1f362758c028f9311840f947c589d63bf23dcc4eb1ac51ede2758d128f6b13ac78047b389d63c4a3d8c4ed1cf51ebe2768e708f5313ac74147a789d62e82294c4eb15f1116e00a800f173d1006285909b08b614a41b591390802084c18547a189d632ba3cec00f003600545cc479b89da3aea3ccc4ed09d63b023cbc91f00011e562758eb68f2713b4777479188c2142c3e9478f89da3bda3c6cd9500262f123c3c17f22191e163b88d968f07362c27c8d928f0336540098bce8eef35f43ac8d7d0eea078c6ca84e30ee20a54136872a8ee3078c3bb84f50efe35f43b887588eef1ddc3bfcd7d0eb2136c3ba415587be05523bdc16b15b90b060eb82c08b7310fc2dc819a8eaf281c0dc41e38ed6078c6be8775112a1d622f3c179042d078e3bd87570ed6078c6ca85e7003231a22f3c18d0efe1dd42f38d84824704ec091477b8eae1dde3af87768bcf361c6bb8d7b0ef61d841658d808207040c2f3477fa33605e430d82d905be0a1c0d487c304ee051a3bdcd871b0a35dc63083531af51de68cd89291fd205e40fd820b04991a3e064821110fa1a3c25f90688ed71cac6ca418d8a0605e47f490f7094a0632220c4410ed63de23b9c765125119c686d81790ce2466a3b2c50302f244bc87b818c83c7362c3bb87650ad21de43b9813503c641e43bd41e3874e36543bf80ff03c635f458a8da31b1e36440968443049225b23bfc5691ece1dea3bec2af0b2d1dee3ba8d7c8ef335f43ac8d9509d6366c3a1872a8ee7365c3b987778eb235f23b9c7650ee61ddc3b843b58ae6134c266846f07691dde3b28d7d0ae63d9c3bac4eb1b351dce6cb8d7d07221d623b8c1f308421d8c1fb83eb063a1dbe26a846e8ecf073c0db43398672225a3b2cd8b1b4235f43b28b15025a36443c48cd08ecb1d5c3b283a701fe35f46ca875909d6368c6cd84430e661d0c6ce8d8f0c66059c09a8b15025a255c3d789828ecb35f43ac8d970eae1d7a3b1c3d311da108417984af14b91d861a8837c8ebf0f4c21081f30a42235a3aec4e91b051d5e6ca8d7d0eae1d662768d9e8eaf1e94395474589da1e821c8c3910841159631985648e8715bc83c47338ade41f2398c56d20f11cbe7e686b2867315e41368339038d1cae00f8d8e8d931b2417f472983d63ca2081c17b09e610544ca824f02051c8603e911101051c7637a867b13611c6e43586e688fb) (ReplayFast.packedGroup 6 0xe3c22783f51082012e48988bd00960bcc180854e8abb23dc734853f803e004c6034525803e004c5f544998932389a27ec39d0ca512560ec81c482fb008427c817902fa466c338861b00f606a44e144658af60ad4238442b82e2068c4ca43a5802630e20e8c4eb170d023e04781d10856140c1d287d30882004c230c7a71bed110661b84ed17bd10ae0e887d3082b233c1e8ce0b09d2383a1d2c02106d63f64230435589f2179a0e8c08f03a206443f0841506aa0e0e6ca8375801e2f6a1aac41503221f84172c01d0f19074604780210a1a1864380413183a2073c4734095919612f4188408f811e0e943ee408f874a23640988355074a0b94010808f07060f6c16d84f106ea23dc00f8ed50682092427e809482630e940988448874b230c0474355905e023a172c08f11861ec204ac1e90a7e3e24330408f82620254172808f0fa61f72172c09505ca0f4424a42e59cae0256098809505ca0d5404787d3074a16b446c86f3003e180470043a585ca0d5404a8e7d03d63724731888d131203ea172c2e51cf2006c6ce42e587a20b9400d877085cb0f441728d43074a39f21e8c02106d60c642e584410c2d0e967318e7f0856363a172c09502d306446e44095826205a404787d30891023e01082190aee414c232906507d20fd404a88bd0e9a07cc1e782ef0bba0b94047844f09c200cc06180bb02ba157402b83a482d304c4715844907a205a224ac01f0e7a3652230c32f21360cfc220c4550a9d1056010836b08c221a21e8c3d109c200841b5909b065e11542f5839d0a9d0f462b6802106d6249c1fa8587089a0f4419684950ed104c609884f900420dd48818441204e061420a8cfe8263149473c81310b5b007c767452591ae13e41c881310042113c1c7852b0b5a210427282170b5e05c489a815b0a4a259c00f83408a4b1e8c86985248b5b04c42d6876a91ef007c0088c2491eb140443748d78b5a15dc27c8021071e3d9c227884109f20e446cf84e91b3516b6469809b09f200841b5886f124e13941f483f50b0e13542d648d38036230600e8e628f5b230473b4705816217aa098c5cb0bc604c2346c6330a7d0ade2878a6721ce0adc34687ac8983003400b8bc886833b4407bc4e91d99008607b80210b9604c41a1842111a500860108ca101ef130438288f506aa0b6c2e5813101ee0d0423580cf0686108446b8d2d1c3a37840f488f691af235c06781ef11ee00546c048f782d61f743308e13049635f247ac0211bee1c1638284c10fe200840c887a70fa70e441e984210a420fa41fa83050272231c11a460183223b52235c3190b9611ac09b44c1898218041aa85cb0262178c00a8d708c0313040108df68683172c09890f906820c64300893305d61a2a260c4c10e0b172c09883430842233a07bc5cb063203dc2718f1b0c520ee22f1c24505020d9c10944c1804238dc01084f907221e9a15dc4630fa503de1fe8705230a178c79184e506ce130423180f705750ede1ed83b691db32140c88c74831731ac3fa83610315086e10d8fda856b23b415a821b05ba09e2238c57b08e123b60e2914703ca0b5c13c48e783a636ea0e8ccd303a233b246dc4e918f5232667284e919c1229e281820c8043229c010819111a100863f88021063e006463c84ed196615ec3af83d30722108439f88c8918713c41c8406d80da3842440c0171b911c262bd820d09c21c24461402191420084440801911b631e246ec0131729236e4538cb503d6177c07d8c4e91b3217c69348d7919e349a469c8cf18f1234600c8c78919f13ac2768efe903343dc40c48cd8026006400f8b9891930fa418282351082231e1a382f2918b1424106454787fa43542bd8f1b0a8e41aa461c57b04d63f542528a5881ef10d407b48c189d239ea380cdb509da392426d872c8c8715b4380460185b61802249c4cb092516ee1a186568a8f0ff4321452187a61482143c3430b75068e0d182868983151c26047738a061dca2dcc5030b7114d619e853488ff05dc23f48bf87420cea45ec3cb120d05f627c817c916f118c400444189f21102395c01d0e550c0e1a183028c8b0d0432248b18a1e1f4a2c9c4ff12450d561aa8592915713dc1034319867a0c62084c3930211001611480048477142411d48a7914e19b23eec7dd1bb1229e27c83911143006444ec7ff18f111264448db48857092c224842a913713c47ad420d9faa083415e907484e709cc42047b18f623722303c65107d213e42bd8607108321042288912892711442498a6a913300743b8489789da3c32449cdb5084222262768e488927124c07e473f88a21cfa440c0191931101620284c309a210d4029439f80262f5a11dc4f106ea08ec0bf91990086052c1cf919290b30d4479e444f86c6181a03bc6e71e3e1a1403b41cd839a038a0c8c191019e22042278ec51cc61f84067844f10931e042f9c00f1839113e44088890be6220422781911092033c6878e6d039e00743c08271122e46240b18eed10b20d440f381e91aba3f0c1ed880b0875222644487e110c52226067885c9103033c44140098112002242bc01f1cad135e232885520c9113e26b844f09d613b474f84db1d45135e22781f1019e1e0400d84d6909713b468a482789da136c76844d7867213b44b384db1cf5113e22781911d31113e22781910672007c736444f8322))))) (q (q (q (ReplayFast.packedGroup 6 0x35ec7038e0908ca143c0da87d31b6603340f5819d18ee1cec0be80b88fa7143c5ee800d18ee3fac073835f0fa5144e2898d7c8fcf32043ecc00d17cd1e9628787e68a2711943d287f10a261f6428783b70a2e061c6db47f18a1e34b43f38d1a8a27119428987d98a1e06d417a8be7001a32040af80e707b60a7431c914f0d8e08fc0dd81e703861eb625b805c8a27144c232850f0a2e061c3ad47a59a4e119428787ad0f4a0d0c1db8be7001a320407388f10fa70cec86d47a58a1e0bd470b8be11c320f7c28b87a5001a18cc39c84cd18f616a40f381c28f5b119428987ad17ce0034640817901ce42e401f47ad88ca143c17a85170e721e942668e1317be172c00681e7038631e23d2c68d069a3cf421c82a3032e1e3607588008d1b465c7ab845d032d12061f2868c819b22b406684808e6b0f9439a477b94d6441c09b474d90aa0eea2fbc46301ce200442a85f68e7b25941028fc5228601f67e489c700fa0fb404c46638cc62b72395c65922b91c2600b801117290af638f8467100109860088bb28387039c8208fc2834b039c0238ffb034a062413082bd03851c063f9812481f3251c07c80468dbf04e447c82f30ca70e741128ffa8ca3007c6fd43ff89ee15cc10883ff11c9191e3b08c828c5708140738fc3138e4162314c01317a9188600c8c6e8c2f23a426a86110a5918560088bda8c0f2f6c3b08be685530d0c154443185d60d0c83882d3050e19ac31482f31f221b7c86884308c030f7c82d82fe8bf707b423e45dd81ce026402685dd06de101a2eec0e700a601747a8807c8b970f7c05c45ad80222f4a2c3c2d3050e114c3358561018a0b7c31583028aef118c0f94547886a134229fc4e91c29126e24d8e168a6f40a4694449b89d2387a24ac02b05e5123e1ac816b0e6912061ac877a88e70c7c1834471801e2f9a235c50107ad11961c78dc887fb15840d682df01220c0a1fac3e508f909567e28463068a259453581370826124c40282551f6e0cb425b80fc87d30d0c8cb8537050d0f5e1a182d3083211b426984d5091e1db21e7c2870cd6157a183c3071bee0f3c63c913106860e3c3fd8966879f00345ef43b785a61f6483841f983f212521ccc4631fb22b441a68805076e0bfa183cdf7060e0e646ec43a9818208240738a1f11690e66067838f1b92143c7a59075041a06842b785611c1e0a1c1cc438f80222f7a1b1c88118f10d162318a6b026e10941e78273900a09ca1a0c3d30a6a1a2a183c7f91af90bae838834307a610847c882f2857313ec27342b58a020f1c1a2832e84e70f1c196422d803e004c00c8b9f1802126c3eb41c1874a012c0f581c1025a03ec38941c180262bda025c04b1c96012c0da8019196a08b429f404b809602560098bf28097012c15a84ed05d6073c2758019003e13e4110831f036a09cc15c84430a56007431980950f0207041168862860307b41f1847c838313e40108cb3195e32540d388d50a0607040bb813306ca455c41689af0112317423981fb08d21fd41eb86250472167a175c01909d6007c27c81b5189e344c3b98cf885730bac1168103196109ce73f822d196d012e1398301039e007c110831f00421d6c2248e2b057200943c0844500950c160128294860333a4139c1b509da13ac00c801f09f21794139822d0f4a32ca175cc950e1e39e215acb3104b606d41168019160105260bd892d0c3606a412785fb02910a9637f910084e739ec73b86671cfd096e009801f15dd096612c8fdc84af008470142218042380c110825b04ae00844058ef103d603ec68742578442096c12b42638a1a186212dc4f5004213b410a88951ddd095e0108e3d003208840da8021194e08b61aa81af89f218648cd81790a1a44bc30d82df035206bc0a390db01ce09da110c01f0441088e18f885c84430084736421b81ce1fca10ac4851c0505f61ed815e82cb09c448b908b0a1a00948ce829d0c42088205fc0211ff60c4402080ef1401023e74a809f1049013e0c88e028097000412d8294806721cc0278d32804300cc1fe802100960dac49386150616138c17583b8809700cc1fe842108c2012c019831f011e151c019808f017e0082047c08f0226059418f889882cb008401987f107fa039c2688fc3045a085416c82bd008e00fc1b1805a817f039c48c408f80660ff405f808f1125057e2688fc3045a129410a40bf80660ff42108449004200cc1fe84f9071e014c395408f80660ff4010861909ca0a92025c02100660ff42bb83a880671fc4047846b00660ce43e98461011e11ac019804b0e122262025c17d0ca100ce047802108d615ec05f803303e20ad43e983e9108209cc26a8363089e181c238825504c218ac10d82e302b60c02019c0bf011e11ac2bd804b02be0c14278816508e21204131825704360b8c0ad81890066088c180d0cd0681012e04780210af613e4328838f089e0fd402540bf811e00842bd830102be1384278872b03e21f4c238825504c2086c171815b03120ad41f483071082010c05f801f0f590e4646788c8856b15ec01090d512a60f2c420403389e213842bd802114d604dc1e788bd07ea0c1c15a8032860b023c3e98464856b02fc022416580420f4c36e842102ca191c1fa83050bd60e74179415f811e15ec010838f0722113c23888411226057c15a4301811e00842bd84f90ca2) (q (ReplayFast.packedGroup 6 0x1c706402b94de2a140bc820509c6299c4e281450389001e003802b08ca0ce40038dd8805700ac701420787ca07bc38d8fde823f047c19e402b88e600ac183890b071900ae693802b08e6081c232857504123f543c0801d060d081e1cf8dd68057081c2398825058e00ac42a864705920e32015c46505ea080c3c08ab10056003c30342c987be1d84247420384d6039c1ad8617112602d40fb820309ca123457282c8871b38040098be8840f11cc232838d09ee081c68f8dd70c3a0064638438d904a0b1c1c6882f023f24ac0bc8765087e2714118811e871b20bc19ec20502f23fa44e284e1023e08c42ea42c79bc637843b08dd684ff0b4c36d9070820f03348ce40ad94de081410690751e963e7427183b2809f15bc106402f83da0e6a015ce2310b23802003ce03009e00ac003882f08ca00bc0568106805f11942878241005e436421c82d307a100be1a68359005d013e015800708ca09fc28680af058e013c6d942c78ae2033c16385f521b237dc3728439088a1c943c08271122e14cc305427f9c0609fc6fb890b1c250b1e1a88df684ff119428780af04fe0d34083c5f521b21ba421c82d3020e1d6a13fc4650a1e02bc1f0919720e2446c13f8e130eb622cc6be427f9eae465c19e868d08ba01fc1e8402b805609fa15bc78104e2224a13fcbdf002637da123c013176507f626984cd08d1022e5498ffb00ba417c26a846911d100ae0678e030056001a040c801054500ae045802b010231540b6c00d1765020623281b505ea02b404080c901d741c420c82870cd60e02066c50f05aa0b7c0c790f6819303242748c7b001a2f82064cc7f001a2f92040c50f05ea032415b83d7058e033421c8f3b07b60204258847908d90206287856909ce0f5c163919713fe446c26684b501010336287856909ce0a8c7ab917322360fbc1c084cd097e02068bd80990b3216d404040c985ea032421c845d1e760f6c07180eb20e20332075c38109b20132071c0e90166067c28d90e6819b143c8cb868d067a446c03f40c98a1e0a8c7ab91730f1a0e02056c35918f100ae045802b1a4d01fe2b485d70ef900ae232850f036a02b4064834d06be159c1b7833b007e03341ed802b010a013403f81e703fe134c04390b302de11b416982a32236167c1c886131c1d03360b180ad0a1e06d431c865f1e761b1c1df843905a60a8c163911b032e05bc1f9808500fe079c85981b71206167c09840c98a1e3d5c2e889ff099a12d402640ad8a1e039c14e80ad069a0d7c1b7833b007e09f40ff8fc307b60fcc3f28f3a815b143c8cb8ffb067a0cea045c4650a1e02bc120808b04a202b46978d2b09063302056c50f015e13dc10880c90e420d9404c84cd05ee42ba045c08b06b211942878241015a34bc69580e307b6033421c845d05ee03ac11f83ad0b1213a43738f311a520bec1df8343203503ae28780af09ee067c0b681770aaa0a7409981fd0b8e08e409340e386b23cec21c80cd89d20b4c69440ad88ca143c1208211015a0f6c153808301d642cc17b85c6815b0d6417f86e7001a1bec5f29015174d022e232850f015e090462a8c7f042203240bb8c4b078a00bc1a690ff0cbe0f6c4a185c6805f31fc83888da800f1194017808b019a001c2f2813d1c0e37d40f683e506a240c486588130dce1b0c39381b70b5209fc31a801d0032038a003c85507c214342f281ed07820d441ab834f071a2a3c5468247163e36c40ce80070dd61bfc39d86c10bd2180489683af0b4e414420f847b015a112a1e0d0d90d26204c056823f062e1e021c6c35106b231d218bd0d910861a4a123c179122e11c2066c0cd1c12381c6fa83510f9d033617a8069081a06d41f0831703da033410c8247156203fc4db424780d206d410c831707c2091c7008dbf06a2436441589351025091e0f682f500d210343198481137608fc12343179c46242c6ff40cd80d206d406686470bce1384498823f0902204c1a88e00819b0d643e780191c01022e232880b005e1194287808b071a03347048e071b660f9405c819d0e7503361c684650a1e0f8431c86650d8e06ec11f819f02c6046c6df8dbd093a0332045c4650a1e01a40458e091c0e1f3c1e0835918ed022e232850f07c218e4344808b0fce07b4066849d0cf2320a066c3e108ca143c31c86c70d1241441db8517062e08fc39c80d5033e439c36a8d87053a4672045c50f00d20f04708402f88ca0334405887308e21194405850d04e200bc6928df5112621a2017c46504e214340178d2d1bfe224c00c8c80805f119448b816304e214340458893005e10e47f88f3d06a223b2045cd1b0116348a449c0e71f820a748a6487388ca0334405887308e311c43c04873901614341388931105d21a600c8c7690ab37fc0098be6905f1fd446e8c7490171fe410e8d7c900b3fac1b781c288e300741ba40cd819a11c40078bdc88e311c40078be90497111c1258900891f123c6d840cd819a1e04412880b100920964128d24900b20b423281b5100a388c6ff83510886006479d817d1901201623281b505ea20140af884111d2132c4174841895e11a4417c4d3080d202e405882d9bea004c5ee480b901620966968d2f0ec2348a405c46505ea1f4c3f388058fea191e3238c748feb00643f8c00d17b51f4e0bc85138c2e3fac073803f128e4042066c5131a4a) (ReplayFast.packedGroup 6 0x692159c483050601cc0d2836b0c290ac60088be885070a0c2418073003e374c27c88ab1ba21ec42b782b103ce081438383e31a390a0627c828100ba2802141c28306c50a8e27c820503161f0a141c48300e60a8c14187151b890a0e45584f910de249c1b584e5219e0ac4213820500f6102c2158abb095e0a0c19642a3879e22ac27c886f124e0dac27290cf0562109c102805d0815091e27f85791f3609bc3e081f5106e40b2015c22b00e600ac6f28247003231ca123cde5003e370c033801d1aed019e0bc806709ca41d2015c22b0056091a122c0151aed00ae039802b091901fe00b8c7280e708ac071807f00e6234203fc24500e6120c03f82a30566033c3f842b3819e23b2151c50d09f23e2c0e6c1cd1bed09162178244832b13e40ca81b1206d091603f80cf1bed073627c83d102130cdc1a1810d0502091489f810880e7376403f8483039a112c28686190546100458f8cdb1b620e0c286813d005a179404d8271122e224c0b180731a450a9e00e8dc48547033c0b6425192ce199c3d841cd9b92120c03f84010237007c6fb407383d20224330811b055a1adc35a83dd0d0e1b0c03981cd036d084627b80e704220a9c2c788ae844313a46f5407f80fe08ac071c0211bd101fe3fc807f01c609420b6c2211be9038e071807f02da084e238850f06d644e42e882ed061505b603f810f9afa003c00d8bd481fb006c4b340e3845601fc6bb800f17b101fe225810f00fe0326638800d17ad01fe701810f09060b4417380a100fe2bfc0068aec80ff384c07180cd063205b427a836904260d9c07e8453225204e403f80c8842713d4346831b056505b63f3821302da0c040068ba68427312c1808c5481fb0d9c151849701f9038e066850f05d20d9c07182a305a6065c369911b04260bc41f8830f09c612543f4848f0fb1125635d859681c70ba41b3831908a6038c192813906360fc424a448f8546125c05d800d047e17fc5e942e98d1a0c6c43a42e7810237da12cc4b108d1077e12c80bc810313e418c81d503be0d9c24788ef0102114c173813905d21502247c4f903be0d9c18c848f0546114c09c831b07e20912247c5e307e2065a087c48305a237dc287831906d644e405287030fd61a3488d84e306360c2c087876907a112361158c73001a2f62241c22b1bd1000e287817912623fcc1af833b21b6039c86182d3000511e600f8620885f007c6e442d185a218a400f82d08827123423442d185a20d8a201c419021a0abc2c343f586320a0486783f108060bb43fe813885a30b441e7822b1c26091c1b580a5063214b46ec896704c21bcc2d642d185a20f3e30a8dc485a308ac168845308ba091c1b5831909f20c3418d813885a3091c1b584f9061a0174109832c848f18146e1422b80c238320fbc2d703ed080e21785c280cf05e41068fd5098a270c2708201028a466a030c04508ca0ce4030806681431fc463a407d8af6081483d8fd51ec201f2030c007008a15ec232822b04060c7c1a88013003a01843c0826b1faa13140f38ba703962ecc2098aed08a22b9405a80d509920284865420385a20112030c045000e018423282f504060d141cc82471afd080e1018780848f0d141c8875c8457119400380450c1e00ac08f822b03ce11e41a88247079e004c5768be707ea2e9a23cce01163e37fc66d83f51a4508ae0bc857b1faa048411581a30275107e073841e808b0114706439f800e0b840228465000e0e4470d83990a7d000e0bc8003103109de28181791256107c078d0f701e209da1c8c34107210116003804508ca0e7c003804505c237da1cfc7e105c222621a0c50f06810e4628782eb073e0e42022c0450897004c5ef441f82f23fdc86d87f3072e0494270833a87df24c41c5d0f70715000e498826502f2052c17181a9000604821e7ce231652339c7ef83e507831b9c34288a487470fb436f40459bee0114232850f000e0e641a083d0808b01141d18df6875b0bac07543a388ca001c1ccc50305d60f3a022c04500cf019c417439185ea0e8a033c2f5000e1194287836108c63f645689173070212ec45b4045800e11941c88df70a1e019c6f18de11bb618cc1cc83ad1a3e081c1f284ab069a058c0cf90b90c6e01121d6c39f0fbd0e662fb8fd91a3e0d3410340678732019c17a83ad1c2e13a41d18e1e875b143c17a81eb033a1cec1d18f6301720f9429b43a387a615b40f984210c8a3d7422a840f030f10a430440678a1e0e7c24d850f03d606740c386a50e7619fc7b186330b4a0e8c27481d30b0235fc0338be087472f940078d82873f0f4c0f984210c8a14d422a83ed02710e662878fc51eba15b41cc86eb033a126a1c8c00708ca0e446eb838d1b590e462328007072238046ff8db1073e0dd43b8439f88ca336c17a8b1f0fa6348c1cdc3e50bf50e46287838d1b7e36f41c88d71001e2f4a1c8c5f71fb2346c1a687ce871b143c49881790ef243dc7e2838b84ee0b5c16c813b07150c5e1d1831683ef0b8c0fb872a85a306d418340ad8a1e02b2015c50f14de00ac0bc82d114ce41d4350835f23250d863f1825086b7133425b84bf0099083e0f381ff041e1c2c0ab8132867b110c51742c98a1e05e487b8a6712620b2487081fb04ee04cc07381ab21b50b26287817921ee299c49880af100a048413b81a906c10b1e0098be2800f))) (q (q (ReplayFast.packedGroup 6 0x8446ae4003805e0b2c0cb802b000602bc28187c4800700bc16581c3032e000c0f085e709c224c411f8ecf1e0e3a846b2844311c500ae003802a83c300bc0cb82cb1e11070e01782c90385065e030802f032e0a0c3c0801d03c1092e0bc84e107dd078614187811daa09dc0f080af09ee140c7f481e709d63a4475784a11aa90786275824b03c224aa13bc2831daa1874141878109d609dc125cedb1d22092c757428382f2143c1c5819e832f01840178197063e070c14182cd015e140c27587951216358a166c197050600bc18f81c30bce1384498823f059a3af44858d68859b110c3b08a611aa10a0e0178061050602bc28182ab89d63c0a141c02f032e0c7c0e185e709c224c411f890905033afc7538d6b04230d44409419780c200bc0d88197041702bc2818ffe832f00bc0cb81b10386179c270893103c308fc7698ead1d1e12046a941c382f20b2c28941b1800600ba0cbc02f00063b52051c01f014506064468cf4814700445d5409780262ff2017c0a3005e025c0c0822d1cc5028e0178097030208b44474097805e0dac867809710ce028c34781e10505028e017836b219e025c433818109f223d44b384f9124e0dac36784e511ea433c17782ed065a1b2c245876900361d1204bc02f014613e4493836b012e433a0c0c02f017b1c3c0308dcd0ca21c3c6e684f906d6249c867801b1b02025c051c36b05020dac1fa407780223042017c02f0386397a02dc01f1d5900be017805b00ee23043c0407780b600bc38a407389d61e9c3998ecc805f070c0c0805b005e061488181e700e622ac8c38e6d01460f84105807719e233f422181b11e56035411f8047017a02d41bb841280ef0f8403b84432202065c37f8b390d8e1d9a03bc3e11cb62d1403b8197064217d2105ccf51676394c069c8a5039e1a0418440a389da13ac6a480a31a8901ce01781c30302016c0a280731cc2004c5ff4073a206079c0c28f7900e6398c73f8443041606c2039d103040218ac27981850ce634fc6a58d4d06fa13b41a68d4900ba010c0399117059900be0e18e6d00b600bc10881c301a609d64288d3e805f070c02d802f0c5639b413a80d39cc6034c485829380263012069c013181100be0e1805b01a600bc7398e6f19ee39d472a8b3d07363502017c27507c200bc149844312162d0467d8e851cb207b40cb42939d0e3a2472d8351062d00be7338e691cd633d40178e5284eb34fc6a58d4d0ec2351a10dc01f0022306a105c0d50fe507ee0088c288387016c44140d381ce016c026c04d01a623a20c0c1811b91065e1f084b28303016c08d41459ef213cc0c2821b042d016e05b81810056016c0a2418180b6060423589668303016c05b822b09d6006c2358d9a828b11ac3ca405b80b6397c092c011182500ae0158dec80b7016c31581250a0222ac05b82d308320d0c8388587032e10e4229834d0ade247c180831309be165c306814505f61b943a78eed1de217bc7794145a0e20d34169843904fe35946b482f90dca1d3c2f78d6a824b02dc13a822a80e70aac38b405b816e016c0398eb8816f13cc05b4073824a140403984f710f6161a039c1250a0210641a190710b0e065c48f8301086601cc49c8181028a23ea092c05b0f8a08aa05bc371030a04948984073a28a151a02dc1fb0a56018402d82410b0e233a02dc1fb032e1334269805b00e614ac05b834320e2161c0c0891f05e6137c47d8939028b077416b822904620c2c0a240b78f2a018202dc0e7016e11740fd852b00e60184108819703861364105852d028a0c9416f856100b600fc3d1879483f701cc03085010f2901ce17481fb0a56065c26984cd05260d0c8388587123e0904179818109be138c2cd893903ba0b5c114823100e60c2e01e812086030f541794181842e16bc0c0803d0289065e180836f078e065c443430180ba065c19742e98a020a4a168c9150caa04a43868b968527018413ac4eb12ce0044619421389da13ac6b641fb80c209d407380b708ba10e410881c303ce07ec1058213028a0d7c19282df00b600fc86887a3042a1e8c27589671e063a7c7998f0084eb039c05b84e10652163c109c2110a5a13642ee41b187c22952092c0430c7e04920d2c03f0b46016c80c8120816f02f440080b706620a4c270856304e9051613a883e821f11b4267836f20c5034e4208469099a014a039c0d30d3e02d2026c4cb09a6101c026406180e6008429580611bd10206118813b028a07940d8859280e714ac039810f067214ac04081a506c1043e087811b1b91043e29580cf021d069604084830426043a040c10f09060b4446884830102043c16880730906043c08981a51bed0b4622582d085cf1384271820c85a301cc6fb82b384d6206c2718702810302046da41a584d603340d28f4b233a067a040c10f00e6019c4688080856305dc3e34081821e37dc03980670102120a087ce03021e0acc1588d73002a31ba159c10f08f20ac46e28483034a259a158c10f0e11069618c8402821f0694087428386d6153a0d2c1a50c52007c0d2c48300e60a0c1588cd51ba636ac6e2836b034a34741598dd109ea0b9a159c3e303de11f458c42b189060a0c15882b305a2185427a836b05cf249c186809786320bb43fe809685a30b44173801117cd0b9e1f1856485a336c4052875a85670acc13041a586d6) (ReplayFast.packedGroup 6 0x1ee00180c3063e092c2f386710ef23fa4079807b09ca43d20f0c003030e0b2c0618021083e179c2708931047e24241408f08830f07840c3800312ce14c43d841878186001c18f8003030e082c0eac0210f363ae475e8ebf084207541ed8b591aa217ec681420b830e030c0f0831f00061ec473c8e7f1cfa07541a887cf1a85078600f80c2830f001c061831f00061444467856d01fb03f4273414586a22b7207bc4ed09d63c52003c0c3063e000c00381451131030e00180c301ee061c41380c301ee37da0c3c0c301ee3a3c06180f70006061c2988460830f000c06180f703c2000c01087a7030d0786010856d03e60f4c2108439095e075420784290b36165c0e5860d0c4e155c1148231024205e47318ed5049217c43aa86c7037107560f98421095e0f4c1f6875f0a42039c09c88f9118d06fe07380b481ef000c17080f7000506a61c6800281ef02dc21840c3818603dc05b8003004213b41cf82208187030c7688003004202dc0d4879900060b8405b838d004206a432780b700060b842758f151e223c4c7408249090235b42fb801b1b4906a61cf8dee830f01146f240c38352030c0c38ffe8353030c0c380030042379411581a389e6409a0c3c2e10005030e0c380c3016e3ffa0c3c0c3029702dc6fb40fd8ada0f4c1dc83d30a42061c11a40c3800e3ffc00180c30ada0f4c3228609046a176c26340c3800615b427380bd87a615b40f98421064e1da41798c670536109c16e85e111fd00be07e8774800f000c010804502b9000e001802f09fe001c27c87490006001c27c802f136600bc0618003000e02f433381c10fb9030e001800709f202f40178667087a1e9a05ec0070e1e02060308e0c805f000c0038263005e13e421e822d1ffd01c60308dfa805f02f4003c003000e0b2c04081a300e200bc3c94071800e020416580708103000c00380c3010200bc068c79b1bd1020600380c3000603440bc89170f020b2c115802f09da0074768402f82f2143449882670fde00bc7a9877909c643dc30f895b0b32020409040d18006001c06182cb0a1a24c40d387ec8187000c003850d015e0b2c061814b037d030e00380d101861e5400380d11bd2030e0bc8003122e1e0416580c30455034600380030a1a02bc06881a9037f3b0c2758df08353000c28680af0596052e3da822a81a3001c06887951bd1034600182cb0456233c1ef81790a1a052c87b8f53216e010c1af834d122e24c413386a121b603cc3bc82af02c20b8c41c882922f6079c47d85cf0e6d030e7ff89210f89001e003800301a213cc2bc907d0006030c0688fbd119d0346003800301a206a40df87b08353259c068c0070186000c06881a9037e22ac3d3801d048e1dda0dfc4ff115628342bc83c90002187c16f85c90b3206fc04088288353000c3cb841d09da17b20adc4ed0f65034606181a9000e030c001841d00361dd2061cde9045613cc0018007100e08aa003c0c3000e03446e384f300063ee43d740c3818613dc00185711ece056a061c0071cda075400381a302b6007c410800301861c520adc00700e312140d14007800e215c00381d51d1d001e0ea80710f0200740ea800700ef01dc72e40718006056c0f0814509e606143398f79220613fc2b88915095a18f403841e182b6000c0148003000e056c0ae80c30f35056e00381d50006082c27981e102b63ee43cc41e183c23792105c00703671e540aec0611bd9056e00f8dc2800f0754105800710b901c62ad854902ba01c2003c007000600a40a2800701a2000c06187b081a3007c10540c38c3e00042b584ff05e2030c49288e108be06b40ad81b305aa0974068420b83aa398c0ea888e83c313b42758fb91db1001e00389668353007c7ff4007803e07547ff81d503c2001c0018dc9220614147bc8185035215c448a84ad0c7a1524311860304ba1c520d4d10303ce13cc0c286730a0a3de409d855b0352152c2c9834d003e37fc2c18dfc83c30784003800309e6372c2748fb91b9d078600381d5000606142828f7f0c7a051438a41d583aa02dc0d1848500060b4c23381a3041607820eac1d50006082e105879701f9082e00d87b0818b0c0c06280aa83ab000c285913308ca000c0ea81e18eea1e5c3ac41d588ca000c23382bd05a6039c3e88677069a119c16984eb0f2a1ed418b8d62838707b482e90308363018470241af89d62efa0d2c4eb1879068e0038de6832f218c731412b82f23fdc86d83970349047e1ef8d6e80cf184412c403989620172017c239045e0482001c02f0056000c0bc81d5059600e40338e930026303a033c039005e05e4015800303aa0b2c033822d023e342a033c17903aa0b2c1638dfa80730184017802b000600e41aa817903aa019a08fc039005e00ac001817921f6079c4ca812b09f207540e787670d7e1a9c0888151028e16ac2d88067845a082a01cc02f005606bc001402b82f2019c08f802b09c2138c498814b21ee097c35081ab026607d401c81208057047c03381791fd2466c33982010346093409984e504a6071c14b8146800700bc0018283059600ac12581e3032e1dcc275801d1d8d065e017800304960b2c141877303c600ac0cb82cb09d6007476b4003805e0b2c0018eed000600bc165802b036202bc2818484836300bc0e180030362179c2708931047e3a647628eb51de2)) (q (ReplayFast.packedGroup 6 0xd0c062827f18ba081404680a909c60522046c045040a0d0c28085791ece3cb4860824f0bf202344e2410380b2040a0a4c53b0cb60bcc29a90ad0639040e00b84b88153011428084e70ade08d2046c32b011a3dcc2934059808a22ac03982f5008a01640bd8509067202a483a878109e60054077405980b2040c0ca8149196908760068c38832b01cc0a4821d194105de1028127056204a20a4c019108d040e02287bb04a1016603982f5008a20740d380590f4103264558339020501ce0398c9d00e6032427c804501df1ffc39987a0819301cc07781770192090464940c98472094c022814909f2079c45581950f4232dc6588cb5192a2c0406483e3003e11f4626425398ae00445c841778f4213e4022836902ee094638c878081df01142bc84f91ece1e82039c07301de13cc1258044849f0d0c3d190d1065d092e3cd87330f29058627980450e6608d2054c04502f614240a7825f0152151483a84f307ae0584879824f06da0b3a122c4f3008a1214399879280e7006407784f3008a0b6c039422d85561ccc44b410991560112077c109045a03ba084c22d0212091400b8e5e848b1e540d3c50f008a29bc11a83d7034e09ac38b422d845a09140fac019106905de28184f904d6235483a814d034e05dc1d9813303ea3e72122c22d09f2011441d8743048908b6084822c848f11fc3e3422d802e08b211cc2a3008908b60ca84f90192259c27c80451eba15bc0ca84f90192233a084c109008a08b400b879b1cbe09b43dd82950f2908b600b84f9045a3e2c2868250845b01142bc84f91ece233a084c0451f420424116861f018908b608488a909f21e52084c8cf02121e6a062c0ab0cd60312022c04918f20114024822b002e00340ea8bd480ff0f841ef8d5880b300343eb40498092326400c8239009201fc02c85771d1d016611c804900b208b427b889f1d1d08b6022804900b208b446f40598fa2012602c80490df9087665b8ca70ec232c202cc049047201fc02c8577194101660248239008a016465084eb043a09060088b9c843b087428083b7048232d210ec011174101660248239192a32840228ca70a1e09043d083b71969012600c8239009201fc2bb88468093005c00c80491cda08e4024804512ce398c28083b70482003460340498032091c11c804500fe075410e8ec505ea143c1208215034e41c402c84191f2a2dc47768ef31de230a468784bd070202ac3198049039e1f2c2ca8534848f00640228239108e13ac0068c330a1e09041db8c38843b087448b817b0a1a09040128ffe84731ffc11c824580321e9a11cc239008a01fc17a824508ce0b4c40b4239802e08e2122c235102d08e6276804505ea01fc11c823509d63bfa11cc46705a60874211423581d613cc83882870ab614f430d422d9d4a0edc74c422185c20e4210bc2eb0179084600a8780841713cc4d0415d802a1302050c0a109523122050c015014101fe03f800d002a2f3a050c00f171d01fe22d8c68808b0114050815d00fe370a0aec045014207540ae40a1808a2344022820b05b60282105c06118fa07360068be2808b01140e68c9c8407007c72f41d58a1207520f0c3ad0f290756279817b125a0a2c33985d4839b01140d4c00d1825062e0088b9e808b01140c581a9045a32820d4c2db09f2065406487a08317062c11688468317011427584f905b60654064800d186503262808343021a02ac2c58656808b062c02280c88317062c0228e8a8317062c33380450fa1062e02287dc821313fc27c8108808b01140c58c9c80970d0c38f40458316011463c804b0cce08b4407404b822613b42758ca519761f540254045808a142c18f84f911520732022c18b008a13e445484ed00222e8a0c5c0170089052627c818b21f50116022814904a2370a0a4c14918e605740bd89170489061e0308ce28293018427c850d1ede05247064045808a094472f40458a1a061c27c80451f160da44674045830e13e42868f8b0089061e0958c9d043a044c3cd88a9002a1e0a095cc9d01df00647564045845a1e9a017c003000e13dc017874701de1e0400e800709ee000c01787471fde04ac1f380450ae63d9c411412b805e001c27b80030e8e1c54077c007005e0f9c02280ef00061f8427b812b00061f8483283d3084504ae83987b081df001c01783e7008a00a4001906507a602de27684eb002230fa017c00701de00bc09580b70596000c27b857320fa208c00987cc8257004405b84f7000615cc83e801f09d6307a017c007005e03bc00f800307fe13dc095834d06a239e40bc82d08257000c00384f710c605e43b98fe90e02079c06a812b21960f6c0098421029713b42758c3e82570ffc00981ae805f03bc003802f025613dc73187731ffd04ae447802f800e13dc0018915035204ac0178966825715cc095402f835203bc001801109d613b461f8577005d04ae280837b089a115415a864d09b20fac101868a81df08ac07782cb085d03ce1308d1c81df052c11540c38fa20112003c0c3063e000c0038899000601ee010905320ca135c21287ad081d001e003807b000605e420f821709c2138c498812b004203bc05991090779001e00388570185001e00181870596001c061831f01e600840ea879481e7061c061807b083e07842f384e1126208fc165841f002630d461c84811779) (ReplayFast.packedGroup 6 0xf1438e869a83c3453c073915e839b006c401410986e244c406e81090a59068e28081a3065d069e296839d1ff5068e19f852c82db007c0b6419d83d21ac20cac1e90ce90636023803f072e0cea0c1c0190df905b60088c22811b07a404641618e2a0a9a0aec12d16b1056e0068c22829304b45b2413b825a2db209bc8d30ed5023640883e1011904a686c8127a0123f1a019c1b50065048e0ae8194822b00840b6410989b2194a082c4ff11c103f6292849881eb000c71e40ef8ad207e2071c18d006900be0178034800f001c01a4003800600d206cc5090ada038407e40d787be0674152404598f201146f4808100320b6c6fb40c98ade226a041c2db021a16ec2b080c505be269a034c55f050d01160228069001a2f72034c019006a020c03480c91b7a36c401a83b70eb5032611589051b6102b618f8439088a1e041388543122d020e00c8082811b3cbc37484a305fd020e440830700d2020c3f887a50fb1020e11589051bed01a603480cf0fe901a64408035089201a404687f5045601141e88509036a0bd41f4907920e20b4c20c828704fe15f4235834d06ba14e421c88d910ee235479d8139041e0f6c8578082811b01147014069811a01a405680c909d2005c6e540c9802e373a056c22b09de41f42ba87dc815315d4106408d80d208ac4e087dc80d30114183806d1c060d4c709405985d601a2022c0e30fea033c11587f50a0e0114034805880ef141c2b98f5480d315b41e981f309ce14d43228609022a108202cc3d1008b08ac3fa850706862b441b04035806a042402c4035806a00842418045050a01dc02284f3006a01a4403857b041615ec7cb84f312ca37e4091810480d301dc022803503460c7c2798965024601a203bc045006a01dc2bd8f97041613cc4b2815b00d315ec7cb83d080b300d463c8059006a380a02cc059006a0114034808d02920322046c03500d200546c2406980b200d4022806902922202034c045006a016405680691f4213cc04680a9040a03640938129027608dc39040a99a4234bc1a98d2280d303bc0568069081a00d4146805909e6011409b8781156203fc06b894101ea0b5c16c8201015104de07780ad011b016401a8045011a05841e840ef80b213cc40380448193005c6e840ad808a00d402c80c91101016601a805900c231f203ec0611b01016601a8061039900d609b804500b201f427989650af63e5c056820b02b600d440b40ad815a011402c807d09e625942bd8f97006a069c02280590af6082c03e40ad80b2068c03ec07d006a213c01a804500b207843d0407d806a02b40778c95006a011402c857b00fa0842077c183006a325401a804500b201f441940ad830600d402c804504aa02b40778c56815b02b45c8800f18a5060e0c181f5119a011402c857b1f2e078403480350423229c19c81230ffd07d60228059030615ec7cb81e1006a32820f0c7910459069e0918816832b1e7463141838f4200d600b803482b7008439f81f30842116420784d9085a403a091c021032902a60c1812280ef0a140224035806a011402c807703c215ec7cb8019104501de01a8045034e016201ac017008a016401a807703ea08440ad80a8842300d402c804500ee07d42758211003234fa108c57b05ce41e400c8d5483eb0aec7e2850f0a02259442d419583e61efc2104077802e084402c82e1006a01dc02c822d00b2011427684eb032a03bc6a24195815a08846b64035802e00d209bc045050a016201ac045115601dc0228059006a06540fa8137003239a209bc0690af609ac7ea84c5092608c41ed813708b23e7c57280b4846300642bd8fd503ce3b841ac82ff16da0f0468641f58422065601a8059008a065415d850f0a021ea20cac059006a0b8402c84eb002a08b46d34035803207d4275819500ee0f9402280590af608c411988a71cce39ac67a8359079a1cd43738685006a01d40448b3a84670f940658ed71dba39947ef8fd50dce079c435423189d6065410841f589d60654022805903e208420cac07700d2011402c802105c206541f2822d03ea08c41e686e50dce13b43a787270172079c83d823f1fa210e445881f31d0108c60068c3c845b00841d641f5802a36a203bc059008a01dc279802104950786279857b1eb5069e2bd820a80ef006403b40ef8e7a011203bc04500b201dc07780211d590656231877b0c5e0cb424888b681df00840f04077804214543c88076815b143c05680ee824315bc7ae40ef840a0654271881b0a7603bc0d382310241069e0ad820514de03bc1268120832b056c1028129024e1c841b28a6f048d05ee287804e829305ec284907480e715bc3c9405980b2091402c8ca700b201cc00b8e6c80e7016403982f5008a052428188ab034e07d46548c9f19560d440ca8cad045a056c83a8c5b02c61cd2116c85d193d07d617a81a700323b120d3c045103a069a0cac0450f7605de445878082b70b9c135817681df0814077414980b21212077c47f04661c8202cc10900b203bc0398059029213cc022815b0e6601b47cb857909e61ccc0ca87a682b70524022815b1f7a13cc3da8fff032b0d4c116415b808a3e840ad881506a603da077c04509e603ba0a4c04505ea3e840b088cf011b15bc105405980b20234081c1f5109e3252054c0191cc50236081805900e60bd402287a10a02)))) (q (q (q (ReplayFast.packedGroup 6 0x3c3a0acc7710142078a097c12f087e056413e819e825f299c09790e682df10fc0a7816f038d02be01a80af0056001a08ec0611b71037606e811d02d104ae0508fb8823b06441158045063e05fc48b82e481bb05a408e819100c20644022823b01b904762f2813081bb064416340d7825a2e02056c4ed1715028627084ef02f2025408e80a1025602b406e80d7074a3b4a06ec4ef09c205e404a811d014204ac05680d7187200440d240d7839e0f7c3c49047025a1b043628f1f1e5e145c17f83af06422d92056c12b023a02540bc8045015a035c1ef81eb1bee033c07480dd1c26068c6e440d7815a01142778dff01d22f9c0088dd0815b007c04a8045025604740bc84ef09c613847088dc9231208fc06b8f35015a384a095c09509e204ac0d48009032d06a609584e310fe231411188488257025403a84e30256300460680e9118a08b2095c4ef012a01d409581a59cfa03a40068cb4825705e404a811d00ea003c00683b712ce138c0748c99118a31a2050c09509e204ac004817d09c604ac67c8d0101d22314050412b82fa025408e8179034a04ac3d28cf8834b00445d741a388723e620bec7131a1104ae2778d16823b13c468184f116b213c40bc809502fa068c2778ebd0256057438884ed0f123a2c75d8d5100ea13ac72f8eb703ee04720d1c4f11bd105f62788de909e205f407481a9193905f627584f11cbe005c106907106e2327204ac4f30eb613c42798e3102f213bc2798095068644c41db8bfb001a323a04ac4f3012a38da0bcc179185200440068e6d01d2329a0bccec502cb004c61441319bd2064475f411d887e4622074c17f231203a41b880dd03921bba086ce0f03223c32074d13106e203740bf87870bfa1534021851f2079038e198912b065d01262df8330804b009405b804909ee3fa400180e3004205e4017879909ee19cc001857307a6108430d85b705be154a05bce2d00aa009439680b7013e13b40d18e3a816f1cb4012805509ea0da202ac0951c6e015439680c50c3e112202ace31012a38dc3968503018a1064169834301821834245846d11aa03d47268ce904fe073c69a80a30d8a1d4c0dc8477047e055c0cf8893107e03a40c74025804a001c7164025816e001c01281c11c6d00960038e4b000e38c405b8007004a38e40098bf6804b02dc0038e37000e02dc27584ed004a04c40b28055021a1b1439c811d036e06ec05c81cf047e33ac1828cee823b0d440f680331a6e1d847e9811d1a7905962768165026304c40e18d3882cb0434362856d07a610840f984af081e13642148427060240742cd85970a06136c0e581d70ead043637490311a6900961a88007016e13ac276817d003200940868e411c9e1d847e98503056e3942086c4ed09d600640128351021a15ac0b287811fa6003c5f8410d805a2172012cc8d06a204346458c87004a3f4c3c0417d800e02dc276817d034613b40d287530d8a13ac21081f3087206bc11f81b91fa2072c0e784dd19dd06be0098bf5003a140c4498780834b062c0d1c01317f1062e374842107b63c5a0bec0070cd904760128780821b32443b08c86816f02dc003872c816f02dc060c2a9073102de07a8007016e0c6420c810d055e112205bc00701820e9c287841920e20d0c1c084d50cd614d405b82870217148c27d858a81830b4c21c9071069a001c0608bfb1c66436469d800f1e7605f46c640c1800e0edc71840238a1e068c073834d0046063205bc34309b219ac29a810507b1020e18c808308320abc086407780ea13bc2ba907d12cd01d6004807700ea13ac0088c33014a220a044c01115ed01de004811b05b60202004c00900eb005c0c5405189d632fa004c87100ee0024028823680c713ac5c1405180a2018c03a80110322044c60c8af1175204b427684eb0e22305c60a8bb90ade140408482b880eb004403a808902ce02dc1db87d6813302640f040b795f604b427581171882029e35b80a38dd23cbc08e4089988a0edc0d2407586e241c43eb4063802206446178c3115ea04b42758c2b068641c4898834d185a059c397869c80a3028c10d8191003e23dc38a801115e600b409687111775013622181f8805b039c026400980ee220c23980111826004405b8905027a033c04e81fb0aea00b400485010686247c20c907105a60314478876d05e60d347c882a10916189c2eb846d014e0a2432685c7177a079c0de83e1041e432a004c011035e006c0088575027a0f84060812d034a059c34e843b0d6e0d5c1a7866f0cfe1a1c0858089055a079c0e2800900ea072c032806307860142060c0110a5102762ba80c1041202741d481db1af209e434b90af071102de06780b705a60a1c06d83fc80ef08cc03b82370322220c10b8058846f11cc08d42338fba05b411b847282db05b408d40398e9a039c01c845110620ec41d14077910601dc175823280ef15cc11c80770d7908e6322846307760f2c139407780ee120c11bc3450022006c404423583220f9c241416d89da05b2119c2c5071d08c62b9907b033616dc0ed8c670b2d08b622d8bce842309f4023420f81aa20fa106c0111829073600b81cc8417132c25a8fb701750816135814c817709ac05d420191d2134c029410f8a5a3fec07388f909f90426283810901ba44c40e484891146043a0fcc4471b2900fe076803e83eb) (ReplayFast.packedGroup 6 0x109c0f984af00ee01662108039013617941e982eb0c8a15dc02c80b303e60bcc33484af016202f485f85eb024502ce04d85e500b215b41e98327077501ae03a8e52807300e403580b3008e008400381f8807301ac059809b0bca15b41e9802103aa142402c8e37084202d40f984af016e0bcc213840f007219b205bc421016615b41e9876901361794284805900d6075471b81d70f0e19b2035c4210136179403580d90ada02cc1e987690a4207cc25780b723121e1c0bf911503ae1474334854c816f02dc0598021008e011475e8b591d161e2c68140b780d602cc2b683d30ed207cc21c860d013617942848059016e075c3c3910d029a01140b1823f030617c43a58f190292045a05bc06b016615b41e98769016a07cc257809b0bca142402c80d90c4e14841ed8021008e0bcc3348313084e0c7445f82fd081e15647fd86eb008a199405b82d70c9615340b18117025a177c00c8b64816f19742a940b581361794284805901661d7a035c113016e02d42b683d307720fe40f980b30136179401084fb0ed23d740b9806b18ce089c14f81bf0b2102d60598021016902de08980b70166026c2f2856d004213ec7ae875e816f02cc2b683d300421cfc2bb81f3077212bc20784d9084e0bcc1a580b589f61cc2059c047013615b41e98021068223ac05986410e7e11641dc843907b60fac2418139016a1cc428183470b66009417980df0b360c4c063860d0396054405b82fd02ba044435486ab1e321d3c08b8163129a053a05bc6e10d4e04440968af700262d9205ac3d30166008447584830ada0ee41ed873f217e011c05b8a130b3a07748bd8ae5051e02d205bc3d301361794059802111d6120c2b683b907b6190485f80470542319c113829f016b02d40a380d502c6009405b847b0f7102de0108483008e1f42059c09b0bca0d041da876308420fdc176807681330a5c147859080ef026c2f283d3004207cc3b7876c80d7026c2f286ed03e5015e28186270581011e04d85e5008e015c1a081c902c1015e023813103b2076c1e990d5013617942b687690a4218b417585b9038d011e05b83d314d604c40ed914b21aa12bc1ed809b0bca15b40108057115600d43b485210c5a0bac298816103520a24207865909b205c41bc8047016641ec0f3806b1aa215744368eb108fa2d52035c3d321aa015c45585210136179409881db0ada1da431682eb02c229ac25780210a6206a420784d906f200d48a582890cb205c402380b320f6079c06a860d08720f6c03580771aca062c39c80b91ad101de04d83d321aa0f6c53584390262015c455856d0ed2183429085e503b618b41758531004205840d484af081e00d48a582890cb205c426c8379008e0354059907b03ce01ac8658351003e0a4a035ce631aa601e4341855d00221d3c2f78c2080af06d403582eb01f201ac1758161026207640ed83d321aa00640e1805707da026202bc13700d6036c2b68019038604c41e98a6b03b6452c17581610512196439f90d5095e054c1f58139068e015c1798669062601da0a9c13103b60f4c53590d5095e026c2f2856d00421da427d840f09ce10b428c82f281b715b400c81c302620f4c53581db22960bac0b082890cb21cfc21c90d5095e026c2f2855b01b605d43b4864b007215343068a59069a19a411f833502a60c8a07cce3700ea398a03bca6b21aa0f6c08180430082058c059907b03ce1ae407e406b87a604c40ed90d5036a026c2f2856d18ce165c3b485b309ce01ac28880770eb501ae1e990d50ada04c40ed809b0bca319c3b490bf14d608c42cb85b309ce15dc283832900d603e40914137836a008409b831f05d61e54183416187a629ac86a84af01361794010875f0ec611bc1da8ccc826f00840da8161026d016e02d8e5e82c3008410141538de21d442f841379c6e01d472e413187a643542b6859b139a10a411785b70bc102de0da817d063e0bac3db8306813702dc09b815302620f4c0b0856d077207cc01087bf0136085a0b0c021050a00bc75f4153816e01642bb8645026e04c42b683d303e60ee41938455065200d438282f2826f04c405b83d3217e06a4003826900b21d7a098c1311c9a02de09880b70f920f4c8328781006a007471b40b785c20f4c832856d03e60ee436e8457016e054c05885eb008642fc0bc8101841238da05bc2e107a60bcc36e84db020207cc13d804320ca115c2f590bf02f2058409b833902fe02da0bcc00702e20f220b0c0210906061414880fc826315b41e980210262419406781bd03221dfc11a848303e60ee43b485f923120582098c02102622e04709817900ea3a9c73f8221033607340ec85b9055505e609683d302f242fc68c80fb03d235aa0bcc1791a31085e61d8da3002615dc76a420f80ea3702106c01117d9082600e886483f70bac22441f9804a07b61158dae83c32e7c0088c94838b04cc4ad872a833715ec26286430335070e0e28045038600843ff8c9d039b008421081f3044212bc0e383eb039211bc6668762839310841e9856d114e09ac11841c788420f4c2b687690ebe0a847ea826b0ba507160da8035191201d464a41c3806a32240dec191008906be71a81911be906ae76888eb1da5048e0e681228347068c0d59002835306a400183ff000d06a63158034834b028440341a39526449c80141798f16)) (q (ReplayFast.packedGroup 6 0x3c58380231625017e1a18b7516ae247c80d82fa807b0d0c20c90710a1e009406781b509da044c01e8ef916ee247c09682f301f645140f380330ace021201ec1cf1d7a41c41a682d3087200940468f3b01460f6c35686c5102206e40f3823f21ce067c0a8803d0222021434c4043804e033c0418025004e01dc02181130a1e41c420c8343070219ac08585348087033c037802502260334013804321ce067c0ab818f058620fc01780270a1e033c03d809501c5010e013856920f215fc02180250226033428780cf005608fc04b8385099e45cc19f82f70872465c1a68393072a148c293860d02ae0504017807b04ca04cc2ec8535077e165402f81cf1d321b8c753405f822604d402f85c7047a0f6c04380650cfa19ec78f86f505fe0ebc75a405f822604d410f81e70b82017c41e85df213e261a02fc95112b2258c4ae896112be105c0cc852f00bd025e013850f0686038a04ac343004d010e0138043005e01c203dc4d5067e0122021c04300ef033c037c0eb004d010e0138031819e020a013c027006201bc021808100ee1f12037c025022601ba03bc061001e1f5a013c0270365017615f818e8063009c287802b004a017401880810f2a1fac3e8878b0f6900c602e8025008a00ac01380770f161e5401887b480ef1f44022405d96f613ac0308b248063143c4a48414804f10540178027090a08aa013c41500560094115850f00621f5c061808d09d6003c6cd8d6316f604b400680fb195e079c4498fc3047e0f6c013916a806308ac3eb800f0a1e013c3ba822a8057061c3db805d02fa143c012818709da00c40158191022609fc838841905ee332468a80c5175e003403886250c4e313c2b38d01078e063403b86bb07e609f40ff85c680ef05f4838803100ba09fc012850f030e06443d280a3160a332c5d886b7025a003408b8c5102c6159c0c6405d80ba1edc0c3405d9a0600940be81870322020a01cc56f006b140c02e40319a1e00ae017884b030d009601880350056000c01081d5004a120a018c0970136025403b84490afe01ec17a8031007238dc0588dad03da142405087db231205fc72680af047e110c68d83e111c63f1c7958dbd0c7618c40f385cd0b8a039421484088163026c04a807700f600c401c8e370162009428480a10fb646240bf8e4d047e02cc0098bb48167110c1f081288163026c04a8025015f039c284817f0319026e01c8100812b01dc01c8e37067239342218095012f322401c80191c6d01ee01c807b020102563ad844900fb140c2b7816f05ae0b8c16e8a0b03b21cac0e2823f045e18342cd83bf0dc501ee718807b008a08ec08e407b80f600e471b8e31004a08ec336407b8eb60b9c3a1844880ef00c407a400584d60b9c0028fc1037e0dcc209405d83ee05ba01cc03900ee01ec722403980ee00e402e80771c7901ee02e80f503f601de28780ae80bb01741d3800280df0ce404182db0a1e081483a82b3020d017602e8e2d00de13b472483a7024202843ad807182f615bc19c850f01060d0c169804909aa121c31280e3142605ba02ec06f074e06d401280e91912003402e406f874e0114074811c80bb01bc0da80250a1e02bc03880e117f60edc02e40718a1e02bc224406f836a009416d850f015e2fb2035c19101ad001e003815e80bb13ac5fa405b85b6045202cc02f08290156022823b00e1012e022848301d2370a023c1ef07ca02e2021c77500f901060508f5a8053028427d401f86661fda004c09520f9001601080bf00ba0c3418883a1110900060008041000a00a4025801f1c6e011c0e08009008601541068e24808f0014014801f1c59010e020801f008e0014014812b1111010600f8005005236d200fc19100c238340c881bd000a1f6c107819119be011c000812b00da011c004812b032206f42f2810d03d6007c7b483db1ff1007e12b8de68013000402380050052012c17a8041037a0644241812b0fb6002400f81af19b637f46ff83c503a60f7c394401f808206f417a819109061f6c00f816880130bd40048dc0808300040238005005213fc17a8449025613ec7c54001800a00a41f38001037a32240228025002e38aa000c7d5000a00a41f3800109060644718400187ce08ac0c885711ece0014014805900020bc44928105035a4014037804100860094076818880b3001401483e7045606442244047800a00a4010802f008e01ec11a8448808f06f401840298052001a002c00503e2000a002c1f10f823e6c11484ff04de15e47b381a5106e00142de8602807300bc3a04031889200be017803100b200e4023806a8063016401c802f00b600c407e818104ea07a403b8dc50d9a2cea03bc1e9085e1b3412d4031806201642108039013617942b6807680b700c402c84210072026c2f2856d00b601de1fc83ed03e6408c112846f034e040a02dc02f00b2026c124803900b6004407e801f17762bcc096819c80b7016408d402f80b200e40238021005d00c602c8039008e0084018802f805e016a018c3d303e600c404d85e500b21d7c21082f31f2212bc2138021081e14840588ffb0072040a018c42107a60bcc21381f3095e01641ed8039008e008485f80770e7e19a4058806b01fa025c24180450062010c06a816308f603ca04bc88303022624429827480d703f4430809700d501de21083d305e6) (ReplayFast.packedGroup 6 0x31b44538050802b00640128007067200546ca88a71faa079c01b803d1dc60554025403d804a00dc2758ed7019635540b586630db23b6a007c00300022284003800f008a22744e0803d09da014c006814a80a70084169907108720d340368f3d1ddd00f63d38044801f011401e84ed02b62272000c0070006000401f800f00a6140c284822b102a014c270803f00ae00740f140578042014c284822b0a06139419c826b098a282c0f28299086e03dc40f81bf1216084a029c021004a00fc19c805304d602a410290752312224c0a8816304561ef4276812d0d5e1acc35a86a70e4a1c9c08881cb1f3a079c02b805f0f1e3be40a28efa80bf04b4276869507c2047a02bc0211dce3b7c76485cb1dc9014e01f805f1b2a0dd401f805f0f4d003e01f8007067215bc020800f00a6015c6134053800e0094115812d00a6017e01f885c80af008401f800f00ae306a02cc25f0325015e012856f008208ac01f812d00a6013403e8ffe80a715bc02b8024801f00942b78041045604b402984e1001e078c02bc26b098a3f5450581cb03b6079c13e811913861abc0a886a70221014e0278890808300840204001800600fc0da80010aea014c4538781003a2d92029c00700a6270411584eb00262be2029c80d163d012e19c81b500d21b646ad404985b6007a01dc02502263e7426284a509ca081428d90748007000c6e4402986d6043a001c197000630040068c948007008400180270096001c01d802912ce028c3568cf9167e04b402481510222073c72b40498042012c0038003004e00ec0c8896701461adc59f87bd02c609fc16983430a020c0c293848b048601248018d428097008400180270322020c4b340298042000c013803b032230043d889670052012c00380131cc6003464a809d04fe350a025c0290f62259c27a886d113e398a014c0210f6215bc4b3804b1cf2000c0138191005221b40418e628053008473e8003004e064473f803b000e00a43b088f309cd012e3d8802101421ccc4b3403b804239b201cc0210115009e5f9801100b10026010805303fa0802003c1251cbe001c00f8ead0026304a003c0091d16142401380e11a06001c0128ebd0f162d62013c79b000f00840048039004a04f4022804b1bca37542418cd923120374284823f1be6110c00380e100760c546f740078042009409e804b004e1e046f280390012375406e8df30886120c0229189047e37c40f588e31e5634841ed8006804f008409e804b003a3792004c021027a0024022804b1bca120c8c4826b10b9002601281b5022600242ba89c1007a03443ca8ead01de009c00c8c9c808f008400f80a1024100e60108eb4801300840148e8b01a21d0c3ca40018042011c01c805700062cdc5968021000638dc58b8b2b09da39242b784eb1666002459a8761124239340008780808f008401c802f165d00e6010807500722cf4010803900ae2d2c010804706722c8402f8b730142142427688b916e9017e0108b7916ae2ddc1a8801d040e1e140168b0a808f00845b1403980ae0194037806316922d544fa89f100e22da402f833916de2c7c39c804709d613b45848b6700722daa038c021163e028428484ed11722daa031c05700ca01bc038806300f62c6c0c88b5280f700841ef844306fa1d841a68b4f075e0284284918902fe154437c823f094d018e03d8085067209ac8c4822b03a21d84031407b8672140c03d801d00ee09ac0279189015a08aa03dc50307be110c3b083af0dee3c6403d8085803a01da03dc26b20ea46240b1901311262c3a03bc021022600a40f1407180ae01bc0388b47163a2d8422184ed16be01f434840718672064458d406f80ea096c59d40699d2e0ce4774406580ea015c5a88b4316da0ce45c68443164e13b45c4807d1099017e1ef86e91e5e40e417f83ab075e106c1c3849f08ea409202bc05700422d3459f8b2301d200f202cc0251c55015e03a8b31005f000c010c05900ae008423284ed0a020084017834315a217b202bc057005e00843d84057805e05b2021cd4300222ef2018c78702fe46240d180f1031900860108013006213b40178c368063112c010c0210062010c02287fb0455010e017803100861054169846308b61d62021c031007f1fec00f4031805e1182010c02100623794276802f1d6500c600f87fb008a13b4010802f1d75009e281816e8047007c073805309a20a7426c84cd01260de4108401f819e009c00f80830905007e01380310046007c01e805f007e1e7c2768eab076e3a6a01fc0270086143c02b806509b2157c013804300ae019426684d910ee23540128031003e00f4089850f01560b4c83883430676149c18081570d96137c21a84fb026a001c83c82190b1a08f413e803f0265019643b83c7056a11747ab4057804e00f402f805700ca02aa02bc50f019e189402b804880cb009c28780cf00be01ec2af405f8182009a01ec027008604bc16e80cf01820b4c03880910189007e013801f0085008e01380430046007e2878031019e41c420c835f05ee01a4838835f0686143c44a891f08220bcc3b68527084e10cc0ab88fb003e171a011c027018200ac01380430062008c0128031007a1e2c5ae87a516e5008e0e78025019e13b4169907108720d3401e81eb0f1606dc36086c51e3e1c8c797805f0f4a0ebc5788b6107c6))) (q (q (ReplayFast.packedGroup 5 0x336c69191711bf900b600180450456462411f8001088600b466b8b1b1a3e377c1e281f50b0a1eaa016c003004a01141159189047e000450b8cc11a56211418a4015800200b400a8ea4805b00b400a821d196900b60108003004a00f40c88035000e0054019803f00ee0104016802b004a00fc023800500262f0a002c1e907c200143b3404780fe2db436880d31ab1010600180250322462411f80311ad2067409d81e907c200140dd4031800614240008030807b00d40038033002a00040018025008a018470e8d85007e14243ed91891bfe388c11f8443142e00c46964035802a000c01a804500c208ec70e40358006012400a81c11da500ce01080150002000c6cc8e9d1c0e00cc02481c11d9500ce0108d11004a381c0c8811316ee04b407d8033185e0034655803f0059005600a80350042000474c4035802a00d40108d0e806b000c0128035002a1e2c0108b70806b0084001802503d6005402281b119ba35ec02d9189000e08fc59081bb0d821a041fd80af1a49005600a8035007a000c0248007007e13ac00083b70fae003464d403d802a00ee0008879006f0004747403580420004001804500c235d401f8ddd1bae028428487db047646240bf8de3000e08fc221837d07be049a00ac003002a018401a8e0d004a01140f5823b2312001c11f83df037600146fb40158006009401a81eb002a04b43c5891100561ad43618f37047e462401b81c1000e0f7c34a4037989a00345d54015800600d400a8b64806b009402487a5000d005601281eb0382006400383df000a1d9c79b802b0d462bf2002c6c10d8a3c7c79786c88003008400080030672012400a8037000a13542678469006a113c12880bb15ca00ea01ac04905ce00d442e8055008e3ffa01ac2e700920942002c0010006005401b803d0056012402080810a063ce4023802506720014035889717023c3c388856f006a35aa002c02109da009419c850300b219240898135088601f47858f0516fe22ec319812d10be260c00280fe808f140c19c87a71daa013c026807c8083000400180370092010402a8061058d01060248fff00261f5a01ec04904a20124012811304d60b9c01d803d01320dfc41f831121d23f54272820520ea068402e403d804a044c135803b0132082c41f40378006000411d80c9008a01240c187a6802b000c0008049002a1e1401b823b019200f201bc037004201cc0d8403d808a00843c94015803a003e0108ec4800300840018001001e15bc0238041002a05dc2b78037914e008410a4015808a00546508045002a001c00e8045006e1e0445384eb1972242c3b08c5f0db232f201bc0450672) (ReplayFast.packedGroup 4 0x8401288eb003e064400680230026354c07380330071008e00f801319410066001802d0032008c01f814b001a2272011c019005a13b42758815002630fa00cc02d09da000c00c803f1966003422040198006002c003800f004a00b40c88023006a00542d081ab1ace00640188cb2806b140c012808d03d20f840ac81950dd21a1c79785e900f23efc896831301aa10e41df834903bd008e001800f0016001c012802d003e00ac276802303d20f8400280d316d5008e0108003004a007c0058503005a003c3c084ed032200040118c231aae003444e80390ace00ce033861103bd008e28180070026060c6218c471782008c1a8833c801f00840168793001e00840b2400f80060054475801f001d002e019800b0006005401688a1013e00643d0403380060124005802d002a00dc019850901c21e9a019c025009205240158033098621f41ad913d0285002e00180250092005427a81e3000200b411d84050056002c0a4803309da023a019c8531aa5002e0098003002a00b4024800109ea078c6068025047600ac20284f500262ef457b81e9025a002a016c01500060114030803f005a001c11d82c700a900b60108003008a00fc115850907ce00c4070882d0002000c0128033005a378c6738d2f22e23882019c003004a011401f80011bae)) (q (ReplayFast.packedGroup 3 0x1c4418001000a004427580031866003401080010012001400b8b9f021230d457b8167025a029c08b40038006010a00cc019179e00745c880a5177d0076001802903c100664418000802b000400680111875004e00580010dae0022007c13f0221003600481910009002e0048075000100260178026800b1194001c13d0003000c0008005007e116a002c0050be60002002c01d0003000400287dd0006005400288eb003e00ea002c00300320054475801f001e002c003802d0f0200140068013030600940c88bbd001200e461d83db069a3fd2009c003002a23ac00f8c1c800b0094475802b003e00140a48852801b) (ReplayFast.packedGroup 2 0x4200340018ef3000200840088003175a002c004800500020924003812d039e45ac36086bf1e321a9c00787bc800f02240004003800a00240008003000e04b40444007801600240f480130029000e0028001002e006c27580110032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26375 : (runProg 6 (evenMask 217) (s26375,get4 s26375 0) p26375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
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
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h52 h66 h98 h116
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u74 := (R u98 (R u66 (R u65 Z70 65) 66) 98)
  have u82 := (R u98 (R u66 (R u65 Z71 65) 66) 98)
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
  have good : Claims4 f s26375 := ⟨⟨⟨⟨⟨⟨Z158,Z4921,Z158,Z158⟩,⟨Z1397,(R Z6026 u68 68),Z1397,Z1397⟩,⟨Z2232,(R (R (R Z6976 u52 52) u70 70) u116 116),Z2232,Z2232⟩,⟨Z3152,(R Z7545 u82 82),Z3152,Z3152⟩⟩,⟨⟨(R Z561 u73 73),Z5080,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1521 32),Z6330,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2361 48),(R Z7093 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3424,Z7679,Z3424,Z3424⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5230,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1796,(R (R (R Z6742 u52 52) u68 68) u116 116),Z1796,Z1796⟩,⟨(R u113 Z2713 113),(R (R (R Z7242 u52 52) u74 74) u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3707,(R (R Z7835 u52 52) u116 116),Z3707,Z3707⟩⟩,⟨⟨Z1191,Z5406,Z1191,Z1191⟩,⟨Z2028,(R (R (R Z6873 u52 52) u68 68) u116 116),Z2028,Z2028⟩,⟨(R u50 Z2960 50),(R Z7407 u82 82),(R u50 Z2960 50),(R u50 Z2960 50)⟩,Z4749⟩⟩,⟨⟨⟨(R u5 Z249 5),Z4948,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u32 Z1419 32),(R Z6086 u70 70),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2260 48),(R Z7012 u70 70),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3191,(R Z7565 u82 82),Z3191,Z3191⟩⟩,⟨⟨Z622,Z5120,Z622,Z622⟩,⟨(R u96 Z1561 96),Z6422,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2404 48),(R (R Z7146 u52 52) u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3460,(R (R Z7719 u52 52) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5259,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u5 Z1886 5),(R (R Z6799 u68 68) u82 82),(R u5 Z1886 5),(R u5 Z1886 5)⟩,⟨Z2780,(R Z7311 u82 82),Z2780,Z2780⟩,Z3764⟩,⟨⟨(R u96 Z1229 96),Z5541,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2074 112),(R Z6896 u70 70),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2999,(R (R Z7477 u52 52) u116 116),Z2999,Z2999⟩,Z4770⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5007,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1474,Z6158,Z1474,Z1474⟩,⟨Z2311,(R Z7029 u70 70),Z2311,Z2311⟩,⟨Z3250,Z7615,Z3250,Z3250⟩⟩,⟨⟨Z677,Z5150,Z677,Z677⟩,⟨(R u96 Z1605 96),Z6518,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2437 112),(R (R Z7174 u74 74) u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3555,Z7788,Z3555,Z3555⟩⟩,⟨⟨Z1070,Z5298,Z1070,Z1070⟩,⟨(R u98 Z1955 98),(R Z6825 u68 68),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2830,Z7336,Z2830,Z2830⟩,Z3861⟩,⟨⟨Z1293,Z5720,Z1293,Z1293⟩,⟨Z2140,(R Z6929 u70 70),Z2140,Z2140⟩,⟨Z3045,(R Z7501 u82 82),Z3045,Z3045⟩,Z4817⟩⟩,⟨⟨⟨Z475,Z5059,Z475,Z475⟩,⟨Z1504,Z6258,Z1504,Z1504⟩,⟨Z2338,(R Z7068 u82 82),Z2338,Z2338⟩,⟨Z3320,Z7660,Z3320,Z3320⟩⟩,⟨⟨Z740,Z5184,Z740,Z740⟩,⟨(R u96 Z1650 96),(R (R Z6662 u52 52) u116 116),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2511 113),(R (R Z7210 u74 74) u82 82),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3642,Z7813,Z3642,Z3642⟩⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z5349,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z2009,(R Z6855 u68 68),Z2009,Z2009⟩,⟨(R Z2888 u116 116),Z7381,(R Z2888 u116 116),(R Z2888 u116 116)⟩,Z3878⟩,⟨⟨(R (R Z1357 u74 74) u82 82),Z5862,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨Z2204,(R (R Z6954 u70 70) u82 82),Z2204,Z2204⟩,⟨(R Z3103 u116 116),(R Z7520 u82 82),(R Z3103 u116 116),(R Z3103 u116 116)⟩,Z4878⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4927,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1402,(R Z6042 u70 70),Z1402,Z1402⟩,⟨Z2237,(R Z6981 u70 70),Z2237,Z2237⟩,⟨Z3156,(R Z7551 u82 82),Z3156,Z3156⟩⟩,⟨⟨Z567,Z5086,Z567,Z567⟩,⟨(R u32 Z1533 32),Z6346,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2376 112),(R (R Z7101 u52 52) u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3430,Z7687,Z3430,Z3430⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5242,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1812 u97 97),(R Z6771 u68 68),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2720 113),(R (R (R Z7266 u52 52) u74 74) u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3715,(R (R Z7839 u52 52) u116 116),Z3715,Z3715⟩⟩,⟨⟨Z1196,Z5434,Z1196,Z1196⟩,⟨(R u48 Z2039 48),(R Z6881 u68 68),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u50 Z2966 50),Z7415,(R u50 Z2966 50),(R u50 Z2966 50)⟩,Z4755⟩⟩,⟨⟨⟨Z263,Z4971,Z263,Z263⟩,⟨(R u96 Z1440 96),(R Z6102 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2274 112),(R (R (R Z7016 u52 52) u70 70) u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3206,Z7571,Z3206,Z3206⟩⟩,⟨⟨(R u5 Z632 5),Z5133,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u32 Z1576 32),Z6442,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2408 48),Z7154,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3489,Z7724,Z3489,Z3489⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5263,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1911,(R (R Z6805 u68 68) u82 82),Z1911,Z1911⟩,⟨(R Z2785 u114 114),(R Z7315 u82 82),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3826⟩,⟨⟨(R u96 Z1238 96),Z5566,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6908 u70 70) u74 74),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7482,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4777⟩⟩,⟨⟨⟨Z354,Z5017,Z354,Z354⟩,⟨Z1484,(R Z6174 u74 74),Z1484,Z1484⟩,⟨Z2315,(R Z7038 u74 74),Z2315,Z2315⟩,⟨Z3259,(R (R Z7620 u52 52) u116 116),Z3259,Z3259⟩⟩,⟨⟨Z681,Z5157,Z681,Z681⟩,⟨(R u32 Z1627 32),Z6582,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2471 48),(R (R (R Z7182 u52 52) u74 74) u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3564,Z7800,Z3564,Z3564⟩⟩,⟨⟨(R Z1090 u81 81),Z5303,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u98 Z1967 98),(R Z6831 u68 68),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2835,Z7340,Z2835,Z2835⟩,Z3866⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5743,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R Z2162 u34 34),(R Z6934 u70 70),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3049,(R (R (R Z7506 u52 52) u82 82) u116 116),Z3049,Z3049⟩,Z4822⟩⟩,⟨⟨⟨Z512,Z5063,Z512,Z512⟩,⟨Z1508,(R (R Z6272 u52 52) u116 116),Z1508,Z1508⟩,⟨Z2342,(R (R Z7076 u52 52) u116 116),Z2342,Z2342⟩,⟨Z3335,Z7665,Z3335,Z3335⟩⟩,⟨⟨Z762,Z5196,Z762,Z762⟩,⟨(R u96 Z1658 96),Z6686,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R (R (R Z7221 u52 52) u74 74) u116 116),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3649,Z7817,Z3649,Z3649⟩⟩,⟨⟨Z1164,Z5357,Z1164,Z1164⟩,⟨Z2015,(R Z6859 u68 68),Z2015,Z2015⟩,⟨(R u113 Z2921 113),(R (R Z7386 u52 52) u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3882⟩,⟨⟨Z1374,(R Z5970 u68 68),Z1374,Z1374⟩,⟨Z2217,(R (R Z6958 u70 70) u82 82),Z2217,Z2217⟩,⟨Z3109,(R (R (R Z7533 u52 52) u82 82) u116 116),Z3109,Z3109⟩,Z4888⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z4932,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨Z1406,(R Z6054 u70 70),Z1406,Z1406⟩,⟨Z2241,(R Z7001 u70 70),Z2241,Z2241⟩,⟨Z3165,(R (R (R Z7555 u52 52) u82 82) u116 116),Z3165,Z3165⟩⟩,⟨⟨Z591,Z5100,Z591,Z591⟩,⟨(R u96 Z1547 96),(R (R (R Z6378 u52 52) u82 82) u116 116),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2386 112),Z7106,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3436,Z7707,Z3436,Z3436⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5251,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z6777 u68 68),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2731,(R Z7276 u74 74),Z2731,Z2731⟩,⟨Z3735,Z7843,Z3735,Z3735⟩⟩,⟨⟨Z1200,Z5488,Z1200,Z1200⟩,⟨(R u112 Z2058 112),(R Z6885 u70 70),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2985,(R (R Z7438 u52 52) u116 116),Z2985,Z2985⟩,Z4760⟩⟩,⟨⟨⟨Z309,Z4994,Z309,Z309⟩,⟨(R u96 Z1450 96),Z6118,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2281 112),(R Z7021 u70 70),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3211,(R (R Z7599 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z654,Z5141,Z654,Z654⟩,⟨(R u32 Z1581 32),(R (R Z6470 u52 52) u116 116),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2429 112),(R (R Z7159 u52 52) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3500,Z7772,Z3500,Z3500⟩⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z5267,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R (R Z6812 u52 52) u68 68) u116 116),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2807,Z7323,Z2807,Z2807⟩,Z3832⟩,⟨⟨(R u96 Z1245 96),Z5658,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2110,(R (R Z6915 u70 70) u74 74),Z2110,Z2110⟩,⟨Z3032,(R Z7493 u82 82),Z3032,Z3032⟩,Z4789⟩⟩,⟨⟨⟨Z377,Z5036,Z377,Z377⟩,⟨Z1490,(R Z6188 u74 74),Z1490,Z1490⟩,⟨Z2328,(R Z7051 u74 74),Z2328,Z2328⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7631,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z721 u70 70),Z5170,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u32 Z1633 32),(R (R Z6608 u52 52) u116 116),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2476 112),(R (R (R Z7196 u52 52) u74 74) u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3613,(R (R Z7805 u52 52) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z1095,Z5327,Z1095,Z1095⟩,⟨Z1989,(R Z6837 u68 68),Z1989,Z1989⟩,⟨Z2839,(R (R Z7364 u52 52) u116 116),Z2839,Z2839⟩,Z3870⟩,⟨⟨Z1316,Z5768,Z1316,Z1316⟩,⟨Z2168,(R Z6943 u70 70),Z2168,Z2168⟩,⟨Z3075,(R Z7510 u82 82),Z3075,Z3075⟩,Z4842⟩⟩,⟨⟨⟨Z531,Z5067,Z531,Z531⟩,⟨Z1512,(R Z6294 u82 82),Z1512,Z1512⟩,⟨Z2346,(R Z7084 u82 82),Z2346,Z2346⟩,⟨Z3392,Z7670,Z3392,Z3392⟩⟩,⟨⟨Z767,Z5208,Z767,Z767⟩,⟨(R u98 (R u66 Z1756 66) 98),(R (R Z6722 u68 68) u70 70),(R u98 (R u66 Z1756 66) 98),(R u98 (R u66 Z1756 66) 98)⟩,⟨(R u113 Z2613 113),(R Z7227 u74 74),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3666,(R (R Z7821 u52 52) u116 116),Z3666,Z3666⟩⟩,⟨⟨Z1180,Z5376,Z1180,Z1180⟩,⟨Z2019,(R (R (R Z6863 u52 52) u68 68) u116 116),Z2019,Z2019⟩,⟨(R u113 Z2930 113),(R Z7398 u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4734⟩,⟨⟨Z1383,(R Z5997 u68 68),Z1383,Z1383⟩,⟨Z2224,(R Z6964 u70 70),Z2224,Z2224⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7537 u82 82),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4905⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z4939,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1410,(R Z6074 u70 70),Z1410,Z1410⟩,⟨(R u48 Z2249 48),(R Z7007 u70 70),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3181,(R Z7560 u82 82),Z3181,Z3181⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z5107,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u96 Z1557 96),Z6404,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2390 112),(R (R Z7122 u52 52) u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3452,(R (R Z7712 u52 52) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5255,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1845 98),(R (R Z6794 u68 68) u82 82),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2768,(R (R (R Z7282 u52 52) u74 74) u116 116),Z2768,Z2768⟩,Z3760⟩,⟨⟨(R u32 Z1210 32),Z5526,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2067 112),(R Z6889 u70 70),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2994 u114 114),Z7472,(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4764⟩⟩,⟨⟨⟨(R u5 Z316 5),Z4999,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨(R u96 Z1457 96),Z6138,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2295,(R (R (R Z7025 u52 52) u70 70) u116 116),Z2295,Z2295⟩,⟨Z3235,Z7608,Z3235,Z3235⟩⟩,⟨⟨(R Z668 u69 69),Z5145,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1601 96),Z6498,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2433 112),Z7163,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3506,(R (R Z7783 u52 52) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R (R Z1040 u68 68) u116 116),Z5286,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R Z1945 u34 34),(R Z6818 u68 68),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2821,Z7329,Z2821,Z2821⟩,Z3856⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5694,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6923 u70 70),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3037,(R Z7497 u82 82),Z3037,Z3037⟩,Z4797⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),Z5045,(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,⟨Z1500,(R Z6238 u82 82),Z1500,Z1500⟩,⟨Z2334,Z7060,Z2334,Z2334⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7639,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z736,Z5179,Z736,Z736⟩,⟨(R u96 Z1645 96),Z6638,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2481 112),(R (R Z7206 u74 74) u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3617,Z7809,Z3617,Z3617⟩⟩,⟨⟨Z1130,Z5342,Z1130,Z1130⟩,⟨Z1996,(R (R (R Z6850 u52 52) u68 68) u116 116),Z1996,Z1996⟩,⟨Z2869,Z7375,Z2869,Z2869⟩,Z3874⟩,⟨⟨Z1337,Z5817,Z1337,Z1337⟩,⟨(R Z2185 u74 74),(R (R Z6950 u70 70) u82 82),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3082,(R (R (R Z7516 u52 52) u82 82) u116 116),Z3082,Z3082⟩,Z4861⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),Z5071,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1516,Z6314,Z1516,Z1516⟩,⟨(R u48 Z2351 48),(R (R (R Z7089 u52 52) u82 82) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3399,(R (R Z7674 u52 52) u116 116),Z3399,Z3399⟩⟩,⟨⟨Z773,Z5223,Z773,Z773⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6726 u68 68) u70 70),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2617 113),(R (R (R Z7232 u52 52) u74 74) u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3701,Z7830,Z3701,Z3701⟩⟩,⟨⟨Z1186,Z5395,Z1186,Z1186⟩,⟨Z2024,(R Z6868 u68 68),Z2024,Z2024⟩,⟨(R u113 Z2937 113),(R Z7403 u82 82),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4741⟩,⟨⟨Z1390,(R (R (R Z6006 u52 52) u68 68) u116 116),Z1390,Z1390⟩,⟨Z2228,(R Z6968 u70 70),Z2228,Z2228⟩,⟨Z3141,(R Z7541 u82 82),Z3141,Z3141⟩,Z4911⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z4923,Z159,Z159⟩,⟨Z1398,(R Z6030 u70 70),Z1398,Z1398⟩,⟨Z2233,(R Z6977 u70 70),Z2233,Z2233⟩,⟨Z3153,(R (R (R Z7546 u52 52) u82 82) u116 116),Z3153,Z3153⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5081,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1522 32),Z6334,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2362 48),(R Z7094 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3425,Z7680,Z3425,Z3425⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5231,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1797,(R (R (R (R Z6758 u52 52) u68 68) u74 74) u116 116),Z1797,Z1797⟩,⟨(R u113 Z2714 113),(R (R (R Z7259 u52 52) u74 74) u116 116),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3708,(R (R Z7836 u52 52) u116 116),Z3708,Z3708⟩⟩,⟨⟨Z1192,Z5411,Z1192,Z1192⟩,⟨Z2029,(R Z6874 u68 68),Z2029,Z2029⟩,⟨Z2962,(R Z7408 u82 82),Z2962,Z2962⟩,Z4751⟩⟩,⟨⟨⟨(R u5 Z256 5),Z4960,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨(R u32 Z1425 32),(R Z6090 u70 70),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2261 48),(R Z7013 u70 70),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3193,(R Z7566 u82 82),Z3193,Z3193⟩⟩,⟨⟨(R u5 Z626 5),Z5122,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u32 Z1573 32),(R (R Z6426 u52 52) u116 116),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2405 48),Z7147,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3465,(R (R Z7720 u52 52) u116 116),Z3465,Z3465⟩⟩,⟨⟨(R Z984 u81 81),Z5260,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R (R (R Z6800 u52 52) u68 68) u82 82) u116 116),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R Z2781 u114 114),(R Z7312 u82 82),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3820⟩,⟨⟨(R u96 Z1232 96),Z5547,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2076 112),(R Z6898 u70 70),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3005,(R (R Z7478 u52 52) u116 116),Z3005,Z3005⟩,Z4772⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5013,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1476,Z6162,Z1476,Z1476⟩,⟨Z2312,(R Z7031 u70 70),Z2312,Z2312⟩,⟨Z3251,Z7616,Z3251,Z3251⟩⟩,⟨⟨Z678,Z5151,Z678,Z678⟩,⟨(R u96 Z1606 96),Z6526,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2461 48),(R Z7176 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3559,Z7789,Z3559,Z3559⟩⟩,⟨⟨Z1077,Z5299,Z1077,Z1077⟩,⟨(R u98 Z1956 98),(R Z6827 u68 68),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2831,(R (R Z7337 u52 52) u116 116),Z2831,Z2831⟩,Z3862⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5727,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2143,(R Z6930 u70 70),Z2143,Z2143⟩,⟨Z3046,(R Z7503 u82 82),Z3046,Z3046⟩,Z4818⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),Z5060,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1505,Z6262,Z1505,Z1505⟩,⟨Z2339,Z7070,Z2339,Z2339⟩,⟨Z3322,(R (R Z7661 u52 52) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z748,Z5185,Z748,Z748⟩,⟨(R u96 Z1652 96),(R (R Z6666 u52 52) u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2512 113),(R (R Z7211 u74 74) u82 82),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3644,Z7814,Z3644,Z3644⟩⟩,⟨⟨Z1148,Z5351,Z1148,Z1148⟩,⟨Z2010,(R Z6856 u68 68),Z2010,Z2010⟩,⟨Z2890,(R (R Z7383 u52 52) u116 116),Z2890,Z2890⟩,Z3879⟩,⟨⟨(R (R Z1358 u74 74) u82 82),(R Z5887 u74 74),(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨Z2205,(R (R Z6955 u70 70) u82 82),Z2205,Z2205⟩,⟨(R Z3104 u116 116),(R Z7521 u82 82),(R Z3104 u116 116),(R Z3104 u116 116)⟩,Z4883⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4929,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1403,(R (R Z6046 u70 70) u82 82),Z1403,Z1403⟩,⟨Z2238,(R Z6984 u70 70),Z2238,Z2238⟩,⟨Z3157,(R (R (R Z7552 u52 52) u82 82) u116 116),Z3157,Z3157⟩⟩,⟨⟨Z573,Z5091,Z573,Z573⟩,⟨(R u32 Z1534 32),(R Z6354 u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2377 112),Z7102,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3432,(R (R Z7699 u52 52) u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5247,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6772 u68 68),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2724 113),(R Z7268 u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3716,(R (R Z7840 u52 52) u116 116),Z3716,Z3716⟩⟩,⟨⟨Z1197,Z5452,Z1197,Z1197⟩,⟨(R u48 Z2045 48),(R Z6882 u68 68),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2978,(R (R Z7417 u52 52) u116 116),Z2978,Z2978⟩,Z4756⟩⟩,⟨⟨⟨Z267,Z4973,Z267,Z267⟩,⟨(R u96 Z1444 96),Z6106,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2275 112),(R Z7017 u70 70),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3207,(R (R Z7572 u52 52) u116 116),Z3207,Z3207⟩⟩,⟨⟨(R u5 Z633 5),Z5136,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u32 Z1578 32),Z6446,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2409 48),Z7156,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3491,Z7730,Z3491,Z3491⟩⟩,⟨⟨Z989,Z5264,Z989,Z989⟩,⟨(R Z1918 u97 97),(R Z6807 u68 68),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2787,(R Z7317 u82 82),Z2787,Z2787⟩,Z3829⟩,⟨⟨(R u96 Z1241 96),Z5603,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6909 u70 70) u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3026,(R Z7489 u82 82),Z3026,Z3026⟩,Z4778⟩⟩,⟨⟨⟨Z360,Z5019,Z360,Z360⟩,⟨Z1485,(R Z6182 u74 74),Z1485,Z1485⟩,⟨Z2319,(R (R Z7039 u74 74) u82 82),Z2319,Z2319⟩,⟨Z3260,(R (R Z7621 u52 52) u116 116),Z3260,Z3260⟩⟩,⟨⟨Z694,Z5160,Z694,Z694⟩,⟨(R u32 Z1628 32),Z6586,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2472 112),(R Z7186 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3572,Z7801,Z3572,Z3572⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5304,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R Z1974 u70 70),(R Z6832 u68 68),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2836,Z7341,Z2836,Z2836⟩,Z3867⟩,⟨⟨Z1307,Z5744,Z1307,Z1307⟩,⟨(R u98 Z2164 98),(R Z6935 u70 70),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3050,(R Z7507 u82 82),Z3050,Z3050⟩,Z4837⟩⟩,⟨⟨⟨Z518,Z5064,Z518,Z518⟩,⟨Z1509,Z6274,Z1509,Z1509⟩,⟨Z2343,Z7078,Z2343,Z2343⟩,⟨Z3337,Z7666,Z3337,Z3337⟩⟩,⟨⟨Z763,Z5198,Z763,Z763⟩,⟨(R u98 Z1749 98),Z6694,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7222 u74 74),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3651,(R (R Z7818 u52 52) u116 116),Z3651,Z3651⟩⟩,⟨⟨Z1167,Z5366,Z1167,Z1167⟩,⟨Z2016,(R Z6860 u68 68),Z2016,Z2016⟩,⟨(R u113 Z2924 113),(R (R Z7387 u52 52) u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3885⟩,⟨⟨Z1375,(R Z5978 u68 68),Z1375,Z1375⟩,⟨Z2218,(R Z6959 u70 70),Z2218,Z2218⟩,⟨Z3115,(R Z7534 u82 82),Z3115,Z3115⟩,Z4892⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z4933,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1407,(R Z6058 u70 70),Z1407,Z1407⟩,⟨Z2242,(R (R (R Z7003 u52 52) u70 70) u116 116),Z2242,Z2242⟩,⟨Z3167,(R (R (R Z7556 u52 52) u82 82) u116 116),Z3167,Z3167⟩⟩,⟨⟨Z601,Z5103,Z601,Z601⟩,⟨(R u96 Z1548 96),(R (R (R Z6380 u52 52) u82 82) u116 116),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2387 112),Z7111,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3437,Z7708,Z3437,Z3437⟩⟩,⟨⟨Z936,Z5252,Z936,Z936⟩,⟨Z1818,(R Z6784 u68 68),Z1818,Z1818⟩,⟨Z2734,(R (R (R Z7278 u52 52) u74 74) u116 116),Z2734,Z2734⟩,⟨Z3756,Z7846,Z3756,Z3756⟩⟩,⟨⟨Z1201,Z5497,Z1201,Z1201⟩,⟨(R u112 Z2061 112),(R Z6886 u70 70),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2988,(R (R Z7455 u52 52) u116 116),Z2988,Z2988⟩,Z4761⟩⟩,⟨⟨⟨Z310,Z4995,Z310,Z310⟩,⟨(R u96 Z1451 96),Z6122,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2285 112),(R (R (R Z7022 u52 52) u70 70) u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3222,Z7603,Z3222,Z3222⟩⟩,⟨⟨Z660,Z5142,Z660,Z660⟩,⟨(R u32 Z1582 32),Z6474,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2430 112),(R (R Z7160 u52 52) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3501,Z7773,Z3501,Z3501⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5277,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6813 u68 68),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R (R Z2813 u51 51) u53 53),Z7325,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3852⟩,⟨⟨(R u96 Z1247 96),Z5681,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2121,(R (R Z6918 u70 70) u82 82),Z2121,Z2121⟩,⟨Z3033,(R Z7494 u82 82),Z3033,Z3033⟩,Z4791⟩⟩,⟨⟨⟨Z378,Z5038,Z378,Z378⟩,⟨Z1497,(R (R (R Z6210 u52 52) u74 74) u116 116),Z1497,Z1497⟩,⟨Z2330,Z7053,Z2330,Z2330⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7635,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5172,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u32 Z1642 32),Z6614,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2477 112),(R (R Z7202 u74 74) u82 82),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3614,(R (R Z7806 u52 52) u116 116),Z3614,Z3614⟩⟩,⟨⟨Z1114,Z5332,Z1114,Z1114⟩,⟨Z1990,(R Z6838 u68 68),Z1990,Z1990⟩,⟨Z2864,(R (R Z7371 u52 52) u116 116),Z2864,Z2864⟩,Z3871⟩,⟨⟨Z1317,Z5770,Z1317,Z1317⟩,⟨(R u98 Z2170 98),(R (R Z6946 u70 70) u82 82),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z3077 u52 52),(R Z7511 u82 82),(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z4843⟩⟩,⟨⟨⟨(R (R Z533 u3 3) u9 9),Z5068,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1513,Z6298,Z1513,Z1513⟩,⟨Z2347,(R Z7086 u82 82),Z2347,Z2347⟩,⟨Z3394,Z7671,Z3394,Z3394⟩⟩,⟨⟨Z768,Z5211,Z768,Z768⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R Z6723 u68 68) u70 70),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u113 Z2614 113),(R Z7229 u74 74),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3672,(R (R Z7822 u52 52) u116 116),Z3672,Z3672⟩⟩,⟨⟨Z1181,Z5378,Z1181,Z1181⟩,⟨Z2021,(R Z6865 u68 68),Z2021,Z2021⟩,⟨(R u113 Z2933 113),(R Z7399 u82 82),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4735⟩,⟨⟨Z1385,(R Z5998 u68 68),Z1385,Z1385⟩,⟨Z2225,(R (R (R Z6965 u52 52) u70 70) u116 116),Z2225,Z2225⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7538 u82 82),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4908⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z4940,(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨Z1411,(R Z6076 u70 70),Z1411,Z1411⟩,⟨(R u48 Z2253 48),(R Z7009 u70 70),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3182,(R Z7561 u82 82),Z3182,Z3182⟩⟩,⟨⟨Z618,Z5109,Z618,Z618⟩,⟨(R u96 Z1558 96),Z6406,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2401,Z7123,Z2401,Z2401⟩,⟨Z3455,Z7715,Z3455,Z3455⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5256,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u98 Z1846 98),(R (R Z6795 u68 68) u82 82),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2774,(R Z7307 u82 82),Z2774,Z2774⟩,Z3761⟩,⟨⟨(R u32 Z1215 32),Z5531,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2070 112),(R Z6893 u70 70),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2996 u114 114),(R (R Z7474 u52 52) u116 116),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4766⟩⟩,⟨⟨⟨Z320,Z5000,Z320,Z320⟩,⟨(R u96 Z1458 96),Z6142,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2305,(R (R (R Z7026 u52 52) u70 70) u116 116),Z2305,Z2305⟩,⟨Z3236,Z7609,Z3236,Z3236⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5146,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1602 96),Z6502,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2434 112),Z7164,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3510,(R (R Z7784 u52 52) u116 116),Z3510,Z3510⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u116 116),Z5287,(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R (R Z1041 u68 68) u82 82) u116 116)⟩,⟨Z1948,(R Z6821 u68 68),Z1948,Z1948⟩,⟨Z2822,Z7330,Z2822,Z2822⟩,Z3857⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5697,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6924 u70 70),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3042,(R Z7498 u82 82),Z3042,Z3042⟩,Z4799⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z5046,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨Z1501,Z6242,Z1501,Z1501⟩,⟨Z2335,Z7061,Z2335,Z2335⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7642,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z737,Z5181,Z737,Z737⟩,⟨(R u96 Z1646 96),Z6646,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2483 112),(R (R Z7207 u74 74) u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3618,Z7810,Z3618,Z3618⟩⟩,⟨⟨(R (R Z1142 u70 70) u82 82),Z5345,(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,⟨Z2004,(R Z6851 u68 68),Z2004,Z2004⟩,⟨Z2870,Z7376,Z2870,Z2870⟩,Z3875⟩,⟨⟨Z1340,Z5841,Z1340,Z1340⟩,⟨Z2189,(R (R Z6951 u70 70) u82 82),Z2189,Z2189⟩,⟨Z3094,(R Z7517 u82 82),Z3094,Z3094⟩,Z4862⟩⟩,⟨⟨⟨Z557,Z5072,Z557,Z557⟩,⟨Z1517,Z6318,Z1517,Z1517⟩,⟨(R u48 Z2352 48),(R Z7090 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3412,(R (R Z7675 u52 52) u116 116),Z3412,Z3412⟩⟩,⟨⟨Z774,Z5227,Z774,Z774⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6729 u68 68) u70 70),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R Z2626 u116 116),(R Z7234 u74 74),(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3703,Z7831,Z3703,Z3703⟩⟩,⟨⟨Z1187,Z5397,Z1187,Z1187⟩,⟨Z2025,(R (R (R Z6869 u52 52) u68 68) u116 116),Z2025,Z2025⟩,⟨(R u113 Z2939 113),(R Z7404 u82 82),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4743⟩,⟨⟨Z1394,(R Z6014 u68 68),Z1394,Z1394⟩,⟨Z2229,(R Z6969 u70 70),Z2229,Z2229⟩,⟨Z3144,(R Z7542 u82 82),Z3144,Z3144⟩,Z4915⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z4925,Z160,Z160⟩,⟨Z1400,(R (R Z6034 u70 70) u74 74),Z1400,Z1400⟩,⟨Z2235,(R Z6978 u70 70),Z2235,Z2235⟩,⟨Z3154,(R Z7548 u82 82),Z3154,Z3154⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5082,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1523 32),Z6338,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2364 48),Z7099,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3427,Z7683,Z3427,Z3427⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5236,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1799,(R (R Z6762 u68 68) u74 74),Z1799,Z1799⟩,⟨(R u113 Z2718 113),(R Z7262 u74 74),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3710,(R (R Z7837 u52 52) u116 116),Z3710,Z3710⟩⟩,⟨⟨Z1193,Z5413,Z1193,Z1193⟩,⟨Z2030,(R Z6876 u68 68),Z2030,Z2030⟩,⟨(R u50 Z2964 50),(R Z7409 u82 82),(R u50 Z2964 50),(R u50 Z2964 50)⟩,Z4752⟩⟩,⟨⟨⟨Z261,Z4967,Z261,Z261⟩,⟨(R u32 Z1430 32),(R Z6094 u70 70),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2269 112),(R Z7014 u70 70),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3201,Z7569,Z3201,Z3201⟩⟩,⟨⟨(R u5 Z627 5),Z5127,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u32 Z1574 32),Z6430,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2406 48),Z7149,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3467,(R (R Z7721 u52 52) u116 116),Z3467,Z3467⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5261,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1899,(R (R Z6802 u68 68) u82 82),Z1899,Z1899⟩,⟨(R Z2782 u114 114),(R Z7313 u82 82),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3821⟩,⟨⟨(R u96 Z1235 96),Z5559,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2079,(R (R Z6902 u70 70) u74 74),Z2079,Z2079⟩,⟨(R (R Z3021 u51 51) u57 57),Z7480,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z4773⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5014,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1482,Z6166,Z1482,Z1482⟩,⟨Z2313,(R Z7032 u70 70),Z2313,Z2313⟩,⟨Z3252,(R (R Z7618 u52 52) u116 116),Z3252,Z3252⟩⟩,⟨⟨Z679,Z5153,Z679,Z679⟩,⟨(R u96 Z1607 96),Z6570,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2466 48),(R Z7180 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3560,(R (R Z7797 u52 52) u116 116),Z3560,Z3560⟩⟩,⟨⟨Z1083,Z5301,Z1083,Z1083⟩,⟨Z1958,(R Z6828 u68 68),Z1958,Z1958⟩,⟨Z2833,Z7338,Z2833,Z2833⟩,Z3863⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5733,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2146,(R (R Z6932 u70 70) u82 82),Z2146,Z2146⟩,⟨Z3047,(R Z7504 u82 82),Z3047,Z3047⟩,Z4819⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z5061,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1506,Z6266,Z1506,Z1506⟩,⟨Z2340,Z7073,Z2340,Z2340⟩,⟨Z3328,Z7662,Z3328,Z3328⟩⟩,⟨⟨Z749,Z5186,Z749,Z749⟩,⟨(R u96 Z1653 96),(R (R Z6670 u52 52) u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2515 113),(R (R Z7212 u74 74) u82 82),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3645,Z7815,Z3645,Z3645⟩⟩,⟨⟨Z1160,Z5353,Z1160,Z1160⟩,⟨Z2013,(R (R (R Z6857 u52 52) u68 68) u116 116),Z2013,Z2013⟩,⟨(R Z2891 u116 116),(R (R Z7384 u52 52) u116 116),(R Z2891 u116 116),(R Z2891 u116 116)⟩,Z3880⟩,⟨⟨(R (R Z1359 u74 74) u82 82),Z5951,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2209,(R (R Z6956 u70 70) u82 82),Z2209,Z2209⟩,⟨Z3105,(R Z7531 u82 82),Z3105,Z3105⟩,Z4885⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z4930,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1404,(R (R Z6048 u70 70) u82 82),Z1404,Z1404⟩,⟨Z2239,(R (R (R Z6986 u52 52) u70 70) u116 116),Z2239,Z2239⟩,⟨Z3158,(R (R (R Z7553 u52 52) u82 82) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z588,Z5096,Z588,Z588⟩,⟨(R u32 Z1535 32),(R Z6369 u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2378 112),Z7104,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3433,Z7702,Z3433,Z3433⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5248,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R (R Z6773 u52 52) u68 68) u116 116),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 Z2725 113),(R Z7270 u74 74),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3719,(R (R Z7841 u52 52) u116 116),Z3719,Z3719⟩⟩,⟨⟨Z1198,Z5459,Z1198,Z1198⟩,⟨(R u48 Z2048 48),(R Z6883 u68 68),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2979,Z7421,Z2979,Z2979⟩,Z4757⟩⟩,⟨⟨⟨Z300,Z4990,Z300,Z300⟩,⟨(R u96 Z1445 96),Z6110,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2279 112),(R Z7018 u70 70),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3208,(R (R Z7582 u52 52) u116 116),Z3208,Z3208⟩⟩,⟨⟨Z634,Z5139,Z634,Z634⟩,⟨(R u32 Z1579 32),Z6458,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2411 48),Z7157,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3495,(R (R Z7770 u52 52) u116 116),Z3495,Z3495⟩⟩,⟨⟨Z992,Z5265,Z992,Z992⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6809 u68 68),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2795,(R Z7318 u82 82),Z2795,Z2795⟩,Z3830⟩,⟨⟨(R u96 Z1242 96),Z5638,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6910 u70 70) u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3030,(R Z7490 u82 82),Z3030,Z3030⟩,Z4779⟩⟩,⟨⟨⟨Z366,Z5030,Z366,Z366⟩,⟨Z1486,(R Z6184 u74 74),Z1486,Z1486⟩,⟨Z2326,(R Z7045 u74 74),Z2326,Z2326⟩,⟨Z3261,(R (R Z7622 u52 52) u116 116),Z3261,Z3261⟩⟩,⟨⟨Z695,Z5166,Z695,Z695⟩,⟨(R u32 Z1629 32),Z6602,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2473 112),(R (R Z7188 u74 74) u82 82),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3589,(R (R Z7803 u52 52) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5305,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1977,(R (R (R Z6833 u52 52) u68 68) u116 116),Z1977,Z1977⟩,⟨Z2837,Z7342,Z2837,Z2837⟩,Z3868⟩,⟨⟨Z1313,Z5745,Z1313,Z1313⟩,⟨Z2165,(R Z6938 u70 70),Z2165,Z2165⟩,⟨Z3051,(R Z7508 u82 82),Z3051,Z3051⟩,Z4839⟩⟩,⟨⟨⟨Z519,Z5065,Z519,Z519⟩,⟨Z1510,Z6286,Z1510,Z1510⟩,⟨Z2344,Z7081,Z2344,Z2344⟩,⟨Z3339,(R (R Z7667 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z764,Z5202,Z764,Z764⟩,⟨(R u98 (R u66 Z1751 66) 98),(R (R (R Z6717 u68 68) u70 70) u82 82),(R u98 (R u66 Z1751 66) 98),(R u98 (R u66 Z1751 66) 98)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7224 u74 74),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3656,(R (R Z7819 u52 52) u116 116),Z3656,Z3656⟩⟩,⟨⟨Z1175,Z5368,Z1175,Z1175⟩,⟨Z2017,(R Z6861 u68 68),Z2017,Z2017⟩,⟨(R u113 Z2927 113),Z7389,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3886⟩,⟨⟨Z1376,(R Z5986 u68 68),Z1376,Z1376⟩,⟨Z2219,(R Z6962 u70 70),Z2219,Z2219⟩,⟨Z3121,(R Z7535 u82 82),Z3121,Z3121⟩,Z4903⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z4935,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1408,(R Z6066 u70 70),Z1408,Z1408⟩,⟨(R u48 Z2243 48),(R Z7004 u70 70),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3179,(R Z7557 u82 82),Z3179,Z3179⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z5104,(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨(R u96 Z1549 96),(R Z6390 u82 82),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2388 112),(R (R Z7112 u52 52) u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3439,Z7709,Z3439,Z3439⟩⟩,⟨⟨Z941,Z5253,Z941,Z941⟩,⟨(R Z1840 u34 34),(R (R (R Z6787 u52 52) u68 68) u116 116),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u50 Z2745 50),(R (R (R Z7280 u52 52) u74 74) u116 116),(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3758,Z7847,Z3758,Z3758⟩⟩,⟨⟨(R u32 Z1203 32),Z5524,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2064 112),(R (R Z6887 u70 70) u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2991,(R (R Z7462 u52 52) u116 116),Z2991,Z2991⟩,Z4762⟩⟩,⟨⟨⟨(R u5 Z314 5),Z4996,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨(R u96 Z1452 96),Z6126,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2286 112),(R (R (R Z7023 u52 52) u70 70) u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3228,Z7605,Z3228,Z3228⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5143,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1599 96),Z6478,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2431 112),(R (R Z7161 u52 52) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3503,(R (R Z7776 u52 52) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u116 116),Z5280,(R (R (R Z1038 u68 68) u82 82) u116 116),(R (R (R Z1038 u68 68) u82 82) u116 116)⟩,⟨Z1924,(R Z6814 u68 68),Z1924,Z1924⟩,⟨Z2818,(R (R Z7326 u52 52) u116 116),Z2818,Z2818⟩,Z3854⟩,⟨⟨Z1254,Z5687,Z1254,Z1254⟩,⟨(R Z2130 u97 97),(R Z6919 u70 70),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3034,(R (R (R Z7495 u52 52) u82 82) u116 116),Z3034,Z3034⟩,Z4792⟩⟩,⟨⟨⟨Z379,Z5042,Z379,Z379⟩,⟨Z1498,(R Z6230 u74 74),Z1498,Z1498⟩,⟨Z2332,(R Z7054 u82 82),Z2332,Z2332⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7636,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z724,Z5173,Z724,Z724⟩,⟨(R u96 Z1643 96),Z6622,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2478 112),(R (R Z7203 u74 74) u82 82),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3615,(R (R Z7807 u52 52) u116 116),Z3615,Z3615⟩⟩,⟨⟨Z1119,Z5333,Z1119,Z1119⟩,⟨Z1993,(R Z6848 u68 68),Z1993,Z1993⟩,⟨(R Z2865 u52 52),Z7372,(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3872⟩,⟨⟨Z1327,Z5772,Z1327,Z1327⟩,⟨(R u98 Z2176 98),(R (R Z6947 u70 70) u82 82),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z3078 u52 52),(R Z7513 u82 82),(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z4847⟩⟩,⟨⟨⟨(R (R Z534 u3 3) u9 9),Z5069,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1514,Z6302,Z1514,Z1514⟩,⟨(R u48 Z2349 48),(R Z7087 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3395,Z7672,Z3395,Z3395⟩⟩,⟨⟨Z771,Z5217,Z771,Z771⟩,⟨Z1765,(R (R Z6724 u68 68) u70 70),Z1765,Z1765⟩,⟨(R u113 Z2615 113),(R Z7230 u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3697,Z7824,Z3697,Z3697⟩⟩,⟨⟨Z1184,Z5380,Z1184,Z1184⟩,⟨Z2022,(R Z6866 u68 68),Z2022,Z2022⟩,⟨(R u113 Z2934 113),(R Z7400 u82 82),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4737⟩,⟨⟨Z1388,(R Z5999 u68 68),Z1388,Z1388⟩,⟨Z2226,(R Z6966 u70 70),Z2226,Z2226⟩,⟨Z3133,(R Z7539 u82 82),Z3133,Z3133⟩,Z4909⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z4942,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨Z1412,(R (R (R Z6078 u52 52) u70 70) u116 116),Z1412,Z1412⟩,⟨(R u48 Z2255 48),(R (R (R Z7010 u52 52) u70 70) u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3184,(R Z7562 u82 82),Z3184,Z3184⟩⟩,⟨⟨(R u5 Z620 5),Z5113,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u96 Z1559 96),Z6414,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2402 48),(R (R Z7139 u52 52) u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3456,Z7716,Z3456,Z3456⟩⟩,⟨⟨Z967,Z5257,Z967,Z967⟩,⟨(R (R Z1869 u68 68) u116 116),(R (R Z6797 u68 68) u82 82),(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨Z2775,(R Z7308 u82 82),Z2775,Z2775⟩,Z3762⟩,⟨⟨(R u32 Z1218 32),Z5537,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2071 112),(R Z6894 u70 70),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2997 u114 114),(R (R Z7475 u52 52) u116 116),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4767⟩⟩,⟨⟨⟨Z346,Z5001,Z346,Z346⟩,⟨Z1463,(R (R Z6146 u52 52) u116 116),Z1463,Z1463⟩,⟨Z2308,(R Z7027 u70 70),Z2308,Z2308⟩,⟨Z3248,(R (R Z7612 u52 52) u116 116),Z3248,Z3248⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5147,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1603 96),(R (R Z6510 u52 52) u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2435 112),Z7165,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3531,(R (R Z7785 u52 52) u116 116),Z3531,Z3531⟩⟩,⟨⟨Z1042,Z5292,Z1042,Z1042⟩,⟨(R u98 Z1951 98),(R Z6822 u68 68),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2823,Z7331,Z2823,Z2823⟩,Z3859⟩,⟨⟨Z1281,Z5712,Z1281,Z1281⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R (R Z6926 u52 52) u70 70) u116 116),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3043,(R Z7499 u82 82),Z3043,Z3043⟩,Z4805⟩⟩,⟨⟨⟨Z471,Z5052,Z471,Z471⟩,⟨Z1502,Z6246,Z1502,Z1502⟩,⟨Z2336,(R (R Z7062 u52 52) u116 116),Z2336,Z2336⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7652,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z738,Z5182,Z738,Z738⟩,⟨(R u96 Z1648 96),(R (R Z6656 u52 52) u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2485 112),(R (R Z7208 u74 74) u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3619,Z7811,Z3619,Z3619⟩⟩,⟨⟨(R Z1143 u82 82),Z5346,(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨Z2006,(R Z6852 u68 68),Z2006,Z2006⟩,⟨Z2882,(R (R Z7377 u52 52) u116 116),Z2882,Z2882⟩,Z3876⟩,⟨⟨(R (R Z1354 u74 74) u82 82),Z5842,(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨Z2202,(R (R Z6952 u70 70) u82 82),Z2202,Z2202⟩,⟨(R Z3099 u116 116),(R Z7518 u82 82),(R Z3099 u116 116),(R Z3099 u116 116)⟩,Z4868⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),Z5075,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1518,Z6322,Z1518,Z1518⟩,⟨(R u48 Z2359 48),(R Z7091 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3413,(R (R Z7676 u52 52) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z775,Z5228,Z775,Z775⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6731 u68 68) u74 74),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2708 113),(R Z7237 u74 74),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3704,(R (R Z7833 u52 52) u116 116),Z3704,Z3704⟩⟩,⟨⟨Z1188,Z5401,Z1188,Z1188⟩,⟨Z2026,(R (R (R Z6870 u52 52) u68 68) u116 116),Z2026,Z2026⟩,⟨Z2942,(R (R (R Z7405 u52 52) u82 82) u116 116),Z2942,Z2942⟩,Z4744⟩,⟨⟨Z1395,(R Z6018 u68 68),Z1395,Z1395⟩,⟨Z2230,(R Z6971 u70 70),Z2230,Z2230⟩,⟨Z3147,(R Z7543 u82 82),Z3147,Z3147⟩,Z4916⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z4926,Z161,Z161⟩,⟨Z1401,(R Z6038 u70 70),Z1401,Z1401⟩,⟨Z2236,(R Z6980 u70 70),Z2236,Z2236⟩,⟨Z3155,(R Z7550 u82 82),Z3155,Z3155⟩⟩,⟨⟨Z565,Z5083,Z565,Z565⟩,⟨(R u32 Z1531 32),Z6342,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2375 112),Z7100,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3428,Z7684,Z3428,Z3428⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5240,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1808,(R Z6770 u68 68),Z1808,Z1808⟩,⟨(R u113 Z2719 113),(R Z7265 u74 74),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3713,(R (R Z7838 u52 52) u116 116),Z3713,Z3713⟩⟩,⟨⟨Z1195,Z5422,Z1195,Z1195⟩,⟨(R u48 Z2035 48),(R Z6877 u68 68),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2965,(R Z7410 u82 82),Z2965,Z2965⟩,Z4754⟩⟩,⟨⟨⟨Z262,Z4969,Z262,Z262⟩,⟨(R u32 Z1432 32),(R Z6098 u70 70),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2273 112),(R Z7015 u70 70),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3202,Z7570,Z3202,Z3202⟩⟩,⟨⟨Z628,Z5132,Z628,Z628⟩,⟨(R u32 Z1575 32),Z6434,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2407 48),(R (R Z7152 u52 52) u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3488,(R (R Z7722 u52 52) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5262,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1905,(R (R Z6804 u68 68) u82 82),Z1905,Z1905⟩,⟨(R Z2783 u114 114),(R (R (R Z7314 u52 52) u82 82) u116 116),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3823⟩,⟨⟨(R u96 Z1236 96),Z5561,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2083,(R (R (R Z6903 u70 70) u74 74) u82 82),Z2083,Z2083⟩,⟨(R (R Z3023 u51 51) u57 57),Z7481,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4775⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5015,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1483,(R Z6170 u74 74),Z1483,Z1483⟩,⟨Z2314,(R Z7035 u70 70),Z2314,Z2314⟩,⟨Z3258,(R (R Z7619 u52 52) u116 116),Z3258,Z3258⟩⟩,⟨⟨Z680,Z5155,Z680,Z680⟩,⟨(R u96 Z1608 96),(R (R Z6578 u52 52) u116 116),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2467 48),(R Z7181 u74 74),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3561,Z7798,Z3561,Z3561⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5302,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u98 Z1962 98),(R Z6830 u68 68),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2834,Z7339,Z2834,Z2834⟩,Z3864⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5738,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2159,(R Z6933 u70 70),Z2159,Z2159⟩,⟨Z3048,(R Z7505 u82 82),Z3048,Z3048⟩,Z4821⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z5062,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1507,(R (R Z6270 u52 52) u116 116),Z1507,Z1507⟩,⟨Z2341,Z7074,Z2341,Z2341⟩,⟨Z3333,Z7663,Z3333,Z3333⟩⟩,⟨⟨Z761,Z5192,Z761,Z761⟩,⟨(R u96 Z1655 96),Z6682,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R Z7214 u74 74) u82 82),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3647,Z7816,Z3647,Z3647⟩⟩,⟨⟨Z1161,Z5355,Z1161,Z1161⟩,⟨Z2014,(R Z6858 u68 68),Z2014,Z2014⟩,⟨(R Z2892 u116 116),(R (R Z7385 u52 52) u116 116),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z3881⟩,⟨⟨Z1360,(R Z5966 u68 68),Z1360,Z1360⟩,⟨Z2212,(R (R Z6957 u70 70) u82 82),Z2212,Z2212⟩,⟨Z3108,(R Z7532 u82 82),Z3108,Z3108⟩,Z4887⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z4931,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1405,(R Z6050 u70 70),Z1405,Z1405⟩,⟨Z2240,(R Z6988 u70 70),Z2240,Z2240⟩,⟨Z3163,(R (R (R Z7554 u52 52) u82 82) u116 116),Z3163,Z3163⟩⟩,⟨⟨Z590,Z5097,Z590,Z590⟩,⟨(R u96 Z1546 96),(R Z6371 u82 82),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2385 112),Z7105,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3434,(R (R Z7706 u52 52) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5250,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z6775 u68 68),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2726 113),(R (R (R Z7272 u52 52) u74 74) u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3724,(R (R Z7842 u52 52) u116 116),Z3724,Z3724⟩⟩,⟨⟨Z1199,Z5473,Z1199,Z1199⟩,⟨(R u48 Z2050 48),(R (R Z6884 u70 70) u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2984,(R (R Z7428 u52 52) u116 116),Z2984,Z2984⟩,Z4758⟩⟩,⟨⟨⟨Z308,Z4992,Z308,Z308⟩,⟨(R u96 Z1446 96),(R Z6114 u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2280 112),(R Z7020 u70 70),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3210,Z7598,Z3210,Z3210⟩⟩,⟨⟨(R u5 Z638 5),Z5140,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u32 Z1580 32),Z6462,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2428 112),(R (R Z7158 u52 52) u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3498,Z7771,Z3498,Z3498⟩⟩,⟨⟨(R Z1014 u52 52),Z5266,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6811 u68 68),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2796,(R Z7319 u82 82),Z2796,Z2796⟩,Z3831⟩,⟨⟨(R u96 Z1244 96),Z5646,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R (R Z6911 u52 52) u70 70) u74 74) u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3031,(R Z7492 u82 82),Z3031,Z3031⟩,Z4787⟩⟩,⟨⟨⟨Z372,Z5032,Z372,Z372⟩,⟨Z1489,(R Z6186 u74 74),Z1489,Z1489⟩,⟨Z2327,(R (R (R Z7047 u52 52) u74 74) u116 116),Z2327,Z2327⟩,⟨Z3262,Z7624,Z3262,Z3262⟩⟩,⟨⟨Z697,Z5168,Z697,Z697⟩,⟨(R u32 Z1631 32),(R (R Z6606 u52 52) u116 116),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2474 112),(R Z7193 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3595,(R (R Z7804 u52 52) u116 116),Z3595,Z3595⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5306,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1983,(R Z6835 u68 68),Z1983,Z1983⟩,⟨Z2838,Z7346,Z2838,Z2838⟩,Z3869⟩,⟨⟨Z1315,Z5746,Z1315,Z1315⟩,⟨(R u98 Z2167 98),(R (R (R Z6940 u52 52) u70 70) u116 116),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3052,(R Z7509 u82 82),Z3052,Z3052⟩,Z4840⟩⟩,⟨⟨⟨Z522,Z5066,Z522,Z522⟩,⟨Z1511,Z6290,Z1511,Z1511⟩,⟨Z2345,(R Z7083 u82 82),Z2345,Z2345⟩,⟨Z3357,Z7669,Z3357,Z3357⟩⟩,⟨⟨Z765,Z5203,Z765,Z765⟩,⟨(R u98 (R u66 Z1753 66) 98),(R (R Z6719 u68 68) u70 70),(R u98 (R u66 Z1753 66) 98),(R u98 (R u66 Z1753 66) 98)⟩,⟨(R u113 Z2612 113),(R Z7226 u74 74),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3658,(R (R Z7820 u52 52) u116 116),Z3658,Z3658⟩⟩,⟨⟨Z1177,Z5374,Z1177,Z1177⟩,⟨Z2018,(R Z6862 u68 68),Z2018,Z2018⟩,⟨(R u113 Z2928 113),Z7395,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4733⟩,⟨⟨Z1380,(R Z5994 u68 68),Z1380,Z1380⟩,⟨Z2223,(R Z6963 u70 70),Z2223,Z2223⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7536 u82 82),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,Z4904⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z4936,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨Z1409,(R Z6070 u70 70),Z1409,Z1409⟩,⟨(R u48 Z2247 48),(R Z7006 u70 70),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3180,(R Z7559 u82 82),Z3180,Z3180⟩⟩,⟨⟨(R Z616 u68 68),Z5106,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1556 96),Z6402,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2389 112),Z7113,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3451,Z7710,Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5254,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1844 u34 34) u52 52),(R (R Z6793 u68 68) u82 82),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨Z2748,(R (R (R Z7281 u52 52) u74 74) u116 116),Z2748,Z2748⟩,Z3759⟩,⟨⟨(R u32 Z1209 32),Z5525,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2065 112),(R Z6888 u70 70),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2993 u114 114),(R (R Z7468 u52 52) u116 116),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4763⟩⟩,⟨⟨⟨(R u5 Z315 5),Z4998,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨(R u96 Z1456 96),Z6134,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2287 112),(R (R (R Z7024 u52 52) u70 70) u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3234,(R (R Z7606 u52 52) u116 116),Z3234,Z3234⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5144,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1600 96),Z6482,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2432 112),(R (R Z7162 u52 52) u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3505,(R (R Z7782 u52 52) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u116 116),Z5285,(R (R (R Z1039 u68 68) u82 82) u116 116),(R (R (R Z1039 u68 68) u82 82) u116 116)⟩,⟨Z1934,(R Z6816 u68 68),Z1934,Z1934⟩,⟨Z2819,Z7327,Z2819,Z2819⟩,Z3855⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5693,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6920 u70 70),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3035,(R Z7496 u82 82),Z3035,Z3035⟩,Z4793⟩⟩,⟨⟨⟨Z389,Z5043,Z389,Z389⟩,⟨Z1499,Z6234,Z1499,Z1499⟩,⟨Z2333,Z7056,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7637 u52 52) u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z735,Z5178,Z735,Z735⟩,⟨(R u96 Z1644 96),(R (R Z6630 u52 52) u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2480 112),(R (R Z7204 u74 74) u82 82),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3616,Z7808,Z3616,Z3616⟩⟩,⟨⟨Z1125,Z5335,Z1125,Z1125⟩,⟨Z1994,(R Z6849 u68 68),Z1994,Z1994⟩,⟨(R Z2866 u52 52),Z7374,(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3873⟩,⟨⟨Z1330,Z5777,Z1330,Z1330⟩,⟨(R u98 Z2179 98),(R (R Z6948 u70 70) u82 82),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3081,(R Z7514 u82 82),Z3081,Z3081⟩,Z4854⟩⟩,⟨⟨⟨(R (R Z536 u3 3) u9 9),Z5070,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1515,Z6306,Z1515,Z1515⟩,⟨(R u48 Z2350 48),(R Z7088 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3397,(R (R Z7673 u52 52) u116 116),Z3397,Z3397⟩⟩,⟨⟨Z772,Z5220,Z772,Z772⟩,⟨Z1770,(R (R (R (R Z6725 u52 52) u68 68) u70 70) u116 116),Z1770,Z1770⟩,⟨(R u113 Z2616 113),(R Z7231 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3699,Z7827,Z3699,Z3699⟩⟩,⟨⟨Z1185,Z5393,Z1185,Z1185⟩,⟨Z2023,(R Z6867 u68 68),Z2023,Z2023⟩,⟨(R u113 Z2936 113),(R Z7402 u82 82),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4739⟩,⟨⟨Z1389,(R Z6002 u68 68),Z1389,Z1389⟩,⟨Z2227,(R Z6967 u70 70),Z2227,Z2227⟩,⟨Z3139,(R (R (R Z7540 u52 52) u82 82) u116 116),Z3139,Z3139⟩,Z4910⟩⟩⟩,⟨⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z4946,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨Z1413,(R (R (R Z6080 u52 52) u70 70) u116 116),Z1413,Z1413⟩,⟨(R u48 Z2259 48),(R Z7011 u70 70),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3189,(R Z7564 u82 82),Z3189,Z3189⟩⟩,⟨⟨Z621,Z5116,Z621,Z621⟩,⟨(R u96 Z1560 96),Z6418,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2403 48),Z7145,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3458,(R (R Z7718 u52 52) u116 116),Z3458,Z3458⟩⟩,⟨⟨Z971,Z5258,Z971,Z971⟩,⟨Z1871,(R (R Z6798 u68 68) u82 82),Z1871,Z1871⟩,⟨Z2776,(R Z7309 u82 82),Z2776,Z2776⟩,Z3763⟩,⟨⟨(R u32 Z1221 32),Z5540,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2073 112),(R (R (R Z6895 u52 52) u70 70) u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2998 u114 114),(R (R Z7476 u52 52) u116 116),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4769⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5002,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1466,Z6154,Z1466,Z1466⟩,⟨Z2310,(R Z7028 u70 70),Z2310,Z2310⟩,⟨Z3249,Z7614,Z3249,Z3249⟩⟩,⟨⟨Z676,Z5149,Z676,Z676⟩,⟨(R u96 Z1604 96),Z6514,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2436 112),Z7166,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3553,(R (R Z7786 u52 52) u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u5 Z1045 5),Z5293,(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨Z1953,(R (R (R Z6823 u52 52) u68 68) u116 116),Z1953,Z1953⟩,⟨Z2827,Z7335,Z2827,Z2827⟩,Z3860⟩,⟨⟨Z1284,Z5713,Z1284,Z1284⟩,⟨Z2136,(R Z6927 u70 70),Z2136,Z2136⟩,⟨Z3044,(R Z7500 u82 82),Z3044,Z3044⟩,Z4814⟩⟩,⟨⟨⟨Z472,Z5058,Z472,Z472⟩,⟨Z1503,Z6250,Z1503,Z1503⟩,⟨Z2337,Z7063,Z2337,Z2337⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7654 u52 52) u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z739,Z5183,Z739,Z739⟩,⟨(R u96 Z1649 96),(R (R Z6658 u52 52) u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2487 112),(R (R (R (R Z7209 u52 52) u74 74) u82 82) u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3620,Z7812,Z3620,Z3620⟩⟩,⟨⟨(R Z1145 u70 70),Z5348,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z2007,(R Z6853 u68 68),Z2007,Z2007⟩,⟨(R Z2887 u116 116),Z7379,(R Z2887 u116 116),(R Z2887 u116 116)⟩,Z3877⟩,⟨⟨(R Z1356 u74 74),Z5848,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2203,(R (R (R (R Z6953 u52 52) u70 70) u82 82) u116 116),Z2203,Z2203⟩,⟨Z3101,(R Z7519 u82 82),Z3101,Z3101⟩,Z4876⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),Z5078,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1520 32),(R (R Z6326 u52 52) u116 116),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2360 48),(R Z7092 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3418,(R (R Z7677 u52 52) u116 116),Z3418,Z3418⟩⟩,⟨⟨Z777,Z5229,Z777,Z777⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6734 u68 68) u82 82),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2712 113),(R Z7239 u74 74),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3706,(R (R Z7834 u52 52) u116 116),Z3706,Z3706⟩⟩,⟨⟨Z1190,Z5404,Z1190,Z1190⟩,⟨Z2027,(R (R (R Z6871 u52 52) u68 68) u116 116),Z2027,Z2027⟩,⟨Z2946,(R Z7406 u82 82),Z2946,Z2946⟩,Z4745⟩,⟨⟨Z1396,(R Z6022 u68 68),Z1396,Z1396⟩,⟨Z2231,(R Z6975 u70 70),Z2231,Z2231⟩,⟨Z3151,(R Z7544 u82 82),Z3151,Z3151⟩,Z4917⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26375 ok26375)
