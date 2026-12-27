import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s21250 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8855401025763917086774) (lf 90117) (lf 90117)) (node (lf 12819325107) (lf 1107996566926999560) (lf 12819325107) (lf 12819325107)) (node (lf 2023655) (lf 9003083075740035301450) (lf 2023655) (lf 2023655)) (lf 3457353)) (node (node (lf 936845490254913676) (lf 115459526115336) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 14295867593) (lf 1098962979258581006) (lf 14295867593) (lf 14295867593)) (lf 8389599349) (lf 5829855753602429288464)) (node (node (lf 14966841503) (lf 90170758316068) (lf 14966841503) (lf 14966841503)) (node (lf 1522263958689046546) (lf 9076599809669085937690) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 138004481663163) (lf 7600770212876601507868)) (node (node (lf 16174686381) (lf 1071972170840522834) (lf 16174686381) (lf 16174686381)) (node (lf 9224371956933029675162) (lf 1098976173398310950) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244301) (lf 9371864810638310735902))) (node (node (node (lf 9740061028098951421956) (lf 8043735281518988918842) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 12685107381) (lf 945832893064790028) (lf 12685107381) (lf 12685107381)) (node (lf 1958123) (lf 9224480056511715786868) (lf 1958123) (lf 1958123)) (lf 3408225)) (node (node (lf 1499289) (lf 1157540562351046668) (lf 1499289) (lf 1499289)) (node (lf 1486237360290627659) (lf 909824986230177806) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 1135043461982863540) (lf 8043492064049366286352)) (node (node (lf 99517413531813) (lf 141300800765990) (lf 99517413531813) (lf 99517413531813)) (node (lf 16443416787) (lf 1125984577426128922) (lf 16443416787) (lf 16443416787)) (lf 114852675792886373586534460) (lf 7379535384781250838556)) (node (node (lf 133053390700723) (lf 1157560360539963508) (lf 133053390700723) (lf 133053390700723)) (node (lf 16980353229) (lf 909824986230341682) (lf 16980353229) (lf 16980353229)) (lf 3244315) (lf 9371864816135868874792))) (node (node (node (lf 95118293082253) (lf 9371909873022863589454) (lf 95118293082253) (lf 95118293082253)) (node (lf 8523341871) (lf 8781388846397831544844) (lf 8523341871) (lf 8523341871)) (lf 132507192090799) (lf 3539313)) (node (node (lf 50029859676187) (lf 115459526115342) (lf 50029859676187) (lf 50029859676187)) (node (lf 14027432077) (lf 1071972167417741326) (lf 14027432077) (lf 14027432077)) (lf 136905775308983) (lf 9371765723749927010320)) (node (node (lf 12550791341) (lf 1157540564901183538) (lf 12550791341) (lf 12550791341)) (node (lf 8120901719) (lf 9076599815166644076580) (lf 8120901719) (lf 8120901719)) (lf 9445881521099197104318) (lf 9298140883638609985564)) (node (node (lf 65424767508519) (lf 135247849177096) (lf 65424767508519) (lf 65424767508519)) (node (lf 14967038159) (lf 1098976173398786098) (lf 14967038159) (lf 14967038159)) (lf 3326247) (lf 7896134300734210031662))) (node (node (node (lf 9961448981879765196810) (lf 9298276037806919712880) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1564861) (lf 9002920912068589207564) (lf 1564861) (lf 1564861)) (lf 13577380161132323012656) (lf 3244411)) (node (node (lf 10478164998020239958042) (lf 1157522971104264218) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 7583965261) (lf 738675008532152346) (lf 7583965261) (lf 7583965261)) (lf 113643749955258445950812216) (lf 8043492068447412797464)) (node (node (lf 34637770711055) (lf 141303619682374) (lf 34637770711055) (lf 34637770711055)) (node (lf 67626341195803) (lf 8781596025174830497828) (lf 67626341195803) (lf 67626341195803)) (lf 3260675) (lf 6862999530218191224862)) (node (node (lf 8120639529) (lf 115454224154632) (lf 8120639529) (lf 8120639529)) (node (lf 2105565) (lf 130849266565190) (lf 2105565) (lf 2105565)) (lf 3359035) (lf 9371864822732938641460)))) (node (node (node (node (lf 872488965) (lf 9298140897932261146678) (lf 872488965) (lf 872488965)) (node (lf 16845856947) (lf 130849266565128) (lf 16845856947) (lf 16845856947)) (node (lf 15503794345) (lf 1071972167417954386) (lf 15503794345) (lf 15503794345)) (lf 3260747)) (node (node (lf 12147990681) (lf 135250735710216) (lf 12147990681) (lf 12147990681)) (node (lf 1736908) (lf 909817289648668686) (lf 1736908) (lf 1736908)) (lf 8121131061) (lf 8043465042451602014224)) (node (node (lf 270365) (lf 909817295487451172) (lf 270365) (lf 270365)) (node (lf 133605361377491) (lf 84669643669530) (lf 133605361377491) (lf 133605361377491)) (lf 9372081034554964132026) (lf 8855148809891132719132)) (node (node (lf 32439284441139) (lf 1157560358258262098) (lf 32439284441139) (lf 32439284441139)) (node (lf 6241869909) (lf 111057922768934) (lf 6241869909) (lf 6241869909)) (lf 3293455) (lf 9150512888952648220702))) (node (node (node (lf 1006739467) (lf 8855419042361449857082) (lf 1006739467) (lf 1006739467)) (node (lf 12685058205) (lf 6051225687487578062860) (lf 12685058205) (lf 12685058205)) (lf 8389533805) (lf 3514795)) (node (node (lf 1761439) (lf 1125988426924900364) (lf 1761439) (lf 1761439)) (node (lf 1486237360290619402) (lf 1098976173398310926) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 2023543) (lf 9371657637358869921808)) (node (node (lf 30239724216359) (lf 141303216980006) (lf 30239724216359) (lf 30239724216359)) (node (lf 1810645) (lf 945846087204519972) (lf 1810645) (lf 1810645)) (lf 2089087) (lf 7896044218846057807900)) (node (node (lf 12416622771) (lf 801717702841434120) (lf 12416622771) (lf 12416622771)) (node (lf 6376087631) (lf 1098976173398474802) (lf 6376087631) (lf 6376087631)) (lf 3490077) (lf 9371864818334892130348))) (node (node (node (lf 112160656195725) (lf 9371927887421373104206) (lf 112160656195725) (lf 112160656195725)) (node (lf 17114325179) (lf 801717702841647116) (lf 17114325179) (lf 17114325179)) (lf 132507191861423) (lf 3309943)) (node (node (lf 50029859659787) (lf 130852689133582) (lf 50029859659787) (lf 50029859659787)) (node (lf 61028197556295) (lf 134148204101646) (lf 61028197556295) (lf 61028197556295)) (lf 140204310192311) (lf 8043708236831480463376)) (node (node (lf 15704998060) (lf 1157555958064201778) (lf 15704998060) (lf 15704998060)) (node (lf 8120901705) (lf 90167201808420) (lf 8120901705) (lf 8120901705)) (lf 1056893) (lf 8043537107742221467678)) (node (node (lf 11437512784544570728498) (lf 1098962979258581000) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 778329) (lf 9224471013028577312818) (lf 778329) (lf 778329)) (lf 3506473) (lf 9371873826633658515502))) (node (node (node (lf 9346855575561) (lf 10805583886) (lf 9346855575561) (lf 9346855575561)) (node (lf 2105535) (lf 1071933684510982156) (lf 2105535) (lf 2105535)) (lf 16577896691) (lf 3391869)) (node (node (lf 14832345229) (lf 1157536165243994138) (lf 14832345229) (lf 14832345229)) (node (lf 7583965201) (lf 9224110711864247484442) (lf 7583965201) (lf 7583965201)) (lf 9445854497302812229816) (lf 9371765728147973521432)) (node (node (lf 16040583343) (lf 945866983227408458) (lf 16040583343) (lf 16040583343)) (node (lf 67626072629275) (lf 1071946878650515492) (lf 67626072629275) (lf 67626072629275)) (lf 3326211) (lf 9371765731446508404766)) (node (node (lf 16711622839) (lf 945853783786012680) (lf 16711622839) (lf 16711622839)) (node (lf 1777825) (lf 1099009158747635782) (lf 1777825) (lf 1777825)) (lf 3440961) (lf 8043618185729653817398)))) (node (node (node (node (lf 22541129293829) (lf 9298276005921082507318) (lf 22541129293829) (lf 22541129293829)) (node (lf 4094124085) (lf 1099009158747635720) (lf 4094124085) (lf 4094124085)) (node (lf 16711753897) (lf 9003083080138081812562) (lf 16711753897) (lf 16711753897)) (lf 3195219)) (node (node (lf 12080873624) (lf 725164211797442572) (lf 12080873624) (lf 12080873624)) (node (lf 179226167279687) (lf 1098968476816801806) (lf 179226167279687) (lf 179226167279687)) (lf 68727329169461) (lf 7600761199080276983824)) (node (node (lf 1319069) (lf 1157555957124677668) (lf 1319069) (lf 1319069)) (node (lf 133055538430163) (lf 7748542322750639390746) (lf 133055538430163) (lf 133055538430163)) (lf 68727732084845) (lf 6862945485923151052828)) (node (node (lf 1378133375302656018) (lf 141303619682412) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 8389369941) (lf 1126015363751493670) (lf 8389369941) (lf 8389369941)) (lf 3490065) (lf 8855419026968287068190))) (node (node (node (lf 5033287691) (lf 9371900864724097204300) (lf 5033287691) (lf 5033287691)) (node (lf 16980091037) (lf 693631315676971020) (lf 16980091037) (lf 16980091037)) (lf 69826572574799) (lf 3285391)) (node (node (lf 1261056277933719577) (lf 10804838414) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 128657491869899) (lf 134148203790350) (lf 128657491869899) (lf 128657491869899)) (lf 69826975031351) (lf 9371702673355143708688)) (node (node (lf 161631833538599) (lf 141303753916454) (lf 161631833538599) (lf 161631833538599)) (node (lf 52232641470535) (lf 1107975676205776932) (lf 52232641470535) (lf 52232641470535)) (lf 115457138711704186634616894) (lf 9297996768450533867548)) (node (node (lf 16443154611) (lf 1107962482066030600) (lf 16443154611) (lf 16443154611)) (node (lf 6376054815) (lf 8781560004074392862770) (lf 6376054815) (lf 6376054815)) (lf 3522847) (lf 7600878309163263246382))) (node (node (node (lf 918828892453732493) (lf 9372062995410194464846) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819226783) (lf 7748434228663000907788) (lf 12819226783) (lf 12819226783)) (lf 131407143362735) (lf 3424633)) (node (node (lf 120409073901723) (lf 135250735710222) (lf 120409073901723) (lf 120409073901723)) (node (lf 131406606491851) (lf 1108016358136594446) (lf 131406606491851) (lf 131406606491851)) (lf 9150697582724241866934) (lf 9372026932528314974224)) (node (node (lf 11879686309) (lf 1157560356110778418) (lf 11879686309) (lf 11879686309)) (node (lf 14564384969) (lf 1125990074983956516) (lf 14564384969) (lf 14564384969)) (lf 2105597) (lf 6862972508620426952734)) (node (node (lf 1107989974287311026) (lf 90164651393032) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 729121) (lf 1098989367538040902) (lf 729121) (lf 729121)) (lf 3227955) (lf 8855419035764380090414))) (node (node (node (lf 44531361898505) (lf 10804641800) (lf 44531361898505) (lf 44531361898505)) (node (lf 2105533) (lf 9003083041655174840332) (lf 2105533) (lf 2105533)) (lf 16846348531) (lf 3539325)) (node (node (lf 52228882915343) (lf 141297579819034) (lf 52228882915343) (lf 52228882915343)) (node (lf 14027448465) (lf 945840589646381082) (lf 14027448465) (lf 14027448465)) (lf 68727731871803) (lf 6198817663272125448220)) (node (node (lf 7583703085) (lf 1071967769371164705) (lf 7583703085) (lf 7583703085)) (node (lf 122610245001371) (lf 9076870031144286797860) (lf 122610245001371) (lf 122610245001371)) (lf 3482023) (lf 7822257243650597011486)) (node (node (lf 1531963) (lf 115454224416776) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 8781596046065551425610) (lf 1925351) (lf 1925351)) (lf 3547567) (lf 7822347328837284118582)))) (node (node (node (node (lf 22541666230281) (lf 7896134307331279798330) (lf 22541666230281) (lf 22541666230281)) (node (lf 8389107765) (lf 693631310173945868) (lf 8389107765) (lf 8389107765)) (node (lf 136354878521512) (lf 1099009158747635820) (lf 136354878521512) (lf 136354878521512)) (lf 3342675)) (node (node (lf 116560313417880) (lf 88520081850380) (lf 116560313417880) (lf 116560313417880)) (node (lf 1712329) (lf 7248068622) (lf 1712329) (lf 1712329)) (lf 139104933028053) (lf 6641539514444890226704)) (node (node (lf 29139809902597) (lf 1157562554194542628) (lf 29139809902597) (lf 29139809902597)) (node (lf 14564368595) (lf 945840591391571994) (lf 14564368595) (lf 14564368595)) (lf 68727329366109) (lf 6862972507520915324956)) (node (node (lf 133603213631667) (lf 1157559260625666158) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832853205) (lf 137447141638182) (lf 14832853205) (lf 14832853205)) (lf 3473689) (lf 9372026940224896368670))) (node (node (node (lf 42333143965709) (lf 8043744299713359953998) (lf 42333143965709) (lf 42333143965709)) (node (lf 8523341883) (lf 6567779557548658819084) (lf 8523341883) (lf 8523341883)) (lf 1648379043718479918) (lf 3441009)) (node (node (lf 1269787) (lf 10805100558) (lf 1269787) (lf 1269787)) (node (lf 12249124504285802504204) (lf 111057922768910) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 136905775538391) (lf 9150368766067990708240)) (node (node (lf 10920724719606218129416) (lf 141299190120498) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 16577650899) (lf 7748434241857140441124) (lf 16577650899) (lf 16577650899)) (lf 140204310388959) (lf 8043708243428550230044)) (node (node (lf 16443154597) (lf 111055640576008) (lf 16443154597) (lf 16443154597)) (node (lf 14967070935) (lf 8781596032871411892274) (lf 14967070935) (lf 14967070935)) (lf 3211559) (lf 7600896323561772761134))) (node (node (node (lf 43433863553039) (lf 9371927891819419615318) (lf 43433863553039) (lf 43433863553039)) (node (lf 516153) (lf 76973062275084) (lf 516153) (lf 516153)) (lf 9372026984762365821102) (lf 3539321)) (node (node (lf 119859250954395) (lf 738678859909857306) (lf 119859250954395) (lf 119859250954395)) (node (lf 130856783577295) (lf 6567779565245240213530) (lf 130856783577295) (lf 130856783577295)) (lf 66528440393817) (lf 6862891440528599253016)) (node (node (lf 12684992653) (lf 141301337702470) (lf 12684992653) (lf 12684992653)) (node (lf 1794139) (lf 9002920925262728740900) (lf 1794139) (lf 1794139)) (lf 3195139) (lf 8855220868584682405918)) (node (node (lf 3825639465) (lf 1098968476816801800) (lf 3825639465) (lf 3825639465)) (node (lf 1827025) (lf 1071972167417741382) (lf 1827025) (lf 1827025)) (lf 3391797) (lf 9372062977818008420398))) (node (node (node (lf 82209907429036952849055752) (lf 97867339808776) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1450145) (lf 84664945688590) (lf 1450145) (lf 1450145)) (lf 16846315699) (lf 3473791)) (node (node (lf 10551960982613844549646) (lf 1157559254988521498) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 14027399313) (lf 801725400765317146) (lf 14027399313) (lf 14027399313)) (lf 140204713140467) (lf 6715326497336932417564)) (node (node (lf 11879702701) (lf 1157560357721391178) (lf 11879702701) (lf 11879702701)) (node (lf 138003407855771) (lf 9224480012531250675748) (lf 138003407855771) (lf 138003407855771)) (lf 3211529) (lf 9150422816960100646942)) (node (node (lf 11585104751533025091634) (lf 137447141326856) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 958573) (lf 1071967769371443274) (lf 958573) (lf 958573)) (lf 3260743) (lf 9150512902146787754038))))) (node (node (node (node (node (lf 155653) (lf 9298122883533751631926) (lf 155653) (lf 155653)) (node (lf 12819325083) (lf 115455969345544) (lf 12819325083) (lf 12819325083)) (node (lf 16577847527) (lf 9076870052035007725642) (lf 16577847527) (lf 16577847527)) (lf 3539273)) (node (node (lf 3422773267) (lf 17247862792) (lf 3422773267) (lf 3422773267)) (node (lf 14228750536) (lf 90162503909390) (lf 14228750536) (lf 14228750536)) (lf 68727597867093) (lf 6198790635077291409424)) (node (node (lf 999903581619609754) (lf 801730904430362660) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1522266157712302098) (lf 9224173762259030786074) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 9372081034555501134042) (lf 7822131141761518780444)) (node (node (lf 11879653521) (lf 1157555960211685458) (lf 11879653521) (lf 11879653521)) (node (lf 9224371956933029609626) (lf 115454224416806) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326221) (lf 7896134291938117009438))) (node (node (node (lf 9740205143287027277828) (lf 8043744288718243676218) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12685107373) (lf 76973061816332) (lf 12685107373) (lf 12685107373)) (lf 16846250187) (lf 3440993)) (node (node (lf 1761433) (lf 141296640294924) (lf 1761433) (lf 1761433)) (node (lf 12175256455500821782538) (lf 945853783786012686) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 1117027414004367540) (lf 8855148803294062952464)) (node (node (lf 11544101029) (lf 115459526115366) (lf 11544101029) (lf 11544101029)) (node (lf 16443449557) (lf 801730896981180452) (lf 16443449557) (lf 16443449557)) (lf 1153060609606975676) (lf 7527109337371195686940)) (node (node (lf 1482805) (lf 1157562559563251828) (lf 1482805) (lf 1482805)) (node (lf 14832738461) (lf 945853783786176562) (lf 14832738461) (lf 14832738461)) (lf 3277083) (lf 9371873823335123632168))) (node (node (node (lf 112711552868493) (lf 8855419053356566134862) (lf 112711552868493) (lf 112711552868493)) (node (lf 8523341855) (lf 9002749775282748817420) (lf 8523341855) (lf 8523341855)) (lf 140203907735783) (lf 3211639)) (node (node (lf 50029725442059) (lf 141301337702414) (lf 50029725442059) (lf 50029725442059)) (node (lf 990906280989769868) (lf 1098993765584617486) (lf 990906280989769868) (lf 990906280989769868)) (lf 140204310421719) (lf 8043618164838932889616)) (node (node (lf 15772115119) (lf 97867340283954) (lf 15772115119) (lf 15772115119)) (node (lf 5973401625) (lf 9224173767756588924964) (lf 5973401625) (lf 5973401625)) (lf 9445881518900173848766) (lf 9371927859933582409756)) (node (node (lf 34638307680295) (lf 84664945688584) (lf 34638307680295) (lf 34638307680295)) (node (lf 17114587351) (lf 1125997771565662258) (lf 17114587351) (lf 17114587351)) (lf 3375401) (lf 8043708253324154880046))) (node (node (node (lf 9961593097067841052682) (lf 9372063014101892137072) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1564857) (lf 945832894810177548) (lf 1564857) (lf 1564857)) (lf 13577380161132188794928) (lf 3277179)) (node (node (lf 85837127663781805736280076) (lf 88521021374490) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5436448785) (lf 8781388854094412939290) (lf 5436448785) (lf 5436448785)) (lf 13872528070710259286072) (lf 6862945483724127797272)) (node (node (lf 61026049777679) (lf 141303753916486) (lf 61026049777679) (lf 61026049777679)) (node (lf 67626072694859) (lf 9002956954059747770404) (lf 67626072694859) (lf 67626072694859)) (lf 3285391) (lf 8043591150937750011934)) (node (node (lf 8120639513) (lf 7248068616) (lf 8120639513) (lf 8120639513)) (node (lf 1810593) (lf 134148204101702) (lf 1810593) (lf 1810593)) (lf 3350935) (lf 9150512901047276126260)))) (node (node (node (node (lf 2483101701) (lf 9371927874227233570870) (lf 2483101701) (lf 2483101701)) (node (lf 138001260109979) (lf 134148204101640) (lf 138001260109979) (lf 138001260109979)) (node (lf 16712081609) (lf 1098993765584830546) (lf 16712081609) (lf 16712081609)) (lf 3293515)) (node (node (lf 14295474329) (lf 141303753916424) (lf 14295474329) (lf 14295474329)) (node (lf 47834058006599) (lf 945846087204503566) (lf 47834058006599) (lf 47834058006599)) (lf 66528305913909) (lf 5829873768000938803216)) (node (node (lf 270361) (lf 945846092506480676) (lf 270361) (lf 270361)) (node (lf 1089990970954121427) (lf 1098962979258941466) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 9298289549712696230074) (lf 9150296715071022415900)) (node (node (lf 11289668611578937106450) (lf 1157562557281550418) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 6241869901) (lf 1098989367538040870) (lf 6241869901) (lf 6241869901)) (lf 3408145) (lf 9371873817837565493278))) (node (node (node (lf 1812045835) (lf 9150566947541339553850) (lf 1812045835) (lf 1812045835)) (node (lf 16980091061) (lf 693631310979350540) (lf 16980091061) (lf 16980091061)) (lf 68727060930637) (lf 3539297)) (node (node (lf 1761463) (lf 1157562552583929868) (lf 1761463) (lf 1761463)) (node (lf 120410416455883) (lf 111055641034766) (lf 120410416455883) (lf 120410416455883)) (lf 69827109511255) (lf 6862945479326081286160)) (node (node (lf 1324087980348211239) (lf 134151224066086) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 2007253) (lf 90167201546276) (lf 2007253) (lf 2007253)) (lf 69827243729007) (lf 8043618171436002656284)) (node (node (lf 12685058227) (lf 76970511663112) (lf 12685058227) (lf 12685058227)) (node (lf 8523604059) (lf 1125997771565350962) (lf 8523604059) (lf 8523604059)) (lf 3359007) (lf 9298140892434703007788))) (node (node (node (lf 112161729937549) (lf 9298239990318203011150) (lf 112161729937549) (lf 112161729937549)) (node (lf 12819292335) (lf 945832893064986636) (lf 12819292335) (lf 12819292335)) (lf 140203773485231) (lf 3342711)) (node (node (lf 50031738740763) (lf 141303216979982) (lf 50031738740763) (lf 50031738740763)) (node (lf 43435743043599) (lf 135247849947150) (lf 43435743043599) (lf 43435743043599)) (lf 9372063017957968363734) (lf 9150512881256066826256)) (node (node (lf 15704998062) (lf 1098976176418750514) (lf 15704998062) (lf 15704998062)) (node (lf 5973286937) (lf 1071946878650204196) (lf 5973286937) (lf 5973286937)) (lf 1056889) (lf 9150341752166807830558)) (node (node (lf 12416639155) (lf 1125984577425457160) (lf 12416639155) (lf 12416639155)) (node (lf 778321) (lf 945866977925742662) (lf 778321) (lf 778321)) (lf 3522857) (lf 9371900848231422787630))) (node (node (node (lf 26939175854093) (lf 141303216980001) (lf 26939175854093) (lf 26939175854093)) (node (lf 1548473) (lf 1098955282677858316) (lf 1548473) (lf 1548473)) (lf 16846332147) (lf 3416479)) (node (node (lf 8117414157133615939724) (lf 945844442769276954) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14027448525) (lf 801725399423041562) (lf 14027448525) (lf 14027448525)) (lf 2056315) (lf 8043618169236979400728)) (node (node (lf 130854635831471) (lf 1157540566511796298) (lf 130854635831471) (lf 130854635831471)) (node (lf 121510733439179) (lf 1107975676206350372) (lf 121510733439179) (lf 121510733439179)) (lf 3350935) (lf 7379535385880762466334)) (node (node (lf 12416622761) (lf 97863783038984) (lf 12416622761) (lf 12416622761)) (node (lf 2105553) (lf 1108019656671526982) (lf 2105553) (lf 2105553)) (lf 3473729) (lf 9297996782744185028662)))) (node (node (node (node (lf 40133315338245) (lf 9372062982216054931510) (lf 40133315338245) (lf 40133315338245)) (node (lf 4094124061) (lf 1108016358136594440) (lf 4094124061) (lf 4094124061)) (node (lf 136355549855944) (lf 9076870056433054236754) (lf 136355549855944) (lf 136355549855944)) (lf 3227987)) (node (node (lf 14228357272) (lf 88520081588236) (lf 14228357272) (lf 14228357272)) (node (lf 179226167328839) (lf 1107975676205760526) (lf 179226167328839) (lf 179226167328839)) (lf 7852433461) (lf 8043483056850111528976)) (node (node (lf 1319065) (lf 1157559255659610148) (lf 1319065) (lf 1319065)) (node (lf 133055538446547) (lf 909811794372542490) (lf 133055538446547) (lf 133055538446547)) (lf 68727732084829) (lf 8043537106642709839900)) (node (node (lf 1378133375436873746) (lf 141303753916524) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 6241820701) (lf 130849266565158) (lf 6241820701) (lf 6241820701)) (lf 3522833) (lf 9150566932148176764958))) (node (node (node (lf 5033385995) (lf 9372026965513663807564) (lf 5033385995) (lf 5033385995)) (node (lf 4228341815) (lf 9002704739286475030540) (lf 4228341815) (lf 4228341815)) (lf 69826572574767) (lf 3309935)) (node (node (lf 10330573028833030774792) (lf 17247289358) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1679437) (lf 135247849635854) (lf 1679437) (lf 1679437)) (lf 1684412239320891446) (lf 7600842263873569800208)) (node (node (lf 1384489) (lf 137449758998566) (lf 1384489) (lf 1384489)) (node (lf 65426781003847) (lf 1125990074983694372) (lf 65426781003847) (lf 65426781003847)) (lf 115457138711704186097745982) (lf 9371783744745506291740)) (node (node (lf 12416622757) (lf 90162369511432) (lf 12416622757) (lf 12416622757)) (node (lf 8523604047) (lf 9002920932959310135346) (lf 8523604047) (lf 8523604047)) (lf 3178789) (lf 7896026214343152943150))) (node (node (node (lf 25839664226315) (lf 9372081009808703979598) (lf 25839664226315) (lf 25839664226315)) (node (lf 17114325167) (lf 801717706734059532) (lf 17114325167) (lf 17114325167)) (lf 140203773255855) (lf 3449251)) (node (node (lf 102265185861787) (lf 141303753916430) (lf 102265185861787) (lf 102265185861787)) (node (lf 1071978771065200842) (lf 1108019656671526926) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 9372063017957162926262) (lf 9372080975723843518480)) (node (node (lf 11879686285) (lf 1125997774183022642) (lf 11879686285) (lf 11879686285)) (node (lf 14564368585) (lf 7748542328248197529636) (lf 14564368585) (lf 14564368585)) (lf 2105593) (lf 7379481342685233922078)) (node (node (lf 3825655861) (lf 945846087204503560) (lf 3825655861) (lf 3825655861)) (node (lf 106390194915959185433296928) (lf 1107996566926999622) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3277107) (lf 9371927869829187059758))) (node (node (node (lf 44533509398537) (lf 88521021014024) (lf 44533509398537) (lf 44533509398537)) (node (lf 1515697) (lf 9076897039547911536652) (lf 1515697) (lf 1515697)) (lf 16577880275) (lf 3359103)) (node (node (lf 52231030431771) (lf 1071945232335880218) (lf 52231030431771) (lf 52231030431771)) (node (lf 14027432137) (lf 84669643407386) (lf 14027432137) (lf 14027432137)) (lf 69827243499579) (lf 6346391615862070296604)) (node (node (lf 3288670225) (lf 1157555959674814538) (lf 3288670225) (lf 3288670225)) (node (lf 138003676356763) (lf 9224443983734231646244) (lf 138003676356763) (lf 138003676356763)) (lf 3514795) (lf 7896044219945569435678)) (node (node (lf 67624059232283) (lf 7248330760) (lf 67624059232283) (lf 67624059232283)) (node (lf 1990887) (lf 9002956974950468698186) (lf 1990887) (lf 1990887)) (lf 3162439) (lf 7896134305132256542774)))) (node (node (node (node (lf 40133852274697) (lf 8043708259921224646714) (lf 40133852274697) (lf 40133852274697)) (node (lf 4094009373) (lf 738667307118739468) (lf 4094009373) (lf 4094009373)) (node (lf 136355549610152) (lf 1126030756914511980) (lf 136355549610152) (lf 136355549610152)) (lf 3391829)) (node (node (lf 1302681) (lf 141296639983628) (lf 1302681) (lf 1302681)) (node (lf 1777865) (lf 130849265991694) (lf 1777865) (lf 1777865)) (lf 139104933028021) (lf 6715326490739862650896)) (node (node (lf 3557105701) (lf 97867339808806) (lf 3557105701) (lf 3557105701)) (node (lf 14832804051) (lf 1071941381092376602) (lf 14832804051) (lf 14832804051)) (lf 68727329366077) (lf 8043564128240474112028)) (node (node (lf 102266796671155) (lf 1108016361022341230) (lf 102266796671155) (lf 102266796671155)) (node (lf 14832853197) (lf 1099009158747635750) (lf 14832853197) (lf 14832853197)) (lf 3490073) (lf 7600842277067709333544))) (node (node (node (lf 80999653353768227677749252) (lf 8855401038958056620110) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228309023) (lf 738667309400621068) (lf 4228309023) (lf 4228309023)) (lf 13503584177088541343790) (lf 3457393)) (node (node (lf 17044376608787) (lf 17247551502) (lf 17044376608787) (lf 17044376608787)) (node (lf 14027432139) (lf 1098989367538040846) (lf 14027432139) (lf 14027432139)) (lf 136905775538359) (lf 9297942718657935556624)) (node (node (lf 11879653541) (lf 909824992068845618) (lf 11879653541) (lf 11879653541)) (node (lf 16577716439) (lf 801730900873592868) (lf 16577716439) (lf 16577716439)) (lf 140204310388927) (lf 8043744272225569259548)) (node (node (lf 9002857885867424759972) (lf 7247872008) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070927) (lf 9002956961756329164850) (lf 14967070927) (lf 14967070927)) (lf 3227943) (lf 8043618181331607306286))) (node (node (node (lf 25840603750411) (lf 9150666042126304673878) (lf 25840603750411) (lf 25840603750411)) (node (lf 516145) (lf 1098955282677547020) (lf 516145) (lf 516145)) (lf 9372026984762097385646) (lf 3187075)) (node (node (lf 119859250970779) (lf 88521021112346) (lf 119859250970779) (lf 119859250970779)) (node (lf 130856783569098) (lf 738675005982015514) (lf 130856783569098) (lf 130856783569098)) (lf 66528440393785) (lf 8043483061248158040088)) (node (node (lf 846773498580074636) (lf 17247862854) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 51133398212635) (lf 9076707901557701165092) (lf 51133398212635) (lf 51133398212635)) (lf 3219847) (lf 9150368773764572102686)) (node (node (lf 3825639449) (lf 1107975676205760520) (lf 3825639449) (lf 3825639449)) (node (lf 2105567) (lf 1098993765584617542) (lf 2105567) (lf 2105567)) (lf 3424565) (lf 9372080992216517935150))) (node (node (node (lf 114359947894924) (lf 10805100552) (lf 114359947894924) (lf 114359947894924)) (node (lf 2105521) (lf 801725399422943246) (lf 2105521) (lf 2105521)) (lf 16309182643) (lf 3506559)) (node (node (lf 12819095707) (lf 1107974029354909722) (lf 12819095707) (lf 12819095707)) (node (lf 1728595) (lf 7453286331179692605466) (lf 1728595) (lf 1728595)) (lf 140204713140459) (lf 6862900449926877265948)) (node (node (lf 11879702697) (lf 1157562556744679498) (lf 11879702697) (lf 11879702697)) (node (lf 138003407790235) (lf 97861232902182) (lf 138003407790235) (lf 138003407790235)) (lf 3293449) (lf 9297996769550045495326)) (node (node (lf 12685107379) (lf 945866977925742600) (lf 12685107379) (lf 12685107379)) (node (lf 892965) (lf 1098989367538319434) (lf 892965) (lf 892965)) (lf 3293511) (lf 9298086854736732602422))))) (node (node (node (node (node (lf 155659) (lf 9371909859828724056118) (lf 155659) (lf 155659)) (node (lf 16845889723) (lf 1098993765584617480) (lf 16845889723) (lf 16845889723)) (node (lf 16175128777) (lf 9076897073632771997770) (lf 16175128777) (lf 16175128777)) (lf 3195211)) (node (node (lf 5570256915) (lf 130852689133576) (lf 5570256915) (lf 5570256915)) (node (lf 1671368) (lf 801730896981164046) (lf 1671368) (lf 1671368)) (lf 68727597867061) (lf 6862873421732043227152)) (node (node (lf 1318945) (lf 90170758578212) (lf 1318945) (lf 1318945)) (node (lf 1522266157846519826) (lf 909811792090808346) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 9372081034555501134010) (lf 7895918118056491204636)) (node (node (lf 16174686377) (lf 1098993768604794962) (lf 16174686377) (lf 16174686377)) (node (lf 9224362949183415074970) (lf 7248330790) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211535) (lf 8043708244528061857822))) (node (node (node (lf 9740205152083120300036) (lf 9298122885732774887482) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16980091067) (lf 1098955282677088268) (lf 16980091067) (lf 16980091067)) (lf 2056427) (lf 3473761)) (node (node (lf 14429905049) (lf 1157559254048997388) (lf 14429905049) (lf 14429905049)) (node (lf 1486230763086635018) (lf 97863783038990) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 1135041812513849524) (lf 9150296708473952649232)) (node (node (lf 12080971941) (lf 141301337702438) (lf 12080971941) (lf 12080971941)) (node (lf 1777877) (lf 90164651409444) (lf 1777877) (lf 1777877)) (lf 1153060609606779068) (lf 7600896313666168111132)) (node (node (lf 64324987412517) (lf 1126035157578367094) (lf 64324987412517) (lf 64324987412517)) (node (lf 16980353181) (lf 97863783202866) (lf 16980353181) (lf 16980353181)) (lf 3391773) (lf 9371765739143089799212))) (node (node (node (lf 112711552966797) (lf 9150566958536455831630) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819325111) (lf 9076536751577721241612) (lf 12819325111) (lf 12819325111)) (lf 140203907735759) (lf 3252619)) (node (node (lf 50031738724379) (lf 10805411854) (lf 50031738724379) (lf 50031738724379)) (node (lf 1695823) (lf 1108000964973576206) (lf 1695823) (lf 1695823)) (lf 140204310421687) (lf 9371864802941729341456)) (node (node (lf 12483674284) (lf 141299190431794) (lf 12483674284) (lf 12483674284)) (node (lf 8120901717) (lf 909817289648947236) (lf 8120901717) (lf 8120901717)) (lf 2105473) (lf 9372026939125384740892)) (node (node (lf 65424633258023) (lf 909811792090447880) (lf 65424633258023) (lf 65424633258023)) (node (lf 17114587343) (lf 9003083062545895768114) (lf 17114587343) (lf 17114587343)) (lf 3424553) (lf 9150512897748741242926))) (node (node (node (lf 9961593105863934074890) (lf 9372081028500401651824) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1564849) (lf 9002956940865608237068) (lf 1564849) (lf 1564849)) (lf 16175194321) (lf 3309947)) (node (node (lf 10478164998020239958028) (lf 141297579507738) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 7583965257) (lf 9002749782979330211866) (lf 7583965257) (lf 7583965257)) (lf 13872528070710125068344) (lf 8043537104443686584344)) (node (node (lf 11142328850567662002190) (lf 137449758998598) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 50033349713947) (lf 9076743930354720194596) (lf 50033349713947) (lf 50033349713947)) (lf 3293443) (lf 8043600158137004769310)) (node (node (lf 12416639157) (lf 134148203528200) (lf 12416639157) (lf 12416639157)) (node (lf 1777873) (lf 135247849947206) (lf 1777873) (lf 1777873)) (lf 3375425) (lf 9298122882434240004148)))) (node (node (node (node (lf 2483134469) (lf 9150666024534118629430) (lf 2483134469) (lf 2483134469)) (node (lf 16845856923) (lf 135247849947144) (lf 16845856923) (lf 16845856923)) (node (lf 16712081577) (lf 1108000964973789266) (lf 16712081577) (lf 16712081577)) (lf 3342667)) (node (node (lf 14295670937) (lf 137449758998536) (lf 14295670937) (lf 14295670937)) (node (lf 1468220762757857351) (lf 90167201529870) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 8389566549) (lf 6198808649475800924176)) (node (node (lf 270353) (lf 141298250907684) (lf 270353) (lf 270353)) (node (lf 119861130461395) (lf 1107970178647900186) (lf 119861130461395) (lf 119861130461395)) (lf 9372076526007534436538) (lf 9297870667660967264284)) (node (node (lf 1378133375436881971) (lf 141303216980076) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 8389369947) (lf 115455969345574) (lf 8389369947) (lf 8389369947)) (lf 3440913) (lf 8043735266125826129950))) (node (node (node (lf 5033271307) (lf 9298140900131284402234) (lf 5033271307) (lf 5033271307)) (node (lf 12684992669) (lf 6567734521552385032204) (lf 12684992669) (lf 12684992669)) (lf 68727060930605) (lf 3211631)) (node (node (lf 117659959279768) (lf 88521021014030) (lf 117659959279768) (lf 117659959279768)) (node (lf 128656686547147) (lf 115454224416782) (lf 128656686547147) (lf 128656686547147)) (lf 69827109511223) (lf 8043537100045640073232)) (node (node (lf 161631296618535) (lf 141303619682342) (lf 161631296618535) (lf 161631296618535)) (node (lf 1761367) (lf 1071946878649942052) (lf 1761367) (lf 1761367)) (lf 69826975227999) (lf 8855274910680699322396)) (node (node (lf 12148170917) (lf 945832893064773640) (lf 12148170917) (lf 12148170917)) (node (lf 6376087583) (lf 7748542335944778924082) (lf 6376087583) (lf 6376087583)) (lf 3408159) (lf 9372026947921477763116))) (node (node (node (lf 918828892453732493) (lf 9372026966613175435342) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819292319) (lf 76973062012940) (lf 12819292319) (lf 12819292319)) (lf 140203773452495) (lf 3375481)) (node (node (lf 85232590957988797898440714) (lf 134151224066062) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 61028197556239) (lf 137447141638158) (lf 61028197556239) (lf 61028197556239)) (lf 9372063017957968363702) (lf 9371873810140984098832)) (node (node (lf 1417261) (lf 1157559256599134258) (lf 1417261) (lf 1417261)) (node (lf 8120901657) (lf 1098968476817080356) (lf 8120901657) (lf 8120901657)) (lf 1056881) (lf 6862963501421172195358)) (node (node (lf 12819292339) (lf 90162503909384) (lf 12819292339) (lf 12819292339)) (node (lf 761945) (lf 111057922768966) (lf 761945) (lf 761945)) (lf 3359023) (lf 9150548926545760272430))) (node (node (node (lf 44531361898509) (lf 137449759055994) (lf 44531361898509) (lf 44531361898509)) (node (lf 1548465) (lf 1107962482066817036) (lf 1548465) (lf 1548465)) (lf 16443662547) (lf 3473789)) (node (node (lf 1302559) (lf 1157540563290570778) (lf 1302559) (lf 1302559)) (node (lf 14027448521) (lf 84667093270554) (lf 14027448521) (lf 14027448521)) (lf 69827377979483) (lf 9371864807339775852568)) (node (node (lf 3288719377) (lf 111061479817290) (lf 3288719377) (lf 3288719377)) (node (lf 122610245066955) (lf 1125990074984267812) (lf 122610245066955) (lf 122610245066955)) (lf 3416479) (lf 7527109338470707314718)) (node (node (lf 12416622745) (lf 1098976173398310920) (lf 12416622745) (lf 12416622745)) (node (lf 1712289) (lf 1126034055449444422) (lf 1712289) (lf 1712289)) (lf 3506497) (lf 9371846809433940754486)))) (node (node (node (node (lf 40133852209157) (lf 9372080996614564446262) (lf 40133852209157) (lf 40133852209157)) (node (lf 8389107771) (lf 1108019656671526920) (lf 8389107771) (lf 8389107771)) (node (lf 136355549855912) (lf 9076897078030818508882) (lf 136355549855912) (lf 136355549855912)) (lf 3277139)) (node (node (lf 14228553880) (lf 141296639721484) (lf 14228553880) (lf 14228553880)) (node (lf 1646665) (lf 1125990074983677966) (lf 1646665) (lf 1646665)) (lf 139104664576213) (lf 6198817656675055681552)) (node (node (lf 1319057) (lf 1107975679092113444) (lf 1319057) (lf 1319057)) (node (lf 1744981) (lf 9002920919765170602010) (lf 1744981) (lf 1744981)) (lf 68727732084797) (lf 8043555121041219354652)) (node (node (lf 102816619602099) (lf 137449758998636) (lf 102816619602099) (lf 102816619602099)) (node (lf 8389369933) (lf 134148204101670) (lf 8389369933) (lf 8389369933)) (lf 3408153) (lf 9298140884738121613342))) (node (node (node (lf 1155085) (lf 9372062994310682837068) (lf 1155085) (lf 1155085)) (node (lf 4228341807) (lf 9076491715581447454732) (lf 4228341807) (lf 4228341807)) (lf 62129856700463) (lf 3342703)) (node (node (lf 10330573028833030774792) (lf 97867339808782) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 59928551710733) (lf 137447141326862) (lf 59928551710733) (lf 59928551710733)) (lf 1684415537855774774) (lf 7895990169053459496976)) (node (node (lf 26940786663461) (lf 141304022384678) (lf 26940786663461) (lf 26940786663461)) (node (lf 16577667287) (lf 801730898323456036) (lf 16577667287) (lf 16577667287)) (lf 140204578889967) (lf 8043681221830785957916)) (node (node (lf 12685058213) (lf 97859890429960) (lf 12685058213) (lf 12685058213)) (node (lf 6375989279) (lf 9076707909254282559538) (lf 6375989279) (lf 6375989279)) (lf 3309861) (lf 9150404811357684154414))) (node (node (node (lf 25840603766799) (lf 9372026969911710318676) (lf 25840603766799) (lf 25840603766799)) (node (lf 17114325151) (lf 9002812825677532119052) (lf 17114325151) (lf 17114325151)) (lf 9372026984762366017742) (lf 3473785)) (node (node (lf 119857371906203) (lf 137449758998542) (lf 119857371906203) (lf 119857371906203)) (node (lf 122059751022794) (lf 1126034055449444366) (lf 122059751022794) (lf 122059751022794)) (lf 9372058511608756486326) (lf 5829873772398985314328)) (node (node (lf 12684992677) (lf 1157562555134066738) (lf 12684992677) (lf 12684992677)) (node (lf 16711885001) (lf 909817291930681380) (lf 16711885001) (lf 16711885001)) (lf 2105585) (lf 7600842271570151194654)) (node (node (lf 3825655833) (lf 90167201529864) (lf 3825655833) (lf 3825655833)) (node (lf 1827037) (lf 1126010965704917062) (lf 1827037) (lf 1827037)) (lf 3309875) (lf 9150666020136072118318))) (node (node (node (lf 82209907429036952849072140) (lf 10804838408) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1515681) (lf 9224470992137856385036) (lf 1515681) (lf 1515681)) (lf 16577880243) (lf 3383707)) (node (node (lf 10551960966121102983182) (lf 1157555956453589018) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 16174948557) (lf 1098962979258679322) (lf 16174948557) (lf 16174948557)) (lf 1702428837122097210) (lf 6420178592157042720796)) (node (node (lf 7583703081) (lf 1098989367538040865) (lf 7583703081) (lf 7583703081)) (node (lf 138003407855819) (lf 9076897052742051069988) (lf 138003407855819) (lf 138003407855819)) (lf 3547567) (lf 8043618172535514284062)) (node (node (lf 67624193450011) (lf 134148203790344) (lf 67624193450011) (lf 67624193450011)) (node (lf 1990891) (lf 9076743951245441122378) (lf 1990891) (lf 1990891)) (lf 3211591) (lf 8043708257722201391158)))) (node (node (node (node (lf 40134926016521) (lf 9298086856935755857978) (lf 40134926016521) (lf 40134926016521)) (node (lf 8389107757) (lf 801717702841450508) (lf 8389107757) (lf 8389107757)) (node (lf 16846282987) (lf 1108019656671527020) (lf 16846282987) (lf 16846282987)) (lf 3318163)) (node (node (lf 12282224793) (lf 909815644810723340) (lf 12282224793) (lf 12282224793)) (node (lf 1663051) (lf 134148203528206) (lf 1663051) (lf 1663051)) (lf 136905641074869) (lf 6862900443329807499280)) (node (node (lf 2751766533) (lf 141299189956646) (lf 2751766533) (lf 2751766533)) (node (lf 16443416787) (lf 1098962979259252762) (lf 16443416787) (lf 16443416787)) (lf 114852675792889672658288700) (lf 6863008536317934354460)) (node (node (lf 133053122248883) (lf 1157560360137310318) (lf 133053122248883) (lf 133053122248883)) (node (lf 16980353243) (lf 1108019656671526950) (lf 16980353243) (lf 16980353243)) (lf 3522841) (lf 9371765736944066543656))) (node (node (node (lf 81000833945388945089052676) (lf 9150548944137946316878) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8523341879) (lf 7748371178268217606156) (lf 8523341879) (lf 8523341879)) (lf 1648386740299874350) (lf 3482023)) (node (node (lf 17044376608779) (lf 111061479538702) (lf 17044376608779) (lf 17044376608779)) (node (lf 14832738507) (lf 1107996566926999566) (lf 14832738507) (lf 14832738507)) (lf 140204444672215) (lf 9371729694952907980816)) (node (node (lf 12416524453) (lf 1157536166854606898) (lf 12416524453) (lf 12416524453)) (node (lf 1108007568621101266) (lf 8781451909986754379812) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 9445881521099734106334) (lf 8855419025868775440412)) (node (node (lf 1499191) (lf 130849265795080) (lf 1499191) (lf 1499191)) (node (lf 17114587355) (lf 9076743938051301589042) (lf 17114587355) (lf 17114587355)) (lf 3260711) (lf 9297996778346138517550))) (node (node (node (lf 43433863536651) (lf 9372026971011221946454) (lf 43433863536651) (lf 43433863536651)) (node (lf 466993) (lf 7748542315054057996300) (lf 466993) (lf 466993)) (lf 9372022478413690945710) (lf 3195259)) (node (node (lf 1286173) (lf 141297579245594) (lf 1286173) (lf 1286173)) (node (lf 5436465169) (lf 7453223280784909303834) (lf 5436465169) (lf 5436465169)) (lf 13872528070710259515480) (lf 6198817661073102192664)) (node (node (lf 1433647) (lf 141303216980038) (lf 1433647) (lf 1433647)) (node (lf 67626206978075) (lf 9224281854147646013476) (lf 67626206978075) (lf 67626206978075)) (lf 3227907) (lf 9297942726354516951070)) (node (node (lf 8120639541) (lf 1125990074983677960) (lf 8120639541) (lf 8120639541)) (node (lf 1826977) (lf 1108000964973576262) (lf 1826977) (lf 1826977)) (lf 3359031) (lf 9371765743541136310324))) (node (node (node (lf 936845490254913676) (lf 17247551496) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 2105505) (lf 84667093172238) (lf 2105505) (lf 2105505)) (lf 9224480056519836713138) (lf 3539327)) (node (node (lf 14966579355) (lf 1125988427864424474) (lf 14966579355) (lf 14966579355)) (node (lf 50033618231379) (lf 801725403315453978) (lf 50033618231379) (lf 50033618231379)) (lf 139105067163835) (lf 7379409283991684235292)) (node (node (lf 11879686313) (lf 115459526328402) (lf 11879686313) (lf 11879686313)) (node (lf 9224371956933029675210) (lf 945853783786012710) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178765) (lf 9371783745845017919518)) (node (node (lf 12685107355) (lf 111057922768904) (lf 12685107355) (lf 12685107355)) (node (lf 958501) (lf 1107996566927278154) (lf 958501) (lf 958501)) (lf 3342663) (lf 9371873831031705026614))))) (node (node (node (node (node (lf 141838208024580) (lf 9150566945342316298294) (lf 141838208024580) (lf 141838208024580)) (node (lf 12550824091) (lf 1108000964973576200) (lf 12550824091) (lf 12550824091)) (node (lf 16711999689) (lf 9224471026222716846154) (lf 16711999689) (lf 16711999689)) (lf 3244363)) (node (node (lf 5570453523) (lf 141303619682312) (lf 5570453523) (lf 5570453523)) (node (lf 1736904) (lf 90164651393038) (lf 1736904) (lf 1736904)) (lf 8121131093) (lf 7600743184681767469072)) (node (node (lf 270367) (lf 141298250596388) (lf 270367) (lf 270367)) (node (lf 120410953392339) (lf 945840589646643226) (lf 120410953392339) (lf 120410953392339)) (lf 9372081034555501002938) (lf 8043492070646436053020)) (node (node (lf 1466419) (lf 1157559258746617938) (lf 1466419) (lf 1466419)) (node (lf 9224371956382669815962) (lf 134148203790374) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244303) (lf 8855364983772758523934))) (node (node (node (lf 9740205152083657170948) (lf 9371909862027747311674) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12685058221) (lf 1107962482066046988) (lf 12685058221) (lf 12685058221)) (lf 1925323) (lf 3490145)) (node (node (lf 1499295) (lf 1107974028415385612) (lf 1499295) (lf 1499295)) (node (lf 1486237360156401674) (lf 1071954575231434766) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 1135043461982617780) (lf 9297870661063897497616)) (node (node (lf 12081004709) (lf 17247862822) (lf 12081004709) (lf 12081004709)) (node (lf 16443482325) (lf 909817289648685092) (lf 16443482325) (lf 16443482325)) (lf 1153060609204125884) (lf 7822257242551085383708)) (node (node (lf 11363716799950966136868) (lf 1157562559697469558) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6376087639) (lf 1071954575231598642) (lf 6376087639) (lf 6376087639)) (lf 3440925) (lf 8043618180232095678508))) (node (node (node (lf 94568470151309) (lf 9298140911126400680014) (lf 94568470151309) (lf 94568470151309)) (node (lf 12819325103) (lf 9224110704167666089996) (lf 12819325103) (lf 12819325103)) (lf 140203907735727) (lf 3277175)) (node (node (lf 50029859659795) (lf 17247862798) (lf 50029859659795) (lf 50029859659795)) (node (lf 44535523106831) (lf 130849266565134) (lf 44535523106831) (lf 44535523106831)) (lf 140204310323415) (lf 7896134284241535614992)) (node (node (lf 15704899756) (lf 1071954578654478386) (lf 15704899756) (lf 15704899756)) (node (lf 5973385241) (lf 945846087204782116) (lf 5973385241) (lf 5973385241)) (lf 1056895) (lf 6862945487022662680606)) (node (node (lf 65425170161703) (lf 84669643309064) (lf 65425170161703) (lf 65425170161703)) (node (lf 17114587295) (lf 9076897060438632464434) (lf 17114587295) (lf 17114587295)) (lf 3457321) (lf 9298086850338686091310))) (node (node (node (lf 9961593105864873598986) (lf 9372081032898448162936) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1564833) (lf 9076743917160580661260) (lf 1564833) (lf 1564833)) (lf 1153054011731607728) (lf 3342715)) (node (node (lf 10537361549) (lf 909815645750247450) (lf 10537361549) (lf 10537361549)) (node (lf 5436416017) (lf 9076536759274302636058) (lf 5436416017) (lf 5436416017)) (lf 16712130805) (lf 7600842268271616311320)) (node (node (lf 16040468655) (lf 141304022384710) (lf 16040468655) (lf 16040468655)) (node (lf 67626072694811) (lf 9224317882944665042980) (lf 67626072694811) (lf 67626072694811)) (lf 3318163) (lf 9150404802561591132190)) (node (node (lf 12416639145) (lf 135247849373704) (lf 12416639145) (lf 12416639145)) (node (lf 2105561) (lf 137447141638214) (lf 2105561) (lf 2105561)) (lf 3408193) (lf 9372026952319524274228)))) (node (node (node (node (lf 13745036271621) (lf 9372026953419035902006) (lf 13745036271621) (lf 13745036271621)) (node (lf 9224227824150620029082) (lf 137447141638152) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16174882985) (lf 1126015363751706706) (lf 16174882985) (lf 16174882985)) (lf 3391821)) (node (node (lf 14295670941) (lf 88520081391628) (lf 14295670941) (lf 14295670941)) (node (lf 179225630408775) (lf 1071946878649925646) (lf 179225630408775) (lf 179225630408775)) (lf 8389566517) (lf 6862891436130552741904)) (node (node (lf 1319071) (lf 1071946882073083940) (lf 1319071) (lf 1319071)) (node (lf 133055269994707) (lf 1125984577425817626) (lf 133055269994707) (lf 133055269994707)) (lf 2072701) (lf 9371657643955939688476)) (node (node (lf 1378131176279400466) (lf 134151224066156) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 6241869853) (lf 1098993765584617510) (lf 6241869853) (lf 6241869853)) (lf 3457297) (lf 8043744273325080887326))) (node (node (node (lf 1812062219) (lf 9371927876426256826426) (lf 1812062219) (lf 1812062219)) (node (lf 16980091053) (lf 693631313126834188) (lf 16980091053) (lf 16980091053)) (lf 1957999) (lf 3244399)) (node (node (lf 1253401) (lf 90170758299662) (lf 1253401) (lf 1253401)) (node (lf 128657491853515) (lf 7248330766) (lf 128657491853515) (lf 128657491853515)) (lf 66528440148023) (lf 9150341744470226436112)) (node (node (lf 161631833489447) (lf 135250735710246) (lf 161631833489447) (lf 161631833489447)) (node (lf 48934106587207) (lf 1098968476816818212) (lf 48934106587207) (lf 48934106587207)) (lf 115457138711704186634747966) (lf 9150422815860589019164)) (node (node (lf 134702322573477) (lf 76973061799944) (lf 134702322573477) (lf 134702322573477)) (node (lf 8523604055) (lf 909824988512075826) (lf 8523604055) (lf 8523604055)) (lf 3440927) (lf 7600869301964008489006))) (node (node (node (lf 112161730035853) (lf 9298276019115222040654) (lf 112161730035853) (lf 112161730035853)) (node (lf 17114325175) (lf 1098955282677284876) (lf 17114325175) (lf 17114325175)) (lf 140203773452463) (lf 3408249)) (node (node (lf 85232590957989897410068490) (lf 141303619682318) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 61028197523471) (lf 1099009158747635726) (lf 61028197523471) (lf 61028197523471)) (lf 9372063017957968232630) (lf 8043744265628499492880)) (node (node (lf 59926403915789) (lf 1107983375673507890) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564384981) (lf 1107975676206039076) (lf 14564384981) (lf 14564384981)) (lf 2105599) (lf 8043555122140730982430)) (node (node (lf 16577388723) (lf 801730896981164040) (lf 16577388723) (lf 16577388723)) (node (lf 1056857) (lf 1071967769371164742) (lf 1056857) (lf 1056857)) (lf 3195187) (lf 9371909855430677545006))) (node (node (node (lf 26939175854089) (lf 141296639508488) (lf 26939175854089) (lf 26939175854089)) (node (lf 1548449) (lf 1125976880844734476) (lf 1548449) (lf 1548449)) (lf 16443662515) (lf 3506557)) (node (node (lf 34636696870927) (lf 88521021685786) (lf 34636696870927) (lf 34636696870927)) (node (lf 16174948559) (lf 909811792090546202) (lf 16174948559) (lf 16174948559)) (lf 69827377979451) (lf 9372026936926361485336)) (node (node (lf 3288702993) (lf 141300801044554) (lf 3288702993) (lf 3288702993)) (node (lf 138003676356811) (lf 9003083054849314373668) (lf 138003676356811) (lf 138003676356811)) (lf 3449251) (lf 7600896314765679738910)) (node (node (lf 16711622837) (lf 111055641034760) (lf 16711622837) (lf 16711622837)) (node (lf 9445732885817342951584) (lf 945866979670638666) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3522881) (lf 9371864823832450269238)))) (node (node (node (node (lf 40134925950981) (lf 8043681238323460374586) (lf 40134925950981) (lf 40134925950981)) (node (lf 4094074909) (lf 1126034055449444360) (lf 4094074909) (lf 4094074909)) (node (lf 131956832010408) (lf 9224471030620763357266) (lf 131956832010408) (lf 131956832010408)) (lf 3293523)) (node (node (lf 14228553884) (lf 801729253753634828) (lf 14228553884) (lf 14228553884)) (node (lf 1477229061658451976) (lf 111055640772622) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 139104664576181) (lf 6420178585559972954128)) (node (node (lf 1351717) (lf 1125990077601628196) (lf 1351717) (lf 1351717)) (node (lf 1531287651155116117) (lf 9076707896060143026202) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 68727732019293) (lf 6715398554930970476572)) (node (node (lf 133602945179827) (lf 141304022384748) (lf 133602945179827) (lf 133602945179827)) (node (lf 8389369885) (lf 135247849947174) (lf 8389369885) (lf 8389369885)) (lf 3424537) (lf 9371927861033094037534))) (node (node (node (lf 24740957921293) (lf 9372081008709192351820) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228341791) (lf 738667307253137420) (lf 4228341791) (lf 4228341791)) (lf 69826438094895) (lf 3408241)) (node (node (lf 1515673) (lf 141299189956622) (lf 1515673) (lf 1515673)) (node (lf 12249052440094493458444) (lf 945866977925742606) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 140204444672243) (lf 8855220860888101011472)) (node (node (lf 22542605918217) (lf 97867339972658) (lf 22542605918217) (lf 22542605918217)) (node (lf 14967038163) (lf 7453286336677250744356) (lf 14967038163) (lf 14967038163)) (lf 140204578693311) (lf 9371864809538799108124)) (node (node (lf 16443220149) (lf 4697735176) (lf 16443220149) (lf 16443220149)) (node (lf 8523603999) (lf 945853785531105330) (lf 8523603999) (lf 8523603999)) (lf 3162407) (lf 9371765740242601426990))) (node (node (node (lf 43432789811215) (lf 9298140915524447191126) (lf 43432789811215) (lf 43432789811215)) (node (lf 9371806279240076607646) (lf 9076599801972504543244) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 9372026984762366017710) (lf 3506553)) (node (node (lf 981886983952629915) (lf 141304022384654) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 130855844045002) (lf 738675003834531866) (lf 130855844045002) (lf 130855844045002)) (lf 2039929) (lf 6198808653873847435288)) (node (node (lf 11611185293) (lf 141300800766022) (lf 11611185293) (lf 11611185293)) (node (lf 14564270233) (lf 8781559996377811468324) (lf 14564270233) (lf 14564270233)) (lf 3162371) (lf 8043564129339985739806)) (node (node (lf 8120639543) (lf 1071946878649925640) (lf 8120639543) (lf 8120639543)) (node (lf 1827033) (lf 115455969345606) (lf 1827033) (lf 1827033)) (lf 3326259) (lf 9298276001523035996206))) (node (node (node (lf 82209907429036952849072136) (lf 17247289352) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 2105529) (lf 738675003700232206) (lf 2105529) (lf 2105529)) (lf 16846315731) (lf 3441023)) (node (node (lf 10551960982613844549658) (lf 1098966830100152346) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 14027432081) (lf 1107970178647638042) (lf 14027432081) (lf 14027432081)) (lf 1702429936633724986) (lf 6641539521041959993372)) (node (node (lf 7583703057) (lf 1107996569813041226) (lf 7583703057) (lf 7583703057)) (node (lf 120410684874907) (lf 9224471005331995918372) (lf 120410684874907) (lf 120410684874907)) (lf 3178761) (lf 8855274911780210950174)) (node (node (lf 67623924949019) (lf 135247849635848) (lf 67623924949019) (lf 67623924949019)) (node (lf 16242262246) (lf 9224317903835385970762) (lf 16242262246) (lf 16242262246)) (lf 3227975) (lf 8855364996966898057270)))) (node (node (node (node (lf 40134926082057) (lf 9371873833230728282170) (lf 40134926082057) (lf 40134926082057)) (node (lf 8389107741) (lf 76970511679500) (lf 8389107741) (lf 8389107741)) (node (lf 16040943819) (lf 1126034055449444460) (lf 16040943819) (lf 16040943819)) (lf 3375457)) (node (node (lf 14429708441) (lf 945844441829752844) (lf 14429708441) (lf 14429708441)) (node (lf 50033081278475) (lf 97861232902158) (lf 50033081278475) (lf 50033081278475)) (lf 1135043461982863572) (lf 7600770206279531741200)) (node (node (lf 10773132750418941878276) (lf 17247551526) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1745107) (lf 1107970178648211482) (lf 1745107) (lf 1745107)) (lf 114852675792889672121417788) (lf 9371765730346996776988)) (node (node (lf 133053390684339) (lf 1157562559160598638) (lf 133053390684339) (lf 133053390684339)) (node (lf 14832804045) (lf 1126034055449444390) (lf 14832804045) (lf 14832804045)) (lf 3195163) (lf 8043618178033072422952))) (node (node (node (lf 81000834017446539126980612) (lf 9298122896727891165262) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243487) (lf 738667311950757900) (lf 4228243487) (lf 4228243487)) (lf 140203907735787) (lf 3506545)) (node (node (lf 32437673631771) (lf 141300800765966) (lf 32437673631771) (lf 32437673631771)) (node (lf 13758980237) (lf 115455969345550) (lf 13758980237) (lf 13758980237)) (lf 140204444672183) (lf 9150404794865009737744)) (node (node (lf 101166882300068) (lf 945853789087875122) (lf 101166882300068) (lf 101166882300068)) (node (lf 5973401673) (lf 9002812838871671652388) (lf 5973401673) (lf 5973401673)) (lf 9445881521099733975230) (lf 9150566931048665137180)) (node (node (lf 31339772796967) (lf 134148203331592) (lf 31339772796967) (lf 31339772796967)) (node (lf 14967070879) (lf 1071954575231909938) (lf 14967070879) (lf 14967070879)) (lf 3309863) (lf 9371783754641110941742))) (node (node (node (lf 43433863667727) (lf 9372026973210245202010) (lf 43433863667727) (lf 43433863667727)) (node (lf 96718788214909369626001440) (lf 909804097791148044) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1974385) (lf 3219847)) (node (node (lf 33537051025421) (lf 801729254693158938) (lf 33537051025421) (lf 33537051025421)) (node (lf 5436448841) (lf 7748371185964799000602) (lf 5436448841) (lf 5436448841)) (lf 13872528070710259515448) (lf 6862900447727854010392)) (node (node (lf 26941189316623) (lf 134151224066118) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232909905947) (lf 945846088949710884) (lf 52232909905947) (lf 52232909905947)) (lf 3252619) (lf 9371729702649489375262)) (node (node (lf 3825541145) (lf 97859890626568) (lf 3825541145) (lf 3825541145)) (node (lf 1810641) (lf 1126015363751493702) (lf 1810641) (lf 1810641)) (lf 3522871) (lf 8043618184630142189620))) (node (node (node (lf 114361021759633) (lf 111061479538696) (lf 114361021759633) (lf 114361021759633)) (node (lf 9445588753034933305504) (lf 84669643309070) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 2007157) (lf 5756068777307456864272)) (node (node (lf 122608365592731) (lf 1157562553523453978) (lf 122608365592731) (lf 122608365592731)) (node (lf 1522266157846528083) (lf 9002812833374113513498) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 140204578660539) (lf 7526983236581629083676)) (node (node (lf 11879686289) (lf 141301337915474) (lf 11879686289) (lf 11879686289)) (node (lf 8191345281055680184474) (lf 97863783039014) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3195149) (lf 8043681222930297585694)) (node (node (lf 16845873339) (lf 1098989367538040840) (lf 16845873339) (lf 16845873339)) (node (lf 1958119) (lf 1126010965705195594) (lf 1958119) (lf 1958119)) (lf 3424585) (lf 9371900852629469298742))))))
set_option maxRecDepth 524288 in
private def p21250 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17da650cc290c09327e21383f6993b10841fb4c87843e321a64dc421191d326603385bb192f19142c34c9582ba3232649c427056132460d6819c991f100c1fb455b8bea156c30282a4991b109464645e18cea1782646c2090295322e20e83f699130ffc29a84d48abf161c2af85bb0259321e2a4839704be03942f38c858cd61692641c54d08c2097c31d863d0bd5158e18f8310819f000c00080cf0b46158c30482a89903184c330c6450cc131fe0ab804698fb11d41fb4c7b857e012263cc1b9024d212e2aa85510a9e214c219884a98df0d9c3db4c5987d609f413d804300f9174e2398c58831715442a7818b083a174c635c47918cf0824282480b90160a3a62ac61d0bf5159e00385658ace15924b7cc39051d15ae2b585c091c3170414986438ad617f22e9c18b083a15542a985510a9e174c23884030a06141462c8455099613341ac81f1058a0cb40de86430642064c62f85cf12b2156c2fa82928c8723844a086431271161632f85848ffb315409845d3831610742aa854f0ffa25bc0c5841d0aaa15442a782c50ba6142428181f107e611dc22b832102ba30ac4b18c65838a12242e7855b0b7204c261ac8cf07f2231a615c5550aa6104c20a829502660a3c096880b8bf618742df45d3858a25bc134827703a2062c2aa855306b2202c1ba82ab0642174c6158989186a156c2fa828f052a318e1ff8412986b18441818315051130ae20e85550aa615442a781c5186a156c2e7819303e214141f9845702ba04c42df85670bf630ac1474c358aaa154c2dc85f5025e0a3c09982950835174e190818b083a15542a9895912c607142e984890b9e156c1ff84150b72315a2e9c5510a9e07c4282846b029625840ae85d30262158c2de480b831610741f083db10160dfa617c28f0bea156c30282a892df062c20e8c67122711ac40348f1860a20363038292901711dc403c3ff07ed1ff61ff84548f6f0ccc321c293184a181e2fa865f0c21121e3228606831715442a7842503161424281846b08e211dc23c8c2f090e021c04288e0890f07c424386170ace175432183f9132612244a24643929a2684244c1c50325121e2438489129a07144d0448992260714631448783e21224134827703a231943db83010c86121c489464398d62642243c1930b9e156c321848709651ede13883e104fa1edc15782bf01d6201c3fe8c3511f1201e2a9854f100e12ac40547fd8aaa154c13d82690ffa12ac406843302d61ed23fec54f07b609f4134871f0182040c3b447b78aaa15442a78c6f18d212ac405880f0ffa205421a87b702821e94216896f06ca23c2637c3eb07b60b4a244c26904ee074447a8949130626644ce8083038a064c2e785d50ab6159c321861709120ccc4ae4489930626742a883e707b612cc1808483067a200a0c5c425031612241fb846b08f2319a636c2bf0511122621285510a9e0fcc282820903161224633c94d12270fe44a244898aa20fcc2a9832b093d062e4898359084a15442a7832118ce0fcc28281f1091231bc63b898703160714200898883170fcc2a885530942068c24f81870316173c2ad85b90bea100463647f7886e10cc3fb4c6d84ee09a40e88c6c98ef0fcc2a9855118ee0c141818315093e10044d0833312c131de1f985530aa2185c2b385d5032606440e281a3094210044d04c6f8aa615444c18999093e128418a81a310c112260f8832106b231bc2448401133a257463ac1c50666317a433c485090621860c88c5d0605213e30e861689130f841ed837f064207c46378359091217542b3861706060c542aa85530aa2153c243848d10c2219c218884f18e70aac144448984d207c419085550aa615442a7827b0322123c244886110ce10cc0b587d698e318c430a4c6f930610040c3827704d207444c481c50326173c2ad85b90bea31b62aa85530a9e256409781310266106c14a828f086a10dc4074c6792263184235847118ce30ba634c5550aa6153c409880d08621fe2633cc6718d226440c3826904ee0744635c9a10aaa15441f383db067a258419988010852200a634c32118ce061c134827703a20d642aa85530ba6158c2de841518af04cc09745d38aa615442e98615031e315c1814c67838a31964d08c6387f2264a630c42507ed0c86043832098bf0c140c98c5d8c2e18742ea4c5b82c604c2489c42508ee244c1fb4c598aa6153c19c84ca98af122c248881098ab16e42ad85cf0325244e23b837506b231541f0891318ae09c413e80eb063e024c051830e98af055c091831f08120a1a489cc3307f20fec4894c5598aa25ba2d9c65b0b65315662b8c550566313262bc03311e1315615386050ab617d418f830f050e0cb414a829112b515f632d857c9867154c2a88c3298a718c42e94c51854e313e00386070c8a1572626c31f0511312e200899c989312c43ec4c47895e2142622c5530aa206bc2504c438c3a182a620c033055130fe1648c3d855230ee1498c39986e1812619c31d093d26364c689988fa730cc4b047d18aaa153c3e887d308620aa261bc65f0be930d61fc88f098670fe44ad47af8aa615443d787c5090a1f1a618c8490866210a4c6c3f9131930be4c383f912fd30b61488c2b852a104a614c65f0b71309e1648292984b02141824321810623b20c5c3210315308e04389248643021c041832111d9) (ReplayFast.packedGroup 6 0x33040204073806a15442a7855510ca154c431854507d609f413d809b0142028c04587990086133c42e807f0e8a041c0eb823b06820ec425786d1072e087c6438cc300e6222a2ecc5510a9e1554432855310c6120c2428855011a1f9a2e5c6750bb9022e2a8854f0aaa21942a988630116022442a84830a9e154c2aa88630142028c02184cf10ba12bc4d045ab8cae169e314859a8b270e5c1e9458f843e03922c5c4630c3d15c62cb86530c4514862b8858e88c719d42d5445b92b625fc19989928113154c2a8808b0112129a1a2c4a1011e127a15cc5550aa6106a10ec32b0511069e107814a808315542a788330aa220dc2148883008224342a7827b04ee04fc49381370f4101462ba859280830ae4028854f0aa620d42a888370082121424187e110620484047804e8083014401a81170aa6153c41a8551106e069c36280410e6e013c1cb821f02421f840ee8219821232da020c0510a9e154441b8555106601043d4842d18f226420d3c54f0aa220dc2aa8833034e04843d4842d037226420d3c5550a9e20cc1748177021a014401a81170aa620d42a888370a8a1f8410c81dd043a1bb40d385d90bb615b42b7858b0bce169c03a825f068a116c39b43458aa615442a7827d01ce022c08184a70f0203bc47c42e58a8a193c272421d8aa6153c41a834d03ba154441b8219021a045c0d385d90ada165405840518aa6153c41a8551106e1554419821d0fc20b9415c812100a21ea439b842d1322023c24188308573153c2a988350aa220dc24085550aa610542a782e5043a1f8415c81ad12990b962a7821d03721f82028c54f043a1f842a888370aaa20cc1f5827d04f604843d4808100a21b1210ec5530a9e20d42a8883704ee09a40d1848505ca264462284a1128a11a44c9821d124d0b962a78551106e155421488328573061c13b8269080224b44d0821d83a205c60e2804281e315c431d405181ba0534216803700a2228a021c54f0aaa203c15c87ed05ca154c4098551102a010c3d2842d0a8a05c423186390ade165c07886e903c6042c1a480b08087153c1a2855310260ae42a8881507d609f413d8271043a12143ee80430a42056c047807f009114862aa85530242106a021c54f0aa6204c07886e903c6042c15c87ed0692155440785210b96010c360817719ee16342b785970165172e290854f0aa6204c2a88815043a12143ee80f10dd2078c2aa880f05721fb41a482e504f609c40ad811702420a5c3ce860302ea04e42ba85ca843b153c2a9881301e21ba40f1821d0aaa203c15c87ed06920b942a888150a8a2644272842b0caa1fbc2b88601052e14862a780f10dd20ae43f6801b18b21b02078c3450a9e154c40982b90fda0d242a888150a8a09ec13887690a42023404587dd0e3e08640ee84e501e2193c0ad856d022e336a290c3450a9e154c40985510a4220523b4c21d068a153c2aa880f0aa6204c2a888150f4a10b44c88521890a02343ee421d868a153c2aa880f0aa60ae43f682e50aa220542a2847f08260fcc25087690f4a05c4216821d08c618dc2b686690a420e5c047871e8ed3154c2a885550572104c1f984a108360e5613b8cde81e300d42a78555101e154c40982b90fda0d242a888150a8a33c4078842b0d82010c3f7434585720a1a170c3f308250ae61a282890a9e155440783450fde0b842a8881508560e542a988130a8a1944360817708c618dc2b6860f057200e438f808f06561f7424289908ca30fac13e827b00fd0d161a2865113220a042a785530aa20f9c1ed849f08d211b44c9897f12b60cf419988048ca3153c2a988130aa2205424182810ffd03c62a8854f102a087c1cb8555101e0ba40bb810d0aa6204c2a2827d09ca193c328856d0ade16942c6862301c601d41e980b901e2040c3b443458a9e154440a8cfb0aa6204c2a282810ffe120c1a28391062f1394327856d0c360c5a67dc54f0aaa203c2a88815085a1e942a9881304ee07840ee879d19be1f7267bc03500861b040868cf699f30d142724cf785d201e267ac36912d533ce0bb82e908c533c610f839709ca1484327866b8cd619a2619c46d186533be20483f68b3b15d42ce445b872e039222cc45b07e21162676c27104d2062c1074ce388ee338a675c47904160682674c0310549339e4b382c9133d31162378c4498bf021c62f4ce5860a185600386150c62158232dc40308a916de01285b70aef196c2bb4ce38aa2153c28183790315190e2e08643052133862a783c507dd337e0be8121027d330e66180e4999b0f6c2a78ccc820709a41ed8102998f0f4c663862299bb0f4c29886730c3d336e2ec81a699b30ffc2108c7c99af11ac1fb4cd58bea0a42667c2ed0776334c66783ef05560d4c1444cd387320e6c1444cd18bce097a667c2ed05a932f665e825e999b0b5416c841f08ad133e26783f309a5332e23a819e999315d43154cc789c633162b7865099870f4c2d2866b0c41330615f82d4997f04441d1804501d5189e2b9862707a532f62f286738cea19ca65dcb6706ca2d722d0c6450b4132e61a283169233245c48c827e996f03940d385a70ca6176a65ac47107ed32ce2358c6086af0d5c1434cb18242089c0dd4caf8742149a656c3f916fd32ae5bb83f916d932a65ac83f916a9329e0d68090994b121c30946658c3a1992651c067192e)) (q (ReplayFast.packedGroup 6 0xd8c47446438c86235a2f3c5e70bb6154402185e709de20223a1c3f307e215442a787430a0a08340c588b28f4315442a7883f108213b441c479d901604c2300c5510a9e18042ed882709da2092387c70f052518be322862e8e67153c39989288f33260c63788f48e8b15542a7899d12f2262416483630e891c7e1ed83e107020fcc2a98551134e262c47f8333010a1e1c64982c5052617d432f861106020c5438f47878f0e339c4bd4797989e0aa23c3c9a7131623fc4bd878186ca1eda3bec1ad027d1c7e24f871e8ed300cc3aac36905511d0e20087428e8b30c43e146018aa2153c30088228e87235c46983ff119614ac04580410852231a2b2c0070aca16fa39bc26904ee07442a8899f125226744a48983038a0ccc021880309de13b462f4733924a2374295833306ce216238fc9a307f2265a0b8c26904ee07444ae896712c6247c0b889388e1f17dc377c52b0ddb1914317843c8dd3071404181f70ff915c62aa854f0ae21f02369c15d0ff91b463f984ad10791b162aa855310b612b440046c189ee320418246b78c3a185c182466987e60ddc189464384d209dc0e888cb1166234c45b81718a5605c231ec86718ed18ee1498639800e17d432f85588c5b197c66a46298a5610f2257c5530a9e12ba2b8c841086620ea257c571095e12b425587b2895f153c2a98571008612bc3e7461b8cbe18b2307c8e10261180e4d08c331311180642b84ef10b117a619682928bcf154402187e909da1faa2edc4f309e2022a2ecc5b1109213bc42345b18aa2153c40d881f09da20722d6c4310d6e015c3ac45ab8f4e13bc3d54435886e10d402045a991ea0da44cf45a580ae01643ab45958aaa153c3c5878708661d522c9c5530a9e022c24088508b2306b404b458b86d214ac4244575810a0c0a05ac10903be02d224ac49507ed15c63da8c490f9908c611885248adf0bcc1cd83ee8adb153423041ef8aa207bc24d84e88a3f087c28f445987aa0f64161439186a20f0417683ee86830f4c2c580f8862f04242a4859285cb078c1a683d30ae202c2171c5530aaa105215bc643025d038623980e081c7078409c408b8aaa15442a783eb07b61944369808b058a0b5407183ff199a03960ae86510aaa154c13d8277082a04fc07282b7057230ac43b806911290ae643e806911350ade0ab82bf0095039645d8c2b1165022e2a785510ca21b4c2aa827b04d2214c07282b702d60ffc04542b78aa2153c42985550fb6116402c88ca83af18a42c840e58aa2153c020827b04d210bc21a816b0fb5038e1f583db05b103862a9854f0802132a04fc427013b11a4044c40107ed020608581e3069a02c42d584e480fb18a42d4407388d20fda036c06d0e861ccc065870e80db01b43be80c1105d01c62ba85b080db031405f8796808301b4039804100e22292020c5510aa6010419584a6808315542a780410e8a023c42a83910aa6218c04486ef03c60d340368545062d01c62a7855507d609ec13e807301021b44036888700d2233a036c54f0aaa01043a2855110ca154c4318483090a176a035c195041d0106035856d0b4a01c42a7855500e609c413d804102b61eb41f5827d006e01b2020c06b0ada16942a8854f0aaa21941cb810900e6154c43183eb04fa09ec04086d1013a12143f3858f006e1eb409082b90a9e1554035856d00fa010442a409d8aaa153c035856d00fa215433485a50aa2219410f83970a8a1474275854f0aaa1544432821f072e04241f083db01c202e4195831f0702261c1b3885e80fb153c2aa861b0aa221941cb855310c6120c65c40718a9e15542a88865043e01be1cb806e8083153c2aa83eb04f609f403980810da201ac2b6860f0b4a1544432821f072e04241f083db0502010401c82e301c6225415b80b903160a7445583830add01be08480e480d7153c2aa81090aa6218c2ca806b0dde0d340f180b080d701cc2a7855507d609f413d806b00db0204368406b8a9e154c2aa886300d621741a086210b5a15444328397021201cc2a2806f04b2075c021809d0f320ec41e980f900e201b4437406f8c9e153c2aa855310c601ac42e83410a8a176427084af0142010a035c54f0aaa01ac3f3864f0aa6218c2a280a50086075c2ec808d19f22152035c5e70b5a16542a8854f0aaa219410f810900e6154c431854507d609f413d81dd0bd21bbc17283c90682217404f80a50f32010c11d825f00fa1b4403785550a9e096c03580f9013e1e62037c54f0aaa154c43182e5068221741e485950bd21bbc0ee85e70b5a1544432821f021201cc2a2809f014a1e64021823b04be03e4037886e85cb153c2aa855310c607742a88865090a0b922f4c1dd02120d3405845c78c7a171a1c8c5510a9e1554432839707221d1404788548b2f194c2cb45dd8bd2097a2b9c5550aa6318a045c42108a901ce2a785530aaa218c03986ef03c60d342a888650a8a022c1cb83910e8a215404787e7090a15cc272459b821602d403c858d8b2e194c2c645738216195c2b9859b0161176e42a808f0fcd15be1b4885e8117153c2a9855510c601cc37781e3069a042c01a855110ca15141f583db04fa02c42ca85970ada15bc2d2860f0c46163c3a280e702061e6404583d3075a0ed442f884d05aa0aac14e82b70081022e2a7855507d609ec13e807f0da20f6c16e82e3109a) (q (ReplayFast.packedGroup 6 0xecc2d68349062e1184078862482bf1d6c02b86b88103017c1ff826904f605ac1ed83eb05b218f417d85530aa21f143e3808108021204301408180be1eb41ff826904f605ac040405f84fa1d0c1f883ff04d209ec0b5814b040e040c0a383db07d60b642aa85530aa2153c13884df0f521f7402c805f086a0ab40b0815f10d6257462c8cbf058e1a9c34586a30d521a9410f818d095a1a6c0ca8c8303ba1a6226fc74307fe137c20085159262058c4ce44df84fa1d0c1f883ff04d209ec0b5814b040e040c0a387ad07b60fac16c863d0aa6153c1f082710a2a0e0c1568c59197e137c0ca855d0b2a12ac3c183070ecd16563c580550d9915763c480550d95145631e83f3062602ac26fc3f107fe09a413d816b028e05d41f9827719be0672052c5530a9e02946238042814b12ac25887f881030f6c1f582d90aa61f142a281c10b2a1f6c26f87c1032a02943d780810dcd137e2a8854f0f921f1c3dc87db09de24d43078966895f1574003417584f609a43d5817483c31abc307417582ea1454257817507e2052c31e87430aaa154c2a8854f07d60f6c67181e119da0ffc16c81c70f521f243e384010836258c4d38979052a13b40188c2e83c31d0c25781750aaa154c2a8854f0a8a0fac1ed818707fe0b64200841b031a258c14a82cf0f921f143e3879b0f3a08f40f081c90bbe17c4240865909bd12be0ba84af0a2b100449844af82ea1d0c0b1818d87fe312a0bac18d09521d0c2a783eb07b609dc134817507fe0b6449487dd0f92070429581d10f5a24d20bac18d09520fc40a5863d0e860fac1ed827704d205d40e88ced07fe0b640e087a9038f0ddc15841758c7a0fc4671818d02960fcc2aa85530aa20fac1f083db040e0ffc20d82d9052a05d40ca84a10f6a0e0c15680ab0c7a0fcc140830e82eb0f6c1f5874305b218f41f88ce307e6154c2a8854f095e05d40e087a9059e0ac44b383070a56127c04587d90f96120c4b041c18b2a1ec20bac4af065a0f6c1f5874305b218f41f88ce307e6154c2a8854f10d625744cf82910bea17ec32f861d0c0a16fc2d48131025a0ac40e381c1060e127c4cc8595058e05d4256808b09061f2a0bac5550aa615443ea87d702ea14522cac5530a9e1f2425687c4831b0fc40a5863d0e8615542a983eb07b60ffc20d82d9052a16540c6891f12521f7414785f50cbe1814334820d126a14ac2c98c33125919a63a183f307e215442a7827104d2083c46e85030d7e00bc1ac82a912410636254826904ee07442a9855508360a541ff81f10c7a1d0c1f983f10aa2338c0b18ced02e225240e28669065a0a442fa865f0b9e06340d184a1024a26640d289108cd3010c31e83db07d61d0c16c85530cd21ea43f986af89561fe22cac3db07d61d0c1ff82d907e2052c2a7827d04f61eb410381030d5e24a43ee89350b2a14ac02a807f0d991abe13e874307e2052c10381030c7a1eb42a9855508360a541ed83eb07fe0b640a383f30aa209c40b1886b12ba267c3a5832d052217d432f86050b520ab41588c59197e0c1c24f89990d5e06543b3c0a501311abe0af816102c615542a985510d5e136c3b3805900be0b1c35386a30a2b145464147678aa2153c3b387fb09061fc23b3c129095a1e8a2d4c8f5005e1ea44b985a905511d2e31e87ad07b60fac16c83f307e20f84189830f07060a0415646bf8c7a0fcc1f885510a9e0dd428146478c62191a331c6310cc51abe35781290ece015435f46af8e96015435747db8aa6153c3e484ab0f891ece1bd818a8f071e0c02a86c68da31b44420471f87b60f841c083e7067a15542a9854f02ba1c7c3cc87a5108a210c42484ab0866267238fc5710fb6267a31ec4010e8609a413d83ff02d60f6c1f582d90e3e09dc0e883e7067a0fc42a985510a9e052c0f887b302e21f8439b87cd0f320b3c0b184af0f921f143e38951131213b4043863c8f670fc43a1826904f60ffc0b5814b0e3e08343d98ced0fb91f86134827b02d60f6c1f582d907ce0cf40b88737059e15c23ccc9670f32269a3e6c7cd12611ece38f83f307e215442a78503041a0d64676891f0f6624c238fc4010e3d1f7648f82cf12511ed61ed83eb0e860b641f885510a9e0ac43d487c90f8e1f0c3d784ed13451ea63da87a912b91c7e38f896307e20fac1f083db04f609a43d689a707fe0b640b5814b040e0e0464987448fb715442a783e107b6210441f87a109de0e0410388188f9f127c4cc47cd923e0ccc49247b3924a1edc46e471f87b60fc41f583e104f609a438f87ad07fe0b640b581470296055c103838119260b0c3d98195024a102414247b5859a0b3c4ab47b387e632423d6c3f307e215442a78c668e3f09ec134871f0f570ffc0b547998666262a38fc3e707b60cf43a183f10aaa154c1f583e104f609dc0a58c8d040e0e043cc81bd032a0ffc16c8c930e661c7c14a813f08351cce1ed83eb05b2267c4ae89730f560b2c3d0471f87b60f841c083eb0e860b6464983f30aa2154c250871f123e255c4b08163059a1eba38fc3db07c20e041f3833d0e860b3c38f873302c61e723d5c95d0666260a3ccc3db07c232341f8814b040e0e041f3833d0e8612bc3cc842f02c6247c39989348f330f6c1f08c8d07e2052c10383810e860fac1ff82d9133e257464987990f530b2c4b947a58f4a33d447647a586ce) (ReplayFast.packedGroup 6 0x39413d85a9095a08340b5814a808302ac020808b084e0ae2045c0ab123e259c4ac80e512ba0fac1f083db04f609a4169895706fa0d8c45d816b0f52058c3e14041815603944b3895d12c614ac020808b0852256a055c05f0aa6153c06883f50156039406884270916161c1f383db067a0f841be83eb05a6017c13d826902d615c43e6879918561d140b18333118502ae26580ab0999034623081750966027407283eb07c20f6c13d827704d20b640b582ad0562052c0a38c5906b20e040f880d102c232c426982c7059e30d2163c553058e2494459891d125a021c3d7884b10ce1572163c553058e058c42588cf0902123c3f144d3813a03944c644b381ca134c4cf893511ae161c25944d381ca09a413d816b07c20f6c1be83eb05a611840ba805f0aaa154c2a7827709be052c2c381f1013a051c2098415052a04cc09f81570b5a0b0c1448315051e17d42fd865f0c3a173c30885bf0ac2134c19685b1124a12cc46145b1810e0c022b0c1bd032604bc61144df80be15542a989291292260c4b9808706c6137c19683050c22197c2fa8c2c89bf021c02f85550aa6153c26584cf08d206f420a8999026604bc2df85b90c3a197c30b85cf0606124c0c7448b87c20f6c1be83e7067a122c4ce446187b603941f3833d08c21cdc32187e1059e1f34259c163058d1186072826904f605ac1ed83eb05b20f8423082b10966052a230c0e504d209ec0b583db07d60b641f3833d08c2267c3cc85870ae111861f083db06fa0394134827b02d60fac16c83e7067a11843a2848b8e66122a0f0c93512aa269c0e281e088c30f841ed837d07d6039416983e7067a158426f85c10592118410385b08b8325e4199896a8b630fac07283db05a6017c38f8c2a8b5b15444a0894d127a25141b18511108d05d602f85530a9e05d22cac4250b2916a61f580e507b60b4c02f83e704ee09a44948931124224d41648425015207442c8833d0b2b11dc1fb4591814a154c2a786d084fb017c13e458989ee199430545878f520b2445f430986120fda2b9c2cf11e115861f083db09d60df41f3833d0f9a248416487a08a8b158400344df87c20f6c275837d0a9e1e8430082c9040e25e43d2852b10b112ce103838083c3010c4cf85550aa60fac1ed82d312f61fdc67381e0895b062c3c3448b81ca232a230c5b10bb615442a785d888b725240e2899c886b081c0d080a701b50c86034806481cb10840728435013a0c8221ac4210a9e017c2aa8455058a115c0ae80e5058e0ae604e87d281cb108415c843500be0ae448f854f0aaa10840728455058a154449287cd052617d432f85cf0c22116c48e8087060a0c041ac831508c208342844461924a2474043805f0aa6154449a85db0322068c253847d07ed116e02f842105720fdc2378320886b017c1fb846d0643249c1fc892c857303941f5854f00be1554210845507b6115c16a815d058a09dc134832103a2102416388bb12c6259c49c81c5026216fc2dc861d0cbe162430b85cf086a0ddc2f381f10ffa0014033806501da035407382b8886b071402185530aa2256404384890bb613bc18284ab102110262a8854f041a1ecc284432180be153c2aa842108ae039422a83db02ba0b142a983e70152081c0a4841507ee30ac099846f08f6258c4b3896112b20cf409685bf0b8218742f186170c960c840cd81bd08120fe422d44098aa21804259835905fe122c24187e4864304841fe8906820704cc09640e58a9e017c2aa842108aa0f6c22b815d058a154c2a883e104e209a408180e50ba6027421a891d11ba2494496832105c611c41078935070207dc20444358aa615441f083db031633b41c082c712ce24e4472896112b207dc190840986ce20ac433882c858f017c61540e580be153c2aa842108ae0fac22a83db05aa05741628553058e22cc48f88dd005e104c14a828f0bee19142c3806500be0392163c10300be153c2aa842108ae057422a82c51856062c163434986ce0c0a18bc1bd065a183a171c05f07ed0b1e4b1896712721ba4472410380be1084081827d88f60fda0eecc990261063630e858882eb11d40e784cc82070fac2a7805f0aaa108422a83db05aa0f84054838102060aba0b0c05f05c5040e02f85550aa609f41f0827b04ee09c42b98281057e10540758591027d02a62a8854f18d502061b38c2480bf017c31e874307e20fac1ed827b04d20ffc16c816b029602043d487dd038e33b2040c3f104d209ec1ff816b02960f6c1f582d900be18f41f984010102071c106817102c2040c06880a906250586200874304d209ec0b58175026615442a78515126225e44d387c90f8e04b401884ed02bf170415485e30c19040e134805f04ee10040e880a5052617ec30e85bf04d2017c13b840103a21d0c13d816b038205d409985550aa6153c32885950aba12b43fb812f12510206134805f04ee10040e883f104f60ffc0b5814b07b60fac16c8ced123e24c433480a51875017e1ff83db07d61d0c16c826904f605ac1f8827d04e2051c0a582070206017c04087a9055a316465f815f08020634167896282bf154c3a1826904f605ac0af817507e20f6c1f582d90f520ac431e83f30aaa15442a7840902c2015c35e86bb0b5a12ac35a830709021f3a0b0c55302be15542a8854f0a8a1a5c3af87590eba1d4c37a82e902ee)))) (q (q (ReplayFast.packedGroup 6 0x51a1a8c3510add1ba616682a883ff07fc0a446cd83ce1b32368c42702911b360be822304fd1b2e0f3827e8d8b09140a546bf821e044410380d28d7b04440898ca68d73045408886b9008d1aee45a8029112e1ae60ab890307f6250a35ac1110226024a1a7c34f07820fba357c4030a6a132a354c375055d1a9e23c819e8bc7107448943d1879a0f3c1e884ef0472178a352c33908e60c3a351c22f031511062208276880b09dc0c58405083a1a6e66b8270892f125c11583f7083a062a34cc471191d1a5e0a38247029119e61cd839f0621174e027804902fe01fa020c0410ba515be020856e872301041c846758082333a1f7c04107dd09fe020827e8cd312c421e466586b20b14158465f82c61ff2329c62d0f29194606087308c9f1ef43df84ed0f750e561ca856c8c8b0edc1218cdc8c8711c4630463d8ce612aa31cc6f30e9e03143a64631884a08340a445fb884a17ea316c82d017e1d02315c0e7009d189663883028c47039c04b4621857e0ab230fc2950c2d187628d81608c2f0b2c4b78ce88c17055c0914607838a183a301c08710c116c609985b08c03058c09645ff8cd60c222fdc20d029500fe014803e8beb021c297c0290a5d0f6e103814a872b03c433c425d88a609a2086c10d07b60e54290859700ee097405940eb81d608a404a45f188f206b40cf45ef8c720a3a2f6c295082d17ae16482a48bcf0f1416945e5886a18322e0c0870b81178e230866b19a1177e20884a28bb7107440345d986f2162a2ebc1b90249174e113817904fd16562868505073a16522e6c8a1113e09fa2e2c8ed11d609fa2e0c1c5031d16e61fc88f68303060413b45b1834604922d6c3f917b516a6199829089fb32f425544a5833e13f425245a398a61512281c50d0a0608941384595845609c22c9c1e903c1148e16585228b230c2c1968287052a0a42291c523051d163e18e82888b1711dc18945878552160e65283028b030fe4548457b8a5212d2298c3650a61142630a83008a0f14241fa8506851b0b241464579856615422b8c0e701a515a61ac82a88ac3191c172455d86560a1a2acc3f9165d155e0d2818e8aab0a5418a82868aa70b2c61d82a48aa30a141448295062a0a4430385b08a9f159c2ea818e8a870bdc03f41b5836a049a2a0c1a3024d14fe327866b08c100fe034803e8a7b0d6428a45338a521172298c2a9194a138a297c069001212bc1f3803e8a4f189c33d452583e20b92291c2a50a3f0a5415982848a3b18b416b451581ce0362274c2b50549139622d860c89c70d9461244e185960a4a172c4b5060a14a41ac850c8217042c1724219842e086205ac3470169137e2a4851e821304242c744dd8a961392269c54b09c512ce2a584dc895b151c29844ab8a8e14ca245c5470a5d119e2a584e080f3043403c4075821a01d2058c10b016102ce08580b288c3152428e42db8bc60b6a22dc5e30bad10d62f18582886318742bd44098ca617fa1f5c6310b450f9e322858087c3197c2bc43d38c560f4a1edc62507a50e5631183d2861318841e943078c3e0f4a12fc5ed04bd0b8e2f5825e800f155c00342db8ad2001a16bc559000d03d608380f481ef041c07b4077821a01da07cc10701f108c62a88230858f153467942b983d6337a13ec551195d09ee0f58cb080f7045403d407f822a01fa075c11101d509de2aa846684e3154429342698a9e150a0f0c55309d1071e2a785408383153c29f41a78a9e14f20c5c5510a4905d62a8852282e3194c2e2416184be0f4c66485ee81cb0fec5f740e18bca097a068c25f0be217ba055c31506b20c0a052c2a9194a0c12045c33306c6022c00288f081170ccc1b18c3c80bf021c63a404385b60f6416b40418086010419c80e08087010402f85950082039402f854f07d60f6c13d8269008625744b38963123e05c4295847b07ee109c16988bb02d61ea40b187c88087010407283eb07b609ec13882690086109c04582d902d6071c0d3408b8086109c04540438082039402f85550aa615441f583db04f609dc13482d300860fd42098415052a04cc06881d1015605841ac816b0c861ea4052828f0bf618742df81750b220704295830702c6164c24f892c82eb24c428a812c82c3010c1fa85630081034602f85530aaa010c20a83f501ca0f841ed827b04d205ac0688383040e067c1ca814481a3010c020805f0aa6155420a813308260a541fa83eb01ca0f6c169854f062610d419680d1037a0adc49889351252248446e88b30fba162a068c04307ea09ec02f85530aaa105413b877d0339010e1f580e507b60b4c020805f04f609a40b5808b0c861ea40558043061203941f583db05a609a413b808b03a2190c3d48160814b26744b980a5006230f2021c26904ee07442a8854f008603440b0832d052617d432f860502ea25e428a80310f921f4427687c682eb017c0e0852b02c6164c496846d07ed058602f85911262145461540d188b624a2021c55100861fec27687f4815709a413b81d103c102a633a85cc811709f4020c041084a022c23882e281170f9c1ed833d0082109405480e507d609dc13481d10116257449c8963123e07140c5804308120b4c2c88c69086212ac362408b80821094054826904ee07441f383db067a03941f5808b05b20ac43d98929126222cc167859081170104212826909d6) (q (ReplayFast.packedGroup 6 0x189c22482dd0e71122e2a48111022a1a4c086810f020a0fb425484d30c9a196433980d102de05b40bb87150e361cf40c08447085e122c03641f58a1e13b40fa8507021a044408a8693111a006c00c873508221c4a1aec019111907d628783e907ba09d413381f504d207040f0841d08d6142a0fac10f022612fc25e80ac83931094285410d87ba099c275810d0382071c20181c9096e32720e4c10d07c609bc275818b021e04440e481f501960314278870c83eb13ac1ee8267038212a40e3811502220ec40fa835d01821a3c17482dd0e5a111439241f583ea0b8a264c115021e1a740bb87768763043c088877901821cba1b0c10f022219421aec115021e1a7417482dd0eee11143b742e3821e044408986d901821b7a0fac36106ba07ce0828480839313ac1ee8267021a070425481c707c609bc0c5810f02220b8c0fb81f303ea144c0e4873f017e1e4a0e4c4ed0952045408281110a96078c1a684d30c9a195432c85cb01e2034429084810b5602fc1da83b10d261ce439d81c902da114c26487168b5710bc08a810f0d421d9c0b68791088e1d5a290c42f022a043c28b80bf0d421d9c16e8791088a1e1228bc42f022a0444349876705ba1cf422287388a270f8c13784eb0316043c08884ef0e82144c28b898f09e7108404e44ef817e0e5c3ca44ed821e044408986e1017e1b6a240c54b03c60d3466342e3885e045408781050222044c3ba86c3105a1cac375882b0a920e5c0f1834d09a6195432b80f10ece20a4222881b076a0b74313410d87c609bc275818b022a043c08883ed022601b42a384ef09da1dd4361882d0e561bac1db839705c612040b7817702e605b42d588290f3e193c0c0840d081e1124415881710360d3400d82e700ae0432240c1110e560f8c13784eb031620b41cb821f021e1dd41db824302261bac08a86c30a8e041427980d10cb2148441484811056102c40b82e706960582240c3e304de13ac0c5882d02261bac1a6848109b9148608280d10c8204543b386c289e7043c3ba83b702261bac08a86c30a8e04140ef81e30f3e20ac206882905d210442b688170c7e0d2c31342e387c609bc275818b021e044403684ef09da0fb413c842f04ee20a421984f30c9d01de03b852105c513ce13c842f00bd13be087811109e613bc32944ed821e044427686518ca21dea3aac115022209bc13c804902b516264738891056a23ba2adc03303ee0da43aa852b0b110a36164828705120a54159855b05191ec6129844f02d51ebe0bc815a8f5b07042f182688f57109c1564327805e020c16d432386460c9c1f747a9810e3392298c0330a611e9615782eb05611e861cd82c28f3b03140c8474f859a1e5a366c60d05511b2e10381ad0336067c1fa83db029204940bc824b02aa1b2a33cc2070da118960cf81e50341140e21185028b17091409386cd02490d3e17584770cf211dc2c5834f0621174618c82868b9b107c15842ab8606320427a405d884e0984102874f0e95014e1f18111021e0f742e682fb00a60dfc1be820d01a5014e02e85cd06b2014c16285d1062a0aac0028285052a0a3c31285f88d8304c40c986bb82ba07c40a545d198e6014a02ec05305561e7402e405b8a6a196a029c427022a044402d8c7b00a512e619e80ac80a7014c25c8029005e229c44886bf112e043c08880d303e2224c0028c648973014c0878111111e234401588ad0d7e22d406981f1000a3194458405f84ce05aa029c5cd06b20574029888f11a200ac456814b028e1afc0f8805f0d7510de19988b880bf22c402f805c80b7027420083f706b217341f183dd05f611c41c087a100b6017644c80291171016e02d8893005222c202dc10f0222016c0f880d280b711d43d284710802001425c8053119a235421b81bd032617542e8884f0cc20c0c24684f480a70454087805b00ba014c34f443782ba11c40878113000a2354056832d098623c422e88c9086e1b0225cc4750f4a043c089800509721ff40de80ac8f4b225c01488b489731004002832d09720c143088c3718520a4409687a3852a04cc20c479b930a0fe44be45cd8f461734017802b111d17363d1879b0b9a00a4460837711591e8e3cd87a1822a044463d45cd84ea09bc13c82670b9a0ddc448479b822a04443d088bd00521e6a3d0c02d0062223c08a811118fe22bc1fd88c48f3b045408880488f37227463f890907f625b2250c4e709411e662cb85dc8f17087c230478989ce10623c3c46f03391e0e02a88ae8efb0b2c31d476782ee0ba42b6458d83c60d34059858d00ed03e602a823f01f1119e0f18466869302141a4475f857e0a123aec3bb05b11d6e0ab81488eb31d643ad82cd059e2e823adcbb105962e9a3accaa7153e0b24550417b82ae05ea0f4c1e904fd1a5e200864282f7051c0a4869702f508961d082248ea70ef427f81c08e9f109c3a6c2530492052a362c42704961b123a5c5070a1a11ac1384737884e1ccc09381230292088439b42258d46062c11281488e3f109c1a9c2ad05120abc142835307760e6417683ee86a30ee41a8417b82ae182c38f817b024d161e1b185868bff17fc230417b844205ea3a2c421028d1d0e10680d88e6f109c3688147048e05ee0bd827e8e67049c0f581228e3f055c30581eb024d0f161e281c684bb0f1412e40a586c60292379c14b0446) (ReplayFast.packedGroup 6 0x2c41b0816d00aa0b7446288d50a9214d42f188d103c223341d884d909b6187203bc037021e044c054807701920ec203bc42f022a0444060868f05d205dc2a683ad05c604141a6807702220e3405a8730815300dc060811101521c6408a868f075a0b8c1ee826f07c6099c13480ef09520ec41a680f1071a1cc4138847f08ce193423180f88153003c01b80c107ba044413c8267015209a40e384a901de0ec4078838d0e6213ec3d880b081e300dc17181150222030434782e9075a07ca077c10f0226032625f80e3015902a608a811101821a3c174854d075a0b8c082842f0896113c229872500ae02c405483b101c61ca41a1834081530d3405440b1822209bc1f1838d07121cc4393849504e102a608a81110d1e0ba40bb854d020a01de313863f0ad9003e08a8111006e030434780c701920b8c086810f04b6090c077823f047601b438c871d076612fc39683b105d2163400c800f0ace16fc25b812b088224cc225853509e100de0878111006e1dd4058882900ee090c11f806d07661eea03bc111006e1cac087877507da09e4058882904ee02d4316821f072e10bc08986eb00ee20ac1a681e301520454361810d020a03c403683b7095619ec33e862701a20b740b6881b08921eea078c3ed04f209dc08a86c3021e1dd408283b3088a1eec40d816d076a0b740b040df8a7e137205ac26f07c6062c2f182708163044c01b86eb00ee20ac1a681e30152044439581150d86043c3ba810504de0f8c0bb82e9016a18b40c5827101e202c410b821b01be1f7c3d3859b00320ae43cf40f1821e1dd4088824302ca01b2058c177016102d60bb834d03c6087c05a80f30163097c2d380b0816b0e5c174810a80ef02a401b81130dd6044439581150d86043c3ba810d07d209d4082826f07c607bc03b81df03aa076c3cf87e90fbe103425f882900da0ba41db80b504e20784208862d0952205c1cb834b0c8902d608986eb02221cac0878775020a11fc24e849b104218b41c983470bfd02a601b810f0eea0434088826f07da0f8c13c854d0a8e1524436882900da18b427d827708861a6a03bc03703ea07bc03b81130dd6044439581150d86043c3ba810d020a09bc1f1827904be33442ee81d70b4e03c43358171102e05bc3cf8019016a208405482710c5a102c1cb84df027220a408b82e9085a01e43d3803502b505be01b81f503de01dc0b741f5821e1dd40888243047601b425f87e883df044401b872b021e1dd413783e3042e087c3ef81ef0c5905be08986eb022a1b0c082825f01e2104440b40f18b4e0d2c11b40a988fe1264316839708c101de08a86c302e605dc3cf840d105100de0868115021e041408884ed015202fc10986a1006e0f241e783cd068e0d0c1a5834d0f1a1e3c3bf879300ee038c03680f102de03440b981770e92103c3c8416f821e077c208874881e30fa413a810f0cfa19c425684a903c211fc24c827a81c70fa41ee827504ce12f43d681e080ef043c088823304721d9425f806c806f043c05480bf022a1a8410984ed020a04440788749003205cc0ef81f500da01dc3c8854d05d205bc1198765097e1e4c2cd81df02e60064087811104de09e401a80370c7202cc0ad8599022e171c071416f83be05ba03bc115021e1a8408283ed04f209dc22283b30f0a1d5c16e85a5046a21a403b41f589da077c08a810f017e1a8410981050a8e08e40b740f1821e02a405f81150d4213b40868105022209bc1f181f503f209640ea81e303b61d943c98763081a1e4417484bf00da03c425484c10f1e0ebc256867b0c4e13bc0f7c49b04e103c60878111017e12fc03681150d420ba410983e9020a07bc2c984ef0f2a141c23f89a508c219b433780f10c4e14b43b344bf87d20f7413384bf0f5a164a0fcc0a9017e043c086811103f208d411982390eae1d9403683b30f2212dc3ca84410896134c278c3dd04ea099c0e081d108f2142a269c53508522652220c3dd04ce110225bc26f07c6062c245c16504e1110613481c708e207221d9c3ed04f2111c13b41f9815202fc0fa8115021e1a840868105022209bc1f683e304f207e40b681770eae1e442208277081e10bc22484470efe1e14036874b05ce0ecc0c584ab09de149a0fcc0a9017e07d408a810f0d42084c27681050bba165c11b877f03f210443c9427b88c21e520fcc0a9017e043c27681150d4204140fa82130bba165c11b877f081e1e4407085e101a219c432c826f07c607e4138847f09b907e60548213017e0434087811109de1e5426f8461090a10b423f87630c7209ec0c381f8846f006c05941f5821e15342a58791081a1e4a04cc49b093202620b7c01902e61e6405940a9822202a43a083e304de062c138846b02ca1094286416587ba099c27d809d0f5902a608781110e0e08dc08a869309da0fb4287821503ea1cfc0f1834d0916141c054816f02da05dc38a871b0e7a111c0c040a98a1e141c1a681e30a92044408a8693021e1c1c1ee810504ce034407086590c8202a426984a904d210bc28b8c830e7a111422387390e36015c0b2448b8222043c08683dd04ce265424581c100da043c0888707076e152408a8693020a12dc39e817705d203440b086590a32137225bc10f02221c1c1db8549022a1a4c08283ed04f209dc21784ab0cee19ec33e8cc501a213740b685190e36))) (q (ReplayFast.packedGroup 6 0x125201cc3dd04ce00e41f8805500de0274134406f80aa11fc01c83f1006a044401b800f0196045408780c50d16006438482e902ee153408986d5021a041413783e300da1d2c11c818b0e1a0e3410a84610cde19c431380d1126625941a1834b03be075415b4055807200d40888037001e032c08a810f018a1a2c00c870905d205dc2a681130daa04341f4827504de0f8c13880550e1a01b41c68215047201bc1a6840103c21c2a01cc035022200dc00780cb022a043c062868b00321c2417481770a9a044c36a810d04de0f8c01c82710e1a0e3410a805500da141c11c899508561bfc037834706961c0c14086fc80df043c08981110daa0fa4082830702c219cc0ea81e3095a1be438584a90b2501561f1826f04e21102028c111021e044c36a8343069a1c14071870a807300d40888037001e032c08a810f018a1a2c00c870905d205dc2a681130daa0434082847f00721c341c6821508c219bc313834706860d3438187050e16127407186f700da076c1e8403987c609bc0c58039084a1d2a01cc3e304de062c23584fb07ed00d601b800f0196044408780c507ba099c1d383ab07521c14036870100ee044401b800f018a032c08783a90e020eac036826f07c6113401a821504221c3437b849704e100d60078037019603140878111075601b41d4870108a61bd411a842f02261b541d3870501c61c2c0f181150d16006438482e902ee04146414019806e003c06280cb021e04441f6827904ee00641d583a900da11143804019806e003c06580c5007200d4087811107da09e413b80b50e1a08541c68549022a1a2c08986d5021a0fa413a81050c4e0f4c337859d08c211fc00c86fd0036014438581e1111a14d42834051821e044c08886d503c602ca00cc039021e044408a868b02261b54205840f0e161bc40f18019016500e6087811302221b541a5834d0dfa102c3854035801e043c01b80cb018a04441f6827904ee02d438682150a9210bc08a868b02261b54086810507960b7417387010dfa01bc224840b00da1bd4385823902da078c27e400f806e043408a810f020a044413783ed07c609e4171800f0df61a7403c80550762078c01a83cb05d20b7417387770ede1dac13b806f08921014217806d0ea20d84120816d043e13f201ac03705c601541d8834d03c601e40878111001e1bec1c781150d3a041401a806d07560f4c2ce8039046e01f43b58019081e1d1a01cc03705c601541d8834d020a043c088800f0df60e3c03c803500da0eac313863f0cae078c08a869d0eee13741fc82c6806b00dc17180550762043c088800f0df60e3c1ee810504ce00d401c82690952120201cc079006e0b8c02a83b1069a043c088800f0df60e3c082803507a6167402886270cae078c08a869d01621dbc04c83b3016a1d4426e836102da0164241823700ea1dc401c876a8133043c007842f00f200dc171805507620d3408886fb071e041401a86270c7e0262058c42f00f200dc171805507620d340878111001e1bec1c78105006a189c31f806f01331ddc264856c80fb1674059407784d2071c26384c300ee108c1fb407787ba0fb41694035801e043c01b83a90ede01bc1d3877307ba09bc1f683e304ce00d413481c70986179c211809d04e2142a01ac00f021e1ddc01b82e300aa0ec41a681e302221bec1c781150d3a043421783ff016a1d9c1b0863f0c6e087c03e866b01be137c2418485085610b43b887610eda00d431c406f87da09e4222827680ab01e4087800f006e0444037807700aa0e9c1d5877301c601b203cc10f001e0434088826f07c6151c2a4886d00da122c3bd4077821e003c088803705c60d1c1a1834b0ee21dcc3b580e300da00e420584c9021e1ddc03781150d3a09e413384110e8e006403c81d70c7e15b4217843302d61d4201cc10f022a1a7408886fb00720a043b6406f821e045434e82e905ce1ddc205876a80ab00dc0878111001e1bec1c781150d3a0b8c082862706120f4c33785c9190a167402a8777081a102c3a3876b03be08da02ac037021e044400786fb071e045434e82e3021a0fa413a826f07c6117c0bb805508fe09c40f083610802137c215842d0eda18e403b8771006a1d840ed823705021daa01ac10f02221bec10f8099006a01ba04cc26f04f2056c0908281082d01de08781150d3a044437d826f04f212440848761006a056c08b81210e8e00640ef813880ab043c08886fb04de0f8c089878b0ef60264138400f806e044413783e30226003c138805501320ec202ac111006e030403b83ad021e0154036854707c609bc007827108fe062c3a582e303c60d341f884d7022a0444347872d05d2041420984dd0cae189c1c583890e460a04393400f822a044401b80c10d1e01dc39682e902ee043c02a806d0a8e003c1d682e3021a04141b08507071a265405883b103c60d340b086270a36195c26e40b1822a0444347888d0036006439084110e2102a61ca84aa80ef043c088805500da151c0078115006e030434783ad05c604341f6827904ee10bc05a84ab06c2141c33b867b0cfa0e344ca8cc500ee0ec4206835d0e2101de08a81110d1e04140f1834d09ba189c28d82dd01a21c940b684490e3101560078115022200dc060868f075a04341f48275020a0fb413c80770e5a09dc1d98443088a10fc05a87190e4a) (q (ReplayFast.packedGroup 6 0x60a255c10d0916237c49d83dd07da24dc45a82d5059612ac03488788957045408781110d221a7c06086c886970ffc1a5446188c20fda21bc43711a106560ca8090894304dc08f449d8d7a242a24dc3150d69126600f868688cf0cb4233810d890a0432245c10f02220352242c11102260c7c04942a38596138461c82a2821b1214086879a8903157c0324463890226120c3c13711b10436245810f0222043406980d503e20d64231410d830e1004321810c88c71ad418a84630c05125e164825e890b061c1f483dd021e044c2428497021e044406980d50932140404e4499821e044424b80d507ba0f8c04f837c892b125443844978916061c08684011965125616788848917061c0e84485890a12e20e8c3e907ba09d4087826702260cf40e880ac890b09d413381d0890715fc01f448187fa242a086c3dd02190ce64448339110110fe20184cd087e104a1f0c3e105ad119e13d893688c7068c04840c5884e09bc13380b3042213fc0628cd9041d11861ee83ed07fe0b62229c32506520fba036c32b00d90ec62298b0507622f2a229c45317be0da4583445386ca0d8c587445182ae05121b0c23f06c1113e042856683df079410f81ef1919089e1998226889b1e74181416782d2059a225c44915d22b7c1b18adc889332ec1b4836716a5111e2138146888b1a9419c81cf00de023405644438c0a186c314422d845a034a108c3ff08b9038610880e0888311ec0ce41d988ea0682070c1d901c10706100820903810bc602482f10ba510ee236831d061d10ce219828685631e9467082b08723138c65281d686a30d4415e8391056110ce144835106210e3e014838e882f05e420b4321992e0c82217c1a30c0510b6073804e88572b1c0148a68832716fc2ea81930261106e2fe861902e10e26042838884f700c413d40f98a8e03e20b6c42302d9087e212821e882f036c128816a881b07b40dd440586b2036a0b3c16704fd0f4e27380d0872f0e5c1d243d1884a0d021e7c0af01590f36164878087970b1411841898bf217f4629856b0b82062424443a5986e30a414783a502590bde21182f6846b108c11a416f85b618ec30c816e8793100465a41f3866607cc18086110c3230a422d85c10313068c0c48c57024907ce19981f309110f1617a818504ed0ee620f8018876f11a425043b588d2139c24f43b388ea100464f43b186ce2f521d6c5bf0c010eae099878883070d94620407f830601fa1d4c46f07ed0b7616e8148874f168c24443a5826617b21cbc45f08710e56017838f8aca316a1c6c1c518b50e2e019802f156d0e261b2858303ad043613383e304de083c086438786c60e16018874e86c316fc09742ad855a132a0dac15503690c4e23484e70945064e0c9815d03e202ca0bdc31302f50d760ab8126869f139c265434d884a052a1a5c47919150d1e1b482a6868715040c8417b884205ea1a0c17b0627055c0ff41038206048a184c16300cd0c1e2b28600836f06dc25342f786f60aba174c52908750b8e1628c9285bb051c0f886d285a716fc2ea86c0858f1aec09842ad89a2093c1e241d78066075a152c033059608a4366427b859630f2134c2050295097e4b782a484bb18342f5425b94d600ac58e4259858a17a2124c5350a19090e0148a76848300ac16d422d845a052211fc0290acd018e2c280628477328c147423782ba04b211ac37b056108ce0178566846320341804229805e0b6a0eac5fd0c320752113c1c5056d087e104814884370d940198108842f0ccc149421581ce024a109c2b1055a0ee41cd8380809f011c2a1804e83ff044408a804681bb037406641e98452089c0f4826d0452089c03f804683f3111c20d41f58a2213d20f9cc5d060107be125804083d3013c17b804683c70b2455c41df8592156a048c11302220242038c0710cb1076e1b2857483af0d9415341d5984a19941494177834a17020b8c29302df1994182416d86ea037c1a782b082cb035c05481e901a105861b2803318a104ae103819e8243064c27b81bd0a521352054c159015104361c0800e8217054c0b381468213185418141078062148a082c0310ef903e6083864481e700c42a9409985d6026201fc009007d03c620e8698806f100401b40ef88f60c4a02dc41d00b5038e14d85d081bf108c35440d788e23222068c4710d5d032e10380da8193109c15740c584921d4a05ac3a10d4502ce213814a81630e9411840a9884a07fa04cc2ed050901f618e828680f30b3c0b1860e80ef0e1c1ea838480eb058c62d843d00e718bc2dd406f88ea073c0ce406d88de128a02fc2ed055901561de81c680a30ccc2a8404d8a16141c238825c807313e41fb4019880601ca007c10f0222035c00788ef00320fe410e88f6806f139c2094019821e044406b800f11de00dc08a83ed07c600641614037806e09e4213805f029500de213814b02ba324c162810f0222035c00788ef08a2238c46d83f70b7209d4137827904ce11a4236846f11f6171446f83330c0d00d608a8111056616240268c7f0ea9006663f83fb11b1003e08a810f0222043401b800f0196031434580190e1205dc1748035007210bc028806d047202a2028c039085e00d40888037001e032c08a810f018a1a2c00c870905d21534082826f07c601441ff87670c7e189c1c683890e1a1c0c0c5827109f6) (ReplayFast.packedGroup 6 0x21467242438056090a0a2c26d04c205240a2842102d509be16781630901099e00582da84ab04dc00584988493021c0c8400f863e003a116c2070166010433c421f878e09542128421038d082e10381a083ff07f411641f9859a110c15441ef98da188418a83ca83b311c420e824883830a64142419988da0c74007c00f061d061e14482870566187a007c00f0865059e007816682db003c2294165801e0ac208fc00f03dd045600783508227003c0b64111801e0592087c00f0645043600786ca8213003c2c540f3801e1cda077c00f0e3d031600783528083003c02040c3801e15ba060c00f0ce902f600783ee8177003c13f409199d611e410581bd0af6143202bc1cf03b1014e01882cb0bdd00d619980f2803f2e641fc8b9e80370b2c6744017864212ba00ac02d09d1004e23c82090341003e00781090d7e0f7408783e3022600540e7844508ea02b40d0888110f60cb44398209010a21c41c0888d06ce23c416284950596004a00ac0150212323413c826702d6042410486a7043e0ae4646842508f2024414a83e904ea178c0f081f90b29005600781090d7e0f741f18015111a030c007810f021221c443d88890d7e21cc08a80ef11020d9c63783330f1e015c367401587d20f7419c40138b9a21fa007c013001e024414a810d120215741fe892a802702440848275022a09e408980150026005c05e8682801f042435f801f0036061c007401b8122042435f83dd022a0fb413c8267022611ec47188ad03a223cc16c816b059e058c373801b0d65003e00f81090d7e0fa41ee810f0226238c456800f00a602b425c832d0766239c01a80310545014e08486bf11d606f40e7812f11f616fc199884f00a5003e08486bf11d60fa41ee810f02260d64007820911fa0d8c05d88e680a7042435f88eb09360bfa00fc09102121afc1ee8115021e04441f1811300a6007400f867f0d02030405f86890d0a0824061c4850701014e084827504f2014c05ec6bd027d02ee21383b3192612e40cc846080a7014c08486bf07ba09d408a810f022209bc1f1827904ce02ec3468695017e030435586ad04120e041c1844508f6109c0e086b1021a245448c852b100e243a05dc0910176042408781110226006c36b86dd017a1af43c1849880a7024413a811104f2044c08b8137027e0314029811f00361b5c06186e4823f014c08a81110d1a030c35640c5812204dc13c810904ea045c09f80bb0d7e0f7408a810f02220f8c08f801b0d1a1a542b380bf01821aac06286ac823f042435f83dd021e04441f181130dae1b742b380bf01821b8c37280c584120e0c21380c48177043c0888113023e006c36b80bb0db9047e08a810f02221a3405d8694818b04241f483dd021e044c2da85bf025e04b40de815d028e053408f81a300de110425c40918212031435e8091036224141fe895e832f0f8401241958b6e04ba086c6bd02110316089810d07d20f7408780c5037a121425c40c5818a06542428922832b031419e82b7065a07fc062827904ce06542fe828f058a0b2c167843702d61084089810f015a04244038197012110de06281090d7e0f741f18c8d090a0e044c085cd12d10656089810f021202b435f83dd07c615ac098812f02ba04dc646849d01de0e0c0ca80b2856f07fc0628109056e04dc242849c867b12144604339890a0cf20ffc0c5090a22020e8c421100d031608681090d7e0fa41ee810f02260bec25c81bd018a236c43988fb0666061c15b40c58226043c08483e907ba043417d84b9037a1afc04281d103fe0ccc21b892f005e0ce416b85ef18520b1416582cf026225dc4cd815d018a324a19cc1150222002400588a718fe24520ffc1d1010a044c087810907d20f7408682fb097206f414885f90bfa31c4323856b08ce11e42128209191a0b940ae8131125d0746089810f02120fa41ee810d05f612e40de887511120ccc2d485f90bfa31c42b5808102623254446410d82121afc08781130952073c23a80ad03420cb4104810d0bf231c40e888730672020444641d1821e0424222806f03a21af40d8846283a3043c08484450226073c056832d08ea0684104810d0bf231c40e885f30b6615dc2fe806f03461afc23388ad091607fc4488069004a061e35e818683ff122c08486bf022a044463f81ff11b20534250448b82121afc08a81110012002c4488c7f11b1119e08a8111010a020446a82290012002c4548c7f122d074608486bf11b6248c0408932821b042408781cf022602b419682908213099c13781090916003c1078467192612141ee83ed05b203c40e84109821a121449f84ab10f2119c08a811102260d640298c7b112e024c0048315021112ae08684ab0916237c04284ba8957043425584bb890a24fa255c359021a24dc233810f0222044c04288df06f6034c4a981f1097a0cb419980ad129e246c08688b502260444049832b129612ec32e84aa8977043449b81bd08ce109c61b8c2918b604c4097894702ba04cc20080890976131420c8211052a0b1414744bd821e0444086808511be034c0f8811301260c5419582ff1296184c33084ab83ea250a24cc5650259119e08684670d72225a233c10d116a12ac1ac810d127600b41ee8115021e0fb4089893705aa0b2c23382a9015a18140de8c371852246c43c812f00d2126414744b7859a))))) (q (q (q (ReplayFast.packedGroup 6 0x10041ff82ff055a0694084807107e20fcc20083ff05fe0ab419081e707fe0962190c40103ce0e5c19083ff02120fec58d83fb16320ccc61385fd0ad6271c57e813707c50e5e1f9811e855b2b5c5738adf15b62b8c1568333184e17e46298c710c8e047c56c81c5010e1494244433b82c618a217fc4b100e10ab65748ae715be2b6c1898ae2851b00c412fc2cb03d509661fd8b2116362c641898b0883e70fd400741eb8656157414482950566097a0d8c2c904620c5414641ad86c61e5a0cec14d0a5d047e08f801280e301c417f40d7985230dc29a841d025e04b40de815d01ae096422e4185865606c425240f587f62bf2038c071033a06b40e64075843a0cac2488185076901c60f9833b0212067432182fb00ee112c56c808703d612a423f846909ce02742798adb15c60b24478832d065e0cc411e84d1055a14a410f81bd108a01d43c284b300e203d219dc4b9039a07aa0f9c19d03e611cc0e3425d85b60972148c1bd05210c3e30d8396833b067417fc1a515ad06760ce81e715cd06760ce830f06760edc0e6810907860d8c2ae832b052a0a2415983fb16120ccc17f85a887872c3c4e58b03026e089c14a855c876f0c3c25c81cc86770c3c0e68199038d0c3e0ce830f03e507ae0f58ae486270b24045430f95d2042456d849914ed07ce57081f307f22b920f9c19915bd07ae1fc8ae083cf0fec58f419d833a32cc0e6c3fd061d071e1fd8b18833b2b841fc819c8237046c2a741a587f62bca0cfc6ef0b75047e104811f033d06766598ae4821306940e684ad03720cac189403988ea04240ce4037880211a4273809d006e106413181e703d60f0c266843f076e00e40e341cd95ba069424b8401035b1574195829b05320a241da84910742061405e8039067608f20d2cb17035a06920c4c18903e506b624f84ac82fb06b40e6817c893f12e457d8aef093e130409983e30b7e315425f44c195de127c09281a30b82173c61b84bf960a07ce0f984bd8aaa16a225dc5090aaa14720d2c9c515ba2bbc09b849f162e12ec57d83e30b7a314c2e081a5162a157414a8227160912ee56e849709730ebc0d8832b01420252258c3f3001d127e24f84ad962a0fe45894291986e30a414887a3025d127e0cc8b10892f0ff458a431985660a5424b416588ee0b0c18e831908460594281449391c204ba247c3fb13e50aae043848f09260aaa186c26d02d50c160fb819084571eac06080c883170fcc182830d093d02d605a818b0456049a186c22b03150c2e18f830c81bb0c74236830a812f037404b42838f5e0d3203ec58f022a01f209fc2bd027d017e02f828288e711cc007424f86da093a255c06914c909be014806904dd128e0e2819289430ccc270449d806600c450c449b8062159a24cc2cb01151136043844c892b109c226c3330835104e18f8186845f08bc3d7404183da0102163c1c5058e12221e2c00b001a26a21b5ca7900662a5a139c419078a104a135c27304d6056c0a38148849f0dac05e405589ce08f4268824f00a90ade13282b6873b0e741384377810a113219ac4010669018e0048062869f05541a741f9806207e20b0c08502c1086e042821a8223042c088434780660d1a157c377040108f623482ae844308f4110406d836201b2085c421021507ce04381f28923139c234849f04560c4a1e1c4d107861332245c2f900fd121609d81228903109c310407b85f201ea233c2b5005a0d8c628446387f62a62230c2cf05962fe20f1c1e3158d114e22b82ef08b911461fe89be886f10dc4de444587fa3012221c3fb17f911061fd8b96886f04dc54d443384a6091c28243ef8a160ef42824245840e0f6c1228148807313ec01c43ed841a07621f4c0090acd011e073804687c7071409743e1866623c2176c00b0acd09360a7803f856a00fa11cc24d017503862a382390c7a03820c2c3a10315030e061836f08b104fe15d80bc821f108c310875f18da0bb4087403789ce0fc401b8419030a04fa084c1ad02110c161f984a285ff17e463885f7090e0bfc182433588d2139c2688335067602f21eec47b001d0f2e23b800e878f0c7c14343ab88020eaa180c33306010ebe0d88786833b06b46654109821206721c1c9d507f2276215bc2b704a2034a1abc9f307f227d21a1c157000611440f8834280f3071403c435388ee176a1a8cc551886041a0e5c0310dd1018e014806900c60b5a0d0c479034106a60e581a9033508b60d4822c834f069c1de83c306190d3e0a8874d01750c461aa81e0855f10041a7428185660e42087c423021e0a041b782ae83cb0b2c14741a18412067c0f281a084030c7c2b183f5055e0a1c1408311061a0fd408a41e583ca02cc36886c5008107360e68201033505f60da8125024e05f405d405980b204b2046c08d050d0cf639981670e890bae142828705d605b219cc37b0e850c8e160862a81d703ac049405980b2009215cc085005600242a24245833e1894020412b88f233ac08f812a84430ebc15c406b844209140354147841e091c0a3431b86360a22190c3fb16110c3e1fd8b1c85ff001415342238446081405d42d985360a1a15cc4b109590ade110824701750ac60438c5318e2198c0c88303092213d211ac087010a2bfa026c427046a17ec1bd820d00990a8e20f80c5857e031213fc31906ad09e6199857284eb) (ReplayFast.packedGroup 6 0xc5c26640c78036002c070810f05960d9406387b7023203c42f183fd1429046621282cb06ca1edc00583c91425043e00e801b001605ca070c0e1003503e60b3826901750386005848e81af186422d861118520f8c08c85c081a314d4238841d03b20e7428240c7896e1814614811d0c01016e1fd8bcc803703441da8697023e038404180d1027200741c5805b177a0bfc165816301ae1814154801b018e0acc0d2823a81c3047c09c801d01a2016c1c580e10716151462985db08d60fec6058bb709223032070c2d7185213ac07c80e102c6043a07cc10500a60cfc16b858505b618d430682cb1826058c12e81cb00ce10f416f835b01f1038612a8131038a27a206bc163059630dc614861b09c219a462d405b871603845d680830a8a0b5c6298c2902ee2fd4238840107fa2fcc1748bf100b60eac06b41778106109416340e187fa12e45f940d18272034400e8085037e00cc16d860d0c3203840c182c907fa0fec2718ac9158e0cb41e940e1837e00cc1b2827507f62b2a068c01d027208bc08f8085005e0b5c275828301c211c420081770342035c09b83fd13fd016e14a85ef0a3a0b14196805b081603420bbc08505d1038604282290c3217f414b8445010a08cc2ea817712ea0382141c085005e0b5c23582830802139c17481a10a6a0344266832d05210a0e27582830bc6300c5d8897101c10ba620082330c6600bc16b82cf02c60e5431d83a5037a0cb422f82e909a90a5e1808bb48507021401782290bfa0b3c17682171401038604282330c9217542df802f066609d41af80e0845f02141b282a484430b3c0b1830e8273088409c83b48443007409c811f04422f2a10dc3fb043508862128ba301060ff424d8bdb0b7e175423582c701122f7210dc3fd181504e609c83b683cf0fec1fe8ac8812f068c04b4139803a04e20e3c3fb07fa2fea09cc085005e113c09c816184360c5414482b302c104e62ea85bf02722e8421283c9058e2f4a08fc479023d06fe1fd8ab883430fec5fc417387f627f209cc34b179e04e41ca413599421802070c1c5071a0f8c24485c1096a04d40704139837a004a00ec113003903d65b180c387f22d7a00ec43f003a030c545801d0186013456f8375010628f421183c916ca0fc400489d28187030c022804d0187030c00e8113038d011617b8339008a18c200ec43f0039017614b84090b5d0076026801d00ba068456c801d00ba108c04380f502720f2457340f5809a007456d805d809a0174043801d034203d202ec04d02e6017400e8423037e04e41e48a3482e701340b9805d003a108c09c83c903cd05ce026800d00ba007421181a114f600a416d83c9092a2c0202ec05d010e00740268423145e29f40068029072e0ff4586809d161501760b9804d85ee0af41bd85fb0c62017402641bf834228b20b9c01d03422be2026c22f0099007617d843f003905c62c08a8c8293286c00489b2803b108c1e4801d08fe0dd40618423010604e405fca450012276a00ec423018a0dd423f80c3094a108c0b8801d07922a4a00ec0c3094a108c1e4801c80770d340a4817902d60984141401d8846030c0b88083089e0b6c30c84eb148a064c0ea81bf003a2dc404184af0b42325c1f3844f0baa108c4ed806902e607c41a6814902ba053403080bf007505ce04182490346025c181835919260b1416882eb052a17ba00ec4af192e0b6c31a82cf003a0c1a0b8c08308ed04e60b884a2803b058c2f78065003a05cc09c85c30ce6088421e447f86ea10fc061847f095b28ec00489d088ff030c2528083072e11fa252c02b005e286a23fc42308fd125e1e48b4082e3213c62a833302e111fe1e48b4e86eb108c062837488ef0b6c23f437586ea030c21181a116722a1451c8085005e0f245a0847f05b600244e743758186068459a42fd969a0fe45a440c3887e030a04bc085062a0bf404b416581da02b2087c3fb1811037e52b809d14a9030e08781a10186037c041808506e9037e06184230792059450e8a27038a064c62a80df078a28820b2c0c308460f24017816506ea11dc00589b1038a064c62a80df135911de16d83970bfa037c5334375822629420b2c02f0186108c1e4816506ea002c4d883c589460e7e62a884f06010dd621183c9072e0e7a0b2ca5708fe0f1411440c381860594041808502262a8a0b2c0c30056003421183c905b617f406f84a5092d030e0618083010a044c15640c38056003421183c905b617f425280df02ca0e5c1fe80c3182905960b282ff9772178c17f416580560bb44f440df86ea11dc06f81650b211296015800d05b6108c23f83fd001a108c1e480c305c70fec60e40c3865608742ae82d9052a030c17185ee860312f4180439f87f629b20b2c2bb073e0dd40b2449f801a0fec5114497958a0e5c5514491838a155a23fc33303a909d61998274887f108c0624307805e0c1a115c2bf04561d7a087c10f0846335c1d6c3fd07f62f8a087c10f075a106600683fb14b10eb61d681a1080202141fd8be5174a0fc4557410f87fa0fec0878be287e300bc1cb43c387f62e921dbc3fb155d0ed61fd8abe875b044c06e43978ace128a06ec3fb17ad01f603e80dc86430ff45f442ff87fa2eea176c13705da0eb2156c3fb176d07e60b181f884b30fcc1f88c710ac1069614a828480e301c41f983f10212)) (q (ReplayFast.packedGroup 6 0x2e601680090f2d01e6213803b00f2027407a407980f200ea04fc42704c209b40b586f280f3021c03c809f0132032416f83f913aa2a3405c8a3e81932a445978a4313b202e60b180178052005a03cc427059e2a341fc809d1521011616482cf151100ee01d8425008a02e4038808300f22d945948b53023a17f43068107151501e6041807916b60d940c2860918e20c0c1a98a9280f30ccc1e68a8900f22c9a05cc04501722d945948b53038a0b240ec8a8b18b60d64018815e817318c42fd8179041a021c05c8b5b03b205ac549835904a20e142b880be8173021c0ec835904f20f8416481b2809b0b2402d4045884a00740228ad716622ca4041833303aa07bc19c8241146d0116022804c80770c5c041803b089202e41af80c900662d6a064c279060902e65b38b6503be2d4a01dc317017200ec064833900a5032615f848101920bc41dd80e9070100ee198803b16f22cc45498b6b06ce07dc1938163059e18d43338439085213d201dc32f007600bc5414317862e0004001833b06620d7e0d88b7916b62a4c164835b8b0e0d4e18a818683630ccc18281b1068b2d7419fc2b7164d0cee18b8099029202fc19c8b6700e62ca204cc2bf0902032404c875c8673109c0018001017e0ccc19789cd05d228da18bc3170662021c19c8b7916b60d8c1c28a92867300ec182803116ba0cde0398b2680770ccc01d4305860a2a2218bc31706632d945b38b2900e62a2a18bc31706622b9c1978ad686630a5c18d832f152600a4522432f810e0f1218dca83005228da18cc7ab19260dc409f4317810e109c16d841b06662cc44ed8427152603141678163002e2912039c38d00e60a7a186c085010e2b62184c333056d0c161898a9483630ccc0d8404185b617f4306804085ff0c7c1448319050d005e004801685f7325c2c285f70c0a041a17cc2b10c110bde629820885d70ccc25d42e9801205ba127c33302dd038e1e380e30532039405e824f066e0c2a173cb3f07f22cea070c469059e058c14780e10bee14a437642df87f22caa163cb6b07f22dd215bc2cf02c61c3a14fc2cf06750a5e15f80e718f6174c17c828485230cac636427396d209a61fc8b6e84b30afc62642558ab22caa125c3fb171908de0168063046e1e5a123c38d194204d2122c2cd0b0d08ee1b085b10a9d08ce1fd8b88827304e4090420981060c120a3c427088e1b44123830d028d077610485f08387020c0fb83a683672a5c00d8a888293127c0a441a193860024515419f836604920c7c031059a0c220c4c2cd02c6067c1c6410f853a043a090c3690ed207dc3048c530cc604820b9c3f5068104c60f08272821f00c41b5405588020152082c087031103de13182b680bf0aec02f40b5874202d2072c2bd0635035e016849c8037045c00d40ab976611a45da406788d20d1202ec20b048a092c1ed405b806602140b9405393a6002451e4041859217ac28f828e8077021c25d401b80a600ec00e801b00e2010402d800b0342043a02dc00b00b610941e483fb1419016e00180d70602315416340418082014c005801d003601c40d089f08083014c00580410d2e27da020c03b00a6002c0068003003a006c03880d7135608342fd80410c61014e00e80530076016c043801b00ce01c202dc05b00a600ec00e801b00e20174033c3fb03422afa02ec01d003601c402e806707f61a5c5654067838a0ccc08d83fb00ce04dc4dd4067825e124c2df829f0d6d0176212820d0bf60f240ae8abd038a0ccc09883fd0b7a2aec12c8cb280b7014c01d801d003601c402d808700b9016e029801d003601c402d805d83422ab202dc01d0076014c555801b00e2016c34b8ab280b7046c016823b038a04c43fe85bf0b7a07c44278c530b82068c0558a1e80a7016c01d801d003601c4029805d000a039403382cb0d2e0f2c1fe81eb18290396072823b0596071409881dd0b7e03b4621820d0ad2036a072c3cb01c9017600e801b00e200ec02d805300ba019c24d81050b7e0cb42ec86970466281a033c01d003601c434b81a117e901760e2805d09360a5a02ec1c504d207142df85bd047e314c2ab818f03460f2c52e829117e5014e04382df05d200c416580530936041416b85bf065e0cc42c2823b04aa04c40338065038603dc173805c85d31a5c22142df810e0e7c163c1c5052f16fc1344283801e2f5a02dc05b0076007400d80710506068406e4283803a006c0388087093616fc141849b0b7e109411983c913ed0a46195862280b7007402d4283838a09a6098823b82ba17ea020c5150ae202ac1ac82510606010418a82148157188c0558514846f03b42024233826e08dc2fd41a186f20d4c0ec403b834208cc01d422987f608a2119c3fb0bc608a201dc01d003601c4212820d0bf618c401d817902d609442b8422987fa2f020ecc20d0bf6105c31841bf826e27b20d2c3fb07fa3062070c40101c1068600e801b025601c20c2c2c9030505de30685fd020d05ce16d860d030504e61968530826b0b346744037852a00da08ec56b08b60b1a08dc2d71852071408d83e2823318140e540c7826a072a00dc3cb018e0ed4063801b0016007408c89b9136e109408e83c91381047619980d709c50466063801b001626d425c845080db11e403681850aba101c66b40c78036002c063810f87f6280a070c4e7047a) (q (ReplayFast.packedGroup 6 0x28dc18d824f0012273202ec00107722c9a01bc023024200dc05f80cf00ce04e4237829d00021084076805d010a01c2076c00108420b2c14e80ed09320f845a180c90895033e0438067019e03b601882cb06b62de2067c0010842021c08c84a080f700c4089406789e6000201bc023006e007400080cf003a11ac000841d010e01ec5ad8333038a0ffc169811d05ba3154427864b042e019c25a82c5028214ca05fc46b023d01ee000841d003100de0118075000200dc0e8846f166e2d04011800103a211bc1518a390052108403d82c519261eac05f830d06e2030a05fc333017d01ee00082a314720ccc011821d0aba030c4e7807b022a0b4403486c6817f0ba44e74037800210840118075010e02fc01b8b5a817f008c115832f010e291401480010842157414a80bf13b614742b3802105a5008e09080f500460952031c0e11661008e011801d00c603b41658001083a03c4163833309421e0413d85f900e20d64323809105cd03b600080cf86962cda031c0870046007400080f1195203841634037823a033a011c14300020a8c01b4021865a06f40038577095e325c03480210516008c012406187ae01661688318806f095401b8143020e0e0c0438001084201841fc8059147d018604380010842290c02cc029001201a41f482e9095e001c2df8193065a325c2bb81bd00420a2c02c8023804604a4057816500c100860de80290012001c2bb8069002e018c09480ed079e00820a1c107195200dc0438031022632aa083c12101e900de0008421006e100c08340c385760af405ec16d05b202f201bc2c70242000406181d108fa108406280f5014e00dc000842102860ccc1fc8a3f15c2021417489d48287290c0a18ae4814f108410383db0cf205a43d7822d03fe029c0cd414380520ccc04282e913b104e65a184991681030e0908ca9058e04e40618499195504e65b1849916ed04860cc82fd01c6104c5aa800107f22d6423681d0823f176c00040f9884a03e208cc11d0bf9044e165835a81c30b2c199835304610296006800b013a0fec05289fc819f17f430c83008197298c0348a02815b00c416581ac813b0ff404e403b822600ea052c291135d02761fd8a0a81330b3c00b408d842a10343114015802a17941264089810e0e1a03ec02900d2065a037c3fd05c5019e19982e480bf0ff41fd8c1e80ab0ff45f6404580520e5a020c09d169d004e23d82070416029c2b8400180260f740008013033209ca002c09f00cd000600983cb000a004c020800105fd0106009847300be0152002c0050796004a002c0450026010400282fe80830104018819902e1011600984730026017c5ae8b5b16aa14ac18f8199001e069c1448b5907ea010c02282250a22214a02fc0e30025015659b8b5d16b60cdc544403b884e0c74236807d01ca0a1c02f83f706da02f41aa818a806f12941218a28802700dc5b0803b00aa2d5c547806f16e211d40e7820b00262b8c042808880df0ccc24c84a116e617e40958c7109c62b8a02ac037151e2d8401d842713ae03141d98a4116e200a4004833302de021408c8ae2807700dc01d8b6116ae2a3c1658b3d010e015457183650f6e2dc434b808880ab2d5c59e8087165a01bc5b88055079202265ab803105960d6c5b9405580620b2c59e8087084a2dcc5b480a507f20cb402a8b6e80df021c25084990bfa2dcc212811c807700dc547803b1679016e15980ee807700dc4eb842716c2021c04c8a410052002416d844d16e22da404e8268806f00ec01b805b023e2ce202dc03b006e047c01d803700b62cdc5428425092e0b24199878104f601c41ac81d880b700745914037806e2ce402d8b5305922d9c0218a8b1652058c0378b6508ea073c02b820b089601dc3e18143011101be14f81f90c660d64225818d019603b40c7405b884e00dc5b38b3913a62ca41d98b65151603141678163053e28f4319802900d2063403240378242038409c8475039e082c2258475039e082c038805703e201bc022803700b6061401980cf0c0a30fc0768c37065a0a3c0568295011900de01b8b2682732d0c5918b3706c62a140e5860508020882090c0e1024204e45ad8b6b05922a4c01883f903d62dd209cc333027200140428071040e011418282930bee121c0a48b5d028e14f461f414986660c4c19f414796ba2db400a8a4682730ccc18281b100620d12090cb4316820c4c59b40e1884e038404e8401020f31f417340e181c2041c5a08b6b07f212e45ba41078666021421381ef020e0d9c13c84a5029212ea083c08513ba291c01582e881c303845a0811915cd038619980e1020e0466213811881c303845a1411987b619e404c809f0f5d041e56b8ae9056e29da074c3db0f5e19e2070cb23056e2a12064c46f00b901e6164813880cf051c3d7815b01660994107403b80f200ec34b804500ce2d4c5458b2902c610041878605026a0acc1428b5f052a0fe40708b6280cf021c022840100ce0324038844b01d223c401b832d030604843028469044205c2033c045010e100406480e9006e0d8c478832d00aa019c0b8405580aa027201bca8916aa0fe45ac803701c103a65938a8300620d6a064c04516ba27745998a9500620d4417d8163044216fc03282d700221802058c3630171019e110811880ab0fd411e805509ce087c06a80b100cd) (ReplayFast.packedGroup 6 0x10602081c7003901060488041004e007402a805907fa018c06781bf019e05dc5e2856b0c0101661fe8bc915aa285c043803104ce05da02ac027003a015419083fd13ea2ac45d4800b0111010600e83ad00b201c41038057008101660b0800b00d9009e00e81d100b20cac2ae807508de0a5404a809d17ee2fd45d689fb038a04dc0058195025e16fc2188027156e02bc0378069012601c40738a5c813b025402c832b003a037400e83fb030e2afa04ac0590aba0a5419581d108de01d400e809d00f302541fd8078812b27bc5e98ba1026e002c1f185bf0b7a10c462980270b8202bc0d18094813b01642ae8295065607442378075003a02740c383fb007f2a944dd803f1595027602c81d108de01d400e83fb13e62f945d2800b010e046c0188aae80b30164048c21b0039016600e81c7003a0274048805900c6033c114409d875a0072048ccd9075a01061fe83fb00be018c020849917f500960348137004902065ec8617158101f609b826e80f327f45d78bfd007f04dc1134021810e00a4010402f81860a14144829902d90086004823b004212ea015c00904750046008801d016a00dc01f80f302a2008c0da80bb01de030c03e80ef057e02d401783f9137e2aa451280090202041c540836703ee0ae401587a907d6314c6388249012e0d22017c0b5005d00fe03e802f006e020404c803f07f22a044df8aa9046a04140488ad3144a10041a0817b07ea01e45674081819200fc1fc89bf15520204512409987f22ac2040c087012101f61fc8ac2807f0fe455d402f87f22b5200bc3f917a1004600e80b5005e004401b847d03a200fc07780f305660afc0a6807d07f2005c5ed8c15182201cc5dd401787f2020404380df0206058c03982cf14e6005c50a408197522f1c18480f480fb02d401b80be807f03b41fc8c0517a204145d94039883e201a008c0b5006e11f40e88011013a05dc01c83f90ad63054608838d177500e604e83f9019e12645e34037804605f2017c01d016a100401b803f007200bc040807d01da03bc07982b3029a0fe45ed8c11140a2994110848280fb02041fc807c81030344076402f8802007405a80ab010e00740da802307f201f404c80ef01e60acc061814d02a202ec06f816302060b3c110859f0b9e18440178029002e040408389c903ee08241a48097010100be0438101020e28cc1b3802f03ee082406683490cbe074c1c98218820f0dc410180da8207296c29789f481bf28442978a70813330045e889ff14c2058c04c407d86820d740ab8427034601f46008bd1021208842e78208815706d42008023084205ec0b380d1018e04241b381f7067a054405d853b08ba115c17782d508b20a14144840f062a10bc0924039880200e425480df015603d206fc3f917662ea44f680ef01e6109c11082b3057e053424180de81eb0fe45e240ab807212a464d80d107f202aa076c3f917e5013e305835d02ae04ec047804e807f00dc05a8039080200fa063c16708420cf40a58151040602ea01fc09d05960bec1fc8177086a15ac06380cf140a06d4018803f1822058c081806502ae12aa01fc17b067a29940a6803e819f00c40438112818f061c19482cb00620a740118bbb036a0d8c1548605186e08840f28bc5052a10840bd8167067a0a141a784530585027605c85ad010e0d8c1fc89f50122296c305817b0266031c5f440918012119a01bc039019e02d404e8091006e021c1fc8c16812302d41fc8a16806f02d404883f9180e29d4077803701e5034601181b502ce108407780f301860d3c168821081230d042138090819f00e4008c031016a02741fc8c1717da021c16582fb02ee15ac22d82db002205741a18a750012285a008c12d00ca004450b40c982ae01f205ac32b0aba175c10e81b9082202d425340bf813a0fe45f68c21020a305a05cc3f9175102761fc8bc881230fe4603407d824604ec216406f805e070a036c09d0705019e004807c80c7079c0b8405980be32aa020c06f058d008e09e819e803b0074011804103322a2a020c01d00822a1c00085e300450106020801d152a008c0008421003a2a0c2ae8019052a2a4c19985a90bf217f4638808114ee032454280870239010600e8a86804705c400ec12100462d1c0118b2500b2008c0318067169610940368b35003a2d1410e82b3048e0102033c02300b2178c031cb5100c62d2c03380b901222d1205ccb5109722cd40c48075169d019e25c8b35010e0e1c5a2821d05760afc15e8a3b00520e3c1cb81bd066a2d3a031cb5109722cd40318b4500ce024610e82bf0959019e0318b45010e108410e8019057e2d3c0228a3a80c7021c1b180310842087400c82b3169e0a9c0e28c4305a50176054820d01a1016601182fc80a70b3405c403785660672011c121004600dc594800100a60a3459c8b53083e019a029c053051a2d4a029c00100a6020c56f821d0aba0a6c02c80c280a700041dc8b65038a107c0c98c550aba0a5414782c50c4228f4029823e806f008c0008037017e107402e80631646033c5988333094209ec2fc835906ca191c0488ad6819f073c1d74063806e008c05f805d010e000420e801900c502fe01b8b3300ba000401b8499166213cc011405d806e008c0008b27083e0174591806787fe0ea202ec037004601745988b27010e0ccc000841f03de)))) (q (q (ReplayFast.packedGroup 6 0x29641fc8a5a807f0264557403d97d60fe45f2402f8d2e0012013cbdb07f22f5a008c005003600740108011000a006c00e8023084a1a5c0da85fb018e009c0b581d919a60dcc13880bd08660f9414c81c107e604c2010c46b065615742eb81b90bbd0046002801100360f4400e4011800a006c00e8023084a06d4003803d005e010c14c801105120c54194816d0036007401380bb0a6e1a5c1888299052a081421282710e960fbc06083bf07e6010413b8415026600fc2df8c55109e0a3c0f2802105920112008c005084a00f414c80108087001400d801d036a008c212803d004e02ec1028697000e0a1c142832506520784021404583b62b02021c459058609f41bf82f505c2072201ec46b0aba33bc2eb402f800a006c00e8007036a1a5c2128023004e02ec102802f07be0f641f2829906fe0784142827d0a160bd4170402f800a006c00e8007021200dc0da8023005e0a141448315065205b400d801d004e02ec29b86970622081421282710e960fbc1ac80c1077e0fcc01e8123082a0604020c16708b900f614a8133081e115401f85bf18aa00f414780830eb100fe097812d037a057412b403d98aa213c1478303156e0b3c5f8402f800a006c00e8007002306d40118027017608143d0827d0a0e094c1a64007836a109401180ef057a03cc0178151069e0dbc111874a800b00140f980070682004200bc01717990046002831f050e313417980e300220b0c1d180a3012500e605c8ba4804b0d1c272820880432a041fc8a7e80230f1c62682f3189a1e841854007800a038c18f8199003a071c00e8063030e0eb2002c005016a001c0028037004a045c0088bef157e280c0108c09059a058c01c8341009e0fd40c38282807300c4065806505f62f5a010cc0f176e008c0da817b018e298c58c800901060da41528bd6800f01040028037004a06d408b801102ea001c1ae804f0192068c144828700ee0acc021829500422f345848aaf17c62f841d882cd071212344234021804201bc5ff402180422ae456383630129008601f846100f60a3c5d7810905ee17e2003c025008200140da8023006e009c05d81170022001c101802114b200f401c8bff141e2b3460d82cd001208da01cc039155d00f60438ba480732f344f98be106c6014a010c203000a045c00880fb01b6034c669837d08b20a240478021024a021c09989eb177e294c1378aa4800f01040028037004a045c008803f000e0acc144831500422f345f38aaf17c2035c1224021807200f45078bc300422b3201ec05f00b201ec5d7403994be288c03d8a6e800f00940208005006e045c0088055007200fc003814d0089001e09181270266068c55789f3001200fc014806700d208fc00382db052a16fc2ea857d0c320a1c300803d062a2efc1bb8b1a8073015401f803917fe283c60d80d70012097201cc03f00720534091813300be01ec08489fd17f20024183405f9572078c05889ba80b3008406789fc80ab297c5358a5314de28c40eb836303ee0be2020c005036a008c01b8027017600940bd842107fe0744063816708fa14ec22b845d08ca0b5422c83c1050a103c2058125099e01ac0a5402782a21212012c00501e605440a680ef057e0acc0da81170022008c0688037005e02ec020802516322afc5318bb71406020c29740258082009c01f802514b20116557852f13e5009602080390049010607f8106807300fc01c8ac9154a26ec53f81f706ce0ac415c403f810e021457e40398a5e282c50489eb138e01cc0fb8367141a0aac2008039032100965118a5314d20404197810714da009420080398442173a013ca0f178629bc2fa8acc804b29ac5188a5303ee0d9c1558208800b00740138005004a12e406e82ad00ea00bc02083fb1812303c55f8073181900960488005804e007401c855d052a0cac63684b9053a01d401782d90082001418c82c5004a015420c83fb076e2e9452c804517c9009614785f30aee0164001808707f600fc4f5802514a501661fd80a5007e17bc014842b14a629b40398a6e8083109c10e8225065631b425c855d05a201841ff8c9304d60ef422e845502ce102c0db4039804e0074115803900820eb202ac087078501061fd83fd034a079c036807d14d500e60138427008208ac00e805500720ffc017847d07aa14e41688c930426196c22e835902ba016418a805f06061844614812d026e01b202fc087010a08d41fc8afc80b30a1c20584cf014203aa02ac061005d01060208027003a109c04f80c500aa073404283fb07fa06940f3806d04b60bb202ac42701d10106013801d084e0ffc15180ef014e0af406182d119260ef422e815d00820c5407580b70142059c0d581fb0335010602f806d026e04b42df884f06920732013c0550082009c00e805917e212e45d68bf700ea2fd45e58073156d01662ae829509720cac03a807880ab009c00e804100aa0874159855d052a01641fd80810c2e2afa040c21d056612e45d18aad048e01d45ee4059843a0acc2ae82950101015610e82b30aba0a5402a805906c60fec0448aaf012b0b241478c39054102261b1821d0566157414a81350c2e07e43028c290c0204dc03a89f680b3015425c832b07f60164037c1871599016655a89f9175600c404382ec80ab157414a84b906560fec5f08187154e10dc113807515a1) (q (ReplayFast.packedGroup 5 0xf441ae80f3171a2e440d18065004a2df40d7803a80230fe45c6400f801e039c14b80110652005c2b880d5041a004c1be401780220cac00280fd005605b41918157005d004e1ec801318fe01fc3054013803a004419580050081004610a809b042a188c0f68005052e00442b881fd040602ec00b815305660b04023807f024600740dd80650086157414a8617007d003e18f8011001e00d410a80a3087500460098207002215c433c80b302a6056412881a90175005e073804902fe18aa008c0e70256081c0088571077e0df41cc839b042a188c31581ed0356054c00b80bb07ea03dc1ed403b87f200aa01ac08d03d2188a015cb87006a2e6c01e8065008600c40158b810076021c17f8b8e807700d45cd803d00ca010c01c8b2f00762e3c03d802713ca2e7c57a8425009900ee01a8b9b007a0194021803105fd00d601e8065006a2e3c01d8b86806b00d45c3404d808600f4032820d0c621d6c0a68a4f0a5e0ad45ca403580562e04043803d00ca010c018803505b617f416580ad094208bc3cb8b9f173a2bd41ac83ec806b00d44f2800902f6293a01ac02b170200f40328043009a2e745c38035066615e2026c055149e01345cf806104c6010c01e806500ba044457a832d0a620b2c5c3405593ca2cbc006802b1702021c01e8065008600c425783e7049a2e52026cb2f170e00f4032802b1702021c02180ad00162792015cb8707ba00ac57a812b173e081c01e8065171e015c5ce8499008500ae5c38037165e279400583dd171e00f40328033005601345ce8cd9173500f601e8b2f006e038c5c78b81010e279407782bf00aa0acc527852f008501560a6805501e62cba032c06517160fe45c4406580be08cc593402189720084031c5e300b3016400040618152042c07c400180022c92021c04308c6007402fc0210169003e0b9800e8087010c54c4059808a00e202acb95029e293a029c3f915e5013e5c283f9170d01160228083010e2bc2022caeb010a2df2021c3f9153901061fe803d87f62e5201cc0390d2e00f201fc3fb170900f601c83fd07f601d45ca403987f62e5c1fd8b8507f62e4c1fd803917120fec1fe82c900762a6401880e103d62e3a01dc19908262a7201cc44100720ff41fd8b8d00762e5201cc3fd07f62e145ca8333043a0afc526800d097600a454c402f87fa0072015c36504e9009e16481850c0a182461b8c71051e15540ed401b83ee07d200bc2070416189411c4011840e0362003c15503fa0512002c0050796001400d801d000a001c01081dd002200e2003c02f000a00840088007084a0d0400b8087004d005e01e81c5002e00fc01883570056) (ReplayFast.packedGroup 4 0x270a001c043000e00ac010800d00ca000c07082cb02f6005c0d089e713c601240c1803701e218244ef801f0cc6006a003c00f000e002401d802a800f010400e80070046008400680650056010400e80430052007c056808707f204345bf402980420034032802b001e010c165802d025607641ac8797010e32b2007c00f005e00aa012c00f1491008e01180c68043013c006855d043a0cac1798021001e1e8416183a301aa026c0494021802e2e0c02784b916f60874159800d00ca2bb4010803307120e440eb801f0c1200940fb83eb012d005e00b8199009d005e00680650826010a006c00d008e0964006c00d171a005c1fd8b28802f005c006c029003a00341fd8b7f005200741fe84b9005500a601b805f005632b4006c05b001a017c0158087001a010c079814d084e0d04017852f0075003600e8087008600f4014800d07fa00fc01540018072000201ec03d010e0a8c01c403f8332092c21382db0072006401f844d088101260d0836513c20024525404781ca080418f82af06da03ac13f813f1899007e023805f003d011e5cc83fb166500f61fd8a4c80770fe44f1402f87f22932008c0110055004e01782b3002500d61fc8b92804b2dec0128aec8027003c009402f82ae182c142848b0095005e5c683f900be00aa009caf102ae))) (q (ReplayFast.packedGroup 3 0x277c008801d0042003403280430596003c0048025002a2dfa007c00300be000c007801f0012005c031400f8006017c00780070012005c0018021001a019402c80710842277c00c89e706660a04028400f801e002c00e801180be000a007c009002e01140038021001a01940568042801312e40014007802e00340328007005a292c004824b1651002600b8012800f000c010800d00ca097c0214003802e0044001802b000e014c010800d00ca009c01a4003800e01040068065003a043c003802b0042005c00680650006003c004816115e600dc02282eb08ce2bdc078801e801f05ec0174003800e0034032800302c2) (q (ReplayFast.packedGroup 1 0x19402182cb0012021c00080130016279c045800e8027001c00480870022000421080190005002e02182cb0062007400581ad001f178c00f40098012) (ReplayFast.packedGroup 0 0x50022001c0018021001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21250 : (runProg 6 (evenMask 217) (s21250,get4 s21250 0) p21250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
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
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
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
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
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
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h50 h69 h74 h75 h85 h98 h116 h118
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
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
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u67 := (R (R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81) u97 97)
  have u3 := (R u67 Z88 67)
  have u68 := (R u75 (R u67 (R u65 Z116 65) 67) 75)
  have u71 := (R u75 (R u67 (R u65 Z125 65) 67) 75)
  have u83 := (R u75 (R u67 (R u65 Z128 65) 67) 75)
  have u99 := (R u75 (R u67 (R u65 Z129 65) 67) 75)
  have good : Claims4 f s21250 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5694,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 Z1503 85),(R Z6861 u68 68),(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z7812,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3656⟩,⟨⟨(R Z405 u68 68),(R Z6002 u68 68),(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u98 Z1749 98),(R Z7079 u71 71),(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u50 Z2957 50),Z4734⟩,⟨⟨(R u75 Z769 75),(R Z6350 u83 83),(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R (R Z2107 u33 33) u57 57),Z7442,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,Z3151,Z5065⟩,⟨⟨(R u96 Z1242 96),Z6638,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2344,(R Z7585 u83 83),Z2344,Z2344⟩,Z3375,Z5284⟩⟩,⟨⟨⟨(R Z162 u3 3),Z5733,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u96 Z1546 96),(R Z6894 u71 71),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u113 (R u85 Z2720 85) 113),Z7852,(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩,Z3759⟩,⟨⟨(R u75 (R u67 Z546 67) 75),Z6076,(R u75 (R u67 Z546 67) 75),(R u75 (R u67 Z546 67) 75)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z7120 u71 71),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,(R Z2994 u114 114),Z4779⟩,⟨⟨Z920,(R Z6420 u83 83),Z920,Z920⟩,⟨(R u74 Z2172 74),(R Z7482 u118 118),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3184,Z5138⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z6704,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2388 112),(R Z7697 u99 99),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3445,Z5389⟩⟩,⟨⟨⟨Z287,Z5827,Z287,Z287⟩,⟨(R u32 Z1581 32),Z6955,(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2817,Z3832⟩,⟨⟨Z622,(R Z6142 u71 71),Z622,Z622⟩,⟨(R u98 Z1963 98),(R Z7154 u71 71),(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3035,Z4848⟩,⟨⟨(R u85 Z1070 85),Z6508,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u48 Z2248 48),Z7520,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3261,Z5185⟩,⟨⟨Z1369,(R (R Z6746 u68 68) u71 71),Z1369,Z1369⟩,⟨(R u112 Z2432 112),(R Z7724 u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3506,Z5560⟩⟩,⟨⟨⟨(R Z321 u3 3),Z5869,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u96 Z1643 96),Z7013,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R Z2865 u52 52),Z3869⟩,⟨⟨(R Z694 u10 10),Z6308,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u48 Z2044 48),(R Z7406 u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3075,Z4932⟩,⟨⟨Z1165,(R Z6592 u99 99),Z1165,Z1165⟩,⟨Z2311,Z7548,Z2311,Z2311⟩,Z3323,Z5236⟩,⟨⟨(R u32 Z1431 32),(R (R Z6811 u68 68) u83 83),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2479 112),(R (R Z7787 u99 99) u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3589,Z5624⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5700,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1510 85),(R (R Z6874 u68 68) u118 118),(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u116 Z2664 116),(R Z7823 u118 118),(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z3666⟩,⟨⟨(R u74 Z497 74),(R Z6022 u68 68),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R Z7087 u71 71),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,(R u50 Z2961 50),Z4746⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6370,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2121,(R (R Z7456 u99 99) u118 118),Z2121,Z2121⟩,Z3155,Z5069⟩,⟨⟨Z1255,Z6648,Z1255,Z1255⟩,⟨(R u48 Z2349 48),(R (R Z7607 u83 83) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3388,Z5289⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5743,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1557 96),Z6932,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u50 Z2745 50),Z3763⟩,⟨⟨(R u75 (R u67 Z556 67) 75),Z6098,(R u75 (R u67 Z556 67) 75),(R u75 (R u67 Z556 67) 75)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z7125 u71 71),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z2999,Z4783⟩,⟨⟨Z941,(R Z6436 u83 83),Z941,Z941⟩,⟨(R u98 (R u74 Z2180 74) 98),(R Z7494 u83 83),(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,Z3211,Z5142⟩,⟨⟨(R u74 Z1336 74),(R Z6720 u68 68),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u48 Z2403 48),(R Z7702 u99 99),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3456,Z5480⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5831,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1602 96),(R Z6960 u83 83),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2823,Z3856⟩,⟨⟨Z633,(R Z6154 u71 71),Z633,Z633⟩,⟨Z1989,(R (R Z7164 u71 71) u118 118),Z1989,Z1989⟩,Z3044,Z4878⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z6520,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u48 Z2259 48),(R (R Z7534 u99 99) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u48 (R u32 Z3280 32) 48),Z5203⟩,⟨⟨(R Z1383 u11 11),(R Z6790 u68 68),(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u48 Z2457 48),Z7731,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3514,Z5565⟩⟩,⟨⟨⟨Z354,(R Z5883 u71 71),Z354,Z354⟩,⟨(R u96 Z1647 96),(R Z7027 u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2921 113),Z3874⟩,⟨⟨(R u74 Z715 74),Z6320,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u48 Z2050 48),Z7410,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3101,Z5001⟩,⟨⟨(R u85 Z1189 85),Z6602,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2315,(R Z7557 u118 118),Z2315,Z2315⟩,Z3327,Z5257⟩,⟨⟨(R u96 Z1446 96),(R Z6832 u68 68),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2483 112),(R Z7791 u99 99),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3616,Z5658⟩⟩⟩,⟨⟨⟨⟨Z153,Z5705,Z153,Z153⟩,⟨(R u32 Z1520 32),(R Z6878 u68 68),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u116 Z2674 116),Z7827,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3699⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z6042,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7092 u71 71),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2965,Z4760⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6388,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z2134 u73 73) u97 97),Z7461,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3163,Z5077⟩,⟨⟨(R (R Z1279 u17 17) u57 57),(R Z6680 u118 118),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u48 Z2360 48),(R Z7617 u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3397,Z5303⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5801,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1561 96),(R Z6941 u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2795,Z3823⟩,⟨⟨(R (R Z588 u10 10) u11 11),(R (R Z6118 u71 71) u83 83),(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7142 u71 71) u99 99),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z3018,Z4798⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6444 u83 83),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z2200,(R Z7499 u83 83),Z2200,Z2200⟩,Z3234,Z5146⟩,⟨⟨(R u74 Z1343 74),(R Z6729 u68 68),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u48 Z2408 48),Z7708,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3467,Z5524⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5836,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1606 96),Z6985,(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2832,Z3860⟩,⟨⟨Z660,(R Z6162 u71 71),Z660,Z660⟩,⟨Z2017,(R Z7168 u71 71),Z2017,Z2017⟩,Z3049,Z4900⟩,⟨⟨(R u85 Z1122 85),Z6528,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u112 Z2273 112),(R Z7538 u99 99),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u112 (R u96 Z3306 96) 112),Z5224⟩,⟨⟨(R Z1408 u83 83),(R (R Z6797 u68 68) u99 99),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u48 Z2467 48),(R Z7773 u99 99),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3557,Z5577⟩⟩,⟨⟨⟨Z360,(R (R Z5958 u68 68) u71 71),Z360,Z360⟩,⟨(R u96 Z1651 96),Z7031,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u113 Z2930 113),Z3879⟩,⟨⟨Z739,(R Z6332 u118 118),Z739,Z739⟩,⟨(R u112 Z2065 112),(R Z7416 u83 83),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3115,Z5057⟩,⟨⟨(R u32 Z1216 32),Z6613,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2336,Z7562,Z2336,Z2336⟩,Z3335,Z5261⟩,⟨⟨Z1466,(R (R Z6849 u68 68) u99 99),Z1466,Z1466⟩,⟨(R u113 Z2511 113),Z7799,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3620,Z5680⟩⟩⟩,⟨⟨⟨⟨Z158,Z5726,Z158,Z158⟩,⟨(R u32 Z1532 32),(R Z6886 u71 71),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z7843 u118 118),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z3706⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z6066 u99 99),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u116 (R u98 Z1856 98) 116),(R (R (R Z7102 u71 71) u83 83) u118 118),(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,Z2984,Z4771⟩,⟨⟨Z897,Z6400,Z897,Z897⟩,⟨(R u98 Z2164 98),(R Z7469 u118 118),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3175,Z5104⟩,⟨⟨Z1293,Z6692,Z1293,Z1293⟩,⟨(R u112 Z2375 112),(R (R Z7626 u83 83) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3436,Z5309⟩⟩,⟨⟨⟨Z262,Z5823,Z262,Z262⟩,⟨(R u32 Z1576 32),Z6948,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R (R Z2810 u51 51) u53 53),Z3828⟩,⟨⟨Z618,(R (R Z6134 u71 71) u99 99),Z618,Z618⟩,⟨(R Z1950 u34 34),(R (R Z7147 u71 71) u118 118),(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z3028,Z4823⟩,⟨⟨(R Z1015 u52 52),(R Z6500 u99 99),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u75 Z2231 75),Z7515,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3254,Z5167⟩,⟨⟨(R u74 Z1353 74),(R (R Z6740 u68 68) u71 71),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2428 112),Z7714,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3500,Z5534⟩⟩,⟨⟨⟨Z310,Z5856,Z310,Z310⟩,⟨(R u32 Z1628 32),(R (R Z7004 u99 99) u118 118),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2837,Z3864⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z6294,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z2028 u71 71) u99 99),Z7400,(R (R Z2028 u71 71) u99 99),(R (R Z2028 u71 71) u99 99)⟩,Z3055,Z4910⟩,⟨⟨(R u85 Z1129 85),(R Z6576 u99 99),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2295,Z7543,Z2295,Z2295⟩,Z3319,Z5231⟩,⟨⟨(R u32 Z1424 32),(R Z6803 u68 68),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2474 112),(R Z7778 u99 99),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3564,Z5585⟩⟩,⟨⟨⟨Z379,(R Z5986 u68 68),Z379,Z379⟩,⟨(R u96 Z1655 96),(R (R Z7069 u71 71) u83 83),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u113 Z2937 113),Z3884⟩,⟨⟨(R Z749 u11 11),Z6340,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u112 Z2074 112),(R Z7435 u99 99),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3132,Z5061⟩,⟨⟨(R u96 Z1229 96),Z6624,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2340,Z7566,Z2340,Z2340⟩,Z3352,Z5265⟩,⟨⟨(R Z1488 u21 21),(R (R Z6855 u68 68) u99 99),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7808 u118 118),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3647,Z5684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5696,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1506 85),(R (R Z6864 u68 68) u118 118),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u113 Z2612 113),Z7813,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3660⟩,⟨⟨(R u1 Z423 1),(R (R Z6012 u68 68) u118 118),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R Z7082 u71 71) u83 83),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,Z2958,Z4735⟩,⟨⟨(R Z774 u71 71),Z6358,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R (R Z2108 u33 33) u57 57),Z7443,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,Z3152,Z5066⟩,⟨⟨(R u96 Z1244 96),Z6640,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2345,(R (R Z7598 u83 83) u99 99),Z2345,Z2345⟩,Z3380,Z5286⟩⟩,⟨⟨⟨(R Z163 u3 3),Z5738,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u96 Z1547 96),(R (R Z6896 u71 71) u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 Z2724 113),Z3760⟩,⟨⟨(R u75 (R u67 Z547 67) 75),(R Z6084 u118 118),(R u75 (R u67 Z547 67) 75),(R u75 (R u67 Z547 67) 75)⟩,⟨(R Z1893 u33 33),(R Z7121 u71 71),(R Z1893 u33 33),(R Z1893 u33 33)⟩,(R Z2996 u114 114),Z4780⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6422 u83 83),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u98 Z2176 98),(R Z7490 u83 83),(R u98 Z2176 98),(R u98 Z2176 98)⟩,(R Z3206 u118 118),Z5139⟩,⟨⟨Z1307,Z6708,Z1307,Z1307⟩,⟨(R u112 Z2389 112),(R Z7698 u99 99),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3446,Z5396⟩⟩,⟨⟨⟨Z289,Z5828,Z289,Z289⟩,⟨(R u32 Z1582 32),Z6956,(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2818,Z3852⟩,⟨⟨Z627,(R Z6144 u71 71),Z627,Z627⟩,⟨(R Z1974 u118 118),(R Z7155 u71 71),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3037,Z4854⟩,⟨⟨(R u85 Z1083 85),(R Z6514 u118 118),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u48 Z2249 48),Z7521,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3262,Z5186⟩,⟨⟨Z1371,(R (R Z6780 u68 68) u83 83),Z1371,Z1371⟩,⟨(R u112 Z2433 112),(R Z7726 u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3508,Z5561⟩⟩,⟨⟨⟨(R Z322 u3 3),Z5870,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1644 96),(R Z7017 u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R Z2866 u52 52),Z3870⟩,⟨⟨Z695,(R Z6314 u99 99),Z695,Z695⟩,⟨(R u48 Z2045 48),Z7407,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z3077 u52 52),Z4941⟩,⟨⟨Z1167,(R Z6596 u99 99),Z1167,Z1167⟩,⟨Z2312,Z7549,Z2312,Z2312⟩,Z3324,Z5242⟩,⟨⟨(R u32 Z1432 32),(R (R (R Z6813 u68 68) u83 83) u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2480 112),(R (R Z7788 u99 99) u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3613,Z5629⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5701,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1511,(R (R Z6875 u68 68) u118 118),Z1511,Z1511⟩,⟨(R u116 Z2671 116),(R Z7824 u118 118),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3668⟩,⟨⟨(R u74 Z498 74),(R Z6024 u68 68),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1770,(R Z7088 u71 71),Z1770,Z1770⟩,Z2962,Z4751⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6374,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z2130 u97 97),(R Z7458 u99 99),(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3156,Z5070⟩,⟨⟨(R Z1275 u17 17),Z6652,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨(R u48 Z2350 48),(R Z7609 u83 83),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3393,Z5291⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5744,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1558 96),(R Z6933 u83 83),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2748,Z3764⟩,⟨⟨(R u75 (R u67 Z558 67) 75),Z6100,(R u75 (R u67 Z558 67) 75),(R u75 (R u67 Z558 67) 75)⟩,⟨Z1899,(R (R Z7137 u71 71) u99 99),Z1899,Z1899⟩,Z3005,Z4788⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z6438 u83 83),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u98 (R u74 Z2182 74) 98),(R (R Z7496 u83 83) u118 118),(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,Z3222,Z5143⟩,⟨⟨(R u74 Z1339 74),(R (R Z6722 u68 68) u99 99),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2404 48),(R Z7704 u99 99),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3460,Z5501⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5833,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1603 96),(R Z6964 u83 83),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2828,Z3857⟩,⟨⟨Z634,(R Z6156 u71 71),Z634,Z634⟩,⟨Z1990,(R (R Z7165 u71 71) u118 118),Z1990,Z1990⟩,Z3046,Z4880⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z6522,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u48 Z2260 48),(R Z7535 u99 99),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u48 (R u32 Z3283 32) 48),Z5205⟩,⟨⟨(R u75 Z1389 75),(R Z6792 u68 68),(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R u48 Z2458 48),(R Z7769 u99 99),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3515,Z5571⟩⟩,⟨⟨⟨Z356,Z5938,Z356,Z356⟩,⟨(R u96 Z1648 96),(R Z7028 u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2924 113),Z3875⟩,⟨⟨Z721,Z6322,Z721,Z721⟩,⟨(R u112 Z2058 112),(R Z7412 u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3105,Z5007⟩,⟨⟨(R (R Z1199 u71 71) u83 83),Z6604,(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,⟨Z2326,(R Z7559 u118 118),Z2326,Z2326⟩,Z3328,Z5258⟩,⟨⟨(R u96 Z1450 96),(R (R Z6834 u68 68) u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2484 112),(R Z7794 u99 99),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3617,Z5661⟩⟩⟩,⟨⟨⟨⟨Z154,Z5706,Z154,Z154⟩,⟨(R u32 Z1522 32),(R Z6879 u68 68),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u116 (R Z2675 u114 114) 116),Z7828,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z3701⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z6050 u83 83),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7093 u71 71),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u50 Z2966 50),Z4763⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6392,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7463 u118 118),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3164,Z5083⟩,⟨⟨(R (R Z1280 u17 17) u57 57),(R Z6684 u118 118),(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u48 Z2361 48),(R (R Z7623 u83 83) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3399,Z5304⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5813,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1573 32),Z6943,(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2796,Z3824⟩,⟨⟨(R Z590 u11 11),(R (R Z6120 u71 71) u83 83),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1924,(R (R Z7143 u71 71) u99 99),Z1924,Z1924⟩,(R (R Z3023 u51 51) u57 57),Z4818⟩,⟨⟨Z989,(R Z6446 u83 83),Z989,Z989⟩,⟨Z2203,(R Z7500 u83 83),Z2203,Z2203⟩,Z3235,Z5147⟩,⟨⟨(R u74 Z1347 74),(R (R Z6734 u68 68) u71 71),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2409 48),Z7709,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3488,Z5526⟩⟩,⟨⟨⟨Z303,Z5837,Z303,Z303⟩,⟨(R u96 Z1607 96),(R Z6987 u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2833,Z3861⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z6164 u71 71),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R Z2024 u99 99),(R Z7170 u71 71),(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z3050,Z4903⟩,⟨⟨(R u85 Z1124 85),Z6530,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u112 Z2279 112),Z7539,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u112 (R u96 Z3309 96) 112),Z5225⟩,⟨⟨(R u32 Z1414 32),(R Z6799 u68 68),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2471 48),(R Z7774 u99 99),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3559,Z5580⟩⟩,⟨⟨⟨Z372,(R Z5970 u68 68),Z372,Z372⟩,⟨(R u96 Z1652 96),Z7034,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2933 113),Z3880⟩,⟨⟨Z740,Z6334,Z740,Z740⟩,⟨(R u112 Z2067 112),(R (R Z7418 u83 83) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3121,Z5058⟩,⟨⟨(R u32 Z1218 32),Z6616,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2337,Z7563,Z2337,Z2337⟩,Z3337,Z5262⟩,⟨⟨Z1476,(R (R (R Z6851 u68 68) u99 99) u118 118),Z1476,Z1476⟩,⟨(R u113 Z2512 113),Z7800,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3642,Z5681⟩⟩⟩,⟨⟨⟨⟨Z159,Z5727,Z159,Z159⟩,⟨(R u32 Z1533 32),(R Z6887 u71 71),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z7845 u118 118),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3708⟩,⟨⟨(R u75 (R u67 Z543 67) 75),(R Z6068 u99 99),(R u75 (R u67 Z543 67) 75),(R u75 (R u67 Z543 67) 75)⟩,⟨(R u116 (R u98 Z1858 98) 116),(R (R Z7103 u71 71) u83 83),(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,Z2985,Z4772⟩,⟨⟨(R u50 Z898 50),(R Z6406 u83 83),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u98 Z2167 98),(R Z7479 u118 118),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3176,Z5110⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z6694,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2376 112),(R Z7627 u83 83),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3437,Z5332⟩⟩,⟨⟨⟨Z268,Z5824,Z268,Z268⟩,⟨(R u32 Z1578 32),(R Z6950 u99 99),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R Z2812 u51 51),Z3829⟩,⟨⟨Z619,(R (R Z6136 u71 71) u99 99),Z619,Z619⟩,⟨(R u98 Z1951 98),(R Z7149 u71 71),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z3029,Z4824⟩,⟨⟨(R u116 Z1028 116),Z6502,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u75 Z2234 75),(R Z7517 u118 118),(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3255,Z5178⟩,⟨⟨Z1355,(R (R (R Z6743 u68 68) u71 71) u118 118),Z1355,Z1355⟩,⟨(R u112 Z2429 112),Z7715,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3501,Z5537⟩⟩,⟨⟨⟨Z314,Z5857,Z314,Z314⟩,⟨(R u32 Z1629 32),(R Z7006 u99 99),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2838,Z3866⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z6298 u83 83),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R (R Z2029 u71 71) u99 99),(R Z7402 u99 99),(R (R Z2029 u71 71) u99 99),(R (R Z2029 u71 71) u99 99)⟩,Z3056,Z4916⟩,⟨⟨(R Z1147 u118 118),(R (R Z6584 u99 99) u118 118),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2304,Z7544,Z2304,Z2304⟩,Z3320,Z5232⟩,⟨⟨(R u32 Z1425 32),(R Z6804 u68 68),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2475 112),(R Z7779 u99 99),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3566,Z5586⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u71 71),(R (R Z5994 u68 68) u99 99),(R (R Z401 u68 68) u71 71),(R (R Z401 u68 68) u71 71)⟩,⟨(R u96 Z1656 96),(R Z7071 u71 71),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u113 Z2939 113),Z3885⟩,⟨⟨(R u75 Z762 75),Z6342,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z2083,Z7436,Z2083,Z2083⟩,Z3133,Z5062⟩,⟨⟨(R u96 Z1232 96),Z6628,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2341,(R (R Z7579 u83 83) u99 99),Z2341,Z2341⟩,Z3357,Z5266⟩,⟨⟨(R u85 Z1497 85),(R Z6856 u68 68),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7809 u118 118),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3649,Z5685⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5697,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u85 Z1507 85),(R Z6866 u68 68),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u116 Z2660 116),Z7815,(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z3663⟩,⟨⟨(R u1 Z424 1),(R Z6014 u68 68),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R Z7084 u71 71),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,Z2959,Z4740⟩,⟨⟨Z777,(R Z6366 u99 99),Z777,Z777⟩,⟨(R (R Z2109 u33 33) u57 57),(R Z7453 u99 99),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,Z3153,Z5067⟩,⟨⟨(R u96 Z1245 96),Z6642,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2346,(R (R (R Z7600 u83 83) u99 99) u118 118),Z2346,Z2346⟩,Z3384,Z5287⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5741,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u96 Z1549 96),(R Z6898 u71 71),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 (R u85 Z2725 85) 113),Z3761⟩,⟨⟨(R u75 Z548 75),Z6092,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z7123 u71 71) u118 118),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,(R Z2997 u114 114),Z4781⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z6424 u83 83),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u98 (R u74 Z2177 74) 98),(R (R Z7492 u83 83) u99 99),(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,(R Z3208 u118 118),Z5140⟩,⟨⟨Z1316,Z6710,Z1316,Z1316⟩,⟨(R u112 Z2390 112),(R (R Z7700 u99 99) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3452,Z5453⟩⟩,⟨⟨⟨Z293,Z5829,Z293,Z293⟩,⟨(R u96 Z1599 96),Z6957,(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2821,Z3854⟩,⟨⟨Z628,(R (R Z6150 u71 71) u118 118),Z628,Z628⟩,⟨Z1977,(R Z7156 u71 71),Z1977,Z1977⟩,Z3038,Z4875⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z6516 u118 118),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u48 Z2254 48),(R Z7531 u99 99),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3264,Z5189⟩,⟨⟨Z1375,(R Z6785 u68 68),Z1375,Z1375⟩,⟨(R u112 Z2435 112),Z7727,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3510,Z5563⟩⟩,⟨⟨⟨(R Z323 u3 3),Z5871,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1645 96),Z7019,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u116 Z2872 116),Z3871⟩,⟨⟨(R Z697 u10 10),(R Z6316 u99 99),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u48 Z2047 48),Z7408,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3078 u52 52),Z4947⟩,⟨⟨(R Z1172 u21 21),(R Z6598 u99 99),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2313,Z7550,Z2313,Z2313⟩,Z3325,Z5253⟩,⟨⟨(R u96 Z1440 96),(R (R Z6815 u68 68) u83 83),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2481 112),(R (R Z7789 u99 99) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3614,Z5641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5702,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1512 85),(R (R Z6876 u68 68) u118 118),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u116 Z2672 116),(R Z7825 u118 118),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3670⟩,⟨⟨(R u74 Z501 74),(R Z6026 u68 68),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z7090 u71 71) u118 118),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R u50 Z2963 50),Z4752⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6384 u118 118),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z7459 u99 99),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3157,Z5071⟩,⟨⟨(R (R Z1276 u17 17) u57 57),(R Z6676 u118 118),(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u48 Z2351 48),(R (R Z7613 u83 83) u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3394,Z5293⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5745,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1559 96),Z6935,(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2749,Z3820⟩,⟨⟨(R u75 (R Z561 u73 73) 75),(R Z6110 u71 71),(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z7138 u71 71) u99 99),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z3006,Z4794⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6440 u83 83),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z2189,(R Z7497 u83 83),Z2189,Z2189⟩,Z3228,Z5144⟩,⟨⟨(R u74 Z1341 74),(R Z6724 u68 68),(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2405 48),Z7705,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3462,Z5505⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5834,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1604 96),(R (R Z6966 u83 83) u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2830,Z3858⟩,⟨⟨Z643,(R Z6158 u71 71),Z643,Z643⟩,⟨Z1993,(R (R Z7166 u71 71) u118 118),Z1993,Z1993⟩,Z3047,Z4882⟩,⟨⟨Z1095,Z6524,Z1095,Z1095⟩,⟨(R u48 Z2261 48),(R Z7536 u99 99),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u48 (R u32 Z3284 32) 48),Z5211⟩,⟨⟨(R u75 Z1398 75),(R (R Z6793 u68 68) u83 83),(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R u48 Z2461 48),(R (R Z7771 u99 99) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3536,Z5574⟩⟩,⟨⟨⟨Z357,Z5951,Z357,Z357⟩,⟨(R u96 Z1649 96),(R Z7029 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2927 113),Z3877⟩,⟨⟨Z724,Z6324,Z724,Z724⟩,⟨(R u112 Z2061 112),(R (R Z7414 u83 83) u99 99),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3108,Z5028⟩,⟨⟨(R u32 Z1209 32),(R Z6610 u118 118),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2332,(R Z7560 u118 118),Z2332,Z2332⟩,Z3331,Z5259⟩,⟨⟨(R u96 Z1451 96),(R Z6836 u68 68),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2485 112),(R Z7795 u99 99),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3618,Z5671⟩⟩⟩,⟨⟨⟨⟨Z156,Z5707,Z156,Z156⟩,⟨(R u32 Z1523 32),(R Z6881 u68 68),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u116 (R Z2676 u114 114) 116),Z7830,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z3703⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R Z6052 u83 83),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1818,(R Z7094 u71 71),Z1818,Z1818⟩,Z2978,Z4768⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6394,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2136,Z7465,Z2136,Z2136⟩,Z3165,Z5097⟩,⟨⟨Z1281,(R Z6686 u118 118),Z1281,Z1281⟩,⟨(R u48 Z2362 48),(R (R Z7624 u83 83) u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3433,Z5305⟩⟩,⟨⟨⟨Z247,Z5815,Z247,Z247⟩,⟨(R u32 Z1574 32),Z6944,(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2797,Z3825⟩,⟨⟨(R Z591 u10 10),(R Z6126 u71 71),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1934,(R (R Z7144 u71 71) u99 99),Z1934,Z1934⟩,(R (R Z3025 u51 51) u57 57),Z4820⟩,⟨⟨Z990,(R Z6448 u83 83),Z990,Z990⟩,⟨(R u75 Z2225 75),(R Z7513 u99 99),(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3248,Z5152⟩,⟨⟨(R u74 Z1350 74),(R (R Z6737 u68 68) u71 71),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2410 48),Z7710,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3495,Z5529⟩⟩,⟨⟨⟨Z308,Z5849,Z308,Z308⟩,⟨(R u96 Z1608 96),Z6989,(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2834,Z3862⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z6166 u71 71),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R (R Z2025 u71 71) u99 99),(R Z7171 u71 71),(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,Z3051,Z4904⟩,⟨⟨(R u85 Z1126 85),Z6532,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u112 Z2285 112),(R Z7541 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u112 (R u96 Z3310 96) 112),Z5227⟩,⟨⟨(R u32 Z1419 32),(R (R Z6801 u68 68) u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2472 112),(R Z7775 u99 99),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3560,Z5581⟩⟩,⟨⟨⟨Z377,(R (R Z5978 u68 68) u83 83),Z377,Z377⟩,⟨(R u96 Z1653 96),Z7035,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u113 Z2934 113),Z3881⟩,⟨⟨(R Z746 u11 11),Z6336,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u112 Z2070 112),(R Z7420 u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R Z3130 u53 53) u57 57),Z5059⟩,⟨⟨(R u32 Z1219 32),Z6617,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2338,Z7564,Z2338,Z2338⟩,Z3339,Z5263⟩,⟨⟨Z1482,(R (R Z6853 u68 68) u99 99),Z1482,Z1482⟩,⟨(R u113 Z2515 113),Z7801,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3644,Z5682⟩⟩⟩,⟨⟨⟨⟨Z160,Z5730,Z160,Z160⟩,⟨(R u32 Z1534 32),(R Z6890 u71 71),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u113 Z2718 113),(R Z7846 u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3756⟩,⟨⟨(R u75 Z544 75),Z6070,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1871,(R (R Z7104 u71 71) u83 83),Z1871,Z1871⟩,Z2988,Z4773⟩,⟨⟨(R u50 Z899 50),(R Z6408 u83 83),(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u98 Z2170 98),(R Z7480 u118 118),(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3181,Z5127⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z6696,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2377 112),(R Z7630 u83 83),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3439,Z5362⟩⟩,⟨⟨⟨Z269,Z5825,Z269,Z269⟩,⟨(R u32 Z1579 32),Z6952,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R Z2813 u51 51) u53 53),Z3830⟩,⟨⟨Z620,(R Z6138 u71 71),Z620,Z620⟩,⟨(R u98 Z1955 98),(R Z7150 u71 71),(R u98 Z1955 98),(R u98 Z1955 98)⟩,Z3031,Z4825⟩,⟨⟨(R u116 Z1030 116),Z6504,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z2236 u99 99),Z7518,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3258,Z5183⟩,⟨⟨Z1360,(R (R Z6744 u68 68) u71 71),Z1360,Z1360⟩,⟨(R u112 Z2430 112),Z7716,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3503,Z5540⟩⟩,⟨⟨⟨Z316,Z5859,Z316,Z316⟩,⟨(R u32 Z1636 32),Z7009,(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2839,Z3867⟩,⟨⟨Z671,(R Z6300 u83 83),Z671,Z671⟩,⟨(R u48 Z2039 48),Z7403,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3073 u52 52),Z4921⟩,⟨⟨Z1148,(R Z6588 u99 99),Z1148,Z1148⟩,⟨Z2305,Z7545,Z2305,Z2305⟩,Z3321,Z5233⟩,⟨⟨(R u32 Z1426 32),(R Z6805 u68 68),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2476 112),(R Z7780 u99 99),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3572,Z5597⟩⟩,⟨⟨⟨(R Z403 u71 71),(R (R Z5996 u68 68) u99 99),(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u96 Z1657 96),(R (R Z7073 u71 71) u99 99),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2942,Z3886⟩,⟨⟨(R u75 Z763 75),Z6346,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z2084,(R Z7439 u118 118),Z2084,Z2084⟩,Z3140,Z5063⟩,⟨⟨(R u96 Z1238 96),(R Z6634 u118 118),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2342,(R Z7581 u83 83),Z2342,Z2342⟩,Z3372,Z5267⟩,⟨⟨(R u85 Z1500 85),(R (R Z6858 u68 68) u118 118),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7810 u118 118),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3651,Z5686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),Z5699,(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33),(R (R (R (R u1 Z18 1) u3 3) u17 17) u33 33)⟩,⟨(R u85 Z1509 85),(R Z6867 u68 68),(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u116 Z2662 116),Z7816,(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z3665⟩,⟨⟨(R u1 Z426 1),(R Z6020 u68 68),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R Z7086 u71 71) u99 99),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,(R u50 Z2960 50),Z4743⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6368 u99 99),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2110,(R Z7454 u99 99),Z2110,Z2110⟩,Z3154,Z5068⟩,⟨⟨Z1254,Z6644,Z1254,Z1254⟩,⟨Z2347,(R (R Z7602 u83 83) u99 99),Z2347,Z2347⟩,Z3385,Z5288⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5742,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u96 Z1556 96),(R Z6899 u71 71),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 (R u85 Z2726 85) 113),Z3762⟩,⟨⟨(R u75 (R u67 Z555 67) 75),Z6094,(R u75 (R u67 Z555 67) 75),(R u75 (R u67 Z555 67) 75)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z7124 u71 71),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,(R Z2998 u114 114),Z4782⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z6432 u83 83) u118 118),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u98 Z2179 98),(R Z7493 u83 83),(R u98 Z2179 98),(R u98 Z2179 98)⟩,(R Z3210 u118 118),Z5141⟩,⟨⟨(R Z1333 u10 10),Z6712,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2402 48),(R Z7701 u99 99),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3454,Z5459⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5830,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1600 96),Z6958,(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2822,Z3855⟩,⟨⟨Z631,(R (R Z6152 u71 71) u118 118),Z631,Z631⟩,⟨Z1984,(R (R Z7163 u71 71) u118 118),Z1984,Z1984⟩,Z3042,Z4877⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z6518,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u48 Z2255 48),(R Z7532 u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u48 (R u32 Z3274 32) 48),Z5197⟩,⟨⟨Z1378,(R (R Z6788 u68 68) u118 118),Z1378,Z1378⟩,⟨(R u112 Z2437 112),Z7730,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3512,Z5564⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5872,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1646 96),Z7020,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R Z2890 u118 118),Z3872⟩,⟨⟨(R u74 Z702 74),Z6318,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u48 Z2048 48),Z7409,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u116 Z3080 116),Z4971⟩,⟨⟨(R u85 Z1178 85),(R Z6600 u99 99),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2314,Z7551,Z2314,Z2314⟩,Z3326,Z5255⟩,⟨⟨(R u96 Z1444 96),(R (R Z6816 u68 68) u83 83),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2482 112),(R (R Z7790 u99 99) u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3615,Z5649⟩⟩⟩,⟨⟨⟨⟨Z152,Z5704,Z152,Z152⟩,⟨Z1515,(R (R Z6877 u68 68) u118 118),Z1515,Z1515⟩,⟨(R u116 Z2673 116),(R Z7826 u118 118),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3672⟩,⟨⟨(R u74 Z504 74),(R Z6030 u71 71),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7091 u71 71),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u50 Z2964 50),Z4757⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6386,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7460 u99 99),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3158,Z5072⟩,⟨⟨(R (R Z1278 u17 17) u57 57),(R Z6678 u118 118),(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u48 Z2352 48),(R Z7615 u83 83),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3395,Z5298⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5746,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1560 96),(R Z6937 u99 99),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2787,Z3821⟩,⟨⟨Z565,(R Z6114 u71 71),Z565,Z565⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R (R Z7140 u71 71) u99 99) u118 118),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z3009,Z4796⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6442 u83 83),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2191,(R Z7498 u83 83),Z2191,Z2191⟩,Z3233,Z5145⟩,⟨⟨Z1342,(R (R Z6726 u68 68) u118 118),Z1342,Z1342⟩,⟨(R u48 Z2407 48),(R Z7707 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3463,Z5513⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5835,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1605 96),(R Z6968 u83 83),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2831,Z3859⟩,⟨⟨Z644,(R Z6160 u71 71),Z644,Z644⟩,⟨Z1996,(R Z7167 u71 71),Z1996,Z1996⟩,Z3048,Z4889⟩,⟨⟨Z1114,Z6526,Z1114,Z1114⟩,⟨(R u112 Z2269 112),(R Z7537 u99 99),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u112 (R u96 Z3300 96) 112),Z5217⟩,⟨⟨(R u75 Z1402 75),(R Z6795 u68 68),(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u48 Z2466 48),(R Z7772 u99 99),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3555,Z5576⟩⟩,⟨⟨⟨Z359,(R Z5956 u68 68),Z359,Z359⟩,⟨(R u96 Z1650 96),(R Z7030 u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2928 113),Z3878⟩,⟨⟨Z738,(R Z6330 u118 118),Z738,Z738⟩,⟨(R u112 Z2064 112),(R Z7415 u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3109,Z5053⟩,⟨⟨(R u32 Z1215 32),(R Z6612 u118 118),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2335,Z7561,Z2335,Z2335⟩,Z3333,Z5260⟩,⟨⟨(R u96 Z1452 96),(R (R Z6848 u68 68) u99 99),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2487 112),(R Z7798 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3619,Z5679⟩⟩⟩,⟨⟨⟨⟨Z157,Z5712,Z157,Z157⟩,⟨(R u32 Z1531 32),(R Z6882 u68 68),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u116 (R Z2677 u114 114) 116),Z7831,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z3704⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z6058,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R (R Z1844 u34 34) u52 52),(R (R Z7099 u71 71) u83 83),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,Z2979,Z4770⟩,⟨⟨Z883,Z6398,Z883,Z883⟩,⟨(R (R Z2162 u10 10) u34 34),Z7466,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,Z3166,Z5103⟩,⟨⟨Z1284,(R Z6688 u118 118),Z1284,Z1284⟩,⟨(R u48 Z2364 48),(R (R Z7625 u83 83) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3434,Z5306⟩⟩,⟨⟨⟨Z261,Z5816,Z261,Z261⟩,⟨(R u32 Z1575 32),(R Z6946 u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2807,Z3827⟩,⟨⟨(R u75 (R u74 Z594 74) 75),(R Z6128 u71 71),(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R Z1946 u34 34),(R Z7145 u71 71),(R Z1946 u34 34),(R Z1946 u34 34)⟩,Z3026,Z4822⟩,⟨⟨Z992,(R Z6498 u99 99),Z992,Z992⟩,⟨(R u75 Z2228 75),Z7514,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3253,Z5164⟩,⟨⟨(R u74 Z1352 74),(R (R (R Z6739 u68 68) u71 71) u99 99),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2411 48),(R Z7713 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3498,Z5531⟩⟩,⟨⟨⟨Z309,Z5855,Z309,Z309⟩,⟨Z1624,Z6990,Z1624,Z1624⟩,Z2835,Z3863⟩,⟨⟨(R Z668 u69 69),(R Z6168 u71 71),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R Z2026 u71 71) u99 99),(R Z7398 u83 83),(R (R Z2026 u71 71) u99 99),(R (R Z2026 u71 71) u99 99)⟩,Z3052,Z4905⟩,⟨⟨(R u85 Z1127 85),(R Z6572 u99 99),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u112 Z2286 112),Z7542,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3317,Z5230⟩,⟨⟨(R u32 Z1420 32),(R Z6802 u68 68),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2473 112),(R (R Z7777 u99 99) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3561,Z5584⟩⟩,⟨⟨⟨Z378,(R (R Z5980 u68 68) u83 83),Z378,Z378⟩,⟨(R u96 Z1654 96),(R Z7068 u71 71),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u113 Z2936 113),Z3883⟩,⟨⟨(R Z747 u11 11),Z6338,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u112 Z2071 112),(R Z7421 u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R Z3131 u53 53) u57 57),Z5060⟩,⟨⟨(R u32 Z1221 32),Z6622,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2339,Z7565,Z2339,Z2339⟩,Z3351,Z5264⟩,⟨⟨Z1485,(R (R Z6854 u68 68) u99 99),Z1485,Z1485⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z7802,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3645,Z5683⟩⟩⟩,⟨⟨⟨⟨Z161,Z5731,Z161,Z161⟩,⟨(R u32 Z1535 32),(R (R Z6892 u71 71) u99 99),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u113 Z2719 113),(R Z7847 u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3758⟩,⟨⟨(R u75 Z545 75),Z6074,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1886,(R (R Z7119 u71 71) u99 99),Z1886,Z1886⟩,(R Z2993 u114 114),Z4776⟩,⟨⟨(R Z904 u17 17),(R (R Z6416 u83 83) u99 99),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u98 (R u74 Z2171 74) 98),(R Z7481 u118 118),(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,Z3182,Z5137⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z6700,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2385 112),(R Z7631 u83 83),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3443,Z5368⟩⟩,⟨⟨⟨Z270,Z5826,Z270,Z270⟩,⟨(R u32 Z1580 32),(R Z6954 u118 118),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2815,Z3831⟩,⟨⟨Z621,(R Z6140 u71 71),Z621,Z621⟩,⟨(R u98 Z1957 98),(R (R Z7153 u71 71) u118 118),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3032,Z4846⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z6506,(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨(R u48 Z2247 48),Z7519,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3260,Z5184⟩,⟨⟨Z1362,(R (R Z6745 u68 68) u71 71),Z1362,Z1362⟩,⟨(R u112 Z2431 112),(R Z7723 u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3505,Z5541⟩⟩,⟨⟨⟨Z320,Z5865,Z320,Z320⟩,⟨(R u32 Z1642 32),(R Z7011 u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2840,Z3868⟩,⟨⟨Z679,Z6306,Z679,Z679⟩,⟨(R u48 Z2041 48),Z7404,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z3074 u52 52),Z4926⟩,⟨⟨Z1154,(R Z6590 u99 99),Z1154,Z1154⟩,⟨Z2308,(R Z7547 u118 118),Z2308,Z2308⟩,Z3322,Z5234⟩,⟨⟨(R u32 Z1430 32),(R (R Z6807 u68 68) u83 83),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2478 112),(R Z7781 u99 99),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3579,Z5603⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),(R Z5998 u68 68),(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R u96 Z1658 96),(R (R Z7077 u71 71) u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2946,Z4733⟩,⟨⟨Z766,Z6348,Z766,Z766⟩,⟨(R (R Z2104 u33 33) u57 57),Z7441,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,Z3147,Z5064⟩,⟨⟨(R u96 Z1241 96),(R Z6636 u118 118),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2343,(R (R Z7583 u83 83) u118 118),Z2343,Z2343⟩,Z3373,Z5272⟩,⟨⟨(R u85 Z1501 85),(R Z6860 u68 68),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z7811 u118 118),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3654,Z5692⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21250 ok21250)
