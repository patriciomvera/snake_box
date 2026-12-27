import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s30544 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408207) (lf 57349) (lf 57349)) (node (lf 828759099802173604) (lf 2105448) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 127007486189767) (lf 115458653700116) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642313) (lf 1062964968028962898) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1663115) (lf 783715955024183312) (lf 1663115) (lf 1663115)) (node (lf 8781442908838841073806) (lf 747672312719130632) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858300559) (lf 93469628776486) (lf 114912858300559) (lf 114912858300559)) (lf 1153054011731607728)) (node (node (lf 12013707411) (lf 837761900606865448) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 135249326424076) (lf 31339772796967) (lf 31339772796967)) (node (lf 52232641470535) (lf 6567788577942053109796) (lf 52232641470535) (lf 52232641470535)) (lf 9372081034555501002938)) (node (node (lf 8117414157133615890572) (lf 954865386523361338) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4094074909) (lf 108861181181966) (lf 4094074909) (lf 4094074909)) (node (lf 14832853197) (lf 945849388021465130) (lf 14832853197) (lf 14832853197)) (lf 3408145))) (node (node (node (lf 1409392645) (lf 3408225) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 8781280757807751200776) (lf 1417261) (lf 1417261)) (node (lf 119310502125705) (lf 747678908983590932) (lf 119310502125705) (lf 119310502125705)) (lf 7584194637)) (node (node (lf 774704907479523466) (lf 756694357796782104) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879702697) (lf 909801899304763400) (lf 11879702697) (lf 11879702697)) (node (lf 8781587041621250719886) (lf 129753781469226) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2023543)) (node (node (lf 99516339626131) (lf 918828892922937388) (lf 99516339626131) (lf 99516339626131)) (node (lf 1515577) (lf 765688910251900940) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 801730901410463780) (lf 1777753) (lf 1777753)) (lf 69827243729007)) (node (node (lf 1319065) (lf 954875282128011340) (lf 1319065) (lf 1319065)) (node (lf 1564735) (lf 7305658328797149446158) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 7748542335944778924082) (lf 8523604055) (lf 8523604055)) (lf 3490079))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 7305577260705321746440) (lf 103915460010125) (lf 103915460010125)) (node (lf 1053962173398212746) (lf 891794097059708948) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1135037413930401964)) (node (node (lf 96217938911367) (lf 783715955829489692) (lf 96217938911367) (lf 96217938911367)) (node (lf 1378133375302656018) (lf 6567680478356856487948) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 16174948559) (lf 129755660517446) (lf 16174948559) (lf 16174948559)) (lf 9150697582724241866934)) (node (node (lf 119309428007061) (lf 963865988708352046) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416622745) (lf 9076707888363561631756) (lf 12416622745) (lf 12416622745)) (node (lf 16711884953) (lf 9224480012531250675748) (lf 16711884953) (lf 16711884953)) (lf 9445881521099197104318)) (node (node (lf 30239724216359) (lf 1144030864524427348) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292319) (lf 8781451897892126474254) (lf 12819292319) (lf 12819292319)) (node (lf 778329) (lf 9076861031641613434930) (lf 778329) (lf 778329)) (lf 3195187))) (node (node (node (lf 900812294652559497) (lf 3416479) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 61026049810447) (lf 135249057988616) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832738445) (lf 9224317874148572020756) (lf 14832738445) (lf 14832738445)) (lf 8855513644349823500462)) (node (node (lf 97316511015053) (lf 810737553727979550) (lf 97316511015053) (lf 97316511015053)) (node (lf 64324987412517) (lf 7748299120674179547148) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089988771796639890) (lf 15838576744) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 69827377979451)) (node (node (lf 837756402579685514) (lf 1135006073083625524) (lf 837756402579685514) (lf 837756402579685514)) (node (lf 105015911276715) (lf 9076870017950147264524) (lf 105015911276715) (lf 105015911276715)) (node (lf 16846151899) (lf 9076870032243798425638) (lf 16846151899) (lf 16846151899)) (lf 3318163)) (node (node (lf 8486322024707295297670) (lf 7600761199080276983824) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1515697) (lf 1125977980356329486) (lf 1515697) (lf 1515697)) (node (lf 893033) (lf 9076861042636729712710) (lf 893033) (lf 893033)) (lf 3522881)))) (node (node (node (node (lf 155659) (lf 3195219) (lf 155659) (lf 155659)) (node (lf 828759099802157192) (lf 1071954576506994738) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1035945575865450695) (lf 9933062164) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16040960235) (lf 1062964968565866578) (lf 16040960235) (lf 16040960235))) (node (node (lf 42333143965709) (lf 900809545336029200) (lf 42333143965709) (lf 42333143965709)) (node (lf 1450033) (lf 765686710423339016) (lf 1450033) (lf 1450033)) (node (lf 122609439695047) (lf 115459861659686) (lf 122609439695047) (lf 122609439695047)) (lf 16577880243)) (node (node (lf 14161436819) (lf 954855490918711336) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 7305649320498383061004) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415315) (lf 6567806592340562624548) (lf 135804250415315) (lf 135804250415315)) (lf 68727732084845)) (node (node (lf 1288081174635479071) (lf 1116994973108994106) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 8389107741) (lf 129751902421006) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 1062942978333311018) (lf 16980353237) (lf 16980353237)) (lf 3522833))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964965) (lf 6051171642093026263048) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 6567806583544469602324) (lf 1663051) (lf 1663051)) (lf 62129722466349)) (node (node (lf 1171471) (lf 819744752580083736) (lf 1171471) (lf 1171471)) (node (lf 11879686289) (lf 1071931485487693832) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 137450362978346) (lf 1712209) (lf 1712209)) (lf 69826975031351)) (node (node (lf 117110136348821) (lf 981879287706239020) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639543) (lf 8707664920497642422284) (lf 8120639543) (lf 8120639543)) (node (lf 8120901705) (lf 8707773020082839044132) (lf 8120901705) (lf 8120901705)) (lf 115457138711704186097745982)) (node (node (lf 1400995) (lf 1117004868713644108) (lf 1400995) (lf 1400995)) (node (lf 8523341883) (lf 747675611254013966) (lf 8523341883) (lf 8523341883)) (node (lf 8523603999) (lf 909824989048946738) (lf 8523603999) (lf 8523603999)) (lf 3260711))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 40134926082057) (lf 40134926082057)) (node (lf 6936768500368374268044) (lf 666607519426314248) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551710733) (lf 9224263830953043476500) (lf 59928551710733) (lf 59928551710733)) (lf 69826572574767)) (node (node (lf 7600770206283894702214) (lf 900809546141335580) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 133602945179827) (lf 639588119879991308) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027432081) (lf 137452242026566) (lf 14027432081) (lf 14027432081)) (lf 66528440295481)) (node (node (lf 972878685320454292) (lf 1135002774548742190) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 16711622809) (lf 945832895347048460) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694859) (lf 801732000116785190) (lf 67626072694859) (lf 67626072694859)) (lf 1056889)) (node (node (lf 1324087980348203014) (lf 1135024764781297750) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 17114325151) (lf 909805197034340366) (lf 17114325151) (lf 17114325151)) (node (lf 1827025) (lf 1107983372787810354) (lf 1827025) (lf 1827025)) (lf 3326259))) (node (node (node (lf 5033271307) (lf 3539325) (lf 5033271307) (lf 5033271307)) (node (lf 131403519221931) (lf 7305649318299359805448) (lf 131403519221931) (lf 131403519221931)) (node (lf 1695823) (lf 1107966880113393684) (lf 1695823) (lf 1695823)) (lf 1974385)) (node (node (lf 114910844559503) (lf 918823944785068062) (lf 114910844559503) (lf 114910844559503)) (node (lf 101716973740197) (lf 666609718449569804) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135158293) (lf 16778215528) (lf 64327135158293) (lf 64327135158293)) (lf 1702429936633724986)) (node (node (lf 981886983818330250) (lf 918834390481076278) (lf 981886983818330250) (lf 981886983818330250)) (node (lf 16845889723) (lf 7305577264003856629774) (lf 16845889723) (lf 16845889723)) (node (lf 16846119115) (lf 8707664936990316838954) (lf 16846119115) (lf 16846119115)) (lf 3482023)) (node (node (lf 22542605918217) (lf 9150566924451595370512) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295867593) (lf 9224434964440348983310) (lf 14295867593) (lf 14295867593)) (node (lf 892965) (lf 1126008766682005574) (lf 892965) (lf 892965)) (lf 3260743)))) (node (node (node (node (lf 1335431) (lf 3342675) (lf 1335431) (lf 1335431)) (node (lf 1342104577746755594) (lf 6051162634893771505672) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 1035945575865442438) (lf 6272631656766815633428) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16846282987) (lf 1126029657402867816) (lf 16846282987) (lf 16846282987))) (node (node (lf 95117487743115) (lf 963859940119330832) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583703087) (lf 801715507442368520) (lf 7583703087) (lf 7583703087)) (node (lf 122609439694991) (lf 11141021734) (lf 122609439694991) (lf 122609439694991)) (lf 1126035163082014898)) (node (node (lf 46731190542357) (lf 1116985077504344104) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968418983) (lf 9076536751577721241612) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 8781415881189735350308) (lf 135804116164807) (lf 135804116164807)) (lf 114852675792886373586534460)) (node (node (lf 14966841503) (lf 927851485340483656) (lf 14966841503) (lf 14966841503)) (node (lf 16980091067) (lf 6125057700878335901710) (lf 16980091067) (lf 16980091067)) (node (lf 16980353181) (lf 1107978974741299242) (lf 16980353181) (lf 16980353181)) (lf 3490073))) (node (node (node (lf 4765048839) (lf 3260783) (lf 4765048839) (lf 4765048839)) (node (lf 90673421238059478307602444) (lf 639585920856735752) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1486237360156401674) (lf 7305712375291212873748) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 132507057873101)) (node (node (lf 43433863667727) (lf 954852741401444376) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174686353) (lf 1071931485890396168) (lf 16174686353) (lf 16174686353)) (node (lf 5436465169) (lf 11946229810) (lf 5436465169) (lf 5436465169)) (lf 140204444672183)) (node (node (lf 954862087519248530) (lf 1144008874291871788) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3825541145) (lf 7748524300655548481548) (lf 3825541145) (lf 3825541145)) (node (lf 14564384969) (lf 1107975676206317604) (lf 14564384969) (lf 14564384969)) (lf 140204578889919)) (node (node (lf 3020234789) (lf 981897979403911246) (lf 3020234789) (lf 3020234789)) (node (lf 4228243487) (lf 765690008958222350) (lf 4228243487) (lf 4228243487)) (node (lf 14967070879) (lf 8781596032871411892274) (lf 14967070879) (lf 14967070879)) (lf 3195179))) (node (node (node (lf 110512261111943) (lf 3449251) (lf 110512261111943) (lf 110512261111943)) (node (lf 8707709974640019669132) (lf 93467615510536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14832738507) (lf 8781559987581718446100) (lf 14832738507) (lf 14832738507)) (lf 1648379043718479918)) (node (node (lf 7600842271574514024582) (lf 963859940924637212) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8929061901273753084066) (lf 9076437672385918910476) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8855378520966094717072) (lf 130855440597066) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 136905775325369)) (node (node (lf 14698143901) (lf 900818892459933748) (lf 14698143901) (lf 14698143901)) (node (lf 34638576115755) (lf 1071933684510949388) (lf 34638576115755) (lf 34638576115755)) (node (lf 138003542139091) (lf 8781559997477323096102) (lf 138003542139091) (lf 138003542139091)) (lf 2105593)) (node (node (lf 100616656707719) (lf 1135026963804553306) (lf 100616656707719) (lf 100616656707719)) (node (lf 96718788214909369626001440) (lf 945833994053369870) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9445732885817342951584) (lf 909835984165224518) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3391803))) (node (node (node (lf 9597722763) (lf 3473791) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 738665113464373256) (lf 131403384971431) (lf 131403384971431)) (node (lf 43435743043599) (lf 97867541135396) (lf 43435743043599) (lf 43435743043599)) (lf 111225898279995991730552880)) (node (node (lf 7674638256168252850316) (lf 1080953531370700830) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103915996881045) (lf 97865930522636) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832804051) (lf 137454792163436) (lf 14832804051) (lf 14832804051)) (lf 139105067229403)) (node (node (lf 10478164998020239958028) (lf 981884785264377910) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 16845856939) (lf 8707529813608332689422) (lf 16845856939) (lf 16845856939)) (node (lf 6241869901) (lf 891806191687614506) (lf 6241869901) (lf 6241869901)) (lf 3211529)) (node (node (lf 89464347826477860678582280) (lf 9150485876150976970798) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1736908) (lf 1107963581578510350) (lf 1736908) (lf 1736908)) (node (lf 16040911015) (lf 1107996566927245386) (lf 16040911015) (lf 16040911015)) (lf 3195211)))) (node (node (node (node (lf 89070240874630) (lf 3391835) (lf 89070240874630) (lf 89070240874630)) (node (lf 8633913991695816810658) (lf 7453115184498247565320) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14027399367) (lf 8707601874500905631764) (lf 14027399367) (lf 14027399367)) (node (lf 16846250155) (lf 137447141703784) (lf 16846250155) (lf 16846250155))) (node (node (lf 95118293082253) (lf 1134996725959720976) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288670225) (lf 7748524298456525225992) (lf 3288670225) (lf 3288670225)) (node (lf 131405532684431) (lf 108863060230186) (lf 131405532684431) (lf 131405532684431)) (lf 66528305913909)) (node (node (lf 46732801122309) (lf 810742501865848876) (lf 46732801122309) (lf 46732801122309)) (node (lf 1107989974287311026) (lf 7305676342096147333132) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1108007568621101266) (lf 7305712384087305895972) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 1153060609606779068)) (node (node (lf 270361) (lf 1117002669690388552) (lf 270361) (lf 270361)) (node (lf 12684992669) (lf 8707601871202370748430) (lf 12684992669) (lf 12684992669)) (node (lf 6376087631) (lf 891810589734125618) (lf 6376087631) (lf 6376087631)) (lf 3490077))) (node (node (node (lf 11208351879) (lf 3375473) (lf 11208351879) (lf 11208351879)) (node (lf 130303739125925) (lf 81372987424776) (lf 130303739125925) (lf 130303739125925)) (node (lf 1053962173398221003) (lf 801722105317441556) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 139104127393965)) (node (node (lf 113809185431687) (lf 1134996726496591896) (lf 113809185431687) (lf 113809185431687)) (node (lf 32439150206995) (lf 5460875833932270125068) (lf 32439150206995) (lf 32439150206995)) (node (lf 5436416017) (lf 135251876560946) (lf 5436416017) (lf 5436416017)) (lf 140204310192311)) (node (node (lf 10330573028833030774792) (lf 900815593925050414) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12416639145) (lf 7748542315054057996300) (lf 12416639145) (lf 12416639145)) (node (lf 16711885013) (lf 1071946879053185060) (lf 16711885013) (lf 16711885013)) (lf 140204310388959)) (node (node (lf 94569275629730) (lf 1144027565989544014) (lf 94569275629730) (lf 94569275629730)) (node (lf 12819325103) (lf 9076563774274997141518) (lf 12819325103) (lf 12819325103)) (node (lf 17114587343) (lf 1107983372787712050) (lf 17114587343) (lf 17114587343)) (lf 3326251))) (node (node (node (lf 756688309946753158) (lf 3244411) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 34637770743847) (lf 9127657480) (lf 34637770743847) (lf 34637770743847)) (node (lf 15906513101) (lf 8707809040083765051412) (lf 15906513101) (lf 15906513101)) (lf 132507191861423)) (node (node (lf 82209907429036952849072140) (lf 1134996726765027356) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1482805) (lf 6272559594774731063308) (lf 1482805) (lf 1482805)) (node (lf 1522266157846519826) (lf 129756465823826) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 1153058410315055288)) (node (node (lf 14698143891) (lf 963869287243235380) (lf 14698143891) (lf 14698143891)) (node (lf 103916399648939) (lf 1062926485658894348) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003676356819) (lf 1107976775717945382) (lf 138003676356819) (lf 138003676356819)) (lf 3219847)) (node (node (lf 6715398561535624495238) (lf 1144046257687216240) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1564833) (lf 1062927584633618446) (lf 1564833) (lf 1564833)) (node (lf 1990891) (lf 1071965570348154950) (lf 1990891) (lf 1990891)) (lf 3408193))) (node (node (node (lf 1171595) (lf 734172510832263184) (lf 1171595) (lf 1171595)) (node (lf 131404458746023) (lf 7305658325498614562824) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929465358) (lf 11006705700) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507191877809)) (node (node (lf 3422724115) (lf 774711505823563816) (lf 3422724115) (lf 3422724115)) (node (lf 828761849185206420) (lf 9396092940) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14832803989) (lf 16509747316) (lf 14832803989) (lf 14832803989)) (lf 140204578660539)) (node (node (lf 14832345237) (lf 1144014371850010678) (lf 14832345237) (lf 14832345237)) (node (lf 4094124077) (lf 90169483231246) (lf 4094124077) (lf 4094124077)) (node (lf 8389369933) (lf 909820590197129258) (lf 8389369933) (lf 8389369933)) (lf 3211535)) (node (node (lf 92919941079177) (lf 9932382228) (lf 92919941079177) (lf 92919941079177)) (node (lf 1468216364308684806) (lf 93468420816916) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1108016365720617126) (lf 9076870052035007725642) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342667))))) (node (node (node (node (node (lf 90117) (lf 3457359) (lf 90117) (lf 90117)) (node (lf 792726454291169416) (lf 1319028) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 113812943986823) (lf 9932963860) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642281) (lf 1071972167417921618) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624500363) (lf 810737552788455440) (lf 13624500363) (lf 13624500363)) (node (lf 8781505959783715651726) (lf 9076545756577952743432) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131405666967751) (lf 97867675353126) (lf 131405666967751) (lf 131405666967751)) (lf 1153054011597390000)) (node (node (lf 14161191059) (lf 900812295390167080) (lf 14161191059) (lf 14161191059)) (node (lf 34638307680295) (lf 137448349712396) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426781003847) (lf 747687705076613156) (lf 65426781003847) (lf 65426781003847)) (lf 9372081034554964132026)) (node (node (lf 1302559) (lf 963872585778118714) (lf 1302559) (lf 1302559)) (node (lf 8389107765) (lf 111060204470286) (lf 8389107765) (lf 8389107765)) (node (lf 16980353243) (lf 1062942977796407338) (lf 16980353243) (lf 16980353243)) (lf 3440913))) (node (node (node (lf 2483134469) (lf 3440993) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 630578722407284744) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399305) (lf 747678909788897300) (lf 14027399305) (lf 14027399305)) (lf 7584194605)) (node (node (lf 918820095555379338) (lf 774708756306296856) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11879702673) (lf 945830695518486536) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092566125297806) (lf 130853293113386) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 69827109511255)) (node (node (lf 99516339658901) (lf 927836092177694764) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825655861) (lf 9224137725765430362124) (lf 3825655861) (lf 3825655861)) (node (lf 8120901719) (lf 7453376408669798318116) (lf 8120901719) (lf 8120901719)) (lf 115457138711704186634747998)) (node (node (lf 1319057) (lf 963882481382768716) (lf 1319057) (lf 1319057)) (node (lf 4228341815) (lf 7453232281387094294542) (lf 4228341815) (lf 4228341815)) (node (lf 6376054815) (lf 909824988243640370) (lf 6376054815) (lf 6376054815)) (lf 3522847))) (node (node (node (lf 22541666230281) (lf 3506545) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304812884133) (lf 7748299118475156291592) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 8707754996888236507156) (lf 1679437) (lf 1679437)) (lf 1135039063399170220)) (node (node (lf 113810124955783) (lf 810737553593761820) (lf 113810124955783) (lf 113810124955783)) (node (lf 1378133375436873746) (lf 7305550241306580729868) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 14027448465) (lf 130855172161606) (lf 14027448465) (lf 14027448465)) (lf 9372063017957162926262)) (node (node (lf 119309428007049) (lf 981880387217866798) (lf 119309428007049) (lf 119309428007049)) (node (lf 16711622837) (lf 945832894541742092) (lf 16711622837) (lf 16711622837)) (node (lf 9150562459341049888920) (lf 6567806593440074252326) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 9445881518900173848766)) (node (node (lf 1324087980348211239) (lf 981902377450422358) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 17114325175) (lf 801718806782558222) (lf 17114325175) (lf 17114325175)) (node (lf 106390194915959185433296928) (lf 9224434984231558283314) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3227955))) (node (node (node (lf 1138699) (lf 3441021) (lf 1138699) (lf 1138699)) (node (lf 61026049777679) (lf 6125057697579801018376) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906480269) (lf 81371645935636) (lf 15906480269) (lf 15906480269)) (lf 9372026984762365821102)) (node (node (lf 114908697059469) (lf 819744752982736926) (lf 114908697059469) (lf 114908697059469)) (node (lf 64324987412501) (lf 666609717644263436) (lf 64324987412501) (lf 64324987412501)) (node (lf 1089990970819895442) (lf 15972810856) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 68727731871803)) (node (node (lf 981871590655541386) (lf 1144013272338382900) (lf 981871590655541386) (lf 981871590655541386)) (node (lf 12819325107) (lf 1125976880844800012) (lf 12819325107) (lf 12819325107)) (node (lf 138003407855819) (lf 1107976775718043686) (lf 138003407855819) (lf 138003407855819)) (lf 3326211)) (node (node (lf 1384489) (lf 6198817656675055681552) (lf 1384489) (lf 1384489)) (node (lf 1515681) (lf 8781713106670514438158) (lf 1515681) (lf 1515681)) (node (lf 958569) (lf 1071965570750857286) (lf 958569) (lf 958569)) (lf 3547567)))) (node (node (node (node (lf 1161938600137375748) (lf 3227987) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 32438747504683) (lf 1107994367903711265) (lf 32438747504683) (lf 32438747504683)) (node (lf 963883583378350214) (lf 135249863294996) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16846266603) (lf 1071972167820623954) (lf 16846266603) (lf 16846266603))) (node (node (lf 42334217707533) (lf 918823943845543952) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719405) (lf 8781415865796572561416) (lf 3288719405) (lf 3288719405)) (node (lf 131405532717255) (lf 11140923430) (lf 131405532717255) (lf 131405532717255)) (lf 16846315731)) (node (node (lf 1220629) (lf 963862690173468712) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 738667311682322444) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 7305676355290286866468) (lf 135804250415303) (lf 135804250415303)) (lf 114852675792889672658419772)) (node (node (lf 10551960982613844549646) (lf 1135009371618508858) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12685107381) (lf 130851414065166) (lf 12685107381) (lf 12685107381)) (node (lf 14832803997) (lf 9224434979833511772202) (lf 14832803997) (lf 14832803997)) (lf 3178773))) (node (node (node (lf 4764803079) (lf 3539297) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964941) (lf 6124958618387998687240) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033081294923) (lf 765693307493105684) (lf 50033081294923) (lf 50033081294923)) (lf 7315497005)) (node (node (lf 25840603766799) (lf 837759151089598488) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686381) (lf 74774576168968) (lf 16174686381) (lf 16174686381)) (node (lf 5436465229) (lf 108863597101106) (lf 5436465229) (lf 5436465229)) (lf 1684412239320891446)) (node (node (lf 810733705035423890) (lf 1080958479508570156) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3825639465) (lf 8781451896792614846476) (lf 3825639465) (lf 3825639465)) (node (lf 5973286937) (lf 909817292467552292) (lf 5973286937) (lf 5973286937)) (lf 115457138711701987074490430)) (node (node (lf 1466531) (lf 1135019267223158860) (lf 1466531) (lf 1466531)) (node (lf 4228309039) (lf 6567806580245934718990) (lf 4228309039) (lf 4228309039)) (node (lf 14967070935) (lf 9076707909254282559538) (lf 14967070935) (lf 14967070935)) (lf 3309863))) (node (node (node (lf 79791760605864921497911300) (lf 3277175) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707709976289488486564) (lf 9076464691784659927048) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947084) (lf 7748542319452104507412) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129856700463)) (node (node (lf 7600842263877932630150) (lf 918823944650850332) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 102816485367955) (lf 8707502790911056789516) (lf 102816485367955) (lf 102816485367955)) (node (lf 16174948553) (lf 115462277578826) (lf 16174948553) (lf 16174948553)) (lf 113643749955258445950812216)) (node (node (lf 972878685320454280) (lf 1144009973803499566) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 9150418326558640242840) (lf 9076743917160580661260) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 12765696389844770185298) (lf 8781451911086266007590) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 1056881)) (node (node (lf 100617059377319) (lf 1144031964036055126) (lf 100617059377319) (lf 100617059377319)) (node (lf 1056831) (lf 8781559984283183562766) (lf 1056831) (lf 1056831)) (node (lf 1810649) (lf 1125997771565727794) (lf 1810649) (lf 1810649)) (lf 3391797))) (node (node (node (lf 2885804043) (lf 3359103) (lf 2885804043) (lf 2885804043)) (node (lf 97318524477583) (lf 7453223270889304653832) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523139655) (lf 1125981278891311124) (lf 44535523139655) (lf 44535523139655)) (lf 111225898279995991999184976)) (node (node (lf 114910844559497) (lf 927831144039825438) (lf 114910844559497) (lf 114910844559497)) (node (lf 103915996995749) (lf 9076464693983683182604) (lf 103915996995749) (lf 103915996995749)) (node (lf 12544308438262711230484) (lf 130857722298476) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 140204713140467)) (node (node (lf 981886983952547978) (lf 927841589735833654) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 12550824107) (lf 7453151216593801478158) (lf 12550824107) (lf 12550824107)) (node (lf 9224371956933029675210) (lf 8781451913285289263146) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3514795)) (node (node (lf 57727112241189) (lf 7600842268271616311320) (lf 57727112241189) (lf 57727112241189)) (node (lf 14228750536) (lf 1071934784425279502) (lf 14228750536) (lf 14228750536)) (node (lf 958501) (lf 945866979402203210) (lf 958501) (lf 958501)) (lf 3293511)))) (node (node (node (node (lf 1204363) (lf 3391829) (lf 1204363) (lf 1204363)) (node (lf 1342104577880973322) (lf 6124949611188743929864) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1646665) (lf 7305649324896429572116) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 130849669234792) (lf 16040943819) (lf 16040943819))) (node (node (lf 112709673787531) (lf 981874338628845584) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288703017) (lf 8707664918298619166728) (lf 3288703017) (lf 3288703017)) (node (lf 131405532717199) (lf 135251071254566) (lf 131405532717199) (lf 131405532717199)) (lf 68727597867093)) (node (node (lf 29138736029701) (lf 1134999476013858856) (lf 29138736029701) (lf 29138736029701)) (node (lf 135802505322663) (lf 9224110704167666089996) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068487) (lf 765702104391434276) (lf 135804653068487) (lf 135804653068487)) (lf 139105067180253)) (node (node (lf 999903581619609742) (lf 963880282359513160) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12685058221) (lf 6272631653468280750094) (lf 12685058221) (lf 12685058221)) (node (lf 9298154428528259072156) (lf 1125993373519216682) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3375389))) (node (node (node (lf 9597689991) (lf 3285391) (lf 9597689991) (lf 9597689991)) (node (lf 97318390292645) (lf 8781289765007005958152) (lf 97318390292645) (lf 97318390292645)) (node (lf 1486237360290619402) (lf 7453286327881157722132) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 139104396091597)) (node (node (lf 81605370651179753903570950) (lf 963859940656201752) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8855234388183685070992) (lf 9076870015751124008968) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7583965261) (lf 129754318340146) (lf 7583965261) (lf 7583965261)) (lf 136905775308983)) (node (node (lf 1253401) (lf 810743601377476654) (lf 1253401) (lf 1253401)) (node (lf 8120639529) (lf 891789699013197836) (lf 8120639529) (lf 8120639529)) (node (lf 16711885015) (lf 8781713118765142343716) (lf 16711885015) (lf 16711885015)) (lf 140204578824415)) (node (node (lf 3557105701) (lf 1080977171206242382) (lf 3557105701) (lf 3557105701)) (node (lf 8523341871) (lf 8707628892800135020558) (lf 8523341871) (lf 8523341871)) (node (lf 14967038159) (lf 945853786067976242) (lf 14967038159) (lf 14967038159)) (lf 3244331))) (node (node (node (lf 92919001391241) (lf 3506553) (lf 92919001391241) (lf 92919001391241)) (node (lf 8707709976289488437388) (lf 97865662087176) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906480331) (lf 909808496374530068) (lf 15906480331) (lf 15906480331)) (lf 1648386740299874350)) (node (node (lf 1187857) (lf 981874339434151964) (lf 1187857) (lf 1187857)) (node (lf 8929043885775664726162) (lf 9224011624975863758860) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728595) (lf 13556940874) (lf 1728595) (lf 1728595)) (lf 140754200477912)) (node (node (lf 12550643859) (lf 918833290969448500) (lf 12550643859) (lf 12550643859)) (node (lf 67623924949035) (lf 1107962482066784268) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832853203) (lf 945847188192903206) (lf 14832853203) (lf 14832853203)) (lf 2105585)) (node (node (lf 127005875314855) (lf 1144034163059310682) (lf 127005875314855) (lf 127005875314855)) (node (lf 1564861) (lf 8707809036785230168078) (lf 1564861) (lf 1564861)) (node (lf 1925351) (lf 945864780378947654) (lf 1925351) (lf 1925351)) (lf 3506491))) (node (node (node (lf 1155211) (lf 3506559) (lf 1155211) (lf 1155211)) (node (lf 105015105904783) (lf 9076536749378697986056) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232104534031) (lf 108862657576996) (lf 52232104534031) (lf 52232104534031)) (lf 111225898279994892218925104)) (node (node (lf 7674638256168252850312) (lf 1116982328389730334) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 6936804533563976614036) (lf 108861046964236) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330785941) (lf 15972860014) (lf 121510330785941) (lf 121510330785941)) (lf 139105067032763)) (node (node (lf 85837127663781805736230924) (lf 1080963977066709046) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224227824150620029098) (lf 8781316789903305113614) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369947) (lf 8707755008982864412714) (lf 8389369947) (lf 8389369947)) (lf 3195149)) (node (node (lf 89464347826477860678565896) (lf 9150512897748741242926) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1630279) (lf 1125977980356427790) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1126010965705162826) (lf 16577781959) (lf 16577781959)) (lf 3244363)))) (node (node (node (node (lf 872488965) (lf 3539291) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 7748263089678137262088) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564270279) (lf 738671710534139924) (lf 14564270279) (lf 14564270279)) (node (lf 15772246187) (lf 1108015258625015916) (lf 15772246187) (lf 15772246187))) (node (node (lf 112710479126669) (lf 1144003925214478352) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703081) (lf 891787499989942280) (lf 7583703081) (lf 7583703081)) (node (lf 131406606491791) (lf 111062083518506) (lf 131406606491791) (lf 131406606491791)) (lf 8389566517)) (node (node (lf 83418980840614172431630340) (lf 819749701120606252) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1107986675685277862) (lf 7453250294686092181516) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1108004270019068102) (lf 7453286336677250744356) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 9445872513899808129212)) (node (node (lf 270353) (lf 1135017068199903304) (lf 270353) (lf 270353)) (node (lf 16980091053) (lf 8781388847497343172622) (lf 16980091053) (lf 16980091053)) (node (lf 8523604059) (lf 8781541989675883348018) (lf 8523604059) (lf 8523604059)) (lf 3359007))) (node (node (node (lf 13355835527) (lf 3408241) (lf 13355835527) (lf 13355835527)) (node (lf 97318390243469) (lf 6051198663690790535176) (lf 97318390243469) (lf 97318390243469)) (node (lf 981897982156300426) (lf 9076599806370551054356) (lf 981897982156300426) (lf 981897982156300426)) (lf 1135039063399416012)) (node (node (lf 96217938927759) (lf 1144003925751349272) (lf 96217938927759) (lf 96217938927759)) (node (lf 32439284424723) (lf 78074720927756) (lf 32439284424723) (lf 32439284424723)) (node (lf 7583965201) (lf 137450899849266) (lf 7583965201) (lf 7583965201)) (lf 9372063017957968363734)) (node (node (lf 84628054252200188107194376) (lf 918829992434565166) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416639129) (lf 909804097522712588) (lf 12416639129) (lf 12416639129)) (node (lf 14564368537) (lf 9076870031144286797860) (lf 14564368537) (lf 14564368537)) (lf 9445881521099734106334)) (node (node (lf 98967322140834) (lf 963886879429279828) (lf 98967322140834) (lf 98967322140834)) (node (lf 12819325087) (lf 7305712371992677990414) (lf 12819325087) (lf 12819325087)) (node (lf 14966972575) (lf 1125997771565629490) (lf 14966972575) (lf 14966972575)) (lf 3457325))) (node (node (node (lf 900803498022609030) (lf 3277179) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 25841409253391) (lf 129751499767816) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027432077) (lf 8781596016378737475604) (lf 14027432077) (lf 14027432077)) (lf 140203773255855)) (node (node (lf 82209907429036952849072136) (lf 756694358199435294) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 31339638579237) (lf 6567707499954620760076) (lf 31339638579237) (lf 31339638579237)) (node (lf 120410953392339) (lf 130855977467986) (lf 120410953392339) (lf 120410953392339)) (lf 140754200232120)) (node (node (lf 14698373279) (lf 981883685752750132) (lf 14698373279) (lf 14698373279)) (node (lf 12685107379) (lf 9076861010750892507148) (lf 12685107379) (lf 12685107379)) (node (lf 14967070931) (lf 1125991174495862822) (lf 14967070931) (lf 14967070931)) (lf 3227907)) (node (node (lf 8486322024707362447522) (lf 1135043456478969976) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1548473) (lf 1071934784022577166) (lf 1548473) (lf 1548473)) (node (lf 1925283) (lf 1107994367903989830) (lf 1925283) (lf 1925283)) (lf 3440961))) (node (node (node (lf 11476787339) (lf 734173610343907344) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 7453232278088559411208) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929432590) (lf 130852890460196) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1153054011731837136)) (node (node (lf 5570207763) (lf 783718705078321192) (lf 5570207763) (lf 5570207763)) (node (lf 846776247694688404) (lf 129751768203276) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 990910679573217428) (lf 16778215540) (lf 990910679573217428) (lf 990910679573217428)) (lf 138005018534075)) (node (node (lf 12684861581) (lf 900822190994817082) (lf 12684861581) (lf 12684861581)) (node (lf 4094124061) (lf 91268994875406) (lf 4094124061) (lf 4094124061)) (node (lf 6241755165) (lf 909820591002435626) (lf 6241755165) (lf 6241755165)) (lf 3244303)) (node (node (lf 97318121808009) (lf 9933168660) (lf 97318121808009) (lf 97318121808009)) (node (lf 1468220762355195910) (lf 97866467393556) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 8121098345) (lf 1107996566927343690) (lf 8121098345) (lf 8121098345)) (lf 3457357))))) (node (node (node (node (node (lf 155653) (lf 3490127) (lf 155653) (lf 155653)) (node (lf 828755251310133384) (lf 2105460) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 118210990497927) (lf 129752305074196) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129453998121) (lf 115456506396754) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1155085) (lf 819744752043212816) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715618958) (lf 6567806576947399835656) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858267791) (lf 108862791794726) (lf 114912858267791) (lf 114912858267791)) (lf 16846348531)) (node (node (lf 1466515) (lf 918826693899681832) (lf 1466515) (lf 1466515)) (node (lf 65424633258023) (lf 6125057699778824273932) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104422856315822162) (lf 8781397866791225835556) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 9298289549712696230074)) (node (node (lf 1288063580436160526) (lf 981886984287633466) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 4094009373) (lf 115458251046926) (lf 4094009373) (lf 4094009373)) (node (lf 14832853149) (lf 1107978974741200938) (lf 14832853149) (lf 14832853149)) (lf 3457297))) (node (node (node (lf 1105927) (lf 3473761) (lf 1105927) (lf 1105927)) (node (lf 33538124898341) (lf 9076428662987640897544) (lf 33538124898341) (lf 33538124898341)) (node (lf 14564270217) (lf 9076545763175022510100) (lf 14564270217) (lf 14564270217)) (lf 68727060930637)) (node (node (lf 918828891648401546) (lf 783715955561054232) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16174686383) (lf 945830696323792904) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125265038) (lf 11409457194) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 69827109511223)) (node (node (lf 117108525703317) (lf 954857689941966892) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825655849) (lf 7453286323483111211020) (lf 3825655849) (lf 3825655849)) (node (lf 5973401625) (lf 8707755005684329529380) (lf 5973401625) (lf 5973401625)) (lf 115457138711704186634747966)) (node (node (lf 1351843) (lf 981896879892283468) (lf 1351843) (lf 1351843)) (node (lf 4228341807) (lf 747675610448707598) (lf 4228341807) (lf 4228341807)) (node (lf 8523604047) (lf 8707773027779420438578) (lf 8523604047) (lf 8523604047)) (lf 3211559))) (node (node (node (lf 40133852274697) (lf 3539313) (lf 40133852274697) (lf 40133852274697)) (node (lf 130303739076749) (lf 666607518621007880) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921869) (lf 891794097865015316) (lf 44535388921869) (lf 44535388921869)) (lf 1957999)) (node (node (lf 113811198828687) (lf 819744752848519196) (lf 113811198828687) (lf 113811198828687)) (node (lf 102816619602099) (lf 7453124193896525578252) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027432137) (lf 13288505414) (lf 14027432137) (lf 14027432137)) (lf 9372058511608756486326)) (node (node (lf 828750302635262088) (lf 1080959579020197934) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416524441) (lf 8707809035685718540300) (lf 12416524441) (lf 12416524441)) (node (lf 1794139) (lf 765703203097755686) (lf 1794139) (lf 1794139)) (lf 1056895)) (node (node (lf 1324083581899038726) (lf 1080981569252753494) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 12819226783) (lf 891790798524825614) (lf 12819226783) (lf 12819226783)) (node (lf 1827037) (lf 1071954575634579506) (lf 1827037) (lf 1827037)) (lf 3277107))) (node (node (node (lf 1006739467) (lf 3473789) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169870) (lf 6272631650169745866760) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960629901) (lf 1062930883705405460) (lf 130306960629901) (lf 130306960629901)) (lf 9372026984762097385646)) (node (node (lf 97316511015049) (lf 837759151492251678) (lf 97316511015049) (lf 97316511015049)) (node (lf 64324987297813) (lf 8707529812508821061644) (lf 64324987297813) (lf 64324987297813)) (node (lf 1089990970954113170) (lf 950376) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 69827243499579)) (node (node (lf 981886983952629906) (lf 837769597188259894) (lf 981886983952629906) (lf 981886983952629906)) (node (lf 138001528610995) (lf 9224479999337111142412) (lf 138001528610995) (lf 138001528610995)) (node (lf 14698569931) (lf 1125991174495961126) (lf 14698569931) (lf 14698569931)) (lf 3350935)) (node (node (lf 26940786663461) (lf 7896134284241535614992) (lf 26940786663461) (lf 26940786663461)) (node (lf 1450145) (lf 1062927585170522126) (lf 1450145) (lf 1450145)) (node (lf 860197) (lf 9076870049835984470086) (lf 860197) (lf 860197)) (lf 3211591)))) (node (node (node (node (lf 1138823) (lf 3277139) (lf 1138823) (lf 1138823)) (node (lf 1342104577880981547) (lf 135247849914401) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1035941177416278150) (lf 137448886583316) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15906726091) (lf 1071986461069115496) (lf 15906726091) (lf 15906726091))) (node (node (lf 42334217805837) (lf 927831143100301328) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719401) (lf 765686711228645384) (lf 3288719401) (lf 3288719401)) (node (lf 113813078204559) (lf 129753513033766) (lf 113813078204559) (lf 113813078204559)) (lf 16846315699)) (node (node (lf 15944596496403) (lf 981877088682983464) (lf 15944596496403) (lf 15944596496403)) (node (lf 105015642841255) (lf 8707601870102859120652) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976631495) (lf 7748398213060121411620) (lf 122609976631495) (lf 122609976631495)) (lf 114852675792889672658288700)) (node (node (lf 12819095695) (lf 1144016570873266234) (lf 12819095695) (lf 12819095695)) (node (lf 12685107373) (lf 9530408974) (lf 12685107373) (lf 12685107373)) (node (lf 16980353229) (lf 9076870034442821681194) (lf 16980353229) (lf 16980353229)) (lf 3375385))) (node (node (node (lf 2617368583) (lf 3211631) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 6272532570977943535624) (lf 59926403915789) (lf 59926403915789)) (node (lf 1486237360290627659) (lf 8707628896098669903892) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 68726792233005)) (node (node (lf 43432789811215) (lf 900809545872900120) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879653521) (lf 1107960283043528712) (lf 11879653521) (lf 11879653521)) (node (lf 5436465225) (lf 111062620389426) (lf 5436465225) (lf 5436465225)) (lf 1684415537855774774)) (node (node (lf 954848893111279762) (lf 1116987276527599660) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3825639449) (lf 801717707270930444) (lf 3825639449) (lf 3825639449)) (node (lf 8120901657) (lf 9224317882944665042980) (lf 8120901657) (lf 8120901657)) (lf 140204578889967)) (node (node (lf 1351717) (lf 1144026466477916236) (lf 1351717) (lf 1351717)) (node (lf 4228309023) (lf 7453250295785603809294) (lf 4228309023) (lf 4228309023)) (node (lf 14967070927) (lf 945853785262669874) (lf 14967070927) (lf 14967070927)) (lf 3326247))) (node (node (node (lf 110510650499207) (lf 3408249) (lf 110510650499207) (lf 110510650499207)) (node (lf 8707655931444491223180) (lf 90169080578056) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124504285802504204) (lf 909808495569223700) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 69826438094895)) (node (node (lf 7600842271574581174410) (lf 927831143905607708) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 133603213615283) (lf 8781289767206029213708) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027399313) (lf 13556842570) (lf 14027399313) (lf 14027399313)) (lf 113643749955258445145505848)) (node (node (lf 7969822190145161560200) (lf 819754099167117364) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1531963) (lf 9224317869750525509644) (lf 1531963) (lf 1531963)) (node (lf 12765696389844770185290) (lf 801732000922091558) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 2105599)) (node (node (lf 96218610196615) (lf 1080983768276009050) (lf 96218610196615) (lf 96218610196615)) (node (lf 499745) (lf 909805197839646734) (lf 499745) (lf 499745)) (node (lf 1810641) (lf 909835983359918150) (lf 1810641) (lf 1810641)) (lf 3359031))) (node (node (node (lf 5033287691) (lf 3383707) (lf 5033287691) (lf 5033287691)) (node (lf 131403519221927) (lf 738665112659066888) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232104534087) (lf 91270471270436) (lf 52232104534087) (lf 52232104534087)) (lf 111225898279995991999184944)) (node (node (lf 6493974569610265067656) (lf 963859941058854942) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 99517816152213) (lf 9224038646573628030988) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564368595) (lf 15838642284) (lf 14564368595) (lf 14564368595)) (lf 140204713140443)) (node (node (lf 1286173) (lf 954863187500105782) (lf 1286173) (lf 1286173)) (node (lf 138001260109995) (lf 7748299121773691174926) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 801734199945347114) (lf 1810525) (lf 1810525)) (lf 3547567)) (node (node (lf 57727112241161) (lf 7600842270470639566876) (lf 57727112241161) (lf 57727112241161)) (node (lf 1671368) (lf 9076870019049658892302) (lf 1671368) (lf 1671368)) (node (lf 16577847527) (lf 945866980207509578) (lf 16577847527) (lf 16577847527)) (lf 3342663)))) (node (node (node (node (lf 1335435) (lf 3424599) (lf 1335435) (lf 1335435)) (node (lf 102816082665643) (lf 6272523563778688778248) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259986953) (lf 7453223277486374420500) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 1108016358136594536) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293049483) (lf 1080953530431176720) (lf 95118293049483) (lf 95118293049483)) (node (lf 3288702993) (lf 8781451894593591590920) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491847) (lf 137450094542886) (lf 131406606491847) (lf 131406606491847)) (lf 68727597867061)) (node (node (lf 46732801155093) (lf 1144006675268616232) (lf 46732801155093) (lf 46732801155093)) (node (lf 855785096552530086) (lf 8707610877302113878028) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 9076798002144061571270) (lf 9076563786369625047076) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139105067180221)) (node (node (lf 270367) (lf 981894680869027912) (lf 270367) (lf 270367)) (node (lf 12685058205) (lf 6567779558648170446862) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 9224480015829785559082) (lf 1826911) (lf 1826911)) (lf 3391773))) (node (node (node (lf 11208302727) (lf 3309935) (lf 11208302727) (lf 11208302727)) (node (lf 103915460059301) (lf 639585921662042120) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410416455883) (lf 801722104512135188) (lf 120410416455883) (lf 120410416455883)) (lf 139104396091565)) (node (node (lf 81605370723237347941498886) (lf 1080953530968047640) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1466419) (lf 1107960283043627016) (lf 1466419) (lf 1466419)) (node (lf 5436448785) (lf 130853829984306) (lf 5436448785) (lf 5436448785)) (lf 140204310421687)) (node (node (lf 10330428900450345582600) (lf 819750800632234030) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8120639513) (lf 8707754992490189996044) (lf 8120639513) (lf 8120639513)) (node (lf 14564384921) (lf 1062939679798427684) (lf 14564384921) (lf 14564384921)) (lf 140204578824383)) (node (node (lf 99517413531813) (lf 1117005968225271886) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341855) (lf 8781415869095107444750) (lf 8523341855) (lf 8523341855)) (node (lf 17114587351) (lf 1071954575231877170) (lf 17114587351) (lf 17114587351)) (lf 3260715))) (node (node (node (lf 110512261177481) (lf 3187075) (lf 110512261177481) (lf 110512261177481)) (node (lf 1433647) (lf 108860778528776) (lf 1433647) (lf 1433647)) (node (lf 13758980237) (lf 9076707892761608142868) (lf 13758980237) (lf 13758980237)) (lf 140203907735759)) (node (node (lf 9346855575561) (lf 1080953531236483100) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929061900174174208146) (lf 81373255860236) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1522263958689046546) (lf 135253487173706) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 140754200477880)) (node (node (lf 12550643851) (lf 927840490224205876) (lf 12550643851) (lf 12550643851)) (node (lf 11585104751533025091634) (lf 1125976880844701708) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14832853195) (lf 945847188998209574) (lf 14832853195) (lf 14832853195)) (lf 3162371)) (node (node (lf 100617059360903) (lf 1117024659922944112) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564857) (lf 8781596013080202592270) (lf 1564857) (lf 1564857)) (node (lf 1990887) (lf 945864781184254022) (lf 1990887) (lf 1990887)) (lf 3350935))) (node (node (node (lf 11476770955) (lf 3539327) (lf 11476770955) (lf 11476770955)) (node (lf 131404458746027) (lf 9224110701968642834440) (lf 131404458746027) (lf 131404458746027)) (node (lf 61028197556239) (lf 111061680865316) (lf 61028197556239) (lf 61028197556239)) (lf 132507192107217)) (node (node (lf 7674638256168252833928) (lf 1134996726899245086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 846777897163571364) (lf 111060070252556) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14295916693) (lf 135255903092846) (lf 14295916693) (lf 14295916693)) (lf 140204578857179)) (node (node (lf 10537312397) (lf 1116992774085738550) (lf 10537312397) (lf 10537312397)) (node (lf 1548349) (lf 666610817961197582) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 891806192492920874) (lf 8389369941) (lf 8389369941)) (lf 3244301)) (node (node (lf 97318121824421) (lf 738668412871671822) (lf 97318121824421) (lf 97318121824421)) (node (lf 47834058006599) (lf 90169885884436) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 9076861044835752968266) (lf 16577781927) (lf 16577781927)) (lf 3260747)))) (node (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 8633913990596238000266) (lf 630578721601978376) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13490512009) (lf 9224110708565712601108) (lf 13490512009) (lf 13490512009)) (node (lf 9224444023324234301610) (lf 1126029657402933356) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552868493) (lf 734172511369134104) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703057) (lf 891787500795248648) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125297862) (lf 115460130095146) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 68727329169461)) (node (node (lf 83418980840616371454885892) (lf 837764099630121004) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1107989974287311014) (lf 765688909446594572) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1108007568621101254) (lf 801730900605157412) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 1153060608667254972)) (node (node (lf 1319071) (lf 1144024267454660680) (lf 1319071) (lf 1319071)) (node (lf 16980091037) (lf 738668411999256590) (lf 16980091037) (lf 16980091037)) (node (lf 6376087583) (lf 891810590539431986) (lf 6376087583) (lf 6376087583)) (lf 3440927))) (node (node (node (lf 13356032135) (lf 3441009) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577765) (lf 6124985639985762959368) (lf 130304007577765) (lf 130304007577765)) (node (lf 1053955576194228362) (lf 7453376399873705295892) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1135039063399415980)) (node (node (lf 113810124972175) (lf 756694358065217564) (lf 113810124972175) (lf 113810124972175)) (node (lf 1378133375436881971) (lf 6051171644292049518604) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027448525) (lf 115462009143366) (lf 14027448525) (lf 14027448525)) (lf 9372063017957968363702)) (node (node (lf 101715094446217) (lf 927837191689322542) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622839) (lf 8707773006888699510796) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 1107975676206415908) (lf 16711885001) (lf 16711885001)) (lf 9445881521099734106302)) (node (node (lf 98967590576290) (lf 1117009266760155220) (lf 98967590576290) (lf 98967590576290)) (node (lf 17114325179) (lf 7453286324582622838798) (lf 17114325179) (lf 17114325179)) (node (lf 17114587295) (lf 8781713126461723738162) (lf 17114587295) (lf 17114587295)) (lf 3506477))) (node (node (node (lf 900812294115631238) (lf 3375485) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 61026049810471) (lf 130851011411976) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323533) (lf 945837293393559572) (lf 130306155323533) (lf 130306155323533)) (lf 9372026984762366017742)) (node (node (lf 82209907429036952849055752) (lf 774708756708950046) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 33538661834789) (lf 7305577262904345001996) (lf 33538661834789) (lf 33538661834789)) (node (lf 1089990970954121427) (lf 14093811794) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 2056315)) (node (node (lf 14698373267) (lf 1080962877555081268) (lf 14698373267) (lf 14698373267)) (node (lf 138001394393267) (lf 9224434963340837355532) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003676356811) (lf 1062940779310055462) (lf 138003676356811) (lf 138003676356811)) (lf 3260675)) (node (node (lf 8486285992611741450374) (lf 1144050655733727352) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1548465) (lf 78073111052302) (lf 1548465) (lf 1548465)) (node (lf 1990819) (lf 1126008766681907270) (lf 1990819) (lf 1990819)) (lf 3473729))) (node (node (node (lf 13624270987) (lf 756694357259911184) (lf 13624270987) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 747672311913824264) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858300615) (lf 11006804004) (lf 114912858300615) (lf 114912858300615)) (lf 1153054011731837104)) (node (node (lf 5570453523) (lf 810740302842593320) (lf 5570453523) (lf 5570453523)) (node (lf 846777897163456660) (lf 130851279847436) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1761367) (lf 137455463252086) (lf 1761367) (lf 1761367)) (lf 9372081034555501134042)) (node (node (lf 121506572181645) (lf 918836589504331834) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107771) (lf 93468018163726) (lf 8389107771) (lf 8389107771)) (node (lf 8389369885) (lf 945849387216158762) (lf 8389369885) (lf 8389369885)) (lf 3293455)) (node (node (lf 101716168319113) (lf 11408850977) (lf 101716168319113) (lf 101716168319113)) (node (lf 1468220762757849094) (lf 108861583835156) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 7584161865) (lf 1126010965705261130) (lf 7584161865) (lf 7584161865)) (lf 3490125))))) (node (node (node (node (node (lf 155655) (lf 3539279) (lf 155655) (lf 155655)) (node (lf 828759099802173576) (lf 1071947978161569825) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 118211393151111) (lf 130851816718356) (lf 118211393151111) (lf 118211393151111)) (node (lf 66527500509225) (lf 1108000964973756498) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 24740957921293) (lf 837759150552727568) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959233624260750) (lf 7305676339897124077576) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405666967695) (lf 111061815083046) (lf 131405666967695) (lf 131405666967695)) (lf 16577880275)) (node (node (lf 1728659) (lf 927833893154439208) (lf 1728659) (lf 1728659)) (node (lf 11437512784544570728498) (lf 6567779557548658819084) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 119311441748167) (lf 747687705881919524) (lf 119311441748167) (lf 119311441748167)) (lf 9372076526007534436538)) (node (node (lf 1288081172622204942) (lf 1080966176089964602) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 8389107757) (lf 9530310670) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 1125993373519118378) (lf 14832804045) (lf 14832804045)) (lf 3490065))) (node (node (node (lf 1006706695) (lf 3490145) (lf 1006706695) (lf 1006706695)) (node (lf 24741897609229) (lf 78074452492296) (lf 24741897609229) (lf 24741897609229)) (node (lf 972891882211819656) (lf 9224119715764967358484) (lf 972891882211819656) (lf 972891882211819656)) (lf 68727060930605)) (node (node (lf 918828892453707914) (lf 810737553325326360) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11879686313) (lf 1062924286098735112) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092016033906830) (lf 135251339690026) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 66528440148023)) (node (node (lf 117110136316053) (lf 963864889196724268) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825655833) (lf 801717706465624076) (lf 3825655833) (lf 3825655833)) (node (lf 8120901717) (lf 891802893958037540) (lf 8120901717) (lf 8120901717)) (lf 115457138711704186634616894)) (node (node (lf 1368227) (lf 1080976071694614604) (lf 1368227) (lf 1368227)) (node (lf 4228341791) (lf 8781397854696597929998) (lf 4228341791) (lf 4228341791)) (node (lf 6375989279) (lf 8781560004074392862770) (lf 6375989279) (lf 6375989279)) (lf 3227943))) (node (node (node (lf 40134926016521) (lf 3342709) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304812884109) (lf 8781316786604770230280) (lf 130304812884109) (lf 130304812884109)) (node (lf 51132458688525) (lf 9076689878363098628116) (lf 51132458688525) (lf 51132458688525)) (lf 69826572574799)) (node (node (lf 6420178585566483398790) (lf 837759151358033948) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 100617462112403) (lf 7748272099076415275020) (lf 100617462112403) (lf 100617462112403)) (node (lf 16174948557) (lf 135253218738246) (lf 16174948557) (lf 16174948557)) (lf 66528440393833)) (node (node (lf 972865490711117960) (lf 1116988376039227438) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 16711622825) (lf 8781596011980690964492) (lf 16711622825) (lf 16711622825)) (node (lf 51133398278219) (lf 765703203903062054) (lf 51133398278219) (lf 51133398278219)) (lf 1056893)) (node (node (lf 1324087979945549830) (lf 1117010366271782998) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 17114325167) (lf 891790799330131982) (lf 17114325167) (lf 17114325167)) (node (lf 1827033) (lf 9076870038840868192306) (lf 1827033) (lf 1827033)) (lf 3309875))) (node (node (node (lf 2885787659) (lf 3506557) (lf 2885787659) (lf 2885787659)) (node (lf 97318524510351) (lf 6567779555349635563528) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132620) (lf 9076870022348193775636) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9372022478413690945710)) (node (node (lf 114908697059465) (lf 900809546275553310) (lf 114908697059465) (lf 114908697059465)) (node (lf 93089501971846011145191444) (lf 8781316788803793485836) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1744981) (lf 16509747304) (lf 1744981) (lf 1744981)) (lf 1702428837122097210)) (node (node (lf 981886983952629898) (lf 900819991971561526) (lf 981886983952629898) (lf 981886983952629898)) (node (lf 12819325099) (lf 81373390077966) (lf 12819325099) (lf 12819325099)) (node (lf 16846119123) (lf 801734199140040746) (lf 16846119123) (lf 16846119123)) (lf 3449251)) (node (node (lf 31338833174565) (lf 9150512881256066826256) (lf 31338833174565) (lf 31338833174565)) (node (lf 9445588753034933305504) (lf 9076861011850404134926) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 958573) (lf 1107994367904088134) (lf 958573) (lf 958573)) (lf 3227975)))) (node (node (node (node (lf 1204359) (lf 3293523) (lf 1204359) (lf 1204359)) (node (lf 1342097980676988938) (lf 76974940848136) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1035945575462789254) (lf 6125057704176870785044) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15906726059) (lf 1108015258624950376) (lf 15906726059) (lf 15906726059))) (node (node (lf 81000834017446539126980612) (lf 954852740864573456) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719377) (lf 9076563770976462258184) (lf 3288719377) (lf 3288719377)) (node (lf 131406606491851) (lf 130853024677926) (lf 131406606491851) (lf 131406606491851)) (lf 16309182643)) (node (node (lf 29139004497941) (lf 1080956280485314600) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802505322675) (lf 738667312487628812) (lf 135802505322675) (lf 135802505322675)) (node (lf 135804653068499) (lf 765702103586127908) (lf 135804653068499) (lf 135804653068499)) (lf 114852675792889672121417788)) (node (node (lf 14966579343) (lf 918844286085726280) (lf 14966579343) (lf 14966579343)) (node (lf 12685107357) (lf 135249460641806) (lf 12685107357) (lf 12685107357)) (node (lf 14832738461) (lf 9224443987032766529578) (lf 14832738461) (lf 14832738461)) (lf 3424537))) (node (node (node (lf 4764852231) (lf 3244399) (lf 4764852231) (lf 4764852231)) (node (lf 90673421238059478307651596) (lf 7748272096877392019464) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1486230763086635018) (lf 765693308298412052) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 139104396091627)) (node (node (lf 43433863553039) (lf 927831143637172248) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686377) (lf 1125974681821446152) (lf 16174686377) (lf 16174686377)) (node (lf 7583965263) (lf 115460666966066) (lf 7583965263) (lf 7583965263)) (lf 140204444672215)) (node (node (lf 954862087250813074) (lf 1135001675037114412) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8120639541) (lf 9076599801972504543244) (lf 8120639541) (lf 8120639541)) (node (lf 14564384981) (lf 1071946878650482724) (lf 14564384981) (lf 14564384981)) (lf 140204578889951)) (node (node (lf 29140078370853) (lf 963883580894396494) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341879) (lf 7748398200965493506062) (lf 8523341879) (lf 8523341879)) (node (lf 17114587355) (lf 8707809056576439468082) (lf 17114587355) (lf 17114587355)) (lf 3522857))) (node (node (node (lf 110511187370119) (lf 3424633) (lf 110511187370119) (lf 110511187370119)) (node (lf 8707709976289488486540) (lf 91268592222216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027432139) (lf 8707773011286746021908) (lf 14027432139) (lf 14027432139)) (lf 1648386740367253582)) (node (node (lf 7600842271574581174406) (lf 954852741669879836) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 6863008549520194945170) (lf 639588120685297676) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16174948497) (lf 129755928952906) (lf 16174948497) (lf 16174948497)) (lf 113643749955257345633878072)) (node (node (lf 12550660253) (lf 837768497676632116) (lf 12550660253) (lf 12550660253)) (node (lf 33539064487979) (lf 1062926485121990668) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439179) (lf 8781541983078813581350) (lf 121510733439179) (lf 121510733439179)) (lf 2105597)) (node (node (lf 127005338443943) (lf 1117012565295038554) (lf 127005338443943) (lf 127005338443943)) (node (lf 401441) (lf 9076707889463073259534) (lf 401441) (lf 401441)) (node (lf 1777873) (lf 8781560015069509140550) (lf 1777873) (lf 1777873)) (lf 3359035))) (node (node (node (lf 5033517067) (lf 3441023) (lf 5033517067) (lf 5033517067)) (node (lf 131403519221903) (lf 8781388844198808289288) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028197556295) (lf 93469494558756) (lf 61028197556295) (lf 61028197556295)) (lf 111225898279995991998988336)) (node (node (lf 7674566190327676371080) (lf 981874339568369694) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 101716973625493) (lf 93467883945996) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307530389) (lf 135255768875116) (lf 119311307530389) (lf 119311307530389)) (lf 140204713140411)) (node (node (lf 10478164998020239958036) (lf 963870386754863158) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 16845856947) (lf 666610817155891214) (lf 16845856947) (lf 16845856947)) (node (lf 6241869909) (lf 7748524317148222898218) (lf 6241869909) (lf 6241869909)) (lf 3178761)) (node (node (lf 57727112224777) (lf 7896107275837910876200) (lf 57727112224777) (lf 57727112224777)) (node (lf 1736904) (lf 9224443971639603740686) (lf 1736904) (lf 1736904)) (node (lf 16040911047) (lf 1071967769371410506) (lf 16040911047) (lf 16040911047)) (lf 3539273)))) (node (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 6862972516324592599178) (lf 6567671468958578475016) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99135754527527676485877768) (lf 738671709728833556) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846250187) (lf 135247850012776) (lf 16846250187) (lf 16846250187))) (node (node (lf 112711552835723) (lf 1116982327450206224) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703085) (lf 801715508247674888) (lf 7583703085) (lf 7583703085)) (node (lf 122609439662223) (lf 97867943788586) (lf 122609439662223) (lf 122609439662223)) (lf 8121131061)) (node (node (lf 46732801187861) (lf 783720904101576748) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 6567806579146423091212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999917878962176198) (lf 9224137738959569895460) (lf 999917878962176198) (lf 999917878962176198)) (lf 1153060609606910140)) (node (node (lf 270365) (lf 1080973872671359048) (lf 270365) (lf 270365)) (node (lf 16980091061) (lf 738668411193950222) (lf 16980091061) (lf 16980091061)) (node (lf 6376087639) (lf 7453376416366379712562) (lf 6376087639) (lf 6376087639)) (lf 3473693))) (node (node (node (lf 13355786375) (lf 3342703) (lf 13355786375) (lf 13355786375)) (node (lf 95119232770189) (lf 9076437670186895654920) (lf 95119232770189) (lf 95119232770189)) (node (lf 129207314800843) (lf 8707664924895688933396) (lf 129207314800843) (lf 129207314800843)) (lf 132507057627309)) (node (node (lf 81605370723245044522893318) (lf 1116982327987077144) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 32439284441139) (lf 1125974681821544456) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965257) (lf 11946328114) (lf 7583965257) (lf 7583965257)) (lf 140204310323383)) (node (node (lf 10330573028833030774804) (lf 837765199141748782) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12416639157) (lf 891789699818504204) (lf 12416639157) (lf 12416639157)) (node (lf 14564368585) (lf 9224434976534976888868) (lf 14564368585) (lf 14564368585)) (lf 140204578693311)) (node (node (lf 810742502202319010) (lf 1135020366734786638) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12819325111) (lf 765690009763528718) (lf 12819325111) (lf 12819325111)) (node (lf 14967038111) (lf 97864320352306) (lf 14967038111) (lf 14967038111)) (lf 3309867))) (node (node (node (lf 110512261243017) (lf 3219847) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941189349415) (lf 111059801817096) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886871693) (lf 9224281845351552991252) (lf 130305886871693) (lf 130305886871693)) (lf 140203907735727)) (node (node (lf 82208726765350394861289480) (lf 1116982328255512604) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8929061901273685835922) (lf 6051198665889813790732) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1522266157712302098) (lf 14093713490) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 1153058410315055288)) (node (node (lf 14698373277) (lf 954862087988478004) (lf 14698373277) (lf 14698373277)) (node (lf 11585104751533025091626) (lf 8781713105571002810380) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 122610245066955) (lf 1071947978162110502) (lf 122610245066955) (lf 122610245066955)) (lf 3195139)) (node (node (lf 127005875364007) (lf 1135039058432458864) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564849) (lf 945833994858676238) (lf 1564849) (lf 1564849)) (node (lf 1892515) (lf 1062958370959196230) (lf 1892515) (lf 1892515)) (lf 3375425))) (node (node (node (lf 13624254603) (lf 734170311808974864) (lf 13624254603) (lf 13624254603)) (node (lf 105015105872015) (lf 6567788562548890320904) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197523471) (lf 115459727441956) (lf 61028197523471) (lf 61028197523471)) (lf 132507192107185)) (node (node (lf 1204243) (lf 1144003926154002462) (lf 1204243) (lf 1204243)) (node (lf 846777897163571348) (lf 115458116829196) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14564368533) (lf 137454926381166) (lf 14564368533) (lf 14564368533)) (lf 140204578857147)) (node (node (lf 12684861589) (lf 1135007172595253302) (lf 12684861589) (lf 12684861589)) (node (lf 4094124085) (lf 9076464695083194810382) (lf 4094124085) (lf 4094124085)) (node (lf 6241820701) (lf 9076689890457726533674) (lf 6241820701) (lf 6241820701)) (lf 3293453)) (node (node (lf 101716168335525) (lf 1071934784021995534) (lf 101716168335525) (lf 101716168335525)) (node (lf 1468220762757857351) (lf 91269397528596) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15503777959) (lf 1071967769774112842) (lf 15503777959) (lf 15503777959)) (lf 3293515)))) (node (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 8633913991695749628042) (lf 8707493781512778776584) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912455614601) (lf 6567788569145960087572) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 1126035154961088628) (lf 1941613) (lf 1941613))) (node (node (lf 112711552966797) (lf 734173610880778264) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702701) (lf 909801898499457032) (lf 11879702701) (lf 11879702701)) (node (lf 8191291231262545068174) (lf 11409358890) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13724936103172250435636)) (node (node (lf 117108257235091) (lf 900814494413422636) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989974220161190) (lf 8707628891700623392780) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1108007568553951430) (lf 8707664933691781955620) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2089087)) (node (node (lf 1319069) (lf 927853684363739212) (lf 1319069) (lf 1319069)) (node (lf 9298010295745849426076) (lf 6567788565847425204238) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6376054863) (lf 9076689894855773044786) (lf 6376054863) (lf 6376054863)) (lf 3473695))) (node (node (node (lf 891803995215036551) (lf 3457393) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 130304007577741) (lf 6567707497755597504520) (lf 130304007577741) (lf 130304007577741)) (node (lf 1053962173263995018) (lf 7748524305053594992660) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 1080994218401956012)) (node (node (lf 113811198713999) (lf 774708756574732316) (lf 113811198713999) (lf 113811198713999)) (node (lf 1378131176279400466) (lf 6272532573176966791180) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 14027448521) (lf 13288407110) (lf 14027448521) (lf 14027448521)) (lf 9372063017957968232630)) (node (node (lf 119307280490633) (lf 954858789453594670) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416622761) (lf 909804098328018956) (lf 12416622761) (lf 12416622761)) (node (lf 14564270233) (lf 1125990074984333348) (lf 14564270233) (lf 14564270233)) (lf 9445881521099733975230)) (node (node (lf 1368103) (lf 1135023665269669972) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 801718805977251854) (lf 12819292335) (lf 12819292335)) (node (lf 9371950412022486253726) (lf 1062947376379822130) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3457327))) (node (node (node (lf 900812294652502150) (lf 3391869) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 34637770743823) (lf 9127755784) (lf 34637770743823) (lf 34637770743823)) (node (lf 15906611405) (lf 9076743921558627172372) (lf 15906611405) (lf 15906611405)) (lf 9372026984762366017710)) (node (node (lf 79724190736521) (lf 783715955963707422) (lf 79724190736521) (lf 79724190736521)) (node (lf 29140480991253) (lf 7453151215494289850380) (lf 29140480991253) (lf 29140480991253)) (node (lf 981902380739747986) (lf 135254024044626) (lf 981902380739747986) (lf 981902380739747986)) (lf 69827377979483)) (node (node (lf 14698373259) (lf 1116991674574110772) (lf 14698373259) (lf 14698373259)) (node (lf 16845873339) (lf 1071933684913651724) (lf 16845873339) (lf 16845873339)) (node (lf 14967070923) (lf 1071947978564812838) (lf 14967070923) (lf 14967070923)) (lf 3293443)) (node (node (lf 8486322021408760414342) (lf 7600743184681767469072) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1548449) (lf 1107963581578412046) (lf 1548449) (lf 1548449)) (node (lf 133056612319394) (lf 1062958371496099910) (lf 133056612319394) (lf 133056612319394)) (lf 3506497))) (node (node (node (lf 1400971) (lf 774708755769425936) (lf 1400971) (lf 1400971)) (node (lf 8781505959783715651750) (lf 8781397851398063046664) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405666967755) (lf 135250937036836) (lf 131405666967755) (lf 131405666967755)) (lf 9445818464107209818288)) (node (node (lf 1220755) (lf 819747502097350696) (lf 1220755) (lf 1220755)) (node (lf 1499191) (lf 9396191244) (lf 1499191) (lf 1499191)) (node (lf 48934106587207) (lf 6272640672762163413028) (lf 48934106587207) (lf 48934106587207)) (lf 9372081034555501134010)) (node (node (lf 121508719730837) (lf 927843788759089210) (lf 121508719730837) (lf 121508719730837)) (node (lf 4094074925) (lf 97866064740366) (lf 4094074925) (lf 4094074925)) (node (lf 14832853205) (lf 8707809052178392956970) (lf 14832853205) (lf 14832853205)) (lf 3375377)) (node (node (lf 6789194545579406164104) (lf 1319016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 118211393167559) (lf 111060607123476) (lf 118211393167559) (lf 118211393167559)) (node (lf 8121032745) (lf 9224480033421971603530) (lf 8121032745) (lf 8121032745)) (lf 3359055))))))
set_option maxRecDepth 524288 in
private def p30544 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb0c3da82108fc30f442e1884f0fc11f5e3eb83d08fc70f443f187e08f8b0b0c10987b58f6a1f127bcc5ef0932129e01d8410894301c406f80a4850f129c2e484a085030a041eb82869eef03f426a4f758d16177a71bc02f1c6d1d763ae800a9ee7035405a4f719c5a1f02741ce8303911df640e877c9edf00dc00c475b8eb6002a7b6c45508793dae01a80188d571b1c3554f6983da071a425c565088120ce419884a90b720cc42d4f679c5a1ec27b2c44307d93d867b083fc905f21244174f639c8210ca3afc00b0ebe1eaa7b0c7e70e42212441786528fcb002c3f288570ead3b1e42b8ec69ebf1c843294f5d8fe2194c416c857105938ee0378e3a9eb711241158e6a9eb30bfc0e44e6b9cd608427abc021011d19ce3a5829b0c0a19ca7aac2a901e13d4e328842f0fee20d27a8c5af0e853d3e2da85149e9b389c1064f4b899e0ac40794f49873a1c6a7a3c4c50b021742338c74b0ce13d1626680f09e870a443374ec98b121c620c0c19f0301085610a8ec89e8304242724f3f87121c3a79ec79b0f193cee19d8f2c9e7317142e484669e6f14c42d984bf0ba1206e30486668f47065425580b10f0b170c3c2818a8a9706242a5881b0f453cd629281369e67065c1c2808702e53cc63a385750d3a1c42618c2e105ca30c2797c07708753cb629a814881cb00cc07281fb00b93cae12c8e748fdf115403b80a28f131e243f187ee9e53210c3c3c8290f0d3c9e14e84bb01b13b860398ee09e4b15f47778f1f0e213c8e20e83ec9e43066419a852d026e3c24367476b8afa0e243b54f1f90ce1e6641487989e3b107402f476d8eda1e8a78dc603066639ce73986729e33107402e4f1780663b7278ac3890afa1c3442f86ca82df065c0b74f13865e065c296810f026d1f6e1e881390fb61e3e428878e9e231f6c1e84f0f820a0bda76aced507a11e0e0cc813b01ba1e3c42887829e1b05d409647cd90da1f323cac79502e13c2e19a86cb02763c26429879190521e4277bc07d1ded3bbe1c48172903f1a5477747858f36207a3b4c7690f09206e3b6881a8ed71c44433876b0f3205ba783c8390f3721b43cd4f0589ce0fc2781c1f903753c060d480189dff1ea472282be9dfb03fc00c41bb834a06ea77dc3031ce93be60398018907f1da441f4ef7807200623d7c76d0f5d3bd604080189de7025c00c4ef1853a12ec3394eef87061c42776c3890afa1b3c388885f909a1996430885e8cc719942e986629dd706ac346836f020a0b5a774c06d085d3b9e03c816a9dcb0dcc0b5480d80162034419875c82bf057c0ae80189dc717b432e48558bde10423b7c8550edd3b8608380189dbf041c76ec07900313b6e2a484d69db31d342dc85d09daf0f443668ed58ece1f6a0a9c15502a60062769c0730149204e25e83ec89d7170c40984ea90d721ac436885c9da3067c1c783b707cd3b3e2c58ecd8b1e0fc2765c12507dd388e1f083d51c453b2614f824e9d8f1f941fd4e698a6e13ea0b3c25b1cd105960b3801302c91b0e25f86c29d6b14dc1f84ea78ea63a9a341c7530d051b0e2d68ec51d6a1b0c29b85d09d8b15fc2c083f09d871d4429e86da9d8303fc09547d98fb20f4275ac4bf1d6a174275fc43508cd3af67438ebb8a7e3ae629d83ee9d533aa41e84eb7834e00620ffc1a5034e07fa75ac41b093d1b0e21a83f08d7f1afc2ea86c29d671a2416a4eb180e60282757c6850d753ab61a982c2909f1db4415482783960c523b3c767109d1e562e1879510c22082173c3a305cd204e410886110251ff63b588270b85100e25f8403084d08c61c382308f7b171c24f42318af218b4118844d0f7a20a43fe4eab87a239e4754c7d70f9721b443542e786ee0c8c15b83d105ce1f2c43087d88db314f436c4ea789961a0a752c60b0c813a8e1b2830d0d1a0b5a750c60b0c7d06d61538393036a092274fc6850bbd3a761c982f49d3717dc2ef4e9987260a9c1f341458342051274bc60b0bbd3a562f882790e6a199a749c58d0e393a4639a865e9d1f00f400c4e8d834a0bbc0fb81ba9d1304ac74481308f6b20cc3da4e8b888610c2744c53b1d0d38ee2178e3b0421052e0d0853f02953a1e0d0814a90171fcc4054e858bde177a741c0b70f4e1dee424877a9d03186c220472b8e8a16843954e7f8bda177a3acc7e50eb21fc42174e7d8e5a17b436247cf90da1f3a73dc7450b4a1caa73cc7450e5539de43087949ceb1d2c3388e7387a220fc42087dc9ce313d4271485990922162737c075046e0282736c6890bbd1ffe43687fe9cd738ec71e4e699cc6399e71f87b09ccb17b436047eb903a1faa731c06b04b6084a3dcc42707dd1d963b287b89cc31edc3b0c00b0ebf1d843af4e5f9c660fe23d6c7650f591de642b87789cbb104c1f64e5b87fa39663f2885710111fce42487f29caf0c141614e5588aa0fc23c5c8550f15203e40e880e9ca720cc4064e518062071a727c80f103a1f1a726c02d04c60722725c1c91c931e943e04e4785c20b02722c8330f89390e2188e4180161fcc424875a9c7f1e940e24e3d80de10c271cc0711c7138ee3db87f7903a1fda71cc03b003138de2198e3587fa38ce71687f09c6301c400c4e2f8f6e084a716c8570fc91ece42487b29c5700c4714c1c91c4f1ec43d2c8570f4938962fa86bc9c47069c0d4827c9c4312dc14d86050ce1) (ReplayFast.packedGroup 6 0x414e48789150c9223ea828c94b0c8e2512827c03b1dbd41363328756a097041416b5049820a3b72502ce931e523a8a500ca050bc62802823c06f085d411603f8371043d410e21a856a9e6b019479a504186d6087a81fc79b031140f621383eca07707e481d44578c1a01dc22b843ca07700d40ee503980ce083a81bc02b204540d6304865ca067183421e50318cb61d0a817c00d01e203bc156805ea05b01f400c502b8732093a814c03d03c1015e02b83450299409e29b852f0811409620d83ee9fa71a2c2b38fd2a0471f941fc502186760c5a80fc2a301e92a660148a98a03b00a452a41b7858e06da7a8c2551ea1406e237842e8c4711bc3115019837206ec11082d91fad27fe50089ff07cd1ea612e87a8a01303f480450179cc2084280ac567020e3f0a809c1a50bbd3e661108f98a0230a9c127500f8ace1c1a806c393053e0f9a3eac7d507a1402e2f7840c9d23184413c8e908f6b078c3da5009860a0afa3d4c0fd060a070c3d387a90f6639141078eef057d401e2638682a00b17846724f918d1a0bac7c847b5837606e416c8221057e1ed4107500385b206ea800c8330f513ffe19c81ba9ddb00bc7764ffd8bc232fa7fdc5031f4d3e4e07d8f929ff313042064f9380523e4a7fbcea90e5138162f385e11c093fd619f82069fe7179c2f08bdc9fe317846714fef8cc23fb615880ca9fd713247984fb58456023a328cfb50ff118ae08482d68c4701bc31186210c5619441078765106d3fa6722875c9fcf120c3814fe58b6a1d0a7f1c7050dfe0f0c3a64fe18e0e1bf47efc3910e393f761cb871c9fb70cf436b4fcf9f9e028a7ecc10905a93bb62388eec9faf08443da82c08ab31a2c00b85589fab110c1f84fd3820e138a2acc3ef07e2138c27085310ab10c7e4b7831b863e0f5418d4eed9dda0fe27e8c4431c793f3e1cc824a8ab315647a3454b8b3a152a7e6c30514a53f2e298851c9f9307ac50e4fc78aa215642e84fc58b121c127e1c68b09c93f0607080a09f7f130433f480b8866202c26b4fbd89d213527ddc77d0f6d3ee640684d48c4701bc3114fb7854609fa311c42f1ea61fe43118fb58eca083a7d9c41d07dd3ec619a87e08e07106420647018e0617643804faf84c2083a1fbc46f07ed3e5e2218f969f5b1a3416b4fab8f420f427d4c25b005a0722714ce29041d3e9e01883fa9f4b200c3ee4fa387de0fb429785870ba13e8629986d69f3f104c27383ee9f3b0d3417f82d69f37096c1074f9983c606e27c6c5e11f1938d601784711c6a10ba7cbc3ed07e2104c27383fb1cb23dda7cac7610f8e0afa7c9c01d0ea13e461ae82d49f1f0ce418c4f8986be3e227c6c5e719c93e2e26480f29f130da41f34f8789ae15140b24f858a8204ba7c1c2f103793e062c8839d03013dfe399865c909b2134332870c9efb17c41368f7b83ea07727b2c46107e13d561e081929ea30bfc0f047778eee1eda7a4c27b03b93d0e1cd871c9e7f14bc1f74f35804e035400d875b0eea023a792cc8d1e4317846454f1b871a093a3d1c3b10f453c56346836f1e17041416a4efd84220b04777c22105b206f2776c42f1d93104c7b24ec79d8e19ca1fec02f07f93a6603980ff02ea05a2436c41d006e016a430c449085d0ff623883fc8a9706542a5485785363c6a428c7471e29212e0cb8f2490931d1c77648418e923c2a3b5c1970ed520ae040884a90531d2c7a148278e923c82412c1991e69208e3a38f3e903f1d2440f4821832e3bba40ec0731df9206619f8e98900b0ce441346cf8e921b3a366c7490d9905c60cb817082e7065c0b947278e8a1c9a394c7450e511c8e3a287228e4b1d1439240d78336035a365c7490d951c2e3a3870a81bb066c06e40d983360362336c74b0cd919ae3a5866a8277066409d4137833204da09ac199026904e60cc81388e1b1d1c38647118e8e1c42387c7470e1d19be3a5866e8fab20a440247a190521e823a8c7d50ea11f263ea87c88eef20743bb48039082200a3fdc8410ff51efe42087be8f7721043dd481590a2205240bc86110311f4643087d08fbf21b440b477590921dd23b8c8570ee1170e41585c28fbb20942e147639046170a3abc8210b850f463ef83d08eab1f741e8400b8eaa002a3a8c763001519ce3ab800a830f06540c34189832a06220c2c1950309036e0cd80da831706540c544b7896e19ca3a6c74d1ea11d3e3a78ec88db31d4436c4f458e9e3d22798c1a31ea93cb60d18f449e4f06847964eb383563aca10ac38d04293bc61c18f309d47066c7934e938e963bc23a9c1a71d4506763a78e9281eb068c07a40ef834603ba076c1a301d903ce0d180f281e3068c0784193833a064a10cc1a90431085e0d482168d031d4c340467f8ea619fa33ec7530cf919ee3a9867a9c431d2c710414d834205320a3c1a1028d05260d0814883b3069c0ec41dd834e077238ec74f0e391b6e3a886da85af06ac16b41df834e077a0f0c1a703c1076e0d381da8e871d343a146d78ea21b5a36ac7510da91b4e3a886d2837306940dc41b7834a06da0dec1a503790b4e0d582d285a306ac16842cf83560b3a16ac1ab05a908760d4821c843f06a410f421b8352086a3a0c74d0e811cfe3a6873e8e7b1d3439e473b8e9a1cea38dc74f0e351c663a787188e2f1d3c38b4f4b83463d2a79dc1a11e753a060418e80909f)) (q (ReplayFast.packedGroup 6 0x424678f81708c5f18bc2ef4fb18a5a3ec2356c7210d59420684080dc8ca311d413086509daf0cd42968ed6909b16a484847cd909a1b3a183c7d70f9a0c1a83cc749066a14b483c86cca33b1da43aa4fab864e3eac0c5411f823e052273ec72d0d7a43b473e514188aa3db421f91410d860fb23acc33706390fde23783ef07e2104c221875907ed466e082835b05a90d661ac82d5002608728ccc1c7232f00c480e4f9b80d63e6a78bc5d71e2d46561a081270a7605328c9c589073a04940c0519180be03ca87ac61b21e9463e04f910ca31b0d0c36d518b855203d28c4c453087d461e0188750a30b103c25f8410a307051c29a853b09b946061c982f2a2ff0e6c14f8248a2fb1a143058706a0db41b4109517b887e12f422051798b02119a7adc0671eb5432e12280cf08c618fc8658640a0ab107482a50d386d601fc17682cf05aa1764820821d03760a7c1df823521a545de0d4824d124141ae1b5906aa2eb16f439f51238b020fbc26291229057041c415856504e71764272426784e6099c17d5173820a0b5419b82d6a2e3115421d51178c1e445a7f0c6171fc143761db81bd21ba06ea85ec4bd0d16425c3458fc3217a138a8b7c613088145b681985ad087d45ae72e83f883471cb4771419f8346067c0504f01820e3c028b4c78f1e21459e2d483b5031545961c4870c85873fa41615163867e0cdc0ef51618bb20e4c1cb8640819f09140de40cd819a0034067515f85f60d6c18c515d82c2456e2c2818084a3016402f84cd1e61093612683dd04a1456619b81baa2af017c02c8531099a0f9a8aac29d097619c228fc3c50b7a195c3a1451b8a3e171c28d51538a6214528a8c0ab229f0ec40c5514d8b7a064a8a5c45507d9452629b852f081d0906121823d05f508ee11d824105f5451e1e185b50d721d0a8a2c41b081d450e1cb874ea28301f4246843ca27f104433086630c2242927fcd1011ff21a02753cea71ff21a0a89ec2a5218a44048614f49807217c47a4513ba2021a04267805ca27317d474f513781da07d489ac2a9037144ce2f8803503f2417481d8f7d037609e45009063806a366c1a081ba9b370164796906297772eec6cd847508ee365a6cdcda708e2366a5dec695196d2eee5e08bbb08de2ef2832c23720c9426e11c863ea0cb086c10e909b20c944c62d786f90e7d44be29e912d8a720fba818c3c7206144ae38e8700a25316e4893c3c30e7d020e041861b223a43d2892c65d0cce0a9434151238b560f9c890c5311e7d447e76885b307de14bc1f3511d87e210fc1f685370b5a15fc25f83e6a1c716ac871511b899203d288cc33b0629443e11c8640a0cb08dc8329105221e06f2405c5491015445e0069111843a086c0dc81bd22120e2c888510f8716443a88ac6150435444e2f78660a2230ee4887c2a105f544362c78180a217162c0c05109837a0cfc0dc510783fa06ea882c23720ca0cfc0de50c3807a430a881c0d5009544062658680a1ff0e5c86050fd83f243ee0dc90f9872606ea87bc03d082143d6041843ca1e7152426c50f1897a128a877c395037943b629986daa1d716e43a050318b7240c2814c5f7205143a62d685b309c9439e2d7873ea1cb158c7e150e38a623cda419c475086520c64198830a1bf17dc01e81dd21be087a870c45108360f9a86fc21b076e437619c90d4a1b70f042db8192a1b30eec0c950d78b7616f4333506b8c3641aa86ac2a7071a0bea869c33905f5434626584268343068c0d0803503f20162867c06b0ea1433634784e0a1970e5c864c6330e9e0fc2863c63d0c7e0e5c2c68718a18b130432c82a50d01430e2fb840ca183174c320863d217f131c34050bd8a5e42ee2d983e68ee717b439686ba811f023c02587710ee542e62b1843ea16f1a3416a50b58ebe071a7edc65d017e197a359c6b31fb5429e31390a6a16714bc26d8518a1630d1c36d50af87460c8c3ec50ad8afa023431690ab82e23c7c38750a9865e1a5436550a7852e19ba852c5b507861ae439f50a3834a0062819c45320653ed615880f48eef08ac7da8777207142862a086daa13f158c345843f0026138a73fc6851cfd427623183eca13701d410d83b9043942661e3865ca12f16042c384e2a01b029c05182a901e513ce2798fc7826204b41a08e86940328048064559940215627d1ca011f453e265008fc69e8f28047c44f3794023d1a768ca011e6d1b0e50086c29033280440c45d194023b421f3ca010ba10bee50083e685f30bec1ed82f89e1f0e547875095805e0fe2106cf9904193bde0d38ef6a127244c487862711f142461da8728a11f1f2c394508d820e159c0b1508b82ae1bfa844c5db0bba421e37e815b0dfd421606f805aa10718641b8821ca1031da43cb507f87f23b24823507d89ea0fc2822c619208941ee03f810502d51f161a987c48f1301d405244178f12105a83cc7670ec541de01e81dea0eb01cc0ba80a6a0e701ac05a507180663b7a837c0810aca10fa836cfbb016d41ae041821c9edb01dc7b65069882611c40178e5f1dd1419e01e840ea0cb08dc0dc5063806a07e402f5061830205823cac197070a02343ca4f19806e3c6282fc7690f3d41760fc81b8a0b7088481c4e6d835639b275bc03900f23ada328c06f0ca1400e0f19002a0b318242ef46518ca210ba82bc263005a071282ac037081d) (ReplayFast.packedGroup 6 0x3eaa6cdc0351b351e8e2d387a29c6f01b471b4e738e9639ca6e0c0751b81068601a81a0a3df00dc8f751d18c2e4742831c3e120c5448e89183f090971d1c425525381f2494a24bc03b092d482e2f8920aa3af1a1c8eb4671895e19c28b6c60d22d942160199084965f0204597480981022022951c03b20594a8612d8b9aa53f05ac1e28284a53b0d0417a5139834e44e2134c26905f54a6e1578ea6a533122c42a506580ea41920cfc075033d4a5e0d28e96a52b01ec10e52938b661b12253c48d094d4a460828c82a4b704146585247860a3ea290dc0ff15a9370630c925a8fd31fa43f68e450f5a40247278e56965f185c92348098c2e486a3e7cdab1b82115c59747c18a061f0426a880910221e943e48e4f20110d5e3e783569ca300c412e820c9c9f0b6415b81bb03c639423e0c5031c9e395a106cf4d05b20b043e087c30f4a1ecc10681c49e9b06ec0de81e304423d340e2528f8a5e1b02946c1bb037a07dc11d528b8cca1c42944c2ad01e54a1e12d8bd4a50b0ce418b528387921d0a940c05f00b649fe1568200a4fb0c14726527b80ca2bba7b4c0291ed149e611c81b8958b019c56251118c1e444293bc013048a46bc02a80a4a49317cc924527584c2084a920c5f324810b0e0378353058549ce0378432a223004c11c9110a4e3431c0de526f8f56071a936c5b50e813dd63088f74a42f01ac90b5243a4861aea53ac35314e940362c5900ca07708d47c141a1834240ea935c2710c2a437a934c18b24cb1db443a525f84ba1d843d587b724c93a7e30b8e9e833f067c92f526784ba49961078f99038915562aa843aa07743f481d81f920ba077c0dd829f077e458c17d5263a2c62802930c3c30629490636086bb2482104292fc61520c949761de8742a4b741940cfc237033d349e1718d26a42f00b490b5259878e196c8755257820e336a92ac38b05ed494e17182bea4a30bfc814446588ba1192927c3db0291125e2898497082147068e0805ca49b0f5c125524b82da0472924c513092a1042923c569087d2c960338b24a42f1d8490b4f5388ea3d4a922c3bf04f9490e3609241878643aa91fc50b081d48f60f681c4a47713a426b5239867a1b6a71bc4711c6d48de1a98212a46b03fc601523381fe2ffa917c107245d397e72f842ea4631fe480d4f719ee20b02108c22b042148be07f8c00a45b0b946df5223a4461c3a915c0591e5a017a914c2df15d1489e6718493170d4866209921883e338840f887af1089489617082df185d488e42e87df8fbe1532910c0650ec13bfe77f81c6a43f14dc29d9084a43b00ac52f521b8ad2110290cc0d300b9485e3db8f9aa42b037c02c521383f23d2272dce5b09a90fee28183fa9a3b34740f68d0082370b8c08d521181be003c84291bfa37e0172907c14500b1483618886c0a41709c40f04145828a052429f805ca41317142e5851688cb11941f3520789fa43da902c41308d2430a901c2ab056202927c5c0a11f16029a900c393049547fe17a8395025947f629a8e86a3f709b40ed51f987160bd28fbc31103b547d61df862a9c9f393c26a51f38e9a1bfa8f8c3b705f53e3e0f08f8f03b947be20f805aa3db0edc1dc9028a17711048bd90baa3d71cb437e51e987ea2e028f3c0a3073202928f2c3c50325478e5e082e117d5478615180f2a3bf0f1c3a04247848e08fc17d51d78212475a8eec53500bd476e39686bca3b309c40ee51d786220b4a8eac10905a5474e2bf8587087d400629c86d28d57400435551d18ac642e485e8440a39f15141024f0b86d63c2a8e6ce87029614d420451b7901a135a776c06d1dd93ec60cc8fb09f5706647d54d9b83f2366a047c01b011d1f6e0cc87da9ce7066c7394ed783323b5a8afc3b722bd41b6035906c8eef019c3bb47958af61e5242bc74910ad1d561d18754a0f3066483c514180ee4502831c1f920c544de8999136a27f17bc89f5133834244ca857c377215d438620c90e0a1bf437c814511da23a10f271ac06d1c69212e1c4884a9083066442051ab897a46ea8bbc29d236d19c61488670a2b30ce48ac516d88a645b2869c1a522ed42b608290d29cd701bc7354e7f8c2239fa787c387215904860908f0e8ed71d1c3b542198c1e08628cfc52d2355462625d919ea2cb15f48b2411f8a76047a7a0c60d231108163478f40840708141f08202834718440d151178472445a8b8c07722e1472e19d8148a16716ac85950b98c2e42e284fc617213d1dce3428772a39300c40e2507b86d641ea748c5f11d21410603f90409e3b00dc78e48238afa208a410c57d104120161df8804a31f0e648c751c78a72463287bc5f721ed45d61e49174a29b0f248a650678bee419a8e2c53d216142861a490a08d6714cc3594fb5899e3ed2841c07f2105433608490cca2630ef489840578a7e015a315c68f0c553f663478fd89e8b16447a251c3847206f28e0c01900b603fc8dfc345029146f626180f09d37069c74d51bb897e0fb28dcc3d707c20c528dbc4bb01b23ca48cf46cd8a52180436651b58b061c628d9c29f04f946c629c86daa35f09140dc475586ee0c8c3aa46718c9619c28d6c5d3089e0fb425f843ca3570cd436647db8a5a0cd43ed4e73853a12ec7394219847208628d4c077087d469e319865ca34b17b482c51a38d0e144427251a1892645ba8cfc29d0cdd))) (q (q (ReplayFast.packedGroup 6 0x26029d1c087011224829d0cf6504994e7e2ed81a50352093431d82ab04914e7600b939b802a05a29ccc8b9071242443884821835606a44e789db10421e6443388230dba1b8c1b98988a72f07a44805395817a195425147578b3212ac3ab5393835606a436e86e306e6231a9c8c5cd0b8a06ac0d2933905f14e3e2f38b3e96b317ac5ac4d8b844e362a9c6c8d90c5a232a8f7c01123dd4e2e0d281a7040623e4451892d124a005c0d58919025e1a6408a9373183607bc631538994fa2ab41828a90a70f0a7406d538587ba0f8417b5383820613d41ec53818ace3bac9768f14a6ff17dc87b918526fb16b41f3537b82c60e3c1b953798b6216dc10253778c3218543a0537586d60b5a747c1a71d1d4b5e23a92d70865392618281c91c920af29b9d37314ce29c41718a3aa6e74dcc54b82e5147d4dce17082df14914dc65558a6d05c22a429b7c5b307da4db625e8fa2a57f14bc28a506d805a096c83651ef8bae107c95f91ee87b30f64270506987e20fbc2219068a6d7004c00780caa55f12fc26581a2931f263c2ef43d987b24aba931c3d924c509a61ec8268a6730f6499c532187b24c8295cc3d9257142ee1ec90baa5c30f6497052c187b24b028f8c3d923e14ca61ec9328a5670f64959532b87b24caa946c3d9251911961ec8464a4d70f64935511187b24442832c3d920c947461ec91d0848f0f64123514187b24502856c3d9215908ee1ec823aa2bf0f648af424187b2090288bc3d9222d455e1ec915684cf0f6413350e387b2438a891c3d9224543761ec90dca17b0f6485e50d587b2435288fc3d9223d020e1ec8082a1c30f6487050df87b2437a88ec3d9223928061ec8a008ab30f642ac4fa387b23e8a7c4c3d91f113d1e1ec8f469e6f0f6479b4ed187b23b42361c3d90d853b661ec8ed890330f6440c43e787b20f9a17dc3d905f54da620c844f07d94d9e1ec803b00fa102c9608440a6cb19041559100a6c7123481951a180fa46829b0c09d23154b7611e92dca6bf01f48b647e5805e1f9484a535d8a0638d26adcd650bc6356a89cc60b22714d6e2f986ba880310041f65359886a0fb29abc51120294d56006805aa6a7114c306863aa6a31fdc80d4edd81fe3b727accf5905ad4d3e34491a4a69b184c9a64e2f8ec238ba9a6c08108793a163048e849e0301fc7804f739ee61d6a9a5c60d0c814d260178760a09306ac82453479e7a0612430c06910c11dc63b8804aa68b11a484a51c980621d7c8e44e6d8c2617b473653438d0218fa9a0c2ff069a18aa1f2c3e51cc54cfe22983ec9fd33fa4160533d844e0b7c48c50138d0a4a5a501c47504c23d7a3b8c7710ce527fe7cd83e59c4e3ea21f1c4db07e10f7e304901287b30f8c1ef83e507b227fc2f18a02a3d71a148f5533b84b6472299cc4f709f20f9a08dc0f9023505060a0812ea66f1a241695335854e081a8e2d12f238a46340dd502d806640b2999c5bd0e854cc62c384faa65f07dc17481baa65b17342134f858a723e12995d32303c20f1417d406183f644d403052d18d1e04241dd92d0a65306ec86a81bca3ef17d48fb45518e2e1c742a8858925b54c9e03e80d0a64b14e4270420983c200d4104532383be0a840f052df8a6a14ec27052d98a764b7a712c6891c4a4b64299918c97470ab407a4ba197462e9c2378ba0a2d30654193916902694c86297858907cd4c7e1cb87189d5716943a2829d0c8e3aaa732c7411cca1cfa98ec3410246052298dc6ef0e7d4c66377917490d71684370872710d61c3285bc1251e4d105e29480470c0e105c06d481786ba42da3abc42b0ae21d5c2a6c8170a9911ee1fa847aa62f0a8c331531580ee0062989c3c106394c36985930d00314c462e9863aa61f06ac0d38314a61b228c10588a4a61722ac00c5309830244342c583f0a60f0e64124530585520922981c53f0a760faa980c8e700314bfe4728018a5fb0264798485f90be1b3a97dc4c90136163c23352f980ea08dc10b52f784664bd60fd81b8a4df00b49379221805a4882979c2a720554bc622c83eca5df17dc0d052ed858a042410292db025205940b4807921b54bae1ca8180a5d30e5488551fd867647f23ddc33b1d0d08be14b87bb107e08bc12e8828a3e30cdc8f852e78c1219dc8634f7b84d63dea972c0fd0036485a971c1bd03720b640f18efea5c315fc2d783e6a5bf049c0a4426984ea09a296ec2af03714b6e347810909c5443e307910ea5b31a2418885f50d891d6631587591fb143c62d690f0a5af1fc4416c82d1ebd4b5628d85190a621032969c10502c24b461e082d6a59f172c28e52cd846a0bac0de52c783ea4b1a424c69510910cae1bb832aa3ab1a3c8ea425384a6183c10f52cb899e1a02964c6890d1a1cf2195c32b0fad4b1e11981b8a58b14f43694f7f8bde12547bf52c38c7e18ec3a7c39b0e9d42ee2ea85d3087e138c27285870a5e42ea8f5c61123d540de20a9036a58315fc29785ab07cd4afe261840ca55f4abc1f752bd9356434c31389a6a5770f0418b52b9a2f63b6422052b78a820d2436b4cff834e069467f85e51a894ad61b983bb02c54ace87184511da21102958c5b50e0d4abe1f890e309c54ab64a8895507ea2562955c1610b6205a2954c945122e189c4a44f6b834e3daa94fc29f253d4a9e12d82631ad53dce3bd8f72a54b12344044fab875a) (ReplayFast.packedGroup 6 0x1904053808d163d035e2ee80170352362406b8d81212e154c271858b2722230c00b80150bb616242bf86410f2605a206bc1a91b124e442ee80150bb64ed48e985870b12162c2bf8d7b0c82230c4ad85490f261c146c940539d9e06940d480d704464e849c8832d00a6088e06b822f0fb24e4419680150b0e15fc9ce87931232029c1138b5881af0cb411787d90bb6035c2c3857f0c82088c3c9c38d0f25088e9e080d6829b005c0b440d7845e1f6419680d7034e06940d48223054e053446a8248829b4e444ab89610b961714042846510be42c40a64223a7220cb4029c957045e1f644b080d70b96246402990b1044e0536453895f02221a4c4254057834a06a4153882080a74e4419680d7002e04c402b89510b960d140a68053110612e40208957045e1f644b083890ada246485882270446257c06e869325161e0242ec1a5035220861c68248865b0cb43ec80d7272217342e281ab1042217499c866c90bf0d1400a80a701460a9c02981fe9043172c2e28017002a176c0d281a914110cb606b81a7034a0abc196876b868a0802196c0d7055e069c0d28201045e1dac3ec88b9021e0cb400b93910256035c0d381ab06720d1c4bb89db0a5a17ac61c8c23060a3c4c78486ca8ed7035c157822f0fb217340d385db034a080434183d507b60d1c1a288630ed61a5434e89bd0b0e15fc320885f1041218e2b685db05ca043c08b88b10b0e19049cc885f810a4e7a40fc81f05be0b946db481f98c60b8461a45838a52207a117c0d7045e160c594857f11a64e4446188d90706217c157856d034e0694100820307aa0c841a3834500824e4c46b889d0e1e14b4431878f02712ca646c82af2722230c2e581a7034a233c8588ef111ae218c19785270f1e080410183450082227408a813a90bf0abc0d381a511a9207e197881f0d2a217a117c0d70b96171400b80150bb606940d48583045e282631d863d0b02119415393b7049108be9c888c301ae069c0d2885d0b0e08bc494c3dd11ab0f6c100485d802e06ac098866c845f4e44461858311b20e0c46a80d70ada005c0d5885d025604c41a2857f11a608bc95a88c70dc6370c1708e1c845f232c25988d90bba069c00a85db0dba1c1437e870f077a08bc432485da722230c0d5866c845f435417d80a7117e0a8411388c1045e2c522c1d3910b06230a06bc7d901ad18d61cd81a5035218d4155824a8fb31624388c58d07e1160e00b85890262160c0d587110fb20e4495a47d9802e160c9cd47118e2619b633682df245919b661b82e118c9035e9c8856d002e00542ed8d5d2772474c2c3857f27860d343888961118623f44a9895b0712065c0f281e703d207ac3ec866d256a058c1c681830c82029c48c8227167a05c4215879720da25543b480d7159602f4441466da72225843a3856d0bba069c2ed81a90dba1bf438783bd10ca21a441f87e304b224cc13f86450cae19b44ae47d9a722230c1ee8793a7664ad2388d3c3277215fc2c385db002a474c6ae856d165207940f381eb035e1e4c320892f117e248449487470706065c3ec871107ba4ad436e870f10ce21a43cc87e302e209640448917054621fa3ecc929125e17742ed81ab12621bf436f8dc305be0b843b5471187061d1c2e6856d077a1f6432287111256195c32a89171246096c12c8599095610ac3f1880708f11c463228383035612cc3368e751076096433289170e22196c1708923085636923ecc1a7035219fc13f892b122e12cc12e8f2a8f2717342b685dd002a176c0d281a9071a4e7c95a808501461b7437e82a9077a092c31d87d905be0b8416e885d02e2212c3c989ab13a21ffc34086450cae19544a48a09136d21762ed863b0b9a15b446c88cb11a61c3c42e87ff0d02191432b865511822334504c25b277d1f662ed863b0b9a15b43ec88cb11a606ac3408da30caa10ac46647d98bb618ec0d58197070205c43cc8e7710ce208c4d589d10fb219546d1842b136d1f660d381ab035209fc4a4825d04b228243ec4b29922622f41c193af27622ca41c692b50dba42aa95ac017002a06ac0d492b4965300542ed81ab0c82029c59453b1810a089c9d888f8a7874ee49e0c57f27394ebe16f82e1275d4efe2cc93bb895610ac23c53b98bd635749c893b9277623f445e811712114eee9c88017026207940f381eb27764efc4b08117137d4efe0cb93910b9615b43a383890e2221a43f193bf05be0c0c4ab894d0222472c45353bf835636da9dec1a703520a7c13f53bb83d64e440d588c305be36da9dcd391002e04c46ae93af03d6318a6aec5eb1ab94ece9c8895312c20e242b686dd06be3c3c411891910ce4e7c3cc808502e135769d981a7035635742c3857f27720b7c6a653b9a72215b400b801512c2230c1c4871110ce1e640b88085044e24649cf93b7871a05a26aec1a71aba4ed622f83f0a76717ac0d38c23272217342e28017267204c29d8c38d273d4ebe489876b11794eb64898627121d4eae33b8660a74b3c7c8b24d8b802e00540d581a907164ad2589c1a5035225f44d686e11a6e2c4c116822b1a2d34de0d281a9274a362c69b53a9802e00540b053918356069417c8179035606949c882f9002e04b41a082f5071600547628168a74f0f443cc816e962706940d48b1304522c8a9d2c1ab03522d745948353163d262e4c589890d26)) (q (ReplayFast.packedGroup 6 0x3c7c767890720da1a8484b84cd098a132c43e8905121e0a743a58ee30d5e242c29290ab12020adc1d18377060d42ae0d581a906e61be436e875712193b8e487887d120e00440d380150bb606ac0d281a9122a3b8c323827f11f6032c05791e31735425e4508903008a357443e506da25e1b4a805c3051e5732ac2818cae9e3f44bc3698349067a0d1c1a188fd225e3bfc02983e70b2a010445088ff0022069c00a81a907b60f841ea86a11e3e144c35785b7084e245446d8903075e011443e80f3015203440c5827f0f4219144398e789e3f014c1f385dd002e00540d581a90bae1b14789c72f0b5e16f47724eff80a60f9c2ee85d71db24a4c47f8053035606941f38ed90b66245448586a91de332e463f82e119f13b3e26184bf1d9b21f473bc0451205370e482890f10fa00542ed80a511f218fc0458629143d36960d381a51b4a29626dbc1a7034a34b468a8da5949a07ac5274d2d834e06ac0d28d1d1a5a31b46bfc1ef191534b60f48d2c9abb13241f64d31932213344464d2d83da0c146984d1d9a3a07a40f78d48982f011c4564c0f981e07b460b4b1392422c4c4d5498592e2256c15b898494d707ac5354a67835606945334d15834e06ac9c44a3d83d628f2533cd1514cd34ae2b087049a3f241c48183f51215346e02180491111345e2da86fc9a2b069c0d58a7703d62a4253ac1ab034a06a45328a7514cd343647d81af122d34261828c0a98cb23fc024896698c716ac0b14c2d8b6e1452614c8c911a20fd446648cf822a043c4674c1d817e388a60acc851926140c6444c11914207044524b2992360264462458d87b6163459484c50a7a0f9c1a3833d06920f841ea92c50e3a1c6439786c50c66144c2d985b70cba109c13f846300b203447964b29a58a1a1438c435186a216a4594476b834e06943b54b59834e06ac9424b2986a60624932872694131d2c14d87d68d97168c2d489ca865f1a6419786ca937f16bc0b548d9802e00540b548d782d6235600b8015035606a41dc937a91a7096c5c748b9a4ca39e2410c5dd002e208244ed33907dd13be2ee801709de1382433c0f905be3bfa431c1a9034a34542f28d8490bf25bc1fa896690a30a8413e484b8dda18ea410c5370a6213823ecc5dd0bb6175c8d386fc8f2f014c00885d7081e402c2d9879389060f9a3c0c46307e11c462ee801709c216ac27147098bba005c00885d70a1a10442d684e48b2714341f34591834a31fc2f28ce6803f07a400f91c88ab3069c0d28041008615622b6c4b50af2036438786650f01156610188fc88c306940d48637013a093208bc117022a2272225c9db137e1a644b0422f8356069417c417f834a069c101417d921e24443008902829b0a9c0ff40d787220dca029c17f0b0e16240a6817d00a608bc4d5892f011a112a029c5db02fe16242c3814d02fa19042c580d700a606ac0d288bf271a347c27c8d3505c63062117c0d700a606940d4822f0d36344a117c44b0bb605fc2c48587029a05f432080d700a60694117869b1a6908be0a6817d0bb600540bf91d30b0e035c02981ab034a08ac49084f9089208ba225c01502fe161c2c5814d02fa029c02981a509f21182117cd1b182a0b8c695417d8bb600540bf91d30b1616242c3857f01ae17342e2856d0bba005c0be838d256a187c31d939f0dba1bf404280a302c608bc9ca844b119a2364465842b0b320e0c911444b845e05fc2c4858701ae15b41c081710f2e1e643fd8867104626ac4db842b0956112a117c17f0b1616242bf80d70ada274446983832155053600a817f0b1615fc0a6417f8e22035c0299391002e06940d48ecd0262156460d822f02fe3d949da824c845f156402981a50b2206940298559045e08ac7b28b0e8b234ed469a45599eca3b141179391002e3b3409880d70b26156434d89be8b1f0b8c68f455981ae014c0d281a90d3a236422f8117049a217c4974461961e035c02981ab034a2b5c1718b06845f4e4406b8053002e06ac0d281a91a12344c171822f1821035e76787d908c2035c9c8896100a6005c0d281a90b1e255c0988d1318221c242748d170ab234322c7c7d90afe163a230c5911d9a3b142c8879310961b749c880170262230c4ab896100a606940d4859308be1184126891910be044445380532722172c0d381ab034a472c410894d06420d244af86930a4e214468383051a41217e60c822b15ad212e9c880170262255c2ee896100a6069476284e30b264ad41ed845f1096307469f84e91a59212e9c880170262230c4ab8053034a2084453811118361c2460c48218b9605223c9cec5273916462bf858b0b1f4e749c8858b1186161c2bf89610bb6163c30f87930c81163e9c8858b1186161c4a98053002a06940be8919014e18b40468b0c82fb00540d281a9049a0e340be416f9e3e05ba196c65521d5088e1728ada82ff249408b88be80a717a4029417d81460aa412540538b9a17140be933900a6035c0d4922500a6035c0d581a902fd05f602980d7035606a40be922502ff35b41728c2882fb014c06b9391002e176c0d581a9026205f40bf858f0b224e7c3208d6905c2362206bd391002e088c06b822f9d9a04c206bc0d70446177400b822f0aa6138a117d3910446255c0d493b51afe13a46164223a72200542ed81a90b0e16242c5857f12a6230c9ce87931232) (ReplayFast.packedGroup 6 0x3902826c1970afa413441150f9855e440284bc2b1262d3f361d3818a9e270c9c09c4f0782c20594040856a865f149c1974349869215047434ecf8cb643ac1b882809d7f13141f34ea989924d8273dc2ab0c6e093c87c824c894301c42508399014538a61f6805d2296427497d44b3896619ba23dc59f08f535ce0cc852d0ff9342e1de931a963312ec9c34b09961238a46b9822d16312c266928b090456342a714c229044e2cd2709c0e7032510d625e83e71a3a10d4276863d0c1615aa68ec4bd1d7d346e343850f09c9341e040916e9a070e2c60bc3b905f529c601e85f7227e07824e0c03d0bee077483b81bb037221161df92628f5f01fc9354799a0663d04361933e8e7313b41f346d19caa4b048b8433d8c26115488e430780de38a209ac33d0bae177409a83070b8e16e42d986c50da519a60d381ab034a30546368c8319220b844ac457b834e15ec0f9c1f3149d15ee0d581a51d9e25322acc53d092f12fc1f34307826a014c89791ab07cd05ce68d8c1710ed04d624b83071b4a05cc24b8559060e014c2ee8011034a06a42eb834706860cf41a483db07c2016402f853d258a0f9c35085950da219a434186810c8a1ce440d86c51c4602ec28780a901be09243cc8135115e26e449188eb0e8a0dfc1498faa826b02a402983e70b2a0c847838199026a23dc46e8745075e15ea09ac053075a062c3ce87a10f1e21cc09a8e7b0216045427d89c08f3325544b188e1075e49a473d46d1834e06a41ed83e107aa1ebc368827f01e21e644aa895d1266192c0e08c8e8f3306a40d387af04fe06ac0d28799108a29c40e08cff04c22e7c1708ba894e3014c2ed81a503522514686893d0c8e092c04e894b0c761cbc38c4845834e06944228d030bc6341a422c017002a06ac0d481c11a3a25143238f1312951e6663d858d870207ac70982e11b690e061c08d5e82e7125c2ac830700a600440d381ab034a06a41a38343067a0d241f083d5115225344b5819902e6163402c805f0a7a4b141f3879912e61ebc13f89350c96357c682838185c2352a0b9c349067a22a40cc896b0686253424b8559060e014c00881a7034a06a41a3832107b60f841ea838100b2017c29e92c507ce1e644b987af04fe24d40b981eb0da2192c9508d108da306a41f083d5034e1ebc13f85dd002200542eb86d101a216f436247af8bb6175c39c865c8f331a844b581a50352175c19083db07c21a0c34086450e72206c4bc8e2301761d1406f88e304920ed448d857b9cf60dfc1498ea887030cf41a1894d092e0c1c0d581a526e207ac2f18a7083e706ac7e68a6082e706940d4894d12e624d414d8671108621143cc87af03e606bc48d8249013a021459489690702043c2bd81728c9324f44d98649137126162ed8015088206ac4d8898517753b8e00b8011002a4c3268ec96b038224f2608cc111151125e2ac830700a600442eb8349008244bc1f384971dc621dc0238d1d11593b8e2ac8053225e0f9c24b8041060e00442eb8d1b1a3b1b4c213899d8a26104224bc3e10ab201040798497031e19a42e38011034e00542ed81a90bae0f841ea80d104fe197439c86d2892f171c1f08559008203cc0548307002e004400a85d7068e0cf41a486d3092e1a847718f07009231944cb86830d02347440d8645133a02ec1d78e7b1dfe4c02783c0a907c222a445a86811a3a191445d818f075e39ec44f8eff90e61e848b34d1d8022069c00a81a907c20f542de80d11503195c13f47839e0e062a368c011034e00542ed81a90bae0f841ea85b50b6e197413f80d0892f14f43698497084d1566183834306921b443c188a70ab2012444184cd12a11b461a483470da2298e0088059099a017a3c1c783150213341a4833d068e0c1c53185cf002e00440d38015035606940d483db07aa1b4c68e92af056e0dcc443804326152a063c18349067a0d1c1838a630b9e069c0d581a507b60f543698d1d056e06ac0d48a810092346c4bd84cf03460dca540c017002200540d581a9115a4c2c023837310ee133c0d1478386920cf41a3830714c6069c0d281a907c20f5413f878314ee2a047718eff114a22b43258047116a133c43b4eff8092346c49c84cf0c96265a771c8af00922642540c1a919fe06940d38a770022005426680cb150222940218880950309845c885eb175129de6ab81ef1a09298e4548c650086133444247839822070402480431272133444046d19b4a0c1a2c6ca7715020b8453143078b1a1b4c1838343068e23f400883490a7a017c771458d860e0d0c1a388fd0692228400881ab034a06a419e832107b60f84368858d1dfe130c25f84c1097a12a402c887d1206243c6e193730a560a74124810b010a1e0a2c6c6d1068e014c00b8011002a06ac0d4834907b60f5484b91a700be13341f38f130da2014c84b834900220d1c8d3805f099a0f9c483834311fa228419e85dd002e069c00a85db035606940d485d7122a1b142d58441121a472c21589050b1a0fa448986fd025e242436f81151819472e6698c7505c232b28d3c30706860d1c77188fca1ab1324858c4cd07d9425e1a38307068623f4008834900b23b8a836c4c709960fb278fc87d00220164483801511b603240568a269dc706ac0d28ecf949a294c1708a5e860f0d1c1a488a103320d0c47e833d11fe0c841ed83e107aa)))) (q (q (q (ReplayFast.packedGroup 6 0xa4e49988fb27b20a6c14989450c6a245a9efc0b11f994f764bf8955120e24f4146832aa7b7175c75781350bba4c3c36253d9926e0cac47d4c198bae3abc09a85dd0d8a176c37f866d876e4c3a316c6290c5a275a2c7c1ab034a19b460c858f1a6919263249051a0a2193432589d8a3f306ac0d291f8a7af121c1f353d585263fda9e9c6ed0dde05aa799c9ab12423ccc46553d18e961d244ea53cf878e0ee437f525d8b6a4972610c1c10c962e9a4f1c1950336278a607c1731b4928ee51d8c21181d4f360558bdaa7970aac34053c98d8a4ada7f6c2a51fd94f1e7a386fe8e57331c66a8471171d141635485050e554f163a3904ca33f15841f34f09a33e14b47848136a78717cc2888408a783040427a868f07b149ae9cc916d8ab60f9a819c42507de14ec02d421d80fe0dac820926b04392e6630b856308712af655e822b17313ad62298eb5267d2b5e229903322da3c82416c2b5161e0b8c1708ad68f6340e4130882d0f614efe2ec85d5224949de34384e49e430fc41f684bf267101460399277034a00647908c8d213a01448d752d986824b6293bcf25213a118c93b53b98bc232320f8c60503e14ede1b582cea137183c93c90f92135399e12d8f9b005a399a9dacea921622e8a0eec03d0bee07729d9c02b00361d82758c1751d6111f62b2808120de10ec2ec848908fa138c27293010a5e162c1f341c7860a071a9d8c48908fa4ce498590e107e14ebe34391a4984307a40f78c2097eb31f463882e317e939e673c886f0f1e04da395c6a90e55410e2e385cb208508261048200a58b0d7c37f52298dda05a2172c2df05ca32da1a1c397068518be317912f219143b629e83eea19304d436d4f1f826a43b2766c10f0222255a099c1331d9a3c7a585c2af04011b5609a86d4947b34245fd467b8bb6175c892867a8c5f2c2c3174a3b948a28f451d4b0b9616400486483ee9fef1d147fb50c99616400436c83e10d0618cc1f84b0b8bda19ec319868107c22c2a53bc1e903d62a2240ac25d04c62df238bc6d314ee29fa369c1e903d62aa2317c6d30e2e1a1440a83dd07c21b6c2e5862f0e39205638b86d31cfe1a0238bc7170c6620541ed8b0b8db614e429e83ea8e570ebc3954815a1921c5a282c8150a092c160d79373161607b45824b0f961e48a459647178d060f7438b46d38daa0f843418633258a1b4c29c83eaa11f1d141d4908f06550126024813a86870d0c17a53a5876a1c9a0b8d3a502e1143e2e485cf0a2d068e28781a3098e0f9a9d0c45907cd077e0ef8a8ca2d7110c8b5539f804228529cec44f07cd4c8e0168a2c9ce3041c9c18e710bba3bd2936c6c10d7a0ef49365163a64607848b18d02a73701f48e8539989ca138c286939589e20f9a4cec5f313394e4e20c83e6a72312fc26680c8a71b120421e50c389ea0fba833c55b1a350cf603b833c8f2712543c94fe3a0ce3f8c8615389a0ce4dbc861538789923c8a433c1e90052219a05fc4c3017d483628184d49d6704041768689241a0bb475941df8bc62a220eac5d503be06ec0ee81d503714b2617682d5241b43741694fc18bea404a6eec17502551cf67a580f306bb132431f426d80e23f0210ac3d7061a081a0dbc215036e0f1c997826d05f60e3468181bc842b08541ae81cf03710d761e392c9265e0d743a0926d0e7a171c36d920c86bb06dc1e3835d042a4e1a0dbc3c7265e37749648215036e0bac17d9387854206e2959cccf0bc233320dbc2d105aa072c0db4ddd878e4cbc13682fb05d637740e58de9820a0b3a6eed32f04da0bec17581ba940337a42f18ddc842b0f1c997829f05f6090411d821514024b2416881cb21f50d761ae836d05f64cbc13f528f85d228027aecf5d10651ef62e787bca15f1fac3fb8eec8da3104438186d0906701b441947d186ee0adc85787d106a9417e06c905f1f9943fe17d824121fe06f2799c2950afa3cca8f8c38b23e149d62d684bd07cd47862d98fa2a17714e49474d898bc6362284ac3d307ba09f281cc06b24e93f8e2d9930a9ce3003c00684f51ce2176421f8fe307dd20ae2b28455089e114404084f509da0f9c81c85b70b7620aa81cc16b02c60e3c8864fe387d2138c26f85d925651c26040856521761c2477a8fe307d2101426f4fe3889e11441f784ed07ce143424484088e13113c2ee870909ca43847d14f679f5e11dc7b39094817f02fc8f0484584ba40e2164c337062e0f4c17a41d7858a0b247f141d583aa075c42250778bee41da185c30b062608ea9bdc07f0437183c11c9279043a086c0de91090542340a9b0c3051ed1337666e85e719b14456884826922294c6e07e93178bc6337240ac81510dd4c363be9072a6170fb41f784bd2671152e1da854aa3ff47fc097530182c643640b44e3980e605d474c8e3921b2058a97dc3dd07c20bd2950c0e301454a4e27a8fd2a51710448c28ed8a50b158c271526b820a0b548b98a00a4d320941d385a324cb40fc3c65081855e0ce417d4f339e66021c8405263849e4a5c124522d8e5a184432f404d899a0134079447b895a11ea685c0bd22991e0e2da8d0a8ce319c405883b10f0548961b2870707860b5a0b8c57d071205c2911c045064e14ac09c51e39a122fda8e5c3c70e7d45fe31d917f0c7d469e1828f94a2df14c41f3513f8b5e15aa58cd1551e522c62720d04700de) (ReplayFast.packedGroup 6 0x32e463f87d30f1a04dc08582df05f223f23e9c5a3207d10860d381a513fa175c2ee870d0d82108467385e510a5108602086cf0bae177438686c1030a06cc0d5882715021084795830511c622a44ba88ff0b46149419a813900aa3cf43e9442180a600442eb842125152a0600b8fc310423e22413c70d10a6061400881b3034e06ac0d285d7081e017c02d82ad04020cfc4138a65996226362f18cb6904f004400a830511c622a44ba8967129a0b7c17088270c0225cc96586570caa24d4068896b016247a2429c5d70bba1b040d581a518fe31c463c830512ea1b1c63e47d391c600440d38015035222148a88935078e40c415080c904f91b3e2eb85dd0e1a1b040c28011036600540d581a50352078c434805900be1f4c3678c7f18e231bc63c830512ea180c4b982b12276195432b893501a2096c5bc46cf83c60044434805f0082175c2ee86c1035606940f581e719ce32c418288a912ea149409c879110a61b3c170894d05f229942108821131a32fa532c0530bba00442eb928b197e4e0c4c6c50319ad1f4e00b8011030a06cc02981a70bae1f4c94583e7182a16bc7e147d3834e10844108c148e1b06cc02981a7035606a41e1870d07c20c8409a8339066e0cec18d86a10e5e1cb41f3827f00221a043e98869084a017a434c1a710d236940f48d7e90d3069c0d28da518da07b463c47d3834e06940d488fb0fa631bc63d825d18d91f4e45088fd1222005c0d587d302fa14dc097890905ca1a6460447d399620b7c784470d83660f0c987469b94ee29940f68d0e874f069c0d283a703da07bc5c843a7834e06945cb81e917490c061d381a703560c045cf43a7834e06ac12d82611a950cae0d581a919fe4a9c5d5430184ba2f020c2c69b03660614398930f12de1cb4476830113060e9c0d381ab034a06a41958c9718e2320c65a825d128209fc9de82a105460a94493890b112227141148225064a07ac739432b8602260c0c2869b03661cc4987898d12dd061634d83011306005c0d380150356069418d896f030a0adc4ac870d02c106161808869138e06cc46c86ed130627241be832b035623b40c28caa86ab080448541858a8a0e9c36e83550ad21f4c65687a11c6e0612434c69b060206cc00b801511b21bb45408869139206ac5de8958950306ac0d3831b12de260c4c6c017002a0adc4ac886982c21f6e0d581a50e1b0e5417a469b91da0c044c183a70366177400881a50352175c1ea83e107b604d44e3870d11661a6c4ac8337067e25bc360890b10d21f6c1bd837911a2249c124809900b236da434c1a703520a3414d8941150227123edc7491a5a1f6a34dc70d116604d44e3874907c20f54476830113060e9c0d981a7035606a41bb869b06360ce4350872d121609fc4a0828d1dae180c30389c52202264a34dc135138e0c044c181b303561a6c4b7470d826a271c1808983036606ac19d834112de256434dc2b711b21bb45de89c886030c040d481a518de179464f4301836623b434d896f060206ac0d286b198e217ac65b469b8df2270c37789c90ae60ef40ca81a7035606a436e831b23720c54358872d23e209fc19089c712b2250434a838307621c346484301875a0bfc37c89c30dde27242b983bd032a06ac0d286dd131a349c1808e4712b23bc41c1872d0d361c363a381a703521c34679886904ba1f8c4a0828904fd391e2ee81ab034a175c8fc82f9026a0d0419f810b0d82271c459890b18fe07ac7844d27834e06944fecc6d0bca322a4c6c0170bba1be427286ef13920d340d381a5060a31b464480fd19220b8472389590f8e47e440781351eee1a4c4e341b38bba069c2ed81ab034a06cc4c689fd1a4e272c18d896f0d4a271c09a908f12b20d0c8fc86fea11f06ac0d3831b12de06941828c6d05c232421abc3570fad35762818c989a4f26340d981ab034e0c6c7e686d50d51304e60982df05c23112609cd27182527f64c689fd211e357297fc9630d46257a94ec42325e1423e28181ab202a32ba6aec9fd131a06cc00881a70356175c18d8d5d081e3f3436c86a89f9b1a8c35389788d53277435489749abb06ac65546d9826a1b62195c0110bae103c29e832a93fb272c4c681b313fa069c0d5831b12de1a9489789c698330cfc8fc49fd836626344e581a703560c6c4b786a5138e04d436b49f79aba03224fac4cf0cb926360d985908de7069c0d5831a8d9704a417c43a187160bca195c0530022175c8c2937d08210b760d581a525390a4e2ac83ee8367175c75781350bba1b140d983bf261d06ce2eb81b31d5e014c2ed85dd0d8a069c09a81ab062a0edc38385ad0ab2306414988130022175c75780530bb6177438385ad0ab2103c9ac849c8527175c149922c85b718e404f824c8527130431741b38bae3abc09a85dd0d8a176c0d9866d0e0d06ce2eb8011035606947578c190686177436286a1002e069c00a85db03521b7437993db07420f5c1df866701a206cc97f88ed11ee23ac47088df0b42193414988db051a423c4fe89f704b6281a149c13503cb069c0d28200836704d40d381a504021b2c0ca85db0bae199c0d581a5068607944c689b912c624544a5828d016206cc195879b1f9906ce0d281b313e907960ca81a7035606943a293a510e61f2c3d093dd052602c432693df17362e9c5e0894f12020b740f282db0fad)) (q (ReplayFast.packedGroup 6 0x6a42eb91891256498c042844c8537128409a93d1003e0f242e492830f460f6c1f086450b9e12a42ee85db034a06a42eb86dd1122225444b85230e1621fc12592630c3e119431d888b0dda224c2cb85710536210c25988290cd60f3c44086011c4640c469880a90f090a6e09a88970a464f4425487fd1ae60f3443b833b068a0a6c43e470b826a225c44a83db0c8a12a402985db0bae088414b870b11321c7430f863f0cde12f426288390cc2223444487ff1c4602a423d470b835606943138387214e20ec332870b10461a54349887911061b2c44747a3899e1e8a4e7c869122223fc4d8c6a70b212656434887c90f725a44d3897d10f6254a3d1c5db0bae130c3d180bb0cc1256e00b8015263248a240ac5db0c7e06940d489d7113226ac40a892e82df23140b7897691a725844a989191e1e230a463c96b136625fc4aa887b8e961f461d187d08943007c250914c83e30a740e0832503e12056045862916122d6c2818b448f47069c2ed81a90bae130c54086608f1b46ac33041f1808e07c2250c1a70356007c1e483170b924a0c32281a501d2080417d872b0a3e02ec25044798ed2200c41f80d908f211248c443038606467214dc333034e06ac44288950d4e180c14d8a0d1ab23bec6dc4785a77615c47d2476d920605f41fa8dda894302a42e786d70bae00448c290150ec6128442988fe8943173c00888690366298c02e8149098a16444298177094225a42818885118a022457b4763938e242c4e2889110d2180c0208b188e57121c00880150bb6175c06584cf0cc103a62438011002a09bc07480ca82df45942be816e8ce306ac46388c3118a30a415b8d9e8cb70a8413f4421834e06a45be8b7b04ba2e2a15cc2b911be02bc43d42bb898a10f215cc0b1015a220200fc01f08420a8e09a85cf0db506ce0d381a5190a31cc0f58cbe830f069c0d28c8f0da631ea071c13501c506160f58b9a8227004426784cb00b9038e0d381a51615007e07184210b9206cc00881a7002a069400f93910b860f1c3388773090e195c06480e719ce21a4101817c803f038c0d981a7034a06a400f83c7050209f43b9865b05420a8c63f8c93171e339c0f588db120e02b443e401f830e038c2eb8011084246142e78185002e069c00a81ab034a06a40898ca7063632e463f8cc719262e3c3b6806b126a24dc46f8947075a0ca415d82b70b46148c00f8933031205843ce931d0f1e04e44524113830e10840c281b30bba06a42eb87310e5a1b04987833906420cdc19d8a6310d2236c450890111fa23ec0898cff102a328a089c1a7034a0c0410582b924d20b7c0898c6d242e2de20c3c0e3084206cc2ee85d7077a1d8c0c3872b128e1db4360930f06720cec4888a6310d11db60d381a9194e234c649472b8ec6061c21085db002a06cc37c917b077a038c2eb8011230a069c0d482811d9e1dcc39589b48ec7108400a81b3077a00442e493910b8619c424389f68ce317740d381ab0352175c3a1827f23721b022e1c011002a031c26180d0830f038c0d381a9030e0a043b98590830f06140c385970842176c00a81b30df245ec2ee83bd0dde038c2eb8011230a172425485c30ce212f426284c70cc21e343a185730d824c3c19c833b14c621a4450817d20f119c629187490b2e26ac4748591127615cc0ca872d07620a1c3c280b1133d170e0c285230e92061c21085db002a06cc37c917b0bba0ef407185d7002246142b885910e5a1b04143930f06720cec531886911b6241c3d188fa830f06cc37c86ef01c610842548185002e005447789cf13a206542d187490a4619c44d285790b861d8c3b687672152256c0b18189030e1f6c1d883ad01520cdc71189348ce306140d986f911de168c4e784210bb600548bd83bd01c6175c0089185097a131426384c9136219c406486d50ee61caa338c8ef136226544e6867112851e3647a89db133626dc4eb89490ce3180433840e3a02a038a386c5db097a130431d40e38d4206ac0d3831b0bae00442109185030a06cc00a85db034a06a460a900b11c61c342818d5d0f1a25ac5cf80c901a2132426780e322fe2c24126891a973f069c0d48b8104b602b449a8885078e2a06151827c8f1b06ac0d3831b0022005481884c3126a031c12d8b808e1b069c60a81ab0636004400a81a9193a32f4386896707ea25ac81884c3126a031c12d8b848e1b238c00880152722133425f8b85110a02b44b5442188422a0475c80110bae2a042078017030a06cc02985dd034e0f9c39785af09ca305402981b307ce1cbc2c880170bba06cc02983e70b5e139476c80110bae2a04207870d030a06ac805896b002a014c0d98ed900220f9c39b87330daa03442ed85af2572175c540840f0e1a06ac5dd83050f192a0621080110e1a06140d98053034e00542ed85d70a7e2a0494583e71db21cbc2d787370e664ae436a80d110a6238c4b5893501621e345d04853834e06ac60a900b0b211e3602983e71db21e323e6c6930f99209e65b830519f11f4e66f8305195d1e364b588e3002200540d487370e661b5449a80d1016220545c546d58022069c00a81a904fe0a0415180c888431c340d980530bba175c21086d50e5e0f9c85d90ec8d9f00440d381a5250110860c2870d0bba069c0d581a50bae1b043678421040623fc46d891111420eb429186a70652) (ReplayFast.packedGroup 6 0x1c8c35490d5057646ac324865b03520f140d3827f07c200442e7884b80ba3a1a41dc015014223344468991136a26cc49180870c022d4a15dc83b23560aea41dc1a71ac2069469d81a9078a0a049de865b015238540f5887d121e05f447c84c50a46241215dc011002a032c15d4723834e06ac1e090208577175c0089185034e00542ed81a917da36346f28d6104b6250449e83f508e224e415d8df88d531c8c35489c68d4706ac0d28dc71a76379463382df2559082686a8208889b069c0d483c51f6d0c7e2eb85dd0d7624440be872319cd08262eb85dd05361aec2e4801f0022176c0d2831f0d4605fc02d84bf0cba196c226819307aa0f5c10447239f9a272c352896e8d470f045ac465b834e06a41e2865a863f175c2ee829b0d7600448c284a9002a176c36e8a63107612fc262865d087a212c18f891510fa243c4858907120a168414e86a30c8e1c8c6f28df910e211c423c431f8536298c41d84bf1096175c2ee86bb034e069443289d9138a225445a86a300860c7c53981eb1505219614d8a63107612fc42585db0bae197420985dd0d76180c443831f1176219443d88ae863f010c18f48879136224469886a310f7191c70a484b8bb6175c32e89dd13aa225c45b8911136a010c32386d29077298c14d883b109621e643c89d50c0a266243cc6030c0e265a425c29b14c620ec0b9884a90cb22cc45d86a3116d212e2eb85dd05361aec18fc1a7155a34540d5831f0bae00448c28a9b0a064054551483b8bae177435d8915122221f448588a102fa240c3518045155920e619a8f089053069c0d281730da620a42378a79153607ac5344829834e069454f8a6b14f51b4e0d381a514de1b4c53f444d8022069c00a81a5019612fc2264815a29a007a3abc91110fa2284482890d0a5a1d5a3efc45b1da50a8e00b80150fbd0a6e86a82a305361cb400f83c9105212f440a48298e5a0f241f684bf102b105c98747fd917e246408788a2811b18b404688be8fbf1bb43ef41718d2a05c23efc6ef02d118b63ef80870c591f7e43c808b11951f7644282b7110d16662cc819b01ba21ec3bf842b0ae21f7a3abc19b0ead0b6e0d281a905b51e8e446819b118d1d5614381ab136625cc4c3895d056e2eea3a5c90f11fe240447e874b0ea91e3622e82471da51c3e2ee85db0e1d18b6046888a879f18b41e7466b834e069458a8b0d03d2287a046d3a3011a21fa151c5d70536177415186c08ccb3ccc445462981ba0a741478944894317742ed85d7123e263c4648f0f1335105e1e48011034e00540d483e104fe0f36065914c853741b400f83c90b924a0c25083e10bae069c2ed81a9053602a413e878c8537128409a83cd13aa0a6c1ed83e10b92007c94186450bba06940d485d7082e24b412592630c3e149e0429176882f128409a83cd13aa0a6c00f83c90b924a0c3d186450a4626a420b84c522aa26643858e2102f9148e045862922ed0f3680a84a105360f3442187870cca1ff405485270b92007c941872b090e110c41f819b026a4f441e487a307b60f8432285d7002246142e784a9002a148c3ee8085014a3a8c11089b30cd6167c3c247dd8886066c02985db034a06a48bf82490e3a20542bc87dd0b3e248c4d9808b1d45149e1ed83e1034a06a44e28ea3010a022c12489268a47014c0d281a90a4614b429389c5116626ec75184fb010a02240458125049222fa3fec6650886007c1e485c9250612841f085d7034e176c0d4827d23761982332c3cd10860a6c0cd84a1026a4f4400f83c90b924a0c3d183db07c2173c25480530bba005c2ed81a50352175c20b86651242268c12592630a4618ec98c86ed09ca26942cb87fd1d3215bc27d89a08ccb210c3c388390ffe191425485db0bae12f426286611c4602a4332870b0ff6242a385c011034e0694385466587b60f840d281a90532036406d8085008e092448f441790761994421878710721ffc14d801f0b924a0c25083db0c8a175c25481a70bb6069436e8295082e12f426286611c4602a406d8041040620a44c98047121520a60d381a5040621a43fdc90708f6240a387c151029e1c1220bc22100a6176c4d3863f0e3a26ac313838710461c3c465857302a226921e6c29b003e172494184a107b60f843228053034a06a41e689c522aa4624300861f1326092c38e84c5124e18b44d143cd8536007c1e485c925061e8c25083db07c219142e785dd034a06a42eb8523079a105c3fd824b24c6187c2329189134d1fee495892122aa1314300891e882f0f6c32284a900a60a5420b91552312429c300861f0e3a26ac262899a882f12a400881a70bb606942eb89a7097a131433089b3132e388c1fa80a9082e243c385c345089b016c10143cd8536128409a93d1003e0f242e492830f460f6c1f086450952014c0d380150bb606a436e8443079a1c2c110829501161134052863f10ca1c743b4862d01b2462458f8b150152096c13e89448e17110c1ed83e100a606940d4866b2312189430f824b0e3a24ba335c3db07c2176c0d281a912562734425824a889b110c02980150bb606940d482210116029431f871d0c5a462458f8b0d13ae08942bc870e879b110c0cd84a900a6176c2cb85710fba1fec1e68221011618fc38e862d08990f3602981a503520f3430f824b0e3a0f3e4958625125d0f362b884a90bba))) (q (q (ReplayFast.packedGroup 6 0x2282053c31f026a052c00f80530bba175c11183370d82029c29b810f87ce16f441640a7802e088c19b85d70bba04d436081ab034a0be418f810f202a029c1f083d50296007c029812d04121c3c0ba85bd0e8645341f3864501523de43e683f1084a18cc07a84af132a22cc06f89c500862c62111c31f021e029c09a814b003e014c1a5822307ce22b400b8537025e04d41ed83e1034e06941f884252716118c07a910d0d32229c47e88c31d9a28ea34cc1a7034a105c51d8911121221f445e8699010e2ba2456c31f0296014c00f8135021e0d2c11183e70a6e029c1ed83e10bba06a42eb878124c5212612d88fa900f18cc1f646d3a67e127a18fc135014e0f840a5801f00a6069c0d5831f0b7a0f9c2a186d306361cb4340880705464ce4424489b94da17ac55548998022017c0d581a5114223f4481817d10fa01149b84849a13a3e02403c3db07c217742ed81a90bae18f431d846324c51b4e09a810f035606941a582f9003e0c7c2de81350296014c1f393390a850c7e09a810f0bae004402f80a707c20f540a5801f0bba069c2ed81ab034a06a484486bb04120c6c1a586a905f2212413e8193232216ec86b8807063e19240b986d29093005c0d581a5026a069c2eb85dd0d760c6c1a582f9025a063c99c48078c6a18cc758808d1601043e80a80a7026a0f5400f805306720cfc087908904121aa476087d109f639a42e383ed032618cc38580bd017621923e8c5d70bba1b043e888b7114e22c434c841718111f463e88975129a25b434c811518d11f460d381ab034a324c51e8ef11d9a230a08bc9c71376256434c81171811043e00b83390bae177409a86c1067e40541ea814b003e014c2de8743229a0f9c7bc810f0a6e04bc12c87d5138e26ec3e889588fab214c4ba894d12da1f4634c8115181111ee249880884b3175c2ee86c1034e06ac45988b7114e22c44548c150d32209a087c01f0b7a0f542eb85dd026a0ce43608743229a3de40548645067e0c841ed81a7034a06a4101870b210a02f405d9305021e22cc45b88ad1146229c45788a9114a1d2435383f508f60dfc1d5828b14161f52087c1a9034a0f6c09a801f0b7a0f542eb85dd06721b043a1870b229a069c1019085260a02ec05e814b00a60f9c2908f790152191419f901506421b740cc810f182a1f444ba8967123624d44a6896b0e920fd423d837f0516201c3f1825910c635746b747d1803e16f41ea8743229a3de40d38c1503560694805813b998e3bc4956410f8332010419f8339026a0c844e3896f12b2249c4a0874906fe0eac14583d10fa21e444c1813b029e043c46840a7814e0f6c00f8053103f1c7438747cd91fe214c48544af802245340ce8d0b00b221a20cec5d70bba1b0400885db0cc202ec02c89ce81bf271c30189c4814f0f6c00f80531126037c0ce8337014e0f840a5801f0dba12bc32a8fbe895f014c2dd83e70f9a14dc1ed871d0a42005c09581a507c206a412581350642207c48c895f118623f44b0895712ba0e1430184ae903f0f6c029871d034a0f840d4824b0022069c2c79093082e28ec68580588f9b0f6c029871d0b760f9c2908017025606941f081a9049600440d5805f0d06167c3e681ef02e64dca3e6c0bd2321167e09a8321122223f445e891302fa424c42445778bba176c2d885bd0e0d12be2bb87cc882f045c46788b083df00540508919118623f44ae89611106021c313866a81bf005c0ce83370256029c0d283db07c206a4125813507aa052c00f8053034e175c36e880904460f9c29088991d5e1cb420b914d054609fc33f93d101be07bc4ac891912aa230c4ae89610b3e12bc313904c83df06ac0d28bf481bf014c0d581a51136119c06f88bf103e4dcc45a81ef11f122fe0d381a512aa24cc47e895d0c961c5a45ac58f035e4eb244dc1ab11a6163c40f83cf1352269c301890491331bcc0ce48938e3a4222111c5dd034e06ac2eb85bd0d760c6a0cec13507c20f540a5801f0bba069c2ed81a50352175c360819d0b7616f4354818f04fa435c11148878356069409682f8844719fc3248e150bca34ea0cec0170296067499c812c833b029c0d28135069606ac17c40a7834a0f6c1f081a90496005400f814b002e0cfc0958223110e029c44985bd033a4222449c1a5003e052c00b833f0256088c44383d5034e064c06f820291230b945fd488f834e06ac4ac894d1113402c60a48878bae177409a83390d820cfc1f083d50bb603d40788055017602f43418661266621962eb85db0cc2004420785dd0d821aa432486a28447005c19f812b0672175c2ee81350d8206941ed83e10352092c1ea814b003e005405088650b76064c443808d04461aa45ad85e91621221e1ea80530bba347423391a10e863f82432c015034a0f6c1f081a9049602840a5805310ca202423348658bae00540d283db07c206a412580a10bba04d4360801f011a088c416c6a90b21088e0d581a50dba256c469882d161e088c583414ba0da052a316ca131f9228420a5c5cf2192052a15dc5dd0bb618e4843429b834a06a41e9924c811b18b40468920841317742ed8151029e1c1a0a5c29b0bae176c0a591ab0cb9052e14d801f0bae177435d82090e461aa40d381a921aa0aec8d58649078a09fc1f088650846052a43dc9b50c0626ca432c01f0536175c2ee86bb0412) (ReplayFast.packedGroup 6 0xbcc5808c7f19724cf460541ff80a6005c00a835f0e2a05a468e83ec833b0d5c0a58053021e0f9c2a1801f014e0c7c15980bb202a004400a85db0dba0f24151914d1a161d0c050805b08f6195412c81ff0c7a265423384a1011a283c022839e82df0acc05d90150296014c08783e7014e007c2ee8017034e00542ed81ab034a1b74095812d0a72113417a91f9063e0f4c1ba839702d2064c37f874d017a031432a80a1033a10d40b78461011a0ca2226c0a70bba069c0d585d71d5e1cc418a86c086af052c029810f0f990ace0a58053021e0f9c75d801f041220540a58053021e0f9c15985370a7a007c10483c9014e051417d8289029e054405d90150bba069c0d585d70dba02f406283150d821d0c7bc8655033a4f441368357089a22ca1abc3350a3e214c493898312820de41d1820b06ad147e4b7891b12ca24d44b98971110a25b41bc83a50b2e15bc25d8fb0889b175c2ee86c110a622a21cfc1a7035622cc45483298a3e3052136c19b04d90ace00f82090792029c0a282fb0e1e02ec0a58053021e0f9c00881a70356069440a80bd062a016c12c854306860aca12cc3c90bba069c0d285d721761d0c32a82588567052c029810f07ce005c2a1812f0302421431781a7003e0f2405382fb034a0966101825884db066443b4259817a031415940bb8296014c08783e7225e02ea0a2c39d0e1d050e008801505520a7c06540bb8bae17740d3801f028606340d580a7062a1b042ed81450d5202ec0cb865d277a192467a41978bba176c31a82ab278d02ee0d3801f028606340d580a7062a0514354820902961b7405d89c712de23444e589af124e1d241948197075e16941c2872710ea1f8c144829704b219ec4e240bb828a007c0a1818d014e004400a85db017609641368fed0c7d09b60a1801f028a0824053818d0176096439181a503564bec0d383150d52175c2ee86c110120044208814b00a6043c1f385db1d763b043e885370d4609b40ad86fd0c66192432d844d0d9e2264414883a84db175c00884110286029c00f818d04b21c8c2ee81a703560c5436086a90412052c029810f07ce3aec76086a30512176c36e86ff0ce218cc0cb8649118e196c22686cf181e1db212cc5dd0bb63d1c17d87150dfd02ee00f81450412069c0a1818d0356029c18a8809202a052c029810f07ce00541cf846704da02847a380bb04b10e7e2eb85dd0d8214841cf85d700221044429439f92ea25ac4bc88c5123625a43a485a509561e520a2c5d70bba069c00f8143031a06ac05383150d8220240088411202a043c0a58053002a176c0d286dd0e8619fc387872305f60dd40a2839305f20e7c330863d01760284233808d08c2305428f816f12e9147e8058b0088c323444e489271e1e268a1cfc1ab034a051417c810b003e050c0c680a7021e175c2ee81a7062a1b043a1872305f60e4c1ba8f470cfe1c3c0088411202a147c0ce8749073e25bc46889c9130625044938329032e15f41d1828b274d0e7e80a85d7003e050c0d3818d0356029c18a810f0bba1b043a187231e8e051417d83930a3e09620b7c10b12ee05bc349933912d909662eb85dd0d82004420881a904b2259449a891b0416329c6ae8c9c84b3175c0088411034e17743608c15033a06ac0d286a7104e17ac63f419d8bae177436081a7035606a44e38975128e26244968c150416402c653414584b2050c087801f031a175c2ee81a70356029c18a86c10e861c8c33f870f0296014c1f380170022176c0d286610176067429d8131040205120cec143003e043c0c685d70bba069c0d580a7062a1b043a185db0cc202ec391864501520694100819d0ec5045e2eb85dd0d82045a12cc01f014e050c0c6810f0bae17740d381ab062a1b043a1872302960e7c3414117822e09621cfc01f014e050c0c6810f0bae17740d381ab062a1b043a1867f0e1e1c8c7a382fb073e0054008851f0196118420890150296014c1f381a5048e2c2c7da866926063b04608805f0a6e045e3ea81168e47004400a85db0bae09bc7f7467f80a6176c2eb82a3073a0bec38e826f275515de0d4826304c233fa0a1c815028512be15892ca8287175c0a58053021e0f9c0a1912f1d5d0eee20b8ecd114d050e0a1801f0412052c029810f07ce029c2ee85db0356069418f819321b20f4c1eb83c50dfe3aec1dd82f50296014c08783e70a6e14e42ed85d70cce007c1048ec110ca201c33f43bb80a60f9c00b81ab034a04b417983bb0a7a1f421ddc017025a176c2eb86670022104435186810c910c7e0d381ab2575050e00f8209202a052c08780a70bba069c2ed81ab0d42050c0ad86ff2576014c1f3831f0d42175c0088411002e176c0d581a50d52064c1a185391f0a0f5c1e2888f0cce105c3408649180d0c7e35085410e461aa20a1c017002a4c02087c0a7003e17740d381ab0bae171c2de857707760c5436285910dae1aa2053c14b003e014c2ee85d7026a029c19d86c1028614fc0874143814e0d0419d813507c20f540a5801f00a6069c2ed81a90bae0c7c2578143027a0f9c2dd85bd031e09f443290d70d0112be09a833b07c20f5402984af0f9b3ae41f344af8bae177436081a70bb606940d485bb0b7a063c354827d21ae1a0432487171a750c7e2eb85dd026a029c19d86c1068a23fc48889b11215088e0b9887d1cee)) (q (ReplayFast.packedGroup 6 0x2454482890f0b522134058847910e1011e0088015018e06ac0d2805d0db60824829887904b215dc49989391102011c9b84259874e28c2104c01100ba069c0d2820910f21c5c69742098022005406388db10fa23ec0be93cc829b011400b801527a50516890801e814b14c40524117834a06a41cd9304808b007c02285310b6e02962e78fa2808b011400f85b700a643541f34045829a007c2db80530bba004400a85d7014a011429a83e7028a082408b851d0d7a1cb412c881301950966008816f0cb60f844254209828a007c0228535029a16dc2ee85d704b2453435e851882970f5c1004145803e011429a90c881431abc28e4045808a02840a281ab034a1b2a0a2c0a507dd04e643c889a81430114052814d003e16dc02980a1073a08241e48139028a3f4c0a5871d05663cfc1f342b38f1a1c2c1a5414b879216dc299819d0d5e1e5c6164139808a02841ce80a5003e16dc0a540a18e1e0116052801f0b6e005402280a301420acc15d8139055618dc803413983de005c09581388577007c029852f08b60f9a159c015008a028405180530566007c2db805321120c0c29783e705764532181c017110d0aee0d281a908ba12f40a1920082733c7c09c41738d3223f209cc01100b6069c0d2808982fe28ec44c4045808a3c7c00f40458022029402d814d0dba04e40b9817f0089021e1828838808b004402d826d034a06a448888ff1206228443e88bd0e920cd402284b9010e23e4044824c810f069c0d58385052a021c06e8a130606285a044c61f0c6a18dc48989050af20e2441180892121079e4ba860712cd05ce00880a500b6303a09cc011014a016c0a681a7034a06a41f683570c3e0e7c0b9887914ce0ca453e8a8914da079c1138417057612dc09c883d116e22a43b383050d990aee0d38a7d029a259c48f8d1503820aec39683bb1271105e0d38a7d029a25cc4958d1503820aec396894507770f249de41398a5612dc421879102710e7e0d3801100b6069410188ff1206228443e817d121e3a4c421879124450d5e0d3801100b6069410181a9049a0d5c48188a111f221f40be88bd008a021c50e4357834a004402d817310f22a9c2f48a6c8653069c0d2862c863f069c008805b034a175c101801f0bba005c2ed81ab035218ec31f871524c64bec0958899147607bc0a5c14b264105160298017025e05140c041ff85220a744404171924624ac3238930814b06ac0d2817107ba0f8417a801f0b6e014c29883e7098a05c476883d70326050c26585db0c7e1c8c1ee80a5033a224a0f7c4170776230a0cec6af0e85029600a801f0b6e014c29883e7098a05c476883d70326050c05284cb0bb618fc39180110196196c1f083dd095206740209157083e3c9c28b810b1fa642dc38e808d073e19920cec01f0b6e014c29883e7099613140b88ed107ae064c0a185db0c7e0f740f7881f003e14c402983e7002a005c0ce816883df007c298817107c23a1c0298ed10b6e0f5c0c98723002a0044065865b07ce132c9e884c5028602942ed863f029a177400b81a7035606942eb86dd02b6053c194808d1d1228ec3fe81ff0d7a1bbc58281ee83ff014c2db853107ce106428e4171803e16dc029853107ce13142658ed10022069c00a85db034a06a42eb86dd03fe147428c841f0406096406583c502de159c32e831f0f060d7c0a78f470c76028c09a824b011a0d5c0f78171073f0f3c57d41719352232c0b889aa86af04d49e881a7034a080c1a0886906531d5c483431f803e16dc28c8fd30ace069c0d28203029a005c00a81ab02d240040a282fb05b61b2c1a542db824a051a12cc01f0b6e17742ed914d21b2403a0ffc01f0b6e014c29883e71da2177400880150bb64abc0b780cb229a4364383819d8ace1064287416f834e06a41e2827e829b007c2db80530022069c00a81ab0352436c1e091b906360534768853107ce4abc266827f0195053600f81ab034e0c6c35c83c1062a16dc029908907b63cfc1f3814b80a64bc438e41178022175c242840c821f304c6ce8c311a3102ee367817e814f25ac49a864d12f1007e00f81170412029c0b7870f0176043c1e4839905b6014c38e82471e42060208bc16f0296014c08783e7014e007c00b81ab034a06740a6853d0a6e04b48c0811703fe1dcc18f87d1229a1aa20ffc1170296014c08783e7029a02ec20d84a4822f052c029810f07ce053429b853d0356029c0b781a5002e06740969181003e069c0c68315089a045c3e88f790e861aa20a6c16f0176052c029810f07ce007c00885d7081e096429c844d03fe06340a68743093a422459782b38c723d0a0a6c01f017600442eb840f033a052c029810f07ce096429c81ff018a02f4053816f05461954008805b029a06ac0d28e9d10d22262151c5db0bae065c32f4259833a052c029810f07ce44bc2a1419d8296014c08783e70a7e0d5a0b7c14b00a6043c1f380110bae4514159814b00a6043c1f381ab034a067429f853d0a6e05bc17c8117834e06ac053801f03fe063418a9015022d06760d381ab014e007c15981ff031a0c540a58053021e0f9c2ee85d7033a42ec1f7419d856602ec00f81ff017a052c029810f07ce44b40ce41ff8176043c0a58017002a127c2b49300833b007c0ce9089014e0c7c354835702de0acc05d801503560694050886303fe) (ReplayFast.packedGroup 6 0x7ae2f18a3480af007c890805682fb21e40be41978bd637420c2cb9304ba2e420a6cbb704ba2ea2044c3010655015e02b839b0c6a011c0428045003e014c2ee8011034e00542ed81a50352175c36e8089054e080c1008339049601041ea81350e160cfc31c84131da2032422b91b30cc20cd40a686bd0b6a1bbc37683e70952107c3aa8247130a07fc2cc87a2829b175c2ed866117163f94324408980ae18d4023801f00a606ac0d28089032e06141ea829b0db63a740a68ed121390536022801f0022069c00a81a503520324140814d0c920ca41044185832e02240238045003e005c008801503d6067402e8185013e09668718162830b065c9de80570c6a02240f58047008a0674008805d00b205343248015010a007c02985db014610f414783e70b2a05d479d841d033a010412c829f0efe1e6c0c2893d22a223aa0c2c011002a031c0d381a505722e840c28bda84b3004400a80c7034e220412c888c853f18a425884bb13650a3e008842300b9096644281c105722e82123c1ab110634c43ee8bba83d7007c0298ed10b66204c1f3419780ae18d402280530022069c00a85db0352175c0cb81b52366053432f41b58192126c9eb419780ae18d400f80530bba176c2eb83d50e6a0a6c32f865d0c720ee41df8ed10b661b6c38386bd0f2e0f8c28a40ab909a1c9447986a511c5022602b839b0c6a011c0428045034e06ac0d281a913c621f4487829d01560a7c125861f0c7202244828645096645dc41f80a92366388c92283b91d3a1d2a055c90f09760a7402288db0dba23ec05580d90efe1f2c3cd81970dda24342ce914e832f414c42689148113015c31a890f10fa011446d8047010a007c0298011034e00540d4861f011223ec9de828107aa02a406486db140a3b440be4089921e21f402980ab140a45dc32589071da23c7c0be4057808e021402280530022069c00a81a503521b741c483e700ae131c90184c10996028c06483990496187c33a8281219202241ea870b073e44ec0ce89e3122624144888903120e065c3a38529215506760d381a9002a00440648281034a061c15183a704b228a40f58a2a832f236c43e88fb12262414480828f01560df42b6408980ae011c00a805307120f9c26380a3073206a400884c1034a480c12584cb0bae103400f85dd0bb6091c0cb83bd0e621c142b38f4e80af014c1c483e7008e011400881a7002a06a402b829b01120acc25e80c92366432425e85d70bb619840d381a507760a9c38582008113011c1c480570536014c1f384a9010a011400f8015034a06a436e80a30732092c14483e1054e0a7c181839f033a1f6c0da8011002a031c15d831f066602244d489530c060d5a199d3d111e2275444a895d13ae06541d8833301b20e0c8ce4089811225844af86250c062f62044c3570c06225c04489da86af06ac0d28bbf172e0b845ee431f926625144a48881011224ea15dc0530572082415185771da224cc4a289491276251c49c88790af218942c1420980a6082476882ba860700540d280470712015c0d480a30732092c14f805307ce007c2ed85d70cc248b4154c4830a3906d646d887d11f6244c482890f11fa02ac044c3830c4a15b202bc5db08ca18ea023c04500a6177400881a7002a176c0d281a90bae093402386370c720e2402b8089036a0f9c38680c90cc24f3c8d941b58112011c0d481a5049a18e41598637003e06ac297853502720c0c97d93068273004400f853500b614cc09c4089834a06a41549305063e4c1c1c9808880af011c0d481a5049a18e4159801f0022015c0da8ea923ba0c7a0dac057008e06a40d2824d0c720acc1c4801f26da113202bc1a9034a093402386390bba176c02b81b506ae1c12226c1a703520054022801101920a0402381a5049a18e41598637003e3c7c1dd42b3803e14c415943bb8776082221ac50b07cd0eee008805d002a031c151841711f6243c325890686af007c0d481a5049a011c31c838906ae0eec98383d70e861ae40ce804500220e649828015053e031c15382890c6e1b740ab856921c643c4104801100ba005406385d7081a1e8c3aa82b90c9623ec20bc87904b10eee0d481a5049a011c31c839f8bba176c84586fc8713007c2ee85db0b56345a1abc089008e06a40d2824d00a64e8218fc1a9034a0934023863900a617742ed82a90992217469583e68567007c02985dd0bb613148718d1707cd04e60d381a5040622641118138811306a40d2824d008e18dc00f8017034e173c29785330a6a14c409881ef0566462c04442b3802206940d486cf00b60f6c98240478352069402382ab10ba4c1c08bc0452751011e0d481a5049a011400f85dd002e00542ed85d70dba18ec8bf839b022e498c14482a7008e16cc2d585b50c92058c159831f23260fc219ac2b911d62234055893c863f175c2ed8661002201640c342b390fa241425a82b2808f06a42ee85d7034a09342ed863b0736498c1f08117003e014c00b81ab008e0f9c99085330a6a14c418f91ff03010a8e15c85771279011e2e784a9034a06ac0d4824d0bba175c2ed863b0736498c97d82a707c20a24022801122fe005408b80c7003e014c0d386dd029a0a8c0238ed10c920acc0c3915721420aec194c2b917b606145d342bb834e06ac0d2895510f6163469742b38c92236c43e890711f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b041f740ab803e005c05880d923fa02ac09740d98022069c0d5911900bd02ae00f852f0162005c3dd812b003e026c05580530bba176c2eb938307da036435c839f073a1c74319845923c2197206cc01f0bb6175c28a8f4f0b9216cc2d587d9224902c600f809b00a6005c0d381ab07de14bc27d83ed09b642f40d1831a8157069c0d587970a160c6a04dc047003e014c2ee80170022069c2ed81a50156065c8a3822507c20ce419d80d901360e241cf86fd22ae0f9c09592c10a4214c40f78a3b0d02167a04dc0d9044a0f841ea80ab06760ce41ed804700a6176c38e80b1268606a40d3827f008a007c00b8011002a04e406880f12322026c12c413980a6447a058c22507b6014c38e80d907c206a40d383d504fe02ac19d8339003e451c0cb8047008a004402c82650c6602c476885b302720f9a058c011002a031c0d283350c9206740588b9b17d60b8447e4265844a0f8406c80470bb64d0a0b9c5eb1469036611283e10352069c1ea827f01560cec19c83db032e007c3598047008a014c2ed81a514c6170c0b9871d01b2099431f84cb0982088c19a819d145223f415888fa84cb18cc26284bd077505ce022822507c206a40d383d504fe170c00f80ab0d660ce419d8a630b9e451c0cb804700a6005c00a81a5073e04ac7c580ed211a13ec0f7938b147605ca112c01f0156451c0d381ab237202ac023801f00a6177400b80110bb606ac0d285d7044a0bec1db829f0dfe1c1c38e82650512159c287828f081a12f4260863e851f438c265863e85130f9c990853523fd099611280530bb6177405582fb076e1bfc38e8707053e0efc00f86b3008e01149d481810ad2099431f92cb1da5099600881a7002a0694871863301361174063820109460eea112c045002e00541128391073a0582112c5dd0bb64b120cbc01f0bba069c2ed81ab034a4bec19b82c923e20bd435c83970dfd0616688825b1a09053638e93ce8157014c00f80ab1da20fb400f80ab00a63b4425e91e08157011c022801f00a6177400881a7002a176c0d485d701560a0436a80c907a60ee41e393cf053e1c1c38e80d907ce159c14d40d9899e0d72055c047008a004400a80d1015605340c2891711be24f449a8881075a169c258829503161e7c3b480d903520aec1138b7c830b02ac022801500220344210414d8156202400a80450022034400f8053002e175c0a68161053e0ae4206828f0842014c15c80110356069449a8937056e24cc17c92fb072a0bd419f8123026a455c47d92cb082d053600a804500220344055835f032e0c8409a818504ca0b7415d82250bd60532112c015008a004406882bb008e06a448b88df127a24d41448947114a169c3a48fab044a2df215dc1a516f106160cb8135002a011400880d10156069415d8b9d030a1a5c4a342bb832e04d40558015008a004406880470562245c46f893d126a0a244a38d0d06fe169c3a483451f562292158c08905c20532132c015008a0044068804712662554470894d1232257c0c28195075a169c1458749229e1e7c3cd87bf0fae0e1c112896104ca1bbc3268962832f02ac00a80450022034402381a723f23d1c15682b10162065c0a6818505c225744aa894d184223f20c2c1a7034a06a40c28b9a829b069c0d4814d17d5065e48b88df127a24d449988fb128a06541d685a706460dfc504879b031502c60d581a5172a022468689328157202400a804500220344023801f00a6175c19a82a30156022414788df127a10341d682b90b6a0e2414f899d07221c7414482bb0c3e065c8fc8f4700ae0ac419190510161065e00a804500220344044801f00a60cd415c85b512960a7c46f83ad127a06ac1f08321026a3cb40588947010a11d435287ce815701141518335002a0044068801703560694055834d056e058402b82f925f60e5416e82f502ea0cfc91580ec815701141518335008e02ac46f893d126e0eb41af819705120aec0588321064647e402b42bb922e0dfc15d8c1900ad0a26023891705120a5c9658944832f011449e8937066a202400f8053002206942eb847708ea0c041c482b9081a065c6914301808a0cd437784af0c910aee48b8335002a004406880530bb606ac0d28387070a0dfc4a488c100ae3f7417c92fb05ba1cf40ba922a8163011446f85a7032a007c02986dd1fee252c2da925d0dde1be435782b91292250c4a389390e8e15cc25685290fc102ae02282a3066a2024023801f00a600440d381a50352175c36e857707560aec05888eb11ba0a2c05588db03820c9467f8a071aa234142388473044a353c7fb840d11ee16d415c40ab808e011446e8335003e1b741568f47064204d41a2833f11e6227c02b8749033214b41bf87d71e221f2c3b380ab11ee497437786a1215223d2058c577008a0a8c19a8047034e06940588923095e26cc1808f47026a0c0c1018135136a01544c8860119c50c0e0d38907038221ec6ab43018aee0cd40d381ab034a0ab497d890700ae07040d78d0485772394058897e857314c426683e6853f007c2ee85db0b564ac214dc5330d7a4b5202bc93312aa02c44704047808a007c0298017002a011c02b8099053e14c4266829a85670c1464742a391c625ac0588934853f011c02b809d07d90a3e0d5828e8537318c1f3428f9776022449e4209834e06a4516825d1455) (ReplayFast.packedGroup 6 0xf9a1e5c41b0a0e103a1dac48f07cd0ec67dd9072873f0e7c5bd8029144d0e7e016839e875700b45c143a7883648fa1cfc027149d0e2622a8b2e870f4944756438580de48da1c1c1ed20ad0dfe2a783e686fb01b41318f5286bf14dc97042b98afe452415c435d85aa437499b4357807a17dc1a5d055083a0d0c8f0840c868746ac381433381fe38e2195c3ad22d10ca60cd8eaa864b0df44354323820e11f218fc5a10a090c5e23a8f5c860701b496b4301891a4d9a17ac3111c49062e0c581bc8163139c058421587aa0852170c1070e110b763469224859301ac7b342bb820e20aa15cc03d26fd05061778140856f0d8c96942b1a42644ca154c0ff1bb90a7e8218224853715947384297820a4eda14ac68b25090a3e0358fae851704149ba428980fa4d8a132c5ef1fcd09663088f7e845b00e47bd42258b0249d20f3c5bd2505077607e87c0836b1b042da86bc834742742318245235e033c87c8ea10315065e12682a71f9d015626680552511065689e81dc831706e41f883ed2286190c320860921f1061684d83ec828b143c96041398d8a1af4904850f0b6e14cc1f3413785be2e6a08bc0292479038e22480690a92390a056c99f11d202b444540d9957a089c1148aca814b16cc2da8666813715dc0d381a503520612024c227045a2eca023cd331a5211bc69240459232228c08a8924803f011c04d801f034e06ac0d280a5008a14cc13291b90329011606c8049008e026c0228197026d03660528049008e026c00f85db0356175c2d980d90cce038c4028264814b02940248139008e026c3228045003e014c0d385db034a06a42eb86dd022e051409b81970b2a16cc2d5838901b2199c38e82af077209f431981a30401012604d8045003e014c00881a7002a176c0d485b50e6a1cb4024801f01361cb402385b5031614d429880ba816302c4225869312bd062e02985db0bae0f9c0f2867905420aa43304117826a3e82024c3e10092062c7d140a5808a005c00a8117014a1be40b140a5808e007c022809b022e096405281968363004402d817e832f014c00880150bb6175c1f381b1051e069c0d481968363121c4fa81b4832f0ee442841958672080209bc29f008e014c0d381a507ce24a414440ab89c64b52024c5cf00a600440d380150bb606a40c587970a39011e02281ab034a02ac02382f523f20e549d44047815608940d581a505f2042c0cb92fb0136011c022801f00a600440d380150bb606a41ea8321026a0d0413291570092062c14a8137123623fc0f388a918ca06c45364137832a011c1d68869120623e448888a10a521d2409b879105160f441c3837912261bbc480428b852e0a2c487865711f50a5643488da83173b4429882b907ce147406484cb04fa444a024c01101560894029801f0682455c0228197013604d413283210356069417c810b0c8a1b740c585c1052a236c47988f711c6227c35285a5075e1c94475886f1da21e3c02488e6852b16a448a8db712f1062e0558053003e026c1ea81ab034a4bec0d385db0352175c0c580a904fa197c3338ed1098247820c5c6dd0136191405581970356069417c810b064204d41a0818b01560d040228197013604d419081ab034a0be4085864511e623dc471889f0d4a0ebc2968e7883170a540c59167075a25e214ac79d0f421e3c439884d13ba22ec2968136844b06940d592fb01361914022801f00a6069c2ed81a90bae1b742ca85b30b5616d41c4829f01b2199c7ee83431a060ee413e8633034702a414d88e9135a3bfc42640ab813619140238045003e014c0d385db0352175c36e80ab1da208942e485950b5616d41c4829f03460364333871d07720a9431982fb04fa18bc19080a905360a544a9429b85620a6c0c5879f0f42200c439872913724eec4e942b191d623bc2b893bb08561534400429b832a0f2c1da83ad137227744e9897909561e1419d852d11750a564748921135a24140ca837f076a4f52112c01f015614c40298ed10136191402380450022069c00a85db035606a42eb83e7057212a4262939109964abc31f865d0cc21cd484a8e230e3a0c5c7d08225052a0a6c474892112d226a44d389ab120a06541d6837f0c4e215a14dc5dd079e4e0c2c7429591c22464441895d12aa254c0568522844b014c00f80ab0a620f9c04d92af0022175c7f3915281631a7422540ab8136007c02980b107ba02ac11286770e3a0e247d142258156026c00f85db0bae3e8c06cc5b30b6a1972055c0b107c202ac2e485cf044902c614a80b101b2007c29a809b03461e5c05590a104ca1454022856711b10a5606c83db1e8d0a3e32f84c10ccd036605580d901610a2604d804700a617742ed85d70dfe1c7433a865d097a18fa06cc09b003e14d43cb85dd0022036409a82650a3a146c2d5838904b21c448c981251c52460a132c5dd0bae476a12cc045003e005c00a8c6281b3026c00f85db0bae089417d85b30b6a0a7c1dc8666816302ac04d801f002e176c0d581a50bae036405891ff0a5e08942d985b5053e068c60b8666816302c41f742258136007c2ee85d70f2e39f428e41a387120e4414f4139873a0e7a06cc135069502c604d801f00a6005c29784fb0f2e0fb426d90bd034614742da8389053e1f647ef40ab8136007c2ee85db0bae02ac39a83bf076e197c33387070982)) (q (ReplayFast.packedGroup 6 0x314079c4c30e15031607985d70bba4dbc05f80bb06721b0419f80c5002e13942b286690022103c02981ab034a127c1f384ef03e207cc35141f18cf60f6c0298017002a42142ca9060817702ec05f40f3a6de204c13640c58ce202fe9b780530bba005c079866d0d3207c427080bf0446130c39c40bf83e203cc05f936f018a0a3409a826d261e0efc2e1428da6de005c2ee81f109c203cc336869900a6130439c40c5a6de005c2ee81f109ca03cc33681a703560c6c05f801100be007c0d281a90bae063406280bd02a20c5409a83370d763b042f4817d0c964dcc5578a8906a6253a0f8c0f30cda069c0d5831b017e004402f85d726de177400b81f1051a3b9c33c818d062a04d435d85e9079d0a3600f829f07d907c634c85d7003e014c2ee8017002a088c26180bd07ce05ac2b58493225a490a079c0bf0152004402f85d726de014c2ee81f1098602f443488a111fe236c23983ad051a1b0436280f305263b62146d36f1216240c2eb8011081e069c0d5828d0d4e24441368888851b339c20a8cc684db014c2ee80170cd2190a0f8c223017e02a4008805f26de007c02985dd002e00540d581a50bae265430280c7031a063c13686c10d8a04d419690eb0c8a1cac1f390bb23fe0be49b9894d11fa254449981f112b909b6111826d0022017c00f81ab035207cc8ba88ff126a259c4bc88a914ce0a3419884b90e8a0ecc06d878707a20dd41b9896514ea0d3c53b867e8c0b004402f936f003e17742eb9259218a181205fc01100be4dbc00f85dd034e06a42eb80bf04461a7414092590cca1964302c6c503e6181452c46a3a6e6253234ec01100be02fc111801100be069c0d48c0f14a2293c4248a2681e704d42ee85d70b8e16e434c86d70cda1b1205fc5d700224dbc207801f00a6069c2ed81ab0352130c05f80f31e960f5c1ee91b906e61a641f384a50cbe0a4c39f4699802e00542d685bb02d51a5e00f85dd0bb6175c2528e650cbd0f3e0be8a58822b176c31f83cf257901160228ee3127e045449944c18022017c26084c302fa088c52c460592ce23fc30289728bd3007c2f486550d020f5c19646938caa1cea0f9c1a703e519fe33f81a919fe007c0d38353192919fe0d381ab190519b633d866c875b0eb49a38f128cf3031400b86791dcd19ee00f81ab035219ea33ec2a1040119ee1ea83db06e519e600f80c511a919de00f81ab035232ac64c8353199119c6020817e8c8f243c48a8647120d17a60088015098217a2149c0530bba175c85d82930d8107961eb83d503c919a62ee801721d119960d381ab035246e4922465b90be25aa022c04504aa082c771864d930204544a7464b8022069c0d581a500b6080c0be82231521190e99283e68c8325fc4dc86e1136d18de02983ef07e214c475f4635821e253a098c5b90261166611c9294842701bc10940ed81da3cb48de85988c5f1aec91c86c48c5b47d494745c189e217cc34386bb06be1702314c49510a9189e750818a8c4b4d94988447f877a1d02139c10704e641ba1dac613087211fc1da460789964cfa1cdc60d26a63d041cd863e8903183496144178902105a301c3ed07e2068429b842687370e6c8da4601a67e19f22f4c4cf01950c8e0408565064610ea15cc68f02120ae22a6c5c50b8e13ea1bfc4f106fe0f9c21f854d002613922e0c5f30d0e49dc35d800f251516a6276841b07d5169612591e7049916061f781070b0213141f4841b22da137a2d0cdef0bc637da2cfc5870e7116062c0858709bd167610290cd0ab61ce22ccc03708150e4e9c28393049d165e27a810309bd165605e80c300b5163e0de910924a916162979394880301dc2008585003210148a5458d854e3c6a2c2c45500ee176c029843d0b073b448a5457d88024c52191c48d064515e679c83f08ae713d47d9456f8aae0f9a2b6c45b07d9155e2788f648aab10641f744358a2610d22a8c42307cd125e2a784f11732125c1f6454f88a24e722a6c5ab0b6610e229cc07d271904e68a681388a671a1c9c142b98bee138415c84e48a5b17d48d1851105721382295c7ad0eca12c2294d2e71fe904c635a912681b304c406c812c8a170b5c1c582d286ff155c1bf448b8916114c295448b8916341c2958529091617bc30985810abe4da487083e7224a102428591cb0e7e19841eb90068a57122c9a645298916202206cc3412399012606c8abf00922e4a292cd67150a045c6a1451f84ba38ac4224253877e0edc1eb83d304a6085a28cc1f503ee0bea28bc07d08a63ad47a083f11d8a13ea28ac5e31b45023e06a8027011d143e1f7933107d90ae601e82b88a0b0f4c17e44bb8252442a25bc06d0ec112d634682d70e0a1c043089146896704242a88397102d12c67318f9d1f5112be8529129082112b696d81070c563f640b492ed25d1128600e848981f6140c2748fb887cb0c141a983e4890b020408391d0890713d4834447d803e39fa16dc53b05b511e647d8018813b02747f544738a5614944f7446580f20342230c06b04b638fc339445d8e2a18f222bc68d05ae1c1416a8397066e0bea21bd17502c205ac2c2913e8803003c00984551caa452c21b8f2f1e4610048a48419091a122480683e6886f003c8a085d3086e1b42226c0131caa452c7b6841fa3a614dc20bc49107cd0f8e00783a7002610344ce90e10aaa) (ReplayFast.packedGroup 6 0x540b087d122621aa206ec01f00a6177400b81ab034a06a42eb80dd02ee05d4088818901de05cc09791ff25f60cdc1ea824903621b040f9c1f321ce1aa20d8c5ab22dd05ce077818900a614dc960835f035e0f9a077c0dd031205440ba80450bba005c00880150bae06c402f80ef0192088c0b983351c461f6c09792c10cca1b042bd4173834a05cc51440ef808a0044077901f08c906c606e818902a204440ba8177008a005c00881ab034a06a40d882ad260a03c42328225258204bc19f91fe844b007c2ee81ab0bae201436081f30d5216bc8e54189802e044400a816b03120f242de8193003e062400b8111002a05ac2de805307ce45d42ee85d7044a1b042988fa2844b03740bb8045003e062400b8111002a05ac2de83c90e821c8c17d8337267204ba0c4c017022200540b580530bba175c0c486bb0b6e44841f34189802e044400a816b031203740ba8177008a014c0d381ab063606641f3819301561aa4112814303e508960d281a9049207ca055c0450bba005c00885d70a5e02aa0f9c01f035606940d48cfd194e32e463f8b0106a6089c48e4199834e06ac18d8017002a05ac2db882c83130374029801707aa06443ed83e709ee04ba088c0dd02ea05dc022801f0bba004400a85db035606a42eb814f02ae0dcc46a83d7077a0edc06886670d7a07ca06ec01f00a63b0406e83e7025a04446c583bd04d904b600b80152555037600b84f70259035e029801f002e066406b801501ba0a340b440dd81ba06640c48225003e014c148856a81bb03740cc8189044a014c1f3801f0e7e177400b88210a124b7c2768542852303740cc8189044a014c1f3801f0bba069c0d5829107b60c548908e648523007c0cc8189044a014c1f38eb50e3508962de85af04490626148829f031216dc31b4189852603740c4429f85260374148829f03110a4e0cc8293261d0a7e2db93208527007c02983db0e310a460cc80d7003e014c00b801502c20a361ce871884db16ac0d742298de620b206bc01f035606a406b4225803e005c00a81ab0352058c0b5839d06e507ce07883350b2207c621081b2835f17740d381ab0bae1aec18d81ae826f005c00a85af077a05aa053c011008a005406881a5129a029c15181368367252c4a386a5126906be2eb85dd036a20b20ccc053003e0f4c38c41898bba175c360882c826f04dc5b940dd803e014c00b80150e320e741c8816102d216c489783e6818b3ca406e40b1816203144ab416d87ae0f741b94111803e06ac0d4838b06e50316058844b0d2a26f205dc01f035606a46e48e1f06a6364202cc959129e255c49992ff12c6258405883a50aea0c92022c01f00a617740d381ab0bae02ec76884bf00b20c6c33686a10d3215641f386bb248614fc29b92590786195498793d106420ce419b804512022444484890f114223ec47e829103320e941bb8ed5065d011602980590bae069c0d5831b0bba02ec768866d0d32156435d83c3261e0f6c00f84bf07ce14dc19b8719002e14fc09792430caa49648dc85db034a06a406281ef0302109406f80450496027c31d40df834a06a434d8cfe818b014c02c85d7034e06ac18d85dd01763b4433686990ab21aec1e1930f097e0f9c29b8337002e14fc09781a5084a28ea02cc05301763b442ee85d700b21b1436085b90ab1016606280bb097e014c768801f002e00440d380150bb606ac0d281a901be078c2c881110b8e14fc410853d0d521cfc349873b22ea0f5c1de816102d610dc434816d053e4a642498059182a06cc91592fd2016140c594863f18ee32741148cd88223014c05d84bf1db23b44088414b803e005c0ad814f1b1604b43e840df8176014c76880df11fe1b64416801f0b72079439f40df80a602ec76880df0b720446088859081bf031405d80531da2007c2ac85910d521a9c39f81e51221031605d80531da2007c2ee81a7034a175c4b780c5139616e492c855912821b04732869307aa0f5c1aa81a70382037c64540c580a602ec76885dd0bae1c7c36280c502231b6435440c580a602ec7688111121603142ee85d70e3e1b140a589c3003e005c00a81a502d2362c95a8959071a0e4449389c9035e1b7c6a04111818a177402980bb1da2175c38f86c502221b64354814b938617742eb871f0d8a007c0a589830dca33f20a5c9c30b3617742eb871f0d8a25bc1d7801f034e06a40a788d511da329c64981891282097445c4111803e005c0d38015034a05a495a867b01e70f7410040c58bba014c05d8ed10bae1c7c362896f097e005c0d381ab0b5a15641f386a90a7e14dc45989bb018a04b446881111876342461240c58bba175c38f86c5035606a40ab8151130623b46538351197102ee1f680c501e602ec1a2801f00a6005c0d38015035606940d484bd03e20f9c11285bb02c60e3c0a5837283e33ae405d40f387da1a6405d8053097a1f32062c0bb1d72031474381470cf61a6498540c581763ae402980170022005402e84c307ce16b42dd869902c619ec7658148817f0cec98740bb834e069405f80bb24fe06c405f40bb818a4dbc33d8699017e03cc2eb83e10176004420781a7034a080c34086830da61a6400f8053002e00542ca84930ad605aa062d36f026a19ec34c80bf01e60ce41ea85d70022103c0d381a504061c2c60e8697261607c205dc0bf0176))) (q (q (ReplayFast.packedGroup 6 0x69c1408045002e004400a81a50082016c1018187044621f44838479015e28ca020c1a9034e0a040228017002200540d280410406061c43e890708f202bc2104041802a01142ed8023098a10f420984a9034e06940d4804114c647bc0f28819054e065c100861f07b619ec19c82490eaa091c042829d018a19ba055c8a310fe010c47c405f808a007c00b81a7002a176c0d581a90bae19743309095078e0dcc8d9816b02c23b4c8ad4059a0da008a02bd3830ad5008e02b802300a60164055914d0162017c1f340b18b8e493c05d40ab81ba175c2ee80b1017e008a02fcebb0045016605580570046011402981a70bb606a42eb813d027e0f9c02c8281212a017c2de83c50cba0a9417d405f834e015c0d48059212a014c0558023027e0f9c05880dd0bba175c05d86c5256e20b202cc0b10bba03742eb80530156008c09f83e7002a016400b805f02c616bc05fc6c5017d017e02980ab004604fc1f3813d0b7a017c05fd2b7017d035e1828cd4817f02c406e882c80b3014c0558023027e0f9c09e812302ee049402c814f0b7a017c2d892b70331016602c80bb803e005c00a81ab035204dc2d78ee480b3035c2ee80dd0162008c02281ab034a175c36285bf256e055c02c86a91de102c606e80230bba069c0d585d701620c6c35d85410c5d02c605880228157037401185dd0bae02ac1a486bb0d8202c61e180be8157008c02980ab0a760f9c29d82db1d0e19ec09640ab80463af406b80230692069c0d5831b01ba06941ea867b06820d1405580b10d522ad469e80bb272e358a06ec0dd0046005c029853507ce16dc00a85ab02d619ec0b185dd216e3a1c2718fb30a35037600b8053004614d41f385b7002a16ac0b5867b02c601142eb85db0b6a007c46a8667013617442ee90a124d9015e0118045003e014c00b8011002a015c29a83e70b6e16ac46b846480af008c0298017002a015c06e81350a820f9c0c7816b0b5e4adc008804508ca17740d381ab0bae1b141df831481bb008c2ee81a70356175c06e86c10d760cec93040dd808a004400a80dd01de063406840ef81ba0efc1e3882c81bb015c11480ab803e005c00a9175137e1cfa053c09b008a0ee40b786d480af175c2ee80570cda1b044168045003e00448ba913111aa119202bc023008a014c008854107ce015c0c7846507721b5432b866d0046175c2ee93c88137007c0d581a902d9015e022801f002200542ed85d7031e032423283b911aa1b542d78fda8047008c09a91b100ad017e04d8045002226742ee85d700bd026e00b906680bf06440c7930f0271015e01181351d860fba011c0d700a600440d381ab01ba008c02b82ff078219b418d831507b60ce419b80a7031e0f9c04d805f0161026e29086a1002202ac04d805f8a5e14dc02f40ab803e069c0d581a5035230e46178c2318d6306c1a98989115624040f488408137014c0f7810f0302026c0089214813702ac04d801f0222219c0778ab6822306ac65b40ef8156026c0d4886706a62a32055c01f035606940d48d211a7e0d4c68940a7834e06ac18d85dd0bae436c8a686ba8137007c0d381111ac9022607e80f918b9015e01180dd01ae014c2ee85d700ae05442d883e70112026c85d80b103de302204dc08900a6008c02b85b107ce05440ad80dd01ae007c8ba809b258207bc077409b8d521f4429b813a8113037411740578046037402985dd002e175c02b85c70b7a16dc0da84e50d52066427d814a80af008c00f805307ce015c8ba80ab1059015e2ee85d722421b02011c0dd003e177400b8015035606a42eb802302c605ac46a867b071e1f6c1b983bd076e1af42c880450bae176c3338011002a03440d381ab0366022405381f1060a015c04d85770701008e0118173a582448a088c1a7035606a467f83531a99043e32688aa81df17742eb86bd034a06ac17c801f01de28f44ba897712ca25e44a686950dc231aa077c01f034e06ac0d48cff1846307c61383531315008e06e80450bba00440d381ab034a06a42eb841101de043c0b986c102f61aa40888cc718162c046538c93197231fc1a6802300ce00c407c82df1fd105ee2eb85dd0d82007c00b8015226216bc0b08e6507a6442a0b9c5dd002e069c00a81ab0bae19b418d81610d7605cc885410f81ba03bc00885d70bba005c0d3801503560624336831b2372058435d817b07860d7c17d833900bf017c43481a503560be402280110bae104447e8d1f021d062606e80ef002201142eb841100a6177400b801503560694360818902c219ec89881af0d520f9c6638c0b197231fc29b82df07424ab20c4c5d70bba1b0406e80ef00220114208801f035606940ab817b022216bc1af8e6507aa0bcc0c486770c69062602281a70356069432d92ad17ea224417291e28277011400885d7082206ac0d2813a8223175c2ee86c10022011420880d7003e014c0d581a9035e1aa41f38cc7194e33f465c853706a619044bd83f5130503be00f80530bba005c2eb84e1022206c436080ef03e606bc0c441f382ae007c00b80151caa10da0d8c1ab0bba005c270801f00a6069c2eb831b0d7616bc0c4ce550ad504462ee8017034e00540d585d7022219b418d81610d76456c0b9c3c307b60c52088c01f0bba175c36080ef22b6055c1e9839903e503be2eb85dd0d8206940d582f9002e) (ReplayFast.packedGroup 6 0x7be209804a83d3041c9cd40158d16158c30b80132172005422041e5803640da00ac01508a20fbc76884dc83bb300c0dac5e1180906ce361914a836332cc2f08cb0835f03f407d8bfa835731e42f18c7c828709740a18e2e83531eac3db84b0834f178464f41a580623974811419d8bc22bea0cdc47d15f90056345844f0b0e114c2b1819b002600520cdc56321ca16140ccc5b51fc103a62f980e8832f17845f1418980524c8a0c3c4550a7211320bec07d15ae145a0bdc17b02f905fe016846082fb452c22a8f6d0d8646a20bdc077229639547b691ad083d05de019801882e31fdc939416f88de396c27383f6817700e405d416d80561282046c08d21e5057e21a924082a70d4c03782c31ea238ba0a8c03d0c2a47649058271253612bc32f414b8b5e18ba053c0a707f9051e037880d1db5050e1a68f58827b461c918401180223dd209dc0110af904e60088e84826f0044827413580224eba099c01120e104b60088332824b00449a741158022057a089c0111de504460088edc821f004481640f380223bd2077c0111edd03ae00892a281d3004474f40e78022470206fc011234903760088ee081b7004476f40c980223be2062c011103902fe008815281770044718401980220062058c0110bbd02be0089058815b00dc1a540ab80223a5a053c54509fa0812050c24124e1026e0d18609219502362349206811717cc20e8037081e0d0c2898fa2810b1fa40ee8f9f1ff5017e7dc8f9f1d8d01761828f950ec20b643d581bb03c6071a02cc2ed00a5015e11c92e280a7475486e8fd880931a1c296404785de441a022c0fb1f79010607d923a804710942a8401fa37e016a00bc53b0a6e016a00ac68b08ce13b430b92b91fc1004600a801f0022011c0118049098a132402e84c7002e01042e480450bb6175c02983d70542064c4a286611102015c19a917680a7008c0248011008e1314264805b0ed6017200fc011008e008c02484c5099201742638041003e014c30f80590e36017c15082a72551017e029861f003e005402c871b0022011c0118049098a132402d805d068a131c0208045034e176c0d281a90bae0bec125808b2551016600880470046012426284c900b601741a281a7034a03ca00ac011008e008c02484c50992016c02e8345008a069c00a81a50cfa032a024c0b10091015e020894503fe2204022893d002e008c2e484a9003e1924062847f11be0cd449b85a720bd0126011804700b2011405d4017808e010401185c9008a007c00881a7002a176c0d581a50352175c05f8017098a132402d805d068a08041eb809b054224dc065866103261d0419a864917822fbc1a98bb4802f017c04280470082008c02281a70bb606940d485d7002e24ec8bf804901d6039c02b408ba1320a02024c08521a606a40d2824d008a007c0088015011a3d144d580490192053c0a8897d134a1b8c69b4049a1a6010449d80230b9201140d281a923ca02b4024405f8886011402380230176110c05840578502426413e4017810a011c01185c9003e014c00b8015034a06a430f824d022a1c6c7a2839107a602347098160808f008c836817f0046435401180470c8a173c02b8e87028e0d24190867b06820cec085886927a2008c254890f10fa23fc48088fd03360a741d1837705ce179473a4057808a176c2eb80470cba19841e380230b92069c0d4808b23ca46cc02b8869114204cc2628dc280af005c2eb80450bb6198401185c923ca00540d4865d078e06ac00f81a7212a0dcc0b580530bba088c262843d00ae017a045c8690046011c07480a9008a176c2eb865d0cc219142e785c909520044487887d053a029c58c80db0efe1e1c3ff88430cde187c04584c5081a05f43fd80a11215022e0458dc2814f21f448780230bb606940d48223098a241429180ab0116187c293917e811700540d281a90b49011e011906d034a069c10180410046173c2e48045003e005c0088015035606a40578047030e11e443e8907121e0a0405391df015203240c68901122a05bc9de83a907c246e447c8e8711fe148c1bc88a1120a0c9c262832904460acc54a4047834a069c101804100461724022801f002e004400a804708f2477c3234047815e06940d382030046173c022819d01be03140b783e11d0e011c262822314b21b6c0be4047808a06a40d380c5050205bc0a180230b92007c8ef817107ba029c0298011002a176c0d285d7087a3b4c31f871b0e060454589866b0116089c023888c818b01140088015079a1922057d0d50045010601180450022005412a804121aa032a020c255008a176c2eb8041017e198405740bf804600440d381a50996133c089805b068a2c2a057c04104aa008c2e480450022069c0d280bf098a132402d805d068a08041eb8193015d02fe0228041004602c405dc42309a102c68588022808309540118045017602c42668041015f0cd42104041804602c426284cd04aa016405d81a5034e080c2e785c9008a176c0d48193229a0f543248e87030e010443e8ed30c7e23e40578048816309540588059017606940d382030046173c2e4804507da13241118e8706920f540c983ba8177008c02285db0bae02ea058c255004601142ed85d70162297405dd06d0cc102c62bb8208815f01140d381a9015e22bc483804314fe096c54540418352)) (q (ReplayFast.packedGroup 6 0x36460540ef81f203dc2f7842901de03645fc83e51819036605684f520fa0ccc2aa858101b2119a077c19f01f203dc03f80ef065a0cc2077c0ef066613d483e855508cd0d2e024804b069e015e036802d096e1eac02b85e30696339a1a7c04900960d2601684b700da0d221a5c02d038d0d263d58227038f469c80181c680af00b467c8827248e015c65242e59b8a178c6da42dfa42e05fe7cc817e857306ec97981bc847f37242f18db8835708e42f791c3015a14a40dc412d8a2217cc866868f05be13b4921862f0db60f5487540d98a1a03740968175006e101c85980d8809b08fc026404b85ca06aa024c04b00920ae41a483ff27110d0e1b5807f215a41ec966915c863b01a4036806f157d0a46184830d1efa457c17d82eb05a90876305829080970d0c0258049043a174c148c68f0ace40541b78eeb228e1c1a129c109074d0876024804b02121a3c1489015252e0d2a025c04902121a3c02585f30a22468c86685450ab608741298b7b191e320427682610c5e1c7c18b42538a220c72025c0490686094c64a8c8f19262dec181804b19010d0e64580490d1e17bc05793b8863b17bc10290cd05be15fc276879285bf081486684090afe156c1d9404b8d1e0dac785828b00961d648b983bf25f20d3a10ec21d1e160a2c8e3830f26ee4d6a025c68f06d63c2c03f804b0eb212b4175915b056d094e9e080488497456418e404b8d1e0dac14582530eb10126024898d1962012602480f904960b7c196803d0bee0f2c056804b1fc50b7e02480f9049600f42fb82df180606847f183cb009713d483e84190666012a19ac5d5270501d605680748497012412585d527060cd2125c049015a0cd403ac4f520fa0ccc81285550097164c2c04049875e01242fb868b007a0f2c9c48419068501261d780490096092c03a42378bc62fc20a8c5e317e501d65c3804b8096009c1d7807502a2009c97781ef8bc6297a0a8c0270bee02b42f28a4c80eb17dc16f81a114b1012e03683af00161dbc03a81510095054e2f18dca82a301b4005876f0bee05440a981a10bc62a5c4e093890136078c20991031659054e2f085e31b7d05462f185e51a41012e01e85f705be2704056938903c62a44209804b01aa03745934075875e01d40a8806d00161dbc2fb81ef02a608dc0d085e3156e27049c4809b03c6104c8818b62846f178411b41538bc217dc01e815302a201b4005876f1b1206842f18a8d13824e240f184130096035404d8b20846f178c70e41ef807a3c020a8c5e1007a17dc0a881ef046e054c2f185e51a2507be30781ef046f17942f18d3e83df12dc41a87af03de11d42f285e31a7a01fc7af825521bd07be2f185e51a7105462f185e51a6901d61d782df077201d4090c5e71c3101d61dc861f00da002c3b787510ff212dc01e85f702a6048403a81a103dd01d60a88074824320d423a827d10c2048439083a4824303745a94075807a17dc4e080ad2712078c0fb8aa90826015402580d516a201d411b8e6f003204840de43b980da002c3b7803d0bee06841dd83c707722abc4e0938903c6104c02580dd01aa2d521dcc06d00161dbc01e85f702a600f40f7c3b9151227049c480d503c607ba1e3c03d0bee4b1c11c860f0f5e3fe493843bb8bee0684036800b0ede1d443fc803d1c222a9c0a989c12712360c0f1841300aa05440258e0d01aa09f45a78443046e1e221dcc0dd16390ede34385110be60edc2a2927709ba003c8a484f1251618ba1dbc7510ff214447b1843108d2110c9e183f10b52471420c85c08767409c9c943af9916178c64843ad8472470c93c8ff50c1e0abc86343a38f8e1edc1d143a98bca35221d3d0150697159c1b784b309690c0e1a5826109fa473c18143a58c42193a1d1c3531df905462fb8150874313b424b437f89da0dfa1cec02d1d050cce2e58332810b03f4042439b88a612021c8c45307350e3e16e8456871b17cc1f1435d8d120d721c5c10125910e063168fd886f303fc7864377a2021802148c10505210dd6307859884e71594139437388a64d2a1afc45107e10c8e2f983a6828b136c0a242e185c20c8a1aac39509750d462d1926510490d0e08383428093041c0244335866a320a10ec28b043a0efc820434f8a0a1d621a5c47506964d043d8434b8d5a20c450143498572141c01e85f70d1e04243818343a4d6154c9cc42df85be31e219dc0c516c50cd607c8bf68667041c0bc84f2864b003c192433181f2300a197c03b20910cb62f18c08865311f4671417780f205da193d25708fa337a192d21f24210c86237916b20350c6e663847d19850c560348aee85fb00ec00c418f80f215840c7816285f303ec61942f381f62fe20a1c75f02850b9e37e925d0e090b962f282df8bd6339216dcbd125262dba161cbd70bce2f4a159c3050d56491a152cd7d252630aa151d15d02d50a7e07d8c34853b178c6b6429380fe0dc4822929f21050a4680a85671e2a3bac1b79381096a0cdc17e871509650a365ed847d17bd09f623a8ee884e32efc2f18bc284db178c5e3424d970e092e2f18b8c849317bc0084247a4fa329a117c5e31bd908a66e985e31ba9089e67c85e719dd08962f28ccc844711f466a41a98a2a36a20b8c171035108262f18b3a8407179c5db420185fe39320ffc5e3164d07ce59b85e3166507c634285f30155) (ReplayFast.packedGroup 6 0x17e405841c39db6152406bc4e71d160fc205ec06900de2852049c07f011703fc00c405180a232b4028808b131a496a045c0370032018c0e180ad0bde10741f6844301ae014404580931b6a3c5c13e8bbe812700dc00c8063015a17bc20e83ed08863c5c2f18dc504fa2f0a045c1c3015a174c20e83ed07de161c0288037011602f46b3408b806e070c05685ef0ba610741f6844307de161c04580d7037e014405e8f171ad6024c1408bab256e4a9c1be85fb0bfa27c20e1c0510d61039e01082de81af014401b841d01ae4e241f783ed015a161c2e980bd1a864a44056803701923c5c0fd40d780a20d5c1d44051806e007c02880e7083a0fbc1f6808b015a161c2e985ef017a070c0fe80fd044a004c07f801701ae0b84192850f0a763c740f18c9b19aa168409b87a885c30eac1db422580a2039c0e181fd01fa00dc20e83ed07de161c05685d3017a17bc2ea84e70116006478b8063012614ec64d8225179e37c46fc802d078e08042f0834d06a6203c6fa8dff09aa135c94e84fd0a8a102c76c8706844b01440738037083a0fb41f78587015a174c05e81c303fa3c5c64d801900c603f42f780e506662f2a0fec01f1995070e20e80512712321a073c05118ea014411240e584ba03f41704051809602b42f7841d07de0fb42c3844309ce007c0458051006e039c07e81c300de107c072807902223c5c208832508ce143c890853b08163c74234859503fa411c40590ff0fea0ff41e983690849107e03780fd083e2e2c1998cf4883f01bc07e825d04fa2e3c170c3050f6a1ea20e1c0ad0ba610741f783ed0b0e00dc05e83f481cf012c05685ef003e022c02881bf080a103407382e1015a17bc20e83ef07da110c00f803700f20444208854d0a1e3e8c29d840b1e3a11a40f190470fe21e940e1825d19b50b8617092e304420c1e18389ff04ba2f52170c02d1709039e05685d3083a0fbc1f68587006e02f400f8c9c817b01fc9bd9065083d005e00b80e680a310842118037083a03f41f784e707da110c05682e100de17bc2c3801f271201440fd80790222039420884670a9a143c7d190330a76102c05e8f1d08d207f4405842f21fe356c3fa83d31e8e1096729910b1f0d07ee05685ef083a0fb422183ef27123c9494e8425044206e40de81fb25b203c44364425884a178c5d286511aad10966af86511751014620e938900a10b8620e93891e4a4dec170442386ae27f2210c41d003e4e246a9801f0bc6355220fc4670823173c26480e6881f17cc8094333805a491c199875e870f1edc3e383870709103698d8cd68813178c6fd4407805a49bc8018f9484fb09f401687f7040110163e98c88833b067457c43ff95f2178c57f43a98752340209bc06715e9007e09b801e87fb33a41fbc5e319f50fd665285e3193d0f8e6c885e31b090a7614e8d6685c335142f18d46803f0b8400f43c7805a0f1a00fc01f07910f866fd85e31be10e1e12a838687a335ec2f18d78879f005487243cd9792178c5e643cb9be6178c6fe43c999a6178c666411f823e00740108a2087730b5c86d816480eb15b41f34049809200740108a16809328fc00d8ada803f01d402483c9003e0d2494983b8823f2b9c00d8a46803f00dc2b9841d1f6613b400f938709da1a2c7c480f127320f84156811f1e390f2603a868b020e3f4c2b3901501ba13b49cc84050ad90f1e12d820c86670c14002800113fe0884971409d86a6083203ac0750666012c03a8037013901d603a804b0777026c077407580920d2403a83b8869300741a443b99472006c56a409d883a3ecc2b98f2309da007c26480f1013a4bd20a9c1531b750ede04e92e2876730ac2f18c2e874f2abc1d2c5e3156d0e761a78a250042292a1a7c01b003a2baa1a5c32d066a0d260108a1d0bc6288a19aca450bc62922196c01b003a0cb2199c03701b90cb657485e315c50c5e18292e280930124126426396ea094e2f18b6e84932dd42f38b70843b3fcc101cbe50bc62f62100c7ab0f6e499a0a8c15117c104b61018bb280af2b2c2f38ace8093015c9ab8049025a015c10e804904a6015a024c1b5009204b402b86dd09a629940d5830500da11d4131927d073a1eac3d387f7105e09f441986530ae2152a0d3c1bb266a06f2096c24900af015c0d3812d0096015c0d3868f02120f64029914301de080418b81b5836a33e218bc1ab062e178c6748303193d0c5e67d83031949091e1968c028403183c11c818524f218f415790be835733cc2f18ce2812700dc20e8f2310da00642648093205d069e02580570bde1a3c1ef80ef81de179c2f18ce081df401467640d9834e328202bca6501b2015c2f986870a2201b4024802d009603bc13183b701ee468c2a28833062e1fc438f87a504021b12077c533076e03e4603405781b201b4024802d0096015c65c8cbb196a11d41318f5f106a20dc3be87ad016a415c06981e3036246bc57880d51e32294a02bc04b009206ac02b80f900ea4dec07741b58bc6339a0d5c04900960d240d58075866a01d20d5c0f9036a0cc20cfc2471945036602585ef01b21a1c1ef81b10bde012c06c868707be01b4024802d033e14cc1db80f90369067e0368049005a012c2998331076d0366532804b00920d2c07c80d90bde06fc0d5807501df2fe460683e518150366025804901f203dc2f7842901de)))) (q (q (q (ReplayFast.packedGroup 6 0x13d41f7841320fa131422180590a66040c00f84d3080601ec1ee829b084e0c8c2908531025e165c16c854504fe0c7c2618e3d0fea0c747228a0106a60af41828cc68987007c21a431f803e37342f184c284ff0f2413f83f51c7a1fc43fa8e2d1c8a216c7d38a6507fa0d4c15e831f0dd10f7605f8133080501ee27a83ef20fa14cc00f807b04360a6c1ee8f391f95126e4ff815688c32fac216c5e317b5100e05f804b09ea0164299801f085a100c230831d1702331c1f28cc888c30f24834824c880702fc02584f507de14cc216907d098a100c9bd83f48807007c20183dc885b0a6c05f43dda18641f426283dc88073ce4967846687bb41f48bc85968647007c25790c2817f012c05f82cfa6f603ba0b8c65f0cce131c24f40838106113c81d80ff02e2087c2a79339028109fe018846f07f238cc216426d8646492413283e6825703f465840bf81de04ac1fa8457017e0f22089cb3b0bc62cfa05fc04b017e299407e806f01ae0ff205fc04b01de187c089812b017d069e211910107ba1c62095c17d0971022e03181b30076022a080ccbf0bc6331205fc3f505da06f40dd81e30442040405f81770255053e70185e31c1504ae733824c817f09b417681bb020206fc0d38339068a0b3c095812f069a053c05f84f7007e06fc0d383d5037a06ec04d93b5006208f4110849b04fe3d34066825d08d2100c1f6846119a1126e24d80cd04aa3d3224dc40309364c2a136c2ed0202026c136817705da06f411081bb020206fc0d393b502220ce41a28025059e04ac097834d029e13dc7a6825504ba0334234840307da4c2c221849b1c76373a277c06f09cb00c4100846f0fd61fdc83f422f845e37aa26dcbd70bc62f4206bc54907461fdc40780d6868f37442f18dcc863b36642f18d9c84db13240abc26d178905566ef85e31bad044e0aa82ab02250556089809b07fa055415483f5036601440ab81bf073e26341a9840d07460f1c3b08abb0036289a0abccb1170e0d4c20683c682ab0ff404d81bf02020bb40dd838b0baa02b40d38339068a3b04167815505fa06fc1c585d5015a0bb40dd81a7068a0ce41678ec102ae0d1c0de93b51d660c742268c9f07a202b42a48a5115de2df46528ca701aa1b1c4f4431d85da13241264113837e044c26a82a909b5019618e80651759101e00d840689c7152471e44e19b66178c6d644dd9b0e178c6c944db89b638042f18e0889b703640d880fd06a60f1c10144d59c3a178c70844d1837a06ec15c858d02d10b5603493b2855300ec08842a78bc2179c7028ffd010a385a089c10105da0a9c0de81bb006e3c8c05681130baa163416a42a785da06f40dd81a7054e0d141ed82a9049d133e0df92a70a490d9e1b383ed07e213e4011436788a2113c011889c843f09a430a807f222a087c119836705f504862f08120899b096c016841f0f5a1d940e28f991f3513260de81bb0442078c73344c3803e374200bc13b002d101615a84048903006c2404343820a0d0a1c6d3690719130689b804a8953366c02541b380d612a20c3c1870365103607e840c897f00cc90f435fa0c6012a062c4f106bd028e3a887f91022070a026c0c5213a118c0ba80730146013483a44bd860a392c80444bb9f262044020442188be13e41f842ab89160aaa036c06d084105c62e3848f02e10b3e08082ce81631a1c2f680b0814f11c4084868f014d0fee6f185e31bb10cee19d8c6a84fb0014000827d07f50e6e22983f107da3ad4868839a876f00bc1db44418b62064a211d3530c0e1102210c47108450f3e33a8426874311c401785030842396a0d7c1af195d06662788563079e06641d04439805e1d4440887ed267e1834229841307e2139c26b8545268a10e2219c7ed102210ca17cc2f91b4112e6040879880cb019458d43b18ce61d6c71687f31dd90a3e017847704c20ec414740af8be202ba25bc5f10c2602c2219c3fb1f3e48320bdc5d302f50e1e02f8dfa811b0e1c2a487f7101e0234219405580aa3b4a06bc0d71db512d64078040896711542b282730aae160c8b844b180d61f12257c53f084d12a60378ac48903009c03284808943311424bc5e31881120606a8770887f114c59741b380263db422a81b3087d11fe59985e1166911e607c80fd187d11ce54e85e31535119607c8bfc88c3110c71d41318c1202bc32f81310cc100462f88010886f10dc77b4457a62e335a226cd7d0bc63602225d21d02dd11061b993cb26a510f62818b00886f00e413d91a10926056499344359aea178c6b8442f81f63032214c5cd0b9e13ea212c2410c7d0eae08280f2855f39a41f84195807a17dc0ca82af1ff10c0601383aa827710740568fb326d20c0200bc03701024da420e813b07de005c078850f055a14ec78e43018ba60c021d5c0650755108e405842189ce41a20b8d0f51d02157c2a740a78a5605c43f680a682c7051428e85b702c5107e3f687f91dd9104601c811082df140c0b743b788ee09847b040db8072036a1d5c01b1ee50ea613080d5016a0dfe3bd87790fce1fc4776437d80de3904764902286ef42bc3db90388423019c108801b1cc10c96229860d0d16427c1bf85c907410846033821080bf140c02f42ab81020aaa170c01302fa1e62155cf4107220ddc15583dd236a0dca13ece5924190896010848883fb398c713933a83f7) (ReplayFast.packedGroup 6 0x80423b80d526190d9e02184e5099a2dca1a7c3e518a90d160218c5316ea1334622433180860c8e07c8c090086178c198432185be2f0217eca6505fa0c840318323043e0362191c32105fa095a190c2fd064232942f3832309723282191c07d043e32820d2c44303490c8602182fd04b600a419187510ff21fb464c8ca30642326a191c2fd06460cae1cd80d886470bf406c804304b600a41918ca883871fe440881c30ff21fb41958eed1ade04d46bb432b977204d45d74323994a1d843d581c70ea220440218bf9194e326c09a8c9d062b152402042fd862a0bf218fc20d04ba2d7c2f38b56862b030c033839b0339027601483150036027218ac76104020e8c67b42fd80520bc6021834b05df1d84160c3a307f9039600e801b01c90aa6021801f054f03f407c8c00822f0a24153403b8076007c2f7860909323de496a80a504aa045c65840eb88ea0c02065c06326d2122c01d848d01d60e34065820d06a62d742f08b548197095412e80cb16c2462c18b409d8052010c00e811f15da097404e42a79ad217846b3429380de2c92143c01b15ca17845714281898a119c2e5842684ff019c0ce41e78e0e079c0b2426799d611f423d8be684b7007400d8ad884af0c5464d423795a2021456342318f561f1c13f8b0081cb047c1a780e515c1087e30684532239080e1018fe8842f2b44171825d0979081e00f92a5158d080e777901683ff0f9462341eb94a22bbc16a8c9a809b01bc02641c5846606e4150821683671a0485f85cd263e443a0a5c5c70b56052a0d5c54900de03f41a982c11fae1f1c3e187f70f6621642719273070a1b9c25582570461067e03182fd0299065e0cb806b00ce2aea0cbd27b16f906163b087ab030a080467a9247171506160cf8b7c82ff08ec0dc41759b0a2a3c5dc83831b19055612081b8829b06cc032414181fa135a03dc6110e6a1bac120863c809f1eb43b292668087013c949804b0086013c03d8a6481832a5c2f18a90811707fc5964043859e010c1548043009e022c9d888088117013c0df804300f60144045812d01dd022e20680c10282010c045804f00f60144199814d03d600a49b087ab0bc61d8400d8ace829b28c4564802900360172060c0430282022c027807b00a203042068127029a178c41341279c0e2ab45ef812716a505360ba8155029905d60168029146d055697185e3044227fc5f8414d955a2f7c2038b528283013c060804300f6014403283e3060a050407e844c828305042f18bb71642101c546414197622a242038b1c8087010c080412f8bc632fa096c463048a46bc8848ea125ba081a093c01b02fe4b92081cde70bce3782064c25d250d030602180ef009e103c08040879ffa0552021c04b009e01ec5328043010e013c1f980ff02ee05d40c780c126720de425783ee818301c422d92a0810f012c02180ff022200c4027808706e241149bd903b04aa0304133840d1dce0bbc2a281bb03c60d140e2812f0f56139c40784d719b902fe55285e31545021e22b804f0062010c04380bf010a06d205fc0bf07ea030e0378136817f013c23e83f501270f2427281aa810f044403c80ff0ad2185c597880922f6114423484910186105c98593391dce104c0a0840d069a0da499483f905b23dc2041c06f00ce2ce2026c067167d011e7f88cea8087013c025807b008601340d8804f00860e241f9804b009a3704023808308fa024a041c043009a013c0258dc1071204b4023c0d9099a4aca021c04f0096011c9bd804300f606c2023c043008e013c025807b04e1011e027804b008601ec023808115ae06c2023c04f0096010c03d8047009e012c021831e808f133414e404381fe013c02583f3037e010c81d908326f608cc0438083008e024e1538be7010a2f4a041c0ff0ad2020c1494047837e013c02580ff008640ec9bd90830466021c04980bf008e087c0c280c8817f0fcc0df803e810f411430c868508fa0a4c1428ec50299010e027804b0216010c04383dd017e021411b40878086012c04384b902061334665804b0972133419180850811040e0218c9d009602146534087808603fc02783f3037e03640438569165e03cc227880908a2040c1b3803e8207096c027804b00620fcc25284c90b720a9c16c82f12256040c1a68e48810f0364021804b07e64acc153841f02061eb49234043809e012c23e80430972021c5be83cd09de1182043c3f3009e012c23e804309720a1c0df828102160fd412d819708e21324834841f238e049c3d689f313d63ea499d85ff010d065e02184b90791010e027847d07e60a64021812d825a4acc101819717b5080e12e862304050a66597844f071612944044043837e0a04025803107e6042c14380d9099206cc12d92b320d2107c238837f238e04a409387ad0eca27cc05b80b513da27ac7d4933b1cc61d2414c837b00860caa1dacb6100362aca1b3c3670aba171c2e485c5091e1ccc1da8453277e3f821eec04b05b602145ef438b8d0a17142ae872f1fc10c8e6f580851be10c7e03d81a8857b08dc5ef4185809641a407792f72386086c0c2929d024e0fa4078935481930324025427f860a395c72782be8207386c2f18e0e81930f84042822e817f178c5eb407b8d1a0e2a027c0bf20fa01ec27a83ef098a13d408180c906f2013c19141218242135203dc0bf0096)) (q (ReplayFast.packedGroup 6 0x2e021800b002e008459c8b4d09de021200bc0431896318427780b080172cc40108c3e8013461c3fc87ed027a3bb45da400387ea002c0218003003e005c02840038012011406180248003000c000804e818710fc0218153033902c6042802118be11f462d4085969611f45a34045801600240128117000a000c0428133008a0ccc09a8118808b04cc02180450042046a022cb0108fa0112042c0050006010c058808506662bdc010922f02ee2db2058c04301622c040108c0a816311f40218045004201742778bfe80bb010c603404595fa13bc0894025808a0024005843f004a09fc005804300ba03f407c80b080bb00c4404843f05be1d8402e8201244e17841334025887e010c23282df004a019c23f40258086119459784510886202421f8cc101a22bcc5c0802508f6105c661903304ba034c3bb40458016030c004804301ca03a4018804501ee05dc08dc1270233010c5b340e980862ff2072c00b0186002407c82df01ca04cc5c080310ec20174100811881cb002c07c82df018600240808031230e1d6c3b0805d040620443d987ab0402393c08e8f9501ca472412a820b01d20466146823081d303e43ad877502ee046c193837d08d24dac0698f57088610ac07440d18ec20174100831a80130464004800b0102087c021811702820014000804306a639441e3820d04aa03440a9c02103b903460408afd1576124c8d0803301a2043a08cc0090016045c08c8043028330340108b02823300140218353078e04645b3813580422aea08cc003000a0e8c40787f7008606b40998177023248bc919921b246a27e44fd854909c613640a085e3088a111c27f850109d504660108af515ee06ac2a481190281045e0218bfd00422bca074cf0502810026005804301d203dc07e80f902ee0024058c0f702ee12e41bc8c00801303e400480430162045c23280f90086049e2668bfe822f010c5b4836716d502c605880f90086045c09384cd069e315a093c1ff1891045e07c804304a60d12058c0f901fa010c08b8127099a300462685e10161049e07c80fd180204d4124411781f211e462081350bc2310a081c0670102087c0ce40e981d2020410f80ee81d3030c080803105dd03960f181c120b606e2058c68701be02c43098c4e81a30564068400b8016032e0f78a588153010c1a5409d9fea06e2044c01d00362b8201dc0690279002e021800b003e02240d7800b0076122c02180890092027458b8117175648843d584ce813b00ec02180890092002c04e80a900d6019c56040a9891600a43b082010641027614481b080770224005801f008606bc044829d00860224024800b052600ec16f8270807700a43b08201013a06c420780290ec21eac01d82e4813b007c0a981a901461382044c00b0552022400580290086027412d80a9032e122c3b087ab038e032c074817481970aac06c40a98512036204ec48b0052010c054809d01d2032c0358067040e2ae45668217159d032e04e80e90152122c00f8029008603942458184813b02a4245802905560274035806715a60d4c18f40a9891600a49528289013a019c06540898016007c02182a70112010c12d802904ae1d8405487ab038e329c0f880d88153007c1e884dd01461132044c0890086030c014832d0ec21eac10081c7015207c423e837b0bc6179c70640a98ec21eac0e3820119ce178c1bd40898052030c178400b8016299200acd9700be36aa005c2fd0086002c00a81e5015203f407c8331011102a602182fd001602a400a81e50206036200ac68b064a00540cc829482070694081806b00ce08dc5614103834a00a40818043024e07a41828317010a08844ff8b6c83d3010c1ce82df16ed049e0218b690666311a081c04303ca0694014801d0ec21eac0e3810300521d843d581c7101211a481b812683cb114c75a933f07e24cb427d41a58086079419281a483cb11f414c41a588fa114c75a842307e21c4c27d40a980160bf402181e9054e0bf400580a903d205f406c40a983d205f413f80a903d205f40148043050e0112054c029003a1d843d58201038e02a423d8cf4815311f466180a910122bf423481e5244d002e17e8043001605340d280fd01f20acc61785e305490ace021834505b630f45b58c4b06e2405423e84fd18aa0acc62642db85c613342f182da85c7010c24b41a58016053417e802900860b8c12d87610f56071c0a68c9b194e11f46518435027b11bc0d2813c85c7002c17e802900860b8c191801b15be2ae42668adc86470d140a687610f56071c14642e38016053417e8029003a1d843d58201038e0b8c146c7610402178c16f828c85c70b7c118cbeb08fa2fc2005c2fd00860c8c00542238bc6300a005c3f500860cb40148043001601140cdc06f00ce2b7a022c0430ec21eac10081c7180e11f4605400b80f2030c014800b0ec21e2c3d58201038e0dec1718fe9069a046c02281071fa6159c0b484e7249504760cd82308237088c668404580521d843e3925305c608043d581c70636002c3c58751108e204436e81bf06fa178c236846b0bce0ca420284e9008a12ec08e811b09fe151c9e290790d3d0ca6014876104020ca21bdccf308fa33e21bcc0c501021594268839325d6163c0b443318bce3162124c0f904910bf6532833105f90dc6014804306ce314456f8b6b04ba) (ReplayFast.packedGroup 6 0x11548a58e69094e4032051c03f0086395419e914b0a9a39a42e68ec50b1645c43f784a501720eaa030c03726d2107409d8fb30a1e40cc29d806101e100ee0048081043e00ea03ac0890042286a034c0311531015e1749106804b06340634009804a0f4401f80430012015c01b841d1f66143c2e790330a7614bc061809280af0094034800900ae009402183b300ea0cbc26e818903be03ec00e80a280130094004843480af009402b40d188be062a061c037015a10747d985ef0a1e153425f852f0946102a012c3bb004a0f2203ac105033d019e55085e3153d009603a8067007e010c0128037083a3ecc2878ebb206614bc049c061065e03b2012c0250086091a012c02501f60e9c00e82df065e0542012c0250052032a012c0fb00de00940498a230042028a049c0fb09d2178c0a38021143901d600480750136021a03ac009068e002403380750086128407d81f300420b7c04f815680eb00240338043203a29542508025199101c61978a2e80db337c0928cda80d3026c06c400987760022012c0fb00de00747c98024808b296c2f38a5e807700fc66e4009808a0f4401f8045008600ec0828177089a0ecc0a6803101f60364034802100be00c43a883f30012070c26e4069964601b455f403b808a010c1d98075008a00c402180fb01b2024c590811700d200ec03840938062011403a80d901f603440348021044a04f43ae8e53062a36540928d8e80eb011402bc03f0899011602b809f008a010c049803f008a08bc07d8075167e039c5e6407581f6082401085e305be2f22022c04500ae01d42668043020a05dc13184ef099a01bc018807101ba2b3a03ac075013f00cc8244075807e133426d405780ae010c03a80938186314a03ac07500ae00c407d8093013a04dc92f409d8042034a049c07501f6015c02280310126013459f8df7004204941c34093826e024c34480df19a1024e0188093044a3352049ca1902da2d0203ac057007e08ba02bc04500ae13bc03780310086019c0388c090062011403784ef00ae019c0388043044501c601080fb00be1d74729807119e6049467c4071862a33f434480df19ed019e01f845680af00fc0218af715fe2b5458184e901f600c41a58146808b01140828177256600c402184cd00ae019c03a8be517e62dd4010807080eb00c42f38be916e2008427480fb028d01c607d80e280cf00fc26682c2808b010c04c803f00a2013c018810500ce0114049816900c601e403a84cd0439015e03884cd00ad026615c83952611024e166835b037a40440dd404580ce041401f804300a2013c0df80e92612011416b81650782092a03ac34b17fe3354665848919a501c69c78b3c80cf00fc0218051009e1a2402280e92612019a027cec50ad501161f9834d008a0674018803f0086013c5ff8ccb14ae333c07d8210809f067401f804e80cf1a2408282d702d205941878079032501462a68578809f00c4021834b19ba013c21780fb0a923d6c602404f80ce051c80b822b19e1011627383f105020fba01fc0430d1e013c0748045007e0dac03f834322e64b440e282fa808b0424347836f1fa6159c80a84ad2216046201fc05305d21a3c074804f008604241ec910b09e201440228051007e007c21a801f0d1e03a4027804302120f648858053203a13c40df8075031606e422c859f03c63fd415082ad0b3a447c9bc80cd023601c41a68167178d01d600f868f01d2013c021810907b2442c02982e9044209041b182b70c5601e417f849a80e3007c097405180a200fe084868f07b213c401f856501020aec10283ed1da210ea022d29d0b3a01d408d403f87ea0114038803e80eb0d8c04240718d1e03a4027804302120f64885807100ea013c026809280eb1a3c074804f008604241ec910b00e2014c17484f100ea167422c818b044209041b182b70c5601e417f89ff01ba147c21640758d1e03a4027804302120f64885807100a60ba4276801f0236058c1a6836300c601e412081b903c607f41e684e5085901c6347810907b2014c8a182e909da13c4074801f01ca0f7c17d92d106c605942ad83e7253a116404e403f8d1e011400f81bf00e200fc04f40718266026201fc0450d1e04241ec84ed09e2014c074804f003e06fc0388075003e147401f40758b923ce481e403f87ae1d6400f82050b3a44c40ad811500ea00fa022c05305d21a3c08483d901d2011417d80ef04824b740c580a108b2174c070859e82370424347801f028a12b408cc0790771045e010801b149101d6243807481d30bac8cd40e5847a4b9a070c14b1a3503762f18ac881a7007450c40d18bc62c72061c5e3189902761f690d12621021617d824125e901d61379097019901c6127809c809f042434781bf00e60f642ab805309da0bac1748071009e4b441b1816b0ab6008c03a407180e20212058c07306d64b34882828b25f207141df82fa814f04b404d404582121a3c1878044813f18740fd4099a566029c10e4085803e00fc06e407180a60ba4175868f02120f64276855700e20bec11d80e103721f7c150856f0b3a4de42d980cc80e3014c1eb8ff503724b44038868f02120f6427682b706c6021404c809f070215bc8dd80cc810b4b4408483630ab63b9a028c01f010d013e17d823b25e901161b182d6804b051c3fc84e71faa138a00bc29f1b59))) (q (q (ReplayFast.packedGroup 6 0x6440b24083809627040fa81f7271243e48e28419007a17dc05082410bb2183c313828308be057c7c740778436053203ac1f70c161464120845c80833a341208041037101ce02585f103420e6c0578e8d03aa010413c81e102620c4c10a83c30cea1a4440d84f50f7a1ee201dd32f03f200d4781905d05da00ea038c1b7077a14648fb406d8aca0204083829b1e8212cc1bc4043a65e010c0aa4069a712106c20c804b138207dc2fb842100820f9c39b82790f26206a032c073214501860dd81bd0486146202dc6030095015696092bf264247aa028c4150901008622980208077483c128803b1e610136245839a808707d412085190e2a4302020c51904823e0a01fc40d035d00c60058030806f01bc07e80d6806317c41d74029805e433a011c5e31915008627683ea80170004025400999d20d4c64f4007820e159415d84de80030b3c0004005a35e091423180552139000e07c80fd189500060018001008603bc06791af067e0bdc1cb82450136118c75240038002000c5328001837e002434680ef0c1600041b68061047244441ba82191f5a06e41df8339054209a41424001801203bc305868d007e010c000845305c2030c0288ec50e260b7412083728003002434680ef015600fc02181bf0016000494e800701de00040118008800300040df80ef00160024305803f00863bac78a81d70e26030c31c81b91dd608541254001837e03bc053800100160024346803f008604e4018844d076603ec05680090d1a03bc3058043037e0414775836f00b6014417f80650ea242d440881e3037208f4120838f0e6a151437f84d70c723c12000c00b00121a3407780ab007e010c0df8001253a0014003c1a300410016004802301dd0006082800b0002010c0df80ef014e002402d839e8003001c0008043009900060df80ef014e0014003800b0002010c07780091f224c24346860b037e3bac1b781e7006e016c17f85450ec21d4492f87ab10223ea45b9804117d5000600481bf01de029c7c88005000e002c00088110051017604e833500362b7a014c043037e03bc053930900121a34055860b06de079c2b0854509ae139c1f783f10bf2106c79b4005820a06fc0218009001603bc053805b0d1a001c09c91971dd60bfc002802900ba03ec250405d85be055a02dc079014500a60df80430012002c07780a71f224c2401b868d000e04e48cb8eeb05fe00140288029009b03ec123402985be00a201bc063014500a60048eeb05fe001c005868d01de42d402f81e30372090415b8079051a2fc2002c39d0692034c00284330f5a0cd47b4801b15c5001e00580090d1a03bc055803f008606fc02681a3000e4a74010c5f91e463ecc20e80370a9a4cc429d805b1f46024a003c10501de01340d180091f221a34028803f0106002c010800700120dbc34680ef0c16010c0d1930903ce151477582ff007e02ac0df85f9045e0cbc18380c9044207240dc87ab042a42043fb8fd1084900860048eeb05fe010c01f80ef0346008434680ab05be06fc2fc802900e1013600480ef009a008e08280570d1a04e43058f91010a0d9439a82dd1f5a1bfc1df8ec5253a05dc2b0849f0046201c331404d820a00fc07780090d1a04e4026822880a30ba48ac82d2809b00fc005822f037e03bc0538009007e010c26680a300f22e12005c00901de07c40058435020a0024077809f06ba0ba412081b903c6010c01f812503460144005844d03e23bac17f82f3233207ac3d5400b801203bc02881f10016465c02e810500990176077800903e2010c07d8bfd01f603bc092804300ba13bc03b404d81de002404f835d05d209040dc81e30d1a01440058125034607c4055804300d23bac1b782ff0d6e466485a917d0f5601340cd8545096901a60778125034602a2028c057253a014403482eb01720b1c16580850e6245f40b986be80d306f403a824080a3015c7c8809f0109002e0778125034600fc041800903e21a8436e800b00d2014407b925f00d90146077800903e204940d18f91013e0d7417482fb04824b747508443007e01a40418cdb1996014410040ad803a4e7a030c2eb046a0d62018c03100c1028e7c88eeb1e2a0dbc15182e92625027e1b2830f1f5901de07d8bfe805300a485a814303da380a03ac68d06ca0c3c16840518fee32f480d8cda8043022403a8a428013002401080510c1e08e497b8057037a0bac863808503660d8413a821880a3008400481bf075900ee2e7814880430024010803b259a186c1a1906b208208cc1e282fb251e3ffc14b403b80120084004803f008601440278077037a0bac01d4077801208d401f804300a2013c01dd30906d6041403f8168804341942ec80b08013002401d802d004101860148a868077041401d8009021e12e4010c02101b100ee004802109160caa010c009004200fc021817b014602b403b4021801200fc02180c700c2010c06380210012027c25c81dc805b114c21183f10e9e062a010c009007600fc0818021006200b40ab817d010d008607d80df01ba008416f925f08c1037601f80dc81bf03ec01f8e6d01ba008416f875102ae10cc15e4021804212e40ce40dd82fa03ba063c009018e0aac07740d39482006c56e40c7801200fc02181e501dd00060218001023d030e15783ec817344bc8c6407780ee39549b4840102f6) (ReplayFast.packedGroup 6 0x17140c04003809600540018fd309da40542b3810725261a2c00f937b0086182c008913901b6068c17387151f02079c2c78369047a18e403082fb0a320a0c1f6833706be0764213800d0b924c02001c003002b000464880010045000e0219139005602bc00e8003007a4e2403489c1083609947be8e6903ee028c7a3858900f61c02001c01d005617c40d08003008213dc03a8e91079e0fb2001c101008644e4015801d08520054002860b087e153424f8e9500c20d5403b824d09ce17c4057937b00060bfc00b81a123ca00940ea916303c605942a2834b007e00bc3a891b70fda1fe47768067013a10546f54025801a003c98086fb013d005e3058e950be2076c33381e10a321bdc0429160802b17c40d08039045a09ec3018f8f08c6446c01240038a9a10a402a85f1034244e4305824d00ee0014260849f005e3a5403082d9017246541aa800308e20054024806706fe107c045823f053a00a406a801713c202d44f289df13ce02cc12f810d0d920d4200ac2a7005e009c0334003805e00540338003004f0afc7ca87c9011210cc1ce40159b420be40248014803b0fc422f845907de00ac2f881a100fa07dc0fa8f47003a109c05183e704b21ccc3198700803b00ac03e81f503ee3d1c2f881a107e211643c08ba303c602bc89c937b087e010c30585c7204a021403d801d04f600947c7401da04a0fbc20983f108861e042f881a12272182c126814d0f7a197440d863304f21c040208545007e027421887f9003a41a4239401d804e12043a8801d01120e749ae8adc813b00fc0568a5680f717c403d87350cae3e3a042c5f1001a003c01c81cd02e21bd404e407d87e211643c083ef0be20684057937b087e3d240ea89c121f606e473d800d001e109c74885c70f7a01040c990350dee0a8a015c43f00560f2203ac04106d20212015c0cd227210fc05e937b034605341268043015617540d0807d083e031c06680bd049a02ac89c847106fe41a49bd81a3087e053402185d5034201f401583f307da01d420985370306109c05b80b30b92095406a8f5503b6078c0618afe818f11c401584431cbe033c20a801b0ea21034063407580ea003c00680cd07e602ac2ea81a10c160fb429b84270852132c020863b06d21bc40b540cf88e200ac72f8e35082a10f40678afc80eb033489c937b034610fc05e814d049a010c05585d5034201f401581d503ee07d47a380d3088642fc03a83d300f2035c98482f702ca06f42a28221007e3cd408984711c6a3d8c21e808881af02ac0ea81f501a642fc03a81f71e8e078c0669139017a0934021843f0baa068403e81a3010a0fbc83484130161021622c93390ac2021439b81290e0218e40de40d3815607540f180cd22724dec0d1843f017a053412680430baa068403e83f107da139c20980b1018611c406487e509022c0413e8b48817b03341f980ab0baa06840d18039045a04440ea80bd07e210a430140bd807242fc88d802500e901f60d1937b00ce093401c8111007e295c05e8a61017e01f42258ab080fb178c52c406781a6019c05f807d0181034e0698ab4819b033405585d50342032a069c5e31559033605585d50342068c0218101007a4e244e08413083243e40f181f501ea01d4012824d018603242408afe8193103465b40c38186120420685e3018f04ac6d640c38bc62be2058c1a9081a02b6240811280f30f4c1e0932a804b01e413b8024815702b41e983d507ae0da40558eb7019202c49bd81a3087e05343058e9b049a010c89c80c305ca0fec0a780fd005e107c1d083b50ea1030e05683d307aa0f5c1b480ab1d6e0324058937b034610fc0a6860b1d36093489c8043018e178c0618d7103e60c7454d80cd1ba5030e06980bf01862ab2069c0cf018636140548b52819f35f40548b42818f02b41e983d507ae0da40558eb7019202c43058e9b049a068c9bd8043019e031c5a480bf01523602067c1f3086a0c746ea8a9d019b03f405040c98c16068c89c80431e0612a494e82f7024604fc05181e6818f02ac75b824d016210fc9bd81a3029a010c89c8cf9018700bc0b780fd14c902c621f83c88157010c89c860b015a0da41eb83d507a602ac74d81a326f610fc07b80ff05ee4c240588f03037a06ec0f3844308b2446c11081cf0a8a15840ac849d019a09341e480cd029a10c43fc83f50ca20fec08f8028815b02ac3058e9b034644e49bd843f0086010403082d9270a43fc1ed81f7066e442498480c7019e032407b800f02ba076437e82550e861714061844307920fd41a6806f042602b43db831d26a20b92067c7130c72030a064c60b0156032431283ec819301040d180ab0c16010c030938521fe0f6c98483411d3644e422c80c90dfa1d0c2e3818f0a1e12a421340c9888644e402080ab008601849c290ff2212068c1ed9309018e0d34110937b087e15141e48e6b07e9031e30580b103ce18e48f94043820a1a34055800b0be21d4c021804a818b090428c81b88017002c1d740b181860fc42bf8fc4815b0d342c782211fad02a6015806f08de0ea2053c0011e49028e762919e800f001c13940a184c203aa03ec02f26ba140c7cb40218c1a114c062807d0a724d7c1c883e7034e008204fc1690882058204ed14d02d501c6175868905ea01c416b4093a65e0c3489a82fa80ef00140318076810b)) (q (ReplayFast.packedGroup 6 0x83c0a7803f0eca01ba001c069009600340778005049a0d2c00781010006005400e806d2611003e003845700f600bc035824701f610e41d883c8801b03bc025803314ca012c007803d0202003410f8069049a000c00b400f8096003c034824d004a000c0088101002f0f2403d8007081a01ac85782c08023000c0258025001e01a41268033000a002c83b938903c6104c01380cb00f6001c9c484130096002c83b81e3081a01a41268033000a010c058803701862d22007c007009601a41268033000a002c04580c1004a000c0d4800f20ee4e2402181e30826007a007c07b009600cc002808b00d20934080807301520b92005c0690022012c00592ef138207d40fb8017061a0124029800f05f6005404c80230039005e005801b000e0064025800b081a09344e081e32712104c97782ff00420f4c1898017000601ec003804b081a00544e081e32712104c977802d0d2204e400e9309004e12c4130814f00761682013c0070216103401e80270902030c19d4027800e02fc1d280588043001c00c804b001600f4206824d138207dc18c80211f82013413680828043012c4e081e32712104c9778017802e011200ec007009600e4010808102ca013c2d585ad21ed00665bf800b00aa32b403d8007003a012c0058019003627049c481e30826022c050801f8186032200ec04b00164bbc060401b809600f403240198016012c01e80650116006c00c800b00aa012c01c80631382078c9c4841325de00746de8a951b4e1124047401d8022002c01e804b138207d42fb8ea703964e2420c841b00424bbc53886c3092a007c04c801502c9006e003804b001627040fb81f5007a17dc001808b0036015c7fc869104da0c4c02640198096002c4e081cb03ea4e2420c841b007a17dc11080190006062c22f83e7003a04c400d8b2a803b42fc31880a50c51006e003800b009627040e581e32712104c97785f7026236c454a803f0901006603d80070096002c4e081cb03ea078c9c484190836104c01e92ef0bee3a9c045822b152636bc6de848114e203ec24a801f186d004e02580470025002e025800b061a014c077400b80162992007c01100963a34176830d00660124007400b80c20ad408082ff0096002c00e82d9066e0bdc02890fb03a6074400c801b057e018c12687c7269242bc077800508a6017200ec00b009606ec0de8f0321ba074c00d918f004e0fbc26284270b96171c00e4027800e463c214854d0b0e00760e88019012e3d5400e802508cd007600380030055006e00383f10852016a005c0610202012c746804105b206ec78181d10032002c03d8101056a018402082d9009606f411082ff0376074400c8063109e0d4c013801d1e06093401780670036017c1134067800e012c0de801d0376074400c822103c63c0c040800300ce0f2c03883a116c9009e02581bd003a06ec0e880190022001c02581bd044206ec0fa81e31e063a34013800b20560934040800300ce01c45a6401d8022012c7818e8d06260c2c00e4041800e0bfc02582bf0f92093401780ef00820c4c22b806f886606d2030c0070819016654f803b155d015e09c819480a3004c87e82f71e05004e997803503f2004c02880288013002403d403385da00ca02ac03d0049014e997806105d6031201dc07b00de03f4046403380660182010c9c103ee07d401e85f723da01d48b19328802b00f42fb80150042064a009c01300750146907809120b90126997928d05d60122019c30d06c637a2009c04b00ae00cc0fc804721fa483c009809303b1013612081f101a1011e02582ed1e05010e83b81e3205209541809205090100fe07e8cb4803f0f9c99c817900a10076020800f8572009a005c1bd012a009a003c01d009a001c347805500160c34184804b008603a40e88059003e0b140bf800e803f014c025400b800e1a3c8ea803f00960ba403b804b0be214648fd82fa800f002c00f808700fa001a004c28f24320b22003c01d0016001c02a80090361001e03c804700f6002c1138121043a0edc03f84fd000e4aca03fc00b06ee0c0c1a981b080f301a400ec00b0039011e023800b8016012c026868f00f201de1b1807680f3013434780e9265e031202ac31123ae0154025404d80122992016c04d0059012628c817e800b0124002406d873243ba009c26b04ee0bea004c00900da0f22004c00b00f6012c037801300f201f400480ef07fa032c04d83a305aa0ffa004c079002207e480c835307ee002203ec00301dd01ee00883f480f3004c03683c901f2091c005841109060932036c2b5009600440364077861a412a008c0110096445c0774075a3e24372038cf351d92120200dc19d00360112008c07f0031003e007801080d3003c75b4065801e019202ac00f00e101460078fc68093003c05d4043801e0a4201fc00f0a1500e60078e8e8057003c7834029801e3daa013c00f1d11009600780f28047003c7c84019801e0062010c3d500f1005e240819c801f003c07740158b7616dc87b4013803e0402007c04b020e004c10d8003020a0ff453283f5001e0f2401b8456801f012c7c680150c26061c245800f01ee004c000821f191a330457d84b7086e0ac467081d51712005c52d401d814e012a00ac01501dd005e0f18050802b0b84242801305c200843cc4011801a00e4151809f0326) (ReplayFast.packedGroup 1 0x4b00020ebc03d80070016012c034800306ae00a40d0803503f24174009810100c600c42fa824d03b2088401782550012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30544 : (runProg 6 (evenMask 217) (s30544,get4 s30544 0) p30544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 10] [15] 0 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [63] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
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
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h11 h50 h66 h75 h77 h98 h116 h122
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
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
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s30544 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3682,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1037 u116 116),(R (R (R Z6272 u11 11) u75 75) u116 116),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1797,(R (R Z7181 u11 11) u75 75),Z1797,Z1797⟩,⟨Z2645,(R Z7818 u116 116),Z2645,Z2645⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),Z3994,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1197,(R Z6815 u122 122),Z1197,Z1197⟩,⟨Z2007,(R (R Z7320 u11 11) u75 75),Z2007,Z2007⟩,(R Z2891 u116 116)⟩,⟨⟨(R u65 Z440 65),Z4270,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,(R (R Z6930 u11 11) u75 75),Z1362,Z1362⟩,⟨Z2200,Z7490,Z2200,Z2200⟩,Z3154⟩,⟨⟨Z723,Z4526,Z723,Z723⟩,⟨(R u32 Z1531 32),(R (R Z7059 u11 11) u75 75),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2376 112),(R Z7670 u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,Z6727,Z1095,Z1095⟩,⟨Z1853,(R Z7221 u116 116),Z1853,Z1853⟩,(R u50 Z2746 50)⟩,⟨⟨(R Z294 u66 66),Z4058,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1232 96),(R Z6860 u122 122),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2026,(R (R Z7338 u11 11) u75 75),Z2026,Z2026⟩,Z2999⟩,⟨⟨Z491,Z4334,Z491,Z491⟩,⟨Z1413,(R Z6979 u122 122),Z1413,Z1413⟩,⟨Z2242,(R Z7519 u122 122),Z2242,Z2242⟩,Z3222⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4594,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1572,Z7098,Z1572,Z1572⟩,⟨(R u48 Z2407 48),Z7705,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3465⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨Z1138,Z6755,Z1138,Z1138⟩,⟨(R Z1923 u97 97),(R Z7259 u116 116),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R Z2785 u114 114)⟩,⟨⟨Z343,Z4134,Z343,Z343⟩,⟨(R (R Z1279 u17 17) u57 57),Z6890,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u112 Z2064 112),(R (R Z7365 u11 11) u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3049⟩,⟨⟨Z607,Z4398,Z607,Z607⟩,⟨(R u96 Z1451 96),Z7014,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2287 112),Z7566,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3261⟩,⟨⟨Z941,Z4670,Z941,Z941⟩,⟨(R u96 Z1604 96),Z7124,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2457 48),Z7725,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3555⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3875,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1164,(R (R Z6777 u11 11) u75 75),Z1164,Z1164⟩,⟨(R u98 Z1968 98),Z7277,(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z2836⟩,⟨⟨Z382,Z4202,Z382,Z382⟩,⟨Z1316,Z6910,Z1316,Z1316⟩,⟨(R Z2133 u97 97),(R (R (R Z7383 u11 11) u75 75) u116 116),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3109⟩,⟨⟨(R u77 Z665 77),Z4462,(R u77 Z665 77),(R u77 Z665 77)⟩,⟨Z1503,Z7032,Z1503,Z1503⟩,⟨(R u77 Z2337 77),Z7628,(R u77 Z2337 77),(R u77 Z2337 77)⟩,Z3326⟩,⟨⟨Z988,Z4760,Z988,Z988⟩,⟨(R u96 Z1652 96),(R Z7162 u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u50 (R u49 Z2523 49) 50),Z7789,(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3699,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1041 u116 116),Z6519,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1812 u97 97),(R (R (R Z7185 u11 11) u75 75) u122 122),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2708 113),(R Z7824 u122 122),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z262,Z4010,Z262,Z262⟩,⟨Z1201,(R Z6823 u116 116),Z1201,Z1201⟩,⟨Z2014,(R (R Z7325 u11 11) u75 75),Z2014,Z2014⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z452 65),Z4286,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,Z6950,Z1388,Z1388⟩,⟨Z2218,Z7501,Z2218,Z2218⟩,Z3163⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z4542,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R u32 Z1535 32),(R (R Z7063 u11 11) u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2386 112),(R Z7679 u122 122),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1102,Z6734,Z1102,Z1102⟩,⟨Z1871,Z7227,Z1871,Z1871⟩,Z2750⟩,⟨⟨Z300,Z4074,Z300,Z300⟩,⟨(R u96 Z1241 96),(R Z6870 u116 116),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2030,(R (R Z7342 u11 11) u75 75),Z2030,Z2030⟩,Z3018⟩,⟨⟨Z504,Z4350,Z504,Z504⟩,⟨(R u32 Z1420 32),Z6987,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2259 48),Z7541,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3235⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4610,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u32 Z1576 32),(R Z7104 u122 122),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2411 48),(R Z7709 u122 122),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3503⟩⟩,⟨⟨⟨Z161,Z3854,Z161,Z161⟩,⟨Z1142,(R Z6761 u122 122),Z1142,Z1142⟩,⟨Z1934,Z7264,Z1934,Z1934⟩,Z2796⟩,⟨⟨Z348,Z4150,Z348,Z348⟩,⟨Z1284,(R Z6895 u116 116),Z1284,Z1284⟩,⟨(R u112 Z2071 112),(R (R Z7369 u11 11) u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3061⟩,⟨⟨(R Z614 u75 75),Z4414,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1458 96),(R Z7019 u122 122),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2312,(R Z7582 u116 116),Z2312,Z2312⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4686,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u96 Z1608 96),(R Z7146 u116 116),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2474 112),(R Z7730 u122 122),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3879,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1178,Z6797,Z1178,Z1178⟩,⟨Z1977,(R Z7290 u122 122),Z1977,Z1977⟩,Z2840⟩,⟨⟨Z389,Z4218,Z389,Z389⟩,⟨Z1335,(R Z6914 u122 122),Z1335,Z1335⟩,⟨Z2146,(R (R (R Z7387 u11 11) u75 75) u116 116),Z2146,Z2146⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨(R u77 Z669 77),Z4478,(R u77 Z669 77),(R u77 Z669 77)⟩,⟨(R u77 Z1508 77),Z7044,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u77 Z2341 77),Z7638,(R u77 Z2341 77),(R u77 Z2341 77)⟩,Z3335⟩,⟨⟨Z992,Z4895,Z992,Z992⟩,⟨(R u98 Z1749 98),Z7166,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7795 u122 122),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3706,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1067 u17 17) u53 53),Z6717,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R Z1817 u97 97),Z7203,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2718 113),(R Z7836 u116 116),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z276,Z4026,Z276,Z276⟩,⟨(R u32 Z1210 32),(R Z6833 u116 116),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2018,(R (R (R Z7329 u11 11) u75 75) u122 122),Z2018,Z2018⟩,(R Z2942 u122 122)⟩,⟨⟨Z472,Z4302,Z472,Z472⟩,⟨Z1401,Z6957,Z1401,Z1401⟩,⟨Z2229,Z7508,Z2229,Z2229⟩,Z3184⟩,⟨⟨(R u77 Z766 77),Z4558,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u96 Z1549 96),Z7082,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2390 112),(R Z7685 u122 122),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3822,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1121,(R Z6742 u116 116),Z1121,Z1121⟩,⟨(R (R Z1896 u33 33) u53 53),Z7239,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z2763⟩,⟨⟨Z320,Z4094,Z320,Z320⟩,⟨(R u96 Z1247 96),(R Z6878 u122 122),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2039 48),(R (R (R Z7347 u11 11) u75 75) u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3032⟩,⟨⟨(R Z510 u66 66),Z4366,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1430 32),Z7002,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2273 112),(R Z7555 u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3250⟩,⟨⟨(R u50 Z896 50),Z4630,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u32 Z1580 32),(R Z7112 u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2431 112),Z7714,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3519⟩⟩,⟨⟨⟨Z177,Z3861,Z177,Z177⟩,⟨Z1146,(R (R Z6767 u11 11) u75 75),Z1146,Z1146⟩,⟨(R u98 Z1955 98),Z7268,(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R (R Z2810 u51 51) u53 53)⟩,⟨⟨Z352,Z4166,Z352,Z352⟩,⟨Z1302,Z6899,Z1302,Z1302⟩,⟨Z2079,(R (R Z7373 u11 11) u75 75),Z2079,Z2079⟩,Z3088⟩,⟨⟨(R u77 Z648 77),Z4430,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1477,(R Z7023 u116 116),Z1477,Z1477⟩,⟨Z2327,Z7608,Z2327,Z2327⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z970,Z4702,Z970,Z970⟩,⟨(R u32 Z1642 32),(R Z7152 u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2487 112),(R Z7773 u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3884,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1187,(R Z6803 u122 122),Z1187,Z1187⟩,⟨Z1990,(R (R Z7309 u11 11) u75 75),Z1990,Z1990⟩,Z2865⟩,⟨⟨Z403,Z4238,Z403,Z403⟩,⟨Z1350,(R (R Z6921 u11 11) u75 75),Z1350,Z1350⟩,⟨(R u98 Z2167 98),(R (R Z7391 u11 11) u75 75),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3137⟩,⟨⟨(R Z695 u13 13),Z4494,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u77 Z1512 77),Z7048,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u48 Z2350 48),(R Z7654 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3352⟩,⟨⟨Z1014,Z5548,Z1014,Z1014⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R Z7170 u122 122),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2614 113),(R Z7806 u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3735,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1090,Z6723,Z1090,Z1090⟩,⟨(R u98 Z1845 98),Z7210,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2725 113),(R (R Z7841 u116 116) u122 122),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z287,Z4042,Z287,Z287⟩,⟨(R u32 Z1218 32),Z6849,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2022,(R (R Z7334 u11 11) u75 75),Z2022,Z2022⟩,Z2962⟩,⟨⟨Z479,Z4318,Z479,Z479⟩,⟨(R Z1409 u75 75),Z6973,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R Z2238 u75 75),Z7513,(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R Z3207 u122 122)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4578,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1559 96),Z7090,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2403 48),(R Z7699 u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3826,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1128,(R (R Z6748 u11 11) u75 75),Z1128,Z1128⟩,⟨(R Z1918 u97 97),(R Z7245 u122 122),(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z2780⟩,⟨⟨Z333,Z4114,Z333,Z333⟩,⟨Z1260,Z6884,Z1260,Z1260⟩,⟨(R u48 Z2048 48),(R (R Z7351 u11 11) u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3044⟩,⟨⟨(R Z590 u11 11),Z4382,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1444 96),Z7009,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2280 112),(R Z7561 u122 122),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3254⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4646,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u96 Z1600 96),Z7116,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2435 112),(R Z7721 u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3525⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3869,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1159,(R (R (R Z6773 u11 11) u75 75) u116 116),Z1159,Z1159⟩,⟨(R u98 Z1962 98),Z7273,(R u98 Z1962 98),(R u98 Z1962 98)⟩,Z2823⟩,⟨⟨Z377,Z4182,Z377,Z377⟩,⟨Z1307,Z6905,Z1307,Z1307⟩,⟨(R (R Z2109 u33 33) u57 57),(R (R Z7378 u11 11) u75 75),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,(R Z3103 u116 116)⟩,⟨⟨(R u77 Z657 77),Z4446,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨Z1497,(R Z7028 u122 122),Z1497,Z1497⟩,⟨Z2333,(R Z7621 u116 116),Z2333,Z2333⟩,Z3320⟩,⟨⟨Z983,Z4718,Z983,Z983⟩,⟨(R u96 Z1646 96),(R Z7158 u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2515 113),(R Z7783 u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3978,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨Z1192,Z6809,Z1192,Z1192⟩,⟨Z2001,(R (R (R Z7314 u11 11) u75 75) u116 116),Z2001,Z2001⟩,Z2876⟩,⟨⟨(R u1 Z414 1),Z4254,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1357 u122 122),(R (R (R Z6926 u11 11) u75 75) u116 116),(R Z1357 u122 122),(R Z1357 u122 122)⟩,⟨(R u98 Z2180 98),(R (R (R Z7395 u11 11) u75 75) u122 122),(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z3147⟩,⟨⟨(R u77 Z704 77),Z4510,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u32 Z1521 32),(R (R Z7054 u11 11) u75 75),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2362 48),(R Z7661 u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3384⟩,⟨⟨Z1018,(R (R Z6169 u11 11) u75 75),Z1018,Z1018⟩,⟨(R (R Z1788 u33 33) u51 51),(R (R Z7176 u11 11) u75 75),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R Z2626 u116 116),Z7813,(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3684,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1038 u116 116),(R (R (R Z6282 u11 11) u75 75) u122 122),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1798,(R (R (R Z7182 u11 11) u75 75) u116 116),Z1798,Z1798⟩,⟨Z2646,(R Z7819 u116 116),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z239 65),Z3998,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1198,Z6816,Z1198,Z1198⟩,⟨Z2009,(R (R Z7321 u11 11) u75 75),Z2009,Z2009⟩,(R Z2892 u116 116)⟩,⟨⟨(R u65 Z441 65),Z4274,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1371,(R (R Z6931 u11 11) u75 75),Z1371,Z1371⟩,⟨Z2203,(R Z7495 u116 116),Z2203,Z2203⟩,Z3155⟩,⟨⟨Z724,Z4530,Z724,Z724⟩,⟨(R u32 Z1532 32),(R (R Z7060 u11 11) u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2377 112),(R Z7673 u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1096,(R Z6728 u122 122),Z1096,Z1096⟩,⟨(R u98 Z1857 98),(R Z7224 u122 122),(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u50 Z2747 50)⟩,⟨⟨(R Z295 u66 66),Z4062,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1235 96),(R Z6863 u116 116),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2027,(R (R Z7339 u11 11) u75 75),Z2027,Z2027⟩,Z3005⟩,⟨⟨Z497,Z4338,Z497,Z497⟩,⟨(R u32 Z1414 32),Z6981,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2248 48),Z7531,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3232⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4598,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1573 32),Z7099,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2408 48),(R Z7706 u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3467⟩⟩,⟨⟨⟨Z158,Z3831,Z158,Z158⟩,⟨Z1139,Z6757,Z1139,Z1139⟩,⟨Z1924,Z7260,Z1924,Z1924⟩,(R Z2786 u114 114)⟩,⟨⟨Z344,Z4138,Z344,Z344⟩,⟨(R (R Z1280 u17 17) u57 57),Z6892,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u112 Z2065 112),(R (R Z7366 u11 11) u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3050⟩,⟨⟨Z611,Z4402,Z611,Z611⟩,⟨(R u96 Z1452 96),(R Z7016 u116 116),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2292,Z7567,Z2292,Z2292⟩,Z3262⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4674,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1605 96),(R Z7125 u122 122),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2471 48),Z7726,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3557⟩⟩,⟨⟨⟨Z194,Z3876,Z194,Z194⟩,⟨Z1167,Z6793,Z1167,Z1167⟩,⟨(R u98 Z1969 98),(R (R Z7280 u116 116) u122 122),(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z2837⟩,⟨⟨Z383,Z4206,Z383,Z383⟩,⟨Z1317,(R Z6911 u116 116),Z1317,Z1317⟩,⟨(R Z2134 u97 97),(R (R (R Z7384 u11 11) u75 75) u116 116),(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3115⟩,⟨⟨(R u77 Z666 77),Z4466,(R u77 Z666 77),(R u77 Z666 77)⟩,⟨(R u77 Z1504 77),(R Z7035 u122 122),(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨Z2338,(R Z7630 u122 122),Z2338,Z2338⟩,Z3327⟩,⟨⟨Z989,Z4768,Z989,Z989⟩,⟨(R u96 Z1653 96),Z7163,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u50 (R u49 Z2524 49) 50),(R Z7791 u122 122),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3701,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1044,Z6593,Z1044,Z1044⟩,⟨(R Z1813 u97 97),(R (R Z7186 u11 11) u75 75),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2712 113),(R Z7827 u122 122),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z263,Z4014,Z263,Z263⟩,⟨(R u32 Z1203 32),Z6825,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2015,(R (R (R Z7326 u11 11) u75 75) u116 116),Z2015,Z2015⟩,(R u113 Z2936 113)⟩,⟨⟨Z459,Z4290,Z459,Z459⟩,⟨Z1395,(R Z6953 u116 116),Z1395,Z1395⟩,⟨Z2223,Z7503,Z2223,Z2223⟩,Z3180⟩,⟨⟨(R Z749 u11 11),Z4546,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1546 96),(R (R Z7064 u11 11) u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2387 112),Z7681,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1105,Z6735,Z1105,Z1105⟩,⟨Z1873,(R Z7232 u116 116),Z1873,Z1873⟩,(R u50 Z2753 50)⟩,⟨⟨Z308,Z4078,Z308,Z308⟩,⟨(R u96 Z1242 96),(R (R Z6871 u116 116) u122 122),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2032 48),(R (R Z7344 u11 11) u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨(R Z506 u66 66),Z4354,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1424 32),Z6988,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2260 48),(R Z7543 u122 122),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3236⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4614,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u32 Z1577 32),Z7107,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2428 112),Z7710,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3505⟩⟩,⟨⟨⟨Z164,Z3855,Z164,Z164⟩,⟨Z1143,Z6762,Z1143,Z1143⟩,⟨Z1948,Z7265,Z1948,Z1948⟩,Z2797⟩,⟨⟨Z349,Z4154,Z349,Z349⟩,⟨Z1286,Z6896,Z1286,Z1286⟩,⟨(R u112 Z2073 112),(R (R Z7370 u11 11) u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3075⟩,⟨⟨(R Z616 u75 75),Z4418,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1463,Z7020,Z1463,Z1463⟩,⟨(R Z2318 u13 13),Z7584,(R Z2318 u13 13),(R Z2318 u13 13)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z967,Z4690,Z967,Z967⟩,⟨(R u32 Z1631 32),Z7148,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2477 112),(R Z7731 u122 122),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3880,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1180,Z6798,Z1180,Z1180⟩,⟨Z1978,(R Z7291 u122 122),Z1978,Z1978⟩,Z2861⟩,⟨⟨Z398,Z4222,Z398,Z398⟩,⟨Z1338,Z6915,Z1338,Z1338⟩,⟨(R Z2162 u34 34),(R (R Z7388 u11 11) u75 75),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3132⟩,⟨⟨(R u77 Z670 77),Z4482,(R u77 Z670 77),(R u77 Z670 77)⟩,⟨(R u77 Z1509 77),Z7045,(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨Z2342,Z7639,Z2342,Z2342⟩,Z3337⟩,⟨⟨Z993,Z4971,Z993,Z993⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z7167 u122 122),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7797 u116 116),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3708,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1068 u17 17) u53 53),Z6718,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1818,Z7206,Z1818,Z1818⟩,⟨(R u113 Z2719 113),(R (R Z7837 u116 116) u122 122),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z277,Z4030,Z277,Z277⟩,⟨(R u32 Z1212 32),Z6834,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2019,(R (R Z7330 u11 11) u75 75),Z2019,Z2019⟩,Z2958⟩,⟨⟨Z473,Z4306,Z473,Z473⟩,⟨Z1404,Z6958,Z1404,Z1404⟩,⟨Z2232,(R Z7509 u122 122),Z2232,Z2232⟩,Z3192⟩,⟨⟨(R Z775 u75 75),Z4566,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1556 96),Z7083,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2399,(R Z7686 u122 122),Z2399,Z2399⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1122,Z6744,Z1122,Z1122⟩,⟨(R (R Z1897 u33 33) u53 53),Z7240,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z2774⟩,⟨⟨Z322,Z4098,Z322,Z322⟩,⟨Z1250,Z6879,Z1250,Z1250⟩,⟨(R u48 Z2044 48),(R (R Z7348 u11 11) u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3035⟩,⟨⟨Z565,Z4370,Z565,Z565⟩,⟨(R u32 Z1431 32),(R Z7003 u116 116),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2274 112),Z7557,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3251⟩,⟨⟨(R u50 Z898 50),Z4634,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u32 Z1581 32),Z7113,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2432 112),(R Z7715 u122 122),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3521⟩⟩,⟨⟨⟨Z184,Z3863,Z184,Z184⟩,⟨Z1147,(R (R Z6768 u11 11) u75 75),Z1147,Z1147⟩,⟨(R u98 Z1956 98),(R Z7269 u122 122),(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R (R Z2813 u51 51) u53 53)⟩,⟨⟨Z353,Z4170,Z353,Z353⟩,⟨Z1304,Z6900,Z1304,Z1304⟩,⟨Z2083,(R (R (R Z7374 u11 11) u75 75) u122 122),Z2083,Z2083⟩,(R (R Z3099 u116 116) u122 122)⟩,⟨⟨(R u77 Z650 77),Z4434,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨Z1484,(R Z7025 u116 116),Z1484,Z1484⟩,⟨(R u77 Z2328 77),(R Z7612 u116 116),(R u77 Z2328 77),(R u77 Z2328 77)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z971,Z4706,Z971,Z971⟩,⟨(R u96 Z1643 96),Z7153,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2511 113),(R Z7776 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z3885,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨Z1188,Z6804,Z1188,Z1188⟩,⟨Z1992,(R (R Z7311 u11 11) u75 75),Z1992,Z1992⟩,Z2866⟩,⟨⟨Z404,Z4242,Z404,Z404⟩,⟨Z1354,(R (R Z6923 u11 11) u75 75),Z1354,Z1354⟩,⟨Z2169,(R (R (R Z7392 u11 11) u75 75) u122 122),Z2169,Z2169⟩,Z3141⟩,⟨⟨Z697,Z4498,Z697,Z697⟩,⟨Z1514,Z7049,Z1514,Z1514⟩,⟨(R u48 Z2351 48),Z7655,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3373⟩,⟨⟨Z1015,Z5563,Z1015,Z1015⟩,⟨Z1765,(R Z7171 u122 122),Z1765,Z1765⟩,⟨(R u113 Z2615 113),(R Z7807 u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3741,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1091,Z6724,Z1091,Z1091⟩,⟨(R u98 Z1846 98),(R Z7212 u122 122),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2726 113),(R Z7846 u122 122),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z288,Z4046,Z288,Z288⟩,⟨(R u32 Z1219 32),(R Z6850 u116 116),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2023,(R (R Z7335 u11 11) u75 75),Z2023,Z2023⟩,(R u50 Z2964 50)⟩,⟨⟨Z483,Z4322,Z483,Z483⟩,⟨(R Z1410 u75 75),Z6974,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨(R Z2239 u75 75),Z7514,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3208⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4582,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1560 96),Z7091,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2404 48),Z7701,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3827,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1133,Z6750,Z1133,Z1133⟩,⟨(R Z1919 u97 97),Z7246,(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R Z2781 u114 114)⟩,⟨⟨Z334,Z4118,Z334,Z334⟩,⟨Z1266,(R (R Z6885 u11 11) u75 75),Z1266,Z1266⟩,⟨(R u48 Z2050 48),(R (R Z7352 u11 11) u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3046⟩,⟨⟨Z591,Z4386,Z591,Z591⟩,⟨(R u96 Z1445 96),(R Z7010 u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2281 112),Z7562,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3258⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4650,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u96 Z1601 96),Z7119,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2436 112),(R Z7722 u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3531⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3870,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1160,(R (R Z6774 u11 11) u75 75),Z1160,Z1160⟩,⟨(R u98 Z1963 98),Z7274,(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z2833⟩,⟨⟨Z378,Z4190,Z378,Z378⟩,⟨Z1309,Z6906,Z1309,Z1309⟩,⟨Z2110,(R (R Z7379 u11 11) u75 75),Z2110,Z2110⟩,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R u77 Z660 77),Z4450,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u77 Z1498 77),Z7029,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u77 Z2334 77),(R Z7622 u116 116),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3321⟩,⟨⟨Z984,Z4722,Z984,Z984⟩,⟨(R u96 Z1648 96),(R Z7159 u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2517 113),(R Z7785 u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3982,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1193,Z6810,Z1193,Z1193⟩,⟨Z2002,(R (R Z7316 u11 11) u75 75),Z2002,Z2002⟩,(R Z2887 u116 116)⟩,⟨⟨(R u1 Z415 1),Z4258,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1358 u122 122),(R (R Z6927 u11 11) u75 75),(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R Z2185 u122 122),(R (R (R Z7396 u11 11) u75 75) u122 122),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3150⟩,⟨⟨(R u77 Z705 77),Z4514,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u32 Z1522 32),(R (R Z7055 u11 11) u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2363 48),(R Z7664 u122 122),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3385⟩,⟨⟨Z1027,(R (R Z6171 u11 11) u75 75),Z1027,Z1027⟩,⟨(R (R Z1789 u33 33) u51 51),(R (R Z7177 u11 11) u75 75),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u50 Z2639 50),(R Z7815 u122 122),(R u50 Z2639 50),(R u50 Z2639 50)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3686,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1039 u116 116),(R (R (R Z6284 u11 11) u75 75) u122 122),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1800,(R (R Z7183 u11 11) u75 75),Z1800,Z1800⟩,⟨Z2647,(R (R Z7820 u116 116) u122 122),Z2647,Z2647⟩⟩,⟨⟨Z247,Z4002,Z247,Z247⟩,⟨Z1199,Z6818,Z1199,Z1199⟩,⟨Z2010,(R (R Z7323 u11 11) u75 75),Z2010,Z2010⟩,(R u113 Z2930 113)⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z4278,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,⟨Z1375,Z6946,Z1375,Z1375⟩,⟨(R Z2212 u11 11),Z7497,(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3156⟩,⟨⟨(R (R Z745 u11 11) u13 13),Z4534,(R (R Z745 u11 11) u13 13),(R (R Z745 u11 11) u13 13)⟩,⟨(R u32 Z1533 32),(R (R Z7061 u11 11) u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2378 112),(R Z7676 u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3395⟩⟩,⟨⟨⟨Z88,Z3761,Z88,Z88⟩,⟨Z1100,Z6729,Z1100,Z1100⟩,⟨(R u98 Z1859 98),Z7225,(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z2748⟩,⟨⟨(R Z296 u66 66),Z4066,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1236 96),(R Z6866 u122 122),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2028,(R (R (R Z7340 u11 11) u75 75) u122 122),Z2028,Z2028⟩,Z3006⟩,⟨⟨Z498,Z4342,Z498,Z498⟩,⟨(R u32 Z1418 32),Z6984,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2249 48),Z7534,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3233⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4602,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1574 32),(R Z7101 u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2409 48),Z7707,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3500⟩⟩,⟨⟨⟨Z159,Z3832,Z159,Z159⟩,⟨Z1140,(R Z6758 u116 116),Z1140,Z1140⟩,⟨Z1928,(R Z7262 u122 122),Z1928,Z1928⟩,Z2787⟩,⟨⟨Z346,Z4142,Z346,Z346⟩,⟨Z1281,Z6893,Z1281,Z1281⟩,⟨(R u112 Z2067 112),(R (R (R Z7367 u11 11) u75 75) u122 122),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3051⟩,⟨⟨(R Z612 u75 75),Z4406,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u96 Z1456 96),Z7017,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2295,(R Z7572 u116 116),Z2295,Z2295⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4678,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u96 Z1606 96),(R Z7139 u116 116),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2472 112),(R Z7727 u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3877,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1172,Z6794,Z1172,Z1172⟩,⟨Z1970,(R Z7284 u122 122),Z1970,Z1970⟩,Z2838⟩,⟨⟨Z385,Z4210,Z385,Z385⟩,⟨Z1327,Z6912,Z1327,Z1327⟩,⟨(R Z2135 u97 97),(R (R (R (R Z7385 u11 11) u75 75) u116 116) u122 122),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3121⟩,⟨⟨(R u77 Z667 77),Z4470,(R u77 Z667 77),(R u77 Z667 77)⟩,⟨Z1505,Z7036,Z1505,Z1505⟩,⟨(R u77 Z2339 77),(R Z7631 u122 122),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3328⟩,⟨⟨Z990,Z4877,Z990,Z990⟩,⟨(R u96 Z1655 96),(R Z7164 u122 122),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u50 (R u49 Z2526 49) 50),Z7792,(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3703,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1064 u17 17) u53 53),(R Z6665 u116 116),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R Z1814 u97 97),(R (R Z7187 u11 11) u75 75),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2713 113),(R Z7833 u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z267,Z4018,Z267,Z267⟩,⟨(R u32 Z1206 32),(R Z6826 u122 122),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2016,(R (R Z7327 u11 11) u75 75),Z2016,Z2016⟩,(R u113 Z2937 113)⟩,⟨⟨Z460,Z4294,Z460,Z460⟩,⟨Z1397,Z6954,Z1397,Z1397⟩,⟨Z2226,Z7505,Z2226,Z2226⟩,Z3181⟩,⟨⟨(R u77 Z764 77),Z4550,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u96 Z1547 96),(R (R (R Z7065 u11 11) u75 75) u122 122),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2388 112),Z7683,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3820,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,Z6736,Z1114,Z1114⟩,⟨(R (R Z1892 u33 33) u53 53),Z7233,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,Z2754⟩,⟨⟨Z309,Z4082,Z309,Z309⟩,⟨(R u96 Z1244 96),(R Z6872 u116 116),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2035 48),(R (R Z7345 u11 11) u75 75),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨(R Z507 u66 66),Z4358,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1425 32),(R Z6989 u122 122),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2261 48),Z7551,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3248⟩,⟨⟨Z883,Z4618,Z883,Z883⟩,⟨(R u32 Z1578 32),Z7110,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2429 112),(R Z7712 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3506⟩⟩,⟨⟨⟨Z174,Z3859,Z174,Z174⟩,⟨Z1144,(R (R Z6765 u11 11) u75 75),Z1144,Z1144⟩,⟨(R Z1950 u34 34),(R Z7266 u116 116),(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z2807⟩,⟨⟨Z350,Z4158,Z350,Z350⟩,⟨Z1287,Z6897,Z1287,Z1287⟩,⟨(R u112 Z2074 112),(R (R (R Z7371 u11 11) u75 75) u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3077⟩,⟨⟨Z617,Z4422,Z617,Z617⟩,⟨Z1466,Z7021,Z1466,Z1466⟩,⟨(R Z2319 u13 13),(R Z7585 u122 122),(R Z2319 u13 13),(R Z2319 u13 13)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z968,Z4694,Z968,Z968⟩,⟨(R u32 Z1634 32),(R Z7149 u122 122),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2478 112),(R Z7770 u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3881,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1181,(R Z6800 u116 116),Z1181,Z1181⟩,⟨Z1988,(R (R Z7307 u11 11) u75 75),Z1988,Z1988⟩,Z2862⟩,⟨⟨Z400,Z4230,Z400,Z400⟩,⟨Z1341,Z6916,Z1341,Z1341⟩,⟨(R u98 Z2164 98),(R (R (R Z7389 u11 11) u75 75) u122 122),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3134⟩,⟨⟨Z671,Z4486,Z671,Z671⟩,⟨Z1510,Z7046,Z1510,Z1510⟩,⟨Z2348,(R Z7640 u122 122),Z2348,Z2348⟩,Z3339⟩,⟨⟨Z999,Z5107,Z999,Z999⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z7168,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2612 113),(R Z7800 u122 122),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3719,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1070,Z6719,Z1070,Z1070⟩,⟨Z1828,Z7207,Z1828,Z1828⟩,⟨(R u113 Z2720 113),(R Z7838 u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z281,Z4034,Z281,Z281⟩,⟨(R u32 Z1215 32),Z6835,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2020,(R (R Z7331 u11 11) u75 75),Z2020,Z2020⟩,Z2959⟩,⟨⟨Z475,Z4310,Z475,Z475⟩,⟨(R Z1407 u75 75),Z6966,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨Z2236,Z7510,Z2236,Z2236⟩,Z3193⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4570,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1557 96),Z7084,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2401,Z7687,Z2401,Z2401⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3824,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1126,(R Z6745 u122 122),Z1126,Z1126⟩,⟨Z1899,(R Z7242 u116 116),Z1899,Z1899⟩,Z2775⟩,⟨⟨Z323,Z4106,Z323,Z323⟩,⟨Z1254,(R Z6881 u122 122),Z1254,Z1254⟩,⟨(R u48 Z2045 48),(R (R Z7349 u11 11) u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3038⟩,⟨⟨(R Z586 u11 11),Z4374,(R Z586 u11 11),(R Z586 u11 11)⟩,⟨(R u32 Z1432 32),Z7004,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2275 112),(R Z7558 u122 122),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3252⟩,⟨⟨Z920,Z4638,Z920,Z920⟩,⟨(R u32 Z1582 32),Z7114,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2433 112),(R Z7719 u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3522⟩⟩,⟨⟨⟨Z186,Z3866,Z186,Z186⟩,⟨Z1148,(R (R Z6770 u11 11) u75 75),Z1148,Z1148⟩,⟨(R u98 Z1957 98),Z7270,(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z2821⟩,⟨⟨Z354,Z4174,Z354,Z354⟩,⟨Z1305,(R (R Z6901 u11 11) u75 75),Z1305,Z1305⟩,⟨(R (R Z2107 u33 33) u57 57),(R (R Z7375 u11 11) u75 75),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,(R (R Z3100 u116 116) u122 122)⟩,⟨⟨(R u77 Z652 77),Z4438,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R Z1489 u13 13),(R Z7026 u116 116),(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u77 Z2330 77),(R Z7615 u122 122),(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3317⟩,⟨⟨Z979,Z4710,Z979,Z979⟩,⟨(R u96 Z1644 96),Z7154,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2512 113),(R Z7779 u122 122),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3886,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1189,Z6805,Z1189,Z1189⟩,⟨Z1993,(R (R Z7312 u11 11) u75 75),Z1993,Z1993⟩,Z2869⟩,⟨⟨Z405,Z4246,Z405,Z405⟩,⟨(R Z1355 u122 122),(R (R Z6924 u11 11) u75 75),(R Z1355 u122 122),(R Z1355 u122 122)⟩,⟨(R u98 Z2171 98),(R (R Z7393 u11 11) u75 75),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3143⟩,⟨⟨(R u77 Z702 77),Z4502,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨Z1519,(R Z7050 u122 122),Z1519,Z1519⟩,⟨(R u48 Z2360 48),(R Z7657 u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3375⟩,⟨⟨Z1016,Z6115,Z1016,Z1016⟩,⟨Z1770,(R (R Z7174 u11 11) u75 75),Z1770,Z1770⟩,⟨(R u113 Z2616 113),Z7810,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1093,(R Z6725 u116 116),Z1093,Z1093⟩,⟨(R u98 Z1848 98),Z7214,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2731,(R Z7847 u122 122),Z2731,Z2731⟩⟩,⟨⟨Z289,Z4050,Z289,Z289⟩,⟨(R u32 Z1221 32),(R Z6853 u122 122),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2024,(R (R Z7336 u11 11) u75 75),Z2024,Z2024⟩,Z2965⟩,⟨⟨Z484,Z4326,Z484,Z484⟩,⟨(R Z1411 u75 75),(R Z6976 u116 116),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2240 u75 75),(R Z7516 u116 116),(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R Z3210 u122 122)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4586,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1561 96),(R Z7092 u122 122),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2405 48),(R Z7702 u122 122),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3828,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1134,Z6751,Z1134,Z1134⟩,⟨(R Z1920 u97 97),Z7257,(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R Z2782 u114 114)⟩,⟨⟨Z335,Z4126,Z335,Z335⟩,⟨(R (R Z1276 u17 17) u57 57),Z6887,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u112 Z2058 112),(R (R Z7363 u11 11) u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3047⟩,⟨⟨Z605,Z4390,Z605,Z605⟩,⟨(R u96 Z1446 96),Z7011,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2285 112),(R Z7564 u122 122),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3259⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4662,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u96 Z1602 96),Z7120,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2437 112),Z7723,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3533⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3873,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1161,(R (R Z6775 u11 11) u75 75),Z1161,Z1161⟩,⟨Z1966,(R Z7275 u122 122),Z1966,Z1966⟩,Z2834⟩,⟨⟨Z379,Z4194,Z379,Z379⟩,⟨Z1312,Z6908,Z1312,Z1312⟩,⟨(R Z2130 u97 97),(R (R (R Z7380 u11 11) u75 75) u122 122),(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3105⟩,⟨⟨(R u77 Z663 77),Z4454,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨Z1499,Z7030,Z1499,Z1499⟩,⟨Z2335,(R Z7624 u122 122),Z2335,Z2335⟩,Z3323⟩,⟨⟨Z985,Z4726,Z985,Z985⟩,⟨(R u96 Z1649 96),(R (R Z7160 u116 116) u122 122),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2519 113),(R Z7786 u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3986,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1195,(R Z6812 u116 116),Z1195,Z1195⟩,⟨Z2004,(R (R (R Z7317 u11 11) u75 75) u122 122),Z2004,Z2004⟩,(R Z2888 u116 116)⟩,⟨⟨(R u1 Z426 1),Z4262,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1359 u122 122),(R (R Z6928 u11 11) u75 75),(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2189,(R (R Z7397 u11 11) u75 75),Z2189,Z2189⟩,Z3152⟩,⟨⟨Z715,Z4518,Z715,Z715⟩,⟨(R u32 Z1523 32),(R (R Z7056 u11 11) u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2364 48),(R Z7667 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3388⟩,⟨⟨Z1029,(R (R Z6245 u11 11) u75 75),Z1029,Z1029⟩,⟨(R (R Z1791 u33 33) u51 51),(R (R Z7179 u11 11) u75 75),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u50 Z2640 50),(R Z7816 u122 122),(R u50 Z2640 50),(R u50 Z2640 50)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3688,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1040 u116 116),Z6433,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1809,(R (R Z7184 u11 11) u75 75),Z1809,Z1809⟩,⟨Z2648,(R Z7821 u116 116),Z2648,Z2648⟩⟩,⟨⟨Z261,Z4006,Z261,Z261⟩,⟨Z1200,Z6820,Z1200,Z1200⟩,⟨Z2013,(R (R Z7324 u11 11) u75 75),Z2013,Z2013⟩,(R u113 Z2933 113)⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4282,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R Z1383 u11 11),Z6948,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2217,(R Z7498 u122 122),Z2217,Z2217⟩,Z3157⟩,⟨⟨(R (R Z746 u11 11) u13 13),Z4538,(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,⟨(R u32 Z1534 32),(R (R (R Z7062 u11 11) u75 75) u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2385 112),(R Z7677 u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1101,(R (R Z6732 u11 11) u75 75),Z1101,Z1101⟩,⟨(R Z1869 u116 116),Z7226,(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z2749⟩,⟨⟨(R Z298 u66 66),Z4070,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1238 96),(R Z6869 u116 116),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2029,(R (R Z7341 u11 11) u75 75),Z2029,Z2029⟩,Z3009⟩,⟨⟨Z501,Z4346,Z501,Z501⟩,⟨(R u32 Z1419 32),(R Z6986 u116 116),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2254 48),(R Z7536 u122 122),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3234⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4606,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1575 32),Z7103,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2410 48),Z7708,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3501⟩⟩,⟨⟨⟨Z160,Z3849,Z160,Z160⟩,⟨Z1141,Z6760,Z1141,Z1141⟩,⟨Z1933,Z7263,Z1933,Z1933⟩,Z2795⟩,⟨⟨Z347,Z4146,Z347,Z347⟩,⟨Z1283,Z6894,Z1283,Z1283⟩,⟨(R u112 Z2070 112),(R (R Z7368 u11 11) u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3054⟩,⟨⟨(R Z613 u75 75),Z4410,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u96 Z1457 96),Z7018,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2300,(R Z7575 u122 122),Z2300,Z2300⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4682,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u96 Z1607 96),(R Z7142 u122 122),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2473 112),Z7728,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3878,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1177,Z6795,Z1177,Z1177⟩,⟨Z1974,Z7288,Z1974,Z1974⟩,Z2839⟩,⟨⟨Z386,Z4214,Z386,Z386⟩,⟨Z1328,Z6913,Z1328,Z1328⟩,⟨Z2136,(R (R (R Z7386 u11 11) u75 75) u116 116),Z2136,Z2136⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨(R u77 Z668 77),Z4474,(R u77 Z668 77),(R u77 Z668 77)⟩,⟨(R u77 Z1506 77),(R (R Z7037 u11 11) u75 75),(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R u77 Z2340 77),(R Z7637 u116 116),(R u77 Z2340 77),(R u77 Z2340 77)⟩,Z3333⟩,⟨⟨Z991,Z4880,Z991,Z991⟩,⟨(R u96 Z1658 96),Z7165,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7794 u122 122),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3704,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1065 u17 17) u53 53),(R (R Z6715 u11 11) u75 75),(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R Z1815 u97 97),Z7202,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2714 113),(R Z7835 u116 116),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z270,Z4022,Z270,Z270⟩,⟨(R u32 Z1209 32),Z6827,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2017,(R (R Z7328 u11 11) u75 75),Z2017,Z2017⟩,(R u113 Z2939 113)⟩,⟨⟨Z471,Z4298,Z471,Z471⟩,⟨Z1399,(R Z6956 u122 122),Z1399,Z1399⟩,⟨Z2227,(R Z7506 u116 116),Z2227,Z2227⟩,Z3182⟩,⟨⟨(R u77 Z765 77),Z4554,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u96 Z1548 96),(R (R Z7066 u11 11) u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2389 112),Z7684,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3821,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1119,Z6741,Z1119,Z1119⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z7235 u122 122),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z2762⟩,⟨⟨Z310,Z4090,Z310,Z310⟩,⟨(R u96 Z1245 96),(R Z6873 u116 116),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2038 48),(R (R Z7346 u11 11) u75 75),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3031⟩,⟨⟨(R Z509 u66 66),Z4362,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1426 32),Z6990,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2269 112),(R Z7553 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3249⟩,⟨⟨Z894,Z4626,Z894,Z894⟩,⟨(R u32 Z1579 32),Z7111,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2430 112),Z7713,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3515⟩⟩,⟨⟨⟨Z176,Z3860,Z176,Z176⟩,⟨Z1145,(R (R Z6766 u11 11) u75 75),Z1145,Z1145⟩,⟨(R u98 Z1951 98),Z7267,(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R (R Z2808 u51 51) u53 53)⟩,⟨⟨Z351,Z4162,Z351,Z351⟩,⟨Z1301,(R Z6898 u122 122),Z1301,Z1301⟩,⟨(R u112 Z2076 112),(R (R Z7372 u11 11) u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3078⟩,⟨⟨(R u77 Z647 77),Z4426,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1471,(R Z7022 u116 116),Z1471,Z1471⟩,⟨Z2326,Z7601,Z2326,Z2326⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z969,Z4698,Z969,Z969⟩,⟨(R u32 Z1639 32),Z7150,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2481 112),Z7772,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3883,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1184,Z6802,Z1184,Z1184⟩,⟨Z1989,(R (R Z7308 u11 11) u75 75),Z1989,Z1989⟩,Z2864⟩,⟨⟨Z401,Z4234,Z401,Z401⟩,⟨Z1347,(R (R Z6920 u11 11) u75 75),Z1347,Z1347⟩,⟨Z2166,(R (R Z7390 u11 11) u75 75),Z2166,Z2166⟩,Z3135⟩,⟨⟨(R Z694 u13 13),Z4490,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u77 Z1511 77),(R Z7047 u116 116),(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u48 Z2349 48),Z7653,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3351⟩,⟨⟨Z1005,Z5376,Z1005,Z1005⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z7169,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2613 113),(R Z7804 u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1089,Z6720,Z1089,Z1089⟩,⟨Z1843,(R Z7209 u116 116),Z1843,Z1843⟩,⟨(R u113 Z2724 113),(R (R Z7840 u116 116) u122 122),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z283,Z4038,Z283,Z283⟩,⟨(R u32 Z1216 32),(R Z6836 u122 122),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2021,(R (R Z7332 u11 11) u75 75),Z2021,Z2021⟩,(R u50 Z2961 50)⟩,⟨⟨Z478,Z4314,Z478,Z478⟩,⟨Z1408,Z6971,Z1408,Z1408⟩,⟨(R Z2237 u75 75),Z7511,(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R Z3206 u122 122)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4574,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1558 96),(R Z7089 u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2402 48),Z7697,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3825,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1127,Z6746,Z1127,Z1127⟩,⟨Z1911,Z7243,Z1911,Z1911⟩,Z2776⟩,⟨⟨Z326,Z4110,Z326,Z326⟩,⟨Z1255,(R Z6882 u122 122),Z1255,Z1255⟩,⟨(R u48 Z2047 48),(R (R (R Z7350 u11 11) u75 75) u122 122),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3043⟩,⟨⟨(R Z588 u11 11),Z4378,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1440 96),(R Z7006 u122 122),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2279 112),Z7560,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3253⟩,⟨⟨(R Z931 u114 114),Z4642,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u96 Z1599 96),(R Z7115 u122 122),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2434 112),(R (R Z7720 u116 116) u122 122),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3524⟩⟩,⟨⟨⟨Z187,Z3868,Z187,Z187⟩,⟨Z1149,(R (R Z6771 u11 11) u75 75),Z1149,Z1149⟩,⟨Z1960,Z7271,Z1960,Z1960⟩,Z2822⟩,⟨⟨Z374,Z4178,Z374,Z374⟩,⟨Z1306,Z6903,Z1306,Z1306⟩,⟨(R (R Z2108 u33 33) u57 57),(R (R (R Z7377 u11 11) u75 75) u116 116),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,(R Z3101 u122 122)⟩,⟨⟨(R u77 Z654 77),Z4442,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R Z1490 u13 13),Z7027,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨Z2332,(R Z7619 u116 116),Z2332,Z2332⟩,Z3319⟩,⟨⟨Z980,Z4714,Z980,Z980⟩,⟨(R u96 Z1645 96),(R Z7155 u122 122),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2514 113),(R Z7782 u116 116),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3974,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1191,Z6807,Z1191,Z1191⟩,⟨Z1996,(R (R Z7313 u11 11) u75 75),Z1996,Z1996⟩,Z2870⟩,⟨⟨Z406,Z4250,Z406,Z406⟩,⟨(R Z1356 u122 122),(R (R Z6925 u11 11) u75 75),(R Z1356 u122 122),(R Z1356 u122 122)⟩,⟨(R u98 Z2177 98),(R (R Z7394 u11 11) u75 75),(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3144⟩,⟨⟨(R u77 Z703 77),Z4506,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u32 Z1520 32),Z7051,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2361 48),Z7658,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3378⟩,⟨⟨Z1017,Z6153,Z1017,Z1017⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z7175 u11 11) u75 75),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2617 113),(R Z7812 u122 122),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1094,Z6726,Z1094,Z1094⟩,⟨Z1851,Z7216,Z1851,Z1851⟩,⟨Z2734,(R Z7852 u122 122),Z2734,Z2734⟩⟩,⟨⟨Z293,Z4054,Z293,Z293⟩,⟨(R u96 Z1229 96),(R Z6857 u116 116),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2025,(R (R (R Z7337 u11 11) u75 75) u116 116),Z2025,Z2025⟩,(R Z2969 u57 57)⟩,⟨⟨Z489,Z4330,Z489,Z489⟩,⟨(R Z1412 u75 75),Z6977,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R Z2241 u75 75),Z7517,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3211⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4590,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1570,Z7096,Z1570,Z1570⟩,⟨(R u48 Z2406 48),Z7703,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3464⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3829,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1137,Z6753,Z1137,Z1137⟩,⟨(R Z1922 u97 97),Z7258,(R Z1922 u97 97),(R Z1922 u97 97)⟩,(R Z2783 u114 114)⟩,⟨⟨Z336,Z4130,Z336,Z336⟩,⟨(R (R Z1278 u17 17) u57 57),Z6889,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u112 Z2061 112),(R (R (R Z7364 u11 11) u75 75) u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3048⟩,⟨⟨Z606,Z4394,Z606,Z606⟩,⟨(R u96 Z1450 96),(R Z7013 u122 122),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2286 112),(R Z7565 u122 122),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3260⟩,⟨⟨Z936,Z4666,Z936,Z936⟩,⟨(R u96 Z1603 96),(R Z7122 u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2453,(R Z7724 u122 122),Z2453,Z2453⟩,Z3540⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3874,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1162,(R (R (R Z6776 u11 11) u75 75) u122 122),Z1162,Z1162⟩,⟨(R u98 Z1967 98),Z7276,(R u98 Z1967 98),(R u98 Z1967 98)⟩,Z2835⟩,⟨⟨Z380,Z4198,Z380,Z380⟩,⟨Z1315,Z6909,Z1315,Z1315⟩,⟨(R Z2131 u97 97),(R (R Z7381 u11 11) u75 75),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3108⟩,⟨⟨(R u77 Z664 77),Z4458,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u77 Z1502 77),(R Z7031 u122 122),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u77 Z2336 77),(R Z7627 u122 122),(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3325⟩,⟨⟨Z986,Z4743,Z986,Z986⟩,⟨(R u96 Z1650 96),(R Z7161 u116 116),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),(R Z7788 u122 122),(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩,Z3618⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z3990,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨Z1196,Z6814,Z1196,Z1196⟩,⟨Z2006,(R (R Z7318 u11 11) u75 75),Z2006,Z2006⟩,Z2890⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z4266,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨Z1360,(R (R (R Z6929 u11 11) u75 75) u122 122),Z1360,Z1360⟩,⟨Z2191,Z7489,Z2191,Z2191⟩,Z3153⟩,⟨⟨Z716,Z4522,Z716,Z716⟩,⟨(R u32 Z1530 32),(R (R Z7057 u11 11) u75 75),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2375 112),Z7668,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3392⟩,⟨⟨Z1036,(R (R (R Z6270 u11 11) u75 75) u116 116),Z1036,Z1036⟩,⟨Z1796,(R (R Z7180 u11 11) u75 75),Z1796,Z1796⟩,⟨(R u50 Z2643 50),Z7817,(R u50 Z2643 50),(R u50 Z2643 50)⟩,Z3680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30544 ok30544)
