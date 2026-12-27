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
private def s23275 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 9298122869240100470812) (lf 2113546) (lf 2113546)) (node (lf 105015642841239) (lf 765700457405693974) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901657) (lf 9076563780872066908186) (lf 8120901657) (lf 8120901657)) (lf 3490073)) (node (node (lf 47830836387863) (lf 8043618178033072422952) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107757) (lf 129753513467942) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 7453286337776762372134) (lf 6376054815) (lf 6376054815)) (lf 3408225)) (node (node (lf 52231030431771) (lf 8043744288718243676218) (lf 52231030431771) (lf 52231030431771)) (node (lf 4899528713) (lf 141303620452434) (lf 4899528713) (lf 4899528713)) (lf 69826572574767) (lf 8043483056850111528976)) (node (node (lf 61026049810447) (lf 130852689133576) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027432081) (lf 891806189405683724) (lf 14027432081) (lf 14027432081)) (lf 14020102025499227422780) (lf 7379472332187444281368))) (node (node (node (lf 2885902347) (lf 6862963501421172195358) (lf 2885902347) (lf 2885902347)) (node (lf 8120639541) (lf 909815645750247450) (lf 8120639541) (lf 8120639541)) (node (lf 50033349713947) (lf 135251071254566) (lf 50033349713947) (lf 50033349713947)) (lf 3309863)) (node (node (lf 48929945346069) (lf 9298239969427482083368) (lf 48929945346069) (lf 48929945346069)) (node (lf 8523341871) (lf 129753781903402) (lf 8523341871) (lf 8523341871)) (lf 761945) (lf 3309943)) (node (node (lf 270367) (lf 9150566955237920948296) (lf 270367) (lf 270367)) (node (lf 1495245659191222346) (lf 135256306098294) (lf 1495245659191222346) (lf 1495245659191222346)) (lf 1153054011597390000) (lf 7527046280379342618640)) (node (node (lf 8781442908838841073806) (lf 111061479538700) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972369429) (lf 130851414065166) (lf 48933972369429) (lf 48933972369429)) (lf 9445881521099734106334) (lf 9371873814539030609944))) (node (node (node (lf 43433863553039) (lf 8855256897381701435422) (lf 43433863553039) (lf 43433863553039)) (node (lf 67624059232283) (lf 11946696754) (lf 67624059232283) (lf 67624059232283)) (node (lf 9224371956933029675210) (lf 16376021042) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359035)) (node (node (lf 50031738724379) (lf 8043708253324154880046) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564857) (lf 1107983375673507890) (lf 1564857) (lf 1564857)) (lf 2105553) (lf 3441021)) (node (node (lf 12215189671) (lf 9372062995410194464846) (lf 12215189671) (lf 12215189671)) (node (lf 61028197523471) (lf 13556596744) (lf 61028197523471) (lf 61028197523471)) (lf 136905775308983) (lf 9150503874056812068880)) (node (node (lf 16174686353) (lf 891801246435426318) (lf 16174686353) (lf 16174686353)) (node (lf 65426781003847) (lf 1998868) (lf 65426781003847) (lf 65426781003847)) (lf 3219847) (lf 8043492070646436053020))) (node (node (node (lf 44531361882121) (lf 8043699237328807100446) (lf 44531361882121) (lf 44531361882121)) (node (lf 138001260109995) (lf 2105588) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832853197) (lf 15839412306) (lf 14832853197) (lf 14832853197)) (lf 3260747)) (node (node (lf 51129237069845) (lf 8855401025763917086774) (lf 51129237069845) (lf 51129237069845)) (node (lf 1679561) (lf 1157562556476244038) (lf 1679561) (lf 1679561)) (lf 2056431) (lf 7822104113566684741648)) (node (node (lf 102816082665643) (lf 10805583892) (lf 102816082665643) (lf 102816082665643)) (node (lf 8191291231262545068174) (lf 765696601867108364) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 68727731871803) (lf 8855139800492854706200)) (node (node (lf 134702859460787) (lf 1318932) (lf 134702859460787) (lf 134702859460787)) (node (lf 118211661586583) (lf 135249997512726) (lf 118211661586583) (lf 118211661586583)) (lf 3178765) (lf 8043591149838238384156)))) (node (node (node (node (lf 40134926082057) (lf 9298140883638609985564) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015642742935) (lf 1157540563022135318) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384921) (lf 9224263834251578359834) (lf 14564384921) (lf 14564384921)) (lf 3293467)) (node (node (lf 1252047977422454807) (lf 9371783751342576058408) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12685107357) (lf 141303620091942) (lf 12685107357) (lf 12685107357)) (node (lf 14967070935) (lf 7748542346939895201862) (lf 14967070935) (lf 14967070935)) (lf 3514795)) (node (node (lf 86441664369572614550765582) (lf 9150566947541339553850) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1663051) (lf 1157562557281550418) (lf 1663051) (lf 1663051)) (lf 1648379043718479918) (lf 6346391609265000529936)) (node (node (lf 97318524510375) (lf 88520215609356) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728595) (lf 1126010965704917004) (lf 1728595) (lf 1728595)) (lf 139105067180221) (lf 8043555118842196099096))) (node (node (node (lf 42332338626571) (lf 6715398556030482104350) (lf 42332338626571) (lf 42332338626571)) (node (lf 12416639145) (lf 129753177866266) (lf 12416639145) (lf 12416639145)) (node (lf 138003542139091) (lf 111062083518506) (lf 138003542139091) (lf 138003542139091)) (lf 3260715)) (node (node (lf 84628054252200188107210772) (lf 7527055302971760164908) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325087) (lf 141303620124714) (lf 12819325087) (lf 12819325087)) (lf 1827037) (lf 3449251)) (node (node (lf 1319071) (lf 9372026965513663807564) (lf 1319071) (lf 1319071)) (node (lf 15906480331) (lf 1126035157578367094) (lf 15906480331) (lf 15906480331)) (lf 139104664330421) (lf 9371720687753653223440)) (node (node (lf 3288719377) (lf 17248911372) (lf 3288719377) (lf 3288719377)) (node (lf 12544200349672429731860) (lf 7453250295785603809294) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 9445881518900173848766) (lf 9298122867041077215256))) (node (node (node (lf 43433863667727) (lf 7527109338470707314718) (lf 43433863667727) (lf 43433863667727)) (node (lf 32439015923739) (lf 13288611910) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224362949183415074970) (lf 115462009143366) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3440961)) (node (node (lf 10404368998033204142090) (lf 9371873826633658515502) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1548473) (lf 1157536168196784198) (lf 1548473) (lf 1548473)) (lf 925769) (lf 3383707)) (node (node (lf 31338833174537) (lf 9371927891819419615318) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405666967751) (lf 1998856) (lf 131405666967751) (lf 131405666967751)) (lf 1144050661371592886) (lf 8043744265628499492880)) (node (node (lf 168228903354419) (lf 1157540562485264398) (lf 168228903354419) (lf 168228903354419)) (node (lf 65426780905495) (lf 1125997771565187092) (lf 65426780905495) (lf 65426780905495)) (lf 3318163) (lf 9371657643955939688476))) (node (node (node (lf 114910844559503) (lf 8043744273325080887326) (lf 114910844559503) (lf 114910844559503)) (node (lf 9224227824150620029098) (lf 16778535034) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353237) (lf 15973843054) (lf 16980353237) (lf 16980353237)) (lf 3457359)) (node (node (lf 51129237020685) (lf 9372026953419035902006) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 1071967772794011722) (lf 1630279) (lf 1630279)) (lf 2056363) (lf 9371630615761105649680)) (node (node (lf 11068316686594672508940) (lf 17247076360) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8781650092016033906830) (lf 11945787404) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17114833147) (lf 6346391613663047041048)) (node (node (lf 34638307680279) (lf 141298384551956) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804116066455) (lf 134156257509398) (lf 135804116066455) (lf 135804116066455)) (lf 3293455) (lf 7600896313666168111132)))) (node (node (node (node (lf 1188989886728962057) (lf 6420223629252828135454) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 9076653869361651925158) (lf 1125988427595989014) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564270233) (lf 93469628776486) (lf 14564270233) (lf 14564270233)) (lf 3359007)) (node (node (lf 100066162573463) (lf 8043708250025619996712) (lf 100066162573463) (lf 100066162573463)) (node (lf 16980091061) (lf 1157562554328760358) (lf 16980091061) (lf 16980091061)) (lf 14967038159) (lf 3260783)) (node (node (lf 122606218076303) (lf 9298239979323086733370) (lf 122606218076303) (lf 122606218076303)) (node (lf 1486237360290619402) (lf 135255769227382) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 132507191861423) (lf 7526983229984559317008)) (node (node (lf 96218744414351) (lf 88521021014028) (lf 96218744414351) (lf 96218744414351)) (node (lf 185823505596499) (lf 6272586617472006963214) (lf 185823505596499) (lf 185823505596499)) (lf 9445872513899808129212) (lf 8043564126041450856472))) (node (node (node (lf 42334217707533) (lf 7895990176750040891422) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416622745) (lf 1107974029354909722) (lf 12416622745) (lf 12416622745)) (node (lf 122610245066955) (lf 16375955498) (lf 122610245066955) (lf 122610245066955)) (lf 3457327)) (node (node (lf 118757994471574) (lf 9371765740242601426990) (lf 118757994471574) (lf 118757994471574)) (node (lf 17114325175) (lf 891810593559330866) (lf 17114325175) (lf 17114325175)) (lf 1826977) (lf 3219847)) (node (node (lf 1368103) (lf 9371909873022863589454) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 163848) (lf 1695823) (lf 1695823)) (lf 138554908508340) (lf 8043564121643404345360)) (node (node (lf 7583703057) (lf 88520215658510) (lf 7583703057) (lf 7583703057)) (node (lf 14832804051) (lf 11140382740) (lf 14832804051) (lf 14832804051)) (lf 1056889) (lf 6346391615862070296604))) (node (node (node (lf 113811198828687) (lf 8043618172535514284062) (lf 113811198828687) (lf 113811198828687)) (node (lf 94905178124558541550665754) (lf 14093533217) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369947) (lf 135253218738246) (lf 8389369947) (lf 8389369947)) (lf 3547567)) (node (node (lf 102265185861787) (lf 9150666020136072118318) (lf 102265185861787) (lf 102265185861787)) (node (lf 1515697) (lf 141303083483206) (lf 1515697) (lf 1515697)) (lf 8121098313) (lf 5756068777307456864272)) (node (node (lf 11812544678) (lf 9298276025712291807322) (lf 11812544678) (lf 11812544678)) (node (lf 113813078204559) (lf 1125997771565187080) (lf 113813078204559) (lf 113813078204559)) (lf 2039929) (lf 6346382606463792283672)) (node (node (lf 102266796671155) (lf 134151224279054) (lf 102266796671155) (lf 102266796671155)) (node (lf 119311441748119) (lf 93468555034646) (lf 119311441748119) (lf 119311441748119)) (lf 3449251) (lf 6862963500321660567580))) (node (node (node (lf 46731190542357) (lf 9150566932148176764958) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227823600260169882) (lf 801732003941990438) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353181) (lf 16376512622) (lf 16980353181) (lf 16980353181)) (lf 3293523)) (node (node (lf 103364831715482) (lf 9150485882748046737466) (lf 103364831715482) (lf 103364831715482)) (node (lf 179226167279687) (lf 1107996569813041226) (lf 179226167279687) (lf 179226167279687)) (lf 15906480301) (lf 6420169578360718196752)) (node (node (lf 1062952877965025450) (lf 1318920) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 5436448785) (lf 1933324) (lf 5436448785) (lf 5436448785)) (lf 17114816731) (lf 7895918115857467949080)) (node (node (lf 65424633159703) (lf 108862456250388) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 108861986488346) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3522833) (lf 9150422815860589019164)))) (node (node (node (node (lf 5033271307) (lf 8043537107742221467678) (lf 5033271307) (lf 5033271307)) (node (lf 9076653868811560468630) (lf 1157518573057687578) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905947) (lf 115459861659686) (lf 52232909905947) (lf 52232909905947)) (lf 3162407)) (node (node (lf 117659959279767) (lf 9371873823335123632168) (lf 117659959279767) (lf 117659959279767)) (node (lf 4228341791) (lf 909820594022334506) (lf 4228341791) (lf 4228341791)) (lf 14966972575) (lf 3482023)) (node (node (lf 8191210140627843104918) (lf 9150512912042392404040) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 119860593524939) (lf 141303620681838) (lf 119860593524939) (lf 119860593524939)) (lf 1144046262788145326) (lf 6420223621556246741008)) (node (node (lf 131404458746023) (lf 93469293232140) (lf 131404458746023) (lf 131404458746023)) (node (lf 14363033811) (lf 108861181181966) (lf 14363033811) (lf 14363033811)) (lf 115457138711704186634616894) (lf 9150404799263056248856))) (node (node (node (lf 9887797121270329483274) (lf 8043591150937750011934) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16711622809) (lf 17248337958) (lf 16711622809) (lf 16711622809)) (node (lf 138003407855819) (lf 111062620389426) (lf 138003407855819) (lf 138003407855819)) (lf 3309875)) (node (node (lf 17044376608779) (lf 7600959373956556062766) (lf 17044376608779) (lf 17044376608779)) (node (lf 516153) (lf 1157540564901183538) (lf 516153) (lf 516153)) (lf 1810593) (lf 3342715)) (node (node (lf 161631833538599) (lf 9371927887421373104206) (lf 161631833538599) (lf 161631833538599)) (node (lf 61028197556295) (lf 11140382728) (lf 61028197556295) (lf 61028197556295)) (lf 1684412239320891446) (lf 7527172381168909221904)) (node (node (lf 16174686383) (lf 747686058359308302) (lf 16174686383) (lf 16174686383)) (node (lf 16443482325) (lf 13556596756) (lf 16443482325) (lf 16443482325)) (lf 2105593) (lf 7526983236581629083676))) (node (node (node (lf 927837191354318991) (lf 9371783745845017919518) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 105015911276715) (lf 15972810785) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241820701) (lf 130855440597066) (lf 6241820701) (lf 6241820701)) (lf 3293511)) (node (node (lf 119859250970779) (lf 8043618185729653817398) (lf 119859250970779) (lf 119859250970779)) (node (lf 2105521) (lf 141303620354118) (lf 2105521) (lf 2105521)) (lf 1958125) (lf 6862873421732043227152)) (node (node (lf 1400875) (lf 9372081028500401651824) (lf 1400875) (lf 1400875)) (node (lf 122609439662223) (lf 163852) (lf 122609439662223) (lf 122609439662223)) (lf 1153058410180837560) (lf 7526974227183351070744)) (node (node (lf 12483739827) (lf 1157562552718147598) (lf 12483739827) (lf 12483739827)) (node (lf 122609976631495) (lf 115458787917846) (lf 122609976631495) (lf 122609976631495)) (lf 3178761) (lf 6862972507520915324956))) (node (node (node (lf 1243039680132481045) (lf 9371729708147047514152) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8389107771) (lf 909818394999078950) (lf 8389107771) (lf 8389107771)) (node (lf 8523604059) (lf 16779214970) (lf 8523604059) (lf 8523604059)) (lf 3539285)) (node (node (lf 34636696870935) (lf 9150512904345811009594) (lf 34636696870935) (lf 34636696870935)) (node (lf 14362935495) (lf 129756466258002) (lf 14362935495) (lf 14362935495)) (lf 139104127393965) (lf 7379400270195359711248)) (node (node (lf 34637770743847) (lf 108862456250376) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027448521) (lf 16778215436) (lf 14027448521) (lf 14027448521)) (lf 1144052860663316666) (lf 6715371531134182948888)) (node (node (lf 101717107957911) (lf 130852689133588) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401625) (lf 130852219371546) (lf 5973401625) (lf 5973401625)) (lf 3293463) (lf 7600977378459460927516))))) (node (node (node (node (node (lf 22541666230281) (lf 9371909845535072895004) (lf 22541666230281) (lf 22541666230281)) (node (lf 100617327796375) (lf 1157533965952270358) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384981) (lf 7453376403172240179226) (lf 14564384981) (lf 14564384981)) (lf 3522841)) (node (node (lf 47832447000599) (lf 8855274917277769089064) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107741) (lf 1071947981584711718) (lf 8389107741) (lf 8389107741)) (node (lf 8523604047) (lf 1062958374851231782) (lf 8523604047) (lf 8523604047)) (lf 3440993)) (node (node (lf 34636696838159) (lf 9298122885732774887482) (lf 34636696838159) (lf 34636696838159)) (node (lf 14027399367) (lf 1108000967859552338) (lf 14027399367) (lf 14027399367)) (lf 62129856700463) (lf 9150287701274697891856)) (node (node (lf 61026049777679) (lf 141303216979976) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948553) (lf 909820588183601164) (lf 16174948553) (lf 16174948553)) (lf 1711438235534327868) (lf 7527046284777389129752))) (node (node (node (lf 5033385995) (lf 7527046288075924013086) (lf 5033385995) (lf 5033385995)) (node (lf 3825541145) (lf 1157536165243994138) (lf 3825541145) (lf 3825541145)) (node (lf 67626072694811) (lf 137450094542886) (lf 67626072694811) (lf 67626072694811)) (lf 3326247)) (node (node (lf 31337759301641) (lf 9372026945722454507560) (lf 31337759301641) (lf 31337759301641)) (node (lf 8523341855) (lf 1071950180607967274) (lf 8523341855) (lf 8523341855)) (lf 1056857) (lf 3342711)) (node (node (lf 270365) (lf 9298239987019668127816) (lf 270365) (lf 270365)) (node (lf 12249052440094493458444) (lf 141303754948726) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 139104933028053) (lf 7600833256674315042832)) (node (node (lf 8781505959783715651726) (lf 115459526115340) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 51132995624981) (lf 16375726094) (lf 51132995624981) (lf 51132995624981)) (lf 9445881521099734106302) (lf 8043744270026546003992))) (node (node (node (lf 25840603750411) (lf 9150404802561591132190) (lf 25840603750411) (lf 25840603750411)) (node (lf 67624193450035) (lf 11946434610) (lf 67624193450035) (lf 67624193450035)) (node (lf 8191345281055680184474) (lf 135251876560946) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3350935)) (node (node (lf 50029859659787) (lf 8855364992568851546158) (lf 50029859659787) (lf 50029859659787)) (node (lf 1564849) (lf 1157560356110778418) (lf 1564849) (lf 1564849)) (lf 1712289) (lf 3506557)) (node (node (lf 12215238823) (lf 9372081009808703979598) (lf 12215238823) (lf 12215238823)) (node (lf 100949364644900102929432590) (lf 14093533192) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140204310192311) (lf 9371864802941729341456)) (node (node (lf 8855234388183685070992) (lf 909815644944941070) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 47834326425623) (lf 16509747220) (lf 47834326425623) (lf 47834326425623)) (lf 3227907) (lf 8855148809891132719132))) (node (node (node (lf 82209907429036952849072140) (lf 7896134291938117009438) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 138001260109979) (lf 16509747233) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980353243) (lf 130855977467986) (lf 16980353243) (lf 16980353243)) (lf 3293515)) (node (node (lf 33537051025421) (lf 9150548930943806783542) (lf 33537051025421) (lf 33537051025421)) (node (lf 1745097) (lf 945866983227408458) (lf 1745097) (lf 1745097)) (lf 1958091) (lf 7895891089861657165840)) (node (node (lf 12550791339) (lf 1319041) (lf 12550791339) (lf 12550791339)) (node (lf 8781587041621250719886) (lf 909811792090447884) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 69827243499579) (lf 9297861658262689251352)) (node (node (lf 103366442524850) (lf 1056788) (lf 103366442524850) (lf 103366442524850)) (node (lf 135804116164759) (lf 137449020801046) (lf 135804116164759) (lf 135804116164759)) (lf 3244301) (lf 6863008536317934354460)))) (node (node (node (node (lf 1188972293469110281) (lf 9371927859933582409756) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 135802505322663) (lf 129753177833494) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368585) (lf 9076743924857162055706) (lf 14564368585) (lf 14564368585)) (lf 3326235)) (node (node (lf 1252047979033067543) (lf 7600959370658021179432) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16980091067) (lf 1107976778603741222) (lf 16980091067) (lf 16980091067)) (node (lf 14967070927) (lf 9224281872839343685702) (lf 14967070927) (lf 14967070927)) (lf 3539297)) (node (node (lf 87421577519247) (lf 9298140900131284402234) (lf 87421577519247) (lf 87421577519247)) (node (lf 12175256455500821782538) (lf 130857722716270) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 1648386740299874350) (lf 6420178585559972954128)) (node (node (lf 97318524477583) (lf 10804690956) (lf 97318524477583) (lf 97318524477583)) (node (lf 1522266157846528083) (lf 9529622542) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 139104664527069) (lf 8855211858086892765208))) (node (node (node (lf 42333143932939) (lf 6862972508620426952734) (lf 42333143932939) (lf 42333143932939)) (node (lf 12416639129) (lf 141303083122714) (lf 12416639129) (lf 12416639129)) (node (lf 121510733439131) (lf 115460130095146) (lf 121510733439131) (lf 121510733439131)) (lf 3309867)) (node (node (lf 84628054252200188107210760) (lf 8043618180232095678508) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325179) (lf 1107978977626996778) (lf 17114325179) (lf 17114325179)) (lf 1827033) (lf 3506553)) (node (node (lf 1319069) (lf 9372062994310682837068) (lf 1319069) (lf 1319069)) (node (lf 15906513101) (lf 1157562559697469558) (lf 15906513101) (lf 15906513101)) (lf 138555110105300) (lf 6715398548333900709904)) (node (node (lf 3288703017) (lf 130852689133580) (lf 3288703017) (lf 3288703017)) (node (lf 1531274456747122708) (lf 134156257443854) (lf 1531274456747122708) (lf 1531274456747122708)) (lf 2105473) (lf 9371909843336049639448))) (node (node (node (lf 9961593097067841052682) (lf 7600896314765679738910) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 67623924949035) (lf 17248600134) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956382669815962) (lf 15839313990) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3473729)) (node (node (lf 10404369013426366930954) (lf 9371909855430677545006) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1548465) (lf 945864784204152902) (lf 1548465) (lf 1548465)) (lf 925737) (lf 3408255)) (node (node (lf 2751782921) (lf 9372062999808240975958) (lf 2751782921) (lf 2751782921)) (node (lf 114912858267791) (lf 16509747208) (lf 114912858267791) (lf 114912858267791)) (lf 136356019486902) (lf 9372026932528314974224)) (node (node (lf 168229171789875) (lf 129753177767950) (lf 168229171789875) (lf 168229171789875)) (node (lf 103367511432038939215151126) (lf 84672461881366) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326211) (lf 6862945485923151052828))) (node (node (node (lf 114359947894926) (lf 8855401012569777553438) (lf 114359947894926) (lf 114359947894926)) (node (lf 9224227824150620029082) (lf 17249026170) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832803997) (lf 1999084) (lf 14832803997) (lf 14832803997)) (lf 3195219)) (node (node (lf 85837127663781805736280076) (lf 9372062982216054931510) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 47834058006599) (lf 1157555959674814538) (lf 47834058006599) (lf 47834058006599)) (lf 1663147) (lf 5829873768000938803216)) (node (node (lf 1351112876781576204) (lf 88520215609352) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 5436465229) (lf 13288128524) (lf 5436465229) (lf 5436465229)) (lf 140204713140443) (lf 6420178589958019465240)) (node (node (lf 30239992635415) (lf 93469293232148) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571270) (lf 91269800181786) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3440913) (lf 7822257242551085383708)))) (node (node (node (node (lf 1006739467) (lf 6715371534432717832222) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651925142) (lf 10805788698) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711884953) (lf 97867675353126) (lf 16711884953) (lf 16711884953)) (lf 3408159)) (node (node (lf 117658348617879) (lf 8855364989270316662824) (lf 117658348617879) (lf 117658348617879)) (node (lf 16980091037) (lf 801734202965245994) (lf 16980091037) (lf 16980091037)) (lf 17114587351) (lf 3285391)) (node (node (lf 122606218043535) (lf 9298276008120105762874) (lf 122606218043535) (lf 122606218043535)) (node (lf 120410416455883) (lf 141303754883190) (lf 120410416455883) (lf 120410416455883)) (lf 17114718415) (lf 7600770206279531741200)) (node (node (lf 131403384971431) (lf 1318924) (lf 131403384971431) (lf 131403384971431)) (node (lf 120410953392339) (lf 91268994875406) (lf 120410953392339) (lf 120410953392339)) (lf 9445872510601273245884) (lf 7896017195049270280216))) (node (node (node (lf 42334217805837) (lf 8043564129339985739806) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622837) (lf 1125988427864424474) (lf 16711622837) (lf 16711622837)) (node (lf 138003676356819) (lf 135251339690026) (lf 138003676356819) (lf 138003676356819)) (lf 3506479)) (node (node (lf 972878685320454294) (lf 8043618181331607306286) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819226783) (lf 909824992068845618) (lf 12819226783) (lf 12819226783)) (lf 1810649) (lf 3244411)) (node (node (lf 30239724216359) (lf 8855419053356566134862) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535523139655) (lf 10066509832) (lf 44535523139655) (lf 44535523139655)) (lf 2023543) (lf 8855220860888101011472)) (node (node (lf 11879702701) (lf 725162012908371982) (lf 11879702701) (lf 11879702701)) (node (lf 134705007206611) (lf 11408850964) (lf 134705007206611) (lf 134705007206611)) (lf 1056881) (lf 6420178592157042720796))) (node (node (node (lf 95668115996815) (lf 8855274911780210950174) (lf 95668115996815) (lf 95668115996815)) (node (lf 103916399648923) (lf 14093918290) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241869853) (lf 137452242026566) (lf 6241869853) (lf 6241869853)) (lf 3211591)) (node (node (lf 119857371906203) (lf 9372062977818008420398) (lf 119857371906203) (lf 119857371906203)) (node (lf 1515681) (lf 1071965573770756166) (lf 1515681) (lf 1515681)) (lf 8121098281) (lf 5829855753602429288464)) (node (node (lf 12349415590) (lf 9372063002007264231514) (lf 12349415590) (lf 12349415590)) (node (lf 122609439694991) (lf 9529573388) (lf 122609439694991) (lf 122609439694991)) (lf 13872528070710259286072) (lf 6420169582758764707864)) (node (node (lf 102266796671155) (lf 1107974028549603342) (lf 102266796671155) (lf 102266796671155)) (node (lf 135804250415303) (lf 97866601611286) (lf 135804250415303) (lf 135804250415303)) (lf 3482023) (lf 7600833263271384809500))) (node (node (node (lf 46732801155093) (lf 9298140884738121613342) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094124085) (lf 1157522971909570598) (lf 4094124085) (lf 4094124085)) (node (lf 9298154428528259072156) (lf 135255903092846) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3342675)) (node (node (lf 120958896832669) (lf 8043699252721969889338) (lf 120958896832669) (lf 120958896832669)) (node (lf 179226167328839) (lf 1157560357721391178) (lf 179226167328839) (lf 179226167328839)) (lf 139104396091597) (lf 6641530507245635469328)) (node (node (lf 129754989961386) (lf 91270269943816) (lf 129754989961386) (lf 129754989961386)) (node (lf 5436416017) (lf 15972810764) (lf 5436416017) (lf 5436416017)) (lf 17114816699) (lf 8043492068447412797464)) (node (node (lf 93696104730989123407855638) (lf 111061479538708) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 111061009776666) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3277077) (lf 9297996768450533867548)))) (node (node (node (node (lf 1812062219) (lf 8855193846986918133790) (lf 1812062219) (lf 1812062219)) (node (lf 3825655833) (lf 801729254693158938) (lf 3825655833) (lf 3825655833)) (node (lf 52232909840411) (lf 15839051814) (lf 52232909840411) (lf 52232909840411)) (lf 3211559)) (node (node (lf 1253401) (lf 9371909852132142661672) (lf 1253401) (lf 1253401)) (node (lf 8523341883) (lf 1157536166317735978) (lf 8523341883) (lf 8523341883)) (lf 17114587295) (lf 3211639)) (node (node (lf 8191210140627843104910) (lf 9298086864632337252424) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1679437) (lf 1108016361022341230) (lf 1679437) (lf 1679437)) (lf 132507191877809) (lf 7527028265980833103888)) (node (node (lf 131403384938639) (lf 141298653020172) (lf 131403384938639) (lf 131403384938639)) (node (lf 14631469267) (lf 111060204470286) (lf 14631469267) (lf 14631469267)) (lf 115457138711704186097745982) (lf 8043618169236979400728))) (node (node (node (lf 1171471) (lf 6863008537417445982238) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 11409825834) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 115460666966066) (lf 120410684874907) (lf 120410684874907)) (lf 3326259)) (node (node (lf 32437673631771) (lf 8855337970971087274030) (lf 32437673631771) (lf 32437673631771)) (node (lf 516145) (lf 129754318774322) (lf 516145) (lf 516145)) (lf 1777873) (lf 3375485)) (node (node (lf 100617059377319) (lf 9150666037728258162766) (lf 100617059377319) (lf 100617059377319)) (node (lf 43435743043599) (lf 11408850952) (lf 43435743043599) (lf 43435743043599)) (lf 1684415537855774774) (lf 7600959357463881646096)) (node (node (lf 11879686313) (lf 765700456868823054) (lf 11879686313) (lf 11879686313)) (node (lf 1761367) (lf 14093533204) (lf 1761367) (lf 1761367)) (lf 2105585) (lf 7600770212876601507868))) (node (node (node (lf 113261375897743) (lf 7600959365160463040542) (lf 113261375897743) (lf 113261375897743)) (node (lf 105015911276699) (lf 15972966510) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241755165) (lf 16376217674) (lf 6241755165) (lf 6241755165)) (lf 3342663)) (node (node (lf 1286173) (lf 9297996782744185028662) (lf 1286173) (lf 1286173)) (node (lf 2105505) (lf 1107994370789785670) (lf 2105505) (lf 2105505)) (lf 2056429) (lf 7379382255796850196496)) (node (node (lf 1342097980676988938) (lf 9372081032898448162936) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 131405532684431) (lf 10066509836) (lf 131405532684431) (lf 131405532684431)) (lf 2056315) (lf 7822122132363240767512)) (node (node (lf 1482805) (lf 88520752545812) (lf 1482805) (lf 1482805)) (node (lf 135804653068499) (lf 15838920726) (lf 135804653068499) (lf 135804653068499)) (lf 3211529) (lf 7527055294175667142684))) (node (node (node (lf 1243039680132513813) (lf 7896026211044618059816) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4094074925) (lf 1157536166049300518) (lf 4094074925) (lf 4094074925)) (node (lf 6376087583) (lf 137455463252086) (lf 6376087583) (lf 6376087583)) (lf 3424599)) (node (node (lf 52228882915351) (lf 9298086856935755857978) (lf 52228882915351) (lf 52228882915351)) (node (lf 14362984647) (lf 141303083581522) (lf 14362984647) (lf 14362984647)) (lf 1135039063399170220) (lf 7526974222785304559632)) (node (node (lf 25841409253391) (lf 111061479538696) (lf 25841409253391) (lf 25841409253391)) (node (lf 16174948559) (lf 765703198936973324) (lf 16174948559) (lf 16174948559)) (lf 2072701) (lf 7895963151853741735960)) (node (node (lf 101717107859607) (lf 135250735710228) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385289) (lf 16375824410) (lf 5973385289) (lf 5973385289)) (lf 3326231) (lf 8043699236229295472668))))) (node (node (node (node (node (lf 40133852274697) (lf 8855419025868775440412) (lf 40133852274697) (lf 40133852274697)) (node (lf 135801968418983) (lf 909815645481811990) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564384969) (lf 7748524308352129875994) (lf 14564384969) (lf 14564384969)) (lf 3244315)) (node (node (lf 47832447049751) (lf 9150422822457658785832) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107381) (lf 1157555957258895398) (lf 12685107381) (lf 12685107381)) (node (lf 6375989279) (lf 7453286339975785627690) (lf 6375989279) (lf 6375989279)) (lf 3473761)) (node (node (lf 52228882882575) (lf 9371909862027747311674) (lf 52228882882575) (lf 52228882882575)) (node (lf 14564270279) (lf 1157560358258262098) (lf 14564270279) (lf 14564270279)) (lf 69826438094895) (lf 9371648630159615164432)) (node (node (lf 91277957943850287122169870) (lf 135250735710216) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027399313) (lf 1125993373518610444) (lf 14027399313) (lf 14027399313)) (lf 139105067245789) (lf 7822194189957278826520))) (node (node (node (lf 5033517067) (lf 7600833264370896437278) (lf 5033517067) (lf 5033517067)) (node (lf 8120639513) (lf 945844442769276954) (lf 8120639513) (lf 8120639513)) (node (lf 67626072629275) (lf 97867943788586) (lf 67626072629275) (lf 67626072629275)) (lf 3195179)) (node (node (lf 31337759285257) (lf 9372062974519473537064) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819325111) (lf 1157555957527330858) (lf 12819325111) (lf 12819325111)) (lf 729121) (lf 3408249)) (node (node (lf 270361) (lf 9372026963314640552008) (lf 270361) (lf 270361)) (node (lf 14027432139) (lf 137455329353850) (lf 14027432139) (lf 14027432139)) (lf 139104933028021) (lf 7895981161854204739600)) (node (node (lf 8781505959783715618958) (lf 141301337702412) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1531274456747122770) (lf 135249460641806) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 9445881521099733975230) (lf 8855401009271242670104))) (node (node (node (lf 43432789794827) (lf 9371765731446508404766) (lf 43432789794827) (lf 43432789794827)) (node (lf 34638576050203) (lf 13288128545) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675162) (lf 137450899849266) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3375425)) (node (node (lf 50031738740763) (lf 9150512897748741242926) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564833) (lf 1157562555134066738) (lf 1564833) (lf 1564833)) (lf 9445732885817342951584) (lf 3539325)) (node (node (lf 1384489) (lf 9372026969911710318676) (lf 1384489) (lf 1384489)) (node (lf 114912858300615) (lf 1933320) (lf 114912858300615) (lf 114912858300615)) (lf 139654621749462) (lf 7896134284241535614992)) (node (node (lf 1466419) (lf 1157536164438687758) (lf 1466419) (lf 1466419)) (node (lf 65426781003799) (lf 16778215444) (lf 65426781003799) (lf 65426781003799)) (lf 3260675) (lf 9150296715071022415900))) (node (node (node (lf 82209907429036952849072136) (lf 8043708244528061857822) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 138001260044443) (lf 16509837430) (lf 138001260044443) (lf 138001260044443)) (node (lf 14832853149) (lf 135254024044626) (lf 14832853149) (lf 14832853149)) (lf 3342667)) (node (node (lf 51129237069837) (lf 9371909859828724056118) (lf 51129237069837) (lf 51129237069837)) (node (lf 1745101) (lf 1157540566511796298) (lf 1745101) (lf 1745101)) (lf 1958059) (lf 8043465042451602014224)) (node (node (lf 102266259734699) (lf 137449759055994) (lf 102266259734699) (lf 102266259734699)) (node (lf 8781650092566125297806) (lf 11140382732) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1702428837122097210) (lf 9371648634557661675544)) (node (node (lf 134153036562613) (lf 2105364) (lf 134153036562613) (lf 134153036562613)) (node (lf 135804653068487) (lf 7453250300183650320406) (lf 135804653068487) (lf 135804653068487)) (lf 3211535) (lf 8043600157037493141532)))) (node (node (node (node (lf 1188989885655154697) (lf 9372026939125384740892) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 135801968320663) (lf 1157555956185153558) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885013) (lf 1108019659087462426) (lf 16711885013) (lf 16711885013)) (lf 3391773)) (node (node (lf 1252047979033116695) (lf 9371846801737359360040) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685058221) (lf 1157560355305472038) (lf 12685058221) (lf 12685058221)) (node (lf 17114587355) (lf 9224317901636362715206) (lf 17114587355) (lf 17114587355)) (lf 3211631)) (node (node (lf 122606218076311) (lf 9371927876426256826426) (lf 122606218076311) (lf 122606218076311)) (node (lf 1486230763086635018) (lf 141303218012270) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 140203907735759) (lf 6862900443329807499280)) (node (node (lf 131403519221927) (lf 17247141900) (lf 131403519221927) (lf 131403519221927)) (node (lf 185823237144659) (lf 82472901722126) (lf 185823237144659) (lf 185823237144659)) (lf 9445872513900345131196) (lf 9371720692151699734552))) (node (node (node (lf 24740957921293) (lf 7379481342685233922078) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622839) (lf 1071945232335880218) (lf 16711622839) (lf 16711622839)) (node (lf 121510733373595) (lf 15839084586) (lf 121510733373595) (lf 121510733373595)) (lf 3326251)) (node (node (lf 84628054252200188107194376) (lf 7600977387255553949740) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819292335) (lf 1157560355573907498) (lf 12819292335) (lf 12819292335)) (lf 1827025) (lf 3539321)) (node (node (lf 1319065) (lf 8043744299713359953998) (lf 1319065) (lf 1319065)) (node (lf 15906611405) (lf 98312) (lf 15906611405) (lf 15906611405)) (lf 138555110105268) (lf 7379481334988652527632)) (node (node (lf 3288702993) (lf 135250735710220) (lf 3288702993) (lf 3288702993)) (node (lf 14564368595) (lf 10334978068) (lf 14564368595) (lf 14564368595)) (lf 1056895) (lf 9372026936926361485336))) (node (node (node (lf 9961593105863934074890) (lf 7822257243650597011486) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 67623924949019) (lf 13557309514) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241869909) (lf 130855172161606) (lf 6241869909) (lf 6241869909)) (lf 3506497)) (node (node (lf 10404369013426501148682) (lf 8855419035764380090414) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1548449) (lf 1157540566243360838) (lf 1548449) (lf 1548449)) (lf 991305) (lf 3506559)) (node (node (lf 101166882300070) (lf 9150666044325327929434) (lf 101166882300070) (lf 101166882300070)) (node (lf 131405666967695) (lf 16778215432) (lf 131405666967695) (lf 131405666967695)) (lf 1144050661371592886) (lf 5829873772398985314328)) (node (node (lf 168229171806259) (lf 1071945231530573838) (lf 168229171806259) (lf 168229171806259)) (node (lf 119311441748167) (lf 9076491721079005593622) (lf 119311441748167) (lf 119311441748167)) (lf 3350935) (lf 7379454319987958022172))) (node (node (node (lf 114361021759633) (lf 9371909846634584522782) (lf 114361021759633) (lf 114361021759633)) (node (lf 9224227824150619963546) (lf 765703206922960934) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353229) (lf 16510713974) (lf 16980353229) (lf 16980353229)) (lf 3227987)) (node (node (lf 85837127663781805736230924) (lf 8043681238323460374586) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1468220762757857351) (lf 134153975898186) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1126030764565676202) (lf 6198808649475800924176)) (node (node (lf 103365905588394) (lf 17247141896) (lf 103365905588394) (lf 103365905588394)) (node (lf 5436465169) (lf 13556596748) (lf 5436465169) (lf 5436465169)) (lf 16980599003) (lf 6862900447727854010392)) (node (node (lf 65424633258023) (lf 141298653020180) (lf 65424633258023) (lf 65424633258023)) (node (lf 8191327264458147414166) (lf 93468823470106) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3457297) (lf 8043618171436002656284)))) (node (node (node (node (lf 1812045835) (lf 7379454321087469649950) (lf 1812045835) (lf 1812045835)) (node (lf 9076626847213796245654) (lf 747686059164614682) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 108862791794726) (lf 1794139) (lf 1794139)) (lf 3490079)) (node (node (lf 963870386419859607) (lf 9150512894450206359592) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228341815) (lf 1157522972178006058) (lf 4228341815) (lf 4228341815)) (lf 14967038111) (lf 3309935)) (node (node (lf 7010483411371519295630) (lf 9372062984415078187066) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14698520779) (lf 137454792482938) (lf 14698520779) (lf 14698520779)) (lf 17114718383) (lf 7895918111459421437968)) (node (node (lf 131403384971407) (lf 2105356) (lf 131403384971407) (lf 131403384971407)) (node (lf 119861130461395) (lf 93468018163726) (lf 119861130461395) (lf 119861130461395)) (lf 2089087) (lf 7600878297068635340824))) (node (node (node (lf 9887652997286160605194) (lf 8855220868584682405918) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 12416524441) (lf 1157562553523453978) (lf 12416524441) (lf 12416524441)) (node (lf 122610245066907) (lf 137450362978346) (lf 122610245066907) (lf 122610245066907)) (lf 3195187)) (node (node (lf 118759605141657) (lf 9297996778346138517550) (lf 118759605141657) (lf 118759605141657)) (node (lf 17114325167) (lf 1157536166854606898) (lf 17114325167) (lf 17114325167)) (lf 1810641) (lf 3277179)) (node (node (lf 161631296618535) (lf 9150566958536455831630) (lf 161631296618535) (lf 161631296618535)) (node (lf 61028331806795) (lf 10334978056) (lf 61028331806795) (lf 61028331806795)) (lf 69827109511255) (lf 7527091316375616405520)) (node (node (lf 11879702697) (lf 725164211931660302) (lf 11879702697) (lf 11879702697)) (node (lf 16443416787) (lf 11945787412) (lf 16443416787) (lf 16443416787)) (lf 2105599) (lf 6641539521041959993372))) (node (node (node (lf 113260302041231) (lf 9150422816960100646942) (lf 113260302041231) (lf 113260302041231)) (node (lf 138001394393267) (lf 17248698450) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241820749) (lf 115462277578826) (lf 6241820749) (lf 6241820749)) (lf 3227975)) (node (node (lf 981886983952629915) (lf 8043618184630142189620) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105529) (lf 1157555959406379078) (lf 2105529) (lf 2105529)) (lf 7583899689) (lf 6346364587667236257808)) (node (node (lf 101166882300070) (lf 9298276037806919712880) (lf 101166882300070) (lf 101166882300070)) (node (lf 131405532717199) (lf 765690004797243404) (lf 131405532717199) (lf 131405532717199)) (lf 9445854497302812229816) (lf 6862891440528599253016)) (node (node (lf 12215287987) (lf 1157560353694859278) (lf 12215287987) (lf 12215287987)) (node (lf 119311441649815) (lf 108861718052886) (lf 119311441649815) (lf 119311441649815)) (lf 3514795) (lf 9297933718055750565916))) (node (node (node (lf 46732801187861) (lf 9371927861033094037534) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124077) (lf 891803996489564198) (lf 4094124077) (lf 4094124077)) (node (lf 6376087639) (lf 137454926381166) (lf 6376087639) (lf 6376087639)) (lf 3391829)) (node (node (lf 1302559) (lf 8043708259921224646714) (lf 1302559) (lf 1302559)) (node (lf 118211393167559) (lf 1126010968322555978) (lf 118211393167559) (lf 118211393167559)) (lf 139104396091565) (lf 6715317483540607893520)) (node (node (lf 129754989985965) (lf 93469293232136) (lf 129754989985965) (lf 129754989985965)) (node (lf 7583965201) (lf 1998860) (lf 7583965201) (lf 7583965201)) (lf 140204578660539) (lf 8855148807692109463576)) (node (node (lf 93696104730989123407757334) (lf 115459526115348) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798001593970114710) (lf 115459056353306) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211543) (lf 9371783744745506291740)))) (node (node (node (node (lf 2885804043) (lf 9371702681051725103134) (lf 2885804043) (lf 2885804043)) (node (lf 3825639465) (lf 1157522971104264218) (lf 3825639465) (lf 3825639465)) (node (lf 67626341195803) (lf 130853024677926) (lf 67626341195803) (lf 67626341195803)) (lf 3227943)) (node (node (lf 13745439023113) (lf 9298140890235679752232) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309023) (lf 945849391041364010) (lf 4228309023) (lf 4228309023)) (lf 778329) (lf 3252619)) (node (node (lf 8191210140627843072142) (lf 9371873840927309676616) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 44535388921869) (lf 1157560360137310318) (lf 44535388921869) (lf 44535388921869)) (lf 9445818464107209818288) (lf 6420241635954756255760)) (node (node (lf 7010555477762724118670) (lf 97867339808780) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14631485651) (lf 115458251046926) (lf 14631485651) (lf 14631485651)) (lf 115457138711701987074490430) (lf 9371783742546483036184))) (node (node (node (lf 25840603766799) (lf 7600878300367170224158) (lf 25840603766799) (lf 25840603766799)) (node (lf 67624059232307) (lf 17248370730) (lf 67624059232307) (lf 67624059232307)) (node (lf 138003407855771) (lf 15839150130) (lf 138003407855771) (lf 138003407855771)) (lf 3391797)) (node (node (lf 50029859676187) (lf 9371846805035894243374) (lf 50029859676187) (lf 50029859676187)) (node (lf 96718788214909369626001440) (lf 1157555958064201778) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 2105561) (lf 3391869)) (node (node (lf 100067236446375) (lf 9298239990318203011150) (lf 100067236446375) (lf 100067236446375)) (node (lf 61029271330891) (lf 11945787400) (lf 61029271330891) (lf 61029271330891)) (lf 140204444672215) (lf 7600977371862391160848)) (node (node (lf 11879653521) (lf 801729253887852558) (lf 11879653521) (lf 11879653521)) (node (lf 48934106587159) (lf 1933332) (lf 48934106587159) (lf 48934106587159)) (lf 3162371) (lf 7822131141761518780444))) (node (node (node (lf 1187857) (lf 8043681222930297585694) (lf 1187857) (lf 1187857)) (node (lf 138001528610995) (lf 17248927854) (lf 138001528610995) (lf 138001528610995)) (node (lf 8389369885) (lf 135253487173706) (lf 8389369885) (lf 8389369885)) (lf 3195211)) (node (node (lf 15944730714125) (lf 7896134305132256542774) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445588753034933305504) (lf 1157560357452955718) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1941707) (lf 7526956208386795044880)) (node (node (lf 1342104577746755594) (lf 10805583884) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 131406606491791) (lf 10334978060) (lf 131406606491791) (lf 131406606491791)) (lf 69827377979483) (lf 7895909108658213191704)) (node (node (lf 11363464596172608782356) (lf 88521021014036) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 122609976631447) (lf 130851950936086) (lf 122609976631447) (lf 122609976631447)) (lf 3293449) (lf 7600842270470639566876))) (node (node (node (lf 1237015) (lf 7379535391378320605224) (lf 1237015) (lf 1237015)) (node (lf 4094074909) (lf 945847192018108454) (lf 4094074909) (lf 4094074909)) (node (lf 6376054863) (lf 7453250308979743342630) (lf 6376054863) (lf 6376054863)) (lf 3318163)) (node (node (lf 34636696870927) (lf 9371873833230728282170) (lf 34636696870927) (lf 34636696870927)) (node (lf 1646665) (lf 1071972170840522834) (lf 1646665) (lf 1646665)) (lf 1957999) (lf 7600761199080276983824)) (node (node (lf 61026049810471) (lf 115459526115336) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027448465) (lf 909818389160312844) (lf 14027448465) (lf 14027448465)) (lf 1711438235534573660) (lf 8043537104443686584344)) (node (node (lf 135802102669479) (lf 137449758998548) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385241) (lf 135250265948186) (lf 5973385241) (lf 5973385241)) (lf 3408153) (lf 8043735265026314502172))))) (node (node (node (node (node (lf 40134926016521) (lf 9150566931048665137180) (lf 40134926016521) (lf 40134926016521)) (node (lf 135801968418967) (lf 1157536164975558678) (lf 135801968418967) (lf 135801968418967)) (node (lf 16711885015) (lf 9076689881661633511450) (lf 16711885015) (lf 16711885015)) (lf 3277083)) (node (node (lf 1252030385236410391) (lf 9297996775047603634216) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12685107373) (lf 134151559979046) (lf 12685107373) (lf 12685107373)) (node (lf 8523603999) (lf 7453376411968333201450) (lf 8523603999) (lf 8523603999)) (lf 3490145)) (node (node (lf 86441664369572614550798350) (lf 8855419042361449857082) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 118761216090310) (lf 1126015366369067090) (lf 118761216090310) (lf 118761216090310)) (lf 1648386740367253550) (lf 6198817656675055681552)) (node (node (lf 91277957943850287122137102) (lf 137449758998536) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16174948497) (lf 909824986230177804) (lf 16174948497) (lf 16174948497)) (lf 139105067245757) (lf 7895981166252251250712))) (node (node (node (lf 15944059559947) (lf 8043555122140730982430) (lf 15944059559947) (lf 15944059559947)) (node (lf 12416639157) (lf 1157540563290570778) (lf 12416639157) (lf 12416639157)) (node (lf 121510733439179) (lf 108863060230186) (lf 121510733439179) (lf 121510733439179)) (lf 3244331)) (node (node (lf 48929945329673) (lf 9372080988917983051816) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819325103) (lf 134151828414506) (lf 12819325103) (lf 12819325103)) (lf 106390194915959185433296928) (lf 3424633)) (node (node (lf 270353) (lf 9372062992111659581512) (lf 270353) (lf 270353)) (node (lf 14832738507) (lf 141304023384186) (lf 14832738507) (lf 14832738507)) (lf 136905641074869) (lf 9150359758868735950864)) (node (node (lf 8781505959233624260750) (lf 15839010828) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544200349672429731860) (lf 137448483930126) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 9445881521099197104318) (lf 9150548914451132366872))) (node (node (node (lf 43433863536651) (lf 7379535385880762466334) (lf 43433863536651) (lf 43433863536651)) (node (lf 67624193450011) (lf 13288874054) (lf 67624193450011) (lf 67624193450011)) (node (lf 9224371956933029609626) (lf 111063962566726) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3408193)) (node (node (lf 10404224882845128286218) (lf 9298086850338686091310) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 2105535) (lf 909835987185123398) (lf 2105535) (lf 2105535)) (lf 991345) (lf 3359103)) (node (node (lf 26940786663433) (lf 9298140915524447191126) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912858300559) (lf 15972810760) (lf 114912858300559) (lf 114912858300559)) (lf 139654621749430) (lf 8043708236831480463376)) (node (node (lf 32439284441139) (lf 945844441963970574) (lf 32439284441139) (lf 32439284441139)) (node (lf 52232641372183) (lf 909820588183601172) (lf 52232641372183) (lf 52232641372183)) (lf 3293443) (lf 9297870667660967264284))) (node (node (node (lf 82209907429036952849055752) (lf 8043735266125826129950) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 7010609527555859234970) (lf 17248993398) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14832804045) (lf 137453047332946) (lf 14832804045) (lf 14832804045)) (lf 3391821)) (node (node (lf 51131384569883) (lf 9298140897932261146678) (lf 51131384569883) (lf 51131384569883)) (node (lf 14228750536) (lf 141303083515978) (lf 14228750536) (lf 14228750536)) (lf 2056395) (lf 8855121781696298680336)) (node (node (lf 1417261) (lf 10804625416) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125265038) (lf 11408850956) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1702429936633724986) (lf 6198817661073102192664)) (node (node (lf 1499191) (lf 91270269943828) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 9224173760060007530518) (lf 122609976533143) (lf 122609976533143)) (lf 3244303) (lf 7527109337371195686940)))) (node (node (node (node (lf 1188989886728896521) (lf 6346436652957855711262) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 7010591510958326464662) (lf 1157560354231730198) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368537) (lf 9224480007033692536858) (lf 14564368537) (lf 14564368537)) (lf 3490077)) (node (node (lf 118209782210711) (lf 9371864816135868874792) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058205) (lf 1125991177113255974) (lf 12685058205) (lf 12685058205)) (lf 14967070879) (lf 3244399)) (node (node (lf 105014032031887) (lf 9150666026733141884986) (lf 105014032031887) (lf 105014032031887)) (node (lf 1486237360156401674) (lf 17248977132) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 140203907735727) (lf 7379409277394614468624)) (node (node (lf 131403519221903) (lf 88520752545804) (lf 131403519221903) (lf 131403519221903)) (node (lf 185823505580115) (lf 84671925010446) (lf 185823505580115) (lf 185823505580115)) (lf 9445872513900345000124) (lf 7895990173451506008088))) (node (node (node (lf 42333143965709) (lf 7600842271570151194654) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416622761) (lf 134151224377370) (lf 12416622761) (lf 12416622761)) (node (lf 138003542139035) (lf 130853293113386) (lf 138003542139035) (lf 138003542139035)) (lf 3457325)) (node (node (lf 101165808427158) (lf 7600878309163263246382) (lf 101165808427158) (lf 101165808427158)) (node (lf 12819292319) (lf 1157562554597195818) (lf 12819292319) (lf 12819292319)) (lf 2105567) (lf 3187075)) (node (node (lf 1319057) (lf 9298122896727891165262) (lf 1319057) (lf 1319057)) (node (lf 1062970472298815690) (lf 9529573384) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 136355885252788) (lf 7527055287578597376016)) (node (node (lf 3288670225) (lf 137449758998540) (lf 3288670225) (lf 3288670225)) (node (lf 134704738771155) (lf 1107970178647539732) (lf 134704738771155) (lf 134704738771155)) (lf 1056893) (lf 6198817663272125448220))) (node (node (node (lf 9961593105864873598986) (lf 7896044219945569435678) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 67623924883483) (lf 17248632906) (lf 67623924883483) (lf 67623924883483)) (node (lf 6241869901) (lf 16376184902) (lf 6241869901) (lf 6241869901)) (lf 3522881)) (node (node (lf 120409073901723) (lf 9371927869829187059758) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105533) (lf 129755660951622) (lf 2105533) (lf 2105533)) (lf 991273) (lf 3539327)) (node (node (lf 101166882300070) (lf 9298239996915272777818) (lf 101166882300070) (lf 101166882300070)) (node (lf 131405532717255) (lf 909820588183601160) (lf 131405532717255) (lf 131405532717255)) (lf 139654554370230) (lf 6198808653873847435288)) (node (node (lf 102816619602099) (lf 1157555955648282638) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804250415315) (lf 91269531746326) (lf 135804250415315) (lf 135804250415315)) (lf 3416479) (lf 8043537106642709839900))) (node (node (node (lf 29139004497941) (lf 8855419026968287068190) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224218816401005428890) (lf 1157518573862993958) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832738461) (lf 16779149434) (lf 14832738461) (lf 14832738461)) (lf 3277139)) (node (node (lf 121508719730843) (lf 8855337977568157040698) (lf 121508719730843) (lf 121508719730843)) (node (lf 179225630408775) (lf 141303620386890) (lf 179225630408775) (lf 179225630408775)) (lf 16980484301) (lf 6346382602065745772560)) (node (node (lf 129754184655018) (lf 88521021014024) (lf 129754184655018) (lf 129754184655018)) (node (lf 5436448841) (lf 14093533196) (lf 5436448841) (lf 5436448841)) (lf 139105067032763) (lf 7600770210677578252312)) (node (node (lf 65424633258007) (lf 97867339808788) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061571222) (lf 97866870046746) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3490065) (lf 8855274910680699322396)))) (node (node (node (node (lf 2885787659) (lf 7895963155152276619294) (lf 2885787659) (lf 2885787659)) (node (lf 9076653869361651826838) (lf 765700457674129434) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 67626206978075) (lf 111061815083046) (lf 67626206978075) (lf 67626206978075)) (lf 3522847)) (node (node (lf 117659959230615) (lf 9298086847040151207976) (lf 117659959230615) (lf 117659959230615)) (node (lf 4228341807) (lf 891806195512819754) (lf 4228341807) (lf 4228341807)) (lf 17114587343) (lf 3342703)) (node (node (lf 8191075032088930599054) (lf 8855365006862502707272) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14698537163) (lf 141304023318650) (lf 14698537163) (lf 14698537163)) (lf 16040714415) (lf 8043492064049366286352)) (node (node (lf 105015105872015) (lf 91270269943820) (lf 105015105872015) (lf 105015105872015)) (node (lf 119861130461395) (lf 97866064740366) (lf 119861130461395) (lf 119861130461395)) (lf 69827243729007) (lf 8855256894083166552088))) (node (node (node (lf 9887797112474236461066) (lf 6862999530218191224862) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 16711622825) (lf 11141390374) (lf 16711622825) (lf 16711622825)) (node (lf 122610245001371) (lf 108863597101106) (lf 122610245001371) (lf 122610245001371)) (lf 3277107)) (node (node (lf 1269787) (lf 9371783754641110941742) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 945853789087875122) (lf 17114325151) (lf 17114325151)) (lf 2105565) (lf 3309947)) (node (node (lf 161631833489447) (lf 9298140911126400680014) (lf 161631833489447) (lf 161631833489447)) (node (lf 52232104534087) (lf 1107970178647539720) (lf 52232104534087) (lf 52232104534087)) (lf 1684415537923153974) (lf 8043618164838932889616)) (node (node (lf 11879702673) (lf 10805690382) (lf 11879702673) (lf 11879702673)) (node (lf 16443449557) (lf 13288128532) (lf 16443449557) (lf 16443449557)) (lf 2105597) (lf 6862900449926877265948))) (node (node (node (lf 113261375783055) (lf 9297996769550045495326) (lf 113261375783055) (lf 113261375783055)) (node (lf 103916399583387) (lf 2105580) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389369941) (lf 15839346762) (lf 8389369941) (lf 8389369941)) (lf 3260743)) (node (node (lf 119859250954395) (lf 8043744285419708792884) (lf 119859250954395) (lf 119859250954395)) (node (lf 1450145) (lf 134153707462726) (lf 1450145) (lf 1450145)) (lf 8120770601) (lf 6420151563962208682000)) (node (node (lf 12349472937) (lf 9372063014101892137072) (lf 12349472937) (lf 12349472937)) (node (lf 131406606491847) (lf 909805195020582924) (lf 131406606491847) (lf 131406606491847)) (lf 1153058410315055288) (lf 7379400274593406222360)) (node (node (lf 12483723443) (lf 1125988427059118094) (lf 12483723443) (lf 12483723443)) (node (lf 135804250415255) (lf 111060741341206) (lf 135804250415255) (lf 135804250415255)) (lf 3547567) (lf 9371720694350722990108))) (node (node (node (lf 1243022086335823893) (lf 7600842277067709333544) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 4094124061) (lf 1157533967026012198) (lf 4094124061) (lf 4094124061)) (node (lf 6376087631) (lf 16510779510) (lf 6376087631) (lf 6376087631)) (lf 3424597)) (node (node (lf 17044242358287) (lf 8855364999165921312826) (lf 17044242358287) (lf 17044242358287)) (node (lf 13826064583) (lf 1157562556744679498) (lf 13826064583) (lf 13826064583)) (lf 132507057627309) (lf 6862891436130552741904)) (node (node (lf 1433647) (lf 97867339808776) (lf 1433647) (lf 1433647)) (node (lf 14027448525) (lf 16509747212) (lf 14027448525) (lf 14027448525)) (lf 16846119099) (lf 9371657641756916432920)) (node (node (lf 101717107957927) (lf 15839010836) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401685) (lf 15838953498) (lf 5973401685) (lf 5973401685)) (lf 3277079) (lf 7527172387765978988572)))) (node (node (node (node (lf 5033287691) (lf 6420241643651337650206) (lf 5033287691) (lf 5033287691)) (node (lf 3825639449) (lf 891801247240732698) (lf 3825639449) (lf 3825639449)) (node (lf 67626072694859) (lf 16375922726) (lf 67626072694859) (lf 67626072694859)) (lf 3260711)) (node (node (lf 31337759301653) (lf 9371927866530652176424) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228243487) (lf 1157540564364312618) (lf 4228243487) (lf 4228243487)) (lf 778321) (lf 3277175)) (node (node (lf 1318945) (lf 8855419050058031251528) (lf 1318945) (lf 1318945)) (node (lf 51132458688525) (lf 1157562559160598638) (lf 51132458688525) (lf 51132458688525)) (lf 1153054011731607728) (lf 6715389541134645952528)) (node (node (lf 8781505959783715651750) (lf 108862456250380) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1744981) (lf 15838855182) (lf 1744981) (lf 1744981)) (lf 140204578889967) (lf 7896134288639582126104))) (node (node (node (lf 43432789811215) (lf 8043600158137004769310) (lf 43432789811215) (lf 43432789811215)) (node (lf 33539064422427) (lf 11945787425) (lf 33539064422427) (lf 33539064422427)) (node (lf 138003407790235) (lf 130853829984306) (lf 138003407790235) (lf 138003407790235)) (lf 3359031)) (node (node (lf 32437539397643) (lf 7896134300734210031662) (lf 32437539397643) (lf 32437539397643)) (node (lf 1564861) (lf 141303620190258) (lf 1564861) (lf 1564861)) (lf 1777825) (lf 3416479)) (node (node (lf 11678318759) (lf 9298276019115222040654) (lf 11678318759) (lf 11678318759)) (node (lf 61028197556239) (lf 13288128520) (lf 61028197556239) (lf 61028197556239)) (lf 140204444672183) (lf 7896125277042280857616)) (node (node (lf 16174686377) (lf 1157522970298957838) (lf 16174686377) (lf 16174686377)) (node (lf 65427317907539) (lf 15972810772) (lf 65427317907539) (lf 65427317907539)) (lf 3195139) (lf 7895918118056491204636))) (node (node (node (lf 9346855575561) (lf 7600977379558972555294) (lf 9346855575561) (lf 9346855575561)) (node (lf 102816351084699) (lf 1999009) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853205) (lf 137452510462026) (lf 14832853205) (lf 14832853205)) (lf 3244363)) (node (node (lf 33537051025429) (lf 8043744286519220420662) (lf 33537051025429) (lf 33537051025429)) (node (lf 14295867593) (lf 1126008769299300422) (lf 14295867593) (lf 14295867593)) (lf 1941675) (lf 7600743184681767469072)) (node (node (lf 1342104577880973322) (lf 88520216551438) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 8781650092566125297862) (lf 747682203089190924) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 69827377979451) (lf 8043483061248158040088)) (node (node (lf 134702591025331) (lf 270356) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116164807) (lf 16375791638) (lf 135804116164807) (lf 135804116164807)) (lf 3326217) (lf 6862999529118679597084))) (node (node (node (lf 30238650343447) (lf 7600896320263237877800) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094009373) (lf 1157540564095877158) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 7305712385186817523750) (lf 8523604055) (lf 8523604055)) (lf 3375457)) (node (node (lf 52228882915343) (lf 8043735281518988918842) (lf 52228882915343) (lf 52228882915343)) (node (lf 48933166964745) (lf 1157555960211685458) (lf 48933166964745) (lf 48933166964745)) (lf 69826572574799) (lf 7895909104260166680592)) (node (node (lf 34637770743823) (lf 15839010824) (lf 34637770743823) (lf 34637770743823)) (node (lf 14027432137) (lf 801734195516096524) (lf 14027432137) (lf 14027432137)) (lf 1711438235534573628) (lf 6420241640352802766872)) (node (node (lf 105015642841255) (lf 10805755926) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973286937) (lf 137449289236506) (lf 5973286937) (lf 5973286937)) (lf 3424537) (lf 8043744272225569259548))))))
set_option maxRecDepth 524288 in
private def p23275 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24de47d89390abe24da4a6c4cb129925a616c82d5059e0b1c534495b8a0616d4441855f127123ee2db85b511ea23f42ae88fa906b233c584473389fe1ccc01f88348a07141428185aa8e5f1cbc39e80490e211cc645c871700921cc245cc03f008220ca39dc8b9123a140448b45e7905a1cea2e1c04f0002170c2f34959824601c411180ac92af14241868cbb0d29251624685a88a6f141c2698536924b08040ec82a90121229e1498590914714a4234858e88df11bc447c12b01e522261418580901b10142488379098917b625385ed0211202e093802f08b603b23fac12304fe00b407647ad8c4604da33bc5b70b6a16e44ad85ab05b20b540ab84d3114d17be34485ee80c706c41ba80628bfb19dc2da84c1096e0b6c16c82cf01e61eb444785fd00da173a3ebc3e1012517f62dd85b70bf91f26668839f0a55183e344860e8cef0b3c16c867709e205d2394c72910161fd406287c88e531ca442c80bd12191eb617289288c2f1eb430b824d049e2a5230bcaaf04922b122ebc5d70c2d1eb650c8a35049628723a5c5ab0b7216d448a84d311111ca606080bb10e91af62d585b50a0628ac58b8ae7084a24e233bc2d9059e34dc0ba45cf8b9e1c1401987288b9f00bc01887d68b5716ec2da84b705b60b3c2d580f3101916ae2da85bb09820b6c16c82d5059e0b1c2d5807d00da34343a587ad0b9e223c0178969013a26322fec4fb135117462e886770755173e2dd85b505c20b9449289451146255a2d5c5b70b6a16ec4ac828308ba16ac2fe85cf0d7a160a4abc5b50b76130416c82db00da1d2c25e82d5016a25b400287ac914716ec2da84bd05b60b5403880b50f5917f62da85bb024616e44ab84c105b60b642fe8d470f5a100411280ab00da1d2c0018d431145351e25e82db05aa02d26a2c5b90b6a08142a348cf8b7216dc46745ff8d5217fa324c64905791b2609280ad00ce17ae2ff86a90bd518fe364863e8c1b048c05e847b0c1a03aa300c6890c0124a62dc85b70a5522362dd85b5111a1344494488d8b7616d444689249a870b6416a81568bdb184433f45d38ba617b2308c6c90c21350629d86350d371ac434d4cd18b7216dc2da85450a8e14b41dd81e703b60e3466881c89a7b16e42da8d3c9a7f16e42da85469a7b0fa42a24afb95a22bec1e08b129257107c694492989ae228a446c4d3111917c62eb85f0911f16d42dc892b0b7624a416c82d509a6055c4474d3b842207b44744d398b7216dc2964d378b6e16ec27d82d9059e137c0b64d3582ae0502699c2d905aa053a698c42515c923ae35f86bc8c07175c30148e98b6a16e447585bb11d134be5938aa904962afa696c26303b134ae5708339163d34a61258cd29a4f0e44337c0010cde1a4c2e24d2584c60342357c10b01a5186609a800f0c32176635785d8993f04e430dcc9f0c3533be16d82d900d9188e3118cef05e11f560f585c08fa3107c1c74281850209e413a87d485031f4414087f29a470b1c257811a9a4310146904687894e1a1c1d54d2186f20bd41834d1f836a04ec0aa4d119a22167268ec3990885346e32982f093cb12bc25882dc8a4316ec29049e193ca278416e46478c8e0af268cc3791a32131242dc313065d20b642d8041007e20b242dc85b007a22e2688cd110579346618283609a2f092c0e64d158bae1a2a353c5d10d4d1836253860d0d7e1a02343c6810ceb1afc33a45d58baa1a1c2534d1398a20f0c6324d118c8a1b1e36486c68beb1ac42fa499598ce108462f463d8d7e18f2302c69d0c09097612e81ff03b1264e4ca899305b9343e0dd828d02d929a65348a6b05b9343609680b3097a0b72685c28d03760b72057c12d015d27a64f389e905b93426094812d0ecd2a4e54a8a9305b929be5368a6f05b9337666e85f49a0f181c682c6930c5127b64f589ed05b902ce09680b2822b04a415481148bcb1794358865c9a07197c3364d018c1233fe33e86b699fb324c32e4cfb809e187467cc69d0bcd190636486408b3b16b4241859c928716b42ce46b38cda1a7435948858c3e17de34985f6910716ec2db85b51286140449e487d8b7616e4442887d09a2220a672cce505dd196633e8658997b0c4465e815e99ef00740bd815e99af335c00085c30c0917362e6862c8b9318ac2e3c0010b92171a67ac311197a3292679c5cd0c4533c631182f319df173432d4ced8d621792675c3e1013117062e0813899d31084673ccc10621339632c867d0c41338e1e08ce185e6337e1c8865319bb1ac4335465f8d3a197a66dc1ed0399336600a8cd781ba032a474c4c711d119c633e867099ab1a4c337415b82fa056a669c391039a3346338867d0c71333e0c18138999b2c7419c8adc999716e42da82d5058e15142a383e3041d170630d85c10c6a0732664c0dd00f5331e16a82cf03c614b22f0c6af0bc13316349863699870c3c660c0010cbe170e34e85c2997f00941874cbd8c5632ee33e86629973008c1884cb7867232d61888cb385e632c664e865c995f16e42da83df0a8932b612481cc9957079c09c4ca987c20bea467c3b50a5523362dd85b5119a233c27f8310994f170c0004ca58042057a651c2f31943194c64fc5c10b7f16fc0004c9d8d62194a313c69d0c4d326e1f0839c993305f464bcc8f027232563128c938d62186a648c33905e5323e010817d02bd) (q (ReplayFast.packedGroup 6 0x172e2e58000820f04840834065824e0192084c1210211228e2da89448c9f16dc45146458b6e229a031c12700c501b6097806c80d704bc03540f1825603c208ec1290239046609481188a3f16ec28f451d8b76147205ac12d016902c609680b08b2716dc2c945598b7215622d4c5b50b51155e2dc85568aab16e42aa41178252045a08dc1290235169e2da85a68b4b16d42d245a38b6a168a2d0c5b50b4116462db85908b1f16dc2c7458d8b6e163231bc1cd0c6e0572320c2bd094e34543274251857a09443208644918b191415e4651857a194432748a5839a057c31bcd050c6d226608580548ca70d6c17d454d86220da6681839086c70f042a641a786d212b41b141a183420b0c0d340f3949603cc26f893889a3064402d40f389d203cc2dc85b5097a12bc27585470a8a0fb410684d08a9b107c67044d1896e12bc22084c109ca0d7c2a685bb0b722a145488a7f14f6107c19c8933126a134c699889085b70d0467140f381e613a426f8b1681e713ac69b80f30a9a139426084af06be23bc16d88990b7216dc268859715e6275400f86530622246c2ae84c7127d198e2b38cff0cc513462dc85b5098212f42d5894109a20c1c48e489991860ce44e24895941a24b2329c5bb0b721974358865305de1334264893a85b70b6c26082d9032228d2079c55b0a9a139426084bd096e12bc1f580f31a6e137c275835f0882226457d889491370644469489589821394257835f0ab60b3c16389051206230c281833904d6271457981910b2e225244cc4b7095e156c22084bd07d6231453d833912091af600985c481e713ac69b80f30d79220e0c8814281e712f425783eb0ab6139416d84c1096e0d7c2208883114a080c0a18099032203cc6914883896e12bc2ad84410b6a2414481833904be2bcc473859712911af625e84af07d6153416c82d5151a23142cb814f11351536275813111321af4665854d09ca16e42da84c1095e0d7c44184e90a8e151457b8ae1163e079c1dd808f1a5625540bb818300b62762441c88309be2b42441c55b09821394257835f0262226435e8ccb0a9a16e42da82cf058e34dc441823b04d6058c46985470a8a079c1dd88f71186060c51348f7938a27244df841f19a5220e25b84af0ab6110426084e506be220c4618339156a271458484b7095e156c22085b511ce288c496824d09fe2432441c8fb0cee24da35ec4e909be2c5c26f8ad10b7222642da8547040e151425e84af07da1af412f8d3709d61304272835f09be23dc467888291ef16e42da85450b6e289c47b895b15ce2c3a35ec4e5113213ac26f84e91a6e2b4425784c106be12f42dc85b50a8a151c10383ed119e1af4441c33915dd1af625b84af088e16ec51388830d7a14042ae8932926f16dc2da8936913313ac27484df15a2226458b4ae7872614aa44cc4e5161a2c4c26084af06be04c42cb85ab0b7216d416c82d515ce0ce44a084d3029e226258ecabd03da2c724adc67712b534de27284df161903ce16d84b7059e097c07980d69a63017c0264cfb993a18d22a6c5b90b6a12f425782d5058e083c1f6854c9593105411d8cd294ef108c1c74a278b7216d42a3854503ce0eec4aa494799f604e22f4c67d0bd124f61e482f2925f108c1c8491983ce08ec0ec4917911e034a445c389128d13562dd888b09aa135c269891689ab16ec2dc893b09aa246247cc14b026d23c64678b188d3f1a4c34f46b58d261ad2474c2e30731225e0a587ac911b1ae42b3487f9142223427f887e911716ec2dc888a90fb16e4478887c90ff22842dc85b7112e157c43f84d311f1231649e8a8c918724bc4748ad490ef230c46284d310ed253e12f81d8927b29dc1e08a7e925f0cfc1a08ac891d30cec57548e791ce34c451348e78846107c511489f8b7216d42d5895309a6227a46dc8db0cee16dc47488db0abe239a496c5bb0b6e16ac4a7855f120d246e2dd85b70b56157449e4897912e135448d49238662016a39dc5bb0b6a1cea482c5b70b6a24bc498855d1259240e2db85b5124619dc482855d1205280e50182f28d1f1a743474d1b883e343600c8ce699eb10846714add8b2e159a566c0231513109418849238b6e16d44918900941b131c4844a09950a2af40f58a0c91e3134c4784a038caa165c34e868f0a1522964528a0315b9229650488a494072b341e28a0294130f041e48a088b8b17140004a0f84060262493c02519e9243e1e18ca291df233c54448a1911a16ec2dc88a10abe21f448784d711dd22862dd85b90b6e2282452cb050786283a446c5b90b6a16ac44688a509aa249a359c5670d660e424a5c10b0131226e2dc85b50b56252c269889a9613042c06c4a9587860e4247ec3c9194523de28185bb0b6a23dc28088fc946b01b402b462d8c5a159c32186b894571ac468d4a07955a0b6416382d5059e29bc69d8a92919721ec26988e2912b2bcc56485b5097a12bc4698a0707e60f2446548938abe157465e488b91262254268888a914b16e42da888d114928760be8a909433165c28548d38216016a43cc5ab11a6134c6998878935317240af42e585ca0e6a346c6b10d1925566788138928f2c8c4678b049247251c2af89489143255445084d71245263626084bd060d236e2db88e911b2157446d46778ac6158433b496d8b7216d42d584cb098e229249cc8cf161d) (ReplayFast.packedGroup 6 0x18ee26e81c90b7216dc2da82d9059e0b1c69f85450a560e7c26c84db033e04ec6a282690c7619dc5628cd1106918ee25b84af0726110231bc4db12d218ec3a587c9047618dc0ac81c902ee0b64167802502be18ac65d816d0b7616dc27d884106360b7c65f8415083e0e6c58047c982b2222c59187c90b2e136458c47c98b56131c3e4488b8ab6137425b84af119e210422086771a1e34e2420c5bb0b6e13ec16f89288f93156c26e81c90b7216d425b84af122a1f241258441119e25b4699896d157e04ec0ec4677908219da443c1c905b20b1c26c819e8e97137c51e46778e9619dc44f48418b7616e42db88410cee1574488891309a6221a420c5b7125a2104269889d0abe2202420c5b90b6e25442af89088f9316e42da89530cee245231dc63b119e298231dc6370ab6137425b84af088218ec20f8a548c7716ec2dc8921098e247a31bc4dd149d18b626e8af309b233322feca5d14ce286453545038c5a057a0e4c4dd0391133e0c181348393137c0e444bd804a224a16ac8eb0c99072616782c709b6133c13481c905aa12f42cb85fd15522afc2cb85ab0b7216d428144bd899e0b1c0e484bd03ce0b5426d82cf04d213642dc85b70b6a12dc2578aa5157a092c31b89151226157431d89088c6f092c57585b5096e12bc58c88cf08822bfc20f8d290a6a243225ec2d5097a136c16782c7099e09a426c84b7095e050c31b88d111b618ee47884408c6f072416a853309b60b3c16384cf04d216e42da85970b56281c420817d14e6140e263824b12290b5626784db0b7216dc6638b268393133c25e84db05aa0b1c0e48b2b1a7e34f445e820e8393072455684cf1586092c26d82cf058e09a44458af30b7212dc2578441160a107c44a41c9899e12f426d85b90b6e16d425b84af05b20b5416782c7195e34fc2a2844103ce0eec2818a9315362a7c20f839119a619cc31d81c903b614b46974503897a32bc2dc85b70a062ad457287c915dd140e25e8d3f0b6a16e42a283bb03ce32bc26c85bb0b6e00944618aff1572092c4528637039a140c0b3863909f632ec18d88789187009420f8d29157a0e44336865f0622140c46644cf899e16e42da854714ce230c267814309b62534420859714d5253626788c30b7216d42a3814309b6253451c817d0bfa2aa24a6c9cf0b2e2872267c4bd09b613642dc85b5096e12bc5048caf0a8a081422083bb129a2bac2678b1e929b12dc2578441149e079c2678aaf15220094335c17d193d133e52a81e7083e0e443358c93099e04dc51c44cf8b7616e4267894c9413136452e84db14ce293c53085b90b6e16d425b84af0a5a233c0e7844114aa29ac20f8597125a131c4a94879804a0c32420c5b90b6a21e23cbc7970102210201cc0130071273e55785971559234654281e70b7216d458e8a0907d21522461c4d914b922ee2ef865a8e7716ec2db82d9059e05b427d44bd89b21cec26084af09ba0d7c25e82d905aa22ec4e788c3060e055c26a48bb8982136425784dd06be33bc02b473b89ba130426c84af06be12f445d83070e7522f66a1813e9177130426c84af09ba0d7c2dd85b909921334468850312751cee2dd85b50e76140c45d84ff1179351e11685569a77117c2234d3780a2348a695c1a1034606d40a04d238566046a68ac43d07350bbe65082ee992f075c0ea823b03ce325a685c05b1a0b0154681c1b700d933fe0bb888899970ce41864b178672328a589c3c511ed2c3e0488b0d881202d257dc58111d6191a57bc41507352b9e2e4815c95a310f41ce4a8d83de073253fc5c50c0e032253dc11900b526964d289a305b9292e1f58092946b0f244ec461f8d3e187a515c0f50119289e1e281f10119288e1e082f0941b0dec17b49d983e223da4e2c3c51389275617e83bb05f127261da839a938b07bc47b49bf849222924adc17702bd256666285c484330d24499421584320b0410a49458492336a4a0c41507760e7249fc4290866131249cc3b5073117a62f4862a926f19bc1c6493583e204e2499c30305ed24761be835e92370edc482c32f05cd185630a82bc92070cc407a805a8cd305ec09c4343868619a434044d78a72135c09b48fb86020bc247bc09d11df022c2fb85c491cf171c31c81c8852711c4149888e914f0f041e28bd49113079c0a1473383ce34b235fc3bb06620bea358c4210d06340c65f46a9833604fa2f1c02508421a0c124866d19a6189c0f3815f02ee050a01cc05f194e178c01c469d8406076234cc2031a591a1601286848d27175436646318c6216f2345c26303ad1a2651585be8d0b10841248311039a18ec332468388420e4233ec33b05e5190e28287328c1b114c306459b87fa25622ccc5af1111048e1178d0a81d7048c07540ed824603b22bfc5ad0b31154e2d6859a824f16c42a941258b5e15fa033c12700cd02b609280ac8153049405440ab824a02aa2c1c5af0b0515f62d7857c8b0316bc2c046158d1218522e5c6430b9518ee321863a8c17190c30545fb8c8617ea2efc6430bbd182633e86088bf319f42fc45dd8cfa1772334c6990cd118c634c86308c5f1a64317467b8d5219ea333c6bf0ccd181e34986068be71a4c2f945e38d3a178a2edc6b10bb5129e34584a68d031a14253467f8d06129a326c681094d192e33f84a6857b193415e45bd8c960af2000c5bd0001))) (q (ReplayFast.packedGroup 6 0x18540844ae5825204ac2b1855f0d651576094812b0aba19de33b885695c3089c10b4a89804609342128a890b2e198a56cc25303ad2b5620780b4958b064409f4ac3811e125408c4abf8466149c2ac4abd8036172a1dcc3b707720b7255cc0210b952ad610689109553007c55448b5867e060c45a4aaf85f20de417d430d861a057a556c461065d2aa619f8ce6954b19941884a9f8936169254dc43b07392a4e29582330a6121b60eb822703b100a625c812b025212c4014838910da110c2208a0504ca034252ec12f02522a1444388e094af0f14257486d862e21b2266c2d302520b140968091099a024a52aca550026006c4c84a55931200544da48e1952e005c4cf486d89d62a4438ac715133200744c4486b825204b4470886b00fe1e9240ac129025a2394436807f0f551fde1dd80928fab04a4096876f0106218a38ac017002626ea013c12f025204ac09680268b7704a4096820d01210c4e4cf80131381009e2dd80270e2900a63ea84bf025e04a4261881514ae004c5358a85060e1ce43fb831300511fde52a843b060225ba39cca5d159500a6097812b00521ce401387f694ab0c044be481594aa1f540978129003600544c48a85110e00544cb899f097e0b4c094812b09860b5c4b38155060e052c18087cd01722052548c12f02520152542c12f025229ce1a8805494d7271c21d89b494bb10ec50f4a558faa2954010801714af0b4c16682d7058a269421d899094ab1f5452a8a9c86270c4c02a4a558876285c00a89989127224c012801f1375224e54c801d13851f563ea88931386004c4d048938faa006400f89888fab04bc0948a050faa065402947d5896204bc09484c30faa0d7c02a47d5940a0b4c097812902560b3416b82c500a6224c0bb87d50032008c4cb89a513221f5c4c780d1112a08ec52e4a0594ae29523eac177025204ac5718a790fae28144d080151442034444a823b0faa2aca3ebc129025a1f5a533ca67153200845104a678046009450b4a6183d629d252ec7d51339295e0128017134129564cc80191531293e097812900a528f62ff86489473121c1518106943b073c0484a0d86620152504c5730b4d264e16282d705a60b344c9402b839e078a014c12f025600a401586f8940f08ac0a049cf845e089c0a045ab88be12242d5499b82162c24068898d88ca223a38ac71500fe1b8a4c1ca7903e228122f5c1d502e70a140ec416f82de0b2c0b943f58676328a055c225080202ac2f5806487e30fd425583f092db00f414f810892d30dc422a867e92af08a468f495392ae076408ac1150552046c1ee895292af0abc45e811b12a7123c1ce4951828605040ea81d9054e06d411781e104e12536205840305f124fe25484b506c924ee15884930a8616a2327c2910c9d104e17d851909c2104a496c383141a147a0dcc1b90a220e0c17b42098412050a494c3c3071924862318590923f1254691491585aa1602489c46b111d0e0e1c1851e9223066c0a148f187d2025a474c41f0721236e1bb836491a308d404848cf813a00422a6c41f0a99233619f83108d231a7c34848c3864e0c1416e48bd855e023c24a811c916f0cfc45ac3110bca013a450c05d00ad227e50a80dd13cd227604e898a898304a409684c0912b04a4095825f01a1224e0978129110d222e1308444910f0644029487f803a172a43ec3c319c121ee13480d08f3f04bc094812d0f3e1b8c01f87708a230dec28881b90a3d17ee04682f30bf6196a42ccc9d0bb6324c1788011026e0eec04d81e7012d2106154848f019e046241ac1eb104f186c09b4821880e155a146c40307260fba143c28d050e0b2415f81d70425129625084a3094a157c14d8afa90270f8c1cc480d846e1562209c4930562150c2d24239882608e405a47fb838201b23e4c3e905f51d2e230846707350146028893e8e770144406412380a2048a262c0511a310b7602884c484e3014416e426f84de0afc13846b3899221ca33bc0bd0fe518ee00985c68c6f25640e6462d916a22dc2ae88b28c2f17142fb80868bfb121c15186408bd323a417c45bb8f7e01fc3ae45b98ff6218405d88f28b6f10f406945b58f62209c06088208b570e4c22144f1849e057a26ac81310f602043bc44cd87d20842264c90b01762022260c203012112de07a817700b512be2cb86b2861b17a402742c7909e20ec041876c8393157442c405180a2295a079c5d7094d014626e8a4f09b2137c51e81c901e6137c26d873b0636221c16384c109ba12bc1b28051066205dc25b802510f219942e6815f04760c346578d450882036430b430d81e60b1c19884df0e760c6c43c865d0d1a07240bb84db0bf90b1e16382fd05ed03ce18680f309b62b82079c30d0e96136456a80f3058e16ec2dc84cd09922b642d5893b0c76165c316430d89b20b1c18683390602260a186c0f3061a13c439d430d8f92009433b874b0b7616dc27d831b061a197434684db09b20b1c17e81c902ee16e42da85fd0c6e13523e4c4d901e60b1c0e481770e760c6c4cd8019154a13244ab474b89ba130425784d906bd19de0798886858f137c16346378276151a16cc02519790b3e1988954858f18dc31d84dd039216e42da84c1096e12bc16c82cf058e136426d8547033e04ec6a28269164e19dc2208caf06be263443f8abd10fe2284552824b10f9) (q (ReplayFast.packedGroup 6 0xa74394853f11b10a5e09580390fda04a442882cd097209f414188d50d5a13220f9c12d0f3604ac3f6812910a212fc08f82bd0c8e1804475880d035e23fc22c83fd00e2190407d80a8835f148c264845d0b0102fe09787370362028c483403980ca04bc094811f025607d40f980bb04ee1c5c01c849d094612841fe83f90802219c434887100ce03b439481af052e02fc3284297897e04a4111821f103220e4293880c835f12fc16981290d9e1b142bf85330aaa148c2f840ed897e0b4c29e855680cf04a40958295053620fc29f8728807304a40f980bb025e1c5c13b81f500ca047c09580391032000c0d7822300ce1ca4076886f0b660dd414b8295107e14fc2698870852f088c0d78003057a18fc2f783a681db04bc0948717023e130c16b851d0a1a143c432805910660db445c829712be2a02033c1f5044604bc09480bb0e2e06bc0018277023e130c16b85ad053618fc32882bd01ba1b3c2f78067093e0dd42a9886f09fa147201cc12903e602ec097871703ea019408f812b059a12e407680390572086c112821f107e21c441c80a310de0dd429f87290cfe14cc2a0886908fe15fc36685d509fe1ab629285928cff12fc16985568a7f12fc169853f0aad00e60f980bb025204ac01c8297052a0a6c419883f0e5216e609d85150b7119ee2cf8b148b7312c416b82c50b71192616684b90bff15a42c845b98b4e13a40cf450f89860b5c287851c807307cc05d812f02521c5c01c80bf836202fa01cc1f3017603b4094827700ca12fc08f86510d8a00e441c85b910e2203429284ff0be3160443945b983e602ec09480a3098e21ba01cc11f03e602ec07682770c9217fc0fa806f007202b21d3c0dd00cd03b609485b3017f028c4374039825207cc05d84c305ae00e42d9852110dd00e60f98129017607d40978717017e172c339800510ba01bc13b811f0256194432482bd0cf217fc30780a9101616e401c82df10cd00e6405812f0252130c25c84590fea03b401c832f136229cc1d38a9513e107ce0fa82d3025e04a408f812b059a12e416b87c10e020a640f988090b2617c429285230fc21ff4139821f00e60ff44b0863f02ae1f3a31fc003035e28f405645f1825617c20f9c12b03e617c6403812b05ae130c29084c7100912060ec8543073907ce2bd806503e60b1e2bc8b1483e712c416281f30b5213842d241f384f216bc094812b0f820a64097870103ea019408f84c305ae04b4299853f0a7a1f9404a807f043628442cf851d09d2201450081b10492231431f81f280cb12c4094812b058a04b42ad80650b4a169c2f8853f0a7a02541638481049e07d433f80bb0ffe1f94042867a8cff04a40968095107e21a4041867b89ca2802240c129025a12e4166855b0b2204bc08f812b09860b5c428873712161fb43cd890111b216bc22e828307f2120410d829d0a42241c0d883750c810b1e2ad84b1058a169429985a709720b342c88129023e04b420b8423083a1fa434086770b5e215405e86ad058e213c1fc83cb8cfe19ec1e54855825204b404a812b0f6e1f8c3f8c07f14151fa6094812b0fe117c603284b9059a156c2c88129025617c43f487f1818a03042b087c68fd3156c25882c50b4a14cc2d3812f02561db43f886ad017a1bdc1ba836d0fde14343f447f18d02100411284b9059a156c2c886770b5e107420b862d823e18b23b6c1290256215405e87f08cef04a409586768d5b04bc094870d06ea0db4429850d10951a06094812b025a1d5405e876c8c5b175435581268be3156c25882c500ca169429984b9059a16440978129023e130c16b812d0a421ab434088510e6e242c3cd8909120e16bc1418225080206c431685f10c06194407e80f911db018c06e80a88d0304bc094811f0482091c0fa80bb10e221cc38b868110dd1ab6097811f025604b43f68809100e1c043af88050482091c340c5af044a10040d886510c5b1ab40934615900e02ec43844ff8176117443941f5825204ac096877301761d7a032c4b9059a156c2c8812f025204ac26182d70e522b942ae873700ca07d40d885d283eb04ac3f684b9059a156c2c8890b08ba0a0c0948851090e0a8c2d6811f09860b5c0fa86510d9e250c29984ff0ba7148448344ff823e04b43cd812f0e6e12fc16983750c8210042ab890883eb04a44288487054604b43cd812f0e6e16b425f82d3023e086c112821f11b2242446a80a3120e0dd42ab8abf0a66150447f894312020fdc34940a389860b5c290406589720b342ad8591025204ac3948ae50aba1fb4485845d0506214424382a3025a1e6c09787370b5a12c408f84c305ae13f428e89070a0206c41ba84ff0c5a23d430a81f506be0d9401d88ed0d02192c32085d30c220194051810891db0fe41ff890105ea23b230ac12d0f3604bc39b812910a2047c16b82c5033e068c01d861511b204ec440800304462a0603285d30b7907d625c82cd0ab61644572855d09860b5c27e851d120e13fc0978737036214042cb812910a204ac3f6890b08ba0a0c24382a3025a1e6c2d6811f058a2a040d281311576220409d88d900fe086c462863f03e92aee0d882230ca21b142c14a8189fa04bc39b84c305ae147448381b102561fb4141812d0f3604a4428811f00762a140c8861511b22b3c5888a810b82255455d8081040e282a30ac07f0436) (ReplayFast.packedGroup 6 0x14943f587df089a0ff410f8073015b27f421183a90cf219d44c586030c9a018405640e5825204ac3db82a308f612fc16986770aba114407f857c818300e426d80a3097e0b4c094812b018203140a787290ac611e414d80e50f8e09e409280ff8d761b1c2bf85330aad0396094812d02561d3429185250f7a1ed403989fc80cf12fc16985570146039407f81af0b6607d401c8a5f09b604bc094811f0256077405d82770e2e019c0d8814f0e52086c572824d0a461494433883900e2087c0e4421b825204ac051803909b602ec0a7872900ce09dc29981f5023e08fc07e84ff0b061aec36286c70ca215fc10d847f107e1504434423f8252148c43381f380e227f20eeca5f0146039407f81af0b6600e426d82d3025e04ac16682d7058a1c040d88a69025204ac051803909b6053c39487c1053207d408f824115ca093429185250ffa1f8410f80730393191c31e81dc81ff03fc01c41af825204ac40280bb10dd061e4c389850b2e260207fc4c305ae136428f40e5825204ac051803914be136c0a7872901fe03920a7c4b1058a040626c85a681ff04ac3f682d3059a0b5c16285230a4a23fc46a807513c1039616984bf01fa155c09587ed08ba0a0c2c186bb0d8e1b140948851090e258c05182b9025e1cdc096879b05a6047c26182d70a66250c27e851f120e06c426585010ca22204459821b029e04ec07240ed814603b448440fd814604a409586b281f7008c07cc4211a4d03b6094812b0c29039605181290256236441d80bd0fc5038e094812d0125030e097812910ca1d1c01e88c08157165c29d40a3825204ac06a8a1280cb0da4187406380c615842af887480c707244284039807204a409580d5145100e6094812b059a12e403280390156031406080c300c613f4051872909c20a6c2c885530f8e1b2c228827901c9028e01c80ab018a0304031812b0252028c3e180650cf604ac09484bf05a6155c26387c480c7019416684b900c6164c163812b007202ac0628129018212e416685930f8e09e422880c3025e1bac05187c306ea16cc032811f01c62452072c8eb0b01038e0958129025a1d341fc84010f7e03b43e24063818604ac01c80ab018a04bc09480c10dd6028c3e18375036216cc096874d00ca047c03187c708a209e42c086c30baa0ff41fc84010f7a1efc3e2852701da1ed4394821f0949018e061812b007202ac062812f0252030437580a30f860dd40d885b3025a1d3408f82cd0972164403185250a521f143de84e9044a100422685690baa1ca414d82bd047e2a82031c4b9059a1644061812b007202ac062812f0252030437580a30f8606c42d9812d0e9a019408f84c305ae0b143da8273043e1924394829b09ce13a415e86510bde1b3c2a985010f66068c01d8063065e05c43dc80310b69030e01c80ab018a04ac09480c109620b1423a84790836106423b87bf0e521eec06180ab007203140608129025611e439484770a261eea05fcca105d902ae26182d70a4204a40558039017e1db4070c4c710a5030e2d485a709ce12c4261835f07be2b8a05fc0c3025202ac01c812b01c2038c05f847508f2213c0768728818704a405584c305ae16cc06140e3825202ac01c868107fa0ffc42682e3108d0386094812f0e1a130c16b8375018502fe01c8129025602ac3db8453023e175432686c30cea02fa061c52110a502fe01c8129025602ac3db84530d020194094812b0f6e0b3425c859910ae164c291884d00e20eaa055c0390d0204bc094811f02560b3425c80bd08f61bdc05587290b5a028c3f78375017e16442c984e701861db429185250fd61f7c22683fd00e619344f9867508420ea2061c12b007202f405184c70fdd02fe0558065058d02ae0958039017a130c16b80ab0a421fba055c0ab025600e405e868100ca12fc1698129025a038405f80c30eda14fc07687e3012a01fc508859f0aad030e27e812f025602f437b87d9007a0dd40d885b3018611ec340811f0802038c2ea864b0c6618440c3896d09a601fc41340e382560b3425c84510bfe1fca05fc039017a04ac25882c5017d038601c80bd096204ac1628515017f16a42d38533017e1db407084510ad21fca070c0390d021004112812f025602f437b83750b6611ec31640bf825602f43408129025a14fc07687e3012a1fc2055c12f025600e405e86f70d0204a415d82a301fa03e414f829d0e521f643f1850f0a7e1fbc3b683750156000c2dc87ca807300e426182d70ba604b401c879b017e24242008225035e04ac3f6812f0e6e04a442882d3023e0b5c0d8837501c202a406f80e30d92000c0ab888081c304b43cd812f0e6e04a442880fd01f20a7c14e80ab116623640018957110102a607d83750362190415e80e101ca17bc300806301ee02a207dc1b1020203fc07d82bd0bde180447640bf835e00e4096879b025604bc39b812910a2019425f8297017e088c10d821f1102236446a80a30a7e241c3948375090e2034096879b02561fb40948851023e149c29288ff099211641fe8914835f00e4094885100ca04ac2d685af12ca1ca42b484c8817f00e415c8297017e04b43cd812b0fda04bc39b812910a2019425f82d3023e0af4323860111d607cc44080030b3623fc0d7855883e700e415c8297017e04bc39b8065014607cc1ba8906857304a4428812b0546)))) (q (q (ReplayFast.packedGroup 6 0x11da337c01f116919ae07a80d08ccf013c326c415047603d406c4649882a03621a7c34f05f5191e01189be844b089427c464586a20bea320c1f10cd118fe2cb817d0a15082e1058c2d0c7b13ac62b420b89be137461441978416065c0a1463380322e02317c41f067221f2316c0230cde117230ec5c50aa7331435a81cb0aa6159230ac4231915180e2108cb88c03124c2d045ff8776349a2fec5970a0517c60bb84f082cf059c57345ef882a33622eac2b70b51174e01082490b3d17460c084f08b83186c66745bd83da333a252c41f015612941c8408b813a022a2dcc443007116d600b8b568b6707ac33545af81ee03322cfc1eb0c6d166e0c0815e894707ac2514567804a092c31b45058a0a159a251c24b0945166620f824b05b1165601283108a2b092c00e851483530b1425c82cd04d606a22c1c41f155113c601084f08b03124c2d3457f803603dc2bec57d0b8902560f38094898f006c07b84c70b8915f62fb808c8ad300645af456384d600e22b0c42d06311576298852b046620822a9c57b0aa51556124824d1869154e0ed85308a7f09240f58c988a7b07ac64f452780421724647452587d2194a291c2490842178c1dd82fb06621a1467f89268a2b172467b450f8306013a286c28901e113fe1f2835905f5107620e81cc89f3108433986650d060eec17d833119710d0e1b5834289ef005c5b144f5802e2e1a279c35b03361aa4264c41700ad131e30380cc894b19c435044a382fa1702250c1ef0155127e1e982f8893b0c0404e814b0021120e0a5813488f7008c19d8abd154911e6154811888ef0cec65a447182ee240a22ec3c30d05114e125815e88a33284186444b8cca332a224c49902310ffe1ff854e85db079c176404b99da012a20ec0cd0c1218e20a7c341030203dc0a7441b83ce17ea20cc143045204fa20bc1bd07550ffe2ca850a83fb07f40a143f98786337c18643f5832201ca1d5c13f028608a40ab43a98296304a1d3c1ef1a810e2e1068140870f1084011816a86eb12a425a835e86e306dc138436d840a220a1b4c3c305e50ace1598118864719bc494432188420894339838a861b0f0c17842ed8326050a16ac3c105e50b1e13889e5097e0fb215dc3bb05f50ae61f082f8856b09b40ec41538242054a150c2071a590a76152827085370a94153814283f707ec4688140852f163c27d428d86722a22140c2b50b4d09f6068844684f30d842458491073909de10181d4848308140ea423f8476075a112c0230b95087e04d8010843710541ce41f58842008c66141f384be075a0eec3e905f107261e181af849a108c66941a9888a00e20b5c66f071d05a60be8c9682a716b42fe4151803e0fd20a7c01d0619049e18188c2824b054c16881508203122414640ff84be0362033c2ab00cd03f61578ac281db103455f40e7856e2a7a072c3870ff50386238864481bf0d040c189548183112c2548448815b06340a140a987920bc2051c68f0c3901ce106814280e3081c0ea402b85a20b2c01540678aea12342d34063832a016201cc0a3007204bc094811f025604b452f84db00ce018c07685b100e201cc428879b0e6e053c2008729090e02a413f827d01ce037c14188ab11aa242c29484f911fe23cc2e889688153018c094807310a204ac051803909b6053c39482a300ce03b4096879b044a04bc39b80710b62047c05488ab035a00b42de862f02d502a60318073023e028c0948851025e1cdc038812d0f36019c07685b1044a04ac01c84db029e1ca415184010152241c24384f509ee03f4479845d0b060dc416a407380e2019c03180ed0b6200e426d80a3025e04a408f812b09860b5c0fa80bb04ee089438b814f0e520a6c26381af00e603f457284ff0b321aec362851f0d8e194427e81a90aa620cc241851110c901ce0518063023e00e403380ed00e209dc0fa8225025e04a405d87170256136c0a787290536131c0d785b109e613d443085b5005e06b44d785bd049e18bc0b440718256028c03187ed00ce03b426182d700e2131c28f81ae80e3136401c40638072136c05184b1025204ac162806300e6158c080872880c700e426d8071025204ac03187b708f604bc37b80a30d02019c3b684010b62047c2128417015a1f9c1b8864d0cce0c82056c0a3082e04a409580630f6e11ec09786f70d02019c3b684010b6200e408f80ad0d4a1aac47585d506ea1fbc27984f70cee0a042c140ad80c6028c34080670eda0894200803909b612c4094812b058a049c29984c70b4a1fbc39484f30ab9018e051868100ce1db420085b1007204bc094811f017a114c38680630cee01cc212841d015a212427980e0815b0dc4017864d0cce0c8a039c03909b601c616982cd05ae0b145344063825204bc05180bd0e1a114c34080670eda089420085b10072136c258811f0256130c16b82c50506160c35d86c10d86131c36386a710a6049c28f853309fa1694394806308f2154c2ea82a106da20ac288884a80cf00e452f84db014604a4095806701821a0403980bd029e1ca4038855d015a07cc42640ad8252149c41b806f13f901c6094812b014600e426d80c100e602f40a7872908f216b4097870d08a61a0408f85230a4a213441b83fd00e2087c056407381460304340803909b604bc094811f02561bdc3db814f08f61ca42d680e50a46) (q (ReplayFast.packedGroup 6 0xc4404a865c821322d445987d7138226d44af802900fa047c4d88989082a037455c8ca70b8a199430285f3197e0c4466c80c9063e0c7419b823b048a04240eb861103b6192c66483fd00ed22d645989b70252130420a812b01a208ec45a80e2917329d4427c84f19ed22d63eb8129025a0eec23b8a7519ee05ec3128c93115604e2459c0df148120f61dd80e283530b341628439007220f413340df8352037c3eb8a468b77270453a84b1025e04a426182d7058a2b4c0d283670306211a13ec4e309ca09f2266c1290256034a0d4c1a9099a16ea43dc33b0cfa32c418545bb81be07141698129058a04b4071809107c60842266c0df0fae071409482cd058a04b4048809303ce0eec26685bb0c7221ec01c84eb04cd21ee01485c68b77073411d803908720b4c16682d7058a29a41268a12899b1ff452a85cb0cb626dc33e8a4c8353071406f883d025204ac069843b00521f5c169812f058a04b4071809107760f8c108888709ca26dc4168ca281bf133417488b50352071406f887b09d620aa06fc1a90b76133445984e909c229f4096812901260eec04881e7025e0b5c1628afd033e037c02989c6916704a4096809101260eec0f388b2835307140d484e7038a16e60d484e90b7122d625f84b1025204b452544cd899a04a4096809101260eec0f388b4916704a409588b2916b0714094812b114622ce0688ac901a5228e45181a8915f10540148d26899b04a40968acb099a22ae0f38090914f04bc095805f01ba1bca266c12f099a0714169812902560b3416b82c5114e06a44d2887b110e271c0688013047618da43dc1a9025204ac16682c510f5229e26d8af8914713a427385b8835312c40d444cd838a133241cc4b1025204ac25c88390071215e094812b01a2138441d47dd896204bc09484c306c2145c029471d825204b442b46f1825e04a43ee88a30de200cc38480490e391bc6097812902561bc402486ea914704a40958031007e00bc3d847dd8e4600bc3ee4723825e04ac39180330df9179e4bd85e7158d21de16982cd05ae0b144f982d913d921d619f8181143121ce1e183c9160521c64bd809d13e51d1625884c306c204bc09482d7058a068c416874490c712c42618361025220b43cf88dd00fe218a3a2c8630e8a00f445f486f936625ac47b89b090cf27045548ad28bcf12fc25884c305d20c041b083070bcd21962ed85be90c307ac0f88ac090bb0b4c16b815490af081c04847cd99261f0a001c4bf05a604bc09584c305ae04b40aa830712f21be43ab80030f992156131843d0071214e0bd8aa2905b214c563882d15a5214e19d834115d121460408ca2909f3254334484d88ee0c4441689cc82d327344dd89b902d226d2167c177059d0256094812d193a324c179813907760252425c083010a1daa424c129025603423eec12902561f7401e87ba907712c416684b9058a20ea423c8af0e5600fc414483f825e04a41ad80548b7312c416684b9058a16e241ec12902560b3416285b710f514fe4dd89b9137a26d429f89b2907709b4223803890730344221427d896204a409582cd09720b14134827d007120de25884b90886098c22047d585a60b3416b82c50fa920ce16682d702d9190e25f82d30aae21dc16982c5042e04bc094833f0c862bc44c188b08fab06040c18a6e8e6304a43ea883c818704bc0948731018520b619c833f138120ae2588129025612e406980d104ca1102410c9b1155227e22dcc2670b7120661e18d26901b09844c3480b829628da404c999133a263c4c88249098d201e0ae89ba8bcf04bc09485e6900b0344222435586aa067a396c2d302520b3416b82c5136227a44fe89db13ba05ec12780f710551c3e53e8a9d15fa149c51245e7905a179c39680490e1d179e09781290bcd1ff6258812f0252130c029805503360d7a3fdc415047600e23fac2ab04d91fce20780b08fe312d4183444985521122059c409016505ce102817304811fbe246839c8b270e741cd840309220fca2c6c205082511a62c68593085211a41cd47eb8aae20842068398882705040da8142831b063409f81bf08251fa62c689210f8a16423f3c5a91146124c1ce44098812103c1cc47e5837a01b23f1c24f04962fba3f0c40308d20b72157c2ad054e0b0415f81d903c5045e1578097022d095612a81d68c2b1f84601861519111f863f08c8d084a30123f0c421083e30223efc1b70a310dc615683708fb304fc10747cb851e223a3e3c28f12251f161d9839a853f0a7c08347c3802e16fa14ec22705391f060be81348f7f1a6c6498c9d078207b426b8a228f7b251401089588333066410447b791ee17140f385f303aa076c03c45af803616ba3dac79b17fe2fd420f8bf28f372654212842318a91db663a8bf9084a31623a3c8a70786314239bc1ff02791ca623084468def0f8c10380988d9b2f7463983c918991b2e102854e8d93076457081d68d8f1974362c68d14311b0e26e8c1a8d8307e411880908d770fc41f7840505ed148629085188d6b0344224c2af03b109ce029844900ad0876139821c82eb137c0ba421d843a2312359c25f02c9096612c82610b4901e604e80788d5b0f54355c0b501211a9e18082ee8d4b117c201848905b91a0e21184c68d03004c2e0467f992623e233dc1831a6119e667c8d308cef004c5b34477803e) (ReplayFast.packedGroup 6 0x8ec64986eb99560762311c6eb0c451c06095812d0eb204bc0968783005a1b7237cc015012a27cc4e180dd05e303dc06387fb05e11bae097812902561bac3dc802d0e211bae0978129025600cc01886ea8a8b15642a246d9938610944eb4683812a1a0c57186d9160d1a0e04a84c70d06108457a46d9884a131a052c4b1059a12e416280a48d4704bc09485cb135219940bb831106620162340c41f0cf30f146934623825e04a409588230f6200bc38445e1809226a22a8c12f02561cf4456802d0ff114e6095812d0ea200bc3c144d7959600dc50f44c1802e26a21aac159025e04a4542883b1342133402a8053082a0cc40bb82d885e303dc53f42cf94da28541278a8e84b30cc46514195942e05f45164153933226ec3408aa2829f00e42588129025612e44024135825204ac01480d281c70cc467340c3896212e41c4841f0882030a05ec679194d02ee0018809131102e64398ca2814f02544ce8991133226ac4c4899f0492053a052c445007213ac1364095800627fa01bc43b099900d63cc808111c500260f78a8a800f09840ec40058c42120a001c8b30e3a038c1dd8005130a000c0028966800704a4096809103ce02540038005000622cc44a896f002a171c31086a109ad001e45984c112e6001600188b30982025444a812f025604b40028037000e002401a86d0806f000c16b88b309820b4c0a680bb012a22540028035913e265a002c095116622545098003025204b401a87d70122079c01b80b90176029c00280a50ecd02ee097812b025a1bb4002874e817322cc260885c814f00d43eb8037025204b4459809103ce1304169812f05ae02940aa8706814b02e44134037800602544598895096204bc094812b097204b400380090da21b4c05e80bb0dca222c36c403580060c04523400f90ca003a001c8b3012a2254094812d00061f5c04983bb006a00dc52a89c7136a172c3398d27125e10544eb8261007100de0ca8002806b04a409688b3000602440f3809307761c743eb8095112a00ec52a8035144a28c42e58d270ce61a8c20a838d0a7200e41cf8551039e14bc5174035812a22cc44a803b14aa04b4094800301260eec3eb803513ea349c20a8423007209844fe4035812a22cc44a803b14aa04a4096800301260eec3eb82d3059a0b5c1628035134a349c21184e9135d00d61678129025a22cc04880930e3a1f5c04a8895096204bc09584b900be037437586d10df2000405280a705ea17642f086fd001e00d401b836b035613ac22180390e0209640e7844f0e0a229c13d8152800704d44598095112a267c50f89f101ba22cc260813500050b3e09a89791166025444a8129025a1f5c04983bb032a29544598095112a25bc4be8d27082a108c4068038832b04a43eb8095025e014c5428163107104d645984c1026a0654094812d059e26e400d87f70d110b3e0ca8129025a2a4404983310776328c00a8992826b20f409a4245873e0e6209ac135136e0bc432d8abd032b22cc04a889512de04a409687f7032a025445988950982225c50a4195825204b44554135825204b445582ce8213188c09c40f98c3604d206fc4b1025e04a42618a9100a606541af409581be09144ce80f906aa04a408484c1048a00e411d812d01c602441dd81e7012903e61aa8129025604240698a67048a04b43eb8093077626844c880f9134502564cf89971342266404a82cf131109160848039059a0b142668267098228dc16b82c5048a067c094812d0e5e02440f38093077620fc1678a46848b04a4122872f936e28ec16b82d30e5e0534162819d025e28dc4b8817b00be052c38c472f81be13045204095867605ec67b80950c491c3653a830112e51bfe3ea885286ab042401c8129058a04ac16680d309ce09b2084c12f02520b5c16288b30982042437f805306aa015237fc1090dfe0e2421c8029082a1c3453589bb13ae093c4d88cd713111c3637f88b30e1a20f4260810907121f5c21c843b058a0b3413681d903ce1cbc21d82c5059a10e413681d903ce00a40978129025a171c3448ca30c4204e409b8669009201044ba80090da51c3641e88b30dfe130408483890fae10e421d82c5059a09b40ec81e70e5e00a44dc8a6d142a2a3c127870d0b931724278470d825e04a439c870d0092328a39cc04119451cbe54b873913822b7c12788b88dff04a409687f71166130437f872f005210546938a9c8e5f04a4096809103ce0b4c16682d7058a22bc4e389a502f604e431dc63b0c411c9620a8d268dff00a420a8d2714f91bc60978129108d179e37f872500661cfa13cc12f025204ac378872f04f222a401687da84f300f4020885e821322cc2588129025612e408484431a4a1102084c8b3098204a409687d702122b1c53c88c1116613043eb810905ae0b140ce85e7138504263eb88331166130401484150252130c16b82c5025a042454b88c304f206744dd88d10fee21ea468c6f11331230e16282d3059a22cc26082d714de1f5c54b8129025a230604881e701260eec167c12f0252014c1678054821322cc26087d702120b5c1628a4f033e1f745484245825e014a084c7d7116620cc260841509860b5c1628279033a04241228a75107a11da122c7d7082a05ec12288bf197e1bc44cf48bf8cba199464985cd8b9a22d6334891919ed091601484150676))) (q (ReplayFast.packedGroup 6 0x4ac27480bb15b62b2c50f8a97158e267c1e284210d621d2401787fe8177299c05385bf193a02ec0618a3116062aac57884210d45030e04a812f0252283449e40bb814e025443980bb136a271c31689c2817700d405384bf000612c41f984e10e89021601a80a7097e000c25883f30972347201ac2d305ae055c05d82cd006a0b1404282670072000c0538213097e12c40a0815301060fbc080843901860bd426184b909b62412061c0bb059a00d4162808504ce00e42588003097e029c1698213025e0b5c0ab814102a6020c1f7843902da04a402a819d10ae16a42d585750a7e28ec0c0864281770b3401a82c5010a099c01c8415107609f405d4085858a00d425882cd0972158a004c09510c20022041c083010902ee01a84b1058a029c2d28a85025e000c1698213012a0b5c0d181430a7e0b3c37f88610e5622c405d805f030d00d60538003097e12c416982d701860fbc01a814d02d2054c041c083012900d601a84b1000612fc05380c307de04bc09484c305ae221c17d83ab032613ac1b241698962000c25f83ef05a60b5c1628217029a02140a9c80b12e100d62588003097e029c06183ef05a60b5c0b48153029a138401a4085812a04a409684d481070d9c04280831a110d9e04a8129025a1dec03f8816806b0b4c1628003042e12c416b85a9033e16ac2a280350aee15b42808366806b12fc1698557119612fc1698557058a12c42d48129006a20a442288430a0214d458d4035897e0b4c2ab8095025a020401a84d30ef1151604a8129025a15143cb886a8b57130c16b851e86cf0254094812d06ce1cf22b6c0950ada2a0a2bbc095025204b440a808501061dda2bac9ab145a2a0c37889cc8adb07c458d4545812a04a4096886b010a020c3ba4367812a04a4096884a82a712c400184bf014e030c1f784b905ae0b141d581530072110c542834f0345054e06181690476054a0b4c2cd058a09b40a740c3814e000c16682d7058a030c0b4826d10761b2454284e304c3068c1d541698186029c00184b105a60b3425c82d7058a13ac22380390736058c1da81e503aa055c09f82168187029c00182d3059a0b140618039073608ec13083b503ca075410b815385ae139c53383ab02ee26a451d40c3814e12fc16982cd0aee15b40eb81e5076a155c29540a7897e0b4c16680a70186054c0b483df073a24e40f281d70aea15120b4c0a70186054c16982cd02d2079449c83b5073615dc2b6875903b105a625880a70186139c26184e106be13a4533812f02520b5c16281d50482079c0cf83670b8e016431081690dfe04e21b3c12f02520b5c162819f00b21d444dc41538186139c0a942b59322005c2748a16832b0f0c58b4153856a029c06184b10972110c270803904c2285c533823b135205dc0ca815314290ad606180a7096212e415a85ab08862b8c01c84e1004608ec1308a9d06ce1c3a2d5c4e70185131e010801509d2266215ac0c309ce030c05384b10972110c01c826114ce138401c826104760ad454c8ae90a4e29e41b3c205028605dc4d442b58842038c01c82611522025401c823b0842131c16b82c5034626ec4e685271372054e10281428187025425882cd09860b140a9814f047609b427284eb02c6293c0d4836501861a0c4e389c30c5a27042e584f8818728cc5128a21018626d20a9c4b1059a0b140a9803904da13942d380a700720e6c1ce83bb012a137c0b18a4f056a079c4e5857f14510ad62a380ed03a9054e05384b1059a12e4162844702a6081427582b482a712c425c844709d60b1425880a70972111c2718029059a0b5c136819f03b2079c16785c70c42293c0a942cf858a0b34136809505a604ac16b812d132e27a44b9889f059e02743aa41538272054c334817d13990bc620f830e835306a43418023138506a6510801f1369029e2d584e3114616ac00182d3058a1d9c10782d70352029c275819f149d029e05385ba835312c416283df09d6153c0d485a6814f13ac26184b105d20d9c52a82d7058a069400182cd04ce06a429f80a70b720bc406e872d13d516ee00182d3058a083c04a8ab114c216ea29fc0030a7d1bc616b82c5033e02540978129025603dc37f870b0f6600b440f45b985ae0b140cf800305a6083c04a89b5142a286c0ca81eb0de116ae2d585b88a7f14fc4e645ab859a0b143988267007220ec3b384b1098612e416b84e1033e293c1b286f91a3a0bec2d546f9859a0b141338039082a299c1dd83df014e329c30287830df228823c1c5cb0cca21344334731896212e43c184e9088d16ae00182d3058a083c1da85ab0e6227423c1c2c5059a00e4274826a8ecf12c416684b9058a1d9c2b1c4eb09d2158a3b3c8a3059a0b5c162826700721e0c26e831509c60c5c0b88a910f2a068c3b380a68f2b0f7c17d47839076138445184db0f061e3e1ef85e88f07130c16682c504ce00e45568833082a12c416b835f0ffa068c05d876784f2272a2b1c4470ac51cc641684b109860d9404a812d0e62218c04280810f291d662a0852a8ea302541698129059a0b5c1628a79142a29bc541833f01ee0604417474f83e2274a39fc5c50be601da39ec83100fe1e3a39cc7010e3a00bc397c0330da91c76097812b025a1c043a880310da11c46094812b1a490bc604a85c50c0e0bc2384c03301951c16293817d0b7e) (q (ReplayFast.packedGroup 6 0x1dcc3af879102e200f4061878880c70104031823b05ae00d444a82d302ae05040f386371481018e4248034808300d444a83bb00060b4c16b82c5041e018a005c12f07760b4c09482d70082221c005806382aa054c0414041825e04a402a83310776130c16b883f0a3e2a14096812b10660be417e80410ec21b9c3c585cb005a199401340418b9616fc33285db062225ec2658010804f0c444d0400b806a000c169812f02520b1444a8887041d002601a80b70012009c26b800b11c2349a013c00b006a002401b8095150a1c5402080a7014a009a020c035006e0b4c16682d7058a349c4d24027806a00dc542871500c6017c0978a850e2a04b401a86e5087e349c01a8037029e08ec095812d025e1b445428715153a059c36a803315f20ca436e400b806a002401b8095112a00a4053802700160104052c09d017501064778094804f349c55b400b83ce00d40048037004e2a140148063014e025469381eb134629f402f8141028a010404e8865001501060048029006a00dc05d4029826a00d2013c009006a225401b809500060b4c16682d7058a0b1c4cf80a5004e00a41898a5d041e237a004c04109d20022020c009006a04bc094812b008228142db85cb0cca01541988d2706222b8a052cd271595010600488930082029444980bb9a4e27d2052c035012a2b4421e885513e20f7c01c89ef13f608ec2e38639151901064498009006a04a409580a50082349c2db8aca8083224c01a80950006010443789bd1a4e07bc4e389d301530f7c568404180822a6455484e1154501064498833008208ec05440418b96199401a812f025203cc21e80bb01d20c444d480410e2d02ee04a8871017503ce04a85bf0bea029c04e808901d2349c57140e98b9619942f08310815300d401c843d1071029e693897c814b00243888034801302940048ac71382007c2e58665062220b426c8ace8013025404280a7006a133401480e9109208ec44a85c70c7200245598a8d15e22bb41ef8938801300d42668029194e197c44a8029012a171c31c8311066200244bb8a8d0f2a2612004c029012a027447b81e7015200244de8a710f3e0f7c4304009812a07ac00489b907be1e7a074c035109208ec44a809513e627bc41085c70b3e18e44f382ed0399029e16982cd05ae0b1405389e081c7092c4d440a7814e293205dc12f025604b43af86e50f1200b44d040a7812a224c2e58665014e027447b81e7010a20cc44985cb0cca025416b82c506220cc4054819d01c60f7c05d856d15521d3c4dc40e3825e04ac096875d0dc61e1c3cf80c3805a262205dc4b109860b5c16283df0b4a136429040a985a60b5c69a40a792d60c4419f898109b225fa052c035012a04bc09484cd0052029443880e300a9029601a8849047613340148095014a2b1c3fe8a750d4623bc0f58a97112a2ac2052c035010a2124266803b016e12fc169812f0252047c09582cd097204b441f805500a6019c05289390eba1dc437187ab0b1e156428885ad054628e43d487a70f4a184414181e503621e4c11088c4814b00d4097812900a605dc02a8331099a212441f8067047600ec00183df02020bd4052883310ee02a40538355133102a61c48035016e04bc094812b025a1b8437486db0da61b4422c83fb1472184c33a83a4814f00d405b8129023e04b405380e9005a1da43c687850f0216b42438a3907f60dcc07940a7806a02dc094811f0256130c25c812d0eca1d343ad87570e3a16b42438a3907f60dcc19786110c96115c2778762814b00d4097812900a6058c4244085896212e4220806f899a00d2031cd27138d00d604a8003097e12c425c80a7006a0fcc04280a5088e0e740318adb143e2b1c30a8acb004619e2031c095096212e404280a5088e029c25f8003006a0fcc01c839d047620ec097812910e601bc5198a311442289420f8363095e349c1988a2d00c606a2037c4b1097202140528447014e12fc001803507e600e41ce809510e608ec341806f014a00d425884b9010a111c05384bf00060fcc01c839d04761a0c36c80df107501be16282cd010a12c425c80a5088e00e4135883b014e12fc001803507e60254169812f025204ac09687a310d21ffc03f88df042e073c44388d700de26c2052c085014e0b3416280a5165228c44d68015194e18144fd84eb04da2aac01c824f0bdd029601a80a9012a029404282cd058a0f2405d84eb04da00e420a84dd134e030c25f80a7000612c401a83f30972021416282cd04da00e422289391649030e04284b9059a16444fb84b1058a029c04285a5097e000c01a83f30256037466b88030abe200205dc021002a13ac4cc40a5810a02940538035097e000c25883f3127228ba054c4dd159d021627384e9006a02ec061814d0b7e029c04283b501522c843fe8c9d012a0f24576867d13a102a60618035017602540a685bf193a171c3108085076a029c5908aa7150e02a432089d0815302540978129015224f4198805902ee24d4386414d810a02ec1da803515ad02ee0618085073e00d4053809501762b6c5658a1f158e0f1419040c3898e0ad205dc0a7012a21cc25884b9088600e411d85c70b7e17143158c9d19aa02ec1c6812f0252328c198867d138e13a402c895b153902ee1c68ae2810b029c25f8003096200d41f98085072a00e411d8095025e) (ReplayFast.packedGroup 6 0x12241f984b3088d059e103816700590a762108aa88513077c0f08032850710f468a868b04c634b429485790562138424087e684ff05840c086c50c4909f604e873e84f707b409b427980aa0acc02b427188da13bc2c842698406088a133c4ad09760fb2132ccb30615098619280348463122c247805a84470754075c0eb03b108862a5854705561602075c4130286273c075421780120e62107c39d073601861ec83b1006900ae0158060839f081469641cd86f20e1402a41c1876a0b9417341b18d5e2c24144888e817f0d5c05f41ad87820e320d5c1d503ae08ec0f3884e8353105423b41a58912111a0cec94b01220f5c05a4193804a008427b4187803e171a0bfc01f1199012e009805f009616fa0b8c01519ad05a61cc82fb155e122c22f894d0069059e17d854f092e0aac2898a0880c30a14030416389160ddc01a4161803a166a0aac93d19f62a320a9c43b064a0c9c1d6803501a6125454d40d381b2034c144846e829f07b447c414d9176004206fc05301be016a080c0d30202035a09dc0150b8904d649e83c90cae1a7c25040a5814a254c37b412f8406050a096c2bf0596068a095c3b105ce0e5c25a84b305ea04a618382e6824f12342204123837e0e0a08fc1c10fbd047614c8106822f123c08d410583ae0842081c4850bd90406154811c81e70ddc42d40eb850a0a9c01940e9867205f416c40df86fa1f9206ac3a71519030e0a58bb0817f0d2401a40bb822e046a05cc62b0c12032a057c231015d00260498099081e0022053c10b0125029637b83e3005a033c1ce40a1804a005c5be409f891e12541ce409583d6021609c88850119020e24d82b7010313a427285a680ff0cfc363831080df093c2814067803e0cec2a6400380060dc2032c0030fc1018e00186a480c3000c14e405180060ee2027c00312a101060018126807f000c028403d80061cea01cc003024500de00184c4806b000c16e4033800609c2018c41f00c900be51384b7126900b610381d88053044468540278216252c005c093001308ac05a40038006002401485cb0cca0c6c0378415061e2932004c003065200d401b8095008200a4094812b01a6105440c8af88007000c0058009006a002c184882a801300d40148095004e0994273803915c6105440c8008804f13ac042400b806a00dc00589b7149a00d42668415001200a42e5866506760c42005c035099a1054004803705d2037a001c00b00062624018896a800701840058003005e00b44cf899912ba00a401a8095096204bc094812b098604b401b83611342262c19d80270b8e172c20a862b0cca035443c823b1352057401e86df0dfa00cc050827f06de1832017c0610006267c4cc895d001600a401a80b7012a12c40978129023e04ac261812d005e00dc41983611342262c19d885f104a009c38987bb194e06b413f844f19f203ac027876f0c1e05fc04f82bc805f000c016c9a300c2267c04a83c300521c94037400380c2002c01a8003097e12c416682d7005a00dc03783ed082a05b401740338052025404080be805f002401480950c46019c01f8851005d00b604a8003097e12c4097811f0256130c16b82c510660d84311802d04f20414081882d007e067427e806300fe019c1f9853300661c84377871f06d6116c2a085430e4e173c2d884010d261672019c53300ce188c04a806300fe04bc08f812b00661bec39a827f027615042a1871b0e821d0c11181ab0b623442019c53305a604bc08f812b059a00cc37a813b0a82150c10286ed0e06173c0f18223035616c42ce86f30d9e09ec3284067812a188c0318081025e04ac2f34063825e04b4380872f0e3901861748041801210540374031812a04bc09688331362027439c400b806a04a4095800b01a500be38080310a7100b609585510e4600c401787d28017002c20a800905d212c40978129098601543ee835e801700d4094812b01a2139c037841509c60b1425885a7059a09a404a8009006a2a441988003096200dc25f812f025229cc1f6802905ae0b14029819f0d9602e2004c0290012002c52340279982009a005c3bb012a002c0408061005a0184031402d87760d3c542809501020b5c16281a5008204bc01a82d3025204ac16684c305ae034c068815702a605b428f80670e0e204440e87af103600b44074061806a0254094812b05ae0be4030834f01060b8406883ab02c2188c44e896681072a1416b82c504c1018617d833105f204bc2588129098601841b288871066172c332802705c2188a030c2fb01060cc401a8095025204ac0bb819301a208ec43882d91475002e1dd84b10986002c03082bb06ca018c28b808385ae0eaa031c2d305ae055401a8003025204ac16282f901a603440a982e30106083c1cc883680c300d4094812b09c6034411d8035006e04ac0978063001604b405b80950252047c16b82c50346029421f8067014e1d943a686d10ea616b423f803d0b9625ac4e389d7053e262433986b900c20ef42b28611071e115c32540a789ba019c16b82c5034608ec09482cd098604b40b8851d0176029c3ba87690ed61ddc016c02d0a0226aa05dc4c305ae1474097812d0dce1ba436b85011615029e16682d702e20b140d1812d014e00b43bf8ca7007a189c40340a79312266401e89a8814b04ac0978129059a0b5c09684dd0dca))))) (q (q (q (ReplayFast.packedGroup 6 0x124e00a802100362d52246c1e711f1121e0c1807e88df32ec2ca445989961422224c1831431026649c8099139110fe64987c0872b00942d942d3873202641cd423785a608dc0ab406788b2019a183c19106bd08d611a8156856b2b140c883ab05860b2c02281bb025e09ac0b242ab87820542057c415072902661dd82b480cf026422480af17e62fb45e581d317de114c5ff82ab17ea1ed4012806708162fc2033c62f07862fe4495806703ce24445c742ab8f1e0c1c5fd4099889202bc5f982ab17da114c04c807302ee2ffc5fa8bf108de166419c843e88df03ac5f7409980e608343e48099093234da224c453089202bc5f98bed17de2ffc3f1846e8893114c2438449091a30341c48bf317e22fb43da83c1004a349a246c4530892121c0578bf3009e12346008c07181e2f34247c02508bd11265fd848708a602bc5fa83b50891121e5f98453015e121c6008025091e303c605841f081a3002247c2690bd2088c5e68baf0776079c47b8b36890f2fec2298487091b02bc027838917e62fb43da8bcb004a19e2243c0af17e62fd45f68b3504d217a40128bcb04462eb41dd81e711ed121619c88fc8903107c673447f803e102e2058ce688f3092c237c0250ace11b667f89a888d3328c22bc94119cd0aae1f182aa889309a42244417910e064420b8ac4887302fc0c643db8cc61652057cbeb015e0f6c09284590712114c13780c1166a2ffc3da8bed02961f8c44040af88ae0f6c5f98125015e2fc459a8bf709b2137c5fc840f17d902be1c48b350296114c06087b517f62cd40b38bcb175a02743be8239015e1fcc29743db97ea2fec1ed843886e312cc255844706e110e622b8bf1076a204c21c8bca87b72fd41bb8bfa860f272449c81c107b60f3c1838467896a111a230c9410cf910e61da8439175a053459a445f883e2062071c17d004a038a110c22103b1116e11d86ea8897172c225445788ae2ff20e0c3b5038224e417384890e51115e2298bf317fe115c20f845b17e20d8c5fc84d917ed116e2068bed08b3137c5fb436386720d8a22bc45317f62fd40d2c3b5127227241dc81a484f7186c13d437786ee24e2229c4db17ed0e0e2cb838288930e6c14f8398847f076c11f43af873e2bda10fc091123e025a0a2c097028a087a0e9c205028216340ab82c9139e08dc04081d285a7151c1698281028509761d780aa824f09740934445828a04fc0a0817703ce14da221c3c302990206169808082cf0fa40b342ab902608341ce854f091a15c469d414d813a0532040c547055615cc04087f486ef0f7c1ec83cd076a0ee41bb803482d30f840b48c9a887f0cec5fc8ab5171d10a621487c488730eec1e1839917e9109e1dd893888330c043d6440f867205f41ff440d804a099c205c6bf1a4d102609b86210bba17e446789d5011502ee0f580ba8803125c2d040bb99e204da049c0bb01250ffe1808ce509050fee0c089a887db00940af43e584be0e421ebcc2b17a2326c61340b1881202c21e9c3e100150d5e05a80b1045633aa1a2c35705f50c0e181834505ed02661f48098856f0a9c15b826c86a70ed449c803d05cd072e12681ca868f0d1c1a9411387ba044c0044397881610141cc437f884e04ac18c43258012123c64d42df87a60e6417c8303064a0e72005c00b01310a8e1eb837f05be0c14151839687af118423383968233112408c4325875a0c921cac3b507290f4e1e983d9079a09841a282f500c20b9a1e9c93307b20f3419280350e960c621dec17d192a13c21dcc55d08c627221d7c6a10bf2022a1bbc30305ce0ddc49942bb87ca0aea1c1c17d070501b613c806d1a060b0c53d4261864e09821d3c24f09e2341c2d743a59a0a234a1c8c10b161203440e8828f131906a600f81a8871f33cc2e6438d87223374045432588620c921c1c1f1126a187c29d437d803a00845c742a582f6120a0bac2ad054a0b0c15f817502c9013e101804e813f027c23c437983ae0764364822706e70afc0f2424587760912093c289024d09ce0ec857909c224ea12ac46905220952114c39b03ae1f1c06b41a98c3619a2083c33b06c5021649c89c9077606a2024c485020d011e114822f03a9011616182728087010c042808d0bf617dc02385c48087010c32d82f30092011464f404399e6172c0218138824f09540ea81f70065039e07380d101b21194093435386a600d21b8c3af079e0e521b7c305079a0be21b3c14b0f8109ce0de827286c30c1424f4235846a281a1afc14308320eac161821286bb0b040ab4355804623da1a7c8891a2d0d260f383fe80f317142f98078865f009422943298296133a192c42700690c862968531081a351a189c6ad01310c4610680988617007c45b406f804201ba03fc01f00fd00a6256802885db01f43a342e384b61ad216ec37f00d903ce23080f285b30d6c17b416388c2058a16bc49b0ba90b4e2a584930a8d099e0128ce6837306e409f414d8602052c0a688fa80c7099c03142cf82ae04941148142859b0e0419740b98042092405c8ca4858f31a462b833918950b1612489a8857b10141c28034856701541ae82b285770f4c01a42b78596067a10ec61104390ad620a8cb685670d3401a40c381862cc2158c461091200d2154c20f054710d401a40ed840e0f8c07640eb8482081407540ed83aa0e64076854a853f) (q (ReplayFast.packedGroup 6 0x46a049c01f017e024c0d18c3e812707c400f84e90a7a170404940bf988602fc639412389c200de3c783e906ee31dc01b8065024606cc09884d902d22f6c61681f10356213c11d81d9044e0c82091c131061207dc19284e517be007c0f8812283ef05a422e41b398e231e410d8c30835306a428541a383e217020b6c01916a500de1bb803682372f845ee81ed0b8102fe0c1853c806f310401b8065017e2e8c0b4801f09be31c45ef85b3186102fe26c8036812705ec6174037806e02fc1848bdb07c22abc6548365095612641e94037817e0c245ed83e1068a32a415c83e106de00dc0498357023602d205fcc41017e01945d181eb003e048e0c385c10c42038647c8b46817f02fc1ef80e103ce153c28982fa81c301945d181870c4213943348c2c817f019407084e5017e31dc6208ba3003e061c2e08621029e2d1a070c0bf185a0094620853d0ace05ec5d340bf83d607c4621406586ee019426d806507720a2c12a8309064d019607080bf05160ee418481b3044607fc2f483d9079a05a43c781a305ee048c499820f006a019415884fb050e0d3c0b641b389be03820d1c36511b624fc1bd81a281c30c2414583b901c20c9a0c6c019003e00945aa40e185160ee405f83090bd2088c45e878f03ee038427640bf87720a2c2f483cd0446086405f8127085210e205fc4d90f1e088c2f483cd1a8e07dc0ff80bf03c206ca05fc7e9006614ac0c683b3017d086626c83b905160c2410c832780ce05a45d5832717d108662f483cd04310c961f0839919360c9469d445d84be253c0ba86c887730ee41bb841189b631aa1f4c37717450ee61dc837718810ee6145837718d6137c63c84791861045e1f08ad1022d0a2e60d8c1f09b22e4c60e8aa9082a272210dc28b03020eec10d807e86ff0e7c1dd87b6864f17a411183bb03ce15fa155c4a905550c961f08324836b0ed41dc4045836a0112032c4a900c901861d6806082430c9c1bf40638726018a081c12102050dce09085ec858b0084162432182d20ddc1b986c88433086415440e184be07cc07f80d109be0e4c070828f0aba079214bc42515510a2e19f83e9123209fa0d9c1d705160c820d1c411025a068c0d98296882304fc16782cb03760a5a091c12303710196231806507350fa6055869110e90aa6154842b041d0aae21582ab07350d3e0dd81b3027d0a8e0bb8cc5069d00de1f0836f05460f4c24c8036855711ac080412b88561f1201bc037085604aa0d4c5c70d2900060128001035209cc61f8b3d0543186c1b341dd87d207740538411004d09ce26c8c3c835314d401284e70352019c69681e709c216fc33f8b468353154455c84f8800f136c63440018aa200040d480070ac5010e0118ce8800f154426184e7008609cc0338023000d09ce27482a1172a0aac61940078842125c23d8b95000e2e92021c5510986139c0218067004609ca021cd2d09d2079c5e88043172909ce2a885cb0ce611ec22e8b8c835306a42b684d709ce14e425080671a5a079c296827307822e341508ba4835306a426bcc37172e0cec0bd853a8353139c29c84d700ce34b40f381a90a8f136c5cf44d788f6135a29cc511173100062a884e70002151c2618573067214e42b1c4e9184914ee1ff8b3c8a7313a429c853b0046338c2b1453b99d214ea2b9c4e909c230ba2b1c067054230ca2a3c5470a6a30dc2078b3c8a8f00042a38c3716d22cf40a5830110b21f0a2a3c41909ce154429c80250a52019c24b81f50b8e17142df862b0c0e151c5a584e1005a2dcc11d815d8e12057220cc4db189500062a880010ae6130c19c84190032243c2b1441989d22d9a000c0010832158a2b9c56d17aa15c62078b328adb05f401285bf13523274649823b0272079c0ec8c37078632422b1c4e917a1130e2748c268833139c261802300ce106461f84e5184910662748d2d184e079c1e18b3b02961062261c4e9184e11441808b3a8003009427085bf1926327400085d9098631322afc4d918c111660be83390c421a5422c87c08ab31394615455189b631822a5c40f1685151e0a5830110b1151619c8ce286970d2c499447181ea021a20ec42100460924323868508e210722a1c3a50d7514fe42c85be8a7714a40334539882a108403382631611061631881848a6f1abc23581b08a6b009422d43a582160e92296c33902fa2552294c2630d16042c4cd828f1a49116e30d845a850703d43244273803e170212acad1087a0a0c3458d2d04c609cc11381e50b120952021c3c30085148619c860284b30eec12c451f867211a208bcc9b07c210cc1cc809300122b5416081168a3b10540bf4517879207c42fd40c580360312280cccf19fa05fa062c17b0a0226a40628ce689430ce428b84a0800f081c003446f88de126a28bccbb0c0511ee210847a8a23061c24d45098c36053a281c4dd17ed140600e817b0b8513de00e83fa89e313745ed44ef89ba30b226bc4e11741135626e8b9e89a7138c5d044cf89c630ba266c01500362d4a263c331098b05dc45044c3968e052c18088fb11f2004422883bb03ce026c04b8bdc897f2cfc25c8c2688b705f422d89a88973052c24a44b789ba3182258c34103060ffc59d44ad80421c1208dc2c102351286315862102fa116c647449f8b8e126e310862b1169125e1e08d26892b00842e386210f81) (ReplayFast.packedGroup 6 0x374063423787b630ac11b8c19015e152c62a43db846e02bc1ed8c29182211641d88bd088b312bc0ca43b1876202bc614833905d230a4257844887b708dc2568025032a0f6c2b88bce87b708dc25680af07b612dc25c84c3030e1162261c40f165d12e619c8b930302166426d8c2287b712dc1ed8c1a896f0094258c33905d21122256c0af182e02bc62b817d09220b1e12584db18bd08de1638237185612b426d8c34895f00645b344ad815e30a4317836317a230cc10680af185218bc5e8841f067233841dd84ad15522e52256c33905d2252c0338023089108de05782371686126462a44a1882a0dd211bc2c709b608da224cce7008610540338375836212d41ba83a4846f08dc057844909320ce45a685990c5e05dc0398b328933009419c86a682a70ce40a94449804a0ce42408448892326a423dc01716d908de16384db015e317c5a0847b18ba08dc0628b9a846f08dc5a0447b878211ea11bc23717ae0f0c23dc3e116d908de039820d0716062c11b42c7858e30b2235cc57008613dc5b8806704760bd2163c0af05d2315c16380250d4e2d12231cb4106c62d2a22ecb6d06c62dda224cc5f18ce31ec19c802502a70f0465140af89ba11240a98c2d18d611742018bf7177a2dc40108249168a0d5c0b883bb015d11765b8845d09ce31ba22ecc6104962d1400b830113521a24228817707822f6c0398c6c87b309341ec415382a630f2224c39509ba306c26e84e718de0ba4184822709de092c0be84c116e110e600b8b5c880710ec4e4440185d2089a1bbc37717e9002600482e687d3042c0ea894b0122077c58643478682060c501430d868211220a9c2e9038a0c240a9822685ab2f0c5fe817116ed0aae1a082d482a703ac12984dd02a630b463083c107d1094e26e8c6c82a7040426e8bf7185a00846358939061a2d12054c0a903b1040621d834704d20e6c1ce82290556054c129888f063212440804227844e0ffe27183f989b2315a1f4cb71168a0f8600b835687b3108c0b8434f803a127a186c3bb06ad089e1ae834f044e311c61c8c59061a0f6462c8b4109722fca1eccc29187231641868bf316820e24180814b07b20fe4274879a87b32f5c5b680150a7d0c361058b4106020d9c1b286211736196451188fb061a31741dd83d917ad0dde01085c8844f089c1bb43df89ba31ba1dec4dd168a2fdc1de836687b72d141b28b9e844f0d741a7822707650676038820702161b040ce4227844e0e521e6c0170d4d089e11383cd09d6309a1e6cb3f06ce324c3e18b6a844f0f3411384eb09dd089e113830106ce188432c84dd144623ec1868c6d07760f645ed4227844e2cb21ecc20712950f361e684eb07610f3626a817d06820ffc26e8b44876312c45ca434f86ba0f341d88c4718b20f645cd820b1682052c180817d06ce0ffc31083310bba2ee44678619069e2f5a1ecc34103060ffc5a043b1879a0f5c21d84dd139231aa1a3c43b07360e7420183b102a60d1a1ebc4b718a90f4e2758c2a879b0ddc62a8c4717e6316c49c83bb16da2d0400a835686ef0ddc1dcc4dd18950dde1ae83770767137461e437786ee0e5626e8c6886ef0e541bb8b8f0682060c1ff8b3486ef0e542668376872b0e545fc8b4716e60c040a5801505de003c26380f8872b140c1bb801500422d9c1bdc4df16e10dde22d820a86df137463543658682060c1ff435d8d86305a1a3c34706310d5e1808688869f017444c410f9612043a1a4c41f0b2e12bc35f83da84af095c48b4345806e0c9c135c4df18c10826220846501a105961838ac5032213a410483ab059606ec0de8165110e042c1354327806e2d0c6158025064e16fc649803702960a940a78367106a2e746328c630a4a2f62193c037183230ac23c855118cd037e06f813e82c300940bf833f0302199c0b042f58032012c1418ce68563042c06f404d8bca0132115c3bb014d07b60f6892a8423107c205407f883e01fa088c03711320bec02a81110d7505d6265850682d334ec0858008814f029c4a5822b02ea084201bc169006d0aa66608594841f00545b6406d82962cb2030c38105cd00de01b85e906de0d2c1ec82a9041e018415882e705ea01b2192c1e704450c86012801916f502860508c7c85bf10941278cd8857305dc491428b81de035a143c18b008a04fa113c01708b50866300840105f5084e0f5853d0b8a05dc2fb8a2b00b507de26d8c2c821f084c08780d88367093c212817083470af413c40d58b2e0352091c013003a2d8201bc2df006e0ddc62d411b89b6315a08bc6010fde168207bc24f0a4d038612484f6818b092c27b40bf882605041ae8d2a815307542f581e5058209b2049c0f7084a19ba032c4db17b500de0328037012602fc5cb825508a6048c5d084ad015102fe01b8093017e045c5c640bf8246019401b809317420e54054c4e91729024e09180370152024c08b8bdc812702a4049803704aa254c032845307120ba419f80c509d22f441eb8ceb082a079c28040a980ca00dc049825508a603dc00f8ca719f202fc0c38123093613a46174093803e0194091803701260f7c054816908a603845ee8abd067e060c2e08697069103860548453003e03dc0c38ca70c4233e405f8c3f03d6038205fc01f067e143a049c12300ca00dc04980bf022e2f4a05fc065006e048c049801f022e))) (q (ReplayFast.packedGroup 6 0xce443e85170c9a055206ac1ef05d201f41f8859701aa239411d80e684b731ec3178c5c846f01f40e28237060e090211bc341026a317c00f819480130124274800884570ce4021420f817a2dba0aec15d046e05b45cd415d82ba328c19c8b9a80130024110820f045508ce16d82408457319c632828d18a9083e3cd80b7041e31ec12682d4841f0f0424b80fb041d028e1a38c168013088403380d30012028a069c26717b1028e02481c501a6319c6328c1918aa028c19c8b9d014e2dbc1dd80191945034e02481c501a631ec62e8339083e2aa4670822b1749034e02481c505d208cc12d80a7045206c425480d28453122422080d389660faa004c04905d208a45ec8b4318aa0ce45b7823100322e746518ce705de012c1dd841505fa03d40698008845308a4133cbe117c60d8c5eb422980920ba411982310452096e1e0823704830b1c5cd423782a2004c5b6423183220dd444d810b00a608c448e4233846631ec62e8339090108ce2e5865b05d20f040a982ab1a4e12845cd4229974a004c5bb422189d601220f4c3c118d903561e480d4839b0e3c237865b08c1028e2de80a3061902a61f4820304ee07642f580a903be09b416182a702ae1cda0dbc1c5044d06ae1278ab91119067e21d81738a6e0e6a048ca0f03f602441e880b482c30a240ea415f803a005c5a9415d8682328a0a2c021087104b65a18463169903b61068145071501765e78b5b00ba2f8a057c10b00b622640db819f04b60ab41c8405d82fa092c26040498092017461780af01d90466118811900b503b662c8025168e0c0434483bb127231c2046c5bf0bb61272031c035039a0b9c1c081631131012602e8c630092017461780af18b2018c5fc808d0c5a2f72046c025011a31cc016823b16e61084012813b0b8e07d4303862b02b90236210849680c701745a38c2f015e31640318bdd07860226012835680c701740578c5900c630745a38c2f004a2dcc0448ba1067605ec05e408980ba30bc0578c590a5231d420f808d04cd018e1f4869901d62e8463a810718e5012602e8c3f00ba318c61780af18b201245fc824916e610840b88bbe8093017461780af18b2018c6318bdd168e009448783c3016e296452d833b066e0ccc5df83230b7e206404e88f7074211342fa808903d2129c2eb804880c701745a38c2f015e316401282e900c6307404680ed174205ec05e8b7281db31642508266811b017461780af18b20094198833b1742234c44c8177036e26a40cf823b057e266a031cc5908f2001e0038c7480bb018c02e8c2b015e057a02ec063167602bc614833900ba30940468bd10c5e0f0c1b48c350caa195c32f85f70a422fb469681e701162eca046c063015e30a402e8c25011a0ec4608408d867203b45e8862f07860da461a86550cae197c2fb852117da34b413181cf03ce30cc046828319c503b619c80eb18660d8c67a8c350d322fb2074c3e3073902660428c4080c708dc05780630132064c0338339162e0eec1ce84150b2a2ae433240999682064c1ab83bb1272316a031c237025a09fc0b9809901da03a420a8063073903a601283390551018e01282d305d20eec0318221047608a204cc12d004a08dc0b9809904fe05841bc823b04420eec1ce841501d206ac6104221804a0b4c1cf8c910caa189c1f6817d16722f3c3db8bb08357009465b80e907922f3a0b0c23704fe095408b812d004a05cc1698339015e0ba40b08c7b184205f40f281a703422e9446481ab097a193c4634161804a0954169833905d207941198595082a0e741dd8c910caa33e4313868f02c20882119c65d0d1a088445f821b184508865c9863f174d07961d683750726009a0b9c23704fe0954096802501320bac1208173040a0794119822085d708dc13f812d004a0bac169839f06720f345a58bc317c2115c3db43cd825a0f340128484879b08dc096802505d602645ef42eb84fe04b410183e9089109fe096823700ba009404c8c40825b0174174822700ba02bc61c80eb015e08dc02e8c3904aa317c1748c5d022e165c1758b9b034e0d040c0827f1406232411d83bb025a075c436893903c90bae5a083e917ae2db41e483e0858f0d8c5d34237846e0b1c24c8b42858f08dc012833900ba02bc1e682c705d612b41ed8025081e06545e743db96662ce431783c30a5a1ccc5a642c7858e00940a983db005a08ec258843c87b730842078b4a879b08dc02e80af079a0f6c22c44ad8086019a22cc0250672054c012890f01d62f821edc0af00ba0f341ed82030893076411d843d804a0ce427b86a7165d0f6e10180eb06720f6c1f4806719ea31da1f4c2030216252c0fd8b0e87b70ce41f481d900ce08ec2108cf505a90f3601282c705d706545e942c7804a0ce417485cb0b7e329c021866519da189c033844902c22e5a11bc0af18aa02bc5a0805d08f630e4174822701d631741e0835680bb0174057823702bf30c461484af0131031e0c3862a80bb08dc02e80250a3d01760578237018e01741e68b4080bb0d045cd8b4117ae2db45dc87c30bb6005c2e285f70b8e18ac04e800d02ee057c1638c56801b0cc402d805701ea017404482eb0019031e5a080c7079b0f345b640c785d20cc41a08b9b16da005c5dc8ca70c0a031c0bb82c50922019c1258375087a317a063c01711a6016c5f980f50492) (q (ReplayFast.packedGroup 6 0x54c02e419189be2e7a0a9c0a309be2dc400c8152830b0414205417f80ba01140b6c4df1895057631d832880970cc449f804b01ea0574245844082bb095c06c400f8b7e1a3417b82fd088a003a09ac14b0811040e2758c5e81a70174062c4eb01a5025e61d8c450b062e5a02ec0c5012e01740818c25167a304c01285bf075210fa081c103026a12bc0a9c211068904f60a78c32826b03bc1a24103986a308c5a680250541031604b805d018a040c61d812d988a043c5cb4103868a040c61a8b95021f107c23f410388f202f60128ba7169a0cfc0c080bd16f1031604b805d018a309461d8c4501df009410840c5812e01741a280c501bf30d420f84af0815031602e8097061200940628479068a0d2c5e28b4d17c627142058c7b082a13fc1b0803518de31e4196858b00a211cc549853101de078a062c34b0216037c1d281fb02ee0d6418981e7041a229411d8209021d025e02e8045186e314c6138097008a11e4629405d80ba040c0624115986e314c6138c150a2a2e62062cc2918722e6c0628c5e820713741ef8c3d185a03145cf40c986060bec17b83d507ce0b842b0803480ef03145cc405d80ee01746148c3918be305c125817d0921017602283df012e0d4426e8303074a30f4616805d0946306a04bcc37184e3054125817d1352005c5b5407780ee30a461c8c5f16da005c125849101230a8c2e24077808a0104216843707720d4418182f7060a00d2020c4dd18960d4417b802900820c62022c04909d2025c022810d17420cec00f8469001101160868b47008a025c60e8bbf00ee2f740488bf900460232048c10d009200240538b47177e01dc5ee8097129e07cc0f381db025a0274477824500f101de08680490012029c01d8097061231d452d807d01222dcc5fc876d003205c406e85cb0476091c2e28ce70cca075c2f9860706660c3c0ed807701920c7c03d83fd0205011e2758c58808b04340538009009203ac639822118b201145d08047003e0cec47e8bdc808b0434053804905d200e40f78b47008a2fe45ee86cd177e079c1aa409184be07cc0858b0901a210ac3e540838582020a01cc191129e07cc35981ff00722b12023c20303b2253c08a8090808b06444a7813d008e01140ab40bb86021a9c0a584830662131400740a7809213a4006c10d0012088462c800d17420214638400d821a30fc63a822118b200240068bf90eda008c12685c518e20ed42a9400d821a01245a3803b187e31d41108c5914b2296c0ac800d183a029c5ee80bb025b00645b940bb8a7a167c41a823d0486051c0a48184814f04341108c590012012417480bb014e2dcc1dd801906ad00360868049168e088462c82e903222dcc1188bbf00322f7404e85bf0bb617d400686a6821b025c0248009067211a400c837a820b007c0b640e796662d6c00c86a680c70f4403140d389be315a05dc1e51025025e04b84df0091025e31e804881070b440fc816080130024024807389be31a2026c3311292020c2684009801201242748097009a0124039862f0147137c63740738802088402680a3009201cc1b6820501ce253c3da887c814731143178c3880e701341108049032a01cc174807d07e2096c1e180490176069c073823318be10543da859701fe0b5c4984073825a096c1e18153026a2ee412e81e711050136024804d09be2f6a026c04d044201cc0518049040e253c03382e90456089a051cc451872107c19c8d0d16d10136039822101a60654096810501ce028c62e8c7b18422e945bb8019083e060c02f804d02fd028e07383c104820bcc051865518be308c5bc8cf9003219ea082c04905d2041403387b5021a117400a84970b963174332852081470f041b180a2820b097c08583e506ea03440fc820108ca1f2c082415398be2de400c815280e70884024815d01d631145e98c3907ea01cc20f8b9702ee11dc18583bb01ea0c420aec0d3032a137c0f781e902b907be1018882832b31146218363187105561848226826b18bc0ca801916f1043663d854518bd0026004809784d60122004c097001208841e1815c817718bc0ca801f174d025e004804909d2012413580490786088404b810d026a18bc5a680bb184504d65a08c170177052c05d410d882e220c07a841a812f056419c820a80130884004804909d208dc073809717b22f8c5c68bd7003e120204bc0e7012e31545ce801f168605545a1807302ee083a04bc0e705d2069c04b87b5018207bc09a8125021a224413bc06d16c9025e0738097026a04345a98b6506ca2cb2086c0e7021a09dc5978b410026120213bc0e71a360d945cd410d9a36305a04bc20d00e605741dd8311012e043411c82810a9108de11b8bd917c62f5c19c841f1a1a2d6a11bc533046e294c5288c5516862dbc19c80190896339c1778ca3089e0c7423a82ff079508de11b827700ce010c62f827f96da0f645dc427785d20dd420a8ce10776009c133c4b30956110211bc3310672317c5b68bb907b2019c10ac8d3113200a468184b5088206c20f7c20d00e60e2c2098235043d05561b28c18826b2d345d38b791846060c06ac013017900260248009044213a406a40e786720d045cd40d581aa319c6328c55067204d206ac2e900fa0fc40e283c304b607bc11b821501aa1ed406088de81ab01f40e2821504b60f0c06a8c5f1846) (ReplayFast.packedGroup 6 0x60400e8b3910fe13dc2e28697047617dc0358bcf013a075c0ec81db03ce09f404380db0cd501ae5c98b390606059c610812516ca01ac2cb805f02ea1c6203fc05d00fe028c18480670f6a008c20540a380fe00cc05180af89de30a2051c17f06ba03dc1de806680ff017403f80df00fe017401980250082084422d8c2280df0104019806e80ff0174020803300fe2ecc61a8c1118520d440578bd10146034c61940a3878a07c412e8b3a80ff0174020803300fe028c05b80e1182e11ec22d40e186a2034e32282f701730c0c1708561057502de1ae80b704a6317205bc3c50705028e02e80410146059c05b40a38066017402080a318ba02bc5f040a3814602de2788bd6815f0d4405740a380ba00cc03f8597008202bc1988351182e11ec0be81a880ff0104037cc2308b6005c5bc403380ba01bc019804101d601dc03f8c35172a30cc5e8801f067e0f142a6407f808203ac01280b7008201dc03f83c5017a0d24252823b03ce07440a182af1a5501fe5c68be3030201fa019c06f008200cc0518c3501d630cc11181e7040612941e28bd08147017418487b5081900ce037804101d60fa40198c3517a230cc1e28325094900ce012804100ba0fa4075803301560cc405180b7842231ea051c3c50a9a028a055c2fb00521aea051c3c5178a2d3419288f680670d2c02083e901d62f8c5f0834901a608ec5ed8bdf03ae088c43681e103ce07fc01984a503160eec09f82fb05f206ec1ac830505c200d42c584fa80df01bc02e804101d6028c62f8c5d0b2e2e6c614801d18ba2db405b87c316820cc434d805f001d028e0558c35008201dc5e880eb18662e545b38013014502ae02080eb09ba057c03b83df17b631b4051c5bf0d360f1419280aa80ef080c05f812e80df0174020807701d601f462f8c2918ba019c3da824f0b2e01bc52b8177025e2f5a03ec0eb0c8a0d4417b8223080a080c07e83ef050e29cc24482dd063101de03a8c5f177203ac62e83e916822f5c1e2832504b901d6075864506a20bdc1118405040600a41f7405d808a1064026805d0082011460a853502da309a02ec04d00a306dc020404d808a3124629804100ba311c20f804d15522e62026cc4918a6311c20f8051184e0db4628859700722fc4060802300ea01f417683f1009a153203ac1ef17a90146012841f176e01445f8824f01d62dac0ca8c5080a30fa4075805080bb01141dc405197aa19e46284041808a0144020803708310146028805d008213a45cb8b3d184a060403a833f01aa2da203ac4e718710176051805c800b061c0c1800480bb01040fb804100ba014403a8077068a136c05c40d3837206fc49640b986122e7c19f846a80eb01d402040b797362d046148b6d03020352051c4e90081014602084e900a2028c05b8b3d17de309460983a9092902de02081f70146014402084e700ce136c12485271835028e02080a3008207dc02e804109ce079402884530a46046a028c0410ab602dc02884e70172290c51f8b3d184a30e4609802502fa171c4d486210c561f0409c815b028e052414a827504a102e6020807700ba01042738051017230a4608814b16ce006441a85c717a218840ee813c8173010426d8c1b16e21f341b3405180a20104051c4db18790146028804100ef136c5a24051808207dc028804109b62ef2028c04109b6010402e84e703ca01d4012834b0816105403b89c518da31ac1b084ff00a200d42c285311526078c142828a80ef0094205841517b631ac08581fb0d5e2c2429b8313052600ac298407589ce046a02ec04508320106022805d008201d403b4097813a313c21388ee80ef00dc60a8c53186e309c08a80e302fa128c62382c517aa067c5f840418082017403ac045006e05b2020c04500ba00dc61b8c53176e309c03b804117e201d46238b6b084a092c06e8cd90172181c30486610d6e14145664075808a137401b8c4a808300dc6138c3718a6010423c8c46808310ec020405d8146017404b83b31871017605180d300ba038403381e501e2019c03a8b8b07b22d4a03ac29d00ea2ee2078cba7053a317a070c0a300ba03c45ce8bf501c20f4a03ac01b049a108c55e85c70b8a19cc31c860700ea29da078c4eb0146017407881cb03d22ecc0708b8a83d3124c1ec85c716ce2d4c31585d083972fb45c787e306fa0fea078cbff174e038461a40a381a6017405180f11876072c61c8bef0046108c20541cb98762fbc211835109d6309401085ff05f503c606980f109d6072c0f2c34518a9072e051805d01e213ac3da806701820ad413f80230396278c4ef83871a4e010c0fa83f708aa0cd419e86868397137c092824d1836072c440850d0f9e03745b841cb87b201b20caccd91a022b72078c0d301e20c9c1eb40f180ba09bc05180d3032a03043da8067049a03c45d98bb90a4e148c5d840f180ce093407881251102072c13b8cd90c1613e20e5cc290a4e305a078c0f10a4613e45b3860b19b103c66148b6d01ba02e43f6817701e2032e09f82cb059d01d603a80ca832b0d4426e8bf7177a093421182fb077624bc336860519b22dc2051c0a3188a319c02e8bff01a630d42aa85271846148c0bfc3df18bd01d603a81ca81a7011461b8bb700ba2fc45b5804518a60f64624405d82fe034c02e8c451876107c5b481538032102a02ec0d302fe)))) (q (q (ReplayFast.packedGroup 6 0x139c004803700da311a03fc07909c6315a03ec3b5139224e418a855d05ce1fa414884050592155c2974079801200dc005c00d00d5002600584db001101d60008c58801300242798073800231a2037c4e5008901b627080448013002c26d8009189501ae0008c4c80130024270800a80bf000463a405d85da153202dc48b0051002e000800b09ca01ca020c09d0c2d002e020800b09e601460008c62803300645bf4041801613cc0008c2f18ea0104028807500f9010600584f3000231d4617804100a303bc62c404189e630fc63a8c2f06a2191417b83bb00a22fe405c804080a324bc0d7866d03ce189c2f8814280830d4405583510191002e0058041001f1364625400b801630ac02d800b801e00e4005806701d601440048c35184a244455a81e703922f42028c00b001e00e4075806700121ed44888ab503ce0174028862d08f22f4a02ecc4518be2f8c1e185e28017002c615800b00b700e46338c550012016c488400b801600e4007800917da30cc61a8c2912220f040f381af184a080c3168bd08017003c01c819300121ed448881e70016080c40c849717c101465dc8bd700a22d02005c0670326002c20e84971885002e61c8c5f18ba0f040d74005800a002c0d8400f80720024488800f18ce30ac62a805b804a2eec0f38b4300b6080c5ec88f701d60f24689405b88f230ea007c0090d52066c01c800f18522d9c1d58b3b003206f4353833100ad01461e1838c801f002401c800f1222080c0cd86a900a60eac0de80570662243c0738bd6801f002401c804d156a066c029800f0662243c3538b32809b1aa40cd82b106bd01060268c4c8073138c019c001008a3132010c3b705cd003e0cb81fd028613243ec400b845211042558026800b12a425983eb0015000600284e9000200dc27e810d000a003c60a804104aa12fc5f8400f89fa00040868037184e000401b84fd021a0014020825517e200845db8b3f001e2f542e28607006610540284033873a0dfc1cd400f89fa09a4020400589fa043400080370082314c0028b99006630540078bf100721094049848717aa0294628400f800200dc27e810d000a2e640198c150306003c02084eb129e311c0f3801f067e333c4a3862101ea32ec28e80fe8067003c000803709fa04340028b9918a600cc5f884eb052e311a019c00f000200dc27e810d000a2e646298bb7008213ac12f894f188e069c436826903fe081419f80b317aa168c62885970f42027459f400f800200dc27e810d000a2e64613801d18a62edc0208033006e13f40868b99184e060400e805b188e003c2e48bf080b700dc27e810d043603ac628400f806e2cfc5cc8c27003a10ec134839d07360dfc5ea4005800a003c000405196d6037466c823f04f900e601b81b6801f00dc27e810d02d90016000803709fa0434613800517e20084007803380663052007c001006e13f40868c53008203ac6288597022e309c0028bf1049e00845db8b3f01522f54058809d0f3a17240d5809f02ee10542c9805a800b13f40868001006e309c0208005182a14d4007403389fa116c020400f800200dc27e8050800b13f40868001006e309c5db8041000a311c012803709fa043462980eb18a22cfc0548bd50b8e1adc00781e703aa07640ed823b00f20ebc56e400f806e025a002c4fd000204040204001800a09ac0004005800213a427e8004800313f401984db185a13f4020800f007200cc26d8c57038a000460d4039807213f42a88032807313f4019805d09b6003c01c8453185a2ae427c8c56807313f4020803304d2136c0078d2d039e098c0f38bdb185a014c01c8c6c80a7009423d4039878a15f41418678801f13f42738032800b001402e803309d6019c11280c4800b00cc007805d007213ac0298005083e0414673833f0321014e02e800f006600e401984eb16822e6c0ae8b6c800b2e9c5a6800518bd00e6020803900a6017c20f806b081600645ac8b2d129e079c036840880d7054c5ad405f808200e42758b4117722f5c4a781e70269014e2758b79169a317c00c85c70c4212344a7403984be042c4cd80d1051e2b62007c033001e137c60d400f8066010412f805d0072014c007841f0309012e12f869c801f00cc020805d01d6097c01c805309d62e6c5a08c5d16da165c009805f0d7a012c34f800e80a72e9c5a68b7902060cfc17a4033806630ac633805300d62e740c0837680d700cc0298c2b18ce0174020806b183205f41bb406b98ce30ac5fa824f0042074c10c8c650b2e01f406087b50bfa24340bb829b019609b2029c033185601040298b9d00d6028c60c406b806630ac0298b9d003a06040208c6700ba03ac6328b6f0b2e2d0c35e80d500be1a7c198800e80a701040198c2b18ce2eec02e8b6f002e014c22d8c1880a72d0c1f480eb01560d2c5ec8c65066217142e3809d0bee1a5450c8177027e050c3f281e708e2014a019c05d008200cc03f806b00de30d45ca8c1117da108c0578093090e2f440b38c3280df01bc020805d006601fc035808706fa02dc24f8040816f03dc5c7408786fa308c5f58b93049e108c0c085fd074e30840b38bce80d701fc019806b010e30d42c18b94810f010405e8535083e2aa45c9406b815e00cc03f81a102fe021c03540a3803a116a043c04100fe057c22d406b8082017460b8bb11726) (q (ReplayFast.packedGroup 6 0x56402d8071040e00b40f0819d010209b411c892480b700cc26c8c4b00a600cc27084d90262016c2e5867317b60f0c11388e918dd016e0298b43177602345ec405980ee00ca01fcbb516d230e40d98c44800702940318003007e139c03e403f807e019c5da8b69187206cc61e84db188900fe49c83bb00b602c2001c063014a000a010c309036d000e0598053016600cc001893907760e240d2802100b6314459f8bb713b20172001c3b5139224e4214825509b615742c3856b0ade07640eb80fd03be02a401f82b3069a03940018518804300cc05989391392122420a83bb076a04c411381a50aba016c14983f305c60e5c20386c90b4a0084297884106360a2402c826480c73104059806300ce2d246278bc116ea0c0403d40638142016e0b9810b00b610ac10b839300c5028662780530141029601c80a481670c240988226814b0294057c4e10065029601984d9014a31ac057893881632ed461b8b3d029a2f4a057c3bb168a02b65de8bdb029a312a055c1d903ae15040f087e90a55029640983e301d2044c0b440a3882a0b92050cbc117be02345a4409f831e146c03481c2813b16fc64980ba813710840664099836212cc01340939336042c50e407b802a04ec34485f3077603741cc839d073e105403d823f02e10166198818f023e0162048c09b11e1022e01284f4810b052c35382b901f101be0f588f6803b0e941c0889880270074009406b89fe0d841a58034802706340098ba88037006c058405f806e0792026c3210141007600e809e8037006c091404780123062006c00d0095002e005804a80130024025401f803e011c5ce80370099011e023801f0321011e00f8047009b2e6402284d9003e2e7a023c047003e151a023c01f172a2e9c00084d301de2e6a00fc06f003e157c028401f8096007c023800109c23072023c04b003e013460a8c2300023074271810f182d007e026804b0132007c20c806b09ca314c0008047188e06dc0488c36808f309c0bd841f008e30dc125832f0c56028c31440478a22309a00fc08501260214045801f0002011a00fc01f0422017a045c085013a000402f808b187d0276000834f185d021627284e1013a138c6148c5f010a127c28a8c38813b138c04281870c42084461a82a5169902662088c790132043c0268c4e81330dbc62d4091899e138c28a8c748117000428a8c2e809b01bc025804d0aa23064174808b044e022c61d8045030e126c2ac408b98ce01140538c55030e18ac2ac817b065d01b62718c16809b013403680ae810b007400f8c2880df01bc01b800f801e01aa03fc03709b201aa037c04509c601142728045009601bc270804509b2315c02284d900fe30b40bd808518f2031c197407f808a01e626c8c1a80df012c03c807f00de0214618407f806e089a037c06f013101e660b8085183d01be19d81cc809701bc048804a80df00dc019806f01d60ffc03c806f09c20c24134809d00ed01e6037809109b2138c13480ab00ef1364635405d97b200dc5ea404b80ba01fc5cd804b173a13845d3841f00de13945ca802500ee2e341018199015a05845d140778cf22e9202ec04b0abe01e4025806f00ee31442728c33003a138c62e833b09c231ec02e8be104060664056816118ed01de03c804b00de01fc27084e5014a022c1018199015a05040a1816100ee055c0bb822f03a208ec4d48c30814b0bb4052815107f102966138c53188e0074340408b97aa2f8c0838bd680ff138c02540798096157c02584e309c20fe408784d918dd012e0258001174101de00e8676809700cc03c804b014a01dc045801d016501de6158c2f1852160c0fb8c34809701bc025807680f313ac03f808b0002014403c81e7099e2d1c5ee8c73003a2c4a052c4e90002029402840b383ce00040288079168e2f745898c728163124c5c840ab806e04ac4e48939086a0fcc054c4bb072e246a04ec03713920a7c49c409789b230b2048c0eb00dd012e037812f0096080c0c4821f046a050203fc07700df01bc03f8b97012e02ac04c8c3880df01fc0378097172e2cf4612801d187616fc2ed887f0cb60c0447d845114460eec5e980ed188501fe03f809d174e025c02284e5172a057c125809080ff025c03f84d9008901fe055809d00de01fc0548c5e815f0cec00f84810d4e2d32054c0a9185101be03780968157025c053c4e30089027603680968027004c5c1407d89ba01f204bc097013a314c61b80a7184e2e64054c24b003a024604889a8814f05b404ec09d006e029c61c8c3b012e04b2053c09d076502960528c58813b025c000809d068a029427284d900fd029663a810f1741027604b809d09c6317c5cd8b6d0026171c31c84e51852092c2368d16813b000463a8c5917422dcc27586bd185e331404e8d16814719c42a9839f0fa1027e01285b4813b079c045409789c2024e26d8072811702fc0a1407980022efa006c08b00f209cc006407980f2022e27080a680ff31bc23c8c2c80f3002c0228ab5009a24440f384e5001213645ed808700f201fa043c025095d01fe5e28479176501e62e285f718de11e459d8c31084e022a026c3ff0089002e0b2800b09c20134004803700d5013600584e10091002e00584d900f1002e03f8309001200dc005804d034a31aa03fc07f09b2002403f84dd006e029c623407f80fe) (ReplayFast.packedGroup 6 0xfc0148b40800b00bc001803b003e011401182e9014e00f4012800b1776319451a801d17b2019c2a88004801700bc0018045004600ec053803d004a006400f82e900162f0c5318a65002600dc5f0806709c20012005c00b005d00f6001802f18aa31742708c5f0496014201dc009008a308459c806d000600bc02383c10111008e0178009004500e6656802e806f00bc0038249004a171400d81f500860e1c07d82c50c0e0dac22a83f708fa05e41b9809a806b0564017c05d09be016c02e402b80060852013c003004e099c04c4011802231d2004c0090007000c01b804e8053138c024401383d6239c00d80128047001c609401d8f7a001a00dc5d3000d006601d801e802b138c02f401383d623dc020859f106a0f1c08e8299028e0872001c00318d5003601b811100520bdc17d83850a85002e01285088007000c01780150016003400980231901004e006800300260c6c01780150016272400c84151985000e009831b005e24e41dd8015076a003400d8003003a021c614401d95ee330c60b8be5178e01bc5a74003802600bc49c80030ab60f741e889c90e96058c223801d003d006e001824b002600bc1da805301461872006c00b006e003403f8c4a802724e41da803713920b9c244801b0096004c0958d21057a015c0cd8032803724e44e48489076a0b9c202803700560fcc01780030ab606d469081a5057a006a015c939076a0b9c20282fd1392122401783bb002a002c01b8813002604ac1a982bd006a0064058802a806b00d4019801f09b20acc02b80f502ee02540568b32806b0134018cb3906ae305200cc04d01160064011401392720ed4173840513921224009802f806e00e2015c68918fd008e0038c848037226400f4015806e139401940138006156c1da80371392119c094400b8006156c005801309d6018c01e4013801600540f083b50732000c2ad855d036a137c2c8400b876a00540f083990006156c01b801301d615740da800a8027006c26e803d002a077c0f083b50732007c00983d1005d004e011801b003e00541da839b03c2263426e803d05c60a240958399091200ac1e78035065601a4173835305fa004a015c01503c20ed41cd83990912000c2ad80370aba0fcc1cb827105cd004e1cd83990776004c02b805502ee033c0ec81e702120134344401387320eec009868880370714001855b003613b40188c1a80370ed41cc801503c2000c2ad87e90aba204c1cd80ab0a56101c01184890776100c271831704c20adc173811905fa006c3444023838a00dc0aa8125076a0e6c00a81e1131a0e6424481c50006156c01b8023007a04ac171802b00fe0a241e7816f006a13b404f801e807b0ed41cd83990912000c2ad8037034a070422383710fe100ae1da839b002a07844c682e3073200ac0ec86c9011e0342015c3b5073215742bd801503be0e6c20a8489000600dc11d802b019e00f41cb82e70636159435b8cbb197e18cc187403d8d560fca011cc17000e321a00ac3b5073214bc0ea8407045a15042ab400b809e1642001c3b5006e0054001800b004627241cc8489007a0a7c1f9812b0152013e26c8032807b00dc075800d18a5008e20181210016000c1da89c907320c5421883170096068c173400b80060ed4409804f0015000e0018c23002b000c00f84e709b60ed468a803713920e642148433004600f415e827900ae204c03b8c1700e20054641402389ce0ed4173842909b60b344e480f30046015a03bc00b0316049a011c31b076a00dc019819b09ca305c0268076800700dc0578002802b0eec17e86888007000c01b8c5280072d341da80030cb60e641dd88fa800700540018c4519e62d340a78c7a80070ed401b81c500060e641cd84890aba008c1f980830fd614bc0f087e909be30d2011c3b507320e5c20382e70a5e07841384015806e005403d81c50006008a03dc3b5102600542ef807d00f62f2203ecb4d19e623e40f58be280f70ed4409800700462d4424e8be6804730d4275806300cd00562e58ab9002a008c5c284eb171101de2e5866515ee0c3a039c23b01ae036406d80f504fa071c0204071804615a2031c939076a137c12f80aa80370df400d40618002307202dc07309fa016a02ecc2d09b20004617405b89ca31a2008c4e3003e317c16c84e506b6194c17e8c350776001c0128b4d0b7e052c2ed8c93026e09ec109801103ce31ec0488be280b3071400340518f7e18d466d403f83da000a018c097000f001c016c4e300020e52003c003005a00c4029800118b208440034031800600b426c8c5700a61364270821118dd00b6001803700a2000c01b855e8007007c0168159186e01242718003005a056461b80491876138461c8025186e311422f8bd3007e2fbc0858085167900be05a8092800b042c002402d805a000c0598059015e014c000803b005e31445db8a49148a311c62985cb083e1204332816b1a4e0bc41d183a1077e0d0a017c053005e00c41e0893719461a24693839f06620bf43da889900c20e92018c053013a2d2a017c5cb0b8e16fc32d86730c4217d402d83c1144606b465182fd073e0cc4173831b005e2f5c0188be280b731745f0848f18f50166029805b00ce016408585290009016e2a88bbb18aa2dbc0d98c6680b331945dd8c4917b228d45a1402d8166000c02c803309c2))) (q (ReplayFast.packedGroup 3 0x20d468b80c3169a110c63340158056096401340138016007c04e8b32801b00bc0058067028a00cc0048007024a17141628cc509c200bc00180350016001c033824900b21ed4060826f007204cc440400b801201e40304005805e00240008005183a2dcc6398017168e00bc2848006800b000c0178005001e007c00484e309c20d6c00680670016011c5b28bb1182e308c27c860b05bd002e001802f000a003c271801f06b6003427087b50ca60eec02980071a4e0052002c02f0006001402c82e90012011c61083c10016305c012803080170ba40048020800b000c017803505d2011401d800516862d2c1e084e1169a) (q (ReplayFast.packedGroup 2 0x2f5a009c02f0006003c0058001001a0044003805f01de01d2006c003001e000400f800509b600342928c68801b0194004c02f0016001c001800f000a007c03580530002002400d88350b3e019c061824b002213842178073168d000e017800300a600240058007003e0ba400680af0b8a331400a801303d6) (ReplayFast.packedGroup 1 0x5a00bc0058001000e007c00280530006003c02f8009001a004400985250422))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23275 : (runProg 6 (evenMask 217) (s23275,get4 s23275 0) p23275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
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
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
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
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h52 h66 h98 h116 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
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
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u54 := (R u52 (R u50 (R u49 Z2523 49) 50) 52)
  have u58 := (R u52 (R u50 (R u49 Z2524 49) 50) 52)
  have u18 := (R u52 (R u50 (R u49 Z2526 49) 50) 52)
  have good : Claims4 f s23275 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z5181,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z1398,Z6246,Z1398,Z1398⟩,⟨(R u48 Z2261 48),Z7432,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3437⟩,⟨⟨Z519,Z5368,Z519,Z519⟩,⟨(R u32 Z1534 32),(R Z6430 u54 54),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2408 48),Z7580,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3759⟩,⟨⟨Z740,Z5738,Z740,Z740⟩,⟨(R u52 Z1828 52),(R Z6644 u58 58),(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z2796,Z4763⟩,⟨⟨Z1164,(R Z6014 u68 68),Z1164,Z1164⟩,⟨(R u112 Z2071 112),(R Z6973 u70 70),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3182 u54 54),Z4956⟩⟩,⟨⟨⟨(R u1 Z211 1),Z5211,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u32 Z1426 32),Z6318,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2313,(R (R Z7499 u18 18) u82 82),Z2313,Z2313⟩,Z3505⟩,⟨⟨Z569,Z5413,Z569,Z569⟩,⟨(R u32 Z1581 32),(R Z6474 u54 54),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u48 Z2461 48),Z3856⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5780,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1945 u34 34) u54 54),(R Z6702 u58 58),(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,(R Z2892 u116 116),Z4804⟩,⟨⟨Z1197,(R Z6070 u70 70),Z1197,Z1197⟩,⟨Z2140,(R (R Z7091 u18 18) u82 82),Z2140,Z2140⟩,Z3258,Z5035⟩⟩,⟨⟨⟨Z310,Z5254,Z310,Z310⟩,⟨Z1476,(R (R Z6358 u18 18) u82 82),Z1476,Z1476⟩,⟨Z2342,(R (R (R Z7519 u18 18) u58 58) u82 82),Z2342,Z2342⟩,Z3589⟩,⟨⟨Z628,Z5561,Z628,Z628⟩,⟨(R u96 Z1644 96),Z6526,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2484 112),Z3876⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5836,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1996,(R (R (R Z6798 u18 18) u68 68) u82 82),Z1996,Z1996⟩,Z3035,Z4873⟩,⟨⟨(R u96 Z1247 96),Z6134,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2203,(R (R (R (R Z7212 u18 18) u58 58) u74 74) u82 82),Z2203,Z2203⟩,Z3320,Z5068⟩⟩,⟨⟨⟨Z366,Z5280,Z366,Z366⟩,⟨Z1510,(R (R (R Z6392 u18 18) u58 58) u82 82),Z1510,Z1510⟩,⟨(R u112 Z2376 112),(R (R (R Z7547 u18 18) u54 54) u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3666⟩,⟨⟨Z678,Z5694,Z678,Z678⟩,⟨(R u98 (R u66 Z1751 66) 98),Z6600,(R u98 (R u66 Z1751 66) 98),(R u98 (R u66 Z1751 66) 98)⟩,(R u117 (R u113 Z2718 113) 117),Z4744⟩,⟨⟨Z1070,(R Z5887 u74 74),Z1070,Z1070⟩,⟨Z2025,(R Z6934 u70 70),Z2025,Z2025⟩,Z3115,Z4917⟩,⟨⟨Z1340,(R (R (R Z6178 u18 18) u74 74) u82 82),Z1340,Z1340⟩,⟨Z2230,(R (R Z7318 u18 18) u82 82),Z2230,Z2230⟩,Z3372,Z5122⟩⟩⟩,⟨⟨⟨⟨Z161,Z5185,Z161,Z161⟩,⟨Z1403,Z6268,Z1403,Z1403⟩,⟨(R u112 Z2275 112),Z7460,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3447⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5372,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),(R Z6440 u58 58),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2428 112),Z7769,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3763⟩,⟨⟨Z749,Z5744,Z749,Z749⟩,⟨Z1871,Z6652,Z1871,Z1871⟩,(R (R Z2810 u51 51) u53 53),Z4769⟩,⟨⟨Z1175,(R Z6030 u70 70),Z1175,Z1175⟩,⟨Z2083,(R Z7015 u70 70),Z2083,Z2083⟩,Z3193,Z4961⟩⟩,⟨⟨⟨Z251,Z5223,Z251,Z251⟩,⟨(R u96 Z1444 96),(R Z6330 u54 54),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2327,(R (R Z7504 u18 18) u82 82),Z2327,Z2327⟩,Z3522⟩,⟨⟨Z588,Z5422,Z588,Z588⟩,⟨(R u96 Z1601 96),(R Z6484 u58 58),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2472 112),Z3861⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5813,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u98 Z1956 98),Z6710,(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z2991,Z4812⟩,⟨⟨(R u32 Z1209 32),(R (R Z6084 u54 54) u70 70),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2159 u58 58),Z7110,(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3262,Z5045⟩⟩,⟨⟨⟨Z320,Z5259,Z320,Z320⟩,⟨Z1483,(R (R Z6367 u18 18) u82 82),Z1483,Z1483⟩,⟨Z2346,(R (R Z7532 u18 18) u82 82),Z2346,Z2346⟩,Z3616⟩,⟨⟨(R Z640 u9 9),Z5565,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1648 96),Z6572,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u52 (R u50 Z2640 50) 52),Z3881⟩,⟨⟨Z997,Z5856,Z997,Z997⟩,⟨Z2009,(R (R (R (R Z6803 u18 18) u58 58) u68 68) u82 82),Z2009,Z2009⟩,(R Z3048 u121 121),Z4889⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6144,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2209,(R Z7247 u74 74),Z2209,Z2209⟩,Z3326,Z5072⟩⟩,⟨⟨⟨Z389,Z5298,Z389,Z389⟩,⟨Z1514,(R (R Z6398 u18 18) u82 82),Z1514,Z1514⟩,⟨(R u112 Z2386 112),(R (R (R Z7557 u18 18) u54 54) u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3684⟩,⟨⟨Z689,Z5704,Z689,Z689⟩,⟨Z1765,Z6614,Z1765,Z1765⟩,(R u117 (R u113 Z2725 113) 117),Z4750⟩,⟨⟨(R Z1119 u54 54),(R (R Z5956 u68 68) u70 70),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2029,(R (R (R Z6948 u18 18) u70 70) u82 82),Z2029,Z2029⟩,(R u117 Z3133 117),Z4922⟩,⟨⟨Z1372,(R Z6184 u74 74),Z1372,Z1372⟩,⟨Z2235,(R (R Z7389 u54 54) u58 58),Z2235,Z2235⟩,Z3388,Z5140⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5194,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1408,Z6290,Z1408,Z1408⟩,⟨(R u112 Z2286 112),(R (R Z7489 u18 18) u82 82),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3460⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5392,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1558 96),Z6448,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2432 112),Z3822⟩,⟨⟨Z765,Z5748,Z765,Z765⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6682 u54 54),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z2823,Z4775⟩,⟨⟨Z1186,(R Z6042 u70 70),Z1186,Z1186⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7070,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3208,Z4974⟩⟩,⟨⟨⟨Z263,Z5229,Z263,Z263⟩,⟨(R u96 Z1451 96),Z6342,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2332,(R (R (R Z7509 u18 18) u58 58) u82 82),Z2332,Z2332⟩,Z3540⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z5531,(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨(R u96 Z1605 96),Z6498,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2476 112),Z3868⟩,⟨⟨Z936,Z5827,Z936,Z936⟩,⟨Z1977,(R (R (R (R Z6750 u18 18) u68 68) u74 74) u82 82),Z1977,Z1977⟩,(R (R Z2997 u114 114) u121 121),Z4821⟩,⟨⟨(R u32 Z1221 32),(R Z6102 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u98 Z2167 98),(R (R (R Z7202 u18 18) u74 74) u82 82),(R u98 Z2167 98),(R u98 Z2167 98)⟩,(R u48 (R u32 Z3283 32) 48),Z5058⟩⟩,⟨⟨⟨Z346,Z5263,Z346,Z346⟩,⟨Z1489,(R (R Z6373 u18 18) u82 82),Z1489,Z1489⟩,⟨(R u48 Z2351 48),(R (R Z7537 u18 18) u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3620⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5581,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1652 96),(R Z6584 u54 54),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u52 Z2645 52),Z4733⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u116 116),Z5866,(R (R (R Z1038 u68 68) u82 82) u116 116),(R (R (R Z1038 u68 68) u82 82) u116 116)⟩,⟨Z2016,(R Z6838 u68 68),Z2016,Z2016⟩,Z3052,Z4906⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R Z6158 u58 58),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2219,(R (R Z7308 u18 18) u82 82),Z2219,Z2219⟩,Z3333,Z5091⟩⟩,⟨⟨⟨Z472,Z5304,Z472,Z472⟩,⟨Z1518,Z6406,Z1518,Z1518⟩,⟨(R u112 Z2390 112),(R (R (R Z7561 u18 18) u58 58) u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3704⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z5714,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6622,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u117 Z2770 117),Z4754⟩,⟨⟨(R Z1145 u70 70),(R (R (R Z5974 u18 18) u68 68) u82 82),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u48 Z2045 48),(R (R (R (R Z6954 u18 18) u54 54) u70 70) u82 82),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u117 Z3145 117),Z4931⟩,⟨⟨Z1380,(R Z6198 u74 74),Z1380,Z1380⟩,⟨Z2239,(R (R Z7402 u18 18) u82 82),Z2239,Z2239⟩,Z3399,Z5145⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),Z5203,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1412,Z6304,Z1412,Z1412⟩,⟨Z2308,(R (R Z7494 u18 18) u82 82),Z2308,Z2308⟩,Z3498⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5396,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1575 32),Z6462,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2436 112),Z3830⟩,⟨⟨Z773,Z5765,Z773,Z773⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6692 u58 58),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R Z2838 u115 115),Z4785⟩,⟨⟨Z1192,(R Z6054 u70 70),Z1192,Z1192⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z7086 u18 18) u82 82),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3234,Z4999⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5242,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1458 96),(R (R Z6352 u18 18) u82 82),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2338,(R (R Z7514 u18 18) u82 82),Z2338,Z2338⟩,Z3560⟩,⟨⟨Z620,Z5543,Z620,Z620⟩,⟨(R u32 Z1628 32),Z6508,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2480 112),Z3872⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5831,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1989,(R (R (R Z6793 u18 18) u68 68) u82 82),Z1989,Z1989⟩,(R (R Z3023 u51 51) u57 57),Z4859⟩,⟨⟨(R u96 Z1236 96),Z6118,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u98 Z2179 98),(R (R (R Z7207 u18 18) u74 74) u82 82),(R u98 Z2179 98),(R u98 Z2179 98)⟩,(R u112 (R u96 Z3309 96) 112),Z5064⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5267,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1503,(R (R Z6385 u18 18) u82 82),Z1503,Z1503⟩,⟨(R u48 Z2361 48),(R (R Z7542 u18 18) u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3649⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5658,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1656 96),(R Z6592 u58 58),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u117 (R u113 Z2708 113) 117),Z4740⟩,⟨⟨Z1042,Z5871,Z1042,Z1042⟩,⟨Z2021,(R (R (R (R Z6903 u18 18) u70 70) u74 74) u82 82),Z2021,Z2021⟩,(R Z3104 u116 116),Z4912⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z6168,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2226,(R (R Z7313 u18 18) u82 82),Z2226,Z2226⟩,Z3351,Z5104⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z5339,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1523 32),Z6418,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2404 48),(R (R (R Z7565 u18 18) u58 58) u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3715⟩,⟨⟨Z736,Z5729,Z736,Z736⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6634 u54 54),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z2780,Z4758⟩,⟨⟨Z1159,(R Z5994 u68 68),Z1159,Z1159⟩,⟨(R u112 Z2061 112),(R (R (R Z6958 u18 18) u70 70) u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3154 u121 121),Z4940⟩,⟨⟨Z1389,(R Z6218 u74 74),Z1389,Z1389⟩,⟨(R u48 Z2249 48),(R (R Z7407 u18 18) u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3428,Z5157⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5182,Z158,Z158⟩,⟨Z1400,Z6260,Z1400,Z1400⟩,⟨(R u112 Z2269 112),Z7453,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3439⟩,⟨⟨Z522,Z5369,Z522,Z522⟩,⟨(R u32 Z1535 32),Z6434,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2409 48),(R Z7600 u54 54),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3760⟩,⟨⟨Z741,Z5741,Z741,Z741⟩,⟨(R u98 Z1845 98),Z6646,(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z2797,Z4765⟩,⟨⟨Z1167,(R Z6016 u68 68),Z1167,Z1167⟩,⟨(R u112 Z2073 112),(R Z6974 u70 70),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R Z3184 u54 54) u58 58),Z4957⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5213,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1430 32),Z6320,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2314,(R (R Z7500 u18 18) u82 82),Z2314,Z2314⟩,Z3506⟩,⟨⟨Z573,Z5414,Z573,Z573⟩,⟨(R u32 Z1582 32),Z6478,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 Z2466 48),Z3857⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5784,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1948 u54 54),(R Z6704 u58 58),(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z2984,Z4805⟩,⟨⟨Z1198,(R Z6074 u70 70),Z1198,Z1198⟩,⟨Z2143,(R (R (R Z7092 u18 18) u58 58) u82 82),Z2143,Z2143⟩,Z3259,Z5042⟩⟩,⟨⟨⟨Z314,Z5255,Z314,Z314⟩,⟨Z1479,(R (R Z6359 u18 18) u82 82),Z1479,Z1479⟩,⟨Z2343,(R (R Z7520 u18 18) u82 82),Z2343,Z2343⟩,Z3613⟩,⟨⟨Z633,Z5562,Z633,Z633⟩,⟨(R u96 Z1645 96),Z6528,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2485 112),Z3878⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5837,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z2002,(R (R (R Z6799 u18 18) u68 68) u82 82),Z2002,Z2002⟩,Z3044,Z4875⟩,⟨⟨Z1250,Z6138,Z1250,Z1250⟩,⟨Z2204,(R (R (R Z7213 u18 18) u74 74) u82 82),Z2204,Z2204⟩,Z3321,Z5069⟩⟩,⟨⟨⟨Z377,Z5286,Z377,Z377⟩,⟨Z1511,(R (R Z6393 u18 18) u82 82),Z1511,Z1511⟩,⟨(R u112 Z2377 112),(R (R Z7548 u18 18) u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3668⟩,⟨⟨Z679,Z5695,Z679,Z679⟩,⟨(R u98 (R u66 Z1753 66) 98),Z6602,(R u98 (R u66 Z1753 66) 98),(R u98 (R u66 Z1753 66) 98)⟩,(R u117 (R u113 Z2719 113) 117),Z4745⟩,⟨⟨(R u117 Z1083 117),(R (R Z5899 u18 18) u82 82),(R u117 Z1083 117),(R u117 Z1083 117)⟩,⟨Z2026,(R Z6938 u70 70),Z2026,Z2026⟩,Z3121,Z4919⟩,⟨⟨(R (R Z1354 u74 74) u82 82),(R (R (R Z6179 u18 18) u74 74) u82 82),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨Z2231,(R (R Z7319 u18 18) u82 82),Z2231,Z2231⟩,Z3375,Z5127⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5186,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1404,(R Z6274 u54 54),Z1404,Z1404⟩,⟨(R u112 Z2279 112),Z7472,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3449⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5374,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),Z6442,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2429 112),Z7775,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3764⟩,⟨⟨Z761,Z5745,Z761,Z761⟩,⟨(R Z1893 u33 33),(R Z6674 u54 54),(R Z1893 u33 33),(R Z1893 u33 33)⟩,(R (R Z2813 u51 51) u53 53),Z4770⟩,⟨⟨Z1180,(R (R Z6034 u70 70) u74 74),Z1180,Z1180⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R (R Z7039 u18 18) u74 74) u82 82),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3201,Z4962⟩⟩,⟨⟨⟨Z256,Z5224,Z256,Z256⟩,⟨(R u96 Z1445 96),(R Z6332 u54 54),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2328,(R (R Z7505 u18 18) u82 82),Z2328,Z2328⟩,Z3524⟩,⟨⟨Z590,Z5459,Z590,Z590⟩,⟨(R u96 Z1602 96),Z6486,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u112 Z2473 112),Z3863⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5815,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u98 Z1962 98),Z6712,(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R (R Z2993 u114 114) u121 121),Z4814⟩,⟨⟨(R u32 Z1212 32),(R Z6086 u70 70),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2162 u34 34) u58 58),(R (R Z7164 u54 54) u58 58),(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,Z3264,Z5046⟩⟩,⟨⟨⟨(R Z322 u3 3),Z5260,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1484,(R (R Z6368 u18 18) u82 82),Z1484,Z1484⟩,⟨Z2347,(R (R (R Z7534 u18 18) u54 54) u82 82),Z2347,Z2347⟩,Z3617⟩,⟨⟨(R Z643 u9 9),Z5576,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1649 96),Z6574,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u52 (R u50 Z2641 50) 52),Z3882⟩,⟨⟨(R u52 Z999 52),Z5861,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z2010,(R (R (R Z6804 u18 18) u68 68) u82 82),Z2010,Z2010⟩,(R (R Z3049 u115 115) u121 121),Z4900⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6150 u54 54),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2212,(R (R Z7293 u18 18) u82 82),Z2212,Z2212⟩,Z3327,Z5077⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),Z5299,(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,⟨Z1515,(R (R Z6400 u18 18) u82 82),Z1515,Z1515⟩,⟨(R u112 Z2387 112),(R (R (R (R Z7558 u18 18) u54 54) u58 58) u82 82),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3699⟩,⟨⟨Z695,Z5706,Z695,Z695⟩,⟨Z1770,Z6616,Z1770,Z1770⟩,(R u117 (R u113 Z2726 113) 117),Z4751⟩,⟨⟨(R (R Z1121 u18 18) u54 54),(R Z5958 u68 68),(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨(R u48 Z2032 48),(R (R (R Z6950 u18 18) u70 70) u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3134,Z4923⟩,⟨⟨Z1374,(R Z6186 u74 74),Z1374,Z1374⟩,⟨Z2236,(R (R Z7398 u18 18) u82 82),Z2236,Z2236⟩,Z3394,Z5141⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z5196,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1409,(R (R Z6294 u18 18) u82 82),Z1409,Z1409⟩,⟨(R u112 Z2287 112),(R (R Z7490 u18 18) u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3462⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5393,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1561 96),Z6450,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2433 112),Z3823⟩,⟨⟨Z768,Z5750,Z768,Z768⟩,⟨Z1899,(R Z6684 u54 54),Z1899,Z1899⟩,(R u117 Z2827 117),Z4776⟩,⟨⟨Z1187,(R (R (R Z6046 u18 18) u70 70) u82 82),Z1187,Z1187⟩,⟨Z2110,(R (R Z7082 u18 18) u82 82),Z2110,Z2110⟩,Z3210,Z4985⟩⟩,⟨⟨⟨Z267,Z5230,Z267,Z267⟩,⟨(R u96 Z1452 96),Z6346,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2333,(R (R Z7510 u18 18) u82 82),Z2333,Z2333⟩,Z3542⟩,⟨⟨(R Z616 u68 68),Z5537,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1606 96),Z6502,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2477 112),Z3869⟩,⟨⟨Z941,Z5828,Z941,Z941⟩,⟨Z1978,(R (R (R Z6765 u18 18) u68 68) u82 82),Z1978,Z1978⟩,Z2999,Z4822⟩,⟨⟨(R u96 Z1229 96),Z6106,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2168,(R (R (R Z7203 u18 18) u74 74) u82 82),Z2168,Z2168⟩,(R u48 (R u32 Z3284 32) 48),Z5059⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5264,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1498,(R (R Z6375 u18 18) u82 82),Z1498,Z1498⟩,⟨(R u48 Z2352 48),(R (R Z7538 u18 18) u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3644⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5585,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1653 96),Z6586,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u52 Z2646 52),Z4734⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u116 116),Z5867,(R (R (R Z1039 u68 68) u82 82) u116 116),(R (R (R Z1039 u68 68) u82 82) u116 116)⟩,⟨Z2018,(R (R (R Z6887 u18 18) u70 70) u82 82),Z2018,Z2018⟩,(R Z3075 u58 58),Z4907⟩,⟨⟨(R (R Z1302 u81 81) u121 121),Z6162,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2223,(R (R Z7309 u18 18) u82 82),Z2223,Z2223⟩,Z3335,Z5094⟩⟩,⟨⟨⟨Z475,Z5305,Z475,Z475⟩,⟨(R u32 Z1520 32),Z6408,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2399,(R (R Z7562 u18 18) u82 82),Z2399,Z2399⟩,Z3706⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5720,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6624,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2774,Z4755⟩,⟨⟨(R (R Z1146 u70 70) u82 82),(R Z5978 u68 68),(R (R Z1146 u70 70) u82 82),(R (R Z1146 u70 70) u82 82)⟩,⟨(R u48 Z2048 48),(R (R (R Z6955 u18 18) u70 70) u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u117 Z3146 117),Z4932⟩,⟨⟨Z1383,(R Z6202 u74 74),Z1383,Z1383⟩,⟨Z2240,(R (R Z7403 u18 18) u82 82),Z2240,Z2240⟩,Z3417,Z5146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z5204,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1419 32),Z6306,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2310,(R (R (R Z7496 u18 18) u54 54) u82 82),Z2310,Z2310⟩,Z3500⟩,⟨⟨Z565,Z5407,Z565,Z565⟩,⟨(R u32 Z1576 32),Z6464,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2437 112),Z3852⟩,⟨⟨Z774,Z5766,Z774,Z774⟩,⟨Z1924,Z6694,Z1924,Z1924⟩,Z2876,Z4790⟩,⟨⟨Z1193,(R Z6056 u70 70),Z1193,Z1193⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z7087 u18 18) u82 82),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3235,Z5007⟩⟩,⟨⟨⟨Z300,Z5247,Z300,Z300⟩,⟨Z1466,(R (R Z6354 u18 18) u82 82),Z1466,Z1466⟩,⟨Z2339,(R (R Z7515 u18 18) u82 82),Z2339,Z2339⟩,Z3561⟩,⟨⟨Z621,Z5547,Z621,Z621⟩,⟨(R u32 Z1629 32),(R Z6514 u54 54),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2481 112),Z3873⟩,⟨⟨Z967,Z5832,Z967,Z967⟩,⟨Z1990,(R (R (R Z6794 u18 18) u68 68) u82 82),Z1990,Z1990⟩,(R (R Z3025 u51 51) u57 57),Z4860⟩,⟨⟨(R u96 Z1238 96),Z6122,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2189,(R (R (R Z7208 u18 18) u74 74) u82 82),Z2189,Z2189⟩,(R u112 (R u96 Z3310 96) 112),Z5065⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5269,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1504,(R (R Z6387 u18 18) u82 82),Z1504,Z1504⟩,⟨(R u48 Z2363 48),(R (R (R Z7543 u18 18) u58 58) u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3651⟩,⟨⟨Z671,Z5661,Z671,Z671⟩,⟨(R u96 Z1657 96),Z6594,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u117 (R u113 Z2712 113) 117),Z4741⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z5872,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z2022,(R (R (R Z6918 u18 18) u70 70) u82 82),Z2022,Z2022⟩,Z3105,Z4914⟩,⟨⟨Z1307,(R Z6170 u74 74),Z1307,Z1307⟩,⟨Z2227,(R (R (R Z7315 u18 18) u54 54) u82 82),Z2227,Z2227⟩,Z3352,Z5106⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z5357,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1530 32),Z6420,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2405 48),(R (R Z7566 u18 18) u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3719⟩,⟨⟨Z737,Z5730,Z737,Z737⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6636 u54 54),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R Z2786 u114 114),Z4759⟩,⟨⟨Z1160,(R Z5998 u68 68),Z1160,Z1160⟩,⟨(R u112 Z2064 112),(R Z6959 u70 70),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3158,Z4946⟩,⟨⟨Z1394,(R Z6226 u74 74),Z1394,Z1394⟩,⟨(R u48 Z2253 48),(R (R (R Z7408 u18 18) u58 58) u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3430,Z5160⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5183,Z159,Z159⟩,⟨Z1401,Z6262,Z1401,Z1401⟩,⟨(R u112 Z2273 112),Z7454,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3445⟩,⟨⟨Z531,Z5370,Z531,Z531⟩,⟨(R u96 Z1546 96),Z6436,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2410 48),Z7635,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3761⟩,⟨⟨Z742,Z5742,Z742,Z742⟩,⟨(R u98 Z1846 98),Z6648,(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z2807,Z4767⟩,⟨⟨Z1172,(R Z6022 u68 68),Z1172,Z1172⟩,⟨(R u112 Z2074 112),(R Z6981 u70 70),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3190,Z4959⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5214,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u32 Z1432 32),Z6322,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2315,(R (R Z7501 u18 18) u82 82),Z2315,Z2315⟩,Z3519⟩,⟨⟨Z579,Z5416,Z579,Z579⟩,⟨(R u96 Z1599 96),Z6480,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2467 48),Z3859⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5785,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u98 Z1951 98),(R Z6706 u58 58),(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z2985,Z4807⟩,⟨⟨Z1199,(R Z6076 u70 70),Z1199,Z1199⟩,⟨(R (R Z2157 u34 34) u58 58),(R (R Z7093 u18 18) u82 82),(R (R Z2157 u34 34) u58 58),(R (R Z2157 u34 34) u58 58)⟩,Z3260,Z5043⟩⟩,⟨⟨⟨Z315,Z5257,Z315,Z315⟩,⟨Z1480,(R (R Z6365 u18 18) u82 82),Z1480,Z1480⟩,⟨Z2344,(R (R Z7521 u18 18) u82 82),Z2344,Z2344⟩,Z3614⟩,⟨⟨Z634,Z5563,Z634,Z634⟩,⟨(R u96 Z1646 96),Z6532,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2487 112),Z3879⟩,⟨⟨Z989,Z5849,Z989,Z989⟩,⟨Z2004,(R (R (R (R Z6801 u18 18) u54 54) u68 68) u82 82),Z2004,Z2004⟩,(R (R Z3046 u115 115) u121 121),Z4877⟩,⟨⟨Z1254,Z6140,Z1254,Z1254⟩,⟨Z2205,(R (R (R Z7214 u18 18) u74 74) u82 82),Z2205,Z2205⟩,Z3323,Z5070⟩⟩,⟨⟨⟨Z378,Z5287,Z378,Z378⟩,⟨Z1512,(R (R Z6395 u18 18) u82 82),Z1512,Z1512⟩,⟨(R u112 Z2378 112),(R (R Z7550 u18 18) u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3670⟩,⟨⟨Z680,Z5697,Z680,Z680⟩,⟨(R u98 (R u66 Z1756 66) 98),Z6604,(R u98 (R u66 Z1756 66) 98),(R u98 (R u66 Z1756 66) 98)⟩,(R u117 (R u113 Z2720 113) 117),Z4746⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5951,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z2027,(R (R (R Z6946 u18 18) u70 70) u82 82),Z2027,Z2027⟩,(R (R Z3130 u53 53) u57 57),Z4920⟩,⟨⟨(R (R Z1359 u74 74) u82 82),(R (R (R Z6180 u18 18) u74 74) u82 82),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2232,Z7335,Z2232,Z2232⟩,Z3384,Z5133⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5189,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1406,Z6280,Z1406,Z1406⟩,⟨(R u112 Z2280 112),(R Z7486 u58 58),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3452⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5381,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1556 96),Z6444,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2430 112),Z7781,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3820⟩,⟨⟨Z763,Z5746,Z763,Z763⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6676 u54 54),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z2821,Z4773⟩,⟨⟨Z1181,(R (R Z6036 u70 70) u74 74),Z1181,Z1181⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7054 u18 18) u82 82),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3206,Z4965⟩⟩,⟨⟨⟨Z261,Z5225,Z261,Z261⟩,⟨(R u96 Z1446 96),Z6334,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2330,(R (R (R Z7507 u18 18) u54 54) u82 82),Z2330,Z2330⟩,Z3525⟩,⟨⟨Z591,Z5473,Z591,Z591⟩,⟨(R u96 Z1603 96),Z6488,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2474 112),Z3864⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5823,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u98 Z1967 98),(R (R (R (R Z6717 u18 18) u68 68) u70 70) u82 82),(R u98 Z1967 98),(R u98 Z1967 98)⟩,(R (R Z2994 u114 114) u121 121),Z4816⟩,⟨⟨(R u32 Z1215 32),(R Z6094 u70 70),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u98 Z2164 98),(R (R (R Z7188 u18 18) u74 74) u82 82),(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R u48 (R u32 Z3274 32) 48),Z5053⟩⟩,⟨⟨⟨(R Z323 u3 3),Z5261,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1485,(R (R Z6370 u18 18) u82 82),Z1485,Z1485⟩,⟨(R u48 Z2349 48),(R (R Z7535 u18 18) u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3618⟩,⟨⟨(R Z644 u9 9),Z5577,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1650 96),Z6576,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u52 (R u50 Z2642 50) 52),Z3885⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z5863,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨Z2013,(R (R (R Z6805 u18 18) u68 68) u82 82),Z2013,Z2013⟩,(R Z3050 u115 115),Z4904⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6154,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2217,Z7305,Z2217,Z2217⟩,Z3328,Z5078⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z5302,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨Z1516,Z6402,Z1516,Z1516⟩,⟨(R u112 Z2388 112),(R (R (R Z7559 u18 18) u54 54) u82 82),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3701⟩,⟨⟨Z697,Z5712,Z697,Z697⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6618 u58 58),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R u117 Z2731 117),Z4752⟩,⟨⟨(R (R Z1142 u70 70) u82 82),(R (R Z5964 u68 68) u74 74),(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,⟨(R u48 Z2039 48),(R (R (R Z6951 u18 18) u70 70) u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u117 Z3139 117),Z4926⟩,⟨⟨Z1375,(R Z6188 u74 74),Z1375,Z1375⟩,⟨Z2237,(R (R Z7399 u18 18) u82 82),Z2237,Z2237⟩,Z3395,Z5143⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z5198,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1410,Z6298,Z1410,Z1410⟩,⟨Z2295,(R (R Z7492 u18 18) u82 82),Z2295,Z2295⟩,Z3465⟩,⟨⟨(R Z561 u73 73),Z5394,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1573 32),Z6452,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2434 112),Z3824⟩,⟨⟨Z771,Z5751,Z771,Z771⟩,⟨(R u117 Z1905 117),(R Z6686 u54 54),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2828 117),Z4778⟩,⟨⟨Z1190,(R (R (R Z6048 u18 18) u70 70) u82 82),Z1190,Z1190⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7083 u18 18) u82 82),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3211,Z4994⟩⟩,⟨⟨⟨(R Z268 u2 2),Z5231,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u96 Z1456 96),Z6348,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2334,(R (R Z7511 u18 18) u82 82),Z2334,Z2334⟩,Z3555⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z5540,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u96 Z1607 96),Z6504,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2478 112),Z3870⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5829,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1980,(R (R (R Z6779 u18 18) u68 68) u82 82),Z1980,Z1980⟩,Z3005,Z4840⟩,⟨⟨(R u96 Z1232 96),Z6110,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u98 Z2170 98),(R (R (R Z7204 u18 18) u74 74) u82 82),(R u98 Z2170 98),(R u98 Z2170 98)⟩,(R u112 (R u96 Z3300 96) 112),Z5060⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5265,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1499,(R (R Z6376 u18 18) u82 82),Z1499,Z1499⟩,⟨(R u48 Z2359 48),(R (R Z7539 u18 18) u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3645⟩,⟨⟨(R Z668 u69 69),Z5603,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1654 96),Z6588,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u52 Z2647 52),Z4736⟩,⟨⟨(R (R Z1040 u68 68) u116 116),Z5869,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨Z2019,(R Z6889 u70 70),Z2019,Z2019⟩,Z3101,Z4910⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z6164,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z2224,(R (R Z7311 u18 18) u82 82),Z2224,Z2224⟩,Z3337,Z5100⟩⟩,⟨⟨⟨Z478,Z5306,Z478,Z478⟩,⟨(R u32 Z1521 32),Z6414,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2402 48),(R (R Z7563 u18 18) u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3708⟩,⟨⟨Z724,Z5727,Z724,Z724⟩,⟨Z1796,Z6626,Z1796,Z1796⟩,Z2775,Z4756⟩,⟨⟨(R (R Z1147 u70 70) u82 82),(R Z5982 u68 68),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R u48 Z2050 48),(R (R (R (R Z6956 u18 18) u58 58) u70 70) u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3147,Z4933⟩,⟨⟨Z1385,(R Z6206 u74 74),Z1385,Z1385⟩,⟨Z2241,(R (R Z7404 u18 18) u82 82),Z2241,Z2241⟩,Z3424,Z5147⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),Z5207,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u32 Z1424 32),Z6308,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2311,(R (R Z7497 u18 18) u82 82),Z2311,Z2311⟩,Z3501⟩,⟨⟨Z567,Z5410,Z567,Z567⟩,⟨(R u32 Z1578 32),Z6466,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2457 48),Z3854⟩,⟨⟨Z775,Z5767,Z775,Z775⟩,⟨Z1928,Z6696,Z1928,Z1928⟩,Z2890,Z4799⟩,⟨⟨Z1195,(R Z6058 u70 70),Z1195,Z1195⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z7088 u18 18) u82 82),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3236,Z5011⟩⟩,⟨⟨⟨Z308,Z5250,Z308,Z308⟩,⟨Z1473,(R (R Z6356 u18 18) u82 82),Z1473,Z1473⟩,⟨Z2340,(R (R (R Z7517 u18 18) u54 54) u82 82),Z2340,Z2340⟩,Z3564⟩,⟨⟨Z622,Z5550,Z622,Z622⟩,⟨(R u32 Z1642 32),Z6520,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2482 112),Z3874⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5833,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1991,(R (R (R Z6795 u18 18) u68 68) u82 82),Z1991,Z1991⟩,Z3031,Z4868⟩,⟨⟨(R u96 Z1244 96),Z6126,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2193,(R (R (R (R Z7210 u18 18) u54 54) u74 74) u82 82),Z2193,Z2193⟩,Z3317,Z5066⟩⟩,⟨⟨⟨Z353,Z5272,Z353,Z353⟩,⟨Z1505,(R (R Z6388 u18 18) u82 82),Z1505,Z1505⟩,⟨(R u48 Z2364 48),(R (R Z7544 u18 18) u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3663⟩,⟨⟨Z676,Z5681,Z676,Z676⟩,⟨(R u96 Z1658 96),Z6596,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u117 (R u113 Z2713 113) 117),Z4742⟩,⟨⟨(R (R Z1067 u17 17) u53 53),(R Z5879 u70 70),(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z2023,(R (R (R Z6932 u18 18) u70 70) u82 82),Z2023,Z2023⟩,Z3108,Z4915⟩,⟨⟨(R Z1330 u58 58),(R Z6174 u74 74),(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2228,(R (R Z7316 u18 18) u82 82),Z2228,Z2228⟩,Z3357,Z5107⟩⟩,⟨⟨⟨Z512,Z5363,Z512,Z512⟩,⟨(R u32 Z1531 32),Z6422,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2406 48),Z7570,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3756⟩,⟨⟨Z738,Z5731,Z738,Z738⟩,⟨Z1818,Z6638,Z1818,Z1818⟩,Z2787,Z4760⟩,⟨⟨Z1161,(R Z6002 u68 68),Z1161,Z1161⟩,⟨(R u112 Z2065 112),(R Z6963 u70 70),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z3179 u54 54) u58 58),Z4947⟩,⟨⟨Z1395,(R Z6230 u74 74),Z1395,Z1395⟩,⟨(R u48 Z2255 48),(R (R Z7409 u18 18) u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3433,Z5173⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5184,Z160,Z160⟩,⟨Z1402,Z6264,Z1402,Z1402⟩,⟨(R u112 Z2274 112),Z7459,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3446⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5371,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1547 96),(R Z6438 u58 58),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2411 48),Z7652,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3762⟩,⟨⟨Z748,Z5743,Z748,Z748⟩,⟨(R (R Z1869 u68 68) u116 116),Z6650,(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,(R (R Z2809 u51 51) u53 53),Z4768⟩,⟨⟨Z1173,(R Z6026 u68 68),Z1173,Z1173⟩,⟨(R u112 Z2076 112),(R Z6984 u70 70),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3191,Z4960⟩⟩,⟨⟨⟨Z249,Z5217,Z249,Z249⟩,⟨(R u96 Z1440 96),Z6324,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2326,(R (R Z7503 u18 18) u82 82),Z2326,Z2326⟩,Z3521⟩,⟨⟨Z580,Z5417,Z580,Z580⟩,⟨(R u96 Z1600 96),(R Z6482 u58 58),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2471 48),Z3860⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5787,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u98 Z1955 98),(R Z6708 u58 58),(R u98 Z1955 98),(R u98 Z1955 98)⟩,Z2988,Z4810⟩,⟨⟨Z1200,(R (R Z6082 u54 54) u70 70),Z1200,Z1200⟩,⟨(R Z2158 u34 34),(R (R Z7094 u18 18) u82 82),(R Z2158 u34 34),(R Z2158 u34 34)⟩,Z3261,Z5044⟩⟩,⟨⟨⟨Z316,Z5258,Z316,Z316⟩,⟨Z1482,(R (R Z6366 u18 18) u82 82),Z1482,Z1482⟩,⟨Z2345,(R (R Z7531 u18 18) u82 82),Z2345,Z2345⟩,Z3615⟩,⟨⟨(R Z639 u9 9),Z5564,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1647 96),Z6570,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u52 (R u50 Z2639 50) 52),Z3880⟩,⟨⟨Z995,Z5855,Z995,Z995⟩,⟨Z2007,(R (R (R Z6802 u18 18) u68 68) u82 82),Z2007,Z2007⟩,(R (R Z3047 u115 115) u121 121),Z4878⟩,⟨⟨Z1255,Z6142,Z1255,Z1255⟩,⟨Z2207,(R Z7230 u74 74),Z2207,Z2207⟩,Z3325,Z5071⟩⟩,⟨⟨⟨Z379,Z5293,Z379,Z379⟩,⟨Z1513,(R (R Z6396 u18 18) u82 82),Z1513,Z1513⟩,⟨(R u112 Z2385 112),(R (R Z7551 u18 18) u82 82),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3672⟩,⟨⟨Z681,Z5700,Z681,Z681⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z6612 u54 54),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,(R u117 (R u113 Z2724 113) 117),Z4747⟩,⟨⟨Z1095,(R (R Z5954 u68 68) u70 70),Z1095,Z1095⟩,⟨Z2028,(R (R (R Z6947 u18 18) u70 70) u82 82),Z2028,Z2028⟩,(R (R Z3131 u53 53) u57 57),Z4921⟩,⟨⟨Z1360,(R Z6182 u74 74),Z1360,Z1360⟩,⟨Z2233,Z7352,Z2233,Z2233⟩,Z3385,Z5139⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5193,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1407,Z6288,Z1407,Z1407⟩,⟨(R u112 Z2281 112),Z7488,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3456⟩,⟨⟨Z557,Z5389,Z557,Z557⟩,⟨(R u96 Z1557 96),Z6446,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2431 112),Z3821⟩,⟨⟨Z764,Z5747,Z764,Z764⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z6680 u54 54) u58 58),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z2822,Z4774⟩,⟨⟨Z1184,(R Z6038 u70 70),Z1184,Z1184⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7068 u18 18) u82 82),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3207,Z4973⟩⟩,⟨⟨⟨Z262,Z5227,Z262,Z262⟩,⟨(R u96 Z1450 96),(R Z6338 u58 58),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2331,(R (R Z7508 u18 18) u82 82),Z2331,Z2331⟩,Z3531⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z5524,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u96 Z1604 96),Z6492,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2475 112),Z3866⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5826,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1974 u70 70),(R (R (R Z6734 u18 18) u68 68) u82 82),(R Z1974 u70 70),(R Z1974 u70 70)⟩,(R (R Z2996 u114 114) u121 121),Z4817⟩,⟨⟨(R u32 Z1218 32),(R Z6098 u70 70),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2165,(R Z7200 u74 74),Z2165,Z2165⟩,(R u48 (R u32 Z3280 32) 48),Z5057⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5262,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1486,(R (R Z6372 u18 18) u82 82),Z1486,Z1486⟩,⟨(R u48 Z2350 48),(R (R (R Z7536 u18 18) u58 58) u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3619⟩,⟨⟨Z660,Z5580,Z660,Z660⟩,⟨(R u96 Z1651 96),(R Z6582 u54 54),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u52 (R u50 Z2643 50) 52),Z3886⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5864,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z2015,(R Z6821 u68 68),Z2015,Z2015⟩,(R (R Z3051 u115 115) u121 121),Z4905⟩,⟨⟨Z1281,Z6156,Z1281,Z1281⟩,⟨Z2218,(R (R Z7307 u18 18) u82 82),Z2218,Z2218⟩,Z3331,Z5083⟩⟩,⟨⟨⟨Z471,Z5303,Z471,Z471⟩,⟨Z1517,Z6404,Z1517,Z1517⟩,⟨(R u112 Z2389 112),(R (R (R Z7560 u18 18) u54 54) u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3703⟩,⟨⟨Z707,Z5713,Z707,Z707⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6620 u58 58),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u117 Z2768 117),Z4753⟩,⟨⟨(R (R Z1144 u70 70) u82 82),(R Z5970 u68 68),(R (R Z1144 u70 70) u82 82),(R (R Z1144 u70 70) u82 82)⟩,⟨(R u48 Z2041 48),(R (R (R Z6952 u18 18) u70 70) u82 82),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3141,Z4929⟩,⟨⟨Z1376,(R Z6190 u74 74),Z1376,Z1376⟩,⟨Z2238,(R (R Z7400 u18 18) u82 82),Z2238,Z2238⟩,Z3397,Z5144⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),Z5202,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1411,Z6302,Z1411,Z1411⟩,⟨Z2305,(R (R Z7493 u18 18) u82 82),Z2305,Z2305⟩,Z3467⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5395,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1574 32),Z6458,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2435 112),Z3825⟩,⟨⟨Z772,Z5764,Z772,Z772⟩,⟨(R u117 Z1911 117),(R Z6688 u54 54),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2829 117),Z4779⟩,⟨⟨Z1191,(R Z6050 u70 70),Z1191,Z1191⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z7084 u18 18) u82 82),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3222,Z4998⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5236,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u96 Z1457 96),(R (R Z6350 u18 18) u82 82),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2336,(R (R Z7513 u18 18) u82 82),Z2336,Z2336⟩,Z3559⟩,⟨⟨Z618,Z5541,Z618,Z618⟩,⟨(R u96 Z1608 96),Z6506,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2479 112),Z3871⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5830,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1988,(R Z6791 u68 68),Z1988,Z1988⟩,(R (R Z3021 u51 51) u57 57),Z4854⟩,⟨⟨(R u96 Z1235 96),(R (R Z6114 u18 18) u82 82),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u98 Z2176 98),(R (R (R Z7206 u18 18) u74 74) u82 82),(R u98 Z2176 98),(R u98 Z2176 98)⟩,(R u112 (R u96 Z3306 96) 112),Z5062⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5266,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1500,(R (R (R Z6384 u18 18) u54 54) u82 82),Z1500,Z1500⟩,⟨(R u48 Z2360 48),(R (R (R Z7541 u18 18) u54 54) u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3647⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5638,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1655 96),(R Z6590 u58 58),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u52 Z2648 52),Z4737⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u116 116),Z5870,(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R (R Z1041 u68 68) u82 82) u116 116)⟩,⟨Z2020,(R Z6893 u70 70),Z2020,Z2020⟩,(R Z3103 u116 116),Z4911⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z6166,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2225,(R (R Z7312 u18 18) u82 82),Z2225,Z2225⟩,Z3339,Z5101⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),Z5332,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1522 32),Z6416,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2403 48),(R (R (R Z7564 u18 18) u58 58) u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3710⟩,⟨⟨Z735,Z5728,Z735,Z735⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6628,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z2776,Z4757⟩,⟨⟨Z1148,(R Z5986 u68 68),Z1148,Z1148⟩,⟨(R u112 Z2058 112),(R (R (R Z6957 u18 18) u70 70) u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u117 Z3151 117),Z4936⟩,⟨⟨Z1388,(R (R Z6214 u54 54) u74 74),Z1388,Z1388⟩,⟨(R u48 Z2243 48),(R (R (R Z7406 u18 18) u54 54) u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3427,Z5148⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z5208,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1425 32),Z6314,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2312,(R (R (R Z7498 u18 18) u58 58) u82 82),Z2312,Z2312⟩,Z3503⟩,⟨⟨Z568,Z5411,Z568,Z568⟩,⟨(R u32 Z1580 32),Z6468,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2458 48),Z3855⟩,⟨⟨Z777,Z5779,Z777,Z777⟩,⟨Z1933,Z6700,Z1933,Z1933⟩,(R Z2891 u116 116),Z4801⟩,⟨⟨Z1196,(R Z6066 u70 70),Z1196,Z1196⟩,⟨Z2136,(R (R (R Z7090 u18 18) u54 54) u82 82),Z2136,Z2136⟩,Z3248,Z5030⟩⟩,⟨⟨⟨Z309,Z5253,Z309,Z309⟩,⟨Z1474,(R (R Z6357 u18 18) u82 82),Z1474,Z1474⟩,⟨Z2341,(R (R Z7518 u18 18) u82 82),Z2341,Z2341⟩,Z3572⟩,⟨⟨Z626,Z5560,Z626,Z626⟩,⟨(R u96 Z1643 96),(R Z6524 u58 58),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2483 112),Z3875⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5835,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1993,(R (R (R Z6797 u18 18) u68 68) u82 82),Z1993,Z1993⟩,Z3032,Z4870⟩,⟨⟨(R u96 Z1245 96),Z6128,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2201,(R (R (R Z7211 u18 18) u74 74) u82 82),Z2201,Z2201⟩,Z3319,Z5067⟩⟩,⟨⟨⟨Z354,Z5277,Z354,Z354⟩,⟨Z1509,(R (R (R Z6390 u18 18) u58 58) u82 82),Z1509,Z1509⟩,⟨(R u112 Z2375 112),(R (R Z7545 u18 18) u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3665⟩,⟨⟨Z677,Z5693,Z677,Z677⟩,⟨(R u98 Z1749 98),Z6598,(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u117 (R u113 Z2714 113) 117),Z4743⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z5883,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z2024,(R Z6933 u70 70),Z2024,Z2024⟩,Z3109,Z4916⟩,⟨⟨Z1337,(R (R (R Z6177 u18 18) u74 74) u82 82),Z1337,Z1337⟩,⟨Z2229,(R (R (R Z7317 u18 18) u58 58) u82 82),Z2229,Z2229⟩,Z3359,Z5116⟩⟩,⟨⟨⟨Z518,Z5365,Z518,Z518⟩,⟨(R u32 Z1533 32),Z6424,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2407 48),Z7579,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3758⟩,⟨⟨Z739,Z5733,Z739,Z739⟩,⟨Z1827,Z6640,Z1827,Z1827⟩,Z2795,Z4762⟩,⟨⟨Z1162,(R (R Z6010 u54 54) u68 68),Z1162,Z1162⟩,⟨(R u112 Z2067 112),(R Z6971 u70 70),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z3180 u54 54) u58 58),Z4952⟩,⟨⟨Z1397,(R (R Z6238 u18 18) u82 82),Z1397,Z1397⟩,⟨(R u48 Z2260 48),(R (R Z7410 u18 18) u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3434,Z5178⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23275 ok23275)
