import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s30091 : Store4 := (node (node (node (node (node (node (lf 122889) (lf 7379400270195359711248) (lf 7748524317148222898218) (lf 122889)) (node (lf 65424633258007) (lf 8855337970971087274030) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804250415315) (lf 1157554859894734918) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204444672231) (lf 765694402843820052) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 13745439023113) (lf 7600878297068635340824) (lf 9224444002425929318470) (lf 13745439023113)) (node (lf 138001260044443) (lf 9372062984415078187066) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003407790235) (lf 115454224007176) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067180253) (lf 693636808403271702) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270353) (lf 8043600157037493141532) (lf 270353) (lf 270353)) (node (lf 2105505) (lf 141301337702412) (lf 2105505) (lf 2105505)) (node (lf 2105561) (lf 1107994367903711240) (lf 2105561) (lf 2105561)) (node (lf 3244315) (lf 1062934181702828058) (lf 3244315) (lf 3244315))) (node (node (lf 97318524510351) (lf 9371783745845017919518) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813078204559) (lf 17248239642) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507191861423) (lf 1108000964973576204) (lf 132507191861423) (lf 132507191861423)) (node (lf 3408225) (lf 1126008766681628708) (lf 3408225) (lf 3408225)))) (node (node (node (lf 24740957921293) (lf 7822176171160722800656) (lf 129753781469226) (lf 24740957921293)) (node (lf 135802505322663) (lf 9372062977818008420398) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571222) (lf 1157554860700041298) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372063017957162926262) (lf 765703198936973332) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1270064574955225115) (lf 8043744270026546003992) (lf 9076897073632771997770) (lf 1270064574955225115)) (node (lf 8389107741) (lf 8855401038958056620110) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 1125982378402168840) (lf 8389369885) (lf 8389369885)) (node (lf 140204578889967) (lf 7305658333195195957270) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 126456052383911) (lf 8855337961075482624028) (lf 126456052383911) (lf 126456052383911)) (node (lf 126458200129735) (lf 945844441963970574) (lf 126458200129735) (lf 126458200129735)) (node (lf 16577781927) (lf 1099009158747635720) (lf 16577781927) (lf 16577781927)) (node (lf 3260715) (lf 8707664928194223816730) (lf 3260715) (lf 3260715))) (node (node (lf 8781505959783715618958) (lf 7822257249148155150376) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965201) (lf 141303082745892) (lf 7583965201) (lf 7583965201)) (node (lf 13577380161132323012656) (lf 7453160223793056235534) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3506545) (lf 16375513124) (lf 3506545) (lf 3506545)))) (node (node (node (lf 113261375783055) (lf 9298122862643030704144) (lf 111062620389426) (lf 113261375783055)) (node (lf 12416622761) (lf 9371900852629469298742) (lf 12416622761) (lf 12416622761)) (node (lf 16711885015) (lf 1126029660020228204) (lf 16711885015) (lf 16711885015)) (node (lf 69827243499579) (lf 909824986230177812) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 85837127663781805736280084) (lf 7822131141761518780444) (lf 137454926381166) (lf 85837127663781805736280084)) (node (lf 8523341879) (lf 9372081014206750490710) (lf 8523341879) (lf 8523341879)) (node (lf 6376054863) (lf 137447141048328) (lf 6376054863) (lf 6376054863)) (node (lf 2105597) (lf 7453286328980669349910) (lf 2105597) (lf 2105597))) (node (node (lf 102816082665643) (lf 9372026939125384740892) (lf 102816082665643) (lf 102816082665643)) (node (lf 1053962173398221003) (lf 141301337702420) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7584194637) (lf 91262015537164) (lf 7584194637) (lf 7584194637)) (node (lf 3375425) (lf 765703198936973348) (lf 3375425) (lf 3375425))) (node (node (lf 16174686377) (lf 9372080988917983051816) (lf 16174686377) (lf 16174686377)) (node (lf 185823505596499) (lf 11141390374) (lf 185823505596499) (lf 185823505596499)) (node (lf 16577880243) (lf 891790796242845710) (lf 16577880243) (lf 16577880243)) (node (lf 3219847) (lf 8781451911086266007590) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1243039680132513813) (lf 7600770210677578252312) (lf 8707773038774536716358) (lf 1243039680132513813)) (node (lf 94905178124558541550665754) (lf 9298077849736501100602) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 50033349713947) (lf 129749619933192) (lf 50033349713947) (lf 50033349713947)) (node (lf 9372081034555501002938) (lf 1071967769371164692) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 87421577519247) (lf 6862963500321660567580) (lf 87421577519247) (lf 87421577519247)) (node (lf 1056831) (lf 10804822024) (lf 1056831) (lf 1056831)) (node (lf 778329) (lf 1107978974740693000) (lf 778329) (lf 778329)) (node (lf 3326221) (lf 9224317875248083648534) (lf 3326221) (lf 3326221))) (node (node (lf 130304007577771) (lf 7379517371482252951582) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062970472298815690) (lf 17248206870) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1135037413930401964) (lf 1062947375842476044) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3391821) (lf 1107978974740693028) (lf 3391821) (lf 3391821))) (node (node (lf 29140480991253) (lf 8043744281021662281772) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832804051) (lf 1157559256062263338) (lf 14832804051) (lf 14832804051)) (node (lf 139104933028021) (lf 7305676343195658960910) (lf 139104933028021) (lf 139104933028021)) (node (lf 3539327) (lf 9224317884044176670758) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 188431) (lf 8043483056850111528976) (lf 9076689890457726533674) (lf 188431)) (node (lf 101717107957927) (lf 9298086850338686091310) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415255) (lf 1157562556476244038) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775440055) (lf 945838390622994452) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 84628054252200188107210760) (lf 9371765728147973521432) (lf 8707809069770579001418) (lf 84628054252200188107210760)) (node (lf 9224227824150619963546) (lf 9298113886230101524552) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029609626) (lf 82465788182536) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345131196) (lf 84672461881366) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1319057) (lf 7527109337371195686940) (lf 1319057) (lf 1319057)) (node (lf 1745097) (lf 134151224066060) (lf 1745097) (lf 1745097)) (node (lf 9445732885817342951584) (lf 1107996566926999560) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3375389) (lf 6272640667264605274138) (lf 3375389) (lf 3375389))) (node (node (lf 105015105904807) (lf 7896161313535881281566) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405532684431) (lf 1157559254988521498) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773452495) (lf 16509747212) (lf 140203773452495) (lf 140203773452495)) (node (lf 3514795) (lf 1071967769371164708) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1207006484530069517) (lf 6420241635954756255760) (lf 137450362978346) (lf 1207006484530069517)) (node (lf 9076653869361651925142) (lf 9371927873127721943092) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 1157562557281550418) (lf 1777753) (lf 1777753)) (node (lf 13872528070710259286072) (lf 1062940778772611092) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 120409073901723) (lf 9371927857734559154200) (lf 130855977467986) (lf 120409073901723)) (node (lf 16980091067) (lf 9298140911126400680014) (lf 16980091067) (lf 16980091067)) (node (lf 14832853149) (lf 891797393312530440) (lf 14832853149) (lf 14832853149)) (node (lf 140204578824383) (lf 9002758787979561713686) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10920724719606218145800) (lf 8855364982673246896156) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1477229061658451976) (lf 1157555955648282638) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 16846266603) (lf 675618010907656204) (lf 16846266603) (lf 16846266603)) (node (lf 3408175) (lf 9002902905366661087258) (lf 3408175) (lf 3408175))) (node (node (lf 3288719377) (lf 8855337967672552390696) (lf 3288719377) (lf 3288719377)) (node (lf 14027448465) (lf 135248588226596) (lf 14027448465) (lf 14027448465)) (node (lf 132507057660081) (lf 8781325797102559870990) (lf 132507057660081) (lf 132507057660081)) (node (lf 3252619) (lf 1126029657402867748) (lf 3252619) (lf 3252619)))) (node (node (node (lf 44531361898505) (lf 5829873772398985314328) (lf 8707809056576439468082) (lf 44531361898505)) (node (lf 16711622825) (lf 9298140897932261146678) (lf 16711622825) (lf 16711622825)) (node (lf 14564368537) (lf 1157562559160598638) (lf 14564368537) (lf 14564368537)) (node (lf 1702429936633724986) (lf 1107983372787269652) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 990895282853224602) (lf 9150296715071022415900) (lf 9224444023316650246252) (lf 990895282853224602)) (node (lf 12819325111) (lf 9372063014101892137072) (lf 12819325111) (lf 12819325111)) (node (lf 6375989279) (lf 945847186716147720) (lf 6375989279) (lf 6375989279)) (node (lf 3219847) (lf 7453376400973216923670) (lf 3219847) (lf 3219847))) (node (node (lf 1053944579064430763) (lf 7895963155152276619294) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 128657491869899) (lf 141303619682324) (lf 128657491869899) (lf 128657491869899)) (node (lf 62129722466349) (lf 294924) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506497) (lf 945847186716147748) (lf 3506497) (lf 3506497))) (node (node (lf 168229171789875) (lf 9297942734051098345516) (lf 168229171789875) (lf 168229171789875)) (node (lf 119861130461395) (lf 1157555957258895398) (lf 119861130461395) (lf 119861130461395)) (node (lf 9224480056519836713138) (lf 1062927584633061390) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3342715) (lf 8781541983078813581350) (lf 3342715) (lf 3342715)))) (node (node (node (lf 47830836387863) (lf 9371657641756916432920) (lf 9224317901636362715206) (lf 47830836387863)) (node (lf 103916399583387) (lf 9298086856935755857978) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003542139091) (lf 765690004797243400) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 1062964968028782612) (lf 2072701) (lf 2072701))) (node (node (lf 122606218076303) (lf 9297933718055750565916) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564849) (lf 108862456250376) (lf 1564849) (lf 1564849)) (node (lf 729121) (lf 11945787400) (lf 729121) (lf 729121)) (node (lf 3522833) (lf 135249997512726) (lf 3522833) (lf 3522833))) (node (node (lf 129754184655018) (lf 8855256897381701435422) (lf 129754184655018) (lf 129754184655018)) (node (lf 61028197556295) (lf 1157560354231730198) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826572574767) (lf 13288128524) (lf 69826572574767) (lf 69826572574767)) (node (lf 3293523) (lf 945853783786012708) (lf 3293523) (lf 3293523))) (node (node (lf 93091568025198314593337364) (lf 9372080991117006307372) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443482325) (lf 11946696754) (lf 16443482325) (lf 16443482325)) (node (lf 1135043461982863540) (lf 108861181181966) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 6420151563962208682000) (lf 135251071254566) (lf 6420151563962208682000) (lf 6420151563962208682000))))) (node (node (node (node (lf 581655) (lf 6198817656675055681552) (lf 8781559999676346351658) (lf 581655)) (node (lf 135802102669479) (lf 9150548926545760272430) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 17248632906) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310323415) (lf 801725399422943252) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 972878685320454294) (lf 7822320290746845429784) (lf 134153975529546) (lf 972878685320454294)) (node (lf 4094124085) (lf 9372026963314640552008) (lf 4094124085) (lf 4094124085)) (node (lf 6241869901) (lf 891795194289242120) (lf 6241869901) (lf 6241869901)) (node (lf 2089087) (lf 891795194289356822) (lf 2089087) (lf 2089087))) (node (node (lf 30239724216359) (lf 8043618171436002656284) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834058006599) (lf 88520215789582) (lf 47834058006599) (lf 47834058006599)) (node (lf 16242262246) (lf 15838576648) (lf 16242262246) (lf 16242262246)) (node (lf 3359007) (lf 91269800181786) (lf 3359007) (lf 3359007))) (node (node (lf 131403384971407) (lf 8855419026968287068190) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092566125297806) (lf 141298384551972) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372026984762366017742) (lf 675618010907705358) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3244399) (lf 14093533220) (lf 3244399) (lf 3244399)))) (node (node (node (lf 43432789811215) (lf 9297978747454954586128) (lf 7453376416366379712562) (lf 43432789811215)) (node (lf 3825655833) (lf 8043618185729653817398) (lf 3825655833) (lf 3825655833)) (node (lf 5973385289) (lf 16375881844) (lf 5973385289) (lf 5973385289)) (node (lf 1153058410315284696) (lf 891806189405683732) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 119859250954395) (lf 6346391615862070296604) (lf 9224435001823744327762) (lf 119859250954395)) (node (lf 12684992669) (lf 9371909876321398472788) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 97859890610184) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099197104318) (lf 7748398205363540017174) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12349415590) (lf 8043744272225569259548) (lf 12349415590) (lf 12349415590)) (node (lf 1663051) (lf 1157562552718147598) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 1062927584632881164) (lf 16040943819) (lf 16040943819)) (node (lf 3227955) (lf 129752707727386) (lf 3227955) (lf 3227955))) (node (node (lf 11879702701) (lf 7896161319033439420456) (lf 11879702701) (lf 11879702701)) (node (lf 16174948553) (lf 765703206922960934) (lf 16174948553) (lf 16174948553)) (node (lf 1153054011731607728) (lf 7305604285601620901902) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3375481) (lf 7305676356389798494246) (lf 3375481) (lf 3375481)))) (node (node (node (lf 82209907429036952849072136) (lf 7379400274593406222360) (lf 134152364916786) (lf 82209907429036952849072136)) (node (lf 33539064422427) (lf 9372026953419035902006) (lf 33539064422427) (lf 33539064422427)) (node (lf 1794139) (lf 82464848576520) (lf 1794139) (lf 1794139)) (node (lf 139105067032763) (lf 13288128532) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 34636696870935) (lf 6641584557038233780252) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819292335) (lf 93469293944874) (lf 12819292335) (lf 12819292335)) (node (lf 17114587355) (lf 1098969576328445960) (lf 17114587355) (lf 17114587355)) (node (lf 3350935) (lf 9076689879462610255894) (lf 3350935) (lf 3350935))) (node (node (lf 1417261) (lf 8043555122140730982430) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 1157516373765963798) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307900154029) (lf 891803990382395404) (lf 130307900154029) (lf 130307900154029)) (node (lf 3457353) (lf 1107976775717404708) (lf 3457353) (lf 3457353))) (node (node (lf 133603213615283) (lf 7527109346167288709164) (lf 133603213615283) (lf 133603213615283)) (node (lf 1744981) (lf 891806195512819754) (lf 1744981) (lf 1744981)) (node (lf 68727597867061) (lf 1125977980355772430) (lf 68727597867061) (lf 68727597867061)) (node (lf 3441021) (lf 111061815083046) (lf 3441021) (lf 3441021)))) (node (node (node (lf 47832447049751) (lf 8855193843688383250456) (lf 135253218738246) (lf 47832447049751)) (node (lf 105015911276699) (lf 9298122885732774887482) (lf 105015911276699) (lf 105015911276699)) (node (lf 138003676356819) (lf 1125977980355592200) (lf 138003676356819) (lf 138003676356819)) (node (lf 114852675792889672658419804) (lf 15838576660) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8191075032088930599054) (lf 7600842270470639566876) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1548465) (lf 137449758998536) (lf 1548465) (lf 1548465)) (node (lf 1827025) (lf 1107983372787269640) (lf 1827025) (lf 1827025)) (node (lf 3375385) (lf 9224443976037650251798) (lf 3375385) (lf 3375385))) (node (node (lf 1433647) (lf 7527109338470707314718) (lf 1433647) (lf 1433647)) (node (lf 61028197523471) (lf 141297579229210) (lf 61028197523471) (lf 61028197523471)) (node (lf 1648386740367253550) (lf 1126008766681628684) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3424597) (lf 1125997771565187108) (lf 3424597) (lf 3424597))) (node (node (lf 1098981675520925874) (lf 7822239238048180518958) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 65426915254355) (lf 1157559256599134258) (lf 65426915254355) (lf 65426915254355)) (node (lf 2023543) (lf 115458251046926) (lf 2023543) (lf 2023543)) (node (lf 7822104113566684741648) (lf 9224443984833743274022) (lf 7822104113566684741648) (lf 7822104113566684741648))))) (node (node (node (node (lf 22541666230281) (lf 6346436645261274316816) (lf 115460130095146) (lf 22541666230281)) (node (lf 100617327796375) (lf 9298140893534214635566) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976533143) (lf 1157560357721391178) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372063017957968363734) (lf 111055640756244) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 32437673631771) (lf 7896134288639582126104) (lf 9003074068540780544074) (lf 32437673631771)) (node (lf 4094074909) (lf 9372026965513663807564) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 1062931982679457800) (lf 8389369941) (lf 8389369941)) (node (lf 69827243663423) (lf 1062931982679572502) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 127005875364007) (lf 9371783744745506291740) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 1157522970298957838) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577847527) (lf 16778215432) (lf 16577847527) (lf 16577847527)) (node (lf 3424553) (lf 7305676349792728727578) (lf 3424553) (lf 3424553))) (node (node (lf 7010555477762724118670) (lf 8043555127638289121320) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436465225) (lf 108862456250404) (lf 5436465225) (lf 5436465225)) (node (lf 9372026984762097385646) (lf 675618011847245838) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3342703) (lf 1108000964973576228) (lf 3342703) (lf 3342703)))) (node (node (node (lf 113810124972175) (lf 7896161305839299887120) (lf 8781541989675883348018) (lf 113810124972175)) (node (lf 12416639157) (lf 8855364996966898057270) (lf 12416639157) (lf 12416639157)) (node (lf 5973286937) (lf 17249026170) (lf 5973286937) (lf 5973286937)) (node (lf 2056315) (lf 1062942977795899412) (lf 2056315) (lf 2056315))) (node (node (lf 51129237069845) (lf 6862900449926877265948) (lf 135255768875116) (lf 51129237069845)) (node (lf 4228341807) (lf 9150566962934502342742) (lf 4228341807) (lf 4228341807)) (node (lf 6376087639) (lf 294920) (lf 6376087639) (lf 6376087639)) (node (lf 1056893) (lf 9002776802378071228438) (lf 1056893) (lf 1056893))) (node (node (lf 32438747504683) (lf 8855419025868775440412) (lf 32438747504683) (lf 32438747504683)) (node (lf 181425459019851) (lf 141298384551956) (lf 181425459019851) (lf 181425459019851)) (node (lf 15772246187) (lf 909809593067159564) (lf 15772246187) (lf 15772246187)) (node (lf 3391797) (lf 137449289236506) (lf 3391797) (lf 3391797))) (node (node (lf 11879686313) (lf 8855419032465845207080) (lf 11879686313) (lf 11879686313)) (node (lf 1728595) (lf 1157533967026012198) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 9002704740385986658318) (lf 16443662547) (lf 16443662547)) (node (lf 3473785) (lf 7305712385186817523750) (lf 3473785) (lf 3473785)))) (node (node (node (lf 29139004497941) (lf 6198817661073102192664) (lf 9003074055346641010738) (lf 29139004497941)) (node (lf 67623924949035) (lf 8855337977568157040698) (lf 67623924949035) (lf 67623924949035)) (node (lf 52232909905947) (lf 108856348868616) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204578660539) (lf 1107994367903711252) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 52231030431771) (lf 7895963154052764991516) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325167) (lf 88520215609352) (lf 17114325167) (lf 17114325167)) (node (lf 14967038111) (lf 11408850952) (lf 14967038111) (lf 14967038111)) (node (lf 3514795) (lf 9002920917566147346454) (lf 3514795) (lf 3514795))) (node (node (lf 59926403964965) (lf 6862999530218191224862) (lf 59926403964965) (lf 59926403964965)) (node (lf 15906480331) (lf 1157533965952270358) (lf 15906480331) (lf 15906480331)) (node (lf 139104127393965) (lf 11408850956) (lf 139104127393965) (lf 139104127393965)) (node (lf 3244363) (lf 909820588183601188) (lf 3244363) (lf 3244363))) (node (node (lf 133053122248883) (lf 7600977387255553949740) (lf 133053122248883) (lf 133053122248883)) (node (lf 102762974726248130400632852) (lf 11409825834) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329169461) (lf 8781397854696597929998) (lf 68727329169461) (lf 68727329169461)) (node (lf 3359103) (lf 115459861659686) (lf 3359103) (lf 3359103)))) (node (node (node (lf 117658348617879) (lf 7600842268271616311320) (lf 9076861042636729712710) (lf 117658348617879)) (node (lf 138001528610971) (lf 9298140900131284402234) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003676356763) (lf 93461307097096) (lf 138003676356763) (lf 138003676356763)) (node (lf 114852675792886373586534460) (lf 16778215444) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1318945) (lf 7822230220953321111580) (lf 1318945) (lf 1318945)) (node (lf 1515681) (lf 91270269943820) (lf 1515681) (lf 1515681)) (node (lf 1810641) (lf 13288128520) (lf 1810641) (lf 1810641)) (node (lf 3490073) (lf 891797393312612378) (lf 3490073) (lf 3490073))) (node (node (lf 34637770711055) (lf 8043618172535514284062) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858267791) (lf 909815645750247450) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192058063) (lf 1107996566926999564) (lf 132507192058063) (lf 132507192058063)) (node (lf 3424599) (lf 1062958370958917668) (lf 3424599) (lf 3424599))) (node (node (lf 134153036562613) (lf 8043618181331607306286) (lf 134153036562613) (lf 134153036562613)) (node (lf 65426780905495) (lf 1157536168196784198) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975031351) (lf 135249460641806) (lf 69826975031351) (lf 69826975031351)) (node (lf 6198808649475800924176) (lf 7748434245155675324458) (lf 6198808649475800924176) (lf 6198808649475800924176)))))) (node (node (node (node (node (lf 188425) (lf 7600761199080276983824) (lf 108863060230186) (lf 188425)) (node (lf 65424633159703) (lf 9298077843139431333934) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748119) (lf 1157555959406379078) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204444672215) (lf 801723200399654932) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 31337759301641) (lf 7822239225953552613400) (lf 9076897071433748742214) (lf 31337759301641)) (node (lf 7010609527555859234970) (lf 9372080998813587701818) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029675210) (lf 163848) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067180221) (lf 6567734527049943171094) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1319071) (lf 9150404801462079504412) (lf 1319071) (lf 1319071)) (node (lf 9445588753034933305504) (lf 2105356) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777825) (lf 1126008766681628680) (lf 1777825) (lf 1777825)) (node (lf 3277083) (lf 1071941381091786778) (lf 3277083) (lf 3277083))) (node (node (lf 97318524477583) (lf 8043699237328807100446) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439694991) (lf 1157554856941944858) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203773485263) (lf 15838576652) (lf 140203773485263) (lf 140203773485263)) (node (lf 3440993) (lf 945866977925742628) (lf 3440993) (lf 3440993)))) (node (node (node (lf 42333143965709) (lf 7895963147455695224848) (lf 130853293113386) (lf 42333143965709)) (node (lf 135801968320663) (lf 9371765743541136310324) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 1157555960211685458) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9372058511608756486326) (lf 891803990382395412) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1270064576834273307) (lf 8855401009271242670104) (lf 9224471026222716846154) (lf 1270064576834273307)) (node (lf 12685107381) (lf 9150548944137946316878) (lf 12685107381) (lf 12685107381)) (node (lf 14832853205) (lf 84664811470856) (lf 14832853205) (lf 14832853205)) (node (lf 140204578889951) (lf 7748380190965030502422) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 126456052433063) (lf 9298059818845317169180) (lf 126456052433063) (lf 126456052433063)) (node (lf 126458200178887) (lf 1157540562485264398) (lf 126458200178887) (lf 126458200178887)) (node (lf 15503777959) (lf 1108016358136594440) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 7453376403172240179226) (lf 3309867) (lf 3309867))) (node (node (lf 8781505959233624260750) (lf 8043618178033072422952) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027448525) (lf 141303216980004) (lf 14027448525) (lf 14027448525)) (node (lf 13577380161132188794928) (lf 7748308128972945932302) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3539313) (lf 16509747236) (lf 3539313) (lf 3539313)))) (node (node (node (lf 927837191354318991) (lf 9371927853336512643088) (lf 8707773027779420438578) (lf 927837191354318991)) (node (lf 12416622745) (lf 8855401025763917086774) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 1157562559026380908) (lf 14564384921) (lf 14564384921)) (node (lf 1702429936701104218) (lf 945853783786012692) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 85837127663781805736230924) (lf 7895918118056491204636) (lf 135256305746036) (lf 85837127663781805736230924)) (node (lf 4228243487) (lf 9372026973210245202010) (lf 4228243487) (lf 4228243487)) (node (lf 8523604055) (lf 801731996492808200) (lf 8523604055) (lf 8523604055)) (node (lf 2105593) (lf 97866601611286) (lf 2105593) (lf 2105593))) (node (node (lf 129205167038635) (lf 9372080982320913285148) (lf 129205167038635) (lf 129205167038635)) (node (lf 119860593524939) (lf 1318932) (lf 119860593524939) (lf 119860593524939)) (node (lf 7584194605) (lf 93461307228172) (lf 7584194605) (lf 7584194605)) (node (lf 3408193) (lf 801731996492808228) (lf 3408193) (lf 3408193))) (node (node (lf 16174686353) (lf 6715398563727063498796) (lf 16174686353) (lf 16174686353)) (node (lf 120410953392339) (lf 17248337958) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315731) (lf 909805195020763150) (lf 16846315731) (lf 16846315731)) (node (lf 3244411) (lf 7748524314949199642662) (lf 3244411) (lf 3244411)))) (node (node (node (lf 1237015) (lf 7822131139562495524888) (lf 9224281872839343685702) (lf 1237015)) (node (lf 103916399648939) (lf 7896134307331279798330) (lf 103916399648939) (lf 103916399648939)) (node (lf 67626072694811) (lf 675618010907656200) (lf 67626072694811) (lf 67626072694811)) (node (lf 9372081034554964132026) (lf 1107996566926999572) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 105014032031895) (lf 7527046286976412385308) (lf 105014032031895) (lf 105014032031895)) (node (lf 96718788214909369626001440) (lf 91270269943816) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778321) (lf 1125993373518610440) (lf 778321) (lf 778321)) (node (lf 3440913) (lf 129752439291926) (lf 3440913) (lf 3440913))) (node (node (lf 130304812884139) (lf 7600878300367170224158) (lf 130304812884139) (lf 130304812884139)) (node (lf 1695823) (lf 1062938032812687382) (lf 1695823) (lf 1695823)) (node (lf 1135039063399170220) (lf 1098976173398310924) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3195219) (lf 1125993373518610468) (lf 3195219) (lf 3195219))) (node (node (lf 64324987412517) (lf 9298122878036193493036) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206611) (lf 1157560355573907498) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641074869) (lf 93468018163726) (lf 136905641074869) (lf 136905641074869)) (node (lf 5756068777307456864272) (lf 129753513033766) (lf 5756068777307456864272) (lf 5756068777307456864272))))) (node (node (node (node (lf 319503) (lf 8855139796094808195088) (lf 9224263843047671382058) (lf 319503)) (node (lf 101717107957911) (lf 9371873826633658515502) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976631495) (lf 945866983227408458) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775308983) (lf 10066509844) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 84628054252200188107194376) (lf 7379535382582227583000) (lf 9224317903835385970762) (lf 84628054252200188107194376)) (node (lf 9224218816401005428890) (lf 9298122893429356281928) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224362949183415074970) (lf 747680004065902600) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445872513900345000124) (lf 747680004066017302) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3557138469) (lf 7600896313666168111132) (lf 3557138469) (lf 3557138469)) (node (lf 1745101) (lf 141303619682316) (lf 1745101) (lf 1745101)) (node (lf 1925351) (lf 1126010965704917000) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 7305658335394219212826) (lf 3391773) (lf 3391773))) (node (node (lf 96218744414351) (lf 8043735266125826129950) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125297862) (lf 1157560354500165658) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773452463) (lf 16778215436) (lf 140203773452463) (lf 140203773452463)) (node (lf 3539297) (lf 1098989367538040868) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1207006484530167821) (lf 9371720687753653223440) (lf 9003074050948594499626) (lf 1207006484530167821)) (node (lf 9076626847213796245654) (lf 9372026952319524274228) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401685) (lf 17248911468) (lf 5973401685) (lf 5973401685)) (node (lf 13872528070710125068344) (lf 1098969576328445972) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 102265185861787) (lf 9298239960631389061144) (lf 134154512400466) (lf 102265185861787)) (node (lf 12685058221) (lf 9371927887421373104206) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 10334978056) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099734106334) (lf 9076545764274534137878) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 101166882300070) (lf 9298086840443081441308) (lf 101166882300070) (lf 101166882300070)) (node (lf 14027399367) (lf 1098966829294845966) (lf 14027399367) (lf 14027399367)) (node (lf 15906726091) (lf 78067741605900) (lf 15906726091) (lf 15906726091)) (node (lf 3522863) (lf 9224263834251578359834) (lf 3522863) (lf 3522863))) (node (node (lf 3288702993) (lf 9298059825442386935848) (lf 3288702993) (lf 3288702993)) (node (lf 14027432137) (lf 141303753916452) (lf 14027432137) (lf 14027432137)) (node (lf 1153054011731837136) (lf 9076473702282449567758) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3277175) (lf 1108016358136594468) (lf 3277175) (lf 3277175)))) (node (node (node (lf 44531361882121) (lf 6641530511643681980440) (lf 9002956961756329164850) (lf 44531361882121)) (node (lf 16711622809) (lf 9371927874227233570870) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 1157560360539963508) (lf 16711885001) (lf 16711885001)) (node (lf 140204713140459) (lf 1125997771565187092) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 120958896832669) (lf 9297870667660967264284) (lf 9224480052113669275756) (lf 120958896832669)) (node (lf 12819325103) (lf 9372081028500401651824) (lf 12819325103) (lf 12819325103)) (node (lf 8523603999) (lf 11140382728) (lf 8523603999) (lf 8523603999)) (node (lf 3252619) (lf 108861718052886) (lf 3252619) (lf 3252619))) (node (node (lf 128654538801323) (lf 8043537107742221467678) (lf 128654538801323) (lf 128654538801323)) (node (lf 1679437) (lf 141303753916436) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 130849265975308) (lf 7315497005) (lf 7315497005)) (node (lf 3522881) (lf 11140382756) (lf 3522881) (lf 3522881))) (node (node (lf 168229171806259) (lf 9371729710346070769708) (lf 168229171806259) (lf 168229171806259)) (node (lf 133055269994707) (lf 1157560355305472038) (lf 133055269994707) (lf 133055269994707)) (node (lf 2007157) (lf 1071934784022020110) (lf 2007157) (lf 2007157)) (node (lf 3375485) (lf 9002902911963730853926) (lf 3375485) (lf 3375485)))) (node (node (node (lf 3691192343) (lf 6641584554839210524696) (lf 129755660517446) (lf 3691192343)) (node (lf 138001394393259) (lf 9371873833230728282170) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733439131) (lf 891790796242665480) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084845) (lf 1071972167417741332) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 105014031999119) (lf 9371720694350722990108) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564833) (lf 1318920) (lf 1564833) (lf 1564833)) (node (lf 106390194915959185433296928) (lf 1062947375842476040) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3178773) (lf 137449020801046) (lf 3178773) (lf 3178773))) (node (node (lf 1062952877965025450) (lf 9150404802561591132190) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 43435743043599) (lf 1125988427595989014) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856700463) (lf 1062958370958917644) (lf 62129856700463) (lf 62129856700463)) (node (lf 3342675) (lf 11945787428) (lf 3342675) (lf 3342675))) (node (node (lf 134702591025331) (lf 8043591159733843034158) (lf 134702591025331) (lf 134702591025331)) (node (lf 1098999269854716114) (lf 17248436274) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1117027414004367540) (lf 111060204470286) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 6715299469142098378768) (lf 137450094542886) (lf 6715299469142098378768) (lf 6715299469142098378768))))) (node (node (node (node (lf 581671) (lf 6862900443329807499280) (lf 9002920928561263624234) (lf 581671)) (node (lf 105015642841255) (lf 9371909855430677545006) (lf 105015642841255) (lf 105015642841255)) (node (lf 118211661586583) (lf 1157554860163170378) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310323383) (lf 91262015537172) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 972878685320454294) (lf 7896107267041817853976) (lf 135253487173706) (lf 972878685320454294)) (node (lf 4094124077) (lf 9372081006510169096264) (lf 4094124077) (lf 4094124077)) (node (lf 8389369947) (lf 909809593067159560) (lf 8389369947) (lf 8389369947)) (node (lf 69827243729007) (lf 909809593067274262) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 3691323431) (lf 8855274910680699322396) (lf 3691323431) (lf 3691323431)) (node (lf 5839118407) (lf 747686058359308302) (lf 5839118407) (lf 5839118407)) (node (lf 958573) (lf 15972810760) (lf 958573) (lf 958573)) (node (lf 3490079) (lf 8707610884998695272474) (lf 3490079) (lf 3490079))) (node (node (lf 105015105872015) (lf 9150566932148176764958) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125265038) (lf 93469293232164) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762366017710) (lf 891790796242714638) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3260783) (lf 1062964968028782628) (lf 3260783) (lf 3260783)))) (node (node (node (lf 43433863553039) (lf 8043618164838932889616) (lf 7748524321546269409330) (lf 43433863553039)) (node (lf 3825639449) (lf 9297996782744185028662) (lf 3825639449) (lf 3825639449)) (node (lf 8120901717) (lf 17248977012) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302812229816) (lf 909820588183601172) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 119859250970779) (lf 6420178592157042720796) (lf 9224471030620763357266) (lf 119859250970779)) (node (lf 16980091053) (lf 9298239993616737894484) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 108856349065224) (lf 14832738461) (lf 14832738461)) (node (lf 9445881518900173848766) (lf 93468555034646) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 101166882300070) (lf 8855401011470265925660) (lf 101166882300070) (lf 101166882300070)) (node (lf 181424653697099) (lf 88521021014036) (lf 181424653697099) (lf 181424653697099)) (node (lf 16040943787) (lf 108856348934156) (lf 16040943787) (lf 16040943787)) (node (lf 3277107) (lf 130852219371546) (lf 3277107) (lf 3277107))) (node (node (lf 11879702697) (lf 9298113868637915480104) (lf 11879702697) (lf 11879702697)) (node (lf 14027399313) (lf 1157518573862993958) (lf 14027399313) (lf 14027399313)) (node (lf 1153054011597390000) (lf 7453178238191565750286) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3408249) (lf 7748398214159633039398) (lf 3408249) (lf 3408249)))) (node (node (node (lf 82209907429036952849055752) (lf 7895909108658213191704) (lf 135251876560946) (lf 82209907429036952849055752)) (node (lf 67624059232283) (lf 9372062982216054931510) (lf 67624059232283) (lf 67624059232283)) (node (lf 51133398278171) (lf 2416017416) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204578857147) (lf 1062958370958917652) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 52228882915351) (lf 7379454319987958022172) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819292319) (lf 137449759055994) (lf 12819292319) (lf 12819292319)) (node (lf 14967070879) (lf 1107976775717404680) (lf 14967070879) (lf 14967070879)) (node (lf 3416479) (lf 9224263832052555104278) (lf 3416479) (lf 3416479))) (node (node (lf 26941055131685) (lf 9297933719155262193694) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027432139) (lf 765700457405693974) (lf 14027432139) (lf 14027432139)) (node (lf 139104396091597) (lf 11140382732) (lf 139104396091597) (lf 139104396091597)) (node (lf 3490121) (lf 1125991174495322148) (lf 3490121) (lf 3490121))) (node (node (lf 133603213631667) (lf 8043618180232095678508) (lf 133603213631667) (lf 133603213631667)) (node (lf 48933972369429) (lf 1157533967294447658) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121131093) (lf 7748380186566983991310) (lf 8121131093) (lf 8121131093)) (node (lf 3473789) (lf 8781559997477323096102) (lf 3473789) (lf 3473789)))) (node (node (node (lf 5838921751) (lf 7895981166252251250712) (lf 137452242026566) (lf 5838921751)) (node (lf 138001528610995) (lf 9371909862027747311674) (lf 138001528610995) (lf 138001528610995)) (node (lf 122610245066907) (lf 82464848642056) (lf 122610245066907) (lf 122610245066907)) (node (lf 114852675792889672658419772) (lf 15972810772) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8191210140627843104918) (lf 7895990175650529263644) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548449) (lf 10804690956) (lf 1548449) (lf 1548449)) (node (lf 2105567) (lf 1125997771565187080) (lf 2105567) (lf 2105567)) (node (lf 3408153) (lf 9224480004834669281302) (lf 3408153) (lf 3408153))) (node (node (lf 25841409253391) (lf 7600896314765679738910) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858300615) (lf 1157518573057687578) (lf 114912858300615) (lf 114912858300615)) (node (lf 1648379043718479918) (lf 945866977925742604) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3490133) (lf 909835981346619428) (lf 3490133) (lf 3490133))) (node (node (lf 1098981675520925874) (lf 7896026214343152943150) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 65426781003847) (lf 1157560356110778418) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827109511255) (lf 129751902421006) (lf 69827109511255) (lf 69827109511255)) (node (lf 7895891089861657165840) (lf 9224471006431507546150) (lf 7895891089861657165840) (lf 7895891089861657165840))))) (node (node (node (node (lf 40133852274697) (lf 6420223621556246741008) (lf 8781596028473365381162) (lf 40133852274697)) (node (lf 135801968418983) (lf 9371927869829187059758) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 1157562556744679498) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372063017957968363702) (lf 294932) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 50029859676187) (lf 8855364980474223640600) (lf 9076861044835752968266) (lf 50029859676187)) (node (lf 8389107765) (lf 9372081008709192351820) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 1071939182068416520) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186634616894) (lf 1071939182068531222) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 100067236446375) (lf 7600959364060951412764) (lf 100067236446375) (lf 100067236446375)) (node (lf 127008023109831) (lf 891801246435426318) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 1071986461069115400) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 93468823470106) (lf 3162411) (lf 3162411))) (node (node (lf 8781505959783715651750) (lf 7822203205952626606120) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465169) (lf 141300800765988) (lf 5436465169) (lf 5436465169)) (node (lf 9372022478413690945710) (lf 6124994650483552600078) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3375473) (lf 1126015363751493668) (lf 3375473) (lf 3375473)))) (node (node (node (lf 113811198828687) (lf 8855391997673941401616) (lf 9002902918560800620594) (lf 113811198828687)) (node (lf 12416639145) (lf 9150512902146787754038) (lf 12416639145) (lf 12416639145)) (node (lf 8120901657) (lf 1157555961956515948) (lf 8120901657) (lf 8120901657)) (node (lf 69827377979483) (lf 1071950177184858132) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 33537051025421) (lf 7379409283991684235292) (lf 137454792163436) (lf 33537051025421)) (node (lf 4228341791) (lf 9298140915524447191126) (lf 4228341791) (lf 4228341791)) (node (lf 6376087631) (lf 130849265975304) (lf 6376087631) (lf 6376087631)) (node (lf 1056889) (lf 9076563778673043652630) (lf 1056889) (lf 1056889))) (node (node (lf 163830319906859) (lf 9150566931048665137180) (lf 163830319906859) (lf 163830319906859)) (node (lf 120410416455883) (lf 108856349040660) (lf 120410416455883) (lf 120410416455883)) (node (lf 9224444023324234301610) (lf 10066509836) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359031) (lf 9003074042152501477402) (lf 3359031) (lf 3359031))) (node (node (lf 11879686289) (lf 9371927866530652176424) (lf 11879686289) (lf 11879686289)) (node (lf 50033618231379) (lf 1157536166049300518) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 747675606019506190) (lf 16443662515) (lf 16443662515)) (node (lf 3506553) (lf 7453286337776762372134) (lf 3506553) (lf 3506553)))) (node (node (node (lf 46731190542357) (lf 6420178589958019465240) (lf 9224434984231558283314) (lf 46731190542357)) (node (lf 67623924949019) (lf 9298059835337991585850) (lf 67623924949019) (lf 67623924949019)) (node (lf 52232909840411) (lf 111055640559624) (lf 52232909840411) (lf 52232909840411)) (node (lf 138004481663163) (lf 1126008766681628692) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 86441664369572614550798358) (lf 8043537106642709839900) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325151) (lf 10804690952) (lf 17114325151) (lf 17114325151)) (node (lf 17114587343) (lf 1062942977795899400) (lf 17114587343) (lf 17114587343)) (node (lf 3547567) (lf 9224281846451064619030) (lf 3547567) (lf 3547567))) (node (node (lf 59926403964941) (lf 7822230222052832739358) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306960629963) (lf 1157536164975558678) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135039063399416012) (lf 891810587452260364) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3260747) (lf 945849385739436068) (lf 3260747) (lf 3260747))) (node (node (lf 133053390684339) (lf 8043699245025388494892) (lf 133053390684339) (lf 133053390684339)) (node (lf 12544308438262711230484) (lf 17248370730) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 139104664576213) (lf 9002758783581515202574) (lf 139104664576213) (lf 139104664576213)) (node (lf 3383707) (lf 8781596026274342125606) (lf 3383707) (lf 3383707)))) (node (node (node (lf 963870386419859607) (lf 7895990173451506008088) (lf 9224434995226674561094) (lf 963870386419859607)) (node (lf 102816351084699) (lf 9371927876426256826426) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003407855819) (lf 97859890479112) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245805) (lf 1108016358136594452) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270367) (lf 8043591149838238384156) (lf 270367) (lf 270367)) (node (lf 2105529) (lf 141298384551948) (lf 2105529) (lf 2105529)) (node (lf 2105565) (lf 1062958370958917640) (lf 2105565) (lf 2105565)) (node (lf 3522841) (lf 909811792090529818) (lf 3522841) (lf 3522841))) (node (node (lf 61026049777679) (lf 8855274911780210950174) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967695) (lf 1157536165243994138) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192058031) (lf 1126010965704917004) (lf 132507192058031) (lf 132507192058031)) (node (lf 3539287) (lf 1071965570347876388) (lf 3539287) (lf 3539287))) (node (node (lf 1499191) (lf 9150422825756193669166) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 1157540566243360838) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1684412239320891446) (lf 137448483930126) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 6420169578360718196752) (lf 97867943788586) (lf 6420169578360718196752) (lf 6420169578360718196752)))))) (node (node (node (node (node (lf 319497) (lf 7822122127965194256400) (lf 8707755008982864412714) (lf 319497)) (node (lf 93696104730989123407855638) (lf 7822347324439237607470) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 1157559257941311558) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204444672183) (lf 891795194289242132) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 31337759285257) (lf 7896026202248525037592) (lf 9224471024023693590598) (lf 31337759285257)) (node (lf 9224227824150620029098) (lf 7896161336625625464904) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8191345281055680184474) (lf 129749619998728) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664527069) (lf 7305604289999667413014) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319069) (lf 9297978754052024352796) (lf 1319069) (lf 1319069)) (node (lf 14295867593) (lf 141303082745868) (lf 14295867593) (lf 14295867593)) (node (lf 2105553) (lf 13556596744) (lf 2105553) (lf 2105553)) (node (lf 3293467) (lf 1107970178647621658) (lf 3293467) (lf 3293467))) (node (node (lf 131403519221927) (lf 7822347315643144585246) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405532717199) (lf 1157555956453589018) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773485231) (lf 15972810764) (lf 140203773485231) (lf 140203773485231)) (node (lf 3473761) (lf 13556596772) (lf 3473761) (lf 3473761)))) (node (node (node (lf 42334217707533) (lf 8043537100045640073232) (lf 134151828045866) (lf 42334217707533)) (node (lf 7010591510958326464662) (lf 8043618184630142189620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 1157559258746617938) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2039929) (lf 945847186716147732) (lf 2039929) (lf 2039929))) (node (node (lf 1270064576834289691) (lf 9298122867041077215256) (lf 9224480033421971603530) (lf 1270064576834289691)) (node (lf 12685107373) (lf 9298122896727891165262) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 747682203089190920) (lf 14832853197) (lf 14832853197)) (node (lf 140204578889919) (lf 91269531746326) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1384489) (lf 8043699236229295472668) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 17248141326) (lf 1646665) (lf 1646665)) (node (lf 1108016365720617126) (lf 1126030756914511880) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326251) (lf 7748524308352129875994) (lf 3326251) (lf 3326251))) (node (node (lf 1450033) (lf 7600959370658021179432) (lf 1450033) (lf 1450033)) (node (lf 14027448521) (lf 134151224066084) (lf 14027448521) (lf 14027448521)) (node (lf 132507192107217) (lf 82472901722126) (lf 132507192107217) (lf 132507192107217)) (node (lf 3211639) (lf 16778215460) (lf 3211639) (lf 3211639)))) (node (node (node (lf 113261375897743) (lf 9372026932528314974224) (lf 9224281861844227407922) (lf 113261375897743)) (node (lf 16711622837) (lf 8855419040162426601526) (lf 16711622837) (lf 16711622837)) (node (lf 14564368585) (lf 1157559260625666158) (lf 14564368585) (lf 14564368585)) (node (lf 1702429936701104186) (lf 11945787412) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 103364831715482) (lf 8043492070646436053020) (lf 137455329034356) (lf 103364831715482)) (node (lf 8523341871) (lf 9372063002007264231514) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 891803990382395400) (lf 6376054815) (lf 6376054815)) (node (lf 2105585) (lf 8781451902290172985366) (lf 2105585) (lf 2105585))) (node (node (lf 129205167055019) (lf 6346436652957855711262) (lf 129205167055019) (lf 129205167055019)) (node (lf 128656686547147) (lf 2105364) (lf 128656686547147) (lf 128656686547147)) (node (lf 68727060930637) (lf 108856349065228) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440961) (lf 891803990382395428) (lf 3440961) (lf 3440961))) (node (node (lf 1466419) (lf 8855220876281263800364) (lf 1466419) (lf 1466419)) (node (lf 133605092925651) (lf 1062940782329954342) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315699) (lf 945833992576598030) (lf 16846315699) (lf 16846315699)) (node (lf 3277179) (lf 108862791794726) (lf 3277179) (lf 3277179)))) (node (node (node (lf 2080579607) (lf 8043492068447412797464) (lf 115462009143366) (lf 2080579607)) (node (lf 103916399648923) (lf 8043708259921224646714) (lf 103916399648923) (lf 103916399648923)) (node (lf 67626072629275) (lf 78067741605896) (lf 67626072629275) (lf 67626072629275)) (node (lf 9298289549712696230074) (lf 1126010965704917012) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 122606218076311) (lf 7895981168451274506268) (lf 122606218076311) (lf 122606218076311)) (node (lf 1564861) (lf 141298384551944) (lf 1564861) (lf 1564861)) (node (lf 761945) (lf 891810587452260360) (lf 761945) (lf 761945)) (node (lf 3457297) (lf 130851950936086) (lf 3457297) (lf 3457297))) (node (node (lf 103365905588394) (lf 7822239229252087496734) (lf 103365905588394) (lf 103365905588394)) (node (lf 61028331806795) (lf 1157555956185153558) (lf 61028331806795) (lf 61028331806795)) (node (lf 1957999) (lf 909835981346619404) (lf 1957999) (lf 1957999)) (node (lf 3227987) (lf 891810587452260388) (lf 3227987) (lf 3227987))) (node (node (lf 64324987412501) (lf 9371927868729675431980) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443416787) (lf 1157562554597195818) (lf 16443416787) (lf 16443416787)) (node (lf 139104664330421) (lf 8707628892800135020558) (lf 139104664330421) (lf 139104664330421)) (node (lf 5829855753602429288464) (lf 130853024677926) (lf 5829855753602429288464) (lf 5829855753602429288464))))) (node (node (node (node (lf 581647) (lf 9297861653864642740240) (lf 7748542331546732412970) (lf 581647)) (node (lf 135802102669491) (lf 7896161322331974303790) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804653068499) (lf 1157540566511796298) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204310421719) (lf 1071939182068416532) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 101165808427158) (lf 8043618169236979400728) (lf 129755928952906) (lf 101165808427158)) (node (lf 9224227823600260169882) (lf 9298140907827865796680) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 765694402843820040) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513899808129212) (lf 765694402843934742) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1315079681447624741) (lf 7822257242551085383708) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14228750536) (lf 137449758998540) (lf 14228750536) (lf 14228750536)) (node (lf 1990887) (lf 14093533192) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 7453232287984164061210) (lf 3490077) (lf 3490077))) (node (node (lf 131403384971431) (lf 8043744273325080887326) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191291231262545068174) (lf 1157562553523453978) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 131407143362735) (lf 1099009158747635724) (lf 131407143362735) (lf 131407143362735)) (node (lf 3178861) (lf 1107996566926999588) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1171471) (lf 7822203192758487072784) (lf 9003083058147849257002) (lf 1171471)) (node (lf 9076653869361651826838) (lf 9372080995515052818484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401673) (lf 15973228654) (lf 5973401673) (lf 5973401673)) (node (lf 136905775554777) (lf 1125991174495322132) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 119857371906203) (lf 9372026936926361485336) (lf 137453047332946) (lf 119857371906203)) (node (lf 12685058205) (lf 9372062995410194464846) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 91262015537160) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099734106302) (lf 6567806584643981230102) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 101166882300070) (lf 7896161312436369653788) (lf 101166882300070) (lf 101166882300070)) (node (lf 14564270279) (lf 1157559254183215118) (lf 14564270279) (lf 14564270279)) (node (lf 15906726059) (lf 765690004797243404) (lf 15906726059) (lf 15906726059)) (node (lf 3162419) (lf 111061009776666) (lf 3162419) (lf 3162419))) (node (node (lf 3288670225) (lf 8855364989270316662824) (lf 3288670225) (lf 3288670225)) (node (lf 16174948557) (lf 137449758998564) (lf 16174948557) (lf 16174948557)) (node (lf 1153054011731837104) (lf 9224047654872394416142) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 3309943) (lf 1126030756914511908) (lf 3309943) (lf 3309943)))) (node (node (node (lf 44533509398537) (lf 6715317487938654404632) (lf 129754318340146) (lf 44533509398537)) (node (lf 9150418326558640242840) (lf 9150666024534118629430) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564270233) (lf 1157562559563251828) (lf 14564270233) (lf 14564270233)) (node (lf 140204713140411) (lf 909835981346619412) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1302559) (lf 9371657643955939688476) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 88520216551438) (lf 12819325087) (lf 12819325087)) (node (lf 14967070935) (lf 1062940778772611080) (lf 14967070935) (lf 14967070935)) (node (lf 3285391) (lf 8781541974282720559126) (lf 3285391) (lf 3285391))) (node (node (lf 128655344107691) (lf 6420241643651337650206) (lf 128655344107691) (lf 128655344107691)) (node (lf 59928551710733) (lf 137449758998548) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792233005) (lf 765703198936973324) (lf 68726792233005) (lf 68726792233005)) (node (lf 3547567) (lf 1071947978161569828) (lf 3547567) (lf 3547567))) (node (node (lf 102816619602099) (lf 9297978762848117375020) (lf 102816619602099) (lf 102816619602099)) (node (lf 133055538430163) (lf 1157562554328760358) (lf 133055538430163) (lf 133055538430163)) (node (lf 8389599349) (lf 1098956382188896270) (lf 8389599349) (lf 8389599349)) (node (lf 3391869) (lf 9076689888258703278118) (lf 3391869) (lf 3391869)))) (node (node (node (lf 47832447000599) (lf 6715371531134182948888) (lf 130855172161606) (lf 47832447000599)) (node (lf 138001394393243) (lf 8043735281518988918842) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733373595) (lf 909805195020582920) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732084797) (lf 1108000964973576212) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 122606218043535) (lf 6715398554930970476572) (lf 122606218043535) (lf 122606218043535)) (node (lf 2105535) (lf 2105352) (lf 2105535) (lf 2105535)) (node (lf 1827037) (lf 1071954575231434760) (lf 1827037) (lf 1827037)) (node (lf 3293461) (lf 8781713111068560949270) (lf 3293461) (lf 3293461))) (node (node (lf 129754989961386) (lf 9297978755151535980574) (lf 129754989961386) (lf 129754989961386)) (node (lf 61029271330891) (lf 1157562553255018518) (lf 61029271330891) (lf 61029271330891)) (node (lf 69826438094895) (lf 1098987168514752524) (lf 69826438094895) (lf 69826438094895)) (node (lf 3375445) (lf 1071954575231434788) (lf 3375445) (lf 3375445))) (node (node (lf 134702859460787) (lf 9371756733043346669614) (lf 134702859460787) (lf 134702859460787)) (node (lf 1761367) (lf 1157554858552557618) (lf 1761367) (lf 1761367)) (node (lf 1135041812513849524) (lf 8707773007988211138574) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 7379382255796850196496) (lf 9003074048749571244070) (lf 7379382255796850196496) (lf 7379382255796850196496))))) (node (node (node (node (lf 1677860873) (lf 7822131135164449013776) (lf 9076707904856236048426) (lf 1677860873)) (node (lf 105015642841239) (lf 8855419035764380090414) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804116164759) (lf 1157555959674814538) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310192311) (lf 93461307228180) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118759605141657) (lf 8855337958876459368472) (lf 137452510462026) (lf 118759605141657)) (node (lf 4094124061) (lf 8855365009061525962828) (lf 4094124061) (lf 4094124061)) (node (lf 6241869853) (lf 945838390622994440) (lf 6241869853) (lf 6241869853)) (node (lf 69827243728959) (lf 945838390623109142) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 100617059377319) (lf 9150422815860589019164) (lf 100617059377319) (lf 100617059377319)) (node (lf 1468220762757857351) (lf 1157516373229092878) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 892965) (lf 16375513096) (lf 892965) (lf 892965)) (node (lf 3522847) (lf 8781397861293667696666) (lf 3522847) (lf 3522847))) (node (node (lf 131404458746023) (lf 9298140884738121613342) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092016033906830) (lf 141298653020196) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 9529622542) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3285391) (lf 1071972167417741348) (lf 3285391) (lf 3285391)))) (node (node (node (lf 43433863667727) (lf 7822320286348798918672) (lf 108863597101106) (lf 43433863667727)) (node (lf 3825541145) (lf 9371846809433940754486) (lf 3825541145) (lf 3825541145)) (node (lf 5973385241) (lf 17248993398) (lf 5973385241) (lf 5973385241)) (node (lf 1153058410315055288) (lf 945849385739436052) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 15944730714125) (lf 6641539521041959993372) (lf 130857722298476) (lf 15944730714125)) (node (lf 16980091037) (lf 9372026969911710318676) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 111055640756232) (lf 16980353181) (lf 16980353181)) (node (lf 2105473) (lf 8707628897198181531670) (lf 2105473) (lf 2105473))) (node (node (lf 12349472937) (lf 9298122869240100470812) (lf 12349472937) (lf 12349472937)) (node (lf 1486237360290627659) (lf 17247272980) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16846250187) (lf 801723200399654924) (lf 16846250187) (lf 16846250187)) (node (lf 3309875) (lf 134150754304026) (lf 3309875) (lf 3309875))) (node (node (lf 11879702673) (lf 8855401018067335692328) (lf 11879702673) (lf 11879702673)) (node (lf 16174948497) (lf 1157522971909570598) (lf 16174948497) (lf 16174948497)) (node (lf 16577896691) (lf 84671925010446) (lf 16577896691) (lf 16577896691)) (node (lf 3424633) (lf 93469628776486) (lf 3424633) (lf 3424633)))) (node (node (node (lf 114910844559503) (lf 8043483061248158040088) (lf 137450899849266) (lf 114910844559503)) (node (lf 67624193450011) (lf 9372080996614564446262) (lf 67624193450011) (lf 67624193450011)) (node (lf 51133398212635) (lf 91262015340552) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204578791643) (lf 1071965570347876372) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 34636696870927) (lf 7600815248872875294748) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325175) (lf 10804625416) (lf 17114325175) (lf 17114325175)) (node (lf 14967038159) (lf 1125991174495322120) (lf 14967038159) (lf 14967038159)) (node (lf 3449251) (lf 111060741341206) (lf 3449251) (lf 3449251))) (node (node (lf 33538124898341) (lf 7822203200455068467230) (lf 33538124898341) (lf 33538124898341)) (node (lf 130306155323595) (lf 1157518572789252118) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091565) (lf 1062940778772611084) (lf 139104396091565) (lf 139104396091565)) (node (lf 3162443) (lf 801734195516096548) (lf 3162443) (lf 3162443))) (node (node (lf 102266796671155) (lf 9297996777246626889772) (lf 102266796671155) (lf 102266796671155)) (node (lf 51132995624981) (lf 1157536166317735978) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528305913909) (lf 91268994875406) (lf 66528305913909) (lf 66528305913909)) (node (lf 3506557) (lf 9002920926362240368678) (lf 3506557) (lf 3506557)))) (node (node (node (lf 118209782210711) (lf 6715398552731947221016) (lf 8781713137456840015942) (lf 118209782210711)) (node (lf 105015911211163) (lf 8855419042361449857082) (lf 105015911211163) (lf 105015911211163)) (node (lf 138003676356811) (lf 2416082952) (lf 138003676356811) (lf 138003676356811)) (node (lf 114852675792889672658288700) (lf 16375513108) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191210140627843104910) (lf 9297942725255005323292) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105533) (lf 17247141900) (lf 2105533) (lf 2105533)) (node (lf 1826977) (lf 909835981346619400) (lf 1826977) (lf 1826977)) (node (lf 3424537) (lf 747682203089272858) (lf 3424537) (lf 3424537))) (node (node (lf 61026049810471) (lf 7822257243650597011486) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858300559) (lf 1157522971104264218) (lf 114912858300559) (lf 114912858300559)) (node (lf 1648386740299874350) (lf 13556596748) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3539285) (lf 945864778902454308) (lf 3539285) (lf 3539285))) (node (node (lf 134152768102578) (lf 9150404811357684154414) (lf 134152768102578) (lf 134152768102578)) (node (lf 47834326425623) (lf 1157562555134066738) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827109511223) (lf 130851414065166) (lf 69827109511223) (lf 69827109511223)) (node (lf 9297843639466133225488) (lf 7305712387385840779306) (lf 9297843639466133225488) (lf 9297843639466133225488))))) (node (node (node (node (lf 40134926016521) (lf 7379454313390888255504) (lf 9002956957358282653738) (lf 40134926016521)) (node (lf 135801968418967) (lf 9298239972726016966702) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571270) (lf 14094180434) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372063017957968232630) (lf 130849265975316) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 50031738724379) (lf 7896161310237346398232) (lf 9003083075740035301450) (lf 50031738724379)) (node (lf 4094009373) (lf 7896161339924160348238) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 1098960780235292680) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711704186097745982) (lf 1107967979624366102) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1035927981531660455) (lf 7822320292945868685340) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 117661570236615) (lf 1157533965415399438) (lf 117661570236615) (lf 117661570236615)) (node (lf 16040911015) (lf 1099008059235991560) (lf 16040911015) (lf 16040911015)) (node (lf 3195179) (lf 7305712378589747757082) (lf 3195179) (lf 3195179))) (node (node (lf 8781442908838841073806) (lf 7822230227550390878248) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436448785) (lf 1318948) (lf 5436448785) (lf 5436448785)) (node (lf 1974385) (lf 6272568603073497448462) (lf 1974385) (lf 1974385)) (node (lf 3457393) (lf 15838576676) (lf 3457393) (lf 3457393)))) (node (node (node (lf 95668115996815) (lf 9298113855443775946768) (lf 9224263847445717893170) (lf 95668115996815)) (node (lf 12416639129) (lf 7896161326730020814902) (lf 12416639129) (lf 12416639129)) (node (lf 14564384981) (lf 1157559260491448428) (lf 14564384981) (lf 14564384981)) (node (lf 69827377979451) (lf 1098971775351734292) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 51129237069837) (lf 7526983236581629083676) (lf 134156391448686) (lf 51129237069837)) (node (lf 8523341883) (lf 9371927891819419615318) (lf 8523341883) (lf 8523341883)) (node (lf 8523604059) (lf 134148203511816) (lf 8523604059) (lf 8523604059)) (node (lf 1056881) (lf 9224137731262988501014) (lf 1056881) (lf 1056881))) (node (node (lf 163831125213227) (lf 9298140883638609985564) (lf 163831125213227) (lf 163831125213227)) (node (lf 129207314784459) (lf 108860308766740) (lf 129207314784459) (lf 129207314784459)) (node (lf 1941613) (lf 1071939182068416524) (lf 1941613) (lf 1941613)) (node (lf 3359035) (lf 9076861018447473901594) (lf 3359035) (lf 3359035))) (node (node (lf 16174686381) (lf 9298239969427482083368) (lf 16174686381) (lf 16174686381)) (node (lf 185823237144659) (lf 945847192018108454) (lf 185823237144659) (lf 185823237144659)) (node (lf 16846348531) (lf 765690004797423630) (lf 16846348531) (lf 16846348531)) (node (lf 3539321) (lf 97867675353126) (lf 3539321) (lf 3539321)))) (node (node (node (lf 46732801155093) (lf 6862900447727854010392) (lf 7748542346939895201862) (lf 46732801155093)) (node (lf 67623924883483) (lf 9371846811632964010042) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626341195803) (lf 115454223941640) (lf 67626341195803) (lf 67626341195803)) (node (lf 9372081034555501134042) (lf 945866977925742612) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 86441664369572614550798350) (lf 9297915703657241051164) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 516153) (lf 17247141896) (lf 516153) (lf 516153)) (node (lf 14966972575) (lf 1071950177184858120) (lf 14966972575) (lf 14966972575)) (node (lf 3178765) (lf 115458787917846) (lf 3178765) (lf 3178765))) (node (node (lf 59926403915789) (lf 8043591150937750011934) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906513101) (lf 1157540563022135318) (lf 15906513101) (lf 15906513101)) (node (lf 1135039063399415980) (lf 945853783786012684) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3293515) (lf 11408850980) (lf 3293515) (lf 3293515))) (node (node (lf 133053390700723) (lf 9371864818334892130348) (lf 133053390700723) (lf 133053390700723)) (node (lf 14564368595) (lf 1157554858015686698) (lf 14564368595) (lf 14564368595)) (node (lf 139104664576181) (lf 9224119712466432475150) (lf 139104664576181) (lf 139104664576181)) (node (lf 3408255) (lf 9002956955159259398182) (lf 3408255) (lf 3408255)))) (node (node (node (lf 117659959230615) (lf 9371756720948718764056) (lf 9003083073541012045894) (lf 117659959230615)) (node (lf 138001260109995) (lf 9298239979323086733370) (lf 138001260109995) (lf 138001260109995)) (node (lf 120410684874907) (lf 108856348934152) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245789) (lf 1126030756914511892) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270365) (lf 6863008536317934354460) (lf 270365) (lf 270365)) (node (lf 1450145) (lf 97867339808780) (lf 1450145) (lf 1450145)) (node (lf 1810593) (lf 1071965570347876360) (lf 1810593) (lf 1810593)) (node (lf 3162395) (lf 945840589646364698) (lf 3162395) (lf 3162395))) (node (node (lf 91277957943850287122137102) (lf 9150422816960100646942) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609439695047) (lf 1157540563290570778) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203907735759) (lf 14093533196) (lf 140203907735759) (lf 140203907735759)) (node (lf 3318163) (lf 1098987168514752548) (lf 3318163) (lf 3318163))) (node (node (lf 30239992635415) (lf 9297996778346138517550) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215052822) (lf 17248600134) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1684415537855774774) (lf 9003074035555431710734) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 6641530507245635469328) (lf 8707664936990316838954) (lf 6641530507245635469328) (lf 6641530507245635469328)))))) (node (node (node (node (node (lf 581641) (lf 7895909104260166680592) (lf 8781541985277836836906) (lf 581641)) (node (lf 93696104730989123407757334) (lf 9150512897748741242926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441649815) (lf 1157560357452955718) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775440087) (lf 909809593067159572) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 84628054252200188107210772) (lf 9297978751853001097240) (lf 115462277578826) (lf 84628054252200188107210772)) (node (lf 9224227824150620029082) (lf 8855392028460266979400) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 135247849226248) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527037) (lf 7748326147769501958166) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1319065) (lf 9371765730346996776988) (lf 1319065) (lf 1319065)) (node (lf 1679561) (lf 141303216979980) (lf 1679561) (lf 1679561)) (node (lf 1712289) (lf 1071967769371164680) (lf 1712289) (lf 1712289)) (node (lf 3326235) (lf 1125984577425539098) (lf 3326235) (lf 3326235))) (node (node (lf 131403519221903) (lf 8043708244528061857822) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609439662223) (lf 1098966830100152346) (lf 122609439662223) (lf 122609439662223)) (node (lf 131407411798191) (lf 16375513100) (lf 131407411798191) (lf 131407411798191)) (node (lf 3490145) (lf 1062960569982205988) (lf 3490145) (lf 3490145)))) (node (node (node (lf 42334217805837) (lf 9297915697060171284496) (lf 135251339690026) (lf 42334217805837)) (node (lf 9076653869361651925158) (lf 9298122882434240004148) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 1157560358258262098) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950812216) (lf 11140382740) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 120409073885339) (lf 9371909843336049639448) (lf 129756465823826) (lf 120409073885339)) (node (lf 12685107357) (lf 9371909873022863589454) (lf 12685107357) (lf 12685107357)) (node (lf 16980353243) (lf 801725399422943240) (lf 16980353243) (lf 16980353243)) (node (lf 140204578824415) (lf 8781397859094644441110) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 22542605918217) (lf 7896134290838605381660) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101460473106039095304) (lf 1157554856136638478) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16040960235) (lf 1126035154961088520) (lf 16040960235) (lf 16040960235)) (node (lf 3457325) (lf 108861986488346) (lf 3457325) (lf 3457325))) (node (node (lf 3288719405) (lf 7896107275837910876200) (lf 3288719405) (lf 3288719405)) (node (lf 16174948559) (lf 141303619682340) (lf 16174948559) (lf 16174948559)) (node (lf 132507192107185) (lf 8707538820807587446798) (lf 132507192107185) (lf 132507192107185)) (node (lf 3228023) (lf 1071986461069115428) (lf 3228023) (lf 3228023)))) (node (node (node (lf 9346855575561) (lf 9372080975723843518480) (lf 115460666966066) (lf 9346855575561)) (node (lf 12416524441) (lf 9150566945342316298294) (lf 12416524441) (lf 12416524441)) (node (lf 16711885013) (lf 1157560360137310318) (lf 16711885013) (lf 16711885013)) (node (lf 1702428837122097210) (lf 1071954575231434772) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 990895282853224602) (lf 8855148809891132719132) (lf 137455463252086) (lf 990895282853224602)) (node (lf 8523341855) (lf 9372081016405773746266) (lf 8523341855) (lf 8523341855)) (node (lf 8523604047) (lf 909818389160312840) (lf 8523604047) (lf 8523604047)) (node (lf 3187075) (lf 9224173760060007530518) (lf 3187075) (lf 3187075))) (node (node (lf 102266259734699) (lf 6715371534432717832222) (lf 102266259734699) (lf 102266259734699)) (node (lf 128657491853515) (lf 141303082745876) (lf 128657491853515) (lf 128657491853515)) (node (lf 68727060930605) (lf 111055640756236) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473729) (lf 909818389160312868) (lf 3473729) (lf 3473729))) (node (node (lf 168228903354419) (lf 9150368781461153497132) (lf 168228903354419) (lf 168228903354419)) (node (lf 1089990970954121427) (lf 1157554857747251238) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16309182643) (lf 9529753614) (lf 16309182643) (lf 16309182643)) (node (lf 3309947) (lf 8707755006783841157158) (lf 3309947) (lf 3309947)))) (node (node (node (lf 30238650343447) (lf 9297870665461944008728) (lf 8707809067571555745862) (lf 30238650343447)) (node (lf 138001394393267) (lf 8855364999165921312826) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733439179) (lf 747675606019325960) (lf 121510733439179) (lf 121510733439179)) (node (lf 9372076526007534436538) (lf 14093533204) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 105014032031887) (lf 8043555121041219354652) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564857) (lf 93469293232136) (lf 1564857) (lf 1564857)) (node (lf 1056857) (lf 909824986230177800) (lf 1056857) (lf 1056857)) (node (lf 3490065) (lf 134150485868566) (lf 3490065) (lf 3490065))) (node (node (lf 1062952877965025450) (lf 8043600158137004769310) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 52232104534087) (lf 1157559254720086038) (lf 52232104534087) (lf 52232104534087)) (node (lf 69826572574799) (lf 945864778902454284) (lf 69826572574799) (lf 69826572574799)) (node (lf 3277139) (lf 909824986230177828) (lf 3277139) (lf 3277139))) (node (node (lf 64324987297813) (lf 9372026947921477763116) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443449557) (lf 1157536166854606898) (lf 16443449557) (lf 16443449557)) (node (lf 1135043461982863572) (lf 97866064740366) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 6198790635077291409424) (lf 134151559610406) (lf 6198790635077291409424) (lf 6198790635077291409424))))) (node (node (node (node (lf 319511) (lf 9371648630159615164432) (lf 111062083518506) (lf 319511)) (node (lf 101717107859607) (lf 8043744282121173909550) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631447) (lf 13557309514) (lf 122609976631447) (lf 122609976631447)) (node (lf 135805995245751) (lf 1107967979624251412) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118757994471574) (lf 7600959361861928157208) (lf 130855440597066) (lf 118757994471574)) (node (lf 1548349) (lf 9371927884122838220872) (lf 1548349) (lf 1548349)) (node (lf 6241869909) (lf 801723200399654920) (lf 6241869909) (lf 6241869909)) (node (lf 9445872510601273245884) (lf 801723200399769622) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1368103) (lf 7896044218846057807900) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 141304022384652) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 1126015363751493640) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 7748380193164053757978) (lf 3522845) (lf 3522845))) (node (node (lf 105015105904783) (lf 9298122870339612098590) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781587041621250719886) (lf 91270269943844) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140203773255855) (lf 1126034055449444364) (lf 140203773255855) (lf 140203773255855)) (node (lf 3211631) (lf 1126010965704917028) (lf 3211631) (lf 3211631)))) (node (node (node (lf 25840603766799) (lf 7822239221555506102288) (lf 9076897056040585953322) (lf 25840603766799)) (node (lf 9076653868811560468630) (lf 7896044233139708969014) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401625) (lf 17248927854) (lf 5973401625) (lf 5973401625)) (node (lf 136905641107641) (lf 801734195516096532) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 981886983952629915) (lf 9372080980121890029592) (lf 8781713144053909782610) (lf 981886983952629915)) (node (lf 16980091061) (lf 9298122900026426048596) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 93461307228168) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099733975230) (lf 7453250300183650320406) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11812544678) (lf 8043735265026314502172) (lf 11812544678) (lf 11812544678)) (node (lf 118761216090310) (lf 1157560353694859278) (lf 118761216090310) (lf 118761216090310)) (node (lf 16846282987) (lf 9529573388) (lf 16846282987) (lf 16846282987)) (node (lf 3195187) (lf 115459056353306) (lf 3195187) (lf 3195187))) (node (node (lf 7583703057) (lf 9298086847040151207976) (lf 7583703057) (lf 7583703057)) (node (lf 14027432081) (lf 141304022384676) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464107209818288) (lf 693632410356760590) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3342711) (lf 1126034055449444388) (lf 3342711) (lf 3342711)))) (node (node (node (lf 82209907429036952849072140) (lf 6862891440528599253016) (lf 130853829984306) (lf 82209907429036952849072140)) (node (lf 1531963) (lf 9298239977124063477814) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 1157562559697469558) (lf 16711884953) (lf 16711884953)) (node (lf 139105067229403) (lf 945864778902454292) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 17044242358287) (lf 6346436651858344083484) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325179) (lf 10805583892) (lf 17114325179) (lf 17114325179)) (node (lf 14967070927) (lf 1071947978161569800) (lf 14967070927) (lf 14967070927)) (node (lf 3318163) (lf 9002902903167637831702) (lf 3318163) (lf 3318163))) (node (node (lf 128655344124075) (lf 6862963501421172195358) (lf 128655344124075) (lf 128655344124075)) (node (lf 12249124504285802504266) (lf 1157509776696098838) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13429788193594314162220) (lf 801731996492808204) (lf 13429788193594314162220) (lf 13429788193594314162220)) (node (lf 3227975) (lf 1098969576328445988) (lf 3227975) (lf 3227975))) (node (node (lf 133602945179827) (lf 9371765739143089799212) (lf 133602945179827) (lf 133602945179827)) (node (lf 133055538446547) (lf 1157522972178006058) (lf 133055538446547) (lf 133055538446547)) (node (lf 68727597867093) (lf 1107963581577854990) (lf 68727597867093) (lf 68727597867093)) (node (lf 3416479) (lf 7748542329347709157414) (lf 3416479) (lf 3416479)))) (node (node (node (lf 5838725143) (lf 7895963151853741735960) (lf 134153707094086) (lf 5838725143)) (node (lf 105015911276715) (lf 8043744288718243676218) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066955) (lf 9529573384) (lf 122610245066955) (lf 122610245066955)) (node (lf 68727732019261) (lf 1126015363751493652) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 7010483411371519295630) (lf 6862972507520915324956) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548473) (lf 134151224066056) (lf 1548473) (lf 1548473)) (node (lf 1827033) (lf 1098976173398310920) (lf 1827033) (lf 1827033)) (node (lf 3326229) (lf 9003083047152732979222) (lf 3326229) (lf 3326229))) (node (node (lf 129754989985965) (lf 7379535385880762466334) (lf 129754989985965) (lf 129754989985965)) (node (lf 61028197556239) (lf 88521021095962) (lf 61028197556239) (lf 61028197556239)) (node (lf 1648386740367253582) (lf 1107994367903711244) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3391829) (lf 1107983372787269668) (lf 3391829) (lf 3391829))) (node (node (lf 103366442524850) (lf 7600878309163263246382) (lf 103366442524850) (lf 103366442524850)) (node (lf 48934106587207) (lf 1157555958064201778) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135043461982617780) (lf 9002920913168100835342) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 7600743184681767469072) (lf 9003083055948826001446) (lf 7600743184681767469072) (lf 7600743184681767469072))))) (node (node (node (node (lf 2751602697) (lf 8043492064049366286352) (lf 9224281857446180896810) (lf 2751602697)) (node (lf 135802505322675) (lf 9150566940944269787182) (lf 135802505322675) (lf 135802505322675)) (node (lf 135804653068487) (lf 1157559258209747018) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805189939383) (lf 108856349065236) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1269787) (lf 9298059816646293913624) (lf 8781713139655863271498) (lf 1269787)) (node (lf 8389107771) (lf 9298086866831360507980) (lf 8389107771) (lf 8389107771)) (node (lf 6241820749) (lf 10066509832) (lf 6241820749) (lf 6241820749)) (node (lf 69827243663455) (lf 10066624534) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 127005875314855) (lf 9297996768450533867548) (lf 127005875314855) (lf 127005875314855)) (node (lf 118211393167559) (lf 801729253887852558) (lf 118211393167559) (lf 118211393167559)) (node (lf 958501) (lf 16509747208) (lf 958501) (lf 958501)) (node (lf 3178789) (lf 9224119719063502241818) (lf 3178789) (lf 3178789))) (node (node (lf 131403384938639) (lf 9371927861033094037534) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465229) (lf 141299189956644) (lf 5436465229) (lf 5436465229)) (node (lf 9372026984762365821102) (lf 5682272792713718054926) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3309935) (lf 1098993765584617508) (lf 3309935) (lf 3309935)))) (node (node (node (lf 96217938927759) (lf 7822347307946563190800) (lf 8707755013380910923826) (lf 96217938927759)) (node (lf 8120639513) (lf 7896134305132256542774) (lf 8120639513) (lf 8120639513)) (node (lf 8120901705) (lf 16778535034) (lf 8120901705) (lf 8120901705)) (node (lf 1153058410180837560) (lf 11408850964) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 33537051025429) (lf 6715326497336932417564) (lf 134156257230956) (lf 33537051025429)) (node (lf 4228341815) (lf 8855419057754612645974) (lf 4228341815) (lf 4228341815)) (node (lf 1826911) (lf 115454224138248) (lf 1826911) (lf 1826911)) (node (lf 1056895) (lf 8781415873493153955862) (lf 1056895) (lf 1056895))) (node (node (lf 1400875) (lf 9371909845535072895004) (lf 1400875) (lf 1400875)) (node (lf 181425459003467) (lf 91270269943828) (lf 181425459003467) (lf 181425459003467)) (node (lf 16846250155) (lf 891795194289242124) (lf 16846250155) (lf 16846250155)) (node (lf 3326259) (lf 135250265948186) (lf 3326259) (lf 3326259))) (node (node (lf 16174686383) (lf 9298122875837170237480) (lf 16174686383) (lf 16174686383)) (node (lf 8855378520966094717072) (lf 891803996489564198) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16846332147) (lf 8781343811501069385742) (lf 16846332147) (lf 16846332147)) (node (lf 3449251) (lf 8707628905994274553894) (lf 3449251) (lf 3449251)))) (node (node (node (lf 114361021759633) (lf 8855139800492854706200) (lf 8781713126461723738162) (lf 114361021759633)) (node (lf 32439015923739) (lf 8043681238323460374586) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626206978075) (lf 97859890413576) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204578791611) (lf 1098987168514752532) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 52228882915343) (lf 7822176177757792567324) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819226783) (lf 17247076360) (lf 12819226783) (lf 12819226783)) (node (lf 17114587351) (lf 801734195516096520) (lf 17114587351) (lf 17114587351)) (node (lf 3482023) (lf 8707773012386257649686) (lf 3482023) (lf 3482023))) (node (node (lf 24741897609229) (lf 8043564129339985739806) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832738507) (lf 1157522970835828758) (lf 14832738507) (lf 14832738507)) (node (lf 132507057627309) (lf 891806189405683724) (lf 132507057627309) (lf 132507057627309)) (node (lf 3195211) (lf 891806189405683748) (lf 3195211) (lf 3195211))) (node (node (lf 1089973376620331187) (lf 9371783753541599313964) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 64327135158293) (lf 1157540564364312618) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389566549) (lf 8707610878401625505806) (lf 8389566549) (lf 8389566549)) (node (lf 3539325) (lf 9224281855247157641254) (lf 3539325) (lf 3539325)))) (node (node (node (lf 100066162573463) (lf 7379481339386699038744) (lf 9003074066341757288518) (lf 100066162573463)) (node (lf 138001528610987) (lf 9150566947541339553850) (lf 138001528610987) (lf 138001528610987)) (node (lf 122610245001371) (lf 91262015406088) (lf 122610245001371) (lf 122610245001371)) (node (lf 114852675792889672121417788) (lf 16509747220) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8191210140627843072142) (lf 6862999529118679597084) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1515697) (lf 141297579147276) (lf 1515697) (lf 1515697)) (node (lf 1810649) (lf 945864778902454280) (lf 1810649) (lf 1810649)) (node (lf 3473689) (lf 801725399423025178) (lf 3473689) (lf 3473689))) (node (node (lf 61026049810447) (lf 7896044219945569435678) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405666967751) (lf 891801247240732698) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735783) (lf 1098989367538040844) (lf 140203907735783) (lf 140203907735783)) (node (lf 3359063) (lf 13288128548) (lf 3359063) (lf 3359063))) (node (node (lf 134153036538034) (lf 9297978763947629002798) (lf 134153036538034) (lf 134153036538034)) (node (lf 65426781003799) (lf 909835987185123398) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440148023) (lf 134149948997646) (lf 66528440148023) (lf 66528440148023)) (node (lf 5829873768000938803216) (lf 7453286339975785627690) (lf 5829873768000938803216) (lf 5829873768000938803216))))) (node (node (node (node (lf 40134926082057) (lf 7600815242275805528080) (lf 9224317886243199926314) (lf 40134926082057)) (node (lf 105015642742935) (lf 9298276001523035996206) (lf 105015642742935) (lf 105015642742935)) (node (lf 8191327264458147414166) (lf 17248698450) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9150697582724241866934) (lf 135247849357332) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 50031738740763) (lf 8855392002071987912728) (lf 9076870052035007725642) (lf 50031738740763)) (node (lf 8389107757) (lf 8043744299713359953998) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 1107967979624251400) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711701987074490430) (lf 1125982378402283542) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 126455515512999) (lf 7896107269240841109532) (lf 126455515512999) (lf 126455515512999)) (node (lf 126457663258823) (lf 1157536164438687758) (lf 126457663258823) (lf 126457663258823)) (node (lf 16577781959) (lf 1108015258624950280) (lf 16577781959) (lf 16577781959)) (node (lf 3244331) (lf 97866870046746) (lf 3244331) (lf 3244331))) (node (node (lf 8781505959783715651726) (lf 7896026211044618059816) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436416017) (lf 2105380) (lf 5436416017) (lf 5436416017)) (node (lf 111225898279995991998988336) (lf 7305586271203111387150) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3482023) (lf 15972810788) (lf 3482023) (lf 3482023)))) (node (node (node (lf 113260302041231) (lf 9371900831738748370960) (lf 7748542335944778924082) (lf 113260302041231)) (node (lf 16711622839) (lf 8855392018564662329398) (lf 16711622839) (lf 16711622839)) (node (lf 14564384969) (lf 1157560360003092588) (lf 14564384969) (lf 14564384969)) (node (lf 68727731871803) (lf 891810587452260372) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 51131384569883) (lf 7600770212876601507868) (lf 135255903092846) (lf 51131384569883)) (node (lf 4228309023) (lf 9150666042126304673878) (lf 4228309023) (lf 4228309023)) (node (lf 6376087583) (lf 135247849357320) (lf 6376087583) (lf 6376087583)) (node (lf 2105599) (lf 7305712376390724501526) (lf 2105599) (lf 2105599))) (node (node (lf 163831125229611) (lf 9371927859933582409756) (lf 163831125229611) (lf 163831125229611)) (node (lf 129207314800843) (lf 111061479538708) (lf 129207314800843) (lf 129207314800843)) (node (lf 8389533805) (lf 1107967979624251404) (lf 8389533805) (lf 8389533805)) (node (lf 3350935) (lf 9076897047244492931098) (lf 3350935) (lf 3350935))) (node (node (lf 11879653521) (lf 9372026945722454507560) (lf 11879653521) (lf 11879653521)) (node (lf 185823505580115) (lf 1157540564095877158) (lf 185823505580115) (lf 185823505580115)) (node (lf 16577880275) (lf 801718802353258510) (lf 16577880275) (lf 16577880275)) (node (lf 3187075) (lf 8707664934791293583398) (lf 3187075) (lf 3187075)))) (node (node (node (lf 46732801187861) (lf 7379409281792660979736) (lf 111063962566726) (lf 46732801187861)) (node (lf 94905178124558541550665770) (lf 8043699252721969889338) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 67626072694859) (lf 98312) (lf 67626072694859) (lf 67626072694859)) (node (lf 9372081034555501134010) (lf 13556596756) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 86441664369572614550765582) (lf 6420241642551826022428) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 516145) (lf 88521021014024) (lf 516145) (lf 516145)) (node (lf 17114587295) (lf 1098971775351734280) (lf 17114587295) (lf 17114587295)) (node (lf 3293453) (lf 8781596017478249103382) (lf 3293453) (lf 3293453))) (node (node (lf 90673421238059478307651596) (lf 6863008537417445982238) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15906611405) (lf 10805755926) (lf 15906611405) (lf 15906611405)) (node (lf 1080994218401956012) (lf 11945787404) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3342667) (lf 1071950177184858148) (lf 3342667) (lf 3342667))) (node (node (lf 1482805) (lf 7896161321232462676012) (lf 1482805) (lf 1482805)) (node (lf 134704738771155) (lf 1157555957527330858) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104933028053) (lf 6567806580245934718990) (lf 139104933028053) (lf 139104933028053)) (node (lf 3506559) (lf 9076743931454231822374) (lf 3506559) (lf 3506559)))) (node (node (node (lf 117659959279767) (lf 7379517368183718068248) (lf 9076870049835984470086) (lf 117659959279767)) (node (lf 138001260109979) (lf 9372026955618059157562) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003407855771) (lf 111055640625160) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067245757) (lf 1126034055449444372) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270361) (lf 7896026204447548293148) (lf 270361) (lf 270361)) (node (lf 2105521) (lf 108862456250380) (lf 2105521) (lf 2105521)) (node (lf 1777873) (lf 1098987168514752520) (lf 1777873) (lf 1777873)) (node (lf 3195163) (lf 10335059994) (lf 3195163) (lf 3195163))) (node (node (lf 97318524510375) (lf 9297996769550045495326) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405532717255) (lf 10805788698) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203907735727) (lf 1098993765584617484) (lf 140203907735727) (lf 140203907735727)) (node (lf 3375457) (lf 1107994367903711268) (lf 3375457) (lf 3375457))) (node (node (lf 65424633258023) (lf 9371783754641110941742) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748167) (lf 1062958374515998790) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204444672243) (lf 747680004065902612) (lf 140204444672243) (lf 140204444672243)) (node (lf 6862891436130552741904) (lf 7453376411968333201450) (lf 6862891436130552741904) (lf 6862891436130552741904)))))))
set_option maxRecDepth 524288 in
private def p30091 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14bc36286c10d7e0bd436386630cba0a0c28685b70b2605040c8855d00162cb42898b268d8f0184363837f0d93004c5fe46c788a20d8c5f580610a5e1b0435f84fb09e612142e1865f049e144428d8013180e2fe42e9865b8e621b2c3ac83388777002c58c43358f521d62030c6c10d7e0cd403086630cba16dc2de85c30b8a307c12783bb0eca1da436586cf0eb21cd432d85130d92174c5f686c50d82156c873834b0d8e0cdc5f346c997e62c2c5d5465b97e2312c2e9c1ff03950eee1dd85d317e207fc62545d38ba607fc5c5865b187e306232dc461077e0f5c5a545d38d861afc5f985d30d8e0f042fb85f91589174e87390e88777093c61782ed021e0bec113865b07760f041de86c921ce1bac2e990e88dd72d5461e46c98d8e174c60b846117111b1e5f3846116e9174e0e5872f0d921e942e985fa8cb71b0c3608bf318962e2c61f8c1908c2291c8788a4887770bd408784fb0602196c87383470692032436383bb21ae2e22363c6c30d7e291c2f98a4a87771b1436182ff05da0eec36385f3149a240c2b4809b13ea25ac01d81a08d8f1afc1858a408cb72cd4361865b148e1184608465b8d7e17cc60884611495018619a84fb09e6196c24290e721be018428885b70b8a43a45f845d78b8a1442030c4fb09e6196c24283350d821afc286865f049e43dc13e85d718462f5c866871b0d8e1bac0308c2521ce2d3a030cb7d0d861b042f385e907a2077c5a08061016a2c022ebc3350d821afc286865f21ee09f427d84f30cb6121422886c50d860bfc17a85d70bce0f4450f81650aba09f438f8b950a2a2f7238fc24f219a1c7c3658c458eca0efa50fcba30a2a438a4e5c7170e35175e2eb8c450a26438a2ebc6c50d824384127845121ce144c08782ed05fe066c36186c117ba272c0ba871f0d961d941df85d30bae287a87bd0df17d543a62898bec8dfb1bf43df86eaa1bf196c22883350d821afc86f850d0cbe093c8748a19183d43d605a80a2947315b42b48a389433143436186c114320efc1e885e71865286628686c30d821da43678735039607240ff81df0bd2312c28f8a18a1e70fcc5cd50f18ba2173c877c1c9172e0efa876c77d0ed143ae3ca8766a1bf196c19a90df0b6e13ec27984850d8a1b0487490e196aa438461e50e989f613cc24285131856439e36286c121c143960ba813aa1c71b1436090e1187530fe36286c10a2630fc870c3590ab5437e19a851097370f040e58b978ed21df439a4b07988e0da460346cd8d861afc17d82ed0c32186c20a82248cb70cd436086bf0b86197c23d865b04fa1b345cb8b070a2e2fc2366c3350b8611ec36086bf0cbe196c13e845117361b3286ec0b500c14356005801316392f860fe8b6897372c1c86a4b558a2a2e9a366c6cd17362c1c28b8c168e2f1efc38b46cd849e1b1436086cd0696156c5d08b070a2e30f2583c6c30d820bec17a81ef0bd11b3619b87590eb61b2c36687310e061b0c36082fb05ea07bc2f48b07166b2dc428b8b88960f028c5838b49166a2c2e0f181c8960f02d458581e503911b763df86dc942f1e54399465b849e114436286c10cb62f7c60a8b550ab630ec50b813d0e461b3c3ae8337069a2c1a5aacc150d8a1b041a583370eba1b3c391813d02a215745aa8c3a8cb7093c22886c50d82196c2ad824f17b611441a590cd0e461b3c3ae833718212ab62fc8a20943b17dc556465b8cb62f845ee49c993860ce232dc9c9219a1c8c367875d02ea0bd417f8167021e0bb40cd833718561b143608a1d0cb5434e39189c38efa1d7219ac6c10d7e143c29485350a6e0cd43308c2b09f613cc242850f13862f86869851317c1434e36186c11389270e86984fb09e6121408782ed05fe066c28786c30d82270c28989c51889280e36186bf082218624e1c4fb09e61214287850b0d861b045018013138a270a501c4fb09e6121436184510d82280c1e185e721ab144c6194a0382ea0f2c86a86c90f1e1b04190832306c60ce42b9875d0d9e1c8c09d8a1d0a8e0c1450150db8a020c0417d8413012a01f286cc4130645435638e875702760cdc50ec6c50d8215242a68a1ca1a713ec27984850a1e272660986c30d82144c60b89c587ca179a32dc9c90a8a271219ac5370a6a14a432d8334980b0da42b949c3a1a6301219ac33513852d9e0ae834d005702d40154b55a19a04f450bc1591745272e5ee90cd1875270e17a82ff02ce143c28586bf0d86186c08782ed0336271c5ee8c3b187e2e840ba89c302ae2c124e3c515173d270e36186bf138e272c2fa89c2942b2e0c28a8b70866b003c12782f505da0a0c28786c10d8607342f4833516ce142c08782fb21aa285c1168a1516aa435e2898b8298431ea438f4b55984211845aa50d58026434e2898c0096cf2d9c5c48c1708c2309450a8a198026301219ac50f0d821b0c2f48334942b143c4f5c413079d0cd6610810f05da0bfc0cd86c50d821afc4f58be1188a30f486681750e46285450c8a1b0d9e15142b3875d066927ae08782ed05fe066c4f590d30a2630ea869c1750a262f724f5c6c30d8227aa610cc170a26304a5aacc25169f144c6104a17821e0bb417f819b0d861b0435f8619043a10445b38b4f16b62d545ae846113d7285c50c85d113d54346007801316b12d565b2817516a9433e36286bf031a164a866c175027d) (ReplayFast.packedGroup 6 0x1b1435f84fb06020bd400d80cb12810a6e294866280371afc362850506020bfc17d82f505da0a6c0318057187a2114456801b120e008c56b808115e91f362b18a9b16091b565bd834d15ed1b4e17d82ed044a148411446b58daa1dc41ed401b8d8a1afc183830b15222ad48a7801a88670bd417f81650d8a1b0448385631536166214dc6c10d7e1b1456582a109421b0c56486b505f60bd44df86d30f9a10cc29e829b0cf228ac4f3c5cb03f110ce56e89bf0da61b1435f89e70866454455a83051521279e35f86c505ea0bfc0b789e70a0a0c040108c1695bb1b1435f82ff05ea241c528816f13ce2a6c3b7c0271609006e35f86c50a0a0bfc1808057108a140417d809515ba006c45644338d7e1b143b786c1159612843618ac90b9e10cc1ed914f8d8a1afc280830105f6016c8a751518d7e1b1428282ff0602015c422850105f62b5c00d914f812a22b24dfc6bf0d8a03f43618ac90a0a0c0417f86f3229e22b421d82370112015c4228019228226fa8a7c50106020bec04a514d8d861afc290821b0b82186a385c0ff0e15271636186c113891bd63db86f4a2971d1417147db81fe022c02987738dea1edc37146d98db21dca39dc7db0e751be63c486f8a2931b1435f851d032e164a8a3cbfd18220da461751458542030a14dc5d10535450e36286c30d82179c287855ca2830bfc17d8134a27f1b14360855c8dcb1c443bf46d78dae1b92388c7db0e21292e52587708e17022c38580c2a27b17f4397913b8f821e925cbc3bd172e071a899c6c30d7e44ca89cc201086d44de36186bf0a3e186a89ac6c30d7e0bec1768225044e16d428f9133883618625f9ca17038d2a6e36286c10d7e2a6c5f98acaa19f117c8944c1780ae21125f9c54913d12a6e36286bf15352f865f98be117952a6e2a2854d13cd2a660d0814e93bb305c22f8c4c8dd31b6c374490794a20bfc17a816f14a21afc3608a9b0d8a2a6448389dc981b14cc8674a5583fe10da529c6c50d861b042f4850f0ab51c2e38587cf0de51e7636b879c94a31b04362856305fe0bd488a8164944704d409047518f3e1d424e7c2ff05f604b221bc6bf0d8a294421b86c114aa1b2c4e789078a8e30aa21bca230d7e1b0c52986c50d82156c21b890697bb11946064a41835e0e842d1429b853619e2483cbdd0d7e13ec18082f51482241c29e86bf0d86294c3608a550d6a140418082fb17e208dc04a888894831afc3618a530d82295428084fb0b96173c1f58a4097e30a84250862b0cf21ecc51ac7cf0f9910de219843714820c1451a4bdd8d821b0c5ee89c58b7227125eec6bf0d86294c3608a55174f17346194a4b8f6e1f4237dc6db0df5241e065890694471b0c28786c10a52288c2f3852b0d7e13ec27983e50906292c5d0cc391822117c60f4b4996c20fe45fe4a238d7e1b0c52986c114aa0bec17a81f9144617445d38b4903c207645f8459997ba2e8458245978b32142c2cb513184f6075288cc5c3223144be2e2827f03b944b65ee8c3b02ea2f1a895cc0906d23122894c2591735449e36286c10a4e156a600cc01185d449688e803ea24709fc05551218a360c8a88fc0e101592e860ab8ba098031b1435f8c010b22149c6154c018d8a1b04285851d0a36156c5e3801318014476282830105fe015a88dc0cb0159446636086bf0cba11fc030511788be0efa88ac6c50d8214b42ad48e9837204d2470c8e1052e0a4c47448e191c20a7c48b511385da13cc07a510f887e443a87dc4eb21f60f6a888c4eb0d361f643bf510f874a0c5c197413383660454099510d820a0a9c1648302a20b4414242510b806600c442d51098b6e144286fc6c521bd16ce36285b290f3218401788788e871d0c171510780e22202310c3a50c421422882c3c90796170c244510386760d82310c32d0719187630e850d0c4144062e081daa1ff09640e5478b8db61e2a3dac6d50f6943f608284b3019143ee3c090f98f9e1dba3c3c6d90f0e13aa3ecc7db0fb143de19d8484a1d33e6c2308f8e8e731f3c39c50e3889618d2870c0a50eca1c063d48700a1bf0ec42d950d78a521582869c27304263ebe2e281dc9f5314a42af4c4b837230fe1558164975b2eb45d78302987b041c049850106052fb62de851097cf14dc28841f1855607c25ebc5291767148c2884bb1855606e4181408d820e0232077c10301dd2ce62948510966f2cdc59c8302972b2ec45d9830297173ebc2898fa897131e543904b558666434c09e4b4f8a5e14742884093820e024a5a5c103059a03ba5a0c337166b0cd43b24b2d8e0a2c9e3be87c69617146c2884b018a721442562c5330a212936299896a943f14e41a4496b8a321442481c53712051cf63ed873c920709f40a747c38a5e14423dfc51b1f3d1a7e35b869e8f1b1af42d0877785c61e743cf87468eb31d9438fc7a90f851bae2e085108da31f6c3bb46cf8f7e1e32366d0d3066d1b2e17f82f502dd0eee368872480c3018400983bb0a362ff21ddc0130776018429786c10d7e171432f827d049e1974228810f0d8a0bfc17685910b260d8c0b88199070a0e245fc8bd30d8f0ce4869813e87770184297810f0d8a1b0c36086bf05ea0bb436385bd0a32197432f86cd0b26186430d8451049e0a0c1f681fb03220eec5cd800b16451b1e030852f0d8a1afc36385910a361b22363c2ed00c2)) (q (ReplayFast.packedGroup 6 0x148c28f819b17062a5c471c69318691dbe61c813909f613cc24482f505da0a24282838b0ede451c41546d58d262e0a09cc51d0a362f3c28586c50d8204e436a855b0aba0d2c0a8813b0e461df43ae833708ca2e0236ac4fb09e6122409c856505ea0bb414486c50d821b5409f87230efa1d7450a846513f20cdc53a8a790b1a0d2c2a28c008dab097450a41398a36147409c403980722f6a2a4c2ff05f60bd4176851d0a362e540098bd280730bd417682890a161b1436082ff00721b5406485488dab13ec279848918362dec60a825d02ea2d145dd8c171055152601c84fb09e6122417a82ed051214142a486d50ede238c0ba8b45105623ac1c548e38d8a1b0461d8b0513a629d42a38a7890571b0435f8a6514d618ec534476f84ba2e0236ac549007231240ba8bcd0a46305c89589d88a930bd417f816a827330240098bcc80730bfc17a850b0d8a1b0457b81710d7e165c01c80c982ca157201cc4fb05ea0c0406484f309120bb414486c50d82141417f816b06c200e436a813910561dbc31d88e314fa29842a48c128edf1b144888a7514be15243b748e38d822dc431d8a6090572c3c0ad8c428dab141427d836109e6122436086d513a627544e88b710c76306a36ac50509f60d8417a8301019213cc244882b0daa2e1412e8c1a90572dd44ed89bf11c500e628284fb06c20bd418080c909e6122417682890d7e20ac4838a830072260436a4b838d7e166450d863f13fd2a5e3608c49152e2e0a57dcafb02b62f1a60bc50509e61474291838a979f2eec0098bf8968f0d340ad8b4696e30cc436a846516e12e1619886d504ba2dc25c1c9f90c7627f25bac9d10c82276a36ac6d517052dc6587834d18852d1e366813c968b15b42b5801a960b2e142328c48952f2e1412e8c48952b00c4019895693b32c3c28586c50d82141427d855d06c2310c1a689070d8a1b0454a856713b2151c54b4af78a1614142798af70a360e3257bc6c50d7e0bfc17685970b2214740cc4af581fa016c11a808a8bb7176c2884add85622a4256bc50309ee0ab406547978ae60ccc4e18796955b13443594a1193ea2ab45084ac7842a07741668076956b0ad43464a9b8756129428445a18d7a1682549c5e5095a1a2a548c105019529462e083ce945b0a8433b4a03887e13541d2850893d3149c2cd46e589d61b9406f40c381fa0a7401080c293cb078c0f38e3e8123110c04849c1985e05d45e1482b8a0a13ec17f82f502d60d8441547158316053a14dc715053522be28f88ae8f9b145c5cf45998b3230cc5cf86c10d7e0bec17a87cc915f16fc50147cd968a07e40f38a2c8e1b11f420e46e78f121b9a027c1af0742013a2ccc6bf0d82166454986c10d7e0c0428082ff05f6025457688af003e04d44e045998a0a1404013832e886712848a2870d0cf1009e21986bf0a0a13ec18082ff05ea032c2cc89070f9a015c01348ad882601e23e6c6c50d821f3448345998d861b0417d82f50b3222b24ebc50b064110ce17f82f50866059249fc4a1054219e4060870d8faa1e2438649198b6a1442219c43305ea13ec18080cb0d861b0417f82fb14a205bc2a889190a4614442dd88ac92330bfc17d82ed123216ec13d8511015607740a7851f0a3608b407081a092331b0c36082fb05ea22b60f7830b0bdd10ce36186c105ea0bb421988ad05120a1c2dd85e713ae1ddc6158a9b0616241a456c50509f601842db88ad11d6144429a852906c123ae2918bc2915b294448384fb05ea0c0406486c50d821afc2b18a9b156a2c14456911d101d16662dd86c30d820c2c2f3443389f60bd418080c90d7e10cc475859913d21434287814f13ca2a445c088cd930224fc48c809f11992a46180911300760c1c18f49819522260404d8a7a93cb13ec17a83010192006c36286c10d7e241c1a3855b15062ad42a289e50da92a0e00d86c10d7e250c49f89190c7e151462149e9886623ac2cc84fb05ea0c0406486bf0a0a27a4296853906c2241c5418a9b17062ad46218c1308ca24fa541c43313d214b436549e988661b0c360814d13ae179a4f2cac7013a2a0a4ebc30b14a123ae36086bf0b6e14dc32f443389f613cc47589e513ae1224564843293af13ec17a830101921b0435f850505fe16dc32f85350a520d840b589d693cb23ac27d82f50602032436086bf0a0a0bfc2dd81650b32197c29a852906c2275e02b882a8b3313ec27989c5090d10ce17a82ff02ca006c36086bf1506275c2a384330b320cf489f48eb85ea006c36086bf05fe2b5c0b289e911d62a0c56e89d691d70bd417f816509f60c04064801b0d821afc4758ac713ca2b762a384330b320c2c8a148eb85ea0bfc0b286c10d7e0bec176809d128623ac31f8be5161e055c5d649e985ea0bfc0b286c10d7e2bdc5b98b8d16e2055c4f489e50c7e275a56bc6c10d7e16dc3304acb8b7227aa564cac91596096c12e8bce95972f9412b8bf485371b0435f829a8e2b1b0435f84fb09e6122424285290b86197a36dc6db0e292b265b98b8d04b22dd2415c6c50d82241c2b18a9b10552ad65c18b05016a2d1a3bbc6c50d8214b42ae45a38eee168a548c09d0132265a528c2ff05ea29440b74a2b84ba04f24dfc09d1719250612e89fe90571afc17f82f5160a05ac013c8ad101e009c41548ad804600944754845978630d40ff8bea8037) (ReplayFast.packedGroup 6 0x2924523863d0be62e6a538c50d0a1628ba533c36300892956180850509e60bfc1c58b0e93a31b0435f8aa5154e18ec54f47a98d821afc4e8890714e618ec53847918f521e424fdc6930c9127be232833893a31b0435f89d114dd07f65f581fd16c127564ea8a55180d27564f789d48e1b0c0428282ff13f5107e285845108be0d2458f403997b600e4386841f0d7e143428586c10cbe09fc030851f0a422ee451bc00715c91b4e0ab813c883f0bfc176870d0a4214640cd851f0d7e143428586c10072197c32e86c30a0a140427982f50506120423f838b164a2854369841f0c391c36582870c8beb28dc2fa8aa294871b143618abf0bea290a52acbfb07ee2d624f7c3f307f22d724dfc21900fd1e3e18084f305fe0bec176804501e6086453347678bea2e6a386c6bf0a1a142c36080390cba197c592870d0ece295417f82ed03360bec17a8227050602a4022831b138217dc61a47678a161afc28686c10cbe1974228870d152e093c362878f04fe01845e58bb9137e2eec23d8bbf07e60f043b387950e4204f40a8855d15f526fe1b486c7137e0ce4896875d0efa1c8c09e815917211e3e17f82ed03361b1428284f305f60bd4113828309020e2c50a8941086e28e43c789ef160e306254bc24f05f60bb45e48c4700c2446413f8c23044e2fbc0ff8b9b07da0fdc50c8b648e1b1c3452ac6bf0a1a142c360865f04fe27660308bc28e1b146c35f850d0a161b0432e84510cbe093c17a82ed050611fc3864941952e2d445f0820117691c365f58bfd186a21148798c1e80732f6c38689d90a4600e410c894093ab309c1fa8b6892832ff43b7c01116c100e64ec85210a462504386876f007214340ee824f14aa2aa458a89d5143230e46178b4908a22ff461a8b61183e1a4c1fc8b189693142c18084fb05ea0d2401d911a963319243ac83c0962b0c0428084fb09e60bd420e842508fa038488d4aa985fe0bec533c135023529564ec85210a4625043b780390a161afc282850109e60bfc1768b311652067c5978393163a1a4c1a4847d164610741f985f7168a2a9a4ecc70d12821dbc01c82ff05da066c2a48b250a3e142c1c089d9069128be534834693f7038402b803c93ab143423e83ce8e1b25043b780390602141417f82fb05da1c34291851f0336089c4ea8b4913b70bb417d822716522c545978b190d2629524eac51f0a46142c28084f31662276c62783810bee0d2450a847d08411c3617a82ed050a25043b786bf05f627ec2908c390e1a04641148aa916522cbc58c8a670d2609644ff470d80721dbc4a082f505da0a144fd8c390a4214042798a2f16ae275417f82ed033e1c345974b5780721dbc4a082f505da0a144fd8c39145e148428084f314ce27564ea841d143228465088c3494cf14142798393163209645334a2f8a4214042798b29145e275420e8a1981c201fa4fdc0390ede250417a82ed050a0bfc0cd8c390d861b0435f8beb1786270412c89ff13fa27ec31d89f908fa307c8788a188e1b140427986930bee1c345c14a6b81c202ca4eac47d13a928be623850109e610945174a67968a1b1435f8a670ad229aa5a4c381161f015c020494192822c162918b048e4b1c94324873f0f912c165fe800715d925064a0851f0a91250617f82ed0ede066c17a828918721afc6178b81138230d4349894095ef14340ee4aa184b243ca54bcbe103fe080c5ab4a13a1aa2c5201ccbdb007230424f9cc1917f21afc28084f3142a2d6c21283f914251e3e282850109e60bec176838b142a109411685f6807300e43b7850509e60bfc176878f0a42147c0cd838b164a285454b8c3914162a8428f852113e6300a505c6c10d7e282c504863d0c761b1a550c36921a22ee254bc521138127ce0098bc893b731240ba8bcc8f1f00e43b7850d164a276c2918c1713e630d454b811915420774127813f0e3a1f043c78c39185e451c2bac6930ae92a8617a82ed050a2aa4508912b15422fd2554c0e109f60bd454880aa9543302428084f3084a2db41fc8201146d2a5e60b85230d7e30e46178693228e282a2fbc6c30d7e17da4f9c5230d7e14042798171142a10944f98c35185e2d143498b49154d28be6018b6517de0fe412c8201145d28466178b6117d61a4c89c49f389e6140421286c50d7e31246278c0922562db41fc8aa70ad22a824edc03913b62c922fbca110bee17d42f989f28bef1afc3618a11086e17dc5094a1581c201124edc76f05fe0bb40cd8c39142a276a541c00f16d129f60a8855c93b7143428586c50d821afc61a8c2f0d2628cc4ed8a1b08be04e460f855b14d30c2c1e649db93b2276c1b187570aea29863e0878e94670bec1768227108a10da50ac76f1381276e22889d906c60ce24ecc0450152271a4eac50d0a0213cc1e780b301c210924e8cabb0c7a2af24e3c50d060213ec17d82f505da077411680e1019602aa4dfc50b0d8a1b042ad855d069605445aa49818d8210dc518863b1465241e320863f0b3120ae28682fb05da077405980e104591dbe28e851b0a911b5618583ca8a931b245e14139938e30aa01cc4fb09e60bfc17a82ed0512122401c813917ca2f545b984650a922f7c3b785230a3e066c36a8be28edf2f7c5ea86c10d7e14142798bd307160da44158aab0c7a2aa209ccc39027213ec279848905ea0bb414482ff0ede))) (q (q (ReplayFast.packedGroup 6 0x72c39787350f821df43d287690bf617541de478f823214e450e46cb8316053c17a82ed0f520a1a2fac6c9146d17ce06585f518710c060068b3082331b2406585f30ece141442284f307160c0408c45f58a6e1e3a2f9c505108a13cc1c580390a020bec1768bc917962eec5e683690a6e1e3c11385f3083a170c28845f38be61b0c35f85f48197211428284f305ea0bb431c80cb105614e42a4898106e20a1c0a7814d03160e4c1a283590d9526064158539019600e4509482b89e61414422838b0d922f0c0a18767801a2c923aec3390dab1924593875c86e314e4422850509e6291c3d4839282870c04282811985fe062c58740cb8c721b2442285050a0213ec279841d0196050c1b8853902310dc64ec80cb0286152436a850109e6107442285051056053c0c583930ece1afc5538371164920ae28084f3083a18e4422850505ea0bb412782870f520e4c1a4845110561d9e349876690571afc553837116322c8a3d4c03905f60bb40c5882b15451b560a180cb0a0213cc20e86390d92211428284fb02330e2c24186d513b204623b3c00d165d1c360c58a148233141442284f3071618e417a82ed13a21ea408c8b4506d20a1c58f8c1903161a4c4f946d589f613cc31c84830a0210744c08bbb06d227420a1c0cb0a0213cc20e86390d9221145e48c2317de311c36a81430ece1c340a7818b001a2ca2386c84517de141427982fb05ea0bb41278287138e07ec1148b9b08a2287c1c9818b0e19271e127884517de00e428284f315460e4c1a4845101522e6c03f89da8ecf308c31c86c30d7e13ec2798483182a1ea422f824f15721d9c55e40cb938e14e40a180cb0a91050e27d84f30c7214e4241852d0a02107442286c50d82308c36a8c3b182a1ea422f8143156e2aec2a389e0938f00e42888a9f0a92032c28084f3083a18e442280390a0a2a940a7818b0726271c4ea8219228204824e3c639164a0dc44e34aa5908a00e428284fb09e609ec0e98487143e0e4c551c18b0245032e28084f3083a18e442280390602141427d838b09062a8c4ea8219024601fc0c580cb22252a8e27d84f30c72120c35f89d10f520da413d8c19157e1a4c55e4a9f908a30ba54cc18b0a22074c09140cb860213ec17a827b019602c2513c7cd186517562ea85cf144d2a5e2288a63849e2e6a51dc463077d287601c85109427171c28848458072303435f86c50a66164c0c88a13001621123c7c6c10d7e17143c745f988c60f022f9c6c30d7e17cc50e84368be717cc2fc8a3a94ab0c241e5441f8a1611f420f4039960a00e2523c47d069128be23d865c807300e45e147ab8f2a1eaa3e2c7950f8928460058bc293b7311c5f7820116c917d62fa8aa68dab1b54623498193022f2a4eccbfd186a0fcc60f4845801a2ee201cc00b0071046642281191805273e13d81dc938f1b0435f84fb09e62a9c55289d10c7a121c13d8a6293032ee41f98bbe91d70bfc17a8164908b0dbc1b88bf88f1f09f432f46d598060fcc611411986d6305201ccb250d7e143428586c10232197436a85230a3a00e40c5878f08f629523c7c6d50d7e143428586c10232197c01c865d09e60a0427d84850316052c28582ff05ea439c0b7411982320bd4176850b00721b54592818b029e0a1c29082fb0f1e20ae38682288f1f1b54592803903162aa208ccb250daa148c28e80390a16141427982ff05ea062c0a5814f04f61e3c1c58119067644540b741198a0a1b5428e84f30a4600e40c5850b029e09ec3c7838b0232107e2868a2e82331b5401c850d0a1613ec279841f090e09ec0a7811903b9107e36a85210a461404279841d0a3a1afc282882b16622c745948393165e2c8c20f869307e62af2415c6d509e600e4285830105da062c0a7827b15520864079911d00791b5601c850d0a161b0435f86d50cbe0a044ec46d58a92147c28d850d09f613cc17d82ed0daa089c4ed882b11d60f2c1e78309063a21141c08a190911211617682fb044e2112475c51f05da0bec113851b082621165088c389057147c28584fb09e620ac1c08349090e23ac4228bcb150603848924845953e1a4c61c482b8a3e0bb417d82270a3620ac4228c4717962a5c50c80e106364492422c8eb09f613cc241851f05da0bec113851b18721a4c42248eb8a3e28ca422cbc917de308c60a81ff148d20ae17a82ed050e13ec27984831872147c17682fb044e2afc42289808dab1b544758c388dab20ac27d84f3007215244e3848915ca147c286850b05f60bb45978381068a1b5418084f305da436c079912491d72a8c41584fb09e600e42a489c709122b943498b250a3e143428582fb05da0e041a286d5086e23ac86d89ce938f146c28582ff05da09ec4e38a988dab08b420986d4938f147c13d89c695cb147c28d850b09f613cc17f82ed090e09ec0a789c7034120ae4158c390a9214341e784131546147c17d82ed045a30d434984371786273e1018b60905700e42a4882b143e0e04592482b987200e42a4851b0a3e20ac4e78c349057142c17f82ed04f6053c41581a0939f2a8c55f86930d7e273c4dd8bc3173e049c5764abf957e2f745be4abf88c6117c5bd4aa38a922a7e28d8c2e93b7276c5984a9785da0bec1138941187210dc3498a8294e7096c524c69308c629ea4c0c6c1086e260431e8a48948f10dc36186c108be) (ReplayFast.packedGroup 6 0x2df623f89da96f708040e54b6981e601125aec2ab03620c0a5a8c51b063d2d3e2db85e50cc92d0620e8078965f01dc221841c93031ed4315467d83860ed42d943bd874e0c7a117c22f0a2a0ef433e89810a812c9e598875e8cfb0ef428a822f02e205d40bb8b5d1a92056c7a5867d13030da47bb467d8aca0cc45aa8dc71eee00441278e9713022c9c597454387ca0f32117c5430a4608bc28a83bd0a2619f42a08363063e2e7c5a8467d8a86148c1178515077a17c40b88177023e048c11d85130b862d046e38b9f173a3e845a7831f06460cb4195878b0816142433e85e6969f2e745cf837916e9150e1178515077a3d2c0ba85428a97095c2f94543973e2d0428985c316a22da46a4875f02b62cc22a0c5430a82152c2b9813b07761e62552cca504ae330a3dfc45113b50ef655283bd0b862d3c3df454f800e153a5bac5c3079a0f2c1ff8a4286ef0ddc3314b738cca197c16a87a496e3199c32e82a90d1d2d2611f8632877b1efc1de85151f2a14bc28e83bd16912c7609e85d58baa07223dfc5150f7e2bd458e4b418a260f947d0422f8a2a2d02115c22f05ce08aa5b4c3cd061a11441a583368f7f14545a087bf1f3e2d962e187c296a3170c196832b1f422e741f28a4307992d2688485131f2d2d061de8f90948711a42388508946f199434782e50d6527861f283ca93b7170c1e746cf96820f022a7c0011b810ef628a8a43077a2d245b289d90aca0cc47bb8eff06d2003419985431b8e1d7c0b883bb1a9200440ad8e97027a093c59343bd8a2a0ef40ad8d48877b2da45b28b510a46290c28a8513146e3e8428789d91dfe148c1dc85f1077a0ccc1b1836f06460c7c6e3832b065a27844ed43bd8eae1d543ad875f22761b3c87583bb077a04ec1e88171024607ec2fd85fd0c4a15a42a785e696d32d442918a430a2a17c41f683f706460c841b183a5065a2d94199875b142e144c2a18b9f173a3a5c7d0817102ee047c0918dc7047607ec10c83870c6a3dac28481c70cfa0fa40ef85ee96cb14545aec34d1a912d6e19c8b35966a0efa521ca4316a12d662898dcc8a9f19a42a749db884213644ed804493e711844f94b57966a0ce25a8cb1d0a2a2ca25a4c3f31eed150e19987970ebe150c598c3bb0275198e195831e8cc3198c2878660965f3bfc12b8f6a9653001465c4b27942a29ac0708479007a2c8e1d4838a963f05dc09d4b1d8a2a3d2a58ac3e706c20c32587c1ff0be51c4e38982e2960f0d8c0668044960b114419c4afba1da1eda57ac0131eed2b962e2852f16152afe070803c957708ec1144ab98a3a2ade297910884f309b413c8302956b12d415a8a90955b14bc28e85d695530b4c07b4aa7808e00a2521ca43154b14547cf4a9f87e60fdc7484a93874e07042d94a438a5e147428a8a36948307ec0914a378a2614442db8fa0945f0ce4516c3ed06c60c8a509c461063e0c841b183ed13e70ce459a87b693c3038450a89db807e060c02b49d988c22d043db49d5832e047a4e8c3d703ca2e5a4e3c4610f6e095c3b28b9b184207ec09f8171024526062e2821903b924fe12b874090f31e1c3ef48458b8a09fc0ed482b8f523d2a3e7c5131fcd1f0623082570672072c39b875e8f6f11841e047a98a2a3f8a3cfc59f0f2b1e74275443381fa10ca3c4c6b917e11e1607e893e8f07442c43c477d886a2bd200dca4300351d4e35c8a2c8e9b09045d8462b8d7618aa314c6bb0c51030607e80c08d371adc34d469d8d6e1a72313c6bb0c4d19ce35c867280a70404029408b81fe022a043c0ff010d022607f80888ceb1ae433a46798d7219e2338c6b90ce119de35c86768b3f1af42cf472b8e9a1caa387c74d0e1d1cfe3c487528e271e2438947378e7e1cda383c73f0e0d1bbe39f86ee8dc31cfc37047058efa1c12376c77d0dd91b7e3be86de8e4f1e7c39347798f6e1de23b8c7b70ee11d863e787608e071e5438144eb8f0a13aa3c0c78309d51dfe3c084ea8e931dfc27542e38e920b8a3a3c74705c5036e07d80da81bb03ec06e40518202014206fc0fb01bd1e9635f8aac8f1f1b04549478b8d86438a3b7c6c1156902460838090809f040402747698d7a29023b3c039226507c612081f080af042402b40c7820a031a062c105018903de08180f681e7040c07945b18d8a16c22d7c6c50b5d16b636285ac8b571b142d54095820e0252047c107011d1d2e29590e68d1f1b0434746378d8618da359c6bf0d6518d636186348c671b0c31946318d8618c2078c10301e103d608180f48d631afc35846af8d7e1aba356c6bf0d591aae35f86aa8d1b1b04346468b8d821a2a344c6c10d111d1615890fc8e331474606412982520b8c3a287b70e311d060e585d502791cce17184eb0f161d2a365c51521191b263a082e28beb0b8c3a6874a8be7072c09f85d597121cca2a4c0e1007d0e5628d838906450e3e1f9837188be0c0619c8b350781068e1ca84f1071d06760ce82e90345032e0658bfc8287062c02240cb8ece032c01c85491546088c3b74119869202a402240cb8d821afc08c85390286032c2e18a2e8197050c2f981190a72032c36482f505da2f341b88287029e062c18041438ece17540a185488bab1404279841d0be6046429c884500721b0428282fb072617d40c58aa3029e052c0fd824f0d961e3c2db81f117d630d44ec8c1f1866)) (q (ReplayFast.packedGroup 6 0x97470841f785160b9414641f583ee0bbc0fa431587e60c522d5c5b10b5606dc38cc16102951b3600b814b023e048c0b0823b06051b160fe89948d87026c48b46c18a62144235fc9fd13fe18ec4fc461987020d22307c4cb058e44422e6c2c70d39166626582c70e65164652a83208aa3230c03388528a9b22dc034884c8a0b07ec1f689d089f716f45f344f388fe02b21e2c8b112a202744a74333806200bc39242ff8a6e0a040a642fb82e217ca17ac71f184204f42a686468273097409f4017802e04e2176c53707890a6e20d822683fb29e404c893c819709642f940c988ca09743634061843201da01cc7b50f0100a63498b18804f11f41a3401b92ee257c036885c802f1d2c6088029002e009c1c48b2500362f6c38c8a108037009c2938029002e0d8c00d81710d8a1b0430c9126804f009c5ed801b0052009c01c80610a2214a4505834b0b22005c282874b09e60e4401d836302e213ec199875f077604fc12780c9115e453424180b315910326014801706c6009c505834b06661d5c530801b02e21c9401c80610a2214a417d81571605018603080278052141400b874b09e60e4401c80c90a5a14443e68c2f1866009c2da8c348193006c36286c10a5a15740a0874b0b9a0a6a00bc017064a00e418f40298052032435f874b228e006c0b886c50d8207f447180cb05da154450542ed83fa006c0b886c50d82158c1a587251606055c5cf41fd81962f6a064c74b0a0a13cc1c5838d0a4e4522014c0cb00361b1436082ff05ea0bb40cd85270191005e3a586c30d82304451389c5183e005c5ed80290a1e149c29485e7185e30e41e8845f03fa3112014c74b1822005c5ed8a27138a307c00d817100721b14360913f0ab644240a8834b187204ec22f86cc802f289c4e28c1f0e96304401c852d222a1ddc8848b9f0696054461c8b030b32117c307833715da077c3aa86dd0e2e00a400b810c91c715742ad815106961c922e6c0cb003600e427d82f50b9a0c7c548803b01551afe01c86c50d7e2f823b3c5270a211c9659383328c330d2c199855d0ebe0544598460f8d861b0452983050bdd173e2e381dc8b23006c01c86c50d7e0bfc176819b0332149c1c485908b9b0c1c88a45998c721d2c00d80390d821afc27d84f30a5a1ddc28881410b72120c2e689070b31173636086bf14ae2a3c31e8a8c8b33297431d8a5a8a030fcc1e042fb97462eac2ba8bae81bb1c9409f401b803614ac17d401b803600e406e84378a5a144217dc01b143907f636286c118420cd419c8337168a04ec0a88a0883a328d43bf412d93921c8a06eca07003600e4288852905ea0bb409682850d861afc6088beb17b630e406e8c35115e44dc30c8c1f03f60fb486740dd940e2fac61c825917ca30bc36186bf0be21a4c54080dd004d04b6503801b007214442948be50d861afc27d84f305fe0bec17a82ed025a048c30d8c2f18222f6c61a8c3917862704349843704062e4486d8483183e117c50d412d940e006c096876704362d840078bc2825b2f94617801b0072144429487cd18221b0c36084fb09e630d46198c390bce17a44e2869307a207342418c1f1706117c5a28b5a81bb173461a8c390d261662013cc3318721a4c01340618d821b1428788eb0ab9006e3e68a07186616ec5d391350b6a16e42db806117f61b14360850f0ab62f941ac802709f613cc241853d0d8a1b042808569180e04b45278a4501ba18ec2108c4f16da0fdc00d412d8ad21b1417f82fb0b9e1a4c5e58c190222117c09689b881bb15a416286c50d8214142798a4f147229141c884bd092618ec016867118361f2c2308711171a0374070896880c300e45fc86c10d8a143c2ad8a0703fa01840e888af0d7e13ec279835909062e8450d41d180c207f436086c50a1e156c1ac8a330d7e13ec27985bb0b8e120c50d81d113ba30920e8c6c30d7e28842cc85d113da30e40e88b8283fb07f4030c6c10d8a143c2ae8bc305fe0bd40308165078b0a040a741fd98722fec0fe85c111c507f6503803903fa44d430783210d821b1428783070ab507f650381fd1282106c1e28c389283281c36086c50a1e156c01c83070641173e5e68c4f03fe2fd21e2c8e317f507f65fd8a07078a22bc2da85cf03fa2f0a2fbc33b0905173e36186c113ea27dc61c8c1f18662fac31d8c00878b1b1436186c10a0213cc4a089f513ee2a0c34985f708420f144e285cf147d2a0e5418bca947f28fc2b489f08c1f183c5fe84130b91301e61386931851300e13d814e980318f48784bfd8a0213cc17d82ed0452171c2104bfb97ca30ba5d3c03917f11b3e22f86ce8b9f173c6264a078e96281c6084a0b8d8a1b0417f82f502ca158a504c34b0ac5281e5f28c2f0e9614145f284f30716032c01c86c30d822ff41b48bfb1412281c5ed8a0b187214a48848ba697f72f94065803917b627045fcd141023d2fc6294910897df09643a04be580721b1435f8be38a4e164a5f0c5270b212f7e295834497bb08fc31a4bd589ee13bc224844322092f4e2518488979f00ec5e4419d833a067c0d9812097930b5c07a4bc7848e02525dfc5c308fe0f325ddc045177300fc5dac1b500ad2ec60028cf6972f00140078c90948305c4520454186d21502587c257161d2e465b08b5f06051b86370875e971301dc2218094970b19d45c0ca350e85) (ReplayFast.packedGroup 6 0x18a2028c4fd05e618e434681090206041428382fd119a18f431d883300a204a40d784ea8253041448884fd05e618e43468a7909420a84081897909960b1c35b80f90a0e0bf409485f50fc21a7c2f8839109d716cc53a439181f2041c44681091066140c17c83a10e6610ec31a8a768253040c4bc84cb058e041c446810910661adc28182f901f208c411b8233146229dc512808314ea0e8431a913f0be2182c536869f14de10ac43c40838a0e0bf42d9405189fa0bcc31c868d02060414466863d0c76244453c84a1054225e426582c7020e223408488330d6e13d407c850705fa15942d78a750ad206bc1d085670d7e29945e2812907160e440168a5709d61d2439986d70e22014404180de94af10bc21c8a6f062e295a5e2c107111a0424419810312f203e417e82eb0336067c0169155146204544d18019046a081e02886d70e8d04a627e82f30c721a3431e863b0a0e0bf42b285af14ea042441981af0d26040c4bc8105122229e415082c7020e223435b80f905d62f140d0810f0252268c08a8a3100ce08c4364873b040d04a60d78019046a04a25e2c5650a0e0bf42d78a751f2a062c29f8bff00262f128aac06704621c4c06f463d82060414320863d0d8918ee08181050c761b0e361897ea2a717040ee4b0f82ea2c3a8a8c23904591b5612d846513de1a4c36a514f982e0c0a8a6c2d90b16068429086b2a29306c40b7514784ca076a050c701014145160c5811e8ae705dc2b9514380ea136407951418a720d1289fc2450bc618da89cc1bb00ad44de1f383e9060544d61ac8346a26714cc0c8814ea24344843bb8b50a25b088c5c1512b86420e941915127855607ba892c2b303620592870c5f908c6438288ec34707460d2288dc5290b6e19ec33251198af244561d385b0a22709ec540511189be1aba523ca4708fa143c1e7510d831e0604146510b8a1e44162f382450bd943f60ed823903b9281e1d185c3115e170c4ed8a07079943ce2988348842f09cc10b81dc8eb30efc3ac8646a1e325a42678346a1cf093c87750e382e215d286fc3f700510a6e17c810305d6041c03b829b00f1436e1fb8b9aa1ab0fb403c50d18206041c11180769f2f0424081803e9f2b04240818dcd870200fa456c103020e22b2384c109020600f2060c0c101b61c443844cf78dea452a627c2a10ce931360e68076989316ec0ec4c478cae1ac2622c1cd03dd310e11e8120987b090411c81209877143c15582af0ac130e61468265045130d60c58193050530ce0708a6b185f02ac615c4a9152105b60ec82a303b905a60b482f102d91dce0d783a10b41109e11b843b01121dcc0284423884e13bc2114c29887e1072613c02f0586037a612c39d092e1e02099c23b0265308e11b8626983f002c0008cc49837171c60f81dd16972d2c16680f5081e306a60fc5c705a62a3c07a8c1b89a60f3a60cc50f0a16048c09081d903ba0b2c0d9824103da0a3260bc445087a0c8260ac2d509ae1854359478f855e1e3a609c3810689165619185950b2e14bc4ce43bd87620ef42d84c11a1be0ef42d94c0d836e28841d88a1c93ab14744ea4c098a422fb2603c531070a0d12600c21f02452ff6267839297f710fc2104bf985b6137c07a4bf5894e1a325f5c3a900ad27fe28e89fe97cb1a342f64be18a3216aa5e6c4b117992f7e26886590d5d2f6e29c82d9059e053a529c53905a2294a333c6610cce16dc3474bcd92be1a34154814c9797136c5e1c2d50d5d2ebe16786ae975714e41a28a1f063e0c8c3bbc4cd0eed2e9e26c8bc896b7117c5ad4ba383a219d25d0c53302952e7e29c8a8102960b2c0d9828c896712cc5484b8d895e2a425c2c43d08490ec61d885b0970714740cb812296eb106c03e4b6d88be0f025b0c24700ed2d7629181229537062c299851d15361c525a2c3f313e52cc60a782a502952c9e1e58bd3079d2c960bf81c1023d1eae299851d0b351dde21f87768f271eac3c9426b82c609ac0a64b0386ae0cb41814aed8a722b26291814f1537047c0a582c904762972549c14f14ba052a547c2d300ea2a3626c80f695070b4c26e81a3072203dc29183a500ea0c82505c533031a14745418a0b059a03dc0a58123023e083c52e4a0b8a66282a541c4dd09be166a540c539029929760dc82a50519296e23286488ddf0efc377876a94ab047c08d850b14a70b240a740618206041c0304a4f8212040c522c18b0079234628f88d094870a140554a3f8b8e0f2a51cc55d0abe0abc519c4b10d15289e51083a70b620e2c0d181c309ba00f2510c3a70b0206dc2d84a1d8a460c7a50dc50b0ac21574508c3ad0b61282e0c6814e941313640784a07887a280e26a830293ff164c2cd8a93023d27f62e281da93ef0b3426980a901e527d60dd816e93db17140ec49dd80ae06d40a549c5888218d2274c4e509ce13a431e82bd1709270620a85bf079526e61248636933b135c16a86150d5d25a61ac8bde92bf0acc2ac868c92a3113c1258094929f113c221861c9283113c0494907a2121a3a468c41b064521ae435899d00b62342475c5dd055e1444297868c91c711ec1a348b18b7a25aa457c4a509560f3200bc01716b9213600b8b748f9b005c5214279802e09e23bbc01715351d3600b8a028e97005c3a64621802e4432284c0170c410c0e00b8508851b005c181428b84b2)))) (q (q (q (ReplayFast.packedGroup 6 0x1af435b86b915a629d446681fd0c9616bc2bb8906822b013427082dd022a041c446810512220424419810312f2006c28182f901f20b8c3a186f9146a0adc4d180190efa29b412f8636856f013427082dd022a0424419801b01060adc1d08a7489c3040c4bc8105058e0afc46681f114610b76082804d1222040c4bc82f309fa0a641508a250bfe07f215bc107111a0414488810312f2140c07c82e30e861be451a89b904be29b424d843500b61ccc069808684bf172c2ef81fd094219d208ac109106606bc0418a74809b006c084810301f204141c8804d01320a5440b811509c2139c2728435085e10ec4c5898d132606b410388cd056e0b7412f85f485bb140c08182350466252c4ae85e313710ade28182f902061f843eb869b0be218cc2e585df0ba1081e28182f90c0618d20d6c103020a0adc15e896703e2233208ac103009a02640848817052a0e4400d82f901f204141798115129600640d6823505ba233410389910d7a0e8427182b712ce07c44c9857d0fb6014c02c86e312ba1ed44f3862a8afb040c08282f305fa00840b783c489c708d40d6801905c61854373866c840f0424081881701f2141c17e85af0afa15fc4c3804312ae0e6c54a82b9159a081a16ec391046a04240818099102e06b400c829501f2141c17e86b7057a18542fa82e3016a1f84373805309c60e8434e89910aca16ba08ac103009a026408488170722006c07c810505e613f431f811505ba08c411b823312ce264c4ae808313220e840f888cd05c217c4305898d09861a6c3ef87870d7e17fe2f0868e85c3140c17c863483e3140c17c86050c69045602680990206006c08281f105720adc15e895712ce233408a857f13220b844ca85ff0b0a18a427a82f905d61abc11385c50cc918a6350853f188117fe27a82fd05d617fa170c4f505e613f4175868d0d1e192c17086b30c2644222ffc6b30d62066c2de85370cc915fe28382fd0afe16ba0f8c04d01320424081881703e2097e0d7862883e3013404c863f02060a5400d850301f217d43eb825f12ba07c44c989b90b96178435f85d18cea26520f8c04d0132040c07c863f052a020c4c886c90e7a17d43eb87bd05e613f40f8868f0a8f172c315425f81f2013404c863f052a452c37a839100b217fc04541f1809a0a5404c801b0206041417982fd0d7e26543a986750ba2151c2e5895d078a07c40e28167026e097a336c0b500a518fe08186bd0c53020c4c845ff809a040c04c83910212005440b404d87220be4084810301f2041417984fd05fa231440482bb009a24f434785ff0bc2177c47d892f052208cc02e8435159e185409a88da8c2b00640d68cf7011517fe27e82f3020a013449e868f0206231415d83910a0e0bf449d85b3127217fc149816f11cd17fe0828109101206bc21d82370d76172c1fdc0f904a90b862c5910884ab17d43de862a809b040c08288c505760e4414b804d127619a411b843b04aa198435c81050212202427a80f90a0e0bf417585b3127206bc1d085f50f7a18a43c685f10aca1aca12ac01b186d08162e081dd0c2a2942026c66900360134028c661186d0136334850309ea0be4175804d0d661abc319852f0b6e1992026c2970d7219a40818105118a0aec08488090722006c07c850705fa041c2f885ff0c0a180c480807b00ce08c45b586a10cca16bc29b893916a606bc12b86c90e76081200dc4f50206041417581070c72014435786b10a3209542ff86050c0601ec00d804d04ba0e441fd80991262240403882e087f7040c083807b12ce263403682e1958a2d4a026c103020e13f417986390d1a042407c81050a0e0bf44bc883314f224444468a6f14621ae425082a1085e131411882bf0b6629d40d783a10e65006e31c84f505d61abc2f886b109fa0bcc346810301f2041c22b846308ba0b8433586c30d72013404d86e9003625dc21787810ef20fea026c6b90206041c03d810901f2041445c87ff11fa243c0338231057e10bc1fd8b630ef61b4433786fb0d921d24026808885c3040c082863e84ab014427e82f30c721a34081810504aa0b8431fc09f013a18fc46542e18c7213d417586af0be21ac40848105109e0b8433686e901361ffc1d0839b122615f4485466d8cd610ec11b84fd05e618e434686c30d72117422b810901f2041428382fd0f0e1eec2d986270cda1ccc3d1809b0ffe06bc48947a38212040c40981af12f50b8627e82f30c721a34361866b09ea0bac35885650d5e17c43d182e0909f040c082897d01362452361c103020a1b0a3d1c109020a1ba404d82c30ffe23bc1d0857f12251ba6084810310260e841cd897b0afa25ca335c103020a041c427809b10b90b8616f82dd05c2117422b810301f2041428382fd08761e1c3dd87a10b66189c335859f12f6026c48942558c7213d417580510d62159435785f109fa0bcc3468109020603e428382fd020e16cc52b825512f220cc53c888d14ee29d435c82a1046e10ec0d783a10f461ba437d85f501aa034443cc04f016a021a12ac109020603e41298255072202644c98995102e21e44c84a57821203e40828107122224f449d880910aa24e4129825510f31ae411b843b035e0e842fa87a38f7a1e8c313866b0b3d219649d809913251afe04c84a113290e460818105020e219404c885482531aec11b843b0072) (ReplayFast.packedGroup 6 0x40c3fb851b0a3a162c2c488b3008622fc0198b1b01a7004c589404f820604140268039013e0274083884909ea0bac02780d30d661844309807b118622dc0368b5e81a7013c285801b05e613f43338c36809f0144082804d0072027c0848103013a1fdc04188c7074206bc35e81071092006c17984fd009e1a3c4658493052e034c4668661057a31042a288bd01aa10d421c88c1060a22ea06ac103020e0414424850301f21d2439987d9046208dc34d88b7119217c45a440d3820a013401c809f0206027427e82f30d1e232c14b849300a204243fb8083118e0e8435e801b09ea03e428382eb0d661ac405d85bd0cca1dfc29a8a350cee15141b088bc817704140818107109210bc21d88c3040e2322027c051020a013401c809f0212040c04e87f70106231c1d081af0d7a041c424801b01f2172c02788cb09260a5c33a87d50f0e10d4217843b1182230c46485e3040e22d4466823309d1013e0288105009a00e404f8109020602743fb8083118e0e840d786bd020e212407c82f309fa1a342db804f0bc2179446488c10a222f9c11b843b091e192c3c388cd057a0b8c1288bd8809f13f4179868d00a204140268039013e0424081809d0fee020c46381af0d7a041c424801b01f2141c17e82eb116a0a4411980bb119a199c15e85350a6e0b8c2fa86e70fc21a742b488b3033e00b4027836102d622f401283c4817713f4179868d0b6e192c2884051809a00e404f81050206027427a82eb097212f422d84590976230c46688bf01ae04140268039013a027c08184bb117e12f446682f309fa162402882970522232c45a88eb0d1d014601c804d013e02740818105097a233425d88bf0b1e22cc15c8565020e212425c88c3040e232411b81090fee020c46383a1035e03e43c640398212040c28382fd0072204c06a8083009a19ac028884f087603e40818105007222e424a80bb01a6233425e87870f421eec11b8109102625ec31585130ed1034e026866b00a2213c0818105007222e424a84f501f20bac06980d90d6617c409440d98a0e0bf42d981030072159405d804d0cd60144427843b020a22e424a80f901a61e1c3d0897b0f461682069c04d020600e427a82eb0972116c22c84bb12ee25cc06c85830b12045406986af0c1a1442069c6a101a504561bf8c0e81a7140c27a82f309fa10742e1866501a60f3206cc4f505d6035e35986b10c22183406b85350a21035e27a85070716104460540518176040c01c804d020a035c06c8051097212f44bb8207119902ee08180390a0e0bf435e80ba81b3040c01c804d0cd610d421c8975061225ba06bc1030212204c28382fd01ab0e8405d4051809a040c08280391172125407c87870efe1f5487c8050817716cc4bd4051809a040c082803911721254335801b0a060be402885cb0c6d0146081810511720bcc27e8c4f12fe1a3c2ef897500b60f6a01cc04d0cd6042408180f9020a0bcc27e809b097e1ffc05d88cd0d6e020c48983a100a21a3434786670b9614d401c884f0bbe178448688f7091e10d402e877f167e43e423083d880730414026809b0106244c25f81030176233435b81090ffe0e8427e82f300a21a3c2e5868d0cce14d43358237087603e4607862b08aa00e2028c0bb00360142068c2f309fa14bc33340bb820a013404d850705fa02ec2d9891281770414026809b0cd6006c28182f90206041c05d80d101aa213c0f8820711fa01ec0338b6b0d4218d206ac109020a026c3ff88ef005e0e8435e84bf0cd603e421d80d50e921c440328c2681ab0414084810305e613f4249848f08a6245c486868d0d1e192c06a858900860f9459040d1809a026c08280bb11de04243ff84bf0cd613d417984fd05d61acc35880d70be216f4427843b01b2124c48b868f0c96172c06a8c230c22184c3d8890f11fa1c440388c26817702ec02684bf013619ac27a810505e613f417e82eb01a21acc35885f10b7a035c427843b01b2124c48b868f0c96172c06a8c230c22453430987b1121e00b447e871100e2037a06cc04d0cd610ec11b8109020a026c3ff83a1035e1af405d84bf01f20bcc27e82fd0e661e1c3dd86270b961a3c33288e10a6e059a06bc2eb020a026c33582f902060bcc17e810703e2081c47e807b00ce2e42068c109020a026c3ff83a10d7a12fc33580f90aca16142c5858f121600c406a80d1109e07c410388fd121e019c21786e481a310ec06840d5820a0bcc27e8493091e245c48680d38bb61a3a068c109020a1ffc1d081af0d7a03e43c387a10b4102ee0848105009a026c3ff866b02060b7c16380d501a20b0c15f88cd11de23f42bf81f11226213c1d08015084d0136026850705fa02ec27540bd8996173205dc107009a223408a8a77087608dc12f810512220424419810312f20be407c82fd035e0e8405e8087016e02ec3ed8019026a268a05ec107111a0424419810312f2035406882c3057e109c4fc8a31003204cc4d1408781a60e840d7873305c602e405e86e70df2013c067808681a706bc06c80d701a60b8c37386f910f1045612f804d020e223408281091066040c4bc801b0a060b7408a8235046208cc4d18a31144a020c0f88a75119a0e8426589b9020e22340828911020625e407c85cb0bc6178453681fd093610d45d1425f809a040c4bc801b020a0bcc28384fd05fa)) (q (ReplayFast.packedGroup 6 0x53a0b3c44d178d057e2e381da826712bc56e40bf896a1dba05bc2632219027e24684ed0915027628e81850245022e29082230245021e2e0821d03b10166253868a80970bdc1788c448073196426886b0804b128433c401b8072006c084810301f2041408381670b96446c025802502661aec045809d12f222344198059087623342658087053a0a6405f80b70542274c5128a790bca15645368a5f0d6a3092043c025020602744bc81050072006c0b3911b00b22334163804b0266041c44682370876042441986bb0b9603e404389d303560952043c025013a03e401c810312f20424419808b020e223402581330d7608dc082801b02ce446c02c88cd058e10ec0438a750996172c29e85550aae05ac52f84a10cf20e740e8409d8116012c01281330d76006c0b3911b0b9600e429e8109020603e4082850705fa0e4404c8295046e205c02c88cd057a0274128809f02d618f435f8c4f0f961f5c2d887d90bea15940d4869d12ae131c5108986813f00e401280f9003614f4025813301160a541c882370212040c04c8817020a059c88d8059119a0af404e82510d76154c2aa8983078a008c0d58b0d0e8e0974393815e813b1aec0d783a10b45022e025802502661aec00d81672236172c01c8109020603e408281071222202442a88c5087608dc02c88cd0996022c14982970522239c49e88fb0ab21794492892f13023092045c09d0206041401288c50072006c0b3911b00b2233426589110576012c099810710aa08dc21d810910121aec2e5853d01f2027c0d581af0116239c128816b0aae19cc4928a35073a12743bf409f8d760fea04ec103020a00e400d81672236009402c88cd1222231415d804b0266041c42a823708761aec2e580f904a618f412a808b820a042440489110072006c0d581af11ce1554128405989ea0bac04540258036059c88d803909ea040c08282eb004a016432088cd01171ac4357805d8b6a02ba02cc01b02ce446c61b40258096006c0b385cb007214f408481050cd6213c21d8237004a1ffc02c805d121218ac3d987b9146a1e743b489130aa61b0c249867080bb040c08288b9097e04243ff866b046e10ec35d80f9073a12443c387bb0c5501660818105004a22e425f81090ffe00e4335804b109e10ec35d801b0a7a03e4232845700b224241ce877f0ec20d3a02cc03908ae040c0828025117212fc08487ff0cd6012c427843b0d76059c2e5801b0a7a03e402c87b30f7628d43c383a11226154c2ab86c311c219e202cc0390cd6012c42782370876151c0b34025807219ac025884f046e10ec35d801b0a7a042408180f90136125440980590d860094232845d00ba25c42a9897b07421e543b4405d873a008c3bf876106a1009608181091026006c0b3911b0b9600e429e81050c561ee43ce876912f6154c2aa8971078a00945864059807219ac025884f046e10ec00d81670b9614f43c4404b8036059c88d8039020604140d6809d0cd6017404d81f1119a012c31d8059056e25d202cc1030bc6256402c8b4c8097040c08280390036446c04e805d013607c446684bd0d6e042440984950cd6172c07c85df0bc225d44ac843500b608cc025405d80720274335801b2236172c29e8109020603e408287ff117207c425f88cd0d6e027c2ef85e1121a23dc247843504660174025cb4d08c60f643ba90f915e61bec3bf804b0115027e081810511720b1c25f850305f21b0c31d849303fa19c204ec01b2236172c01c853d0a060be40818105013a027c0f888cd0c8212f415e81e911960a5c33981fd8f961f6434d85f10c6907a60818107020a21242ef85e1118222d402e8b4c835b140c17c8635007207f410382510d7a0e4400d81672236172c084810301f2041412f8099052a205c0d681af03e2233415f863d04b6177c2f0898b12ba016c11981e8857f040c08280390036446c04c81f1119a06b414a85f10722172c29e80f9057e05ac35f86790f961f5c3ec85f50d3608c426189670c16263215fc1030bbe262c15bc05b1699097e0b3803903fa081c12886bd0036446c0848105101206bc61b8103020a00e400d911b03e2233446282bb0722172c07c82530c7a096c2ef85e1125e23ec119805d03d31d0c39c81e8840f006c103816684a3040c082893901322642103c25105c107f608181050072006c0b3911b03e2233417085b503fa0944057851114ea14ac296820684a3141c17e85b5015e16c2103cc37185a303c5ec85690ace03220fec107111a040c4bc86070c1229bc03d806916bd07c627a82eb0d621abc3008527123104ce01c813314ed05ae01c8103020a1b120b3cc310a2e2e72099c103020a2192094c103020e01e208ac5210a21035606a8b8681b316e42a140d78a32246206ac51716dd03462df8411079d02ee1c290f2815f149c4b54083835e167a028c1af07421e7a027c6930bf901361b781770e49006e00d8039820604140578b7e8037140c17c8109020603e408282f309fa041c00d804d0072027c04e88490fee020c46386bd0742014402785650176233406882bd0d1a1a7446587dd0fb2124c14b8a350e9219d421d85cb0c6e232205dc04f0aca0144082804d0072027c0848103013a1fdc04188c707421af407c82f309fa02ec06a87730f421e1c249848f11962304346868f0c96176a06ac1050212) (ReplayFast.packedGroup 6 0x9bc0c4814e9027204c7f08f0f08ca3f3a409c81308c6117c786481390263c5a527c5c7079913ae24784ea8dfb43d437e90dc949b129419d8488948314e40a54a23894a12224e5c9cb013d260e10484e913c2260a505ca1b0a21281e2e7915102bd280e3ab89f994c215d2336c66d0155279e1b1896893c3082c121807693bb108c210843f063d272e24384a522812656055899385a60772339c03d0ce601024c8c5c703b1262e0b7852d029d261e1da85b0930714340ec49818b821714356497f8432046a4bec27b028d25ee2dc83cc92ef16dc2f685e70896091431a4975880e25ce04a807692e3157c2ad82b312df12b434544eb887a13aa4b3c4a3087a1334181495f8c5e113c03e807905a6089a4aec239047e17a2125c44f049618d24acc17302ee3f6a3efc3a50fbd1c9e28d872680a31af402843c58d6e0f12246c53509190d3e35c834e8443148411045d18a4217422d7c51d0b5d255e2df849c8bc714dc2f142e18a560b8222dc51f08b50a4e52782929297063428e811e92832a8c8a2871504220b2455d493f8382304249ec0091bf524ee2db8bd68f13293c3c44939a18a22c485d42a5854a0a0a32ec67b0cb924960018cf8842314840c58a4f04222492498c25b120124be2968714924b45140c5822115251f861c087e0922f0e0419149158cf6435a489c67b0ab92436376890c921f0da45a248bb8b6e22ea39cc5350e7118de29a8636921b077c86e42218442064c091490b87e600a2484c5b51499241e1e885b50ef3285c3e281c90ef2191a08ac5b50229240610090da8e57096c87a46798cf205f439587d691fb0da44f948fb88c6418a47bc67b0ab5190e349864284070fdc10148ef8a5a058c134814c91d7272c08648e788c20ce2471c4d70d55080e10188b691c3143433d911b0cbe286c17487a4919b1a4c06e48c982e204e2463c4430c91231622890f491830b6c35948bd82ee04e23cac67b0f2a446a45dc67b0bd922e629a9108916f117c02786fb07811b5636a8a2d005122d6242801a916314b448c48798a2e42ca432c461166a12ea42ec177027d21562368346909f15b432446d188be096436343fd8da20ff2419c3bb0e75114e17584fd05e60a1c229481786b611b4128481388c23f5a21cc1e508712026203831c8fff056449f47e1863e10cc19147df89f213c41d5848706851f6e0c6853306a11b6e34f80df0db61f823e1c53517d910ce7ca83810866304a3ddc537029d1ee62e287c28f6b119419b47b387da0e523d5c46d06851e8e61e80168f3f14dc88447958cba1e3616786b2873b0e240cb839d17051e260c583508f0b17b42f38781848a271225cc53109711de633487788ef7095c12d8f628ef3077c2f6477383ca3df23b7c41b07291dae12b8461138e0fb419183630f8229043634769800232223b0c2a701891d4e0fd8b5c8e8f0e1c1bc83028e87105c1c383228c97192c0e5473b88c21dac3af8a2f0f6d1ce624083468e67000c63247278712065c4ea862700811bee87687ac8df3095c86646e9800631ba362cf950d891b9e1c08f9517551b8e12d900a8dc327dc02246cd867628743bb81f08d93101419046c598260e0450e843303e11b0e1eb83be8d7f0d345b386e1066d1aee16680f28d6b05c4583467784b204fa33ac3130f6d19ce26e80f28cdf0314153866d85620532335cfb702ba3532333cc31217a3f9c1498df68c970294320c7050e6918fe0fd8b828c7b001c0088c9c8c770044745463789020d22319c013000e3322302c0070c0918a6091823b023d189e0df860c8c2b095c09e42fb83f60bea108c211024518461fa91288c1f062c045460d823e048c11d81348c0b00446474603840244f22ffc2230241110e39b87c8811f110c04745e384fa05322f0c4ed09f20e2a2efc007002232522e8c21b1545173616b80f28b5f063409145a3899e2f4a2d0c3ed03e1166620983208b2b2a3c055458f86920d1426684a5090d162e1a284cf090d109e07d84268b0b0874897457f85a2005a2bec7a50cbd151e27f8424814f029c2a3456985920a322b3c1231576047a2a9c2c90aa5156617282f105de08a4511455385962d722a3c2a7018d151632882a90d15150e09181b3026913ae1a4911d140513a61078b610241139e165812289cb36cc6db83691b61138e1b486d489c30b5c07b44c385b21ac225ec46104ae43ba25dc461066d12e61bf834922420d12258c21903b1127610d81d889270974866449183620682247c4a309560d1a246c47b04be281c1a4448b88a204c222ec27b03b5116e20d832088b3072c32481fb0d22188a22bc3f508ab096c2318b9a88a7121c00d443984b6118c87744338eee0d22217c52d0d99109e35b859880a3040402843fb859230e21e2c0fb0c1d0e7628d859487230cac581435195922d721a7c2a108650b8e2dc89e085c30d6487842df8a162f8216ec52f11610afe0c48a54857b44e44ee42bb95da2d7215bc6b90f09020e1d08082853314ac89a41318b8e0f3a097c13105ee04ba14bc00d183d085e2df821685272a6c5c1426b8a6e09aa148c1031415097e29a88e284ab06343d5425389421d4a128c539068d00e6167803884670b4c8a14207856212ca0fec447227d07c6291832283d30b6c88841af8a460c820d6c24b128106ae1678bde835312c44af416b8a72))) (q (q (ReplayFast.packedGroup 6 0x11c00080d500c2011c0118085003600145db4085810a0352023c02315d2006c56c80d500c22d8200dc103020e035403b8079115a006c0848f97007a0c6c7ca858703a60512011c00701aa01840098ae28037026400d8afd00c2006c57c800515a9006e069801b05e60bac0f9828300c22bac5e080c105fa0bac04d819b05f204ac081838d008e2cac0698105015a3e5c521801306c62e640ab81270045030617e82eb0136066c02382f905e62e545218b7e8137040c14d80468047006c1278109020604144cc8945119e2064011809b16aa2de2023c099008e2c5c042cad900c2001458940479656034c03182f90212040c07c810505e60bf4175810709ea0664095817315a22e545738b93024e011c41287f90fce204440d8819092a0a7404d84bf034e05e406080db010a1c4a0b9c2fd05f213d409582eb033213cc595810906662e3c5708173008e13f440d43338212040c082815708a62b8c0b98829129a237c011833288a704242298173178113d604c806117d113ce607838d81a6006c2798103020e01e45c382eb0a0613d408282f3015a0a2429a834706920e341bf841d0616293a27ec12717390e36069801b05d60bcc081810509e602b414485350692041c03b81d300f20e3427a850707260c6c28844f381a6006c081810505e60bac0568282871b034c00d81090206041417982fd05d600f401f8385033601840568c3481a7042408182fd05d6035403080d3071a00f45a9803e871b0354030838d0016001456c4453808e055c414438d96c22c4a069c0d509ea040c08284fd01a61214891848281a7035403088ad01a6171c17e82eb0e12066c7cb838d0b1a144214dc109007904a60fd824f0b9d034e06a812901aa22b458d806101a504a603088ad001a2daa06acbe90133035404c88ad0206041c094807703f60a6c0008ae8853707140848103163629145e884f316ee095c0e5873118422e6430a815715fd05160a2851083e7040c08280ac81ab03540f981298132071417c810305d6041c0948077082a089a0f9c099115a071408182f305d6041c03b81fb03e60a6c39a845300360a0c14382510b8629a2229c70508a211ec0038adf15b62b543958af08537071c0e5824f003611ec14d81e1169a096c599429b85f20bcc17e82eb175a096c5b741f39692001c0068ad881ab02640e2850305f20bcc06a85b907ca27040f781f281ab071404c84f302060be408482eb020e04a403b8415044e29140068b108133307414d84530132040c08380d500ee088c17c82f305fa0bac0098b36853730c404c830f05361ff2282c16f02950a6e14d90d1013214140098bbc8a0b040c083807700f20fb40fd850488a7026418787fc8537026418787fd0206041c0e2845300ee01e430b87c30206041c0e2845300ee01e430b879f116907ce31a85ea8133040c0838077053607cc04c8c1d038a040c08381fb0ffa01e41f686170a0a2f123fec50309ea040c0838b4085371ff40fd829a8ffb040c0838076853707cc60e8103020e43545fb84f509fa14145bb848508c2298c00d41f3813230740e28103020e0a6c03b807907da07ec0f945058206041428241f38a460714081810503e614160558a97015907ce5b3845281332d0c04c81f3183a040c082810700ee01e40fd83ed038e1cd487683c108a202b206ac103020e01dc28280788133035460e809903e707840f28ba48133071417982f903e613f428183eb0212041417e810701320f5c57788f910961ff400c813510d523e605a8b088133040c08288f912b6026c04c90ee978b22e42294b67a2121e7c29a88b488a713d4229458789ea040c08284fd16ce006a1c6c4f50212040c283838d0b0e00f25c3c103020e2e1a5d1c5bd16712e6e1b781770ae92e3628e8766970f087403b4b7f80262f425b5c00b176d290e0848103071200fa45ac4f505e613f417588b489e7040c08282f305d613cc5214b6781561212595c2f305fa0592588cb2b162104b6096813a916b0a0c45a4b6384461072595c51716552d86000800b15c52d7e28f86ea96a70e140cd4b4989ea04240818507007a00fc0cb838a945f28bc1e04b3f859e0a2259ac4f9065d2c9626a84209643143408b81d8961b2bb409182d70519264e2e382cd13252c0e268813095e704c4527843d09aa1092347c52104362bb2344c6890d1e11a42568a4e938b18d44e2844707952bb609081b302452b763448bf507c61a323d2c6b30f4a135c0984ad38596300224ec5c109392b3e0df80568b6716c402e85b2959b097412c8ef695930b4416582e705ca07e40f785bb03b90b4e169807d01e11abe03e80f28c9b193435749fd84ce27f247dcac91e4623ec82e4ac9957641a42328f249577118422f8f2a953f06d42cb4a9b8a16156a54cc1bb02c92a56164822c844b089438a821104f608a2112c225045a09ec6019101002e0532050c0a10ec925ee1568a908ddf0ab45c643e387c625ea2b4c2390ad1175612b85d50c29178e1eb86ef21b915fe11c85e30afe240a547c67b0a52446c32f84d109461212541c2570e461cd430a810b039110e61eb843894ef06546004a758b76076a537c5330a3a2c942c94a6d94da3c1c77e845f1df529b6874846508c63e0a532c1a3150613745e48b5c94bf2a7c1fa8f7e94af14e454c871494ab453c1c94a518a72) (ReplayFast.packedGroup 6 0x2a2c5a1878a91c3126c24c8934817b0f643b686d90fb21f54338898f017a2b02141c5b105d216ac14141ab8a5219ec2ae81ab0aee23825bfc6010a212d3e5b5895788e60c0a01cc21d082a00e20fec957043614845bf40399322171c0988a3f03fa00e2568c4cd084a13dc24447a584f6300c568814c8b0708742e0829b0a3e160c28845e583d607b4146420588fe2efc422827f225e17945a7866105aa14bc10287a496f7134c35748c7918e2dea5dbcd2b02b6372242ec85d02ee27e438e4bad8b7e0f3a5d5ca2b04ba20921bfc6e70a560ccc14c82e112d20be41bf84a30e252a36291811e8b9b00fc2e6804085af0b5c5464889824e389a434c88900e221a22fbc4ef09ee17da4b2c39f0efd2246034806d12c920fe08080fd1009139e16484e68d4f1a8c353863505ee16c2417c2c30db520562bb86b28fe3007400c889080cf20fc40a87f1105e0b1403386da974b19445fa469b858e1a6a5cfd0210a2a3d725cec5c704322dfc0ec4b9986f20cac18e4b9586a60c0a5c9c44703fa2f740ec40398b9e187c30e851900712e4626784d300892e3e34385e7187617ba32ec5b70a52197206ac5bf01a92e1e4c88b7f96ee173a199c37306652de6170858706ea25a25bbcaed024630f44a24b6f882605cc51f4b6b879e0f345b3c40b07c20c0a5b0c35706a60df41c8851f0d920c0a414c5b90ca220a2025c04b0ad12d5610d912e96a7143c2f54b4d8a1a17aa5a4c3a5076600fa5a1c5bd0a22147c1974b4186ea0d12592c321164a0c7a270c4dd0076138259bc3e50b7229a41864b33a23e29ac1538a90965701f44a8861e814303f407d846101421eda58dc52315c6047c0fd81710a952c5e0c98c00962713342444b1184b22c72586c3af0abd2c2e50c840980ee102404a4b0989a62c24243809f007612941a24b0989a62f2257fc0cd07da01fa06ac51f01a92bf61e583232256133c2518c170605160e287851f0646188c26d82cf0b06311a16dc2db17f11c6629687188ad30a8c2b44af9899e0e8c1814af183660bdc174853709f921961e8834b10c92bbe20c837d06392bae0c1811a8b2714642c94ae983b62b9c0ee4a478b7e0f341e5846708020c0a26cc47d06a60d5c1ee83030966136426e8a46896702cc05682a709650dfe28d837f097d2b9e11c816b1502294c00b41cf839a073c5b94ae38a460482570c51b063e0c8c19684190605233e01e88cf008903de05680f701612b7e5df847f05fe0a0409980b095b70a0489944eb826213ac5274ad983ba0754287838d02992b5610c8b5c95a3076c87e8016959f1714897857f08b92a7e0e0823b051926e60e085b31371164e350852f0b251b6e26580350ada1b6a0cfc2e505e2067a54bc28703ee0b2c0a54a9387c20c341e484f909ee0c5c52a4a718ab644942af4a638a2a3cea52ec51720752956197830c948710fc1814a03859213ca012c2a10049131e26383990f0d267e07e84a103a2094a4ccc1c1076125260e18a9e928f104c1e4486d85ee0bbc02b84f9152103de16680f690b321644a3886f00e221b24a3c06700d2267a42cc94910b201b44a3464d859e19324b3c99912ce40140ae8d5693333de46a2815b1ead259e0ac81571ad5256e160869a92b30e8c881494d9ba625647d9494585460b2c14645d9942e43ac3e281c9077e176432348f987ba0c0a46fc36902ea1b1a467c3a9159d068617882e5029a051c29981a0916b29c488e841309720e041be83c9091e1c4a301c60316f522b6324813f0d2205c44f4486b88be09645ad83bf0eca308438f884f027d213622583a50605212e7f781e31f8120a61e185ec8e4b3a8475583f31d450b4e0ac872481eb0b4c07a48258e461c14051481b903607840f39050903739d40f18e449033392c0f18e7e9023055c6aa47fd8e6e1cea029c01d00a51f6e0de81648f9b148c0f8912b099e0c0a224c50d079505ce03c807f089205ca3e1c0e100f11e8e26984d902610b6e3d184df05b6084414986b28f47137c16d866d8a6e14cc358426984d219b23bbc36f0e9b280c19c44b58d2609740ba80dc856b097406e40c7896a0ad406345a38796168c1e7474b887a1072112c5350fc1006e00d82248e8f006c3d144eb803613aa2bfc01b0afd1cae00d89668ad3006c2b4471380362952384c01b16191b3600d87da8b23006c366458d80361d1a246c01b091912e600d84b88b0f006c89b40b7803602da1fdc01b07f5142600d910c8a0f006c3bb45038036306227ec01b152513d600d8b9e89e7006c52e439180360e4225fc01b17550aee00d82ba86a3006c1a8442f803610ba00bc01b002d12b600d884c892b006c3e64279803609e2229c01b0e990e3600d874a8693006c284430380360c0a146c01b05190cce1a9834485fb006c18e896706910bce00d837d06fe0c0c25682f285f3006c1ac830d065a0cac17084b905320c0c25382f38ab615840de83b085d70e044b4429b843a454a0f9c0e9177506660708a1902f301e40b9c23d012904ae29086ea821314a460441078aa223fa00dc01b00062baa082c36913dd040e0fc81d881f30d64295855a81b7117c19b40d588221642069c51f167103062938b0a813714ac2b040998e0a43d2042c18d1741011e0ab813a8037006c02340618a3e22c2023c2f905e60bf41758b908047171413e81dc8037)) (q (ReplayFast.packedGroup 6 0x29e07e80a70fe2007444b8893112a223c24c80518982014207ec7f30fc61fbc3f681110fe9029e07e88a31156215c44f889b112a1ae424c8253098228d405340fd8742167c3cd87a10e7a1cfc194888b10ee2144033c2b9052a0982019c0310cf600bc45d85b70bce1e0412285290ab6008401986650676019c51f851101fa16245b9912e80cf22ec01082ab0b6e19ec11885e6806700c42db867b0bce22ec122802f0c6a13bc16786b30b121d9a018c5b7117619ec2f38245004214a401787810c6a13dc277865f0cba00c401982e902c20a9451f80f9090900d61cc81aa806319ec29485b70cbe22ec01082ab0bce091413f81ee805f22ec2db867b0bce008415582450a52156c3168031005e0a343528033804222ec15585b70cf6179c122828d0a52197c13b816480630d541ad830308ea1a8c32e402f804206c42c981bb0372058417485b70cf6179c3168529022a17c42ad88bb06be0d7418186a30cbe1974127845108f22be402484d30e8a0a940e686eb00fe06b428f804303a200c4017810700da00cc44c910710c100ce227805b153900be1a7806700b622fc401802f11e100c60218033006a041c1a7806700b622cc01887fa806b010c0368035069e016c033403587361392019c04300660a7c0834033869e019c01a803300b61fda14fc04300da0a7c040834f1b6a0e6e05a8d2e853f004467c41d1853e21640dbcc831112386a0d5c42b017b1ae424c80bc81fb14a4332865f09a2121427b84f9094a18d42ad86a1018706f42d840bd8efe28d433840a7820210b44b2406985b2005a029c6b9093219c4260839903a1012625284cd0605008648a80690cba129422888bb0cf614a42db865f049e014c2ae83ad0bce091429e85cb0c722fc407e863515f20c0c2f8811505ba16cc4dc851f0c12181c25b84d308ea06940db81c3008602f413e80a7035a01fc01080c3020e0d3c03380ff07a60f5402d81ab0d7219c43e587d10faa1f6437a878700921fdc34d880e809301241cd8089046a2352033c067078a26140178a04878b00c4019895480cf20dc033882c869f1e0c3f787e5006a1fa2083cda11b52366c6cf88df1b39030e1ec83d307aa01b402d8107114e229444c87f30d6e030a083c8690d6e041c03883c50fd60e6c44041078fca219c43080c38736267a036c1070a9a01c403688488043010c31c829f07b2008408383f50012364a010c2450c6a17c41d68639018610ac21884350f1621cc3f98021069d030e18184b701850f6641f889110c601c4441429f9c1a38046ff8e0511be381a14ec49907b6292c33841ab9256250c46588f5120a0b0436d40c38186238424d8499119601c448240c387b61db43ba86d90fb21c3c3ea867103560a7414f80c31286256c482429f908e256c418429d939a01c44a941ab93c62104061893481fb16dc33d84ef122a01a432e84a50a52197c02983b9017a09fc1ac8484817b16dc33d85e700d222ec294829d0cbd01a648a85290cf615741d685b70bce22ec03484a509a20c0c31681ab0a2101a648a85290cf615741d682450b6e446c15182cf051a169c0348b7f0f29014e29485b700a61442034c4ef0d4d014e294867b0b6e179c02986650cbe18040d5405391760a8c12785b70cf6179c294855d00a60fb448a83ad048a14f431c898f094a1964053829f147e073413f827d04e60a342d381c1036e070c0d68b7b00f6109c02180bd1dba0fb442c806900e201b431a885b022a03f205ec3ed16f628fc22885b70cf6179c45d82450a5214f431c83d90a9a01a41818635096e11d408a851f017a113c43488830fd6220444386b7073610ac4cf444f80b62242034c429089601a2213c4a5099e43da0d6c44f035a01fc269830287b328fc5bd804300f6368c7048edf1d6205dc43a89f100b623b214fc8bb0b6e19ec2f3829d854608c612281ee80d301a4038806d10c2217c424811110cd01a62a68231098a01a4434887f1102221c35b82838732267a118c96312c225b4088c4c107321ae44cf4053922a14a433d855d075a16dc2f388bb048a14f44c78451094a014c57c8495060611e426884d3099a11d432f82a3014e2fc431a85f1022a0b742d989b90a3e18240d281b703860a0c021824f0c7209f403f8093107e02f4088805b126e23cc49388ff11860b142a886da822321ec442886f01fb04444a640bd9c4a38d47358e4f11be3972029c9150a5219ec2ae83ad0b6e22ec02982f1054616c432f85770a21014e45d85b70cf6179c294855d131e14442db867b0bce18b4220844b089e10a448a84a50a5215741d688bb048a14f42e586390356197c0538053051a44642b489450b620b342b280bd155e2ac44ef8a0d150a22744968a9d147a262415081a7094208c205ec8e1017a03f449a8937123e214c47288f3124e23fc461829f034e08c61cc8231084d03f607e805b1126229c45288990d6e19c426387d480a706940e081b7038620fc47080531516278c45289b7108224d411a801f00420a7402d870a80a71ae433887d10fa61f5c3b886d707b2014c42988e511b223cc07f829f046a17d4162893680a7016c44988730fe621bc010839f00a520fe557883f1562277c4d88a0d113a24b435c829f046a0b145c08252931f091429485b70cba446c16782a3051a169c28886010c6a13bc3ca478b848a) (ReplayFast.packedGroup 6 0xc1419689570791091628686f50c6a0bbc1228be48deb14345a686f50bcd12ae25284ab07911cf60df83af00ad1c964c980f28e1f171c574470b87ba0d6a37bc6190ddf142c48b46e38dde3fd43718f188ddf1bdc377825d20791bde78e82591e551bd6157868c8de702d45d546f1831a0472377c25b04ae402a375c50f07991ba627e814b16620ba40b746db8db6102c1ff813306e60c5c5b3830c8db7102c1ff81330682142c331840b07fe04cc1ad834286830ccc1ad83408db30d6c18188af068513ce2e384f315d113d62e680fd063d13ce11d826304de13cc27a46a78b721e1425380d888670cac18683a30cc500be5b8802f146d105e29a83330c320e046098433099a120435386c6817b105c05e46d787ca1b260f785ea8d8f173402b8bb505d22da2099c3571729040609981008d8714ac16c83330e560a6235eca9306051aee18683a506891ae62dc87668d5f2ee450a46a99826129430c46a787022bbc1a9831d080e0c0a352c3e500311a8e2e183e108d20f3234dc5c30606125420783ce8d1327ac209850d0645199612e86648ce3038453580ab03aa0ab4615439b8a460f2c1cd83ce81a31484068841107360f2a332c46316310ff6231825d0bf22c643b28691184223242cd435b88de0ff20aec35b06aa0c0a083c15d1a5a041c6de466185a20b2417482e51316051a281c52d0f11063e10c850283031454853414d980e02ec1c284a5142a01140768486828b171c5ae814503b9005e0c0818f002e25140a6465d8f461aea30fc17f04c60a32304c419099e0c8a300c1db03ba281c11c82e503f117de237846711f228fa2e5c2630e320a322d9c36302e228522d8c5e509c9167e2e281dd0cca19842978c148b131a2415789fc8aef26745e583228aa3293c0af86ef016115361b5838e875b0eb40ec45458486025211dc23b04822642265c2e909950ca619481d88a7b0dbc0bb86c689cb27f44f682090519137e003801319590f7e1c18302878f0f7c20083c689af0cb41ff8320811b127404644cb837e19ca263c4c7001e113a263c4c71b36001463144c7801613160048ea489830cb436440f1941203c426e8322896f1ba46d2449d848e310a24cc46108c64112242c1230c5218341748228833f067c306444f8012000c633444785ce04d221acb570d8510c64198a2a885b1d4c87f442997b61ac2213c539143e050c4fb8714880b2a5c0a643fd88ce0c0a1ecc51b07ab16dc3b343c58bd217b42238bdc876b127410d83ad96ee07721d0c97500fd0e7e111807e8737128c60b87cc87332a3c00c43778a461daa17ec38105f907ce27881f2869f018c52f42538a52094a163c2711329037e16380de8653090447443278bee0a7a188c3ab00ad0be6252895885b314ac17c42d58a360dda15cc17f14dd0ade2678a4c855308ec50142a587122d42150c2a917490a7e2528af8853b129c2a242958a3a29da148c4df11810a0e28f874284c30a4c14842538b6e1e52125c61f09ae186a11ac17f0e3108c66068a8c840f086403e41f5831e053a0e8c441060506de5a48bba8363144c7c541ad826a04bc11d8b5c83570ebc1b040a783ea029a0d2c257104a04fa0aecbb702ae0564698411189aa135c2cd410782ae05746f240df8996037a080cab50ac103fe1da8b0c81fb10fc1d98302817b101418140a7825e0932044c051207627947b240838d06197a03dc1c3130d01b628b90c280d3145c68a406785e2066a029c72500a63f341fa8fde80a70fdc1fc8fc280a301440f081e31cad01463b98e16806b14547fe4033892a276a018c3fd0e91008616c82cb0cbd006601088bb055616dc33d85e7048a00640de828d0a5200cc35480308067008400c88bb055616dc33d85e7048a06f414685290b6213fc31a86a50063197c13981ee805f135c3c6401f8cca134432f401d839e2dcc1648226803319ec45d8021055616dc2f3824503de00cc45d85b70cf6179c1228021006201a40178635085213bc4bb8781049614a42ad82ab0a7a172c31c8511040e00d416781cd04fe09f41c686b30d5e2a642b2851d00a206dc00e801910a22004490891b123e248c48e80ff074213040d5401d80f6007400f805300da325a029c01f18be02d4655401d808603f41a7801d18dd00d633d85290ab6008445d85b70a22179c0178781006609140188635085213bc27b89770496172c33280f90069006602986b9004a006408387ec80a7225c02d8a8880331f443e986f50f3a020c44a8a8700321df2028c05300ce20744d589a713522694250805080cf019c044839f0d7200944cf87d30f3a020c4da84c11359019e411881f0222209a029c8d511a61fe446b88d911ba13041cc8101017900d61038a3f038a01a415585290a7a18e42428097225e0bb416a81cf071a0a342b2851d153206941168063006a019c08080a711aa234c46b88d900a62372053c089056e0a8401287cb0fa61cf43ce80a70106016c43840a79342266c15c8260811326cc4db89af137a126c02840678ff21f9c410882700b60a7201ac1b7014e03fc03380890d7a041c4018801101a201440384c10069041e02d8839106e20f441a84c105050226405805b1075019e11a801901121bc437986f70e7a28d43a8879d0106019c1cf8327020e24a41888932820f094c02d8ab280cf296450080671241))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14a448a8913069616743cb459f8a2a145c82c40218cf616dc294828105da007c32f80210d6515ce2ce8572804314a42db867b0041162628a8517205508165be847f040a2114897827f0b3e08e40fc86830b1121a628a8da690cf0da4473486587da27ca431c5170a2a37dc3528df290c30f7434d485f82e60f2a42dc5171c79216628b909090af11d480748538a2e3b62428c51720a121260fd8afe908f145428b8dfc90832b94847483f8a2a37b241ec517215520ee28b8df68fb7025c00c88650fb5034e2de80d28bc716dc1cc41e783ce178a3edc5c507322fc433d891504fa099c3ed8a9a9073001c65b471980162012135c26b051a142438c4837800a32ea41ac00f1d2119461ac89690532194488a855a9067147c3f0482796b2372223ac013104e105c23a8831800a32ca416c3591f51209e23a88258016208e0028c649043002c632481f8a2e35fa40ec515215d203e28a8e38901b05c402047f58a2a3b8a23ac01308e91aa628b90248c33145c80e44758fea202c20bc5350c3211d435483811826105c1c8831c90170014403c00b18dd201628a8df29007001463548018a2e41ba3fdc5170a2a41da3fac79d0fae145c83787eb96f200623f2c0050fc7145c67f47dd8cf607e23ebc00b1bd11e7628a906a88f711ec29a84ea8dd7145c82546d18a2a412234fc1911741176600980dd0fc617620bdc17b0eed19561978f2e8bb33c442918f26881b10347938007195510363f180dd0a463c42197c0dd081a147c2ec8eff065e1e82206c40d0bb33bfc3d086a50d1d10160d484048a83172c32a815e87b7004c0038ca481bb03741ed8eff0d1e22c43d0424b8496092409a44c3831612121edc4c3058203743f28f2d07b632ac0008db487b710bc1f7868f07b63c1208ec1350239130e160840d8f9a1032130c4d721b20dcc1308a64892f127409a43db9e0e3be477e83db0fa20a4c781421b843616ba1f7d1450316183417482f1099606e456a8287028d0f6e7838f051df236bc2a68efc86d745144a08aa30316083c10f84fc85833bfc06e853722121e8206ec7fb098617c43f28f2d0446022c31181710c7e3c6c2a0809f06d60ed40fb86eb1e5e1e7479c845f04b219dc36880dd14621c8c390836906ce0b0434f89c321da285c2ec87dd066e2db488b81c921f20fbc24b83da8f3b3cac3718abb0cee1c8c39090ed0bb2445c4838f288dd70ed478f436b8c7e022c0b88f071dfa3be437586d106d20daa375c3b51ded150631f808b02e216f459c82dd0a821a3e28a8f308a833be478085411e0518fe045822311a21bac26e8bce89873cdc20684c30d1e1e743f28f2d0fae3c6c7938f391e3e0fcc2a687d1219e36d431f8f328faf130c3eb479d9e6e3cb43f284c30d1e1e7478d83b9013e07dc79c845f1e3e32ac12c87f51e6600043938db48f3b1e74206468f8986200434787eb10061e8479687e51df23c1c2a687d11b5e3c0c5c1821900223a023f5c8010fca16ec288818f0fd51a3e206880109861f942dd8511031e1a3c79280111d0d1a3e1f2868e90073cfc28b8f04900310343f285bb1766063c3fdccab00063a223cec4331e5d130e79684c30f3a3c12261c4c317e210323fcc5c30f0510be296818b15462cc4330842e8fef0c4c5b647f58d26233453d81710aee2d721cec39d127e27523f9c5a116d9188e20a86228e87171410c87428fe31fbc4a0468f973a1a3a313ca450316189c8a247ef8a5a062c6008b31085d1fb64f081f88fd73c9c0088e88881b1e8477f43c78b7e13dc2778489078d0cbe06c82e30faa1034200832f0fd313e424447e783c2071a2bfc00f00263a12011c57f00451f9678887e3800a32aa3ebc7cd1e5d1f561f28b3705c60c342668a228fa7001465147d186d20e3a3e6c3e505c603643538b128f43145c79a479d8f3a2fc428b8f3e8f3b145479e479b8a2e298a219c43305c51e562dd84368f1b16ec3b3468f949e2b4451f461b8b7210da2bfc5c504fa15fc0ed44c39e3608bc798421b831a14742bb8a8d057206b20ebc077174e01f2095c21b0b821484571868f025604d41778c3d0492195c0eb424b8a42186c12584c3024516c686985b0876b17041da45a186c61682336c5e514e9195e12586568b07106c2c14655802e053a2e5c0b704de172a311c5210b7e27041118bad0c4613445e986550a21195e30d82cf0cae19b459f44338822102c1ff83e50d4e10cc181478b8b722bf456547878b8e1e0e2098afd13d51e0625384888eff16fc068436b86d63c0c8968dae8efb11a41f141d1899a07423bac4cd148518b6220862d12bd1dce15182848ee30ffc2c6476d82ae2fba1edc1e107b5136e26d86aa81eb03d403c46b98a3a1ae23a1c4b116ee3eba1b9c41302f10cae19583730e851bae20d807e804f1bac01342cb8b7e291c23783cc80cf0b2c03382888ed70e9c4b4475387ca0b8c229830c8ea3096c0e443cf8a5603e414c83cf0abd1d26295897087bf0dd41ef474584a20a840b543cf85660162199c3cf06651d0e1a2850b063d16b688a89690b591cfe20780ed02e51126224811e8ddf171c1cd4445888a10fc51f446788ce2a4c1a146bd82e613742698688879f0f741a0c32d06190cce1e7833306820d6c1be86bc879f1b6c28783cb13ae0cac38583ce87931bbc609417982f201fa1d5c4ab0756) (ReplayFast.packedGroup 6 0x16660688fd101a2148c219885886b7238c58186aa81eb104c3c1912b0b324364287837d0bfe11f407a835a845b2bb457184470339024624e8090820708b408148d991ae0b2411682ef051118062e3860091af07640b688d583f20b9c14448d388ca12d2465cb3908661e920f2c1e51e9d078e70981e31c5522d628b8cd0914b096c232864a914700741e2489d8a5a198a3c3c51b086501b60368fa28d7b171c331850b0f0e1af2437c0031d1d217628a904c81a3217443780d090bb002c0684851801e1fc23fcc8511ed51e2e005878a8fe3222c74b47a58f263a5a3cccdc70f27145428b90b68a0b2cc428247918006347a0cfc2f1033d1dfe1ae830c8c3f104c51f85c713d6187c5e946bd8b8e09ec4e78661140d03d622680f481a31af406885230865034635e80d10f16148c3fc877e88b311944f7825b0eb6285c3e284588dcb05c41a846bd81a2122e7a585171fce1a943d44129825205dc1f6848b0eed1aee1b189ee8caf143c32b444f89da113a353c1c50f311a261ac87488c3f104c35e44cb87ca1a9a1e7c359079d06ce0d984ca8bff22d434445418a5a1fc2275c52d0a810d4e1a986ba89cb062430f44c587ba2d9a0a2c5230289119e86984e4873b148c1ce409b86b2026a1abc35708cd130629c84ea876b147c26043a58a52244a1a4c52107690cae1a9832a85e714842ff42d3874a0bca00ec239003903ee07d86e484c314cc16940d181a21314291843306621e44209832306420d2413084108f23148c219877f0f1720ec6e3477f913a002444544c59baa3d2c262841311491d7e4518f4a8d53146c5624663939e1e941688c0288231aa47ae434d955202aa068c0d1069a3d2c6ea8feb114a171c1f684111fd204a47f2851b0ece1ea2094c36f0f2604a442e434d8a462e7444f83310f220cbc2918b9d0b8e0c3c3bf85650f16198c1b189ef0ebe14541dd8a2b02ae0d323c5c93d1dd5198e291877f0f220cc419786ef07fe2e742e386630ece2dac460845104ba1e2c00484b68f1734ec5a38ee28eff1dfc3c883310f9a148c5c381fb0dde0fb43bf8b9d0f15230e4cc82308f231e442918b9d11673a5c0018cb88f27013c3c98b9a8f4f000c65f47918a462e1c0fd86ef07fe0fb43bf8b9d0b8e10cc25782d50f171e2c45988c1009e1e9c28b8791173637da460ceeb117f000c68c48b39dd2000c68b478b9dca13760018d12895f2d3c2358b6a889f11ac2578a4e81a30cc4068844f082622cc0f8836309ba0cbc45d8fa50826148c3c583aa917727bc064875b02e2285c21644dd882607c40d7852306620d221d5c51721890d2620984d707560dcc26e83489167113c20988ab9e96229617188a38a2e3f9a227c44f113f371c44ec0091d2d1cce004873290330dbc42e444f81a2113c3bf85230866222c0048df91bf634bc100876c8f33078440c444f889e3a92257c4af01ed0f8e23583e286930d242358a9281a33dac44e80d10a2e379c82a905302ee0dbc3bb857508a21e6406c83bb008e358a068c5bf01a23ef244ec89d0866214244ec51b0a463f0222dc41b08b61f0c22681989137003c7474899806a225e002800f1911225600780131d2122460028cb691070de4331471b8e6e174a01ac80b006a004c002871b1112170c4418cf8911300140078c96910f11fc4408bbe910b145c73a4883882611a623483ca90ff1e74352880090c32d2435744698b8627ac2348413173221823e0c00519f11c6e0028d0c8d6b001466c454b88c2095c2a587c10d6a192a1ccc3d121cd00d6009880b006a1c6c43f8537077211d40028cf91906317c16981e10a2e145468a8d110b6e034c00c802107a210341cc8461049e1bf243fc47510ef0014682471b802600d428a8517000a33e466c8c5f1a2a34440ab83d91a26439438d8841800a320a3edc1570ba91c6e0f0871a8b0b1abc4ee4035801e00d21a6cd691b0603046c24035802600d2169c19107120b5443b4035806a008c42b4035901611d442080350b0a410481a80d31d8623443b783631abe413c8268175069a0b4a2c2c58501a6160c3fa458588ea21fc765880b08ea161414d8885081a093c1dc84751ad22d1c83585170fb641ba43fd05f0b063b5201ac84110fe3fd4069803490ff210480180d30b06220a420c84110af001467448419082215c443888910fe171423a8ee9045e3b8c28b852915ca3b9c44880190cf610345c985e9039e44ba43fc80b08ea21fc20688950a2e0ee46c48d87045e1f6c6c1489588ea202c43f840d110a079c4488893800a345a448c3b908ea08bc44787db000a3452447c0051a2122264448e0a9117145c77348899cee202c23a822f0a2e0ee443f8e711cea1f6c20648879d96202c23a887f0a2e10341dc907120de08bc3ed906a90af38dc7598d5908ea202c43f840d110a079c1dc8475204a1f6c5cf4841901611d442b884110fe3b52420c88708ea10342e28d7502ae145c28a88412122423487280190cf61c8c1e88b93121a17a2443c4751cbd22162288461081a09fc53548838a2a3ad2420c84120bd0a46148865e9103447c2578b328d5f0384357447988f203a4056471b8e361c8438b8a17021a044c0e3487f84fe21140708c33055a448a43dc5171ad921de15e804090eb145482b4873800a003c64948718a2a39a2437c00518dd1e5e61780b28d67)) (q (ReplayFast.packedGroup 6 0xe6c198800309560ddc20685150a2e148c2d0888b0f2614a459c8d8702ae2c7412780011bee1c9c0708a6b18660e64055864f181a0ac42ae45a18a4624ec77185a11b0603841cc84e90bef05c41d0804703f62fcc39044ab838a145428b85230c7212ac205879f000237da27ac51709e9168649d80011be516666f18727204513d62918e7512761e7c738822f1c6d135e665851509ae320c0f084f50736071468c840b0436344422f8c6f1a2614b4372877689eb346466c8259163a055c62f44d79996145c28a8523057334545f88d10829306344a5860d03720ae43298148898b096c36a44af84b212b2114ca6b045112b622f8693005216843ae44aba04a408449d902887370e6c24ac02f1f2111a60008dc48867120c25480aa87370f241bc84330735116629b87888867147c0178517060a22c48554413817e17b21cdc02f1fb207141bc840b073600bc0008df0881711fc1ffc5230f1245140c585371802183417881b9037e051c52280e1050d0de601783791f210e664678a8c86f30de41cc83c9800a0e6a1ccc02f1fb10de61bc8517073200bc6be90ab02ae24ec8568259027a1c8450b82590392078473343b793862a0a1cdc02f1a190e66017830486f300bc80c437381c2233a182c1811f210bfe1f6831a852344ec027423d9d1a3a6c1308d98844f28b45b6414585020bb417f853700424524134867f052103d607a86768207117c3bb40d5805e1524191803f01d22772068c0190732178a03cc86508b100be017841301a201e41c0891707920c742868305079501e6017841305c601e442c8f8480f3040c017833100f2187c01780790736034203cc02f082601e417187f880f3051408782270662040c01780d508260b8c03c80cd00da0cbc0ff88a5047901e6017841300f20dcc0b98bd5128d08f60028d18844f034401780d5082603843e18a19047a089c17482d1008a00f41bc8056819705d4065439b81c22dba0a2c331020600bc2098145092a187a18ccbd301c205ca0a2c02f08260c640a288aa86371f0c50c823d0cc2089a18cc02f08260b8c3af80d1005e040c20982e30662148c0f884d706c616342558a9303320dcc228832f019a00ec19c8b5d0eb607ec50b87f90c96071c3bd825b0d4d0516017841301a21e24287839a8283001465a410381a200bc20985c308d100be06a802e80ab449c2b1402f805e015401185f70fe200bc068805502061af401185f70c02197418c850b06360f841ee83090b1a0c74022803f098a050407f8144863700bc2cc805501a2040c35e8023147e293c205831b091213e43634319805e015408185c7004617dc21b8145801e0eda081c1450ddd015601780d10b8e1b6c219850b0a36015418c82050bee1804132827102060bdc0b2819b092a0ffc18d84af008203fc00787a4892b171c0688a3f17320f74257431980aa1b6c44c849480ab1b6c0178319040a015218cc6db08660c6424ac02f0bee13d218cc75f01a20f943be82e3095a1dc420583190b9a0ebc1864433805e171c06884d70866220c30084af16d6125446c46db805e03442e385230dde135c441840b095e2dac2628049061a0c5c36346d988ca097487a463183d607620a2c0d10a46062c0a291450c4e183411981b912f915de0028cae89eb171c46c860083cb060c0d98a8c805f00bc0f285f70fe100be007802e89bb361c28b8d4889b71e4c245cf9d0a263e8223fc52309850ede3e78fe2805f079401780d1076e142c26184330ebd0ede068878900a9079644c81e4873b001464441e5805e034429b87890915078e28a8ccc814f078c0f081e4811f238c26d8322805f00bc04787f0812f1a444f4408f801e0e72017c787012e0edc047802f0bee1fe2047c08f012e0edc053847f1f7a413c829800f1d063b044698ec688ff025c1db8fbd006a226a1dbc097073a0edc01785f710a10ede1ce83b7001e3b921dbc0a7073a023c1db800f1dd10ede587832e814f03441c0832b0db61bdc23786c6811f0e740078eb280ab17dc3af402f81a208ac2e18b7d08fe2efc1ff840b011e131453480d907c20c24318858d014e220c285802f020202c413c85a900aa0eda1cec0971d4a025c0018cca84031a4c52d4097812e148c068838917060e745b281970aee27a204bc0971dca137404bc0970a4610cc3fc40978a4610cc3f884f50a4610cc068888309ae159404b84af0a1e12142ac8171030630340b286d9173e01b410080cb0f262e2a36cca711466157204bc097000632aa114c22901ce02ca301c52b0fc113d604b85c30a46034426b8b39110612bc29184331e6a144c7984097812e13d430186d903ee3acc7618ee91dd63b5458d82570aca1a4c45d846506c623340f88a1d0ad6238c4cc8a7e8db3180c29185c3119513d604b852301a20e043f089170a1e0ffc20584f509f21b62301c52308661e0c036860308591e0e0018cd88c07148c12b82010be605c4242442d800633a2199c6930c05024e24e809281eb05c421640d181ea034436d833306b20b8c3cc40d181a237ac07ac00b01e91aae3c78a9a8bef10cc1f282e309960ffc205831906061dfc122459986561b6c2fb813081eb166435586db066603d42ff80091d151aae2cc80d11f0916662cc86db06660d64171879281eb1b6c19580f50a1a27ac38583ca8bff06bc0f8837d0721) (ReplayFast.packedGroup 6 0xb42209c7b30f3e3d947ab8cb312ce09640018b1d1d22077c88f888108251ece7c08cc107020cac00186af1d3d1e961c0832b0a460c7c19683028f3f0e04291831f03e60e441a1434d88e60d32105c2e704151d1e0c58663139e11744be850b04260e348a245058b8e08642e789cf169619820a1c0e10285006e0c5801b0a0903ae296818b125e050c59880eb050d11be23782cb8a720b2a237c53908161d1c23741438316050c52288cf0752047c28582bc857f1c5413acb31057d006e38a82750316052c17b81b90036046a318c4030c611e66205849089eb14b420584f488df0c3c237478780123742237c3e50b7203641718357160211bc212878388821bd23a3c3e501b20b8c1ab835308de100c181470980063a4a20fc5390e2a062c1b58b31083e0afe14382e705d204d415f420b85ee082c32d46f78a721d1a213c53914a21e0c0c584271482300c3398375227101f6290839f00fa127438444478a72062c5988a410e2a111c529820f050e0a3407081bb1489111e29c818b1662290438a82110dee046c14381b9088d0b6e1b18abd05b6050a3c1ca5114ae062c10c850d148225fc1c681d88dd31ba4497818b0fde172c4bf824116411ba610c818b154625fc2858b2104821ba23bbc27b04d11d1e52882190cc6300c88991310a1a1d1a3b8c5bb0cc501e61b480788e4b002c7a44281881a0a04134471b89ee13bc241470d89062cca385c4b304a112464b482e1079e1dac1c940e381c602a40b584911501134e29c8a1f0b1e272c27784d302f109a60708a6b04d230ba37bc70d07060b42377c46304b6242a372c4cd090613dc20e46db85e61c34070803d17222c8a1fcd141143e11dc099433387f20cca2fbc69308ca17da36aca6b223e1a9c15382850a1a2b4a35eca4f170a04c2353c881079911f659690f4804f11f407084b31102009a33fcb9d0432107c60d8661937e260c03b84030129197642480a48cb7179462446538e72120425942d181c22cbc50c41b581c201142a481b5033609c416886708c772e4439280448c630c0c5a4830d0c3f0ebc14f85488c1310545d646018a4216fc1118415165517de12e875c8bdf36ec7a9845f0a7917b610c80e11432260c5c445e184b21a4c3ae45d3800236f2179cb3309f21784357424b8b6a022c11182f30306092a12fc35904bd1126205835912d20a641e7876b0e160c348878999144211222d0c0e1012a05e42d0838308391686070819903e62d8c03b459984b6118c87a458d85320f3c236876b0b5a030c178868b013515be23e80d88aa311343e1454388a20a6227dc8d703b905ce0b9830c89b3004c31d448f8d2619921dac52b091d0996349856f0c86167433480f881ef107c23e83b5173a293c0988551089e13641328a910686135407b403387ba00ca247c35905320b8424384f709f2123c52a44f5879e1dac2d544d7800e32e2106c20d0c6112ae57a809287c3021c10e80e113c22c2a1dac47d149e04c421e83e109b20ed2165c3e506a60b2a205c96906b20d5c3a943d98a4a14420aec52b07be05741a243b587be0d0a049cf45000e32b202ac2270a3e0ed4049840b07b2015439384aa80ab0f6411381c50a3e0ed4049840b09560a0c44183030006145444580551dc50bfe73a858705fd131627d89388957000425b43d9844e147c1da8093081612ac39383d88957089c1da851f038a12ac14188830606145c28a8d151a2201562da81150b0e1a141af830d221617b446180548957089c28f83b501260f64205c22316e9024e049849d0446150c17943d998de002464b42ff9cea39e400c8e70844f089c4498080844f0204002839b0102002c0ff833118de0f6428d82270816176417f8cd90196344a17fc00f03fe043c0e282fe8817096c2e987311a261c7c10043d9873602040058c6f03fe089c1ec8cd90196433c3d98d1287b30cc41cd8081044e0f6406e800b18de003c0ff810f038a098417fcc971a260bfc45b43d984b61c6c39d4227806a3462040c0811fd2089c04081c500020f6425581e1218e37e4205902704b22c740ab8d888957020473b43d981021454036893b2171089e68b808181020f641cd822703c23fac255825b0ea20d44398851b0e3e08047f244ab87360f64040833109ae089c0008feb08be3754415840d03c207140018ea51aa612ac7da8259097b055c58e44ab91de098418d8c331fca0fa61f6824f00510d463fe8750844f389c040c52307b2135c1cd83310a2e12ac0f08515000202041bb8003081a0d4422f825903921cd44e190ed044e0ce21a8c5231bf63bac070839909d217dc6c540818a460e6c19881c5097a13d422f8565098a1a4c047840d0102102c291888300063acc070839909d22ed41d080d503f60d8c32d81c68103148c0178df71be6378c11a88ef0a5a0d440c4828d093a30f443e8a2901023694304820f09062b8c1f48685049217ba255c4ab07b20e6c28a858d1cf2365425787271ce5163629181c51b2a39c42a08e3689eb1664205821b1be912f6814840b1bf512ae00084d687b3135c25584f503c21684001839b066220ac3af8ea50a5219ec1ec80190b6e228c6a983d107ce0fa40008157097a375458e840d0b1a093c0708549015621b41d045a187360cc4017882b0ebe3ed41ec8021081a118406844f59c4e12ae27a81e109ae))) (q (q (ReplayFast.packedGroup 6 0x3d74013805f0a4602d444180cb1672000c74b852901c21abc071839906c611443278171181a29f409640e38a4603842748a6b0732060c13c40cb804e017c05a80031f3a3a5c117845b1f4502d629182251f09022629080e104460e7c274840880bf135c7bb402789ae017c0178cb3004e0222028c5131ef1009e26b805f005e32cc2a7802709ae017c0178cb31eca02d420f8d45005e3e0477c8f7308ca096c70b90f50e02000c3988e910ea2188c3e68050816b00bc26b80e31965009e26b805f005e3d947c08e1719663d5c2a780271df2032c7b98d4508ca096405a90f5034a1c0c382875b0f8e213c4f740cb89ae00bc7b28f81089200bc77c8f571c2e259c06585d508a203640284027805e3d5c6598f651f02009c7b9811908a2056c7bf860110d9056e254886c823300bc36a886c804f00bc013886c818f11a465b405f80be1e9203ec0010681017e08c807d1f4a017c7b48cb1018e3d9c0ad8f55196205cc418415b959a00147a184ad00063dbc31f8e8e818f3da477b846319620e040638f55159a00147a181f107da00a47b7800311a23a3a02fc119073604647d2807d00be031c536840d013e05cc0a0815b18ea0014709415b825e096c21c81690a5a19bc0d6815b11b602d40028c52835b35047a790f500c21c147a887c7040105a6097825b1056056c4d1876111b602d46a4415b84b6352487a81130e021cc40e540c78a720e04609858f060e0c72062d0f5165a27ea02fc11906f201f40fb8fa50232094404f8a6d081a017c70a8e1918ea00141bb8e1280bf103412d805f02b605046a480b521ea244438380c5018e1cec17882b11435056e291815b06ee1cec6a1870721e9056e7ac8d47016a06944888171018a2a3417881ac80bf096c0b489d302b6092c1b188e716b61d6c3818a1700be028a0adcf591a8e056c7c3425187020bac77f8e1b0497096c231824b04a243d462980051a8109463818721173e1be4415424b84b6118c0f883ed0bf21d9438090f51a9105ce29183ee80bf017c3a8411989ae32cc2a784d71966022426b8f651c2e01f477c824b02e6135c08c8cb282e7135c659854f09ae32cc0028f4509ae3d9470b807d1df205cc125cf731a8a135c7c08f7508723df4659846304b643d400187051d221f1c12582011efd05ce26b8f651c2e3e047ba807d1df210e47be846304b6351406590f50a5625a437f8705022a0d8c53087c704ca3dfa065cf571a8a259c379407d80fa032c3f78cb1106232c40a1886e8197032c0b9807d197209440008321068300146dd43218736094420d82fb11de0c8422f80051ea2000c745831b07d230ca190c45b08250bee002882a84a332e40008dc70286000c74b417380fa135c6598089196600046e080e3828621b2065c2fb019601f41a0814101c6208465640e3898e14e41fc837d01c6094414c8133179a0e441858407064214340b98001104d05ce31685e681c70fe41be832b08da038c19d8303065a101c0b943f987f20cb440443418ffa148c19582bb097e0df425784e10e1611b42c883030e260d02257c523097e0df419582fd04a211b4181832d080e06ba17ec5ff080e04ca17dc2fb019601f417e8cb505fa00147a342fd8a720cac1c08c1305d61b9c41983f9179a1434196831d05fa1e1424542fb80fa006c7c240cb89ae032c7b94119888e21b2065c07d09ae32cc2a784d71966006c044c0051e89006e29c818b0e2a04641ba82bd148a03844fb8299003501f604482fb00fa032c3f7839b0836067c22f82590a7a208c2f740cb80fa0bec04488490836032c219ccaf000a3d02065c433195a003c0658c8903fe116c65f44338736117c219851f000a3d440018e8b0953096442844338736117c44180050826116c3578f5106c6178220dcf53000a330203ec2fb011210cc3f7807d033f174c657407d8736148c2a18259095e117c29e8733033e373c6cc8223083601f2219c2fb0a46022444184331ed23dc4658845f00063a3c07083990d5e116c0b883630e9a3dba219c2fb01120e6c2198f63195e12a40018e8c8953117c291888301c20e64357817106c60ce422d875713f23d82219c08905f60cc445982298a46220c07083990d5e13a40b88387074207ec11185f3049e10cc11443d78952120a17dc08909ae385c7b28f5705f6135c7ba8f8110d60f5c7be8cb310ca21b60018e9090cb135c7c082591eea117c29e8dc104963dfc428c5e10b662332044c0890f4921266588831800a3d0a3fecdc3000232d23f7ccb1000236fa3d9c7691b311e966e3879f800232e220cc32b03e228742038419060e1eac18145439ba2000466044439b82000465940898112110c0a0c1411e8d110e26b82fb07020cac35784131912003c6564413800a000c74542fb90623d12044c4d701123dcc7ac8f671f1e32d412c852300063a4c07084e907320bec1d0408989ae104c28786c51f02143c3628f651eae09642868cb3011216d47bf80031d22038427485a109ee13bc59982d108a207ec4fd844321fd104e26b84130f6602241c08523063e07cc1c887ab0f49022670b8f651eea3d5c7be808904b20f5c58e90ef0a86259a209c4d708260bac14c896906b22de4659846d06ea0f7c18680030eea11343e18e908827135c3d9841308da11dc3d28f651eae32cc4b3825900061d0474881fb0496) (ReplayFast.packedGroup 6 0xbc42d68057007a29c43ce41b581c601f4295879c81c70ab40da8565026613dc27782a706b225a42c68b79022a0c341bc884d0a1a17ac5c781ef05ce08e412080e3007700ec08d437d87ce0c321bcc4850ab2064c01d817282670de41c183df026621521bcc1f302660d12156c52b054f01f4107c515000e34420e0c0e70076159a0dac07d03820384056847708a2022416881fb041e087c0da817306ea0cec1788057007a2884538830514e20a1628a8b9f2176413455090b883830384056850b067e13a40dac0890d5e13fc2d0419d80821cf408f40ad816612cc0568347054e142c273828482f302cc31080ac82e70a143cb412d890e13c41c18bba81e31b9424184ef0331038e56b87730155031e27684f7083a05e203ec07d005e017a05cc241026a0e340fc81c1074902d601784aa80fb01f40da807d0aca02d402f80b9018e1e24158853702e501f62b280b50172008c071810f0aca0ab403e40e38aca03c40ce82ad00be0cc42068565016a04b42918a130e661ecc2918ad5043204840b381d6817302e4071412b96aa04aa05cc565016a02e402f85230e8622ca0c4ce931d3a3a341178e9881e30ab40ce80b900be02d42a18379081a027c5368dc31e8e148c0958f8d011e1a4c0c48e9301e2033c4cb41898a462b5410c818902fe0eb432d850f04610de6156889f01720ab40ce805f016a134c1be83790a4604b21bcc37f10560aec10c81d7179212741d042ad96520ab217dc3f705f617e2156c19d00be02e40b98f4a833b02e40ce8825016a0ab444b43218a16143433142ad84f61ddc0708c330a1e02ac1569146833b3d2c05c80b500be0ac444f815b84f6086456a8ae30283062456c40b981723d6c7cd805f016a050477e825d033a371445e871d0e4229843e283211f32160c0ad432182ee1a4c40c86450ae23e0c334859d0a7e03e47c9419d8172050402f80b5033a06d64488f48833b3e6c7ad8efd04ba148c095808f1f321a4c0f2809f14da233453d81710aa60a24178860c828302e40a08dc50e4a02e40a08dc5016a017c17e815b80123a520a0c0b5017232dc0a080051e91050665b85ed00063a5205cc19d017204b405c819d00fb01f441040b9833a017c05a814102b610cc1988a6d081a0c8403181b5068202e428f873b0776124c1c840b98662103405c83788643106c190851f0b061cec74583bb09250c8612e8321096a02e65d480b91c3d0c867098f5113f611f46a0415b828206747ae805f02b6018c20d83990a3e0a0c44182db06410e6600783799ea23bd4231834082b7017c05a815b0a3e0a0c44185831d260b6e1c086c682b7017c20d82db06f21f4c25a815a86f3118c77f4141833a0de40a04391882632b21bcc00f000632b20dac00f1ea5050602f80b5033a05042c181b4828305040ce8379036a02d4198839103320fb4594845f1ea222dc01481fb049e19c21c8c4f709de1c321bcc19d08350c4622680948283017c0ce831102810c860078f46817b0cac18387ab01790c4600782db9e8e0bac4154141833a05040dac39d1d15050602f819d016a06d41c08140833b017c16d8311016a0d2417e819d1ec636f47b08e8d063b0dbc1fb8370833b02d417e8349033a373c0048e9c833b02d417e8523063a0fdc19084ad116e093c0fd81d516ba2b240ce43218f0e0c766cc8e9f020705dc081431185b6017c05a8311063a3d8c29183491ec210442dd83ad03f6086445b83f71d190c7602f80b506420cc42068a6d06921e9c18e834184ba437a190c331081a02d41a483211d3e3a7412e84ac8643148c05a873b0776284c10c8ad515c60eb40b889990a1e16ec09c813f0276093c0a881d514722e2a188c2db016a017c2f68349062207c41b187a707ee0dc418e41f18a4607c40f989dc863b000c6604311816a17b474b42db85b602d402f889f05fb148c10c822d15a90b6e02f80b505b60d240f28f8f1eb23e342068a6d04ba1a4c15a90df02e22b5474941e58692148c3f089170702143c50e83ad087e0864119842103ca3734266831106850b6e16b82da85f71bec02742db8bda1c2465a42d78692148c3f089170702143c50e83ad087e08640f9842085a73dfc1178f78858314a42e2912f04fe21141048b7304cb0abc3ee40fb9d22000c65940b988be05d412e8493056a032429e87230d321a5c1b2870521da028c0528a3b01720f4c00780fa84a3135c05a826508863dd47c08f7308be09447ab85d11efe1a4c158809f0582018c1a7842305b60dc2160c6e91d210ac60c587470a1e300a128c45f1c2e094477c825d069235140628f7e84cb135c05a826509ae02d4213844284cb110c7ab8f751c2e3e041a48f7f1a8a094477c825d08c60312128ccb30bda21b2125d1090ff108c60d68f84816b02d43d242238a4608c40e083bc804f02d402f80270446092c23a812c8497370c0058f468447148c7c28535117206b6291848b034b1b0c1ac82d903e206bc60b82d282d3148c31b84810e720df42ff8b6109660bf416b8484825b36ec0008cac816b009c02f80b50a6e1e24071cb291e9502d6071884901c610cc07180b500be009c20b840d025a034c7a58b0f02b7001465f412d85f632e2071cf6b004e017c0718119973e24ec20840e380be009c2918225073602d416080cb86ee3e1205accb9016a00147a540b59972)) (q (ReplayFast.packedGroup 6 0x7dc01d840d11f6027c014851d1eee037c04b405780522e0c01d80791eee09440d38b830432417c28b80571da2000c68040579706084c10c851d032e18a40f783f706e20d8c28a8045008207a44a489e900ae41da0f7cb8304323b2a0d3c21901e33b4c0018d02805300ec03c8f77012e00a420688fb034e3942014c09701e200ec03c85ed20be117c2118ecb20e20fdc0018cfd116e00a40f781fb049e2bda0f7c69307ee22dc03581fb077903c601d80791eee025c0788e551cb238fc59e8b3b1c9a21ac349825908be231c3ae8b190c92145c702836d06ca0fc43e384a921f61c14206849b0145069e18a8d6881e3025c01d80791eee40d40f0825903921cd439889c318421c7c82f867708be0ce4427906c81bf0c546ad80a1805a078428a8a830872038c512870521da1cc461e81ef055e028c05283c10e3e29e4012806f0c921f2c38880de812f01e4839408b84b243fc39a87311386308438f8339066e0d8c17a88ad1ef101e601d80f1012e0d2429080dd00f2022c7ad900d1c6a407c7fc80e30e6a270c00881051d6244b480d408b807601e407880970a4203741a485f11072022c5c1912d03f6069c1da80a11c12000c64041a780223b82045c3490be242b40458e5d1cd6390c1db81048117022c050c465062a3574232825d01c62a0c00887310e0a270c610871f014a27bc09c882f0c91022e81f81e10142175203cc0f10076025c29080dd0692022c26b83e70a4240a480781a71c7638bc03c85b510b5069e064873501c63fea064c9c321da19d44f7408b812e0d24078803b0a42037426b808b170644b40fd80c9034e0fec10f80111c05087e2318315002234d20d3c463034e39043088e06834f118c18a80111a71032606483fb067503260088eda811700ec078809709ae148406e81a7043e0fec1a48325019205c40458604843f397c2318315000e316a0d3d09506920fec0038cf2812f025c80c803b01e2025c2068839210e0e447338465062a001c62e415586d217da050c1571ae5025e078803b0142135c2068155032e2e0c807902703f614741f980970f6e08643b1913b0bfa1a440d3838f06c627a45cf41a780223af20aad00f204e2d141b49022812f07ec04b40a1807603c404f84d7050a055428e80dd170608644ea82130a3a065c0468383084602840d3823707ea087a11bc25d08c227cc4ec87b7141e199487083630eca1a4441782f513d21e420d3cd2700063bca050c46103f615941f98b4501421edc50788a106c60d9c3b18765227630842fe85fb0a2e1a4435b82c5087608dc2cb862b153e1ec43de828f0fb217d434e81a714550e0e28e838282ab00ec07884d7073a1034016810f02aa001c68b415588c20fcc5a287b706d21d943808c210e3e145c28a83e904ba199409c8a2b0c8e028c34a815502a6128433c43e9800e34921cecf2d073a42947318463062a35e21cec3e908c6097448580071a0d0a161f7851d073a037204bc46107e62d143db83630ec644ec2fe809705090e7628e839d07f6101c1f98b450a2a001c1b18ceb19e6149c1fe43fb9506270c876867511cd0fbe1f7840d07f60fe61fc8407800e33c21fdc3fb1506270c43380071a450fee1f98afb15050fe65a2832586d20c921f7cf2d073b0e741f780071a110fbe1f98a8321da17e41f4c0071a150e760038ce686270fcc22a40f18626135c078839d07cf44b400885170a2a3ae402e8eb487a700440038c8c877b023409183ad114e064c4c0431381e200ec1ce8349225a0c4c2ef43b5a11640fc3b68d7286272e0c0fd801106e60b441898ec2874b000c687439d81e2094426b801107390e7e06688ce873b17b428e8517000e18f43c683998a2a32621c1c01110a61e3428a8ed681e303c41c185de8723001c68740f1811203c21c1c38301120e360088007192d0e0e01d80f106e60b44008838306d2001c64d4383871e087a078c0e10076031e06380f116650c4e22f90ff219e1cd418989c886e700440038c928677004476342d1800e0044650425193aa14740cb8373090900ee0568251026600ec16842518076135c12883b50301094601d8251076a2e7a128c2510076135c1a4851506760e0c1c683b520990e36231801104b22a0c38290ed014a17e400380cd07da0e7c64b4383876a3cc219dc3b521750c960038cec862b055c3794251807602b4128813305a30ed43ce425184a200ec1da8304855b001c68f425180760ed405684d7033a135c12882a78a2a42e2128c03b09ae0fcc28a868f173e123c85d40e383c21d4201dc0e3007617b40dac9251d9504ce1288f7a81c700ec2f680e30a560d24056829905c20d644b4858d026611b42dd8b7906fa0c9442685e70cd2177c4b48363053211440088ee5036a087e0038c9e836b0c543a7871f0c863baa071c20f09ad015e1fd866c807702b402b803b20d902b628e80e2807706d4295803b0a4224642c6403b836a14ac170835912d216340998b7906fa112c0568b8f06f200ec5a641b580ae135c0cec5152169038e1c28197033a301a056cc290aa1015e0da856500fa015c08a858d0f25015e0da813309de13dc02b80e30aca02b41ac89690b1a0de45bc830d109a2d345c7803b83de0b9c11c8241007605ca056c79d00f9015e07080ad08ee06d42b280e300fa022409982d109fe087c35781730676) (ReplayFast.packedGroup 6 0x194045c2110a5a01e628a879d00ef00447714065804a019400a8331006e01c6261850b0e2a093c038907100223ba2038c45f0fa2437c765406b8a2a42ea032c015004a0cc401b802985a241ca012c07d002a00a4012805b842214b43654025802a009401480370986142c38a8057849e424c82f904106663b5201bc18b05261b6a014c01b0029009600a801b2129005600a8e67002a40640148727002a42a40148727004a01c400a807d00ae103404f85230692023c01b805b08ca0c546c0846504ba1a4c2fb88cd06c615ac0b88a1d15862664546405b80b60e94770405b8a462b5410c8b170306196c43c40578bda011e68680031db900de03890868063078425e4025805200541cd9046802b00a4393803100e2016c20680151c6e0d24291802508c239e412e873b0e0e0eec0528139019a05c456a8037095a38341fb8a6713e500de7078003190d00967318e611cca1a4c23182b5068205c456a8e06802b00a4018807100b6103404f85230e4e0d240478057004a011c8148015006e3adc0018cdc806f148c56a8219162e060c32d851720590056230852314260d2400a80371d76000c670403788c2148c3498eb307ee22dc55e806b012222a200ac3490a462b5410c8b1703062b8c32d81670a2e01dc81780370d26210c454801519bd011e1a49011202a405c28b90130b760eb40fd821905f63aba012c10f081a0d243938523005a0194230804704ba10c418a873b02b2054c38383bb014a028c09c817105862b5428b807902fa1ca451a80250c8e1f1c8768d3d00de1eda03cc5230e760eec09c825d095a34fc03786650ada27ca023c40d0e4e0194460852315aa086458b81710306196c28b873b0776011c6c7406586920194231831500f234e404583410006341a045c0031a1101e612e84630692148c56a8219162e05c40c1865b02721c8428b87c5214227ec84e406580f2148c56a8219162e060c32d85172145016e014803100ae016c2f6807106920194045808d0bda382a045c523110607c428a83870a2e0bfa032c5ed02f1016e018802900ae016c2f6834900ca022c046c00303e20d8c1b883f71a2d022e2f6834908be1c9c291888303e2088c1b1838706e20ce421a83ed0eae06bc5308515065a0c1c1818ee50a463ba47718ee70aea1a140b88563151a06e43064065917e17b4775405b80e202f42f68ed48063015c01480310116103404f81e50c7e016c0e081a706ee05e202dc221050618fc0798523011a07dc2068727014205cc24c822105061ac42f885232082037c12e873b14f622344bc8707077601940518139105e016c5ad40df99e6000c76340a181be07dc206852306ee02820f2c08b03ee00c404f8029081a015c3938523011e07940f48e2f1c8e39247208e4b051612b20f4c2271c66398c7308e6504ae29220f2c40d03ca3fec24c9055062a357a0f2c5230e4e023c0fb840d044e0284808901514e6405a050c1e10baa055c6bd825708c602820e0cc7b0006380a0d3cc79000638020bccc7f0006381a0b9ccd700063ab206fc055201d022e045808901be10b476140df805200c4045808900ae015476a80bd8006341203cc0791a15022e01880290a46220c04580290a4628741c380bd164a13dc60b8483061a070425940bd943a06bc291888301c22c5c0b984e905e20e840bc83270e560c32045c32d01160c5c0cc837881171abc0f8407980063b6a018c0290702287401887df00f218fc14182da80f300a41c08a1d00621f7c291860300ae1c9c045880f0a46245c1f680791c8e3924725848f1c2101e629189170d8a143c1c0860300f1022e2918603173e148c48b83810d8a143c3018079070228742918603060e0d0c28a84511e42416c18a8d6080f30fb450e8309060e0d0c22887750782129c876878515061e6a018c0290062148c48b8381017a287202bc0290e4e148c03e8f5f1f5a387402b80711f12117c03c840d04ba1cec38390f51a9501e639385ed1d3601ce0018cba80e30b5c0f2405780521c9c03e8f5f0a463db402b8f8919760ddc06e800304523a6a02bc7271eda3eb47af85230702245c50e83ed00ae3c0c05e803080af17e422a876503f630844648b5c80630e040f88381083100a603c8029069200c47ba90692002393c02b90328077038c32090f4806301e4801803b00f200a41a48521011617c4039840d013e23ec0fb86e3034e037c72d8e3f167a2cec54189c70e0a270c87680a3014a27bc3da9117093e13241cb842b006201c43b68d3281bf0d2429080df207a07842ea81571ae1069e8318e4d014240c2039c03b00f200a41a4852101160224039409780063392039c0731c0a000c63e4073869214840f48123024205c4092905f043e069c1a48097008e07bc39181e121da3afc0398b6c843f0484092812302e240f40f08d7103df055c475804683d307ec0788097034f34dc0018c58812f0d243b6903481173e047ab81331ee63d945c1845f03f6022a014c0790052419202bc1e104b22c740ab8d66805301e4801807900763ddc01481971706015c20688fb012e08640d38e591cb6393470283f703d1069e5c18219081a065c28b81a7062a359469b81e907ee35ba0f4c25d13e62c1c87041a78a3a42143c6851520f5025e03c803b00ae10340148b8303f6025c71f854b1c99025e03c80570dc6)))) (q (q (q (ReplayFast.packedGroup 6 0x32ec1178fab0006022474d4027802a009c0158057005a00a441e402d80ee00ae01680270056005429b8211005201b2016c015004e00ac016802900bf20047bb402d87e6009c015801500be062c176840d09ae00a4016810f0a2e424447e86668053062c29b871504ee09ac014890306d61434598867b12ba17a405c811a80bf009c00a8293005608d429b86510e2900ae00a80270a6e0844015805f011500ae013802b00e61e74013802b1eee01ce0c5801505da1034149808309ad00ae01380150a6e08440158073011741e428a8f7e80e7005429b821100bf0a9c26b402b804e024400a84d70f260fcc0c5853702962cc448189f500820dd4176871504ee19cc52280ed06d614340a8824f0422161c0b782f715e22bac89381fb078a2d343a28625069617ec3d687af000e1b7c39b81cb18ae31ec0158ca6804f009c02f809b00e6005202fc05f00ae005404d8027011620f204dc07700bf0054013805f013601ce28e85c50ecd017e013807300be005404d808b1001026e03980918f3a017a041c6cb121e0672039c027002a020c28e85c50ece01ca041c02700be005403980830692022c036808b06920fcc28b8859217a0da44f982c10819022e294834921a617142d880190cf60bc45c985e9039e02e45754083802a1fac05e4073841e017a013c0730106009c7b480150a3a2adc3754027810601cc0138f5b0a3a005455b8618804f020c0cb8015011602440418073004e2e0c0fd851d002a2adc128840d04ae1d040ab881e812301cc7c8408b8b7a14743b3808a8107024429080150b7a2ce4041409180e6411c039906500e64064013807300ae020c41e80150136103412b800718ba00c4640408380e601de0c0805680e701cc04180770ff214741ea801480ef01cc81a802700e6020c03b80910186145c0038cee81870054294811501360fe4206409180e6009c820408b8a5e0242041c07310ba01de26b8f6480e7009c03b840d010601cc7bb900308c2095c5418705138643b405284bb11ce0efc066834b06c60f440db830c8107009c03b840d00e63dcc7ff82571aca00c47264077802a01dc04582510a3a065c31489d5170614a42de82210b261a84041408b80ee0054084801500e601dc050809b100101de0398027002a030c0cb852f0122147403b808b156e1fea03bc0771ee5030e039879d014301f47bd408b85a63d5a039c02709ae01cc04580a1081a0fec2088015081a0fec23080d103c238da041c5a7153e09e404140a180e60054084825100e6135c05080bd8a2e028e0038d148143005404dc67b003216dc294830b0202245447b8479037a059412982e504da15f2045c027000e3412039c4d7004e005403981970a5e022c048c6a113fd022e28e8251081a022c1fd8ab70b11022e28e80778a2e145455b909880e72e7c01384d700e6022c044851500ed01ce01384d700e6022e20683fb0d9501ce01384d701160a9c00a822f00e6114400882f31dc502363a081571b05022e01386cb09ad01ce11783f306020da40038d1a804f01cc19880ad004e005404587f90fd62172045c08b0fd6083c3ce408b89ba104440d87da80f3026c06180f880e70cc40568027002a01cc34787eb0f4101ce19880ad004e005432980e109020a6403c402789ae009c7bd40718d7622b2032c2590da5016e1cd8f6880af135c7ba4037899e07ca014c249047e046a00dc5170c7900560148015004a0a4c01b801b19da000c762401b806e00540c5802500360aec014829300b6015402b8e6080b70a4c09b802d00e608f201bc037002a009400d807d0a06217201bc07d002a009400d802908fe062c15d803680af00a400a80250036062c5ae81fb151a049429182bb03c21f9c3968717021a05440a385530ace00de02a805a8053005401283ff003500960c582b10dd20094285850d0e2a052c598826f0ce606ec14682090652046a012c6e90562062c55191450c52084c0d984fd051a143c13181db0556051a00dc0150526015c00d8065004a10340478541103a1504438854100e21b42012c015006e006c0328293004a00a472a80111c1900a6149808d00ae022c10885210a5a00a406e408da0720044762408b811641fc47d840d210224c4766408b8116103423180e30e6a43b40648501213d022e0088ef0806f005400d80650526015c307808f0a82037401b881d0a821b440388e4f1cde39742718e6c80e32a8c0fd81e1038e145439a9067216242244e18104806f005400d808f154607ec14980650a8203743078057004a21d40148e551cfa0c4c73d4029954607ec14987e70a2a1cd483a90970192432200dc0290036177c832401b802a0a4c012805700360844296819c803700541498029004a006c01b84c30a161c54127908f217e413c772845f1201015e26b8132806f00540128293218100a600a8447006d009603e8015004a015c014808d002a01f40458070811b01942068057011a023e0c5850b057d023655181fb228a150428a860f0316023481b839f114902363e882ac805301f401480570c1e0194206851501d6432c487907a80af01942069095011e015c10885210a5a2a8c0fd85152086418422b8ed680af14540468057125d023e03290950c1e0194206851501d6023684d90430dde4182032c18b0a7209d40b5402580fa00540128331006e) (ReplayFast.packedGroup 6 0x4dc05e8223019200243fa40bd85fa00aa04dc2230a4603245cf852300562c042dd82230a4603243c9405780ae026c572802a80af02f40158057020e04343ce905f009a41b2086c0571001041e400900304fa2b3c2f1879c80af00ac2e285231672015a05ec02b155a02f4083810b8cf601e2083c0bd1172148c3ce40bd8f2602f4400407981f21dac03c41058a2a39c2080c4910a3a25a41e785a70b02183207ac48d08dd03b6205807281d7001c63440d18a3a1b02066c2590199028e0038c6280ab0034051402b80aa00ac051c00718dd0156006802b80aa110c02a87ef00aa01f4068839b014600ac36680df0e461cd407a819e81bf117c4e190ed0fe60ce2015c02b00aa150a068c055019612e43fe40cb80fa028e0518dca811f1c0c50b80ca80ab01540478de88077118c12d803a819b1c8c39a81c9021604f2042c533031a252c2d780850552053a047c09900ab023c02a8de6811f01540008ce880ab00ac04780cd00aa37aa065d0eb0195033625c85230446032440240cb84b6118c2fc865d0395023e0658001011d032e01585150002148c25c82231a220326295835905b203e42ed87488057032401587ee8193032401590348193032449d802b10b9032601587f8817b14a429181a4809b14a41b781770d66054458f804d0e3a0d2c530857311ed026e55c8800805700ac6f4802b013102061ac8738805700ac04d8dc7010224ec02a883e8103043c28b85151bde37f406980808137026c29a83310a4622e4118409b8056026c25c8523026e22e40b48223017a07ec0648151105a041a064c5170e82095c6dc402b81360324015879e811f0154682402b811e24ec01540c982d204dc25c80bd03f6148c45c8535035a000406485171a4103260bb85f304ae32aa05ec523045a2d7204dc09b206a026c08c85230a6e092a04dc09b017a04647ab40bd817a110a061c07d1c3902f603e85230a6e2f9c0a48f9e8147000465d409b81360464801409b8a6e026c29180a322120dfc3c940a38136148c29b9109011d026e6f48099800233e2048c46103cd023e02a885880ef00240018c6a80e3005401486010c0a01dc01484d70022005430085210b7e2ce403840778052135c0478015005214840488541002201da048c60107a5023e0478259002a1804008800718a200c4639408f802a180416840778c0201c60038398805300540178071206a135c0388029002a01dc35287f880ef2174038c077005201c40488331002a2b7c1978293005e023c35288010141024603b802900e2135c00a833115be0cbc28b808f0d4a028a047c18b0f7609dc127853702962cc400a8adf13ea05bc522867315e22bac06681fb00ea1efc3254071802a00bc047903500e2023e0148015011602440478015005e400a047c0910132145403b8029012202641988015011e0cbc541870504ae00bc28b906f005e1a9406c8e53118a35aa04cc015005e0282048c07706620054014808f065e135c003851701221a9468a40918a2a145c68e8cdb01b22a0c12b8c61190a114404c408f802a02360178b7d177e221c21e842509aa07ca014c029002a00bc81a802900e3001c6744029802a00a403b833100e200bc05e879c80e301c404681430719023600a80770662023c261862706d62a8c07682330a1e2c9a038c071012200545cf86b9082101c603b8091170607ec28e802906620054128832f1506095c0e589c30e62308438f808d0d7201c41d5408d8ffe095c046409180ee00a419880150122026c05ec02f100202f40da409b812201dc04d8331002a104405e83d2813700a404d80c3000e320a061c25903c212f40038c5e8137001c68c4091805201dc1988015011314ec3c985b9010702242884029802a00bc0148293004d00a60418077066200540148b830d7207ec128832f0ef6072c39a87311386308438f84110a3a3e94038c46500e1020e03b8331002a00bc01382510f9a122a03bc01500ee020c048809b0d4a216204dc01500ee020c04d409180ee020c820801500ee020c0618015005e216404840c3805e16e406c83e505c6114426680bd084a11042f585e703be19a434386d70472090408d818b201e425412c86470f921cdc0e440bd81b20b8c26683e508061f3426580e106062d243bf40b981c202aa041c015091a0054056844880ef01dc00a802f0a2e135c028407780ee005401780830ff6005401780830a2a001c68e408389ae3df203bc0b900ee020c36540b980ee020c00a809b805e024626b8f72811714745b24083891a005203bc077010602b47c240898b720f941e583e509961e0c1224083805201de365801500ee16e41f283570dea091431789c480ef00542dc851100e70f942dc80d905c60cf43c2830d15ba0abc21f82ef0c6a2d4a014c015005e009e26b80a0802b00540148529004e148c2eb8015004e148c0148ba3005201dc00a802700e624ec11387f880ef0054013852300e600a449d822510b101ce0138727005b01f47cf4029860a00540138459005200b442e852300af1d0c28a85170572000c771402d802a009c22c80290a460894015c0550d9500a601480270e4e0054015812b00fa3db2015c0270e4e0054291822500fa3e9c7c48f5f045e3eaa014c015004e148c112802901ba032c5cf4029802a009c29182250e4e01f47d38f891ebe)) (q (ReplayFast.packedGroup 6 0x16e43e680370291059e1ee830c80d3119418a4063800a01a465c40378d4e038401b846b10be0f0c318403982ce05bc01c8063004e0d5c0a489c10e7e0f740ae859e82cf059c0b9c03505ba009a0b7c3e5138205220b3c167029105a62df85cf02be182c0f68add0bcd059e4e084150c121cfc18c4039807205220adc0051979055613982151f5d054e59984f70331052e009800f1da504ce009800518f904460098110825b14c409980bb180e05342528b09025905260098b96828f004c5d8414388c63cb20a0c0e7007904f6002800f194104e661980e1189904d61bd81871292010a099c385180e02ec06886ae826300bc1c482a5072a04ac0f98bfa82570384152838910c1048e2958123068904a635783af0a91048e1aa86ae8243002c0028c70823b011401e83a905790466009800519e904460028d02821b002c0028c6c81df002c077410380f20ec4178868a8203076454a81da81df004c40140e5971a282a06fc50b0cad016e017805a81a313fc30f40cf805e1af2065c52911ed032600a8fd8816300bc5794077802201da057c5b5041902862178054813b00547a4407180e20152014c02900a9005600a8054810714cc2dc80d70105026e2dd86a8813312e416c86890b5a01e4178896e811716ac1e7408988be10d202bc40b00ad0146028806b8b7e00bc05780a080c714c42df896a80af16e41f280d90a220d4c1ab86f503a20b8a02ac06300ae0152031c047005e009c01581fd00d600ac28e804700c61ee42e380d10b8e2e3428e8b9d1f0e04f40d8406380d600ac023808b066214745ce813d00c501ae01580470262171c5c680d10a3a2e740a080638b8e2e342454055808e371c02a80471f210156035804700aa00347bf405580d60224023802b00aa026c556851d0012026410c809d024204d412384e9040e03941f68c290e960c341a5800d1f021b3c7b940558056011c044806b00c62ab428e80550132086404e8121024604d412381d681333a4474f854d1d25018e04c806b00c6108c023834f01121474015809b081a29b404f80cf131a03bc17382e90426047204dc09900d6015604480470056015404d848a8133022428e87b9005501ae0238f910056011c04480990a3a12e400480b100d612e47c287690432027456a8ae302e204d412081d5049e04fc391800101be3302058c5c516721d0c0c440898196011e094802b008e022428e8b9d0b8e2e3406480d1028202c442340c9819200ac02380890a3a2e742e38b8d0162052c01580470b8e034404440c9808e022c044c0c90056011c058810d0202052408181370112028c2e38b9d043212c4095850b0b9e05b40548a4f01b229a43c781f90ac203de17b8c3e8113011c06480f7020204dc04441038292040407b810d019202c40238103065e36ac6d48da102aa36b2086c0110291040602380b110c503de058802b008e040440240c98162011c0158147019214745ce8d9d021a046408840c98162032407b8de3016200ac02385c70a0a054a07bc1470162378c058802b008e141443440c9828e02c4023802b08f603dc0a18139019204cc6ce40c9819213043878dad1b5634a46cb8451049e03146c841478162011c017814702b600446f0415b8056011c2e38b8d0202018c0588153913a008c09e883a820311ec0804111804604420a5c13d108d052602380b10285051e0588804828700bc6f44141805e0f8c06c82e308e6109427f8445162904f6017813c823b065408e413183fa00aa088c51d173a171c017818d0a6604445688a3f0b462f4c2688254822300bc09881110d7904f606c8ad105c504e6015813902663ada09cc101019203d477785131dd904a601581fd008d02c600680b0820300bc3cc40b1808e00ac058851d005e040208cc51d09e6046437840b1808e00ac05881fd005e41c2058c047005e41b409e81390056011c01780b120e604a480141038056306c09540b1808e00ac0a081030161050609c8331008e0cbc1b7813d005617c41ad8009005e068c2828ed30d2611945558ad10a2e0b8c76740b18b8e09ec4e7845d089e25ec1a680b0827b011c017887e82730024023802f20be011c0178ecb026719fc015412b84321982092c02f20bd04660c6816b03a60342064c5390dee0322083c5bb1601032610c80c90a1a2ba425881070232090408d411982060864528810709fa046a064c1030432048c09081d7093a294406441158a721dc2086c18d0a66300a081c32104f6040a083c21909ca090c0eb40558b760342023c055008d040e10c81210282048a05ecd110f1a345204cc3490046086a023c0471bd2011c04c8523005620ec3c688048133011c04c80bd096d02660158523100a1e5441d40478132011c28e802b020320043c6879c81371474015878d0201026602380090a3a00ac28b809915aa061414a82190cb6000468a40998fe21e343fa406b973e1e342084057869200aa023c09900560d2404d805700d6040c05e80468207040c0008d16820702f408180091dc9040e0048ed51dd6040c759406b805601ac0c085230f2a20f2035c523005601ac153879500d901ae083809b0a46015c015806b0f2a145c42c83ab0fe20c7485e406b820e1b2c035819d063a1fd2083c52300562b540ad821902fe075c24b8ae28137015c04d40c989ca2b6204dc09b0a46) (ReplayFast.packedGroup 6 0x3c40f680eb0c722b743c289c1149e05a42f386070a2215bc298833f00ce18ec263404b805e012c205879d0955012e02580ab87ca293c51f84cd01d618e401787cd0faa12241e38b34809700bc0e2811107ca012c4e081c5005e400c0318cc500063a82025c3e5149e03c40f68c2b0b720b1c51f804b0b9e281c03a80aa80970f9451f85b90f0a19a407881eb149e114426680eb005e093c02580a902ee1114186834b0c8e1f1c4e1833682ef25cc21241119fa2018c7ff40f187ca28fc2dc85eb1322110411f860b0c6903ae075811105a200bc0784111822203ac1f289c1028a00a40c780570f9904460888feb01d704440bb80eb005e015414b4177891a1a941f28bbf0b7200bc06c83cb0efa1034228847102ee114c07e85cd008227040bc8fd102fe05f426f4177805e03642388451091a0f945df840d0efa1a9418681ab05f2173402089c102f23f440bb817f9f8e354471186bf1e8905de24683e5061a1df435281ab01b20be40208bbf08e217344e0817902ee05f600381e282f300a40c185b082ef00bc013819709bd04460888013005e00d47bb4111805e04420bac0631ea903a64e190ed145d02ce23980e9016504e6069822682071cec1dd8614813314ac2058099081614ac1ac835716820b841e78303020604e20b7c40b0ebd05663358159102104f634f8191027905ae0108092829f0a344ae865a81eb053c3d280eb005e20ec6f4802f05c6036407a84cd02c610040b38489166a1f520b3c2e307ca16e444e827b02d1058e17183e50b721e143e68ab5139e09ec2ca414f838a01546ea80631bc5026604c835912d20f3c1d3808881d701540a740a381d6378203bc0770146367a0a7cdd5029b00d43d240ad815a01520a5c69b080600ca09ec13d03762afa0a2c145002a180401441458bda01520a1c0bb0f7104f650a8beb157d04e61ac8166816f02dc2e581630a1205aa05bca41016e2a0200bc5cb029e005c0ed412d80aa08440128028824301f47a640338b8600cc1e5411d802a3d02071c0bb156d02f60028cc102420984002810f017a038a08cc1c500c5038e00284b91a1604f4679876f044d02f60e28cd500c6338a043c32b010d02ee05e8013017502f628d8cf9000a02ee28d851d1f8a147405e40a7832244cc05383850176053437040a7980e0e1405d81910d3e19642cb80410aae19f2050c1c5004224241134009801a00247504089868e2ff41a2402b8b160d1a010c021011200ac2908aa3002a0284017818b00e21fec2908629002a16fc1f282e30c1a182c17886c881133ef401080e1005e147c3d4806101123f6c425837f1fa6333c0698ff1000600041a88ea71bb2116c78a408981c200843d4806101c60e6c06980a70232331c63b8c6719a233541b78088814f018406980a70a2e0e6c28f8fd51fe633441a8840d0006116c75441198a2e00046ed40e38f520084070851f06fd03867e280bd800e332a010c02100523ef2010c0bd005200841138fd0804300a47f480291f8a00a407080bd00523f440148021018f0044752402186d200a405e85150a2e04740068021018e3f747f687d1168a14b41408ff2818f145c28a800d0042046439a8369018e16dc0a2840d168a18ca063c0c7000e038a08cc9c306d204642db8145081a219c3194119818e204c19c40219bb60da408c8dd71ba600845a2840c823b00a428b811d025a145c09c87c70e6a145417180d908a2050c12781c913f6077c0f088291c59050e0038ccd0a5a1a9413480e28273048c096c00719a1048e4e18369160a036208ec029001a001c63341199bba1f446e940bd80523ef405e80290f5102f605e80ed84be13d205ec0bd0191038e63b8cd501c6329205ec029017a036e19582e105b2161c3af40bd8052036c1dc853905c225a41ac839309f21dac1a980bd079e156c29285da81b700a406d8fc901c3001c66740db805203843f580db000e22d2070c02901c23f340038cd281c300a47e2829908a20fcc00883c1000e1d8c66a8c8b14c21bbc06f83db1e15037e29c812301c20d8c871811c81b7145c7e540bd86b213fc3b5835301960faa057c32b0132021e170858705b101a603185190b821d9c5cf406390ae018c5948039000a021c40385150a2e317c0ab80351a2634646418d151a2243941758723001e34144e190ed192e01a406d911716da082c655834b07a20fb418683110f85021e28a8517000a146c05e4063879200e607780630072021c57a80df002603b40ab8035015e00140888cfd1a0205d4872871d0a2a298467d89e70ae902be01a80ae81db00d40878c590a2e14540018d6d1ad634dc2dd852b025a0f6204ac0950271037e0098e51006a35a400281490232044406380691951035e22f8142818f038406340af825a0522043c0af01ae04dc23a81490b82021c10e829b07c207b459f8289158e253c2a240d788ea04dc0a48087053603b40bc40af8296035c01a80af0b8204dc0a48087043a0a6c1f081ed167e0a24563894f0129035e01382dd01ae170409b8895010e087414d81ed07c2037c1448951158d052e09b816f02ee00d40a58087053605e615188d4829700d4009800f0afe052c7648d3700d238120bbc0270b8214643b384da82df0524076c0870536038415187ec80c7004c81a403980c600e457a803502de03b402b416f806a))) (q (q (ReplayFast.packedGroup 6 0x3402a8025002a00bc0428021004d003601b80a1012200340038dd5195a01a409e802080a7001c62a40378ebe00dc7f580a10062024418780e3012900de050803101561d7c048830f006e3f4431c800d1baa025429980bb22660644598828705920b3c166859b06c60dc41f6807f1212014a050c0ab006e3f440118feb08be03146ea800d012302fc0558037017210347e88fc5018e14cc05d82611baa024405085110b76000466140919fce000463b809118a9031e0638dd50002332a063c0bf015600dc05c840d00423f4423080231fd60316415875f002f14b42dd801705ce0bdc17790fd03d6196c0a7824f047e19a42f583d10eb102fe05f8fc481733f1405c80bf8f4a098409040b9817e02e47e2802104c2375400081e2817f00dc7e280b91fa200841308dd50002330c11380610ebd02e641583210f2a1d7a055c031019102a613d8321007e29ac05c838707ad028e1058016812f001c6614037806e028c0548fe2806f028c01b809701463f62054c097019205bc051c5390259025e04b83b90029025e04b8fbd0146145c7f383b9020e02ec4158089822a16ec0118539015e0d6414c802b09f2128c3428089220a005a04bc0a30772071401080a71baa12e404b40a387721e940538120812f14e40968296812b00540b5408d803a178a041c5b711450206014831a80f700bc7e240778012136a035c06b005101ce2b48ae680db119406240578f1e0164527404d813a00bc7a2403f805e03540f9831f06460ecc2c2401d807e015c00e8049010201347e8806d044e0382036c01d009201347de4057809a00740248f4a809b00d403e8837006a053400e8adb02ea00d470d803f01c601b402b804d01c600d40a6815b03fe01cc4e883ed072a3dda039c4951ee9019e01a8f84809b004c01f801d009214a4187875f01c61494884403f803a012416e803f029a37543d280811fa23f94010875f009a3ed201fc0d3003a012416e803f004e00d47e2403f85ba135c01a85bd16720074024806700320c2c48a80cb037a446403d803f00820084073819a80cf007402484d7006a1d7a02bc01d009200bc004804b011a05cc3af404b829a00c2024c1090051007600e820500290076422912f047214a413f85c51672050c132801d0c26197a01bc0090f9d00c63af80098062015c01b804b00e600240338fba8013002402b82e301d618e42dc83e500921f5428383cc809301cc018800906960b8c01b804b005e036422883370eaa1b74041840300920d7406887a500ee353c6618dd502b22a9a03bc031006e012c01780631fea00346ef40738062012c0178071206900c601b802f00e600c404a814900ee3ec204ac03100e6002402b82e3006e03ac31c85b9005e103c20180d9115e0a7c2448129052e028a018c0730012015c17180eb0c7216e40178031081e100c06c88af053e122409480ef01e100c6017807301d6096401880778292031a018c02f006220d47a2407381d600dc02583e5005e01c401489c12006096407d8031805e01cc63e803118b101ce03980031c0901ce0f084bd000634da004c2e3006e012c07585b907ca00bc06c830d08a213340048071005201544e0807307c6443c07e804102e201dc8018259027e1de43904077812e3afa004c2e301b213341f2830d087e00bc004842500ae03ac31c84cb221e1f3407e8549017e0f9406c800901d618e402b87cd05c60c3488784cd087e00bc21284cb01fa1524078400985c60f9418680d9099a114401b804b01d616e401789c100e60f8c3a980fd010605247da82590ef21c840048077101a19da041c1490c0a3ee2039c2e307ca0c3421f80d9099a025402bc2e301d618e41f2802f08160d5c2b780570a62020c06c830d0ea6133401380fd00e627042e68047098d020e075863900ae16e41f2833d0799019e0318ff6806f00dc03380a9009600bc014816a806f019c05485b907ca00bc04282e3015603642668083061a10fc212803701e337540068fc481070b8c05485b907ca1e1406c84cd01d618e404184cb010a0d740d483030d3e100c263406785c603ac31c8067010616e405483e50f0a132c06c84cd017e44cc34f8191175e06a42aa87530b2d02fe009802f0fad02ae07586390a66015c05487cc80cf043c07880ab0b720f941e5840f01b202a40758639005e14943c28b01017e019c56e82a1056602e40d040ab815200bc05540f1821e03c405480eb0c7216e4017852516021f32078c0a90b720f9401783e30ade03641e584cd084a13fc21f830d06c202ae292861a8153012c1f2802f13822424013814900410256075863907ca00bc06c87e914a9019e07586390f020362027c52d0d0e1012025c0eb0c72012c02782cb02ce02aa027c04b01e207ac0f683e5147e03ac31c85b90f0a132c346840b09d6058a025c3e501e207b451f80eb0c7216e4017804b06921e14265868d081602ac0a281b507ca28fc0258349099603ac31c80f103da16e43c2868d081602ac52784cd005e1ae40a2842509fe0e2c02a8c2b058e17940c180450152173c0fd83ed06e6004477281230f5a013c774404b80ce102c055804b01e207ac0f683e5147e003407a811108060252088c04b00d3004c063406787ca03c40f68a3f038a03ac31c85b915ba179c3c286070a22019c29d80691055019e1f28a3f0b72) (ReplayFast.packedGroup 6 0x640468031081a0f4412789ed03be1bf2008cfd10042055c31c8315081a332c000801100662db41f6803900063a9201cc00903321c6c0a940339fa21d946108335000604ec19c85b31d4900ae7e8846108be00ac20640318cf62d7c041402f80120322014c009002a11d441580e30215001e0138097004e00a47e8802f004e001c63b402f83c214540038c55199a12f414c8259154a12047f54029804e00a400486328053009c0148052805700747f54029804e0cc47de802b1fd60fec014840c8057117c0328723138643b43fb8338805300743d4402780121f0400a8fc4804b0024053800a804300347da401f817a3eb200dc0150013002403b4011808e3752004c009004e00442e38029171a006c10c80110b8e007c012899102da13ec5c3803301ee00f200dc0210036135a014c011005204643af4027802200a408c85c7003e00c40b74021804200bc01280110232400a010c07b00560cc40108039081a00ac008815f003e093c01781fd0b8e00245c68027008221ec36987210a2e1f1483e90850402420a020c025005e402c6ab90091c6201b48034039802200bc01c81ed00bd00e603d8009004200440fe801f004a015c0208c4b00aa2a640b2803903060ba40de897f009e2a6c02182b701610106020851d0079010661e81f8807b007c008805714360bdc0fc403980aa047c61e8068804300442e3801f004a008402a803905ee0bbc11d82090cb605944ea8b871322015c50d40398022171c01583310066451c0f6802f00bd00ce00885c700aa17b401081fd005e0a34034803302be00e4022803d016206ec23988cf00aa275408f850b01fe0e2a01cc7a313ee033a019c01100aa00cc2f681fd003e0734059803913aa047c2858049008206ec0e1800914710126008801f005e289c1c5807307461aac51f4039803e004402a803303fa07340598bc30b8e17b40108025005e045c6258a9f037e010401c8be3071500e6008801f005e01cc1d18a3f0f1e158a019c5ed03fa173c57581bf119e01044fb80b0804309c40104031971a0262015c125003e02b404c40298012009420840118052004c00880308053004401580090ebe00bc3f2401180560024017802900e218040088a5c805702d4038806b0169007e0178009003e012401580930026017a015c01f0092016200fc5c316720024028801f006600ac17b8467038a0024012802f082200e43af402b8b862ce40048051003e00cc17b81c507721a8c2948025005e00ac025807500f2052c26c8f570072013203cc35d02ca157a03ac059009700ac2e18b390012014400f80330472077c87e824f04760bdc1dc848d003a19543518529004a00bc5c6811b004e05c4538816506ba03940a5829d079a0f44208802f0a2e18f403a8d6c805700bc02580270a2e00ac017804b004e00d42ce85c316720024028801f006608e40ef90fd049e08ec17b83b9091a007432a80251fce046c50883b102e20c341e89025027e1c7453080751b1a30146bb4075827e1c8c37690dd1ce900ae017802a8097007400480510d4616940a5804f0b862ce42bc857b0b862ce428e80450095016601a8030803f14a44fe82670d0605b4155801f0cbe157430988148067002402885c3167200bc0fc828d02be2644019861700b22e34258802700360024017851700f23b3a039c4f10a8d00ce2e18b390012276c019829d06ba16a454d4059801207e44c8815f00a20a3435185290b8604040a584f106ba16a42ad829d0c9a276c03a85c3167200bc2928135009501462e182e505ce434c0aa821703f20402008c05900220142034c18303260a32028c07300d207140178009005201447be4079800633fa039c00900b200bc00187e280d301a402c801100f501a6007805980b201a40e2807080d301a402cc02f1d95013e3d180f28057002402f402580fe00340178af50a2e00bc004906e8017003423a8085001602bc013400b810a0034051802500b2002c0098a5c8017021400585390056013c27f85ab010a002c015804f09de13fc40b88ef001a028c0398059021e14e407c829912d20d6415e855f06fa05843ba884d089a14940978081086e08ac2ee824d0a120504146404f902e0f7c0ae8477143d00ae0428059017200ac03c80f8805714e400684750d0a013c0154079810a14e40068475017202842d54059810a002c05b82ef001a11d407682990112016403c4073810a01cc0054025810a002c0128073801a14e4051847512d20b841ba8429011625a41ba83590a7222c45bc82df061a29542af843f089605845a680730c39009601280b981da0212012c025010a002c05180b9001a028c002801319f902e60f0800d08ea0a6422880b903fe00140e3872f0e6a298438290ed028e004c1e08c591a060fdc2cc8c9101be32a205cc07f20e1028e0068475015d002e0068475010a02bc03f800d0016200a050c4f906aa00aa005c00b001902160428091800a0032042cd110a2a01f465d4025804a01fe009800c804b009408280c2804b39440068025018600d405740259cbe009473380c3020a003406185171ce602140488e4500fe117c0bd8e75002e365204ac52d014501fe03f8e7681230034061807f044e04ca042c00d006a39e203fc00d0026030c28b80c3006f394473a80610209009600488850185008610981dc801b)) (q (ReplayFast.packedGroup 5 0xe003800300120004005800502ae2c4468c400b800200d400340098002018c001400180360004003cb2900361d7c00d8121000e01744154007803601f400388371e99001e004800300fa002c26b80270f4a006c05d84b901c60e2401f812f01ba001c04e8d411c263f447a9873b0e0e1b62003c0090006001c26b8027097202ec3d28389001600fc06e80e314da027c1ca83ed00c6046400f839b0ef607dc22a81131345002e004800309ae009c3d2800b00c6046403e84db05d6016c00787f11f3e02ec16a87670a4e0e2457081310b920d7c34085d900ce15840a881028017006c3af4007826e000e003800d0022001c006800300fa1e9413088368007001c0068017000e00740018021002a009c00585170026089c28f803703c20d42009c00710ee0032005c015004e001c0068035212a001c00e82270a3e145c28a84c48007001c00c800b000e003400180130046018438c4023800e1e2c006400b800e000c005851f01ba116c01740138006001c00687a5004a176426b802708b6225a001c0030046004c8294023800e0064009800700461e9403e82611f55008e003800b0026089c849401380260076001800710ae003200ac07f000d004e003800d003a00543d2807d0bb2004c0028897004e04ac65d401d801a005e0058010802b001c006803503fe004c00280270016089c7968c7f021a21cc685803902621f9c1f68d0705221cba001c01d000e0084014802b001600c4016852d16be00cc01180150756346400185bb012a3baa00ac0090a2e0034011852d002a1ab4087812f08be005c86190bd1a2a080c3498127111626ec054809e806714b40118859212a1dc406b80168063001c018800d0a2a223a018c029005900be444800c8057202c0064029800e0074006826101361e2a010c00700120244686401d800e0066008800c802b09bc0fa400b8972002a003c009000e15dc08e40118026009a003c009002a1ad4000c02100223ef4008800700323f440558001044e147c3d4801d00563fac07480cc8033004400380010a2a00647df801d015d006600c82591fd6145c0148fe68033004400385150a2e3f9c6a984bd03c2021c714400180123f640088515001a00640178031081a3c4c784852b06b2001c6098dd500023292018c00d0062353401d8e208063096c2318a830e0a43b405285f900de3a9404787210da6354a017c0111f7900667f580191fa200a43af401980220cc420680191f7a004409c80070041006623080110a2a00347db8fbf000e2a0c113851f01d100460708d531c4e004406d882a802320ac004802f0056145c7f385bb018200447f58529003a) (ReplayFast.packedGroup 0 0x8003000a317a001c009000e000c0f088410001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30091 : (runProg 6 (evenMask 217) (s30091,get4 s30091 0) p30091).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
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
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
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
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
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
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h52 h66 h98 h116
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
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
  have good : Claims4 f s30091 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4758,Z7653,(R u3 (R u1 Z89 1) 3)⟩,⟨Z1376,Z5547,Z1376,Z1376⟩,⟨Z2218,Z6584,Z2218,Z2218⟩,⟨Z3030,(R Z7176 u74 74),Z3030,Z3030⟩⟩,⟨⟨Z567,Z4994,Z7793,Z567⟩,⟨Z1512,Z5751,Z1512,Z1512⟩,⟨Z2341,(R (R Z6757 u68 68) u74 74),Z2341,Z2341⟩,⟨Z3192,(R Z7293 u82 82),Z3192,Z3192⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5133,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1657 96),(R Z6076 u70 70),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2482 112),(R Z6854 u68 68),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3445,(R Z7406 u82 82),Z3445,Z3445⟩⟩,⟨⟨Z1177,Z5267,Z1177,Z1177⟩,⟨Z2016,(R (R Z6328 u52 52) u116 116),Z2016,Z2016⟩,⟨Z2823,(R Z7020 u70 70),Z2823,Z2823⟩,⟨Z3759,(R Z7538 u82 82),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z261,Z4792,(R (R Z7673 u52 52) u116 116),Z261⟩,⟨Z1404,Z5585,Z1404,Z1404⟩,⟨Z2238,Z6636,Z2238,Z2238⟩,⟨Z3050,(R Z7215 u74 74),Z3050,Z3050⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5042,Z7815,(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1535 32),Z5824,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2364 48),(R Z6778 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3248,Z7323,Z3248,Z3248⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5153,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R (R Z1815 u67 67) u97 97),Z6142,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2616 113),(R Z6878 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3522,Z7439,Z3522,Z3522⟩⟩,⟨⟨Z1199,Z5366,Z1199,Z1199⟩,⟨(R u48 Z2050 48),(R Z6384 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2865 u52 52),Z7060,(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z3831,(R (R (R Z7554 u52 52) u82 82) u116 116),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4892,(R (R Z7706 u52 52) u116 116),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1450 96),Z5692,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2274 112),Z6686,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3121,(R Z7240 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z694,Z5066,(R (R Z7839 u52 52) u116 116),Z694⟩,⟨(R u32 Z1579 32),Z5862,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2406 48),(R (R Z6805 u68 68) u82 82),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7345,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1070,Z5189,Z1070,Z1070⟩,⟨(R Z1918 u97 97),(R Z6208 u74 74),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u50 Z2746 50),(R (R Z6946 u70 70) u82 82),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3614,(R Z7489 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R u96 Z1245 96),Z5417,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6426 u52 52) u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2934 113),(R Z7086 u82 82),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3868,Z7584,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z4929,Z7771,(R (R Z484 u2 2) u9 9)⟩,⟨Z1489,Z5723,Z1489,Z1489⟩,⟨Z2313,(R (R Z6726 u68 68) u70 70),Z2313,Z2313⟩,⟨Z3154,(R Z7268 u74 74),Z3154,Z3154⟩⟩,⟨⟨Z761,Z5091,Z761,Z761⟩,⟨(R u32 Z1631 32),(R (R Z5974 u68 68) u82 82),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2457 48),(R Z6827 u68 68),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3380,Z7382,Z3380,Z3380⟩⟩,⟨⟨Z1125,Z5248,Z1125,Z1125⟩,⟨(R Z1974 u70 70),(R (R Z6272 u52 52) u116 116),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R Z2785 u114 114),(R Z6987 u70 70),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3672,(R Z7510 u82 82),Z3672,Z3672⟩⟩,⟨⟨Z1315,Z5494,Z1315,Z1315⟩,⟨(R u98 Z2167 98),Z6484,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z2985,Z7109,Z2985,Z2985⟩,⟨Z3886,Z7617,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z4763,Z7658,(R u3 (R u1 Z99 1) 3)⟩,⟨Z1388,Z5564,Z1388,Z1388⟩,⟨Z2225,Z6600,Z2225,Z2225⟩,⟨Z3034,(R Z7181 u74 74),Z3034,Z3034⟩⟩,⟨⟨Z590,Z5001,Z7798,Z590⟩,⟨Z1516,Z5772,Z1516,Z1516⟩,⟨Z2345,(R (R Z6765 u68 68) u82 82),Z2345,Z2345⟩,⟨Z3206,(R (R Z7301 u52 52) u116 116),Z3206,Z3206⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5139,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u98 (R u66 Z1753 66) 98),(R Z6090 u70 70),(R u98 (R u66 Z1753 66) 98),(R u98 (R u66 Z1753 66) 98)⟩,⟨(R u112 Z2487 112),(R Z6861 u68 68),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3451,Z7411,Z3451,Z3451⟩⟩,⟨⟨Z1185,Z5292,Z1185,Z1185⟩,⟨Z2022,Z6340,Z2022,Z2022⟩,⟨Z2830,(R (R (R Z7025 u52 52) u70 70) u116 116),Z2830,Z2830⟩,⟨Z3763,(R Z7542 u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4799,(R (R Z7677 u52 52) u116 116),(R (R Z270 u2 2) u5 5)⟩,⟨Z1409,Z5646,Z1409,Z1409⟩,⟨Z2242,Z6652,Z2242,Z2242⟩,⟨(R Z3077 u52 52),(R Z7222 u74 74),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z660,Z5050,(R (R Z7819 u52 52) u116 116),Z660⟩,⟨(R u96 Z1549 96),Z5830,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2378 112),(R Z6784 u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3252,Z7329,Z3252,Z3252⟩⟩,⟨⟨(R Z1014 u52 52),Z5168,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1844 u34 34) u52 52),Z6156,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u113 Z2712 113),(R Z6885 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3538,Z7458,Z3538,Z3538⟩⟩,⟨⟨(R u32 Z1209 32),Z5378,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2065 112),(R Z6395 u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2882,Z7064,Z2882,Z2882⟩,⟨Z3854,(R Z7560 u82 82),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z360,Z4904,Z7713,Z360⟩,⟨(R u96 Z1457 96),Z5700,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2281 112),Z6700,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7246 u74 74),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z721 u70 70),Z5070,Z7845,(R Z721 u70 70)⟩,⟨(R u96 Z1599 96),Z5870,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2410 48),(R Z6811 u68 68),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3320,Z7362,Z3320,Z3320⟩⟩,⟨⟨(R Z1090 u81 81),Z5202,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6224 u74 74),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2750,(R (R (R (R Z6953 u52 52) u70 70) u82 82) u116 116),Z2750,Z2750⟩,⟨Z3618,(R Z7494 u82 82),Z3618,Z3618⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5429,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6436,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2942,(R Z7090 u82 82),Z2942,Z2942⟩,⟨Z3872,Z7601,Z3872,Z3872⟩⟩⟩,⟨⟨⟨Z519,Z4936,Z7781,Z519⟩,⟨Z1500,Z5730,Z1500,Z1500⟩,⟨Z2327,(R Z6736 u68 68),Z2327,Z2327⟩,⟨Z3158,(R Z7273 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z765,Z5100,Z765,Z765⟩,⟨(R u96 Z1645 96),(R Z5994 u68 68),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2467 48),(R (R (R Z6833 u52 52) u68 68) u116 116),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3399,(R (R Z7386 u52 52) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R (R Z1144 u70 70) u82 82),Z5254,(R (R Z1144 u70 70) u82 82),(R (R Z1144 u70 70) u82 82)⟩,⟨Z1989,Z6288,Z1989,Z1989⟩,⟨Z2796,(R (R (R Z7003 u52 52) u70 70) u116 116),Z2796,Z2796⟩,⟨Z3704,(R Z7515 u82 82),Z3704,Z3704⟩⟩,⟨⟨Z1330,Z5508,Z1330,Z1330⟩,⟨(R u98 Z2179 98),(R (R Z6510 u52 52) u116 116),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R Z2994 u114 114),(R (R Z7139 u52 52) u116 116),(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z4737,(R (R Z7621 u52 52) u116 116),Z4737,Z4737⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z4768,Z7663,(R u3 (R u1 Z103 1) 3)⟩,⟨Z1395,Z5574,Z1395,Z1395⟩,⟨Z2229,(R (R Z6608 u52 52) u116 116),Z2229,Z2229⟩,⟨Z3042,(R Z7191 u74 74),Z3042,Z3042⟩⟩,⟨⟨(R Z614 u74 74),Z5014,(R (R Z7805 u52 52) u116 116),(R Z614 u74 74)⟩,⟨(R u32 Z1520 32),Z5785,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2350 48),(R Z6770 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3211,(R Z7311 u82 82),Z3211,Z3211⟩⟩,⟨⟨Z941,Z5143,Z941,Z941⟩,⟨Z1770,(R Z6114 u82 82),Z1770,Z1770⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R (R Z6869 u52 52) u68 68) u116 116),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3460,(R (R Z7417 u52 52) u116 116),Z3460,Z3460⟩⟩,⟨⟨Z1190,Z5303,Z1190,Z1190⟩,⟨Z2027,(R Z6352 u82 82),Z2027,Z2027⟩,⟨Z2834,(R Z7037 u74 74),Z2834,Z2834⟩,⟨Z3821,(R (R (R Z7546 u52 52) u82 82) u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z309,Z4847,Z7697,Z309⟩,⟨(R u32 Z1419 32),Z5658,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2253 48),(R (R Z6662 u52 52) u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3099 u116 116),(R Z7229 u74 74),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5058,Z7826,(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1559 96),Z5842,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2388 112),(R (R Z6795 u68 68) u82 82),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3261,Z7336,Z3261,Z3261⟩⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u116 116),Z5178,(R (R (R Z1039 u68 68) u82 82) u116 116),(R (R (R Z1039 u68 68) u82 82) u116 116)⟩,⟨Z1871,Z6168,Z1871,Z1871⟩,⟨(R u113 Z2719 113),(R Z6896 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3557,(R (R Z7474 u52 52) u116 116),Z3557,Z3557⟩⟩,⟨⟨(R u96 Z1229 96),Z5397,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2073 112),Z6402,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2891 u116 116),Z7073,(R Z2891 u116 116),(R Z2891 u116 116)⟩,⟨Z3858,Z7569,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z378,Z4911,(R (R Z7720 u52 52) u116 116),Z378⟩,⟨Z1474,Z5704,Z1474,Z1474⟩,⟨Z2295,(R (R Z6715 u68 68) u70 70),Z2295,Z2295⟩,⟨Z3141,(R (R (R Z7259 u52 52) u74 74) u116 116),Z3141,Z3141⟩⟩,⟨⟨Z736,Z5075,Z736,Z736⟩,⟨(R u96 Z1603 96),Z5907,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2430 112),(R Z6815 u68 68),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3328,Z7368,Z3328,Z3328⟩⟩,⟨⟨Z1095,Z5217,Z1095,Z1095⟩,⟨Z1948,Z6244,Z1948,Z1948⟩,⟨Z2770,(R Z6962 u70 70),Z2770,Z2770⟩,⟨Z3656,(R Z7499 u82 82),Z3656,Z3656⟩⟩,⟨⟨Z1287,Z5455,Z1287,Z1287⟩,⟨Z2136,Z6458,Z2136,Z2136⟩,⟨Z2959,(R Z7094 u82 82),Z2959,Z2959⟩,⟨Z3876,(R (R Z7606 u52 52) u116 116),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z531,Z4948,(R (R Z7785 u52 52) u116 116),Z531⟩,⟨Z1504,Z5741,Z1504,Z1504⟩,⟨Z2333,(R Z6747 u68 68),Z2333,Z2333⟩,⟨Z3179,(R (R (R Z7278 u52 52) u74 74) u116 116),Z3179,Z3179⟩⟩,⟨⟨Z772,Z5107,Z772,Z772⟩,⟨(R u96 Z1649 96),(R Z6026 u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2474 112),(R Z6837 u68 68),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3432,Z7394,Z3432,Z3432⟩⟩,⟨⟨Z1148,Z5259,Z1148,Z1148⟩,⟨Z1996,(R Z6296 u82 82),Z1996,Z1996⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7008 u70 70),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3710,(R Z7521 u82 82),Z3710,Z3710⟩⟩,⟨⟨(R Z1355 u82 82),Z5525,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2192,Z6524,Z2192,Z2192⟩,⟨Z2999,(R (R Z7152 u52 52) u116 116),Z2999,Z2999⟩,⟨Z4744,Z7629,Z4744,Z4744⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4784,(R (R Z7667 u52 52) u116 116),Z158⟩,⟨Z1400,Z5579,Z1400,Z1400⟩,⟨Z2233,Z6624,Z2233,Z2233⟩,⟨Z3046,(R (R Z7207 u74 74) u82 82),Z3046,Z3046⟩⟩,⟨⟨Z621,Z5030,Z7809,Z621⟩,⟨(R u32 Z1531 32),Z5813,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2360 48),(R Z6774 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3226,(R Z7315 u82 82),Z3226,Z3226⟩⟩,⟨⟨Z980,Z5147,Z980,Z980⟩,⟨Z1799,Z6128,Z1799,Z1799⟩,⟨(R u113 Z2612 113),(R (R (R Z6873 u52 52) u68 68) u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3510,Z7425,Z3510,Z3510⟩⟩,⟨⟨Z1195,Z5322,Z1195,Z1195⟩,⟨(R u48 Z2035 48),(R Z6366 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2838,(R Z7054 u82 82),Z2838,Z2838⟩,⟨Z3825,(R Z7550 u82 82),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z335,Z4883,Z7701,Z335⟩,⟨(R u96 Z1440 96),Z5683,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2260 48),(R (R Z6672 u52 52) u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3105,(R Z7233 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z678,Z5062,(R (R Z7835 u52 52) u116 116),Z678⟩,⟨(R u32 Z1574 32),Z5854,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2402 48),(R (R (R (R Z6800 u52 52) u68 68) u82 82) u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7340,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1044,Z5183,Z1044,Z1044⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6184 u74 74),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2726 113),(R Z6924 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3564,(R (R Z7478 u52 52) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u96 Z1238 96),Z5408,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2083,Z6416,Z2083,Z2083⟩,⟨(R u113 Z2927 113),Z7079,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3862,Z7579,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z471,Z4921,Z7724,Z471⟩,⟨Z1484,Z5713,Z1484,Z1484⟩,⟨Z2308,(R (R Z6722 u68 68) u70 70),Z2308,Z2308⟩,⟨Z3147,(R Z7263 u74 74),Z3147,Z3147⟩⟩,⟨⟨Z740,Z5082,Z740,Z740⟩,⟨(R u96 Z1607 96),(R Z5958 u68 68),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z6823 u52 52) u68 68) u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3337,Z7374,Z3337,Z3337⟩⟩,⟨⟨Z1102,Z5236,Z1102,Z1102⟩,⟨(R u98 Z1956 98),Z6260,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2780,(R (R (R Z6976 u52 52) u70 70) u116 116),Z2780,Z2780⟩,⟨Z3665,(R Z7504 u82 82),Z3665,Z3665⟩⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5473,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2159,(R (R Z6470 u52 52) u116 116),Z2159,Z2159⟩,⟨Z2965,Z7103,Z2965,Z2965⟩,⟨Z3880,(R (R Z7612 u52 52) u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),Z4971,Z7789,(R (R Z560 u67 67) u73 73)⟩,⟨Z1508,Z5745,Z1508,Z1508⟩,⟨Z2337,(R (R Z6752 u68 68) u74 74),Z2337,Z2337⟩,⟨Z3184,(R (R (R Z7282 u52 52) u74 74) u116 116),Z3184,Z3184⟩⟩,⟨⟨Z777,Z5120,Z777,Z777⟩,⟨(R u96 Z1653 96),(R Z6050 u70 70),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2478 112),(R (R (R Z6850 u52 52) u68 68) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3437,(R Z7402 u82 82),Z3437,Z3437⟩⟩,⟨⟨Z1165,Z5263,Z1165,Z1165⟩,⟨Z2010,Z6318,Z2010,Z2010⟩,⟨Z2819,(R Z7014 u70 70),Z2819,Z2819⟩,⟨Z3719,(R Z7534 u82 82),Z3719,Z3719⟩⟩,⟨⟨(R (R Z1359 u74 74) u82 82),Z5537,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2209,Z6572,Z2209,Z2209⟩,⟨Z3018,(R (R Z7161 u52 52) u116 116),Z3018,Z3018⟩,⟨Z4752,Z7636,Z4752,Z4752⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z4760,(R (R Z7654 u52 52) u116 116),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1380,Z5557,Z1380,Z1380⟩,⟨Z2219,Z6588,Z2219,Z2219⟩,⟨Z3031,(R Z7177 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z573,Z4995,Z7794,Z573⟩,⟨Z1513,Z5752,Z1513,Z1513⟩,⟨Z2342,(R (R (R (R Z6758 u52 52) u68 68) u74 74) u116 116),Z2342,Z2342⟩,⟨Z3193,Z7296,Z3193,Z3193⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5135,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1658 96),(R (R (R Z6080 u52 52) u70 70) u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2483 112),(R Z6855 u68 68),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3446,(R Z7407 u82 82),Z3446,Z3446⟩⟩,⟨⟨Z1180,Z5280,Z1180,Z1180⟩,⟨Z2018,Z6332,Z2018,Z2018⟩,⟨Z2827,(R (R (R Z7022 u52 52) u70 70) u116 116),Z2827,Z2827⟩,⟨Z3760,(R Z7539 u82 82),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z262,Z4793,(R (R Z7674 u52 52) u116 116),Z262⟩,⟨Z1406,Z5597,Z1406,Z1406⟩,⟨Z2239,Z6640,Z2239,Z2239⟩,⟨Z3051,(R Z7218 u74 74),Z3051,Z3051⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5043,Z7816,(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1546 96),Z5825,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2375 112),(R (R Z6779 u68 68) u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3249,Z7325,Z3249,Z3249⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5155,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R (R Z1817 u67 67) u97 97),Z6144,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2617 113),(R Z6879 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3524,Z7453,Z3524,Z3524⟩⟩,⟨⟨Z1200,Z5368,Z1200,Z1200⟩,⟨(R u112 Z2058 112),(R Z6388 u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2866 u52 52),Z7061,(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z3832,(R (R (R Z7555 u52 52) u82 82) u116 116),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4897,Z7707,(R Z350 u69 69)⟩,⟨(R u96 Z1451 96),Z5694,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2275 112),Z6688,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7241 u74 74),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z697,Z5067,(R (R Z7840 u52 52) u116 116),Z697⟩,⟨(R u32 Z1580 32),Z5865,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2407 48),(R Z6807 u68 68),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7347 u52 52) u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1077,Z5192,Z1077,Z1077⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R (R Z6210 u52 52) u74 74) u116 116),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u50 Z2747 50),(R (R Z6947 u70 70) u82 82),(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3615,(R Z7490 u82 82),Z3615,Z3615⟩⟩,⟨⟨(R u96 Z1247 96),Z5419,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2110,(R (R Z6428 u52 52) u116 116),Z2110,Z2110⟩,⟨(R u113 Z2936 113),(R Z7087 u82 82),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3869,Z7598,Z3869,Z3869⟩⟩⟩,⟨⟨⟨Z512,Z4930,Z7775,Z512⟩,⟨Z1497,Z5726,Z1497,Z1497⟩,⟨Z2314,(R Z6732 u68 68),Z2314,Z2314⟩,⟨Z3155,(R Z7270 u74 74),Z3155,Z3155⟩⟩,⟨⟨Z762,Z5093,Z762,Z762⟩,⟨(R u32 Z1642 32),(R Z5978 u68 68),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2458 48),(R Z6828 u68 68),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3394,(R (R Z7383 u52 52) u116 116),Z3394,Z3394⟩⟩,⟨⟨Z1130,Z5250,Z1130,Z1130⟩,⟨Z1977,Z6274,Z1977,Z1977⟩,⟨(R Z2786 u114 114),(R Z6989 u70 70),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3699,(R Z7511 u82 82),Z3699,Z3699⟩⟩,⟨⟨Z1316,Z5497,Z1316,Z1316⟩,⟨Z2168,Z6488,Z2168,Z2168⟩,⟨Z2988,(R (R Z7112 u52 52) u116 116),Z2988,Z2988⟩,⟨Z4733,(R (R Z7618 u52 52) u116 116),Z4733,Z4733⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4764,Z7659,(R u3 (R u1 Z100 1) 3)⟩,⟨Z1389,Z5565,Z1389,Z1389⟩,⟨Z2226,Z6602,Z2226,Z2226⟩,⟨Z3035,(R (R (R Z7182 u52 52) u74 74) u116 116),Z3035,Z3035⟩⟩,⟨⟨Z591,Z5002,Z7802,Z591⟩,⟨Z1517,Z5777,Z1517,Z1517⟩,⟨Z2346,(R Z6766 u68 68),Z2346,Z2346⟩,⟨Z3207,(R Z7307 u82 82),Z3207,Z3207⟩⟩,⟨⟨(R u50 Z901 50),Z5140,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u98 (R u66 Z1756 66) 98),(R Z6092 u70 70),(R u98 (R u66 Z1756 66) 98),(R u98 (R u66 Z1756 66) 98)⟩,⟨(R u113 Z2511 113),(R Z6862 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3452,Z7414,Z3452,Z3452⟩⟩,⟨⟨Z1186,Z5293,Z1186,Z1186⟩,⟨Z2024,Z6344,Z2024,Z2024⟩,⟨Z2831,(R (R (R Z7026 u52 52) u70 70) u116 116),Z2831,Z2831⟩,⟨Z3764,(R Z7543 u82 82),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4812,Z7679,(R (R Z272 u2 2) u5 5)⟩,⟨Z1410,Z5649,Z1410,Z1410⟩,⟨(R u48 Z2243 48),(R (R Z6656 u52 52) u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3078 u52 52),(R Z7224 u74 74),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5052,(R (R Z7820 u52 52) u116 116),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1556 96),Z5831,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2385 112),(R (R (R Z6787 u52 52) u68 68) u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3258,Z7330,Z3258,Z3258⟩⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z5170,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨(R u98 Z1845 98),Z6158,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2713 113),(R (R Z6887 u70 70) u82 82),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3543,Z7460,Z3543,Z3543⟩⟩,⟨⟨(R u32 Z1215 32),Z5380,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2067 112),(R Z6396 u82 82),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2887 u116 116),Z7066,(R Z2887 u116 116),(R Z2887 u116 116)⟩,⟨Z3855,(R Z7562 u82 82),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z366,Z4908,Z7715,Z366⟩,⟨(R u96 Z1458 96),Z5701,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2285 112),Z6704,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3133,(R Z7247 u74 74),Z3133,Z3133⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5071,Z7848,(R (R Z723 u70 70) u74 74)⟩,⟨(R u96 Z1600 96),Z5871,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z6812 u52 52) u68 68) u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3322,(R (R Z7364 u52 52) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5203,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1924,(R Z6228 u74 74),Z1924,Z1924⟩,⟨(R u50 Z2753 50),(R (R Z6955 u70 70) u82 82),(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3619,(R (R (R Z7495 u52 52) u82 82) u116 116),Z3619,Z3619⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5430,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2133 u73 73) u97 97),Z6444,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2946,(R Z7091 u82 82),Z2946,Z2946⟩,⟨Z3873,Z7602,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u3 Z520 3),Z4939,(R (R Z7782 u52 52) u116 116),(R u3 Z520 3)⟩,⟨Z1501,Z5731,Z1501,Z1501⟩,⟨Z2328,(R Z6739 u68 68),Z2328,Z2328⟩,⟨Z3163,(R Z7274 u74 74),Z3163,Z3163⟩⟩,⟨⟨Z767,Z5101,Z767,Z767⟩,⟨(R u96 Z1646 96),(R (R (R Z6006 u52 52) u68 68) u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2471 48),(R Z6834 u68 68),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3412,(R (R Z7387 u52 52) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R Z1145 u70 70),Z5255,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1990,Z6290,Z1990,Z1990⟩,⟨Z2797,(R Z7004 u70 70),Z2797,Z2797⟩,⟨Z3706,(R (R (R Z7516 u52 52) u82 82) u116 116),Z3706,Z3706⟩⟩,⟨⟨Z1337,Z5516,Z1337,Z1337⟩,⟨(R Z2185 u74 74),(R (R Z6512 u52 52) u116 116),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z2996 u114 114),(R (R Z7146 u52 52) u116 116),(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z4739,(R (R Z7622 u52 52) u116 116),Z4739,Z4739⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4773,Z7664,(R u3 (R u1 Z104 1) 3)⟩,⟨Z1397,Z5576,Z1397,Z1397⟩,⟨Z2230,Z6612,Z2230,Z2230⟩,⟨Z3043,(R (R Z7202 u74 74) u82 82),Z3043,Z3043⟩⟩,⟨⟨(R Z616 u68 68),Z5015,(R (R Z7806 u52 52) u116 116),(R Z616 u68 68)⟩,⟨(R u32 Z1521 32),Z5788,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2351 48),(R Z6771 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3222,(R Z7312 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u3 Z944 3),Z5144,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u3 Z1783 3),Z6118,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R (R (R Z6870 u52 52) u68 68) u116 116),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3465,Z7418,Z3465,Z3465⟩⟩,⟨⟨Z1191,Z5304,Z1191,Z1191⟩,⟨Z2028,(R Z6354 u82 82),Z2028,Z2028⟩,⟨Z2835,(R Z7044 u74 74),Z2835,Z2835⟩,⟨Z3822,(R Z7547 u82 82),Z3822,Z3822⟩⟩⟩,⟨⟨⟨Z310,Z4854,Z7698,Z310⟩,⟨(R u32 Z1425 32),Z5661,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2254 48),(R (R Z6664 u52 52) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3101,(R Z7230 u74 74),Z3101,Z3101⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5059,Z7831,(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1560 96),Z5848,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2389 112),(R (R Z6797 u68 68) u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3262,(R (R Z7337 u52 52) u116 116),Z3262,Z3262⟩⟩,⟨⟨(R (R Z1040 u68 68) u116 116),Z5179,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6174 u74 74),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2720 113),(R (R Z6908 u70 70) u74 74),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3559,(R (R Z7475 u52 52) u116 116),Z3559,Z3559⟩⟩,⟨⟨(R u96 Z1232 96),Z5401,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2074 112),Z6404,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2892 u116 116),Z7074,(R Z2892 u116 116),(R Z2892 u116 116)⟩,⟨Z3859,Z7571,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z379,Z4915,(R (R Z7721 u52 52) u116 116),Z379⟩,⟨Z1476,Z5706,Z1476,Z1476⟩,⟨Z2302,(R (R (R Z6717 u68 68) u70 70) u82 82),Z2302,Z2302⟩,⟨Z3144,(R Z7260 u74 74),Z3144,Z3144⟩⟩,⟨⟨Z737,Z5078,Z737,Z737⟩,⟨(R u96 Z1604 96),Z5951,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2431 112),(R Z6816 u68 68),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3331,Z7369,Z3331,Z3331⟩⟩,⟨⟨Z1096,Z5220,Z1096,Z1096⟩,⟨(R u98 Z1951 98),Z6246,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2774,(R (R (R Z6965 u52 52) u70 70) u116 116),Z2774,Z2774⟩,⟨Z3658,(R Z7500 u82 82),Z3658,Z3658⟩⟩,⟨⟨Z1293,Z5459,Z1293,Z1293⟩,⟨Z2140,Z6460,Z2140,Z2140⟩,⟨(R u50 Z2960 50),Z7100,(R u50 Z2960 50),(R u50 Z2960 50)⟩,⟨Z3877,Z7608,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u3 Z532 3),Z4960,(R (R Z7786 u52 52) u116 116),(R u3 Z532 3)⟩,⟨Z1505,Z5742,Z1505,Z1505⟩,⟨Z2334,(R (R Z6748 u68 68) u74 74),Z2334,Z2334⟩,⟨Z3180,(R (R (R Z7279 u52 52) u74 74) u116 116),Z3180,Z3180⟩⟩,⟨⟨Z773,Z5109,Z773,Z773⟩,⟨(R u96 Z1650 96),(R (R Z6034 u70 70) u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2475 112),(R Z6838 u68 68),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3433,Z7397,Z3433,Z3433⟩⟩,⟨⟨Z1160,Z5260,Z1160,Z1160⟩,⟨Z2004,Z6304,Z2004,Z2004⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7009 u70 70),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3713,(R Z7531 u82 82),Z3713,Z3713⟩⟩,⟨⟨(R Z1356 u74 74),Z5526,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2203,Z6528,Z2203,Z2203⟩,⟨Z3005,(R (R Z7158 u52 52) u116 116),Z3005,Z3005⟩,⟨Z4745,Z7631,Z4745,Z4745⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4785,Z7669,Z159⟩,⟨Z1401,Z5580,Z1401,Z1401⟩,⟨Z2235,Z6628,Z2235,Z2235⟩,⟨Z3047,(R (R (R (R Z7209 u52 52) u74 74) u82 82) u116 116),Z3047,Z3047⟩⟩,⟨⟨Z622,Z5032,Z7810,Z622⟩,⟨(R u32 Z1532 32),Z5816,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2361 48),(R Z6775 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3234,(R Z7316 u82 82),Z3234,Z3234⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5149,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1808,Z6134,Z1808,Z1808⟩,⟨(R u113 Z2613 113),(R Z6874 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3517,(R (R Z7428 u52 52) u116 116),Z3517,Z3517⟩⟩,⟨⟨Z1196,Z5333,Z1196,Z1196⟩,⟨(R u48 Z2039 48),(R Z6372 u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2839,Z7055,Z2839,Z2839⟩,⟨Z3826,(R Z7551 u82 82),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z346,Z4885,Z7702,Z346⟩,⟨(R u96 Z1444 96),Z5684,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2261 48),Z6676,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3108,(R Z7234 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z679,Z5063,(R (R Z7836 u52 52) u116 116),Z679⟩,⟨(R u32 Z1575 32),Z5855,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2403 48),(R (R Z6802 u68 68) u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7341,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5184,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1899,(R Z6197 u74 74),Z1899,Z1899⟩,⟨Z2731,(R (R (R Z6926 u52 52) u70 70) u116 116),Z2731,Z2731⟩,⟨Z3572,Z7480,Z3572,Z3572⟩⟩,⟨⟨(R u96 Z1241 96),Z5411,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2084,Z6420,Z2084,Z2084⟩,⟨(R u113 Z2928 113),(R Z7082 u82 82),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3863,Z7580,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z472,Z4923,Z7726,Z472⟩,⟨Z1485,Z5715,Z1485,Z1485⟩,⟨Z2310,(R (R Z6723 u68 68) u70 70),Z2310,Z2310⟩,⟨Z3151,(R Z7264 u74 74),Z3151,Z3151⟩⟩,⟨⟨Z747,Z5083,Z747,Z747⟩,⟨(R u96 Z1608 96),(R (R Z5962 u68 68) u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2435 112),(R Z6824 u68 68),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3339,Z7376,Z3339,Z3339⟩⟩,⟨⟨Z1105,Z5240,Z1105,Z1105⟩,⟨Z1958,Z6264,Z1958,Z1958⟩,⟨(R Z2781 u114 114),(R Z6983 u70 70),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3666,(R Z7505 u82 82),Z3666,Z3666⟩⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5476,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R Z2162 u34 34),(R (R Z6472 u52 52) u116 116),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2978,Z7104,Z2978,Z2978⟩,⟨Z3881,Z7614,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z561 u73 73),Z4973,Z7790,(R Z561 u73 73)⟩,⟨Z1509,Z5746,Z1509,Z1509⟩,⟨Z2338,(R (R Z6753 u68 68) u74 74),Z2338,Z2338⟩,⟨Z3189,(R Z7288 u74 74),Z3189,Z3189⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5122,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1654 96),(R Z6052 u70 70),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2479 112),(R Z6851 u68 68),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3439,(R Z7403 u82 82),Z3439,Z3439⟩⟩,⟨⟨Z1167,Z5264,Z1167,Z1167⟩,⟨Z2013,Z6320,Z2013,Z2013⟩,⟨Z2820,(R Z7015 u70 70),Z2820,Z2820⟩,⟨Z3724,(R Z7535 u82 82),Z3724,Z3724⟩⟩,⟨⟨Z1360,Z5539,Z1360,Z1360⟩,⟨Z2212,Z6576,Z2212,Z2212⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7162 u52 52) u116 116),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z4754,(R (R Z7637 u52 52) u116 116),Z4754,Z4754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z4761,Z7655,(R u3 (R u1 Z91 1) 3)⟩,⟨Z1383,Z5559,Z1383,Z1383⟩,⟨Z2223,Z6592,Z2223,Z2223⟩,⟨Z3032,(R Z7179 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z579,Z4996,Z7795,Z579⟩,⟨Z1514,Z5768,Z1514,Z1514⟩,⟨Z2343,(R (R Z6759 u68 68) u74 74),Z2343,Z2343⟩,⟨Z3201,Z7298,Z3201,Z3201⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5136,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u98 Z1749 98),(R Z6084 u70 70),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2484 112),(R (R (R Z6857 u52 52) u68 68) u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3447,(R Z7409 u82 82),Z3447,Z3447⟩⟩,⟨⟨Z1181,Z5285,Z1181,Z1181⟩,⟨Z2019,Z6336,Z2019,Z2019⟩,⟨Z2828,(R (R (R Z7023 u52 52) u70 70) u116 116),Z2828,Z2828⟩,⟨Z3761,(R (R (R Z7540 u52 52) u82 82) u116 116),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z263,Z4794,(R (R Z7675 u52 52) u116 116),Z263⟩,⟨Z1407,Z5603,Z1407,Z1407⟩,⟨Z2240,Z6644,Z2240,Z2240⟩,⟨Z3052,(R Z7220 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5045,Z7817,(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1547 96),Z5826,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2376 112),(R Z6780 u68 68),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3250,(R (R Z7326 u52 52) u116 116),Z3250,Z3250⟩⟩,⟨⟨Z989,Z5160,Z989,Z989⟩,⟨Z1818,(R (R Z6148 u52 52) u116 116),Z1818,Z1818⟩,⟨(R Z2626 u116 116),(R Z6880 u68 68),(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3525,Z7454,Z3525,Z3525⟩⟩,⟨⟨Z1201,Z5374,Z1201,Z1201⟩,⟨(R u112 Z2061 112),(R Z6390 u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2869,(R (R Z7062 u52 52) u116 116),Z2869,Z2869⟩,⟨Z3852,(R (R (R Z7556 u52 52) u82 82) u116 116),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4900,Z7711,(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1452 96),Z5698,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2279 112),Z6692,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R (R Z7242 u52 52) u74 74) u116 116),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z5068,(R (R Z7841 u52 52) u116 116),(R (R Z718 u70 70) u74 74)⟩,⟨(R u32 Z1581 32),Z5867,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2408 48),(R Z6809 u68 68),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7349,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1083,Z5193,Z1083,Z1083⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R (R Z6212 u52 52) u74 74) u116 116),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2748,(R (R Z6950 u70 70) u82 82),Z2748,Z2748⟩,⟨Z3616,(R Z7492 u82 82),Z3616,Z3616⟩⟩,⟨⟨Z1254,Z5427,Z1254,Z1254⟩,⟨Z2112,Z6430,Z2112,Z2112⟩,⟨(R u113 Z2937 113),(R Z7088 u82 82),(R u113 Z2937 113),(R u113 Z2937 113)⟩,⟨Z3870,(R (R Z7599 u52 52) u116 116),Z3870,Z3870⟩⟩⟩,⟨⟨⟨(R u3 Z517 3),Z4932,(R (R Z7776 u52 52) u116 116),(R u3 Z517 3)⟩,⟨Z1498,Z5727,Z1498,Z1498⟩,⟨Z2315,(R (R Z6734 u68 68) u82 82),Z2315,Z2315⟩,⟨Z3156,(R Z7271 u74 74),Z3156,Z3156⟩⟩,⟨⟨Z763,Z5096,Z763,Z763⟩,⟨(R u96 Z1643 96),(R Z5980 u68 68),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2461 48),(R Z6830 u68 68),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3395,(R (R Z7384 u52 52) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R (R Z1142 u70 70) u82 82),Z5251,(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,⟨Z1980,Z6280,Z1980,Z1980⟩,⟨Z2787,(R Z7001 u70 70),Z2787,Z2787⟩,⟨Z3701,(R Z7513 u82 82),Z3701,Z3701⟩⟩,⟨⟨Z1317,Z5502,Z1317,Z1317⟩,⟨(R u98 Z2170 98),Z6492,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2991,Z7113,Z2991,Z2991⟩,⟨Z4734,(R (R Z7619 u52 52) u116 116),Z4734,Z4734⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4766,Z7660,(R u3 (R u1 Z101 1) 3)⟩,⟨Z1390,Z5566,Z1390,Z1390⟩,⟨Z2227,Z6604,Z2227,Z2227⟩,⟨Z3037,(R Z7184 u74 74),Z3037,Z3037⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z5007,(R (R Z7803 u52 52) u116 116),(R (R Z612 u68 68) u74 74)⟩,⟨Z1518,Z5781,Z1518,Z1518⟩,⟨Z2347,(R Z6767 u68 68),Z2347,Z2347⟩,⟨Z3208,(R Z7308 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5141,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z6098 u70 70),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u113 Z2512 113),(R (R (R Z6863 u52 52) u68 68) u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3456,Z7415,Z3456,Z3456⟩⟩,⟨⟨Z1187,Z5298,Z1187,Z1187⟩,⟨Z2025,Z6348,Z2025,Z2025⟩,⟨Z2832,(R Z7031 u70 70),Z2832,Z2832⟩,⟨Z3810,(R Z7544 u82 82),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z300,Z4819,Z7682,Z300⟩,⟨Z1411,Z5652,Z1411,Z1411⟩,⟨(R u48 Z2247 48),(R (R Z6658 u52 52) u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3081,(R Z7226 u74 74),Z3081,Z3081⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5053,(R (R Z7822 u52 52) u116 116),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1557 96),Z5836,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2386 112),(R (R Z6793 u68 68) u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3259,Z7332,Z3259,Z3259⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5172,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u98 Z1846 98),Z6160,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2714 113),(R Z6889 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3553,(R (R Z7462 u52 52) u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u32 Z1218 32),Z5393,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2070 112),(R Z6398 u82 82),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2888 u116 116),Z7067,(R Z2888 u116 116),(R Z2888 u116 116)⟩,⟨Z3856,(R Z7563 u82 82),Z3856,Z3856⟩⟩⟩,⟨⟨⟨Z372,Z4909,(R (R Z7718 u52 52) u116 116),Z372⟩,⟨Z1463,Z5702,Z1463,Z1463⟩,⟨(R u112 Z2286 112),Z6708,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3135,(R Z7257 u74 74),Z3135,Z3135⟩⟩,⟨⟨Z724,Z5072,Z724,Z724⟩,⟨(R u96 Z1601 96),Z5883,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2428 112),(R Z6813 u68 68),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3324,Z7366,Z3324,Z3324⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5208,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1934,(R Z6230 u74 74),Z1934,Z1934⟩,⟨Z2754,(R Z6959 u70 70),Z2754,Z2754⟩,⟨Z3620,(R Z7497 u82 82),Z3620,Z3620⟩⟩,⟨⟨Z1281,Z5452,Z1281,Z1281⟩,⟨(R (R Z2134 u73 73) u97 97),Z6448,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u50 Z2957 50),(R Z7092 u82 82),(R u50 Z2957 50),(R u50 Z2957 50)⟩,⟨Z3874,Z7603,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z522,Z4940,(R (R Z7783 u52 52) u116 116),Z522⟩,⟨Z1502,Z5733,Z1502,Z1502⟩,⟨Z2330,(R Z6740 u68 68),Z2330,Z2330⟩,⟨Z3165,(R Z7276 u74 74),Z3165,Z3165⟩⟩,⟨⟨Z768,Z5103,Z768,Z768⟩,⟨(R u96 Z1647 96),(R (R (R Z6008 u52 52) u68 68) u116 116),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2472 112),(R Z6835 u68 68),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3418,Z7388,Z3418,Z3418⟩⟩,⟨⟨(R (R Z1146 u70 70) u82 82),Z5256,(R (R Z1146 u70 70) u82 82),(R (R Z1146 u70 70) u82 82)⟩,⟨Z1991,Z6292,Z1991,Z1991⟩,⟨Z2807,(R Z7006 u70 70),Z2807,Z2807⟩,⟨Z3707,(R Z7518 u82 82),Z3707,Z3707⟩⟩,⟨⟨Z1340,Z5520,Z1340,Z1340⟩,⟨Z2189,Z6516,Z2189,Z2189⟩,⟨(R Z2997 u114 114),Z7147,(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z4741,Z7624,Z4741,Z4741⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z4777,Z7665,(R u3 Z146 3)⟩,⟨Z1398,Z5577,Z1398,Z1398⟩,⟨Z2231,Z6616,Z2231,Z2231⟩,⟨Z3044,(R (R Z7203 u74 74) u82 82),Z3044,Z3044⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z5017,(R (R Z7807 u52 52) u116 116),(R (R Z617 u68 68) u74 74)⟩,⟨(R u32 Z1522 32),Z5792,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2352 48),(R Z6772 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3224,(R Z7313 u82 82),Z3224,Z3224⟩⟩,⟨⟨Z967,Z5145,Z967,Z967⟩,⟨(R (R Z1786 u33 33) u51 51),Z6120,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R (R (R Z6871 u52 52) u68 68) u116 116),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3467,Z7419,Z3467,Z3467⟩⟩,⟨⟨Z1192,Z5305,Z1192,Z1192⟩,⟨Z2029,(R Z6356 u82 82),Z2029,Z2029⟩,⟨Z2836,(R (R (R Z7047 u52 52) u74 74) u116 116),Z2836,Z2836⟩,⟨Z3823,(R Z7548 u82 82),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z320,Z4861,(R (R Z7699 u52 52) u116 116),Z320⟩,⟨(R u32 Z1430 32),Z5671,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2255 48),(R (R Z6668 u52 52) u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3103 u116 116),(R Z7231 u74 74),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z676,Z5060,(R (R Z7833 u52 52) u116 116),Z676⟩,⟨(R u96 Z1561 96),Z5849,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2390 112),(R (R Z6798 u68 68) u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3264,Z7338,Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u116 116),Z5181,(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R (R Z1041 u68 68) u82 82) u116 116)⟩,⟨(R (R Z1895 u5 5) u53 53),(R (R Z6180 u74 74) u82 82),(R (R Z1895 u5 5) u53 53),(R (R Z1895 u5 5) u53 53)⟩,⟨(R u113 Z2724 113),(R Z6921 u70 70),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3560,(R (R Z7476 u52 52) u116 116),Z3560,Z3560⟩⟩,⟨⟨(R u96 Z1235 96),Z5404,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2076 112),Z6408,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2921 113),(R (R Z7076 u52 52) u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3860,(R (R Z7572 u52 52) u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z389,Z4916,(R (R Z7722 u52 52) u116 116),Z389⟩,⟨Z1482,Z5707,Z1482,Z1482⟩,⟨Z2304,(R (R Z6718 u68 68) u70 70),Z2304,Z2304⟩,⟨Z3145,(R Z7261 u74 74),Z3145,Z3145⟩⟩,⟨⟨Z738,Z5080,Z738,Z738⟩,⟨(R u96 Z1605 96),(R (R Z5954 u68 68) u70 70),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2432 112),(R Z6817 u68 68),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3333,(R (R Z7371 u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨Z1100,Z5228,Z1100,Z1100⟩,⟨Z1953,Z6248,Z1953,Z1953⟩,⟨Z2775,(R Z6966 u70 70),Z2775,Z2775⟩,⟨Z3661,(R Z7501 u82 82),Z3661,Z3661⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5462,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2143,Z6464,Z2143,Z2143⟩,⟨Z2962,(R (R Z7101 u52 52) u116 116),Z2962,Z2962⟩,⟨Z3878,Z7609,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z557,Z4967,Z7787,Z557⟩,⟨Z1506,Z5743,Z1506,Z1506⟩,⟨Z2335,(R (R (R Z6750 u68 68) u74 74) u82 82),Z2335,Z2335⟩,⟨Z3181,(R (R (R Z7280 u52 52) u74 74) u116 116),Z3181,Z3181⟩⟩,⟨⟨Z774,Z5113,Z774,Z774⟩,⟨(R u96 Z1651 96),(R (R Z6036 u70 70) u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2476 112),(R Z6848 u68 68),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3434,(R Z7398 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z1161,Z5261,Z1161,Z1161⟩,⟨Z2007,Z6308,Z2007,Z2007⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R (R Z7010 u52 52) u70 70) u116 116),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3715,(R Z7532 u82 82),Z3715,Z3715⟩⟩,⟨⟨(R (R Z1357 u74 74) u82 82),Z5529,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨Z2204,Z6532,Z2204,Z2204⟩,⟨Z3006,(R (R Z7159 u52 52) u116 116),Z3006,Z3006⟩,⟨Z4749,Z7634,Z4749,Z4749⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4789,Z7670,Z160⟩,⟨Z1402,Z5582,Z1402,Z1402⟩,⟨Z2236,(R (R Z6630 u52 52) u116 116),Z2236,Z2236⟩,⟨Z3048,(R (R Z7211 u74 74) u82 82),Z3048,Z3048⟩⟩,⟨⟨Z628,Z5036,Z7812,Z628⟩,⟨(R u32 Z1533 32),Z5817,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2362 48),(R Z6776 u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3235,(R Z7318 u82 82),Z3235,Z3235⟩⟩,⟨⟨(R Z984 u81 81),Z5150,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1813 u67 67) u97 97),Z6136,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2614 113),(R Z6875 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3519,Z7435,Z3519,Z3519⟩⟩,⟨⟨Z1197,Z5345,Z1197,Z1197⟩,⟨(R u48 Z2045 48),(R (R (R Z6378 u52 52) u82 82) u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2840,Z7056,Z2840,Z2840⟩,⟨Z3829,(R (R (R Z7552 u52 52) u82 82) u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4887,Z7704,(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1445 96),Z5687,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2269 112),Z6680,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3109,(R Z7235 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z680,Z5064,(R (R Z7837 u52 52) u116 116),Z680⟩,⟨(R u32 Z1576 32),Z5856,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2404 48),(R (R Z6803 u68 68) u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7342,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5185,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1905,(R Z6199 u74 74),Z1905,Z1905⟩,⟨Z2734,(R Z6928 u70 70),Z2734,Z2734⟩,⟨Z3589,Z7481,Z3589,Z3589⟩⟩,⟨⟨(R u96 Z1242 96),Z5413,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6422,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2930 113),(R Z7083 u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3864,(R (R Z7582 u52 52) u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z475,Z4926,Z7769,Z475⟩,⟨Z1486,Z5716,Z1486,Z1486⟩,⟨Z2311,(R (R Z6724 u68 68) u70 70),Z2311,Z2311⟩,⟨Z3152,(R Z7265 u74 74),Z3152,Z3152⟩⟩,⟨⟨Z748,Z5086,Z748,Z748⟩,⟨(R u32 Z1628 32),(R (R Z5964 u68 68) u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2436 112),(R Z6825 u68 68),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3372,(R (R Z7377 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z1114,Z5242,Z1114,Z1114⟩,⟨(R u98 Z1962 98),Z6268,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R Z2782 u114 114),(R Z6985 u70 70),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3668,(R (R (R Z7506 u52 52) u82 82) u116 116),Z3668,Z3668⟩⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5480,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u98 Z2164 98),Z6476,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2979,Z7106,Z2979,Z2979⟩,⟨Z3882,Z7615,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R (R Z562 u67 67) u73 73),Z4990,Z7791,(R (R Z562 u67 67) u73 73)⟩,⟨Z1510,Z5748,Z1510,Z1510⟩,⟨Z2339,(R (R Z6755 u68 68) u74 74),Z2339,Z2339⟩,⟨Z3190,(R Z7289 u74 74),Z3190,Z3190⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5127,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1655 96),(R Z6058 u70 70),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2480 112),(R Z6852 u68 68),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3441,(R Z7404 u82 82),Z3441,Z3441⟩⟩,⟨⟨Z1173,Z5265,Z1173,Z1173⟩,⟨Z2014,Z6324,Z2014,Z2014⟩,⟨Z2821,(R (R (R Z7016 u52 52) u70 70) u116 116),Z2821,Z2821⟩,⟨Z3756,(R Z7536 u82 82),Z3756,Z3756⟩⟩,⟨⟨Z1374,Z5540,Z1374,Z1374⟩,⟨Z2214,(R (R Z6580 u52 52) u116 116),Z2214,Z2214⟩,⟨(R (R Z3025 u51 51) u57 57),Z7164,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z4755,Z7638,Z4755,Z4755⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z4762,Z7656,(R u3 (R u1 Z92 1) 3)⟩,⟨Z1385,Z5563,Z1385,Z1385⟩,⟨Z2224,Z6596,Z2224,Z2224⟩,⟨Z3033,(R Z7180 u74 74),Z3033,Z3033⟩⟩,⟨⟨Z588,Z5000,(R (R Z7797 u52 52) u116 116),Z588⟩,⟨Z1515,Z5770,Z1515,Z1515⟩,⟨Z2344,(R (R Z6762 u68 68) u74 74),Z2344,Z2344⟩,⟨Z3202,Z7300,Z3202,Z3202⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5137,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u98 (R u66 Z1751 66) 98),(R Z6088 u70 70),(R u98 (R u66 Z1751 66) 98),(R u98 (R u66 Z1751 66) 98)⟩,⟨(R u112 Z2485 112),(R Z6859 u68 68),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3449,(R Z7410 u82 82),Z3449,Z3449⟩⟩,⟨⟨Z1184,Z5287,Z1184,Z1184⟩,⟨Z2021,Z6338,Z2021,Z2021⟩,⟨Z2829,(R (R (R Z7024 u52 52) u70 70) u116 116),Z2829,Z2829⟩,⟨Z3762,(R Z7541 u82 82),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z267,Z4797,(R (R Z7676 u52 52) u116 116),Z267⟩,⟨Z1408,Z5641,Z1408,Z1408⟩,⟨Z2241,Z6648,Z2241,Z2241⟩,⟨Z3075,(R (R (R Z7221 u52 52) u74 74) u116 116),Z3075,Z3075⟩⟩,⟨⟨Z654,Z5046,(R (R Z7818 u52 52) u116 116),Z654⟩,⟨(R u96 Z1548 96),Z5827,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2377 112),(R Z6782 u68 68),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3251,Z7328,Z3251,Z3251⟩⟩,⟨⟨Z992,Z5166,Z992,Z992⟩,⟨(R Z1840 u34 34),Z6152,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u113 Z2708 113),(R Z6883 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3531,(R (R Z7455 u52 52) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u32 Z1203 32),Z5376,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2064 112),(R Z6392 u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2870,Z7063,Z2870,Z2870⟩,⟨Z3853,(R Z7557 u82 82),Z3853,Z3853⟩⟩⟩,⟨⟨⟨Z354,Z4903,(R (R Z7712 u52 52) u116 116),Z354⟩,⟨(R u96 Z1456 96),Z5699,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2280 112),Z6696,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7244 u74 74),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z720 u74 74),Z5069,(R (R Z7842 u52 52) u116 116),(R Z720 u74 74)⟩,⟨(R u32 Z1582 32),Z5868,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2409 48),(R Z6810 u68 68),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3318,Z7352,Z3318,Z3318⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5196,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6216 u74 74),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2749,(R (R Z6951 u70 70) u82 82),Z2749,Z2749⟩,⟨Z3617,(R Z7493 u82 82),Z3617,Z3617⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5428,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2130 u97 97),Z6432,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2939 113),(R (R (R Z7089 u52 52) u82 82) u116 116),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3871,Z7600,Z3871,Z3871⟩⟩⟩,⟨⟨⟨Z518,Z4935,Z7777,Z518⟩,⟨Z1499,Z5728,Z1499,Z1499⟩,⟨Z2326,(R Z6735 u68 68),Z2326,Z2326⟩,⟨Z3157,(R (R (R Z7272 u52 52) u74 74) u116 116),Z3157,Z3157⟩⟩,⟨⟨Z764,Z5097,Z764,Z764⟩,⟨(R u96 Z1644 96),(R Z5982 u68 68),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2466 48),(R Z6831 u68 68),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3397,(R (R Z7385 u52 52) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R Z1143 u82 82),Z5253,(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨Z1988,Z6284,Z1988,Z1988⟩,⟨Z2795,(R Z7002 u70 70),Z2795,Z2795⟩,⟨Z3703,(R Z7514 u82 82),Z3703,Z3703⟩⟩,⟨⟨Z1327,Z5505,Z1327,Z1327⟩,⟨(R u98 Z2176 98),Z6504,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z2993 u114 114),(R (R Z7122 u52 52) u116 116),(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z4735,(R (R Z7620 u52 52) u116 116),Z4735,Z4735⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z4767,(R (R Z7661 u52 52) u116 116),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1394,Z5572,Z1394,Z1394⟩,⟨Z2228,(R (R Z6606 u52 52) u116 116),Z2228,Z2228⟩,⟨Z3041,(R Z7186 u74 74),Z3041,Z3041⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z5013,(R (R Z7804 u52 52) u116 116),(R (R Z613 u68 68) u74 74)⟩,⟨Z1519,Z5782,Z1519,Z1519⟩,⟨(R u48 Z2349 48),(R Z6768 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3210,(R Z7309 u82 82),Z3210,Z3210⟩⟩,⟨⟨Z936,Z5142,Z936,Z936⟩,⟨Z1765,(R Z6100 u70 70),Z1765,Z1765⟩,⟨(R u113 Z2515 113),(R Z6868 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3458,Z7416,Z3458,Z3458⟩⟩,⟨⟨Z1188,Z5301,Z1188,Z1188⟩,⟨Z2026,(R Z6350 u82 82),Z2026,Z2026⟩,⟨Z2833,(R Z7035 u70 70),Z2833,Z2833⟩,⟨Z3820,(R Z7545 u82 82),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z308,Z4842,Z7685,Z308⟩,⟨Z1412,Z5657,Z1412,Z1412⟩,⟨(R u48 Z2249 48),(R (R Z6660 u52 52) u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3094,(R Z7227 u74 74),Z3094,Z3094⟩⟩,⟨⟨(R Z668 u69 69),Z5056,Z7823,(R Z668 u69 69)⟩,⟨(R u96 Z1558 96),Z5841,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2387 112),(R (R Z6794 u68 68) u82 82),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3260,Z7335,Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u116 116),Z5173,(R (R (R Z1038 u68 68) u82 82) u116 116),(R (R (R Z1038 u68 68) u82 82) u116 116)⟩,⟨(R (R Z1869 u68 68) u116 116),Z6164,(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨(R u113 Z2718 113),(R (R (R Z6895 u52 52) u70 70) u116 116),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3555,(R (R Z7468 u52 52) u116 116),Z3555,Z3555⟩⟩,⟨⟨(R u32 Z1221 32),Z5395,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2071 112),(R Z6400 u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2890,(R Z7068 u82 82),Z2890,Z2890⟩,⟨Z3857,(R Z7565 u82 82),Z3857,Z3857⟩⟩⟩,⟨⟨⟨Z377,Z4910,(R (R Z7719 u52 52) u116 116),Z377⟩,⟨Z1466,Z5703,Z1466,Z1466⟩,⟨(R u112 Z2287 112),Z6712,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3137,(R Z7258 u74 74),Z3137,Z3137⟩⟩,⟨⟨Z735,Z5073,Z735,Z735⟩,⟨(R u96 Z1602 96),(R Z5887 u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2429 112),(R Z6814 u68 68),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3326,Z7367,Z3326,Z3326⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5211,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R Z1945 u34 34),Z6236,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R Z2758 u53 53),(R Z6960 u70 70),(R Z2758 u53 53),(R Z2758 u53 53)⟩,⟨Z3645,(R Z7498 u82 82),Z3645,Z3645⟩⟩,⟨⟨Z1284,Z5453,Z1284,Z1284⟩,⟨(R (R Z2135 u73 73) u97 97),Z6452,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2958,(R Z7093 u82 82),Z2958,Z2958⟩,⟨Z3875,Z7605,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u3 Z530 3),Z4946,(R (R Z7784 u52 52) u116 116),(R u3 Z530 3)⟩,⟨Z1503,Z5738,Z1503,Z1503⟩,⟨Z2332,(R (R (R Z6742 u52 52) u68 68) u116 116),Z2332,Z2332⟩,⟨Z3167,(R Z7277 u74 74),Z3167,Z3167⟩⟩,⟨⟨Z771,Z5104,Z771,Z771⟩,⟨(R u96 Z1648 96),(R Z6018 u68 68),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2473 112),(R Z6836 u68 68),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3420,Z7392,Z3420,Z3420⟩⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z5258,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z1993,(R Z6294 u82 82),Z1993,Z1993⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7007 u70 70),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3708,(R Z7520 u82 82),Z3708,Z3708⟩⟩,⟨⟨(R (R Z1354 u74 74) u82 82),Z5524,(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨Z2191,Z6520,Z2191,Z2191⟩,⟨(R Z2998 u114 114),Z7149,(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z4743,Z7627,Z4743,Z4743⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z147 3),Z4779,Z7666,(R u3 Z147 3)⟩,⟨Z1399,Z5578,Z1399,Z1399⟩,⟨Z2232,Z6620,Z2232,Z2232⟩,⟨Z3045,(R (R Z7206 u74 74) u82 82),Z3045,Z3045⟩⟩,⟨⟨Z618,Z5019,Z7808,Z618⟩,⟨(R u32 Z1523 32),Z5794,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2359 48),(R (R (R Z6773 u52 52) u68 68) u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3225,(R (R (R Z7314 u52 52) u82 82) u116 116),Z3225,Z3225⟩⟩,⟨⟨Z971,Z5146,Z971,Z971⟩,⟨Z1796,Z6126,Z1796,Z1796⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R (R Z6872 u52 52) u68 68) u116 116),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3488,Z7422,Z3488,Z3488⟩⟩,⟨⟨Z1193,Z5306,Z1193,Z1193⟩,⟨(R u48 Z2032 48),(R Z6360 u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2837,Z7053,Z2837,Z2837⟩,⟨Z3824,(R Z7549 u82 82),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z334,Z4876,Z7700,Z334⟩,⟨(R u32 Z1432 32),Z5681,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2259 48),(R (R Z6670 u52 52) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3104 u116 116),(R (R (R Z7232 u52 52) u74 74) u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z677,Z5061,(R (R Z7834 u52 52) u116 116),Z677⟩,⟨(R u32 Z1573 32),Z5853,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2401,(R (R Z6799 u68 68) u82 82),Z2401,Z2401⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7339,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1042,Z5182,Z1042,Z1042⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6182 u74 74),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2725 113),(R Z6923 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3561,(R (R Z7477 u52 52) u116 116),Z3561,Z3561⟩⟩,⟨⟨(R u96 Z1236 96),Z5406,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2079,Z6414,Z2079,Z2079⟩,⟨(R u113 Z2924 113),Z7078,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3861,Z7573,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z4917,Z7723,(R (R Z405 u68 68) u70 70)⟩,⟨Z1483,Z5712,Z1483,Z1483⟩,⟨Z2305,(R (R Z6720 u68 68) u70 70),Z2305,Z2305⟩,⟨Z3146,(R Z7262 u74 74),Z3146,Z3146⟩⟩,⟨⟨Z739,Z5081,Z739,Z739⟩,⟨(R u96 Z1606 96),(R (R Z5956 u68 68) u70 70),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2433 112),(R Z6818 u68 68),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3335,Z7372,Z3335,Z3335⟩⟩,⟨⟨Z1101,Z5230,Z1101,Z1101⟩,⟨(R u98 Z1955 98),Z6252,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2776,(R Z6973 u70 70),Z2776,Z2776⟩,⟨Z3663,(R Z7503 u82 82),Z3663,Z3663⟩⟩,⟨⟨(R Z1302 u81 81),Z5463,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2146,Z6468,Z2146,Z2146⟩,⟨(R u50 Z2963 50),Z7102,(R u50 Z2963 50),(R u50 Z2963 50)⟩,⟨Z3879,Z7611,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),Z4969,Z7788,(R (R Z559 u67 67) u73 73)⟩,⟨Z1507,Z5744,Z1507,Z1507⟩,⟨Z2336,(R (R Z6751 u68 68) u74 74),Z2336,Z2336⟩,⟨Z3182,(R (R (R Z7281 u52 52) u74 74) u116 116),Z3182,Z3182⟩⟩,⟨⟨Z775,Z5116,Z775,Z775⟩,⟨(R u96 Z1652 96),(R Z6044 u70 70),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2477 112),(R Z6849 u68 68),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3436,(R Z7400 u82 82),Z3436,Z3436⟩⟩,⟨⟨Z1164,Z5262,Z1164,Z1164⟩,⟨Z2009,Z6314,Z2009,Z2009⟩,⟨Z2818,(R Z7013 u70 70),Z2818,Z2818⟩,⟨Z3716,(R (R (R Z7533 u52 52) u82 82) u116 116),Z3716,Z3716⟩⟩,⟨⟨(R (R Z1358 u74 74) u82 82),Z5530,(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨Z2205,Z6570,Z2205,Z2205⟩,⟨Z3009,(R (R Z7160 u52 52) u116 116),Z3009,Z3009⟩,⟨Z4751,Z7635,Z4751,Z4751⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4791,Z7672,Z161⟩,⟨Z1403,Z5584,Z1403,Z1403⟩,⟨Z2237,(R (R Z6632 u52 52) u116 116),Z2237,Z2237⟩,⟨Z3049,(R (R Z7213 u74 74) u82 82),Z3049,Z3049⟩⟩,⟨⟨Z634,Z5038,Z7813,Z634⟩,⟨(R u32 Z1534 32),Z5823,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2363 48),(R Z6777 u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3236,(R Z7319 u82 82),Z3236,Z3236⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5151,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R (R Z1814 u67 67) u97 97),Z6140,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 Z2615 113),(R Z6876 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3521,(R (R Z7438 u52 52) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z1198,Z5357,Z1198,Z1198⟩,⟨(R u48 Z2048 48),(R (R (R Z6380 u52 52) u82 82) u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2864,Z7059,Z2864,Z2864⟩,⟨Z3830,(R (R (R Z7553 u52 52) u82 82) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4888,Z7705,(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1446 96),Z5689,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2273 112),Z6684,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3115,(R Z7239 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z681,Z5065,(R (R Z7838 u52 52) u116 116),Z681⟩,⟨(R u32 Z1578 32),Z5857,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2405 48),(R (R Z6804 u68 68) u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7344,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5186,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1911,(R Z6202 u74 74),Z1911,Z1911⟩,⟨(R u50 Z2745 50),(R Z6930 u70 70),(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3613,Z7486,Z3613,Z3613⟩⟩,⟨⟨(R u96 Z1244 96),Z5414,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6424,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2933 113),(R Z7084 u82 82),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3866,Z7583,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z478,Z4927,(R (R Z7770 u52 52) u116 116),Z478⟩,⟨Z1488,Z5720,Z1488,Z1488⟩,⟨Z2312,(R (R (R (R Z6725 u52 52) u68 68) u70 70) u116 116),Z2312,Z2312⟩,⟨Z3153,(R (R (R Z7266 u52 52) u74 74) u116 116),Z3153,Z3153⟩⟩,⟨⟨Z749,Z5088,Z749,Z749⟩,⟨(R u32 Z1629 32),(R Z5970 u68 68),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2437 112),(R Z6826 u68 68),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3378,Z7379,Z3378,Z3378⟩⟩,⟨⟨Z1119,Z5247,Z1119,Z1119⟩,⟨(R u98 Z1967 98),(R (R Z6270 u52 52) u116 116),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R Z2783 u114 114),(R (R (R Z6986 u52 52) u70 70) u116 116),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3670,(R Z7508 u82 82),Z3670,Z3670⟩⟩,⟨⟨Z1307,Z5488,Z1307,Z1307⟩,⟨Z2165,Z6480,Z2165,Z2165⟩,⟨Z2984,Z7107,Z2984,Z2984⟩,⟨Z3885,Z7616,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R Z564 u67 67) u73 73),Z4992,Z7792,(R (R Z564 u67 67) u73 73)⟩,⟨Z1511,Z5749,Z1511,Z1511⟩,⟨Z2340,(R (R Z6756 u68 68) u74 74),Z2340,Z2340⟩,⟨Z3191,(R Z7291 u74 74),Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5132,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1656 96),(R Z6066 u70 70),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2481 112),(R Z6853 u68 68),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3443,(R (R (R Z7405 u52 52) u82 82) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z1175,Z5266,Z1175,Z1175⟩,⟨Z2015,(R (R Z6326 u52 52) u116 116),Z2015,Z2015⟩,⟨Z2822,(R Z7019 u70 70),Z2822,Z2822⟩,⟨Z3758,(R Z7537 u82 82),Z3758,Z3758⟩⟩,⟨⟨Z1375,Z5541,Z1375,Z1375⟩,⟨Z2217,Z6582,Z2217,Z2217⟩,⟨Z3026,(R Z7175 u74 74),Z3026,Z3026⟩,⟨Z4757,Z7652,Z4757,Z4757⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30091 ok30091)
