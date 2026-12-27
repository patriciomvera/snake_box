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
private def s28858 : Store4 := (node (node (node (node (node (node (lf 122889) (lf 8043483061248158040088) (lf 122889) (lf 122889)) (node (lf 7010591510958326464662) (lf 9371783754641110941742) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401673) (lf 2105588) (lf 5973401673) (lf 5973401673)) (node (lf 139105067163835) (lf 15839412306) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 84628054252200188107210772) (lf 8043537106642709839900) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107757) (lf 9150548933142830039098) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 1107996569813041226) (lf 16980353229) (lf 16980353229)) (lf 3547567)) (node (node (lf 1319069) (lf 9297933719155262193694) (lf 1319069) (lf 1319069)) (node (lf 126457663258823) (lf 9372063014101892137072) (lf 126457663258823) (lf 126457663258823)) (node (lf 8121098313) (lf 129755928674316) (lf 8121098313) (lf 8121098313)) (lf 3227987)) (node (node (lf 8781442908838841073806) (lf 8855256902879259574312) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027448521) (lf 1157562552718147598) (lf 14027448521) (lf 14027448521)) (node (lf 16443662515) (lf 7453286328980669349910) (lf 16443662515) (lf 16443662515)) (lf 6198808649475800924176))) (node (node (node (lf 42333143965709) (lf 8855193843688383250456) (lf 42333143965709) (lf 42333143965709)) (node (lf 16711622839) (lf 8855419035764380090414) (lf 16711622839) (lf 16711622839)) (node (lf 14564270233) (lf 1071947981584711718) (lf 14564270233) (lf 14564270233)) (node (lf 1711438235534573628) (lf 8781596026274342125606) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 120409073885339) (lf 6862999529118679597084) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309023) (lf 7896161336625625464904) (lf 4228309023) (lf 4228309023)) (node (lf 17114587355) (lf 141303620681838) (lf 17114587355) (lf 17114587355)) (lf 3244315)) (node (node (lf 2751782921) (lf 8043600158137004769310) (lf 2751782921) (lf 2751782921)) (node (lf 129207314800843) (lf 91270269943816) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091597) (lf 91268994875406) (lf 139104396091597) (lf 139104396091597)) (lf 3490145)) (node (node (lf 11879686313) (lf 9298059825442386935848) (lf 11879686313) (lf 11879686313)) (node (lf 133605361377491) (lf 765700457405693974) (lf 133605361377491) (lf 133605361377491)) (node (lf 1117027414004367540) (lf 130852219371546) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 7379409277394614468624))) (node (node (node (lf 9346855575561) (lf 8855274908481676066840) (lf 9346855575561) (lf 9346855575561)) (node (lf 67623924883483) (lf 7896134305132256542774) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003542139035) (lf 1157555957527330858) (lf 138003542139035) (lf 138003542139035)) (lf 115457138711704186634616894)) (node (node (lf 120957017759898) (lf 9371783744745506291740) (lf 120957017759898) (lf 120957017759898)) (node (lf 516145) (lf 9372062994310682837068) (lf 516145) (lf 516145)) (node (lf 1827037) (lf 1125982378402168840) (lf 1827037) (lf 1827037)) (lf 3309867)) (node (node (lf 102266259734699) (lf 7600977379558972555294) (lf 102266259734699) (lf 102266259734699)) (node (lf 1062970472298815690) (lf 88520752545804) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1648379043718479918) (lf 945838390622994452) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3449251)) (node (node (lf 133053122248883) (lf 9371909852132142661672) (lf 133053122248883) (lf 133053122248883)) (node (lf 16443482325) (lf 10805788698) (lf 16443482325) (lf 16443482325)) (node (lf 136905775440055) (lf 135251071254566) (lf 136905775440055) (lf 136905775440055)) (lf 6715398548333900709904))) (node (node (node (lf 2080579607) (lf 6715326497336932417564) (lf 2080579607) (lf 2080579607)) (node (lf 138001260109979) (lf 9372062982216054931510) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956382669815962) (lf 945864784204152902) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1056889)) (node (node (lf 105014032031895) (lf 9371909845535072895004) (lf 105014032031895) (lf 105014032031895)) (node (lf 2105505) (lf 9298122900026426048596) (lf 2105505) (lf 2105505)) (node (lf 1990887) (lf 1071947978161569800) (lf 1990887) (lf 1990887)) (lf 3473729)) (node (node (lf 61026049810447) (lf 6862972514117985091624) (lf 61026049810447) (lf 61026049810447)) (node (lf 122609439694991) (lf 747686058359308302) (lf 122609439694991) (lf 122609439694991)) (node (lf 8855513644349823500462) (lf 7748326147769501958166) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3359103)) (node (node (lf 65424633258023) (lf 9371873825534146887724) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804653068499) (lf 141303619993626) (lf 135804653068499) (lf 135804653068499)) (node (lf 1153058410315284696) (lf 16376021042) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 7822347307946563190800)))) (node (node (node (node (lf 188431) (lf 6862900447727854010392) (lf 188431) (lf 188431)) (node (lf 9076653869361651826838) (lf 9371846805035894243374) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385241) (lf 17249026170) (lf 5973385241) (lf 5973385241)) (node (lf 140204578791611) (lf 137453047332946) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 118757994471574) (lf 7895981168451274506268) (lf 118757994471574) (lf 118757994471574)) (node (lf 12685107357) (lf 9150566947541339553850) (lf 12685107357) (lf 12685107357)) (node (lf 6376087639) (lf 141303083581522) (lf 6376087639) (lf 6376087639)) (lf 3457297)) (node (node (lf 30239724216359) (lf 7822203200455068467230) (lf 30239724216359) (lf 30239724216359)) (node (lf 4899528713) (lf 10805583892) (lf 4899528713) (lf 4899528713)) (node (lf 16040960235) (lf 891790796242714638) (lf 16040960235) (lf 16040960235)) (lf 3375445)) (node (node (lf 1450033) (lf 7822257249148155150376) (lf 1450033) (lf 1450033)) (node (lf 16174948557) (lf 141298384551956) (lf 16174948557) (lf 16174948557)) (node (lf 16846315731) (lf 1098989369819742230) (lf 16846315731) (lf 16846315731)) (lf 7600761199080276983824))) (node (node (node (lf 25840603766799) (lf 7600842268271616311320) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416524441) (lf 9150666020136072118318) (lf 12416524441) (lf 12416524441)) (node (lf 67626206978075) (lf 1107976778603741222) (lf 67626206978075) (lf 67626206978075)) (node (lf 139105067180253) (lf 1126034058670719018) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 981886983952629915) (lf 8043600157037493141532) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341855) (lf 8855401035659521736776) (lf 8523341855) (lf 8523341855)) (node (lf 14967038111) (lf 141303754948726) (lf 14967038111) (lf 14967038111)) (lf 3391773)) (node (node (lf 11812544678) (lf 9371765731446508404766) (lf 11812544678) (lf 11812544678)) (node (lf 128657491853515) (lf 111061479538696) (lf 128657491853515) (lf 128657491853515)) (node (lf 1135039063399416012) (lf 111060204470286) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3260783)) (node (node (lf 16174686377) (lf 8043708250025619996712) (lf 16174686377) (lf 16174686377)) (node (lf 133055538446547) (lf 1157533965952270358) (lf 133055538446547) (lf 133055538446547)) (node (lf 69827109511255) (lf 1098971777901871130) (lf 69827109511255) (lf 69827109511255)) (lf 8043492064049366286352))) (node (node (node (lf 82209907429036952849072136) (lf 7896134288639582126104) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 138001394393267) (lf 9371900852629469298742) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003676356811) (lf 891810593559330866) (lf 138003676356811) (lf 138003676356811)) (lf 140204578889951)) (node (node (lf 1302559) (lf 8855337961075482624028) (lf 1302559) (lf 1302559)) (node (lf 1564849) (lf 9150548944137946316878) (lf 1564849) (lf 1564849)) (node (lf 1826977) (lf 11408850952) (lf 1826977) (lf 1826977)) (lf 3227955)) (node (node (lf 128655344124075) (lf 8043708244528061857822) (lf 128655344124075) (lf 128655344124075)) (node (lf 43435743043599) (lf 108862456250380) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203907735759) (lf 13288128532) (lf 140203907735759) (lf 140203907735759)) (lf 3219847)) (node (node (lf 11363464596172608782356) (lf 9371927866530652176424) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 47834326425623) (lf 765700457674129434) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310323415) (lf 111062083518506) (lf 140204310323415) (lf 140204310323415)) (lf 8043564121643404345360))) (node (node (node (lf 3691241495) (lf 7600770212876601507868) (lf 3691241495) (lf 3691241495)) (node (lf 9224227824150620029082) (lf 8043699252721969889338) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241820749) (lf 1071965573770756166) (lf 6241820749) (lf 6241820749)) (lf 2105593)) (node (node (lf 122606218043535) (lf 9371927859933582409756) (lf 122606218043535) (lf 122606218043535)) (node (lf 1745097) (lf 8855419057754612645974) (lf 1745097) (lf 1745097)) (node (lf 16040911047) (lf 1126008766681628680) (lf 16040911047) (lf 16040911047)) (lf 3211591)) (node (node (lf 97318524477583) (lf 7895990182247599030312) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092566125297862) (lf 1157522970298957838) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 108861718052886) (lf 1974385) (lf 1974385)) (lf 3539327)) (node (node (lf 93696104730989123407757334) (lf 7379517380278345973806) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164759) (lf 17248337958) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056315) (lf 115462009143366) (lf 2056315) (lf 2056315)) (lf 7896161305839299887120)))) (node (node (node (node (lf 581655) (lf 7895918115857467949080) (lf 581655) (lf 581655)) (node (lf 3825639465) (lf 8855364992568851546158) (lf 3825639465) (lf 3825639465)) (node (lf 14564384981) (lf 891803996489564198) (lf 14564384981) (lf 14564384981)) (node (lf 9372081034555501134042) (lf 16376512622) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1269787) (lf 6715398554930970476572) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 9298239979323086733370) (lf 16980091061) (lf 16980091061)) (node (lf 6376054863) (lf 1157560358258262098) (lf 6376054863) (lf 6376054863)) (lf 3375385)) (node (node (lf 127005338443943) (lf 9371729702649489375262) (lf 127005338443943) (lf 127005338443943)) (node (lf 118761216090310) (lf 10804625416) (lf 118761216090310) (lf 118761216090310)) (node (lf 16846282987) (lf 7305586271203111387150) (lf 16846282987) (lf 16846282987)) (lf 3539285)) (node (node (lf 3288702993) (lf 9150422822457658785832) (lf 3288702993) (lf 3288702993)) (node (lf 16174948497) (lf 17248911380) (lf 16174948497) (lf 16174948497)) (node (lf 139104664576213) (lf 1126034057328541718) (lf 139104664576213) (lf 139104664576213)) (lf 8855139796094808195088))) (node (node (node (lf 43433863667727) (lf 7822239225953552613400) (lf 43433863667727) (lf 43433863667727)) (node (lf 1531963) (lf 8855274923874838855732) (lf 1531963) (lf 1531963)) (node (lf 67626072694859) (lf 801734202965245994) (lf 67626072694859) (lf 67626072694859)) (lf 9445872513900345000124)) (node (node (lf 33537051025429) (lf 7527109337371195686940) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325179) (lf 8855419050058031251528) (lf 17114325179) (lf 17114325179)) (node (lf 778333) (lf 675618010907656200) (lf 778333) (lf 778333)) (lf 3490079)) (node (node (lf 1400875) (lf 7822257243650597011486) (lf 1400875) (lf 1400875)) (node (lf 12249052440094493458444) (lf 16375881736) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1135039063399170220) (lf 16375726094) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3457393)) (node (node (lf 168228903354419) (lf 9371873823335123632168) (lf 168228903354419) (lf 168228903354419)) (node (lf 1531274456747122770) (lf 1157540563022135318) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 1684415537923154006) (lf 93469628776486) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 7379454313390888255504))) (node (node (node (lf 936845490254913678) (lf 8855401009271242670104) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 105015911276715) (lf 9371909859828724056118) (lf 105015911276715) (lf 105015911276715)) (node (lf 120410684874907) (lf 141303083319346) (lf 120410684874907) (lf 120410684874907)) (lf 9445881521099734106334)) (node (node (lf 34636696870927) (lf 8855364982673246896156) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548465) (lf 9150566958536455831630) (lf 1548465) (lf 1548465)) (node (lf 1810593) (lf 14093533192) (lf 1810593) (lf 1810593)) (lf 3391797)) (node (node (lf 130304007577771) (lf 8043744273325080887326) (lf 130304007577771) (lf 130304007577771)) (node (lf 100949364644900102929432590) (lf 17248976908) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773485231) (lf 16509747220) (lf 140203773485231) (lf 140203773485231)) (lf 3342715)) (node (node (lf 103366442524850) (lf 9298275998224501112872) (lf 103366442524850) (lf 103366442524850)) (node (lf 103367511432038939215151174) (lf 891801247240732698) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9372063017957968363734) (lf 16375955498) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 7822239221555506102288))) (node (node (node (lf 118209782210711) (lf 8855148809891132719132) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548349) (lf 8855364999165921312826) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 1126008769299300422) (lf 8389369885) (lf 8389369885)) (lf 3252619)) (node (node (lf 8191210140627843104910) (lf 6420223629252828135454) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 47834058006599) (lf 9150666042126304673878) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 15837855756) (lf 15503777959) (lf 15503777959)) (lf 3244363)) (node (node (lf 131403384971431) (lf 9297942731852075089960) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712209) (lf 945844441963970574) (lf 1712209) (lf 1712209)) (node (lf 1153054011731837136) (lf 130851950936086) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 6420151563962208682000)) (node (node (lf 135802102669479) (lf 8855256906177794457646) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 17248436274) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827243499579) (lf 135253218738246) (lf 69827243499579) (lf 69827243499579)) (lf 9298122862643030704144)))) (node (node (node (node (lf 40133852274697) (lf 9371657641756916432920) (lf 40133852274697) (lf 40133852274697)) (node (lf 8120639513) (lf 7896161322331974303790) (lf 8120639513) (lf 8120639513)) (node (lf 14564368585) (lf 945847192018108454) (lf 14564368585) (lf 14564368585)) (node (lf 9298289549712696230074) (lf 7748398214159633039398) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 50031738740763) (lf 7895990175650529263644) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341815) (lf 8855365006862502707272) (lf 4228341815) (lf 4228341815)) (node (lf 6375989279) (lf 141303754883190) (lf 6375989279) (lf 6375989279)) (lf 3490073)) (node (node (lf 1035927981531660455) (lf 7379517371482252951582) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 181425459003467) (lf 17247141896) (lf 181425459003467) (lf 181425459003467)) (node (lf 16846250155) (lf 84671925010446) (lf 16846250155) (lf 16846250155)) (lf 3375457)) (node (node (lf 11879702701) (lf 7896107275837910876200) (lf 11879702701) (lf 11879702701)) (node (lf 185823237144659) (lf 10805755926) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905641074869) (lf 108861986488346) (lf 136905641074869) (lf 136905641074869)) (lf 6346391609265000529936))) (node (node (node (lf 113260302041231) (lf 9297978751853001097240) (lf 113260302041231) (lf 113260302041231)) (node (lf 67624193450011) (lf 9150422830154240180278) (lf 67624193450011) (lf 67624193450011)) (node (lf 121510733439179) (lf 1157540564364312618) (lf 121510733439179) (lf 121510733439179)) (lf 69827243729007)) (node (node (lf 51131384569883) (lf 8043618171436002656284) (lf 51131384569883) (lf 51131384569883)) (node (lf 12819226783) (lf 9372026963314640552008) (lf 12819226783) (lf 12819226783)) (node (lf 729169) (lf 163848) (lf 729169) (lf 729169)) (lf 3162411)) (node (node (lf 163831125229611) (lf 9150422816960100646942) (lf 163831125229611) (lf 163831125229611)) (node (lf 15906480331) (lf 137449758998536) (lf 15906480331) (lf 15906480331)) (node (lf 62129856700463) (lf 747680004065902612) (lf 62129856700463) (lf 62129856700463)) (lf 3309943)) (node (node (lf 133602945179827) (lf 8043744278822639026216) (lf 133602945179827) (lf 133602945179827)) (node (lf 14832804051) (lf 141303619960854) (lf 14832804051) (lf 14832804051)) (node (lf 140204444672231) (lf 115459861659686) (lf 140204444672231) (lf 140204444672231)) (lf 9297915697060171284496))) (node (node (node (lf 46732801155093) (lf 9372026936926361485336) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001528610987) (lf 9371927874227233570870) (lf 138001528610987) (lf 138001528610987)) (node (lf 8191345281055680184474) (lf 1157560356110778418) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 9445881518900173848766)) (node (node (lf 86441664369572614550798358) (lf 8043735265026314502172) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1515681) (lf 9298239990318203011150) (lf 1515681) (lf 1515681)) (node (lf 2105553) (lf 16509747208) (lf 2105553) (lf 2105553)) (lf 3350935)) (node (node (lf 129754989985965) (lf 8855419026968287068190) (lf 129754989985965) (lf 129754989985965)) (node (lf 114912858267791) (lf 725164211931660302) (lf 114912858267791) (lf 114912858267791)) (node (lf 131407143362735) (lf 945866977925742612) (lf 131407143362735) (lf 131407143362735)) (lf 3441021)) (node (node (lf 134153036562613) (lf 9297978762848117375020) (lf 134153036562613) (lf 134153036562613)) (node (lf 119311441748119) (lf 129753177866266) (lf 119311441748119) (lf 119311441748119)) (node (lf 9372063017957162926262) (lf 111062620389426) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 8855274904083629555728))) (node (node (node (lf 117659959230615) (lf 7379454319987958022172) (lf 117659959230615) (lf 117659959230615)) (node (lf 8389107771) (lf 8043735281518988918842) (lf 8389107771) (lf 8389107771)) (node (lf 14832853149) (lf 141303083515978) (lf 14832853149) (lf 14832853149)) (lf 3416479)) (node (node (lf 270365) (lf 8043537107742221467678) (lf 270365) (lf 270365)) (node (lf 127007486189767) (lf 9298239996915272777818) (lf 127007486189767) (lf 127007486189767)) (node (lf 925737) (lf 13288128524) (lf 925737) (lf 925737)) (lf 3391821)) (node (node (lf 131404458746023) (lf 7379517376979811090472) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436448785) (lf 1071945231530573838) (lf 5436448785) (lf 5436448785)) (node (lf 1153054011597390000) (lf 1062940781591183382) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 7822104113566684741648)) (node (node (lf 135801968418967) (lf 8043618181331607306286) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061472918) (lf 17248698450) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1702429936633724986) (lf 130855440597066) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 6715317487938654404632))))) (node (node (node (node (node (lf 188425) (lf 8855139800492854706200) (lf 188425) (lf 188425)) (node (lf 9076653869361651925158) (lf 7600959373956556062766) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401625) (lf 16509837430) (lf 5973401625) (lf 5973401625)) (node (lf 139105067032763) (lf 130855977467986) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 84628054252200188107210760) (lf 9297915703657241051164) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107741) (lf 9298122885732774887482) (lf 8389107741) (lf 8389107741)) (node (lf 14832738461) (lf 1157560357721391178) (lf 14832738461) (lf 14832738461)) (lf 3375377)) (node (node (lf 1319065) (lf 6715398556030482104350) (lf 1319065) (lf 1319065)) (node (lf 126458200129735) (lf 9372081028500401651824) (lf 126458200129735) (lf 126458200129735)) (node (lf 8121098281) (lf 134154512121868) (lf 8121098281) (lf 8121098281)) (lf 3277139)) (node (node (lf 8781505959783715651726) (lf 9150404808059149271080) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16174948559) (lf 1318932) (lf 16174948559) (lf 16174948559)) (node (lf 16846348531) (lf 1098976175680012310) (lf 16846348531) (lf 16846348531)) (lf 6420169578360718196752))) (node (node (node (lf 42334217707533) (lf 7895981166252251250712) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416622761) (lf 9150566940944269787182) (lf 12416622761) (lf 12416622761)) (node (lf 16711884953) (lf 1157555957258895398) (lf 16711884953) (lf 16711884953)) (node (lf 14020102025499227422780) (lf 134156257640486) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 120409073901723) (lf 8043591149838238384156) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341879) (lf 8855392028460266979400) (lf 8523341879) (lf 8523341879)) (node (lf 14967070879) (lf 1108016361022341230) (lf 14967070879) (lf 14967070879)) (lf 3277083)) (node (node (lf 10920724719606218145800) (lf 8855256897381701435422) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1053962173398221003) (lf 141298384551944) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 139104396091565) (lf 93468018163726) (lf 139104396091565) (lf 139104396091565)) (lf 3514795)) (node (node (lf 11879686289) (lf 9371846801737359360040) (lf 11879686289) (lf 11879686289)) (node (lf 119861130461395) (lf 1157518572789252118) (lf 119861130461395) (lf 119861130461395)) (node (lf 1135041812513849524) (lf 16375824410) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 7526983229984559317008))) (node (node (node (lf 44531361898505) (lf 7896107267041817853976) (lf 44531361898505) (lf 44531361898505)) (node (lf 94905178124558541550665754) (lf 8855364996966898057270) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245066955) (lf 141303620124714) (lf 122610245066955) (lf 122610245066955)) (lf 115457138711704186097745982)) (node (node (lf 990895282853224602) (lf 7600959364060951412764) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 96718788214909369626001440) (lf 7896161339924160348238) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827033) (lf 10334978056) (lf 1827033) (lf 1827033)) (lf 3326251)) (node (node (lf 1053944579064430763) (lf 8043699237328807100446) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1695823) (lf 91270269943820) (lf 1695823) (lf 1695823)) (node (lf 1648386740299874350) (lf 1071939182068416532) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3506553)) (node (node (lf 133053390684339) (lf 8855419032465845207080) (lf 133053390684339) (lf 133053390684339)) (node (lf 1098999269854716114) (lf 17248239642) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775308983) (lf 137450094542886) (lf 136905775308983) (lf 136905775308983)) (lf 7527055287578597376016))) (node (node (node (lf 30238650343447) (lf 6862900449926877265948) (lf 30238650343447) (lf 30238650343447)) (node (lf 138001260044443) (lf 8043681238323460374586) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241869909) (lf 1157540566243360838) (lf 6241869909) (lf 6241869909)) (lf 1056881)) (node (node (lf 122606218076311) (lf 8855419025868775440412) (lf 122606218076311) (lf 122606218076311)) (node (lf 9445588753034933305504) (lf 9371909876321398472788) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1990891) (lf 134151558971400) (lf 1990891) (lf 1990891)) (lf 3506497)) (node (node (lf 61026049777679) (lf 7379481348182792060968) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532717199) (lf 1157516373229092878) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372026984762365821102) (lf 91269531746326) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3383707)) (node (node (lf 65424633258007) (lf 7896161321232462676012) (lf 65424633258007) (lf 65424633258007)) (node (lf 122609976631447) (lf 1157560354500165658) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445854497302812229816) (lf 135251876560946) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 7896134284241535614992)))) (node (node (node (node (lf 319503) (lf 7379409281792660979736) (lf 319503) (lf 319503)) (node (lf 9076653868811560468630) (lf 7822347324439237607470) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901705) (lf 765703206922960934) (lf 8120901705) (lf 8120901705)) (node (lf 140204578660539) (lf 15973843054) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 972878685320454294) (lf 8043555121041219354652) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16980091067) (lf 9298140900131284402234) (lf 16980091067) (lf 16980091067)) (node (lf 6376087631) (lf 1157555960211685458) (lf 6376087631) (lf 6376087631)) (lf 3490065)) (node (node (lf 3691323431) (lf 7895990176750040891422) (lf 3691323431) (lf 3691323431)) (node (lf 12101460473106039095304) (lf 1319041) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16846266603) (lf 82472901722126) (lf 16846266603) (lf 16846266603)) (lf 3391829)) (node (node (lf 3288719405) (lf 7896044225443127574568) (lf 3288719405) (lf 3288719405)) (node (lf 14027432081) (lf 97867339808788) (lf 14027432081) (lf 14027432081)) (node (lf 16846315699) (lf 8781596017478249103382) (lf 16846315699) (lf 16846315699)) (lf 7822122127965194256400))) (node (node (node (lf 43432789811215) (lf 7895990173451506008088) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622825) (lf 9372062977818008420398) (lf 16711622825) (lf 16711622825)) (node (lf 52232909905947) (lf 1157560355305472038) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105067180221) (lf 1099009162908385330) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 119859250954395) (lf 9150404801462079504412) (lf 119859250954395) (lf 119859250954395)) (node (lf 12819325111) (lf 9150548940839411433544) (lf 12819325111) (lf 12819325111)) (node (lf 17114587343) (lf 141304023384186) (lf 17114587343) (lf 17114587343)) (lf 3490077)) (node (node (lf 12349415590) (lf 7379535385880762466334) (lf 12349415590) (lf 12349415590)) (node (lf 128657491869899) (lf 115459526115336) (lf 128657491869899) (lf 128657491869899)) (node (lf 1135039063399415980) (lf 115458251046926) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3285391)) (node (node (lf 16174686353) (lf 8855364989270316662824) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 909815645481811990) (lf 1744981) (lf 1744981)) (node (lf 69827109511223) (lf 7748524308352129875994) (lf 69827109511223) (lf 69827109511223)) (lf 8855148803294062952464))) (node (node (node (lf 82209907429036952849055752) (lf 8855364980474223640600) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 103916399583387) (lf 8855401025763917086774) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245001371) (lf 1157533967831318578) (lf 122610245001371) (lf 122610245001371)) (lf 140204578889919)) (node (node (lf 17044242358287) (lf 9298059818845317169180) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564833) (lf 9298122896727891165262) (lf 1564833) (lf 1564833)) (node (lf 1810649) (lf 11945787400) (lf 1810649) (lf 1810649)) (lf 3277107)) (node (node (lf 1417261) (lf 9371873817837565493278) (lf 1417261) (lf 1417261)) (node (lf 61028197556239) (lf 141301337702412) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735727) (lf 13556596756) (lf 140203907735727) (lf 140203907735727)) (lf 3244411)) (node (node (lf 1387141674337476628) (lf 9150666016837537234984) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 65426781003799) (lf 1157518573057687578) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310323383) (lf 115460130095146) (lf 140204310323383) (lf 140204310323383)) (lf 8855220860888101011472))) (node (node (node (lf 47832447049751) (lf 7822131141761518780444) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227824150619963546) (lf 8855355991966666555450) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389369941) (lf 1157555959406379078) (lf 8389369941) (lf 8389369941)) (lf 2105585)) (node (node (lf 7010483411371519295630) (lf 9372026939125384740892) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1745101) (lf 9150566962934502342742) (lf 1745101) (lf 1745101)) (node (lf 16040911015) (lf 130857722298376) (lf 16040911015) (lf 16040911015)) (lf 3424585)) (node (node (lf 131403519221927) (lf 8043564134837543878696) (lf 131403519221927) (lf 131403519221927)) (node (lf 8191291231262545068174) (lf 891801246435426318) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132323012656) (lf 111060741341206) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 5756068777307456864272)) (node (node (lf 101717107957927) (lf 7600878309163263246382) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068487) (lf 11409825834) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827377979483) (lf 15839313990) (lf 69827377979483) (lf 69827377979483)) (lf 8855391997673941401616)))) (node (node (node (node (lf 581671) (lf 8043492068447412797464) (lf 581671) (lf 581671)) (node (lf 3825639449) (lf 9150512897748741242926) (lf 3825639449) (lf 3825639449)) (node (lf 14564384969) (lf 1157533967026012198) (lf 14564384969) (lf 14564384969)) (node (lf 9372081034555501134010) (lf 137454926381166) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 32437673631771) (lf 6862972507520915324956) (lf 32437673631771) (lf 32437673631771)) (node (lf 12684992669) (lf 9372026955618059157562) (lf 12684992669) (lf 12684992669)) (node (lf 8523604055) (lf 1157562557281550418) (lf 8523604055) (lf 8523604055)) (lf 3408153)) (node (node (lf 127005875314855) (lf 6862999530218191224862) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 17247076360) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 7453160223793056235534) (lf 16040943819) (lf 16040943819)) (lf 3359063)) (node (node (lf 3288670225) (lf 9297996775047603634216) (lf 3288670225) (lf 3288670225)) (node (lf 8855378520966094717072) (lf 17248976916) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139104664576181) (lf 91269800181786) (lf 139104664576181) (lf 139104664576181)) (lf 9297861653864642740240))) (node (node (node (lf 113810124972175) (lf 7896026202248525037592) (lf 113810124972175) (lf 113810124972175)) (node (lf 67624059232307) (lf 7896044233139708969014) (lf 67624059232307) (lf 67624059232307)) (node (lf 50033349713947) (lf 1157522972178006058) (lf 50033349713947) (lf 50033349713947)) (lf 9445872513899808129212)) (node (node (lf 51129237069845) (lf 7600896313666168111132) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819292335) (lf 9150566955237920948296) (lf 12819292335) (lf 12819292335)) (node (lf 778329) (lf 9529573384) (lf 778329) (lf 778329)) (lf 3522847)) (node (node (lf 32438747504683) (lf 7896044219945569435678) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027432139) (lf 17248976904) (lf 14027432139) (lf 14027432139)) (node (lf 1957999) (lf 135249460641806) (lf 1957999) (lf 1957999)) (lf 3482023)) (node (node (lf 168229171789875) (lf 7896161319033439420456) (lf 168229171789875) (lf 168229171789875)) (node (lf 12544200349672429731860) (lf 129753177833494) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1684412239320891446) (lf 97867675353126) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 7600815242275805528080))) (node (node (node (lf 114361021759633) (lf 9298122867041077215256) (lf 114361021759633) (lf 114361021759633)) (node (lf 105015911276699) (lf 8855419040162426601526) (lf 105015911276699) (lf 105015911276699)) (node (lf 138003407855771) (lf 1157555958064201778) (lf 138003407855771) (lf 138003407855771)) (lf 9445881521099734106302)) (node (node (lf 52228882915343) (lf 9298086840443081441308) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548449) (lf 9298140911126400680014) (lf 1548449) (lf 1548449)) (node (lf 1777873) (lf 1933320) (lf 1777873) (lf 1777873)) (lf 3506485)) (node (node (lf 130304812884139) (lf 8855401012569777553438) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912858300615) (lf 137449758998540) (lf 114912858300615) (lf 114912858300615)) (node (lf 131407411798191) (lf 945847186716147732) (lf 131407411798191) (lf 131407411798191)) (lf 3375485)) (node (node (lf 1098981675520925874) (lf 9372062974519473537064) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 103367511432038939215151126) (lf 1157533966220705818) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372063017957968363702) (lf 135251339690026) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 9297978747454954586128))) (node (node (node (lf 100066162573463) (lf 9150296715071022415900) (lf 100066162573463) (lf 100066162573463)) (node (lf 4094124085) (lf 9150512904345811009594) (lf 4094124085) (lf 4094124085)) (node (lf 14832853205) (lf 1157562556476244038) (lf 14832853205) (lf 14832853205)) (lf 3285391)) (node (node (lf 8191210140627843072142) (lf 6715371534432717832222) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5839118407) (lf 9372062999808240975958) (lf 5839118407) (lf 5839118407)) (node (lf 1108016365720617126) (lf 10066509836) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3260747)) (node (node (lf 105015105904783) (lf 9371729708147047514152) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436465229) (lf 1157540562485264398) (lf 5436465229) (lf 5436465229)) (node (lf 1153054011731837104) (lf 16375791638) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 6715299469142098378768)) (node (node (lf 105015642841255) (lf 9150404811357684154414) (lf 105015642841255) (lf 105015642841255)) (node (lf 8191327264458147414166) (lf 13288874054) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1702429936701104218) (lf 137452242026566) (lf 1702429936701104218) (lf 1702429936701104218)) (lf 9372026932528314974224)))) (node (node (node (node (lf 40134926016521) (lf 6715371531134182948888) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416639157) (lf 8855401021365870575662) (lf 12416639157) (lf 12416639157)) (node (lf 16711885013) (lf 1157540564095877158) (lf 16711885013) (lf 16711885013)) (node (lf 9372076526007534436538) (lf 1062947379734790182) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1270064576834273307) (lf 8855220867485170778140) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228341807) (lf 9150512912042392404040) (lf 4228341807) (lf 4228341807)) (node (lf 8523603999) (lf 137454792163361) (lf 8523603999) (lf 8523603999)) (lf 3522841)) (node (node (lf 126455515512999) (lf 7600878300367170224158) (lf 126455515512999) (lf 126455515512999)) (node (lf 181425459019851) (lf 88520752545800) (lf 181425459019851) (lf 181425459019851)) (node (lf 15772246187) (lf 7305604285601620901902) (lf 15772246187) (lf 15772246187)) (lf 3408225)) (node (node (lf 11879702697) (lf 8043681228427855724584) (lf 11879702697) (lf 11879702697)) (node (lf 185823505580115) (lf 17248206870) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104664330421) (lf 111061009776666) (lf 139104664330421) (lf 139104664330421)) (lf 6420178585559972954128))) (node (node (node (lf 113261375783055) (lf 9371765728147973521432) (lf 113261375783055) (lf 113261375783055)) (node (lf 32439015923739) (lf 9297996782744185028662) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003542139091) (lf 129753781903402) (lf 138003542139091) (lf 138003542139091)) (lf 69827243728959)) (node (node (lf 85837127663781805736280084) (lf 8855274910680699322396) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17114325167) (lf 9298276015816687157320) (lf 17114325167) (lf 17114325167)) (node (lf 1056857) (lf 10066509832) (lf 1056857) (lf 1056857)) (lf 3195179)) (node (node (lf 102816082665643) (lf 9297996769550045495326) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306960629963) (lf 88520215609356) (lf 130306960629963) (lf 130306960629963)) (node (lf 69826438094895) (lf 765694402843820052) (lf 69826438094895) (lf 69826438094895)) (lf 3375481)) (node (node (lf 133603213631667) (lf 8855401018067335692328) (lf 133603213631667) (lf 133603213631667)) (node (lf 134705007206611) (lf 1157560354231730198) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204444672215) (lf 15839051814) (lf 140204444672215) (lf 140204444672215)) (lf 6420241635954756255760))) (node (node (node (lf 46732801187861) (lf 6346391615862070296604) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001528610971) (lf 9150666024534118629430) (lf 138001528610971) (lf 138001528610971)) (node (lf 9224371956933029675162) (lf 1157562555134066738) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105473)) (node (node (lf 86441664369572614550798350) (lf 8043744272225569259548) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105529) (lf 9372062995410194464846) (lf 2105529) (lf 2105529)) (node (lf 1712289) (lf 16778215432) (lf 1712289) (lf 1712289)) (lf 3375425)) (node (node (lf 1433647) (lf 9150566932148176764958) (lf 1433647) (lf 1433647)) (node (lf 122609439695047) (lf 1157509776159227918) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203773255855) (lf 1071972167417741332) (lf 140203773255855) (lf 140203773255855)) (lf 3473789)) (node (node (lf 1499191) (lf 8043618180232095678508) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 141303083122714) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372058511608756486326) (lf 115460666966066) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 7822320286348798918672))) (node (node (node (lf 117659959279767) (lf 7600815248872875294748) (lf 117659959279767) (lf 117659959279767)) (node (lf 4094074909) (lf 8855392020763685584954) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 1071967772794011722) (lf 14832804045) (lf 14832804045)) (lf 3449251)) (node (node (lf 270361) (lf 6420241643651337650206) (lf 270361) (lf 270361)) (node (lf 127008023060679) (lf 9298276025712291807322) (lf 127008023060679) (lf 127008023060679)) (node (lf 991305) (lf 13556596748) (lf 991305) (lf 991305)) (lf 3359055)) (node (node (lf 131403384938639) (lf 7600878305864728363048) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436416017) (lf 1157555955648282638) (lf 5436416017) (lf 5436416017)) (node (lf 16577896691) (lf 1098969578610147350) (lf 16577896691) (lf 16577896691)) (lf 7895891089861657165840)) (node (node (lf 105015642742935) (lf 8855274920576303972398) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798001593970114710) (lf 2105580) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204713140459) (lf 16376217674) (lf 140204713140459) (lf 140204713140459)) (lf 6862891440528599253016))))) (node (node (node (node (node (lf 319497) (lf 6198817661073102192664) (lf 319497) (lf 319497)) (node (lf 9076653869361651925142) (lf 8855337970971087274030) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385289) (lf 17248993398) (lf 5973385289) (lf 5973385289)) (node (lf 140204578857147) (lf 16376283218) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 84628054252200188107194376) (lf 9371702679952213475356) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107381) (lf 9371909862027747311674) (lf 12685107381) (lf 12685107381)) (node (lf 16980353181) (lf 1157562556744679498) (lf 16980353181) (lf 16980353181)) (lf 3408145)) (node (node (lf 1319057) (lf 6862972508620426952734) (lf 1319057) (lf 1319057)) (node (lf 126458200178887) (lf 9372081032898448162936) (lf 126458200178887) (lf 126458200178887)) (node (lf 7583899689) (lf 137454792163340) (lf 7583899689) (lf 7583899689)) (lf 3293523)) (node (node (lf 8781505959783715618958) (lf 7379535391378320605224) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448465) (lf 2105364) (lf 14027448465) (lf 14027448465)) (node (lf 16577880275) (lf 9224173760060007530518) (lf 16577880275) (lf 16577880275)) (lf 6862891436130552741904))) (node (node (node (lf 42334217805837) (lf 6715398552731947221016) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622745) (lf 9298140893534214635566) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 134151559979046) (lf 1794139) (lf 1794139)) (node (lf 1711438235534327868) (lf 1098989371161919530) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 102265185861787) (lf 6863008536317934354460) (lf 102265185861787) (lf 102265185861787)) (node (lf 4228243487) (lf 9298113886230101524552) (lf 4228243487) (lf 4228243487)) (node (lf 14967038159) (lf 1157560360137310318) (lf 14967038159) (lf 14967038159)) (lf 3293467)) (node (node (lf 101166882300070) (lf 9150404802561591132190) (lf 101166882300070) (lf 101166882300070)) (node (lf 119860593524939) (lf 93469293232136) (lf 119860593524939) (lf 119860593524939)) (node (lf 132507057627309) (lf 97866064740366) (lf 132507057627309) (lf 132507057627309)) (lf 3539297)) (node (node (lf 16174686381) (lf 9371864816135868874792) (lf 16174686381) (lf 16174686381)) (node (lf 133055269994707) (lf 1157522970835828758) (lf 133055269994707) (lf 133055269994707)) (node (lf 1135043461982617780) (lf 135250265948186) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 7822131135164449013776))) (node (node (node (lf 44531361882121) (lf 8855337958876459368472) (lf 44531361882121) (lf 44531361882121)) (node (lf 103916399648939) (lf 9150512902146787754038) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003676356819) (lf 1157560355573907498) (lf 138003676356819) (lf 138003676356819)) (lf 115457138711701987074490430)) (node (node (lf 990895282853224602) (lf 7822320292945868685340) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564861) (lf 8043744299713359953998) (lf 1564861) (lf 1564861)) (node (lf 1827025) (lf 134150753566728) (lf 1827025) (lf 1827025)) (lf 3457325)) (node (node (lf 128654538801323) (lf 7822347315643144585246) (lf 128654538801323) (lf 128654538801323)) (node (lf 61028331806795) (lf 141298384551948) (lf 61028331806795) (lf 61028331806795)) (node (lf 140203907735783) (lf 11140382740) (lf 140203907735783) (lf 140203907735783)) (lf 3539321)) (node (node (lf 133053390700723) (lf 9150566937645734903848) (lf 133053390700723) (lf 133053390700723)) (node (lf 1761367) (lf 747686059164614682) (lf 1761367) (lf 1761367)) (node (lf 140204310421719) (lf 97867943788586) (lf 140204310421719) (lf 140204310421719)) (lf 7822203192758487072784))) (node (node (node (lf 47830836387863) (lf 7379409283991684235292) (lf 47830836387863) (lf 47830836387863)) (node (lf 7010609527555859234970) (lf 8855337977568157040698) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389369947) (lf 129755660951622) (lf 8389369947) (lf 8389369947)) (lf 2105599)) (node (node (lf 105014032031887) (lf 9150566931048665137180) (lf 105014032031887) (lf 105014032031887)) (node (lf 14295867593) (lf 9298239993616737894484) (lf 14295867593) (lf 14295867593)) (node (lf 16242262246) (lf 134151827439624) (lf 16242262246) (lf 16242262246)) (lf 3522881)) (node (node (lf 97318524510375) (lf 7600842277067709333544) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609439662223) (lf 1157518572252381198) (lf 122609439662223) (lf 122609439662223)) (node (lf 9372026984762097385646) (lf 93468555034646) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3408255)) (node (node (lf 65424633159703) (lf 9298122878036193493036) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 1157562553523453978) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315055288) (lf 137450899849266) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 8043708236831480463376)))) (node (node (node (node (lf 581647) (lf 7600770210677578252312) (lf 581647) (lf 581647)) (node (lf 3825655861) (lf 7896134300734210031662) (lf 3825655861) (lf 3825655861)) (node (lf 5973286937) (lf 1157518573862993958) (lf 5973286937) (lf 5973286937)) (node (lf 138005018534075) (lf 1999084) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 972878685320454294) (lf 9297933718055750565916) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685058221) (lf 9371927876426256826426) (lf 12685058221) (lf 12685058221)) (node (lf 8523604059) (lf 134154512769106) (lf 8523604059) (lf 8523604059)) (lf 3522833)) (node (node (lf 1324087980348211239) (lf 8043564129339985739806) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14027399367) (lf 141303753916449) (lf 14027399367) (lf 14027399367)) (node (lf 15906726091) (lf 6124994650483552600078) (lf 15906726091) (lf 15906726091)) (lf 3424597)) (node (node (lf 3288719377) (lf 8043618178033072422952) (lf 3288719377) (lf 3288719377)) (node (lf 16174948553) (lf 111061479538708) (lf 16174948553) (lf 16174948553)) (node (lf 16309182643) (lf 1099009161029337110) (lf 16309182643) (lf 16309182643)) (lf 7895909104260166680592))) (node (node (node (lf 43433863553039) (lf 7379517368183718068248) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622809) (lf 9372080992216517935150) (lf 16711622809) (lf 16711622809)) (node (lf 52232909840411) (lf 1125991177113255974) (lf 52232909840411) (lf 52232909840411)) (node (lf 139104664527069) (lf 1108019660698075186) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 119859250970779) (lf 9297978754052024352796) (lf 119859250970779) (lf 119859250970779)) (node (lf 12819325103) (lf 9298122893429356281928) (lf 12819325103) (lf 12819325103)) (node (lf 14966972575) (lf 1157562559697469558) (lf 14966972575) (lf 14966972575)) (lf 3522845)) (node (node (lf 101166882300070) (lf 7527109338470707314718) (lf 101166882300070) (lf 101166882300070)) (node (lf 1679437) (lf 130852689133576) (lf 1679437) (lf 1679437)) (node (lf 1080994218401956012) (lf 15838855182) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3309935)) (node (node (lf 1466419) (lf 9150512894450206359592) (lf 1466419) (lf 1466419)) (node (lf 48933972369429) (lf 1157536164975558678) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528440148023) (lf 134156257542170) (lf 66528440148023) (lf 66528440148023)) (lf 6420223621556246741008))) (node (node (node (lf 114910844559503) (lf 7896161310237346398232) (lf 114910844559503) (lf 114910844559503)) (node (lf 138001394393259) (lf 9150548930943806783542) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003676356763) (lf 1157536166854606898) (lf 138003676356763) (lf 138003676356763)) (lf 140204578824415)) (node (node (lf 34636696870935) (lf 8043699236229295472668) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105535) (lf 9371909873022863589454) (lf 2105535) (lf 2105535)) (node (lf 1810641) (lf 13288128520) (lf 1810641) (lf 1810641)) (lf 3309875)) (node (node (lf 11068316686594672508940) (lf 7896161313535881281566) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 61028197523471) (lf 17248911372) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507191861423) (lf 1933332) (lf 132507191861423) (lf 132507191861423)) (lf 3277179)) (node (node (lf 134702591025331) (lf 9298239969427482083368) (lf 134702591025331) (lf 134702591025331)) (node (lf 65427317907479) (lf 801729254693158938) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204310192311) (lf 15839084586) (lf 140204310192311) (lf 140204310192311)) (lf 9371729694952907980816))) (node (node (node (lf 118208171548823) (lf 7895918118056491204636) (lf 118208171548823) (lf 118208171548823)) (node (lf 9224218816401005428890) (lf 7896134307331279798330) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241820701) (lf 141303620354118) (lf 6241820701) (lf 6241820701)) (lf 3187075)) (node (node (lf 8191075032088930599054) (lf 9372062967922403770396) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14228750536) (lf 9298140915524447191126) (lf 14228750536) (lf 14228750536)) (node (lf 16577781959) (lf 134156391399432) (lf 16577781959) (lf 16577781959)) (lf 3457353)) (node (node (lf 105015105904807) (lf 8855220874082240544808) (lf 105015105904807) (lf 105015105904807)) (node (lf 8781650092566125297806) (lf 1157533965415399438) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192107185) (lf 115458787917846) (lf 132507192107185) (lf 132507192107185)) (lf 5829855753602429288464)) (node (node (lf 101717107957911) (lf 7822239238048180518958) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976533143) (lf 17248370730) (lf 122609976533143) (lf 122609976533143)) (node (lf 69827377979451) (lf 130855172161606) (lf 69827377979451) (lf 69827377979451)) (lf 9298113855443775946768)))) (node (node (node (node (lf 1677860873) (lf 8855148807692109463576) (lf 1677860873) (lf 1677860873)) (node (lf 8120639541) (lf 9298086850338686091310) (lf 8120639541) (lf 8120639541)) (node (lf 16711885015) (lf 909818394999078950) (lf 16711885015) (lf 16711885015)) (node (lf 9372081034555501002938) (lf 16510779510) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 50029859676187) (lf 7527055294175667142684) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091053) (lf 9298276008120105762874) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 141303218012270) (lf 6376054815) (lf 6376054815)) (lf 3424537)) (node (node (lf 127005875364007) (lf 8043591150937750011934) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 88520215609352) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943787) (lf 7748308128972945932302) (lf 16040943787) (lf 16040943787)) (lf 3424599)) (node (node (lf 7583703081) (lf 9371783751342576058408) (lf 7583703081) (lf 7583703081)) (node (lf 1728595) (lf 137449758998548) (lf 1728595) (lf 1728595)) (node (lf 139104933028053) (lf 93468823470106) (lf 139104933028053) (lf 139104933028053)) (lf 9371648630159615164432))) (node (node (node (lf 113811198828687) (lf 8855256894083166552088) (lf 113811198828687) (lf 113811198828687)) (node (lf 33539064422427) (lf 8043618185729653817398) (lf 33539064422427) (lf 33539064422427)) (node (lf 67626072694811) (lf 1157533967294447658) (lf 67626072694811) (lf 67626072694811)) (lf 9445872510601273245884)) (node (node (lf 33537051025421) (lf 7822257242551085383708) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819292319) (lf 9371927884122838220872) (lf 12819292319) (lf 12819292319)) (node (lf 778321) (lf 747675606019325960) (lf 778321) (lf 778321)) (lf 3211559)) (node (node (lf 163830319906859) (lf 8043618172535514284062) (lf 163830319906859) (lf 163830319906859)) (node (lf 130306155323595) (lf 135250735710216) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826572574799) (lf 137448483930126) (lf 69826572574799) (lf 69826572574799)) (lf 3211639)) (node (node (lf 168229171806259) (lf 9298113868637915480104) (lf 168229171806259) (lf 168229171806259)) (node (lf 1531274456747122708) (lf 141303083089942) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 1684415537855774774) (lf 108862791794726) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 7822176171160722800656))) (node (node (node (lf 29139004497941) (lf 9371909843336049639448) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001528610995) (lf 9150566945342316298294) (lf 138001528610995) (lf 138001528610995)) (node (lf 138003407790235) (lf 141303620190258) (lf 138003407790235) (lf 138003407790235)) (lf 9445881521099733975230)) (node (node (lf 52231030431771) (lf 9371873816738053865500) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105533) (lf 9371927887421373104206) (lf 2105533) (lf 2105533)) (node (lf 2105561) (lf 15972810760) (lf 2105561) (lf 2105561)) (lf 3359031)) (node (node (lf 103365905588394) (lf 9298122870339612098590) (lf 103365905588394) (lf 103365905588394)) (node (lf 114912858300559) (lf 725162012908371982) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773452495) (lf 945849385739436052) (lf 140203773452495) (lf 140203773452495)) (lf 3391869)) (node (node (lf 134152768102578) (lf 9372080988917983051816) (lf 134152768102578) (lf 134152768102578)) (node (lf 119311441748167) (lf 1157536165243994138) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372063017957968232630) (lf 137450362978346) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 7896044212248988041232))) (node (node (node (lf 117658348617879) (lf 9297870667660967264284) (lf 117658348617879) (lf 117658348617879)) (node (lf 4094124077) (lf 9298086856935755857978) (lf 4094124077) (lf 4094124077)) (node (lf 14832853197) (lf 945866983227408458) (lf 14832853197) (lf 14832853197)) (lf 3318163)) (node (node (lf 1318945) (lf 7822176178857304195102) (lf 1318945) (lf 1318945)) (node (lf 1468220762757857351) (lf 9372081014206750490710) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 991345) (lf 11140382732) (lf 991345) (lf 991345)) (lf 3293515)) (node (node (lf 131403384971407) (lf 7379508369780556333096) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436465225) (lf 129753177767950) (lf 5436465225) (lf 5436465225)) (node (lf 9445818464107209818288) (lf 135249997512726) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 7379382255796850196496)) (node (node (lf 100617327796375) (lf 9371765740242601426990) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 17248600134) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1702429936701104186) (lf 115462277578826) (lf 1702429936701104186) (lf 1702429936701104186)) (lf 9372080975723843518480)))) (node (node (node (node (lf 40134926082057) (lf 7379454317788934766616) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416639145) (lf 9150548926545760272430) (lf 12416639145) (lf 12416639145)) (node (lf 14564368537) (lf 129753513467942) (lf 14564368537) (lf 14564368537)) (node (lf 2072701) (lf 1098976176753754150) (lf 2072701) (lf 2072701))) (node (node (lf 1270064576834289691) (lf 9297942725255005323292) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228341791) (lf 9298086864632337252424) (lf 4228341791) (lf 4228341791)) (node (lf 14967070935) (lf 137454792482938) (lf 14967070935) (lf 14967070935)) (lf 3162395)) (node (node (lf 126456052383911) (lf 7822239229252087496734) (lf 126456052383911) (lf 126456052383911)) (node (lf 120410416455883) (lf 88521021014024) (lf 120410416455883) (lf 120410416455883)) (node (lf 9224444023324234301610) (lf 7453178238191565750286) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3440993)) (node (node (lf 11879702673) (lf 8855337967672552390696) (lf 11879702673) (lf 11879702673)) (node (lf 185823505596499) (lf 747686058896179222) (lf 185823505596499) (lf 185823505596499)) (node (lf 1135043461982863572) (lf 115459056353306) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 6715326490739862650896))) (node (node (node (lf 927837191354318991) (lf 7379535382582227583000) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 67623924949035) (lf 8855337975369133785142) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510733439131) (lf 141303083253802) (lf 121510733439131) (lf 121510733439131)) (lf 69827243663455)) (node (node (lf 85837127663781805736230924) (lf 9150422815860589019164) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17114325151) (lf 9372062992111659581512) (lf 17114325151) (lf 17114325151)) (node (lf 729121) (lf 747680004065902600) (lf 729121) (lf 729121)) (lf 3244331)) (node (node (lf 129205167038635) (lf 9371783745845017919518) (lf 129205167038635) (lf 129205167038635)) (node (lf 15906513101) (lf 10804690956) (lf 15906513101) (lf 15906513101)) (node (lf 1648386740367253582) (lf 891795194289242132) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 3408249)) (node (node (lf 102266796671155) (lf 9150548923247225389096) (lf 102266796671155) (lf 102266796671155)) (node (lf 16443416787) (lf 1125988427595989014) (lf 16443416787) (lf 16443416787)) (node (lf 140204444672183) (lf 130853024677926) (lf 140204444672183) (lf 140204444672183)) (lf 7600833256674315042832))) (node (node (node (lf 1243039680132513813) (lf 6420178592157042720796) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 102816351084699) (lf 9298239977124063477814) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029609626) (lf 909835987185123398) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1056895)) (node (node (lf 86441664369572614550765582) (lf 8855401011470265925660) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1450145) (lf 9372081009808703979598) (lf 1450145) (lf 1450145)) (node (lf 9445732885817342951584) (lf 891803990382395400) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3408193)) (node (node (lf 25841409253391) (lf 9298140884738121613342) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717255) (lf 10805690382) (lf 131405532717255) (lf 131405532717255)) (node (lf 9372026984762366017742) (lf 84672461881366) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3506557)) (node (node (lf 31339772796967) (lf 8855274919476792344620) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441649815) (lf 1071945232335880218) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872528070710259286072) (lf 15839150130) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 9150485859658302554128))) (node (node (node (lf 13745439023113) (lf 7822176177757792567324) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107765) (lf 8043744288718243676218) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 1157555959674814538) (lf 16980353237) (lf 16980353237)) (lf 3482023)) (node (node (lf 270353) (lf 6862963501421172195358) (lf 270353) (lf 270353)) (node (lf 127008023109831) (lf 9372063002007264231514) (lf 127008023109831) (lf 127008023109831)) (node (lf 991273) (lf 1933324) (lf 991273) (lf 991273)) (lf 3457359)) (node (node (lf 7010555477762724118670) (lf 7896026211044618059816) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7583965201) (lf 141303619895310) (lf 7583965201) (lf 7583965201)) (node (lf 16846332147) (lf 7748398205363540017174) (lf 16846332147) (lf 16846332147)) (lf 9297843639466133225488)) (node (node (lf 135802505322663) (lf 9150422825756193669166) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 17248927854) (lf 1777753) (lf 1777753)) (node (lf 139105067229403) (lf 135253487173706) (lf 139105067229403) (lf 139105067229403)) (lf 7379400274593406222360))))) (node (node (node (node (node (lf 581641) (lf 6420178589958019465240) (lf 581641) (lf 581641)) (node (lf 9076626847213796245654) (lf 9150485876150976970798) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901717) (lf 16778535034) (lf 8120901717) (lf 8120901717)) (node (lf 140204578791643) (lf 135254024044626) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 101165808427158) (lf 6862963500321660567580) (lf 101165808427158) (lf 101165808427158)) (node (lf 12685107373) (lf 8855419042361449857082) (lf 12685107373) (lf 12685107373)) (node (lf 1826911) (lf 129756466258002) (lf 1826911) (lf 1826911)) (lf 3440913)) (node (node (lf 1368103) (lf 7600842271570151194654) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 88520216551438) (lf 1646665) (lf 1646665)) (node (lf 8120770601) (lf 9529622542) (lf 8120770601) (lf 8120770601)) (lf 3342675)) (node (node (lf 8781505959233624260750) (lf 7600896320263237877800) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432137) (lf 91270269943828) (lf 14027432137) (lf 14027432137)) (node (lf 16577880243) (lf 9224263832052555104278) (lf 16577880243) (lf 16577880243)) (lf 7379400270195359711248))) (node (node (node (lf 1171471) (lf 7379481339386699038744) (lf 1171471) (lf 1171471)) (node (lf 16711622837) (lf 9371927869829187059758) (lf 16711622837) (lf 16711622837)) (node (lf 51133398278171) (lf 141303620091942) (lf 51133398278171) (lf 51133398278171)) (node (lf 139105067245805) (lf 1108019660161204266) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 119857371906203) (lf 7896026204447548293148) (lf 119857371906203) (lf 119857371906203)) (node (lf 8523341871) (lf 8043744296414825070664) (lf 8523341871) (lf 8523341871)) (node (lf 17114587351) (lf 1157562559160598638) (lf 17114587351) (lf 17114587351)) (lf 3326235)) (node (node (lf 101166882300070) (lf 9297978755151535980574) (lf 101166882300070) (lf 101166882300070)) (node (lf 128656686547147) (lf 108862456250376) (lf 128656686547147) (lf 128656686547147)) (node (lf 139104127393965) (lf 108861181181966) (lf 139104127393965) (lf 139104127393965)) (lf 3211631)) (node (node (lf 11879653521) (lf 7896134297435675148328) (lf 11879653521) (lf 11879653521)) (node (lf 133055538430163) (lf 891801246972297238) (lf 133055538430163) (lf 133055538430163)) (node (lf 2023543) (lf 137449289236506) (lf 2023543) (lf 2023543)) (lf 7895918111459421437968))) (node (node (node (lf 82209907429036952849072140) (lf 9298059816646293913624) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 103916399648923) (lf 7896161326730020814902) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245066907) (lf 1157562554597195818) (lf 122610245066907) (lf 122610245066907)) (lf 140204578889967)) (node (node (lf 120958896832669) (lf 7896107269240841109532) (lf 120958896832669) (lf 120958896832669)) (node (lf 1564857) (lf 8855401038958056620110) (lf 1564857) (lf 1564857)) (node (lf 2105567) (lf 11140382728) (lf 2105567) (lf 2105567)) (lf 3195187)) (node (node (lf 128655344107691) (lf 7896134291938117009438) (lf 128655344107691) (lf 128655344107691)) (node (lf 61028197556295) (lf 97867339808780) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192058063) (lf 11408850964) (lf 132507192058063) (lf 132507192058063)) (lf 3187075)) (node (node (lf 1482805) (lf 9298140890235679752232) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 1157516374034399258) (lf 65426781003847) (lf 65426781003847)) (node (lf 135805995245751) (lf 108863060230186) (lf 135805995245751) (lf 135805995245751)) (lf 7895990169053459496976))) (node (node (node (lf 47832447000599) (lf 7526983236581629083676) (lf 47832447000599) (lf 47832447000599)) (node (lf 9224227824150620029098) (lf 9150485882748046737466) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241869853) (lf 141303083483206) (lf 6241869853) (lf 6241869853)) (lf 2105597)) (node (node (lf 122606218076303) (lf 9298140883638609985564) (lf 122606218076303) (lf 122606218076303)) (node (lf 1679561) (lf 9372026969911710318676) (lf 1679561) (lf 1679561)) (node (lf 16577847527) (lf 134152364376072) (lf 16577847527) (lf 16577847527)) (lf 3547567)) (node (node (lf 97318524510351) (lf 7822203205952626606120) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405532684431) (lf 801729253887852558) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372022478413690945710) (lf 97866601611286) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3506559)) (node (node (lf 93696104730989123407855638) (lf 6863008546213539004462) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 11141390374) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410180837560) (lf 111063962566726) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 9371873810140984098832)))) (node (node (node (node (lf 319511) (lf 7822131139562495524888) (lf 319511) (lf 319511)) (node (lf 3825655833) (lf 8043708253324154880046) (lf 3825655833) (lf 3825655833)) (node (lf 8120901657) (lf 1157522971909570598) (lf 8120901657) (lf 8120901657)) (node (lf 138004481663163) (lf 16779149434) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 118759605141657) (lf 9371720694350722990108) (lf 118759605141657) (lf 118759605141657)) (node (lf 12685058205) (lf 9150666026733141884986) (lf 12685058205) (lf 12685058205)) (node (lf 6376087583) (lf 141303620452434) (lf 6376087583) (lf 6376087583)) (lf 3178773)) (node (node (lf 100617059377319) (lf 8855220868584682405918) (lf 100617059377319) (lf 100617059377319)) (node (lf 14564270279) (lf 137449759055994) (lf 14564270279) (lf 14564270279)) (node (lf 15906726059) (lf 6272568603073497448462) (lf 15906726059) (lf 15906726059)) (lf 3490133)) (node (node (lf 3288703017) (lf 8855274917277769089064) (lf 3288703017) (lf 3288703017)) (node (lf 14027399313) (lf 141301337702420) (lf 14027399313) (lf 14027399313)) (node (lf 9224480056519836713138) (lf 1108019658819026966) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 8043483056850111528976))) (node (node (node (lf 5301854223) (lf 7600878297068635340824) (lf 5301854223) (lf 5301854223)) (node (lf 9150418326558640242840) (lf 8043618184630142189620) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 67626341195803) (lf 1157562554328760358) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445872513900345131196) (lf 1126029662771691594) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15944730714125) (lf 7379535384781250838556) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325087) (lf 9371909869724328706120) (lf 12819325087) (lf 12819325087)) (node (lf 17114587295) (lf 98312) (lf 17114587295) (lf 17114587295)) (lf 3359007)) (node (node (lf 12349472937) (lf 7600896314765679738910) (lf 12349472937) (lf 12349472937)) (node (lf 1495245659191222346) (lf 141303216979976) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 1135037413930401964) (lf 130851414065166) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3375473)) (node (node (lf 1378133375436881971) (lf 9298086847040151207976) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 51132995624981) (lf 945844442500841494) (lf 51132995624981) (lf 51132995624981)) (node (lf 69826975031351) (lf 1108019659087462426) (lf 69826975031351) (lf 69826975031351)) (lf 6715371526736136437776))) (node (node (node (lf 936845490254913678) (lf 8855392002071987912728) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 138001394393243) (lf 9298122883533751631926) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003407855819) (lf 1157540564901183538) (lf 138003407855819) (lf 138003407855819)) (lf 140204578824383)) (node (node (lf 52228882915351) (lf 7896134290838605381660) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548473) (lf 8855419053356566134862) (lf 1548473) (lf 1548473)) (node (lf 2105565) (lf 13556596744) (lf 2105565) (lf 2105565)) (lf 3326259)) (node (node (lf 1351112876781576204) (lf 8043735266125826129950) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 100949364644900102929465414) (lf 130852689133580) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773485263) (lf 15972810772) (lf 140203773485263) (lf 140203773485263)) (lf 3309947)) (node (node (lf 134702859460787) (lf 9372026945722454507560) (lf 134702859460787) (lf 134702859460787)) (node (lf 65426780905495) (lf 1157522971104264218) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805189939383) (lf 130853293113386) (lf 135805189939383) (lf 135805189939383)) (lf 7379517363785671557136))) (node (node (node (lf 118209782161559) (lf 8043492070646436053020) (lf 118209782161559) (lf 118209782161559)) (node (lf 9224227823600260169882) (lf 8043708259921224646714) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369933) (lf 1157560357452955718) (lf 8389369933) (lf 8389369933)) (lf 3219847)) (node (node (lf 8191210140627843104918) (lf 9372080982320913285148) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630279) (lf 9371927891819419615318) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 9529573388) (lf 16577781927) (lf 16577781927)) (lf 3195211)) (node (node (lf 96218744414351) (lf 9150368779262130241576) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125265038) (lf 1157536164438687758) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057660081) (lf 15838920726) (lf 132507057660081) (lf 132507057660081)) (lf 6198790635077291409424)) (node (node (lf 101717107859607) (lf 7896026214343152943150) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 11946696754) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727731871803) (lf 16376184902) (lf 68727731871803) (lf 68727731871803)) (lf 9371900831738748370960)))) (node (node (node (node (lf 22541666230281) (lf 9297870665461944008728) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825541145) (lf 9371873826633658515502) (lf 3825541145) (lf 3825541145)) (node (lf 14564384921) (lf 1157536166049300518) (lf 14564384921) (lf 14564384921)) (node (lf 9372081034554964132026) (lf 16779214970) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 50031738724379) (lf 7600842270470639566876) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091037) (lf 9372062984415078187066) (lf 16980091037) (lf 16980091037)) (node (lf 8523604047) (lf 17248977132) (lf 8523604047) (lf 8523604047)) (lf 3473689)) (node (node (lf 100067236446375) (lf 6863008537417445982238) (lf 100067236446375) (lf 100067236446375)) (node (lf 181424653697099) (lf 10804690952) (lf 181424653697099) (lf 181424653697099)) (node (lf 16846250187) (lf 8781325797102559870990) (lf 16846250187) (lf 16846250187)) (lf 3318163)) (node (node (lf 7583703057) (lf 7600959370658021179432) (lf 7583703057) (lf 7583703057)) (node (lf 50033618231379) (lf 725164212468531222) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028021) (lf 97866870046746) (lf 139104933028021) (lf 139104933028021)) (lf 6198817656675055681552))) (node (node (node (lf 95668115996815) (lf 9150404799263056248856) (lf 95668115996815) (lf 95668115996815)) (node (lf 67624059232283) (lf 8855274924974350483510) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626072629275) (lf 1157536166317735978) (lf 67626072629275) (lf 67626072629275)) (lf 2089087)) (node (node (lf 51129237069837) (lf 7896044218846057807900) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325175) (lf 9298239987019668127816) (lf 17114325175) (lf 17114325175)) (node (lf 761945) (lf 1071934784021839880) (lf 761945) (lf 761945)) (lf 3424553)) (node (node (lf 163831125213227) (lf 8855274911780210950174) (lf 163831125213227) (lf 163831125213227)) (node (lf 14832738507) (lf 141303753916424) (lf 14832738507) (lf 14832738507)) (node (lf 69826572574767) (lf 7748380186566983991310) (lf 69826572574767) (lf 69826572574767)) (lf 3252619)) (node (node (lf 102816619602099) (lf 9371900844932887904296) (lf 102816619602099) (lf 102816619602099)) (node (lf 14564368595) (lf 1157555956185153558) (lf 14564368595) (lf 14564368595)) (node (lf 140204444672243) (lf 111061815083046) (lf 140204444672243) (lf 140204444672243)) (lf 7895963147455695224848))) (node (node (node (lf 46731190542357) (lf 9298239960631389061144) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911211163) (lf 9298140897932261146678) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029675210) (lf 1107983375673507890) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9445881521099197104318)) (node (node (lf 86441664234464075638292494) (lf 7896161312436369653788) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1515697) (lf 9150666037728258162766) (lf 1515697) (lf 1515697)) (node (lf 1777825) (lf 1998856) (lf 1777825) (lf 1777825)) (lf 3359035)) (node (node (lf 1062952877965025450) (lf 9371909846634584522782) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 131405666967751) (lf 1157507577135939598) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773452463) (lf 945864778902454292) (lf 140203773452463) (lf 140203773452463)) (lf 3416479)) (node (node (lf 134153036538034) (lf 7527055302971760164908) (lf 134153036538034) (lf 134153036538034)) (node (lf 135804250415315) (lf 1157540563290570778) (lf 135804250415315) (lf 135804250415315)) (node (lf 9150697582724241866934) (lf 108863597101106) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 8043618164838932889616))) (node (node (node (lf 963870386419859607) (lf 9371657643955939688476) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4094124061) (lf 9371873833230728282170) (lf 4094124061) (lf 4094124061)) (node (lf 16980353243) (lf 1157540566511796298) (lf 16980353243) (lf 16980353243)) (lf 3350935)) (node (node (lf 270367) (lf 7895963155152276619294) (lf 270367) (lf 270367)) (node (lf 118211393167559) (lf 9150666044325327929434) (lf 118211393167559) (lf 118211393167559)) (node (lf 925769) (lf 11408850956) (lf 925769) (lf 925769)) (lf 3342667)) (node (node (lf 105015105872015) (lf 6863008542915004121128) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465169) (lf 141303083024398) (lf 5436465169) (lf 5436465169)) (node (lf 1153054011731607728) (lf 137449020801046) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 7600743184681767469072)) (node (node (lf 135801968418983) (lf 7896044228741662457902) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076770979996205891734) (lf 17248632906) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1702428837122097210) (lf 15839346762) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 5829873772398985314328)))) (node (node (node (node (lf 24740957921293) (lf 7895963151853741735960) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639129) (lf 9371909855430677545006) (lf 12416639129) (lf 12416639129)) (node (lf 16711885001) (lf 141303083221030) (lf 16711885001) (lf 16711885001)) (node (lf 1711438235534573660) (lf 1062958374851231782) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 120407194837147) (lf 9371729701549977747484) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341883) (lf 9371873840927309676616) (lf 8523341883) (lf 8523341883)) (node (lf 14967070927) (lf 141304023318650) (lf 14967070927) (lf 14967070927)) (lf 3195163)) (node (node (lf 126456052433063) (lf 7896026205547059920926) (lf 126456052433063) (lf 126456052433063)) (node (lf 129207314784459) (lf 1318920) (lf 129207314784459) (lf 129207314784459)) (node (lf 130307900154029) (lf 8781343811501069385742) (lf 130307900154029) (lf 130307900154029)) (lf 3473761)) (node (node (lf 16174686383) (lf 9150485872852442087464) (lf 16174686383) (lf 16174686383)) (node (lf 120410953392339) (lf 1157516373765963798) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982863540) (lf 15838953498) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 6862900443329807499280))) (node (node (node (lf 113261375897743) (lf 8043618169236979400728) (lf 113261375897743) (lf 113261375897743)) (node (lf 67623924949019) (lf 9150485880549023481910) (lf 67623924949019) (lf 67623924949019)) (node (lf 121510733373595) (lf 1071950180607967274) (lf 121510733373595) (lf 121510733373595)) (lf 69827243663423)) (node (node (lf 103364831715482) (lf 9297996768450533867548) (lf 103364831715482) (lf 103364831715482)) (node (lf 516153) (lf 9372026965513663807564) (lf 516153) (lf 516153)) (node (lf 106390194915959185433296928) (lf 891795194289242120) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3260715)) (node (node (lf 129205167055019) (lf 9150485867354883948574) (lf 129205167055019) (lf 129205167055019)) (node (lf 15906611405) (lf 17247141900) (lf 15906611405) (lf 15906611405)) (node (lf 1648386740367253550) (lf 909809593067159572) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3424633)) (node (node (lf 1089973376620331187) (lf 9298122875837170237480) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16443449557) (lf 1157562553255018518) (lf 16443449557) (lf 16443449557)) (node (lf 136905775440087) (lf 16375922726) (lf 136905775440087) (lf 136905775440087)) (lf 9371720687753653223440))) (node (node (node (lf 1237015) (lf 6641539521041959993372) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 9372026953419035902006) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224362949183415074970) (lf 1157536168196784198) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1056893)) (node (node (lf 87421577519247) (lf 9298122869240100470812) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105521) (lf 8855401042256591503444) (lf 2105521) (lf 2105521)) (node (lf 1925351) (lf 129753512460296) (lf 1925351) (lf 1925351)) (lf 3440961)) (node (node (lf 61026049810471) (lf 9371927861033094037534) (lf 61026049810471) (lf 61026049810471)) (node (lf 113813078204559) (lf 17248141326) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372026984762366017710) (lf 6567734527049943171094) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3539325)) (node (node (lf 30239992635415) (lf 9297996777246626889772) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976631495) (lf 1157555956453589018) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775554777) (lf 130853829984306) (lf 136905775554777) (lf 136905775554777)) (lf 7600977371862391160848))) (node (node (node (lf 31337759301641) (lf 7895963154052764991516) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094009373) (lf 8855401027962940342330) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 141303620386890) (lf 14832803997) (lf 14832803997)) (lf 3514795)) (node (node (lf 1319071) (lf 8043555122140730982430) (lf 1319071) (lf 1319071)) (node (lf 117661570236615) (lf 9298276037806919712880) (lf 117661570236615) (lf 117661570236615)) (node (lf 598057) (lf 15972810764) (lf 598057) (lf 598057)) (lf 3195219)) (node (node (lf 8781505959783715651750) (lf 8043600163634562908200) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448525) (lf 1157560353694859278) (lf 14027448525) (lf 14027448525)) (node (lf 16443662547) (lf 1098971777633435670) (lf 16443662547) (lf 16443662547)) (lf 5829873768000938803216)) (node (node (lf 135801968320663) (lf 9297996778346138517550) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401685) (lf 1999009) (lf 5973401685) (lf 5973401685)) (node (lf 139105067163867) (lf 137452510462026) (lf 139105067163867) (lf 139105067163867)) (lf 7895909108658213191704))))))
set_option maxRecDepth 524288 in
private def p28858 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b4e0cd810f02593b0e159810f1d863af2764cec908b13b46016802b100d3b3e2be84e49d9b127c26e4eab8cd63aaa5c2c4c709920b8a2bcc66b0af12e0e5c28b8305c520a6406802910511b7636e82c28787070c2c6858107853b2e035882e9d930e8c1d2858908b93b1e18e83409d8b15ec2e945d58baa13842ec4ec384123b062c381c29d7f08f40da47258d021c9275ec10f04011cfe33d873e9d77040424180c48e171d5c38547218cfe1c8425f4eb98ec61d8275bc31d08b13ad670484331bfd1b463ab86d09d67107c2f24eb187360274757c7011d5b1cdc3504eab871a15e2754c50b0a5d3a9e12a81f31d4b162c0e24ea383420a340aa4c07980e30241714ea18206023426a82e29d3f160c2724e9d8a32139274dc50b1d3313c42724e97851a068417140878206021a075c0ff01d53a5628584e497132e1c5c482e29d27128c22c4e9181fe040c4024c31986630c41714e8f981630341714e8d8e561afa72bc3171cae04da046c10301193a2e07f82af01d53a2618c8e87821a1c02741c6a51cf31c5c3a74e6f89d21392726c51b09c9392628a84e4972714545b24b8f8a360caa5b2c4e709c92d2e28c8b4a8daf1d8c36b4b4b84be0522599c51109c92b7632e864495b31c043a5c7370e95296e2c384e48e271d8c38946fb8ec61bea52cc66b0cce199456e853715b126460af816316c9261616f82d502b122ae26c82e105be013a3a3c66b0cd226444c28501131d1ad62c28e4c8cef19ac33486b48cdf19dc361405d80ba004c33784e917e919be009866f00ba144433386650b16184c12f82310c221094083866b05be0b342ae855f0686056c0be836306ce317c61a86738636395c09c466f80ba1444083866b0cd2199c33282d5059a19bc2c184e70c22184c726855f0ba2174c212823104ca0f140ed81750ce639b40058b728cdf0b3402e85110cd6199c33282d50cde15742b184e109d2184c132813b0a561a3a363c121166d19be166805d0a2219ac333866505aa19bc30b861104ca13842be855f02ea002c5be466f80ba144433586670cde0d7418e85290d1f004c633466f884a0d0c347805d0a22199c33284cf098e11642c4861304621394274801318de317c33786c90ce21bc418d46b98cd619a4282850714b51a3e02e851118aa15f434746b58a0a141c578468f89ca13a433ac013189519ce0058b68821b1cdc378405d8cce1994724805d0c2e18442be85830b12162c6478231021a1c1433a86cd18aa32a4337c1e1036904360868c5503c232a2086cca1059a041c16d8203195204341ce8e7918fe10cc5f0410d85aa041c26782e1021a0ca419580c50ce619bc5f046738cd2199452a85a914b119be335866905be0b341cb866f0b52296c4558537012a27cc4928035030919be33282eb149104365e1810705b60b7c0968c7f166610cc090897e80bb3924086805d09ca15f42c58c548cdb162c272405d8ce63924333866509c2184c118866f04be1ad46458c391c6a1ae4336868f191e2f5c33486670b3a167c1d581c7171e01740578b4a8d6b3924333866509c2184c33784cf098e19cc22c84250cd239e42ce83ab17fa097c5f682311c6a1af4338869d8e020e6a337c10d18aa13845c945b38d3a1d1c347410d899e131c3398459084a392433386651cde138430982311d063a14647810d03c23a2464841af815e026a086c4e10cce19a42cf81c70b3a06b4083866b09aa131c16d82cd035e1b1c33786b50e6a3a241018c911d0e0f141f885b50b660bf417d8a43021a140c2838a3c948714ec29b8a429d1313b40098c629d0f002c5b9810709e60d7c19382e505fd3a1627081ad0cd2199c743839d07360f141d5859d1d12002c5be8e85020e19ac33282db059a080c65483c718da0d7c73e85a914bf13d452f4e898cd219940ed81e10baa32a2743c4e10cd2199c38286750d9a06d40d981e1038e167c6548e8589da3902741c6690cce322c650859d0b3e0eac0e38e7e9d030f1c7364e7f836639ac1cd4e7b8e2e1c12737c6731c9239bc2be8e7a9cfb19ac334866514c2296c29a8a449cf7133c26384591cf319ac3338e71192d39de29a8a409ceb19ac3338e709ce719ac3338c951ce30ce42944e6f9c921392736c39d036a39ae38287170d9939a6652834718dd3936334866505b60b342e885d307d20802339ce490b12113c33386650c26393412f84250ce5399e057805c9ccb002c0098b6c9cc7077c5dd467397ee08c433586670ce60cb42948bfa972719a43338b5185b60b540e8859e8ce70c6437986730d4619a433382db05aa07442cf8bc301362e4c0578b509cc31cac3654e4d8462109433586671c9a310473085291929398663e866b0cce0cb418c86f50cea1b0472dc137029614ac64a4e4d8cd6199c5fd85290462396c212832d1c6a1b0433a86f5063219a43338e4c9cbf16bc5154e5d8b5a2b6a72dc6690cce392c6214e599caa0c6a72bc6c11cab1c5c37a4e538cd219941f285d09ca3135417082db07ce393e04780789c9b31fc725c3bd0b3939262858bfa9c8f19ac3328a21144e14d418d4e458e6e1af2721cbdf18fa10cc6454e41802631b271fcad50a6e2b3a71ec5d103f20fca71dc3e7075138e6007801317512e8e5db815f174538de335866502e2157a71ac15f027138ce33486670cca1754718c1b70b3d) (ReplayFast.packedGroup 6 0x394a442c45107e11a2e391868a8f7f065c1be80468d5711c479286ab0c491d563aa866509b2133c17082df05aa031c44289a5145a014c3df4b0187ce01d2516c66b0cce2c02442c6690cce0b6c16a8eff11091d5616f82d50eaa0552476c3990756167205dc4710506189405d86ab8eba1c8c355488f8af613923aac75505aa133c17080c70cd2199c16f82db145a056428f888f09e213942c08884911f0b7c16d82cd111e160412e84e5014a07140a484ed09d20824460c0df0309223e334866705b60b54442c1d105d616923aac6690cce0b7c16d82d5059a1d545a2826b04d2160444784f10b3a049c75088ed099e0b5417080c50cf219a43328b131109223e26782d505c2031433586670cca23045c88531111e26925a2c4d9099e01742be8b4d168a3cf427285170a160d0279ec66b0cce137c2788f138a56307a5a2c7550afa017479e850b09ca19e43aa805d0afa3cf428586691e26133c16a82e1018a199416f82db059a13c45308b45171202bc4424f3d85be0b540ab88c109e2307a5a6ca2d134a133c16a82e1018a19ac33386650a62223e5898b4d111e3b9c3ca4f139e2601742be8bc709e213942858bda9e273cf47898bda9e7b0b3416a875504d23bfe2c086690cce0bac2ce4b9189b2133c46088ed1c9a0d02460c13d09c91d5626782d505c203143328755179e2e4477f84e109c6052479e8f3f178621de58188e91182026443b4f3f85c23b6401a82e706012c0e581893d012a2a3279ec4cf05aa0b84062866b0cce14a45898f3b8cce199447788e9118217bc64f4eff8eaa2f3c5c884cf05aa0b8406286651dfe143c28d8bdb1626327c63c843711d13bfe3aa86690cce051c2ce8ea185d628b25e7c6670cca15f428c86129723133c2638f0308b51d5616a82df02aa1d545fd82eb1cc52cfe2bf8e3a96332c6459f823f048230ca59fcc470476316a42cc6670cca2162359c6670cca133c263845d08b2142c2c486128d031a043594b1997962f9411e8bce91d719ac33389a50a6223aa589cbdb169a02bc5c848ed8cd6199c287852a910b23b42818884932b19e43348665152e140c4ca4b03812e024c4af4a2d85be0b547898158913f199444f86670cca28b45138eff1401273e04b8be491d7199416f82d5169a055c3dfc88f0f2a00943df488f8042008c44746798cd6199426782e105aa19e406388ea90b3142c30b47f385aa133c17080c68cf3199433584d905c20b7c16d82d5059a19e402f80531d421fcc42c89cf134a0084589807d167d2c062988b4c95cf0b6c166820109de081233dc67b0e1a0ed24e7c66b0cca0b9c1758ab915ce2c0458c475585aa0b7c0aa866b0cce14c45fd46798cce19943358b03050611c432d89cf0cf21d543124f39804a2d3279bc21503952c66332866b09b20b7c17080530fe6135416d808f1632006442c4b018cd6199426a82e105b6015c0478858939f199433580f90cd22c0426c82e105be1a4c79b8859081e086404180530fe6005c79189ce9e6f135417082db011d3cd610a80f9081e01540404f338cd2199427781f70b0e174a354c0fb0d513b1633486651d893c0e33486671e051a563a086948dbf1b7c1614f3181f60214025870f8d2a1d04343467f8cfe1c3a797c16118451b563b186d49e5b142c29546998e461a62795cc13186a057c6354f298cd61994275817b0abd3c9e33586690cca2c0455e8adb15e628ac178853918d53c9614180bc9cc719ac33486670b3a138c29549a38cd619944d185011cc5268e335866513462ae2791c2df05b604ba780c66b0cce14aa344c6af0e3119f633e86888d5f1d8c3574e6b9e021c32354c0850d5202f239ac7490e690e6633486670cca15ec2e885d30b3e0f140ed81c7073239ac0d84f1d8cd2199478e4bb5976a314416d82cd040a32640f18a5e9e4319a433284ed0ba53c7e334866505b60b3410082030af613b478ec3ef0ba132266338c89078e326278dc4311de9398e28389ce9347140c4d14ac198b2398c6154abf830a0522346c6810d1926963328669158219ac55f82df05b6140c09789a49c6f145471b4f1984063c5e0f08a5e9e2b19ac33486670b3e138c29446a98d521d5c34947318cfa1cc2789c6670cd614c416f82d51dba0552788c4f11e1f04bc08e4f0d8cd6199c26f84f10a5632640f28c1e8ddb1ccc3764f0b85be0b6c0934f09886e31da783c27d0c493c163ab87549e0715fc7254f018e821d6234dc6810d35298616f82db09ca13c40934a5f8cca19a4530866b14bd3bfe04b85ef17c915966558c43047a31522b1c56509be158a77ec2d5059a01741344edf8b123b7a77dc58b04c2071277ccc3d192a057c60f4ef798e60d1c6534ef5847a39b2338c67117f63bce33586670a1214a2778c0a31ddf3b9c01c4eed84c20292775c4e906093ba606f80a69dcf1364772c2e105be014a771c0c7014d3b7e33386650c22114c02e46719dbe31f464a866b0cce14a42858ca709c63104298814b026a1af43388ee18e02328433486670b3a0eac1de8c8b08620e6a76fcedd0cd6199463c8c950a2a15742b184e902ea319c1a48b769dbb19ac333850f0a513b6e33284ab09b922360d0812e910f221c13c82751119221e4438281117d3b6616684c701e13b562098ed49daf12fc3208eb90e313b3608084791d993b561c082f70621)) (q (ReplayFast.packedGroup 6 0x3d9c2d585a913dd3d9e33286691cbe297c2d68a1e9ec70f3c5664f6181be00fa3e1c2f515da1f0c7858ee1939e18e45fe4e5b8cf228ac2818f0b12e51f0e17a82df059a05fc5768e5b09e613846528c2b1dc21f0c374823102721b0438b86f51c8e10c464883a907ce3d7e0078bba8f87137c3358667099e131c22b8f610dea1c5c36081350f863cf60a5852a9dc319ac33282db05aa0b34133820318b208f450089fb13ce14d464b8bca8e930bac1d347278e921c9a72dc2f515da3cf47af8f0b1cb618e44e74e5b85be0b340bf84df0cd6199c77087370d7a1bc47b086e90462396a7b0c42515760d0c18d4ee189c23b827afc2f51e7a0b3457682db05aa099c1018f0b1ebe308c6078639047a26527afc66b0cd2057c62981e1047a28dc51c850312ed3cf6652815f18552bb616f82db05aa0b346034abb807e028c57f4a6189c2137c33586690cce199416f82cd17023d745bd8b7f030618e433c89d1113e2b6c5be85010b3a2ddc54f82e50a51274633c84e109be19a43328a2b142e0d1c5b6850314c225ca17ac2f517ed19d628089bc85eb19d40ad84e91eaa139c27584df0cd619a43338f3d05ea2bb409c86c10e2e1bd47858e5717f614a41968319139e17ac4e889a109fa2aea7adc1e1189d3d5e27084d5098e0ea405680df07f13d466548f0319212bb6333866509aa131c118823d13aa3d443748c4b18b2313c1f883c70ce32bb42f68aee85eb3d5433a815b0ab23cf427384eb0a66133c263842508ae0bd47a881390d821c5c37a867106313d461188aff1e06159257fc4e105c2133c16d82d5059a071410480df15fd19d633a8bf69e773c0c63f4aff818e029233ac66b0cca158c1a184e91eaa13ac51382f50cea325c5fd4ab795fe27342838ab69caf136426a8310992f137c33586670a5214ac196814b1cad2f2e60f8c9903c2314251dc66714be28d42f58a3a8ceb13a427384eb046208f43748675181d2c0e1e38c4e93ab17c42f789d48dd3138416d82cd038a02b406f820885eb133c263842508ae0c6c37787490dd213ac78584e909be19ac33387c30a5214ac196814b1cae273c2f689d117ea138417a83c515a70bac1d249d18cd2199c27d84ff13a1273e33486650cf213e427a89d28f873c0c64b4133899e131c16f82d5059a09ac22e81330f86311c61b8bcb086e2c0c62089cf09e213b40bf8f571889273e6208c370cce199426c84c7186a0da41a3889b94ea2b542f68ad28f87133c263845d05aa0b3413586670f86226c6428bd504823cec4e7890e9e7731f416f82cd02fe04442778f5b1329226e3e182d5059a09ac26f866b0cce0b7c7a88f3b0a5214ac1968ebb029604d436087170dea0c5c18c889b17c210dc0bf834709e22f4a79dcf510f86133c263845d05aa0b3413582df1e7613c4276817f121e3d9c31c8c989e773d443e184cf098e117416a82cd04d613641b48f3b14ea32541a38c669eaf18e44874f518f860b54166826b09be19ac33382df193e14a4295832d1d76052c09a86c10e2e1bd418b889b1ea23bda3e1c4eb09d23d8c26f866b0cce3cf47ab85290a560cb40a581350d821c5c37a8319086e1f0a7abc4cf098e117479e853305aa0b341358f3b02721b0438b86f517b610dc4fc867306321564338c32d0ce13cf627484eb144d3ce60098c728267133c263845d05aa0b341358133188e30dc5e584371606310444f8f3d1e7229ba79ecc410cd2199426c84c706d213b417c8c450c722ad427d8afc9e73227c3328a590bda2b52581c2df05b60b5416684eb09d23a3c0098c3482670b5426f866b0cce0b7c4758133099e131c22e82d5059a09ac26c8b031e723cec64a815f113e29d479e836894eb199c3328a6f14ee17ac53a4f3b84822f6a79ccf5716070b5416f8156944f31cc4efc013185d04ce16f82d509be19ac3338f5502b619942b1813311d705542954133899e0b5417080c5098e1174166826b09b20b7c0ab834111d6277c0998a271ec231e2513c8b91e7229a24efc4cf098e11743338f5f13b6277c7b085eb190923ae26782d505c20314263845d059a09ac33288eb1e7600cc5818bda921f19944ea8a270bde28023e5c5350f9600ac4874f678cce329c3ef89ce9ecb136426384eb09e20da27b1cc170026317a7b0cbdb086e327a7afcbdb0482327a7aec4d9098e3d541b649cf93f217ac4ff489b8626133c263845d06320c5c5f0889b113f14ec29c8678913719ac44f853513f6226c2f889ce97c32f7c21b8ca68fbf2f7c1208ca68f872f942188bd71e062f823d1c7c30fbe00c43d14f5b8c72320a3e4cf590f5200c43e44f59805600b44864f5789be19ac333852b193d3d5626f84d9098e3d3c274836a9ea7280c54f853715313d46278817e9e9f19ac33282df059a158c2ae84eb02f93d3607c8057042e02127a5c59109c93d261498f428e5b150418b8e550e593d1e25086589cbf27cc72f8a1c9e8b0e1c23a84dc9e8704040634f418b0e0ea279fc2830c453c96037821f01153bfe20984a507021372750c5090acd394e27884e903091a2625f868901b902f607c827f003e02f25c8c2d305a20e2c0294b4d8cbe11ac312408b882e022a5a2c5830c2523ae26c84cf05be0b540ab834111d52c160b781488d671acc42c49d58cce19943348b050cf20b7c16d812f0a062752589c4ed0b0a) (ReplayFast.packedGroup 6 0x397c1958f6108a20fd23efc2d5059a099c35e89770266199416d896109de289c3ef8115040a3dac5bd8b7f16d228f431c823d14011f7e09989770d7a0b54166826712c2289c27784d5098e28cc53b890f0fbe0fc44fe89f70222262c31c8995138208f45818c4a9317135426383f10cd619a46378c5919222eec11e83c91502262c2818a7e93ef135426383f11cbe28746378c9117760f244fb490f85be0b340c1890f16fd29de09989770d7a0b54166826712c2289c51984ef0cd613542638a3d0fbe0fc44fe8a770c7214dc6378c5919222eec11e83c914fd29de27784df0cd6199c7388bb4947b1364263836f16d208f453b4a3389de13542638b7b14661f7c1f889fd81be01ea4e0c6690cca19e4579850313812586099897705aa0b3413382df02fe289c3358669147a28744fe89fb0a063c2c4b04a1d847a137c33586671ce23142487c4d5098e18e472f8885121d264606f80ac8fbf11447ab46bd92ee04cc16a82cd04d626445e186bd0fbe287412084e10cd619a45ed81c5022a044c4fe89fb0a0625825edc4ef1de1287626f866b0cce39c45ed47df89de13c4270866909aa131c6358ca50fbe395c0e281f502260fe45db89950e8e0f3c50e850315011af65e1899109de0b54166826b12ee199458c8e731eee1af431c8a010222265235ec4e10cd2199c62c81390d7a1cdc36481b3038e167c6544f7789c219a43338c5302721af439b86c90366071c2cf8ca09ce726442778bc316320b54166826b026639cc778ca7709be19ac3338ef10c7214dc54885eb150e3dbe18e852919313bc633486650cf213d454b4e7392ee04cc26f8e729467329426a84c707f228ca5e1ca2702652876335866909aa131c54785ab0b5228dc53f81f507f125a650e89690a06286a513c4df0cd6199c7388c9e93230b54166826b12ee19ac33482df05b605fc4c88a271de209045e14ef1947a27f44fd8503024e258251ec977026628f419c8ef894ef227c335866514e214dc53b4a2789da289a4c8c2df059a25dc0bf82d504d604cc33284f31de22e045bd899116b53bc617084d905be2f2e1af8b3780a600ea361c6c30bf21b643a84a3f89c2071251ec4df0cd6199c2948ef893cf0b3416d820309be19ac3338665140227fc4f385eb13f20c742948bca932309045b18b7f132218e4500497797da13ac273813309be3dbc1b1832b12ee2cdc7788afe930300445cf46b98cd619a44c086b9147a140c51f4b3789d2395c2758f0b0cd619a416a82cd04d62cdc6178bc704821d1c27e84f9151d2cde274801317e925de26f8363065613ac27484e705aa0b341338b3708a23dac4bb8b9f185e30ac6098c0f03c63dda4bbc4eb09ce13a416682db04062e944bb801318e608f46254f7789ce13a426a84c707e213ac16682db0406199c52f8977047a17b462c8c4f078e293a59bc4eb059a139c16d820305aa099c33586650ac6056c27086690cce2c644bb8b37181e04e435e87370d923dd60d981c71473167c613497789d619ac3348a371472140c7858976966f13a427384eb1e16395c3a38121166e07845f84ba5958207840f28ba49edf13ac2748e659cca2d8a4c1c4f7133d260633586691302260c28089789edb13a472b413382663db27b2ce571eca280a7b6c4df0cd6199c16f82d511d630f278ccc4505be0b3416d82d51d1e3c646184f6985c2135416d8f27811e01ca5d6ca4b14b325f42818a4c826704cc5fb45ad9906317c33284d5098e3d845d683f9079e287a17ac4d909aa131c16d82cd06d23d841fc82091cbd04ce09982f509b2131c16f82cd0b5a13bc276817f06d229647b08f271cae3da47b78f6d09da13bc7b9cee118d53dbe3338665142e28542f685eb0ce53db61a38e3918253c9e27784ed0cd619a47958f0b1cae3c9c44f8f659ede14dc4d58ad70a0e2a627b1ce3319413c9e2778ee18026308a4d6c9ab135a14044cb49d38cd219944d189d295d3329c530c15f185d296616f82cd02fe199c3328b8116f62d8c5b68991068e285c50a85ed0f87325c5bb45ad82660bd42708a610f8613c47b285ad14b22ba408a81111e4e07141188ee11ec5150e31c85429ec73bdc64b8c9e9e4f199426a84c705aa0b341338f6b07f23c9c5198639132a08f46258ba5068e3d8a793cef71e4e316a7b5c0df099e0b547a180a49e4f31cc26a84c707f22efc1e781e314812ba67b284f109aa131c16d82cd1ec200fc1fc8e5f040a044c72b8f6915d218e47934f699dee280a72fc6690cca397a52cc5ad09e213846568e691eda395c50181151ed60712501c66b0cd2284c5088501140516b627886690cca1354263815b1ec200fc1fc8f6914b216b472b8ae9113e18e47b8cadb0cf2140454f4ae989e21384335866918d62edc1e78f7101460ea46458431154e2ba42808aea9ee313c4270866b0cd207140898f271ee217b453f8a810a061d1a7b8c667137e19dc5564f2793463c9a2d6c6690cca0b54166826715ce28cc44f863914be2b6c2d68acc946731ac5db8c53079e08f40f18a3294b313c40ad8f611ed239a46528f6d1cae29647b5c2311ed5296652c84e10cd607140898f6f0a6e17b45384f6f8cd219944d18ada9edb316411e8f6b992e32627b4c4c709aa0fe43358665194e32b46398ef7177e0f3c7b3cacd0a6e2b1a3e1c13305ea1f0c5304e5f9cbe))) (q (q (ReplayFast.packedGroup 6 0x37c1b48eee96c70b54166826913be004c6078bc7164708fc581c6691e16395c3a3890f0a0a299e2818a6695d32ba42794a4f859a0b6c1018667194e308c6528c53191607841e38a5f149e17b4579c5eb1cd9258616682db040631ac6398c6f1826258462543cf994a0f3c5db4ae9859a2d7c09984df05aa05d40a48af304d12aee55d8ae918dd2aee55d8b0295e70b3416d82031e16395c3818a3d85c2136416f8a3c95e3137c212843106562dba350c53715ad0bd633586651ece2832099cbed02660bd4350866509c2137c333861304c2017427684ef1473304c4bbc00716451a8616f82cd05ea13bc273817f09da199427084df0cce04cc30982310c2219a426c84d5098e0b54132845508a60da43508f610f872b9c1f985d48d432dec5b68b6f068e1f0a17ac13305ea25dc3508b5e93a729042d58ac8937b19ac3348af10b56292a350c4f109aa131c4e983f10cca138426f86670c2609842758611084a08c43348e570d4228e457981150222268c35c85af13792bce2788a8103ea044c55e8abb15d3318c1e58ba8957b268c4b48537156d2aee1e383cf17612ade3358aba9473199427084df0cce184c308826113a6131c26784590cd63dbc33284e109be199c309826117c608c4308842513ee056c09c86c10e2e1a9404e80c91ddd1a8626a84c707e232946358c8b17be0f1c1ce87010e6e1a8404e801101922edc513c1f500f5274e33284e109be199c309826109e213ac308842504621364263844f06d2274c4fb815b1e7604e436087170dea0c6c1a38f0318d927de17084c705be0b6c166803f01de07d44fb49d389d613c417084d505b631ac4e98abd03ea393a4e9c66509c2137c333861109d619a41cf859d194125de17a84f109d6199427084df0cce04cc30884250c2608c426c84c705aa0b3413284550146114c1b48eef09aa131c1f884d906d219a43328b7f16f62db45b48b6f16e60d1c1e38ac9159a1af62d58e6c85eb199427084df0cce04cc30884250c260b8426c84cf098e0b7c16686bd12ee05fc4e982f5144e098402e8c2b14722f2c22c4a398cca138426f86670c26098402e86110cd2113c60b8f0b15822adc0db8a389583138417084c7059a00fc07783e7074a0ba417f4ab78cca138426f86670c22109430982310cd619a41a182f905fa19cc35c89a30a6e16bc5744a2785be0b340bf82db05aa080c13280a3007e3c2c17c82fd13fa1c0e3ef86b885eb137c33284e10cce184c308842512ee274c118866b05ea098402e8c2b1826289c60b844f18360f1c1ce87030e561afc09b814b1e25289e1a38673192e3be217ac2df059a05fc33584d9098e0b6c16a820304ca11541b48f610fbe297c52182f513d639a464149d384620b6c1668c23194a017476f82611916080c62981e11cda0f141e589fd176d25de33284e109be199c30884250c2608c433584e912ee098402e8c2b1826274c22783631836158c1e3815b073a1c0c39586bf0271274e33284e109be199c309826100ba184426784c708b227467818c2692ef13a433284e109be199c308861309aa131c16d82d5059a080c13280a308a6395c78583f10d7201ec3efcba5173e2b040f18c0e8d7b199427084df0cce04cc30884250c2608c416f82db059a05f45b18b7f00ba3b7c22a826116e62dbc7ae8f5504062da45bd81e11cda057c4e885a91cf904ce09986bd0fbd243e4d1866b0cd2243c2f68747151e141c532490f8cd619a43338ab6910b19ac33381090a6e27342f589c28fbf137c33586671ce230f235ec9770266135426386bd0fbe221427884ef121e07d408983f91466395c51389d315e52c0e64883c917752bce6358abd80222eda55dc9bb0cee2aa2487c88509de13c435e89770266243c72b8a8102222aec51989fd144e2bcc4e9cb03134618e46488bbb079231ba4d1c6690cca19e44d189d30a0a2af2581c9c10c7231bc0088bba95b317e456c839c95e719a46358ca519161ae41e389c1137b16ac4de867715552ba62d58af095770b8426a84cf098e0b541f883f908a2037c7714a8185be0b6c4fbc12f022d243e44284ef09e21af44bb813309be199426c84d5098e0b7c1668b8116f6060c5bf836f16da18e4195845116e60fc41e38e5f113e2b32442c7df0d7a25dc09986690cca0b7c166817f110a13b44878b8116f62d8c5bf815f0c7219e427a8a2a921f13b426f835f15760caa442c2df059a25dc0bf86bd0fbe04cc4428e651e16243c0fc85cf146627dc5fa896914ef38e450ecb9f0792306a4b4c66b0cd225a24fbcf2b13ee2ff2487c4e109be19a433284d5098e175448783f308a2281e3a4832892e3140c2828a0692d7199c332897312e217ac4b5496d945225b42838a04910b0b7c166897702fe1af409982e109b20b6c4428209143a28f606f8053006d287626f866509b213542638b8116f62d8c5bf836f16da057c31c832b08a22dcc1f883c7143d221616f82cd12ee05fc35e813309aa131c442890f07f23dcc50e8e5f18de004c6154a3389c211441d44a1d9e5627de0af8980910b137c26c84d5098e2dec5b18b7f06de057c72f88850655243e06f8f688fbf1af44bb813305c2136416f82db059a1f7c27884ed02fe080c4878bcb13170b3416d820316f62d8c5bf8b6912c318e478b490f89da13c426f84d5098e2e045748cad06be) (ReplayFast.packedGroup 6 0x1f0c22d825d1317052408a81c48f871ba427784f109aa131c1f884eb0cca13643e18b8116da2dec1b78b7f16e62bc431c83c715dd1f0e37484c70266137c17082cd02de052412e8a8103ea03bc77380368dd304cc27084df0cce199437486130c22097c131805d0e062744382c4250e0a306a381cc0f0462138433486671ee91ba63e184ed09d2138426784c705b60b34374820313163c2c51c8a57074a0ea417482ff0e060d7c4fe845c8e070b3416d82030e05295e27682cd05b6080c17d83e70e0528e678584ed09be133c2638a3906be0cac193845b14ae2ad46158f5f01be3bba55ac4ed059a0b6c101866b147e18e46178c5b03c21ae473e82fb0b5239dc5254a3f89da0b3416d820309d2308c62981e115f128e678584ed059a0b6c10184e914722ad46528c2b147e27f406f82fd1ddd2ad651c8a57099e131c22b84ed059a0b6c10184e9134a30bc6538c5b03c228fc35c82fb13f9269631c89a494af13b416682db0406268c52f82fb13fa1f7a4d2cc2318a6322c63e81e1134928e626784c708ae13b433482d5059a09a451c8cad18b22f8c55e8885047e2a24281898c94730b541668269099e131c22b84ed05b6080c51c8c2f17ca324c6428c5b086607844bf4a3989da0b3416d8203157a28e452b8a848dd31f0c276813309c2137c26784c705b60b343748aa7156a11745608abf170230bc785835f064e2b4c7288bbf03ca2be617386b895831ba426784c702661f0c55a845d154e13b427084df05b60b345bf835f064e2b4c5604af7838e167a560c2e1098e0b3472880ef1ddd2afe56082df05b618e409389ce956b13a426f82df059a097455a8abe958304cc3e186e9154e13b427484e109be133c26382db059a2dec55a845d06be0c9c5608ad384120f9c5694ac18f8613847288af705f62b4a55ac4ed04ba2bfa553c4ed09d2137c26784c705be0b3422d825d02922bfc0c246e98f8613b4274813309c20b6c16686e9154e0ea417d83e7041207147858ac1185e32b455a8bbe95831f0c27083a905f60f9c57b84ed05b60b3410482fd02662be45bf8bbb15821ae409d8f0c95f318e44d14af78f8613b416d82cd041213a46118ca5176e3c2c55ac1e50d712a9e09987c309d213b437486690cca2a9c5c782f906be2e045bd8b7f16e62d6c31c84350cf22bf42808ab4954f0b7c16d82d5059a301c09987c309d213b43748aa718091ba626f82df059a09740a486e903092a9e5538abd0c723c2c5424abd955e3c245eb4aaf886a10c45ea4aa78f8629562748bfc92ff19ac3348a5514a6140c4bf4a858cd2199433c8afd0a06272252bc66b0cd216bc2d58aeb15ee271417d85051565262e4c58b80947728ec4ea8a38947f0b3416d82030fbe297c26384d507ea19a451f8cad19262efc1e589bd149a140c785897c947f297c31c8f5e9473199c52f8a3b0bda295a4d2ca5f0cd2199c2188a5714aa17b42d48e6c910b19ac333867915f217b454347c3826622143e1470589c219a433386cd0e2e1c141cd83ab0b3a309a442c66509c2137c333861304c6017451c47c397ea277c09987c31cca2e6c442825d147e173c4d2825d1cae3c2c273866709b2131c4d18b03121e17b429a8a9d150a0da254ec9af0a0a2a72442c88517e925ae334896a910b1f0c0998e65099e131c442845d150b004c26f8a839cea307a53bc13b0a55269673281330f862e6c27384e11ec6395c78586691307260c48749818cd2260c55b4885973622147a083e900262602442c669099e131c22d888518e6318c5e984351e16395c5b14885898e133c22d8b9b13be395c78584e709be19ac33389a50b9e28fc5d886691dc222144b5c96b12e225b2442c9a30d7214dc4428ba5183610d45e349b985c2136426382df06d22cda4d2ce571e1619a433285d503f226945418670934b199433485d503f229dc27384df0cd6199c4d289b917622af24dccc8b17be10d433b89b89507004c50e4a2d8cd619947a949e18cce19945658acd0bd62b124d2c6670cca2abc55385eb155919c633386650ce2275454285eb1505235664583c9176d031633282e109b2133c16a80c50682325463c8639068e278446a8a2d004a26923f9c66b0cca32946418c91068e10c43f94bb5974a2acc28289c4975318e42fc4b9b89e6131c26f866b0cd2199426781751eda3c2c2b1814906c6097422e8ba918e6317c5cd8bd29753133c263845d1e1619a44ef8013178e305c5cdc43716c72e944c1c4f509f2260a574c437063528ce2838ad68fe738fc50746718cce19943388a7c8f8704cc26c84c716be2ba42738a330f861fcc6358c131896318c5b180df17512d8e6318c73189619ac33484cf098e0b54166826908b62d8c5e947f394661f0c26f866b0cce2e6c06f87f31dce029401b8bb1827614ac0098c1e97533bbc1b487f3014a029c11884251d092e6e5198b9a974b19ac3348ab115ee141c4e14b9b85aa0b3413484c7099e116c335866913be004c6078c1b178e2d8e21a823f150e2c8e27a8a888f8719a433284d5098e1f0a519c6690cca2d8c6098c4b164628cc7858e570baa1ae41f481df17512c8e6398c4b05aa0b341348b2317a52d8e334866516c63c2c72b8a330baa0fa435c8b9b130125b6335866912d92e6e5f881df17352b9e6118c5303be2eda519c4e709b2131c2e78ae71466)) (q (ReplayFast.packedGroup 6 0x2eda028c133004e014445586c7128e00a43f14645898e13640998027005e13ac1b784ef09be19140a4811112de1cdc33b8e57123f243c4d18535123d25be01784df0c8a052408884d5098e13bc1f88e57130125b63358669158e2b2428189a692c7274c5664645898e00bc27784d90266009c275836f09be19ac33386451cae19dc478866b0cd22a0408989a30cb6227c29b8a2d1466065233bc6771949191626a84c7005e13bc1f884d90266009c275836f09be19ac3338645022a044409d852b0ec21e9e37883270ec70b9c4c047618cd219945668ac9148216ac64c46458c8a0b54166826904621354263802f09de0fc426c8133004e13ac1b784df0cea1bc419588ab01460144363c02d00621e9a33ac6690cce19945668ac915960bd46528c531916329c2d58af28c8b00bc27084df131626e426a84c7005e13bc1f884d90266009c275836f09be19ac33384cf04ba116c5c786f10cea191409d852b19121ba464f464589aa131c1f886670cca191450b8a15141e17ac39b4675898e133c22d84d507e219ac334866502b6191439b8abd15a22b3c56a85a90a6e3292322c2f50dd2329a017c02f0266009c16682df09ce061472b8f0b0cb600bc7858e570266139c00586448cb719a44b14645804e0b3416f8185098e13641b7866b0cd2308c4b78a2d13460654279c537146506563358669135900be2798675059a0b6c10184d5098e0fc4099802709c2137c333866505be00bc0be8f551e9e065430986c70e6e1f7c119815d1cbe279c11e8c5884672aa462241dd8cd619a45d6419589c2137c333866505aa0b34133826508aa1842017c5330cea0b3416d820309c2137c33386650cb61b1c3ef802f0292184c2ac87371cae3c2c4d186b9121e16bc24982a3161a31bc62c864503ba1d843b186db123e0bc44b582330bda0b0c0ca89a092d719a45338746923f243c3348667153a17b44c3850314e51cde6398737195900be36387df0cea00bc1318efc8fbf2aac615402f8d8e00bc02f89830a6619d416682db0406137c33586670cb60b5413480911cae3c2c4d186b90b5e124c1518b0d195a19143b387230d6203643ef88f1827614ac64447df8cd225b44b58971014623c2363ce570d8d00be4c18675059a0b6c10184d5098e0fc4099802705c21f7c0798abb026627bc48f8559005e29024c1c133004e137c335866509b2131c0ad8563028a2ad41b547c7801a304a363cf0b09aa131c1f889808ceb04cc33a84e70d8e3c2c3e388d512df304c1a68c2291ab002c09947c782662b0401382cd05be061426384d906de25fa028c02705c2136416f8a0d121600ac02887c68d8f04cc01382cd05be19d42738185098e13641b784df099e26e40a4825d08b62e3c37886c70b9e3c2c4b7897e8d8f04cc33a84e7098e1364013836f099e26e426f82cd05be06140a4825d08b62e3c37884e10cd219942ea8e330d8e07e446a8a0f157a32aa46ac8d518d6058c60948d5943a058c46a46f193ee1bc4635497f8cd619a44b2ca111426140c4b2496f898e133c22d84d9004e0dbc335866512de304c6118c1b185e0d345578e3e92df131c26c802706de058c6358e4318fa25fc1a4810913511b1e26384d9004e0dbc33486650baa07e436389f705e91b1e17080271db22f7c7218bb70196254233ac6750d8e13cc0998c2b188a057416f82cd004e05f43348f6d1e16258e4b6897112de14044b146c78cea31bc099802709be136426784c705be0b344dc8cad0d8e0dbc0c2814904ba116c5c787f28d8f19d44dc8cad185619a47b68f0b130626e46568c910cd2133c263825d08b62f8c3638435174a2714280899a956f09740e246e98cce199426784c7159a2b2c4f085ed08b60974536467589aa131c1f88133004e0b7c16686e902fa19d45608ab7098e1364099802706de19ac3328a0d1436287c29a800b18452b06560815d02c63102560cf2f18192ade0058aab98260f1c60d4aa998720f1c61a4a3985be0b540aa49f786960d3462f49b989c2137c33386650f87097c30946e985be04cc01382cd0dd2061433ac4d5098e0fc47b687c313720b7c16d81270ce91f0e16f82db024e1f0c4dccbf9078e2fd23e1c66b0cd22aa4555850313311cde1e38c928cef31ac1e38c8a8ceb19a455b86770ce91ba626f86e902891bc61a48c7c8dd3131c099802709be19ac33284d905be0b54279856314720daa099c4e109be19a4333866502661ba427584f10f86184c308823104be10944dc8b6d16d22dec560844f16de0d1c18d86f10e6e1b240d981c713ed2b0609987c30cca138426f86670c26097c4dc8b6904c61ba42778b7f09e22db41708ed90c22109411884d5098e0fc45b983c71cda076c0f1807b16ad26e633284e109be199c3e186110dd213c4275813302de2b0422789b895831ba433284e109be199c3e18613026618442638263099e11640b78ab502892afe6528c6b18a63a046454ab589be0b7c16a8a399cea05623e1c7c305aa0b3426f81330dd22d7c0b7814904d213bc16d8a3914af28f41024a398dd22d7c099816f150127de2cf8b7c8f872d7c37484f109d604cc26f84d9098e0b7c16a816f028a052412e89f706d21f0c18e8edd02b11f0e26c86e909d6131c278813302de137c0a4825d13ee0da43e18a0789c2281a3e1c6e90266138426f84cf098e) (ReplayFast.packedGroup 6 0x131c1b4866b0cce0b7c16d8529024e0b9c0ca468f8a1e3252062c02f00ba161c06284e48ceb199c332889a80bb031402e802f09ca15fc600413d98a6078465240c58a1e1a3a02ec1070e06136426a84cf098e0fc402e85190a1e146c22b836918ce03140638a4f0f8e04f433a8737190a3bdc17a4675820e0b3416d82030ce21fcc3d58a3a827b041c16682db0406136438184c70a360da4287851909aa0fc411886750e6e321477b8760818f0b8426782d504ba031c05540c580ba143c63384cf098e017428d851908ae143c26a83f1020e277c0628c890ce1031602e851b0e06041c28c89df09b2131c1b484cf08ae143c09f813d018a1fca3e3c107059a0b6c10184d5098e0fc416f87cc80bb135426383f10e06041c16f82db059a1f743e3820300ba05243e6c18513fa38e202ec1070e0601743e647dd8f8e041c3818efd04c61f3600989608ceb133c2638457020e293c16682db04061fcc4d28e5f14be227c3d586748f8f00bc27285811c811f0e01784e50af630022ecc02f0cd2199426a84c705b60b3410083f30bb11eae1e38f5a8f4f10943d0c2311cd91e5e21a839a8ec700bc272474d8b1a1392382c5871c7a174a381c02f1c6e199433585150abe05d4732800b0f8d1ae633386650b161f0a32dc435073900be791802e8c8b252c01487e6826719a433281331cba297a099c5a90b5e291208ac2e90749044626f8451140d00be08884f1098e1364099802709d60dbc2778645005e31bc652834d032900be088802f0c8a13c426384d90266009c275836f09de137c17084d505b6268c0ca86f104663b6432d81150d7216bc4c08f2707f1196e1708133004e137c017811109e2131c26c84eb06de065437882331db219ac32d88ab005a00c43d587a10a0a1e5a322c4f11cad141e48789a30cd2199c283896b0a0617b44d04507927e00ac3ee41958cd6065432285070a062a62322c66b0cd22b5c2828a9a8b573c0c650423388a20caa0eec44f0c21044646a8be880a31cac3a6402f80a200bc2788f0a80a308cc0ee8133005e13c427481111582009c16682df030a13b426f80510cb625fc1a58c8305ce0c9a028c23303ba04cc01784f109d204445608051004e0b3416f81850cd2199427985ab0cf228ac28189728b5719ac33485a90a6a28a2279c6690cca285c2d48a12846704cc01784f109d204445608027059a0b7c0c282f90cb5044601784f105be0b6c09384df0266009c01784f1059a0b7c27481850292138433386650b56044430882631dfa08ca088c02f09da0b3427882db0b56080c27981110266009c16f84e9030a01441e286451cbe002c61546458cd2199444f8163185630bc31c867915b6140c4d845ab89e6044426f8133004e00bc27882cd05be13a40c2814909da133c26389b904ba116c5c785ab02c625fc1a58c85190618e455e8a848b5730ac60d8c17185e10c431c8a8489e700bc08884df0266009c27882cd05be13a40c2814900a20f1427682db194a308c64583cb176e13cc1018c531dfa07841318a5f194e01ec51f80a3064e2692279c02f09d201442768ca519160f2c5db84df0266009c27882cd05be06140a483c509c219a433382e104ba3b6403d8e311941044601784f105be0b6c17c8127022108ce3828702822304cc013802f09e20b3416f84e9030a014427681110466058c32d423385b60b3461589a30b5e18e435c8c2f1696080a088c4df0266009c01784f1059a0b7c274818502920144276866905b6329464589a30b5216bc35c8203137209741198ca717be10d45da4051805e13c416f82db024e04cc01784f109d201445608027059a0b7c0c2811105f6196a088c133004e13c416682df09d206144b44051805e13c416f82db024e01440998027005e13c416682df09d2061408882fb03ba227c32d4233805e13c44dc8aa683bb2954017411180a204cc013802f09e20b3416f84e9030a19ac3328111113e286c29a8a1e822301440998027005e13c416682df09d2061427682db194a308c4b480310222080c62981e103b9044601784e91916137c099802709e20b3416f818502920b8426784c713720974653845b1db22f7c21a895080a300bc27882df05b6049c0998027005e13c416682df09d20614028896d05f62954516866b0cd204444d1405185f20bf44c0402f8266009c26a84c705be0b3401784eb09de0fc4028818309e608cc33b81610b560d346378e5f0226395c32d45ab826600bc27584ef09e619dc028823302c20b7c16680270306131c26c836f09aa0c4450144f3826600bc27584c7004e135427783f105be0b34028818309e6044c54044f389be131c26c8133004e13ac1b787a709de13ac33586690cca2b1c5668ac905ea32942d585031482044c4d3405189aa131c01784ef07e204cc01384e109be19ac333866505c2133c32286130c22098c22c8ed900a223c401784eb09de135426383f10cca138426f86670c8a184c13184cf0c2211641708133004e3b6402886770cd622ac279889f0f961f34015891089e7137c2638133004e00bc275866509c2199c322861304c6133c308845909de13541f882e11db2014455d867709e6044c03d44f3898e1364099802709d60dbc33586691ec904460ca84f31405014626f84c709b204cc01384eb06de0c9c02881110ec51b1e6528c5303c6)))) (q (q (q (ReplayFast.packedGroup 6 0x133c263845709b21c0c1b4805d0cd619a46118c2f1836305c2188347159e2b442818f0b135104ce01786690cca13542638704818f199c33282e10a3604cc063858903b9031e09982f505c2146c063805d05aa0b34617823304d205240b7867482671c0c170851b0c8a16b406386a109e61b1c0178133069a3b3c5be41338e060b8432285ad0d421b1c26384d507e21af428d832705ce04ca279c4f3194d1a86063805d0d7230ba2d6c2e10a36191417a80c700ba1a842d686b985c2146c02e802f09ca15f461346a18d4230ba322c2e10a360bd426384d90e060dbc32286a10e6e0b8428d87628d4305bc0a482d5059a1eac134464580ba25da17ac2e10a3600bc3a6805d018e1ae46178703194e0b8426c84c705ea0dbc279cb81069a13ca17ac6b90a3600bc0b781490fba1392170c0c700ba1c0c01784d9098e0da432282e10b5a141c33a4133826619ac33481950e8e043c17a8a030b521a8233ac00d1701141e28c83ce85c319d402e80c70c8a136438184c706d20b8428384f30faa098c5e7800d16f91f5606384d90e06131c1b4805d0c8a19d4170850709e6199428c8667099e11643b0c6110e6f15f460044f389aa131c1f8866b0cd232b439b813315920bd45638503021e269a170c4d90e06131c1b482e109e51ae628c86b88ceb017406386450e0600bc6538519079e1c0c28c86b90d8e136438184c706d200bc0b787cd0cea05240ed8e4304622afa322c4d90e06131c1b4802f09aa0b6c1668c231856305c61783470a321ae4101813307e20f3e2c484e4826704cc334866512c5031e38184d9098e0b5416685e9018e0f3c28d86450ec208cc1348149028e05bc1b78327067226123b0c3cf0a36031c017874c8e8f19a43328f708c8b146c02e8a82879f131c26c870306d20f3c063805d13a216b428386448deb0c6c33bc5f91cf21bd2322c7e30cd2199426c84d50cf22b6c2808311153d141e378834716dd0f3e06385e900ba1c0c01784d9098e0b541668c230c8a19dc28d823304d205240b7836f06560f3c1d084e4879f01743818c23018e191433b851b0bd20b54166823304d205240b784c709b20dbc19388ab05c203c45bd8c5317be08fc3b083cf00f6043c1738747121e065428285068ec324cc536802b0fa908ce28d870309b2131c11987ab06dd1ba6097811a8cef1c0c62985e90cd2133c26382d5059a31f433b845d04d22f7c5f0823f0d1f2c8c44246778e06136426383690d8e19d601782db059a1f3433882048c8b031c2c687030d1e1d8a2d6c2e109b213ce16f816f166d031e2f4805d0e06136426a84cf098e0fc4063867509e6143c28d836908ae19dc64485ac89e719d438184d9098e1ba43b087df09e605240b7836f064e0b9c35e8639078e268c5b9810f069a04ca279c0c70cea1d843ef8abb0dd2135426383f10bd21c0c26c82d5059a09a43d5836f06560c9c45582e7014601ec35e86650c720f1c4d18b73021e0d3432284f28fbf031c33a87610dd2135426383f10e0613643ef814902de0dbc3f18665159a0d3473a8b768fbf135426383f10bd21c0c26c82d5059a08c413487ab06de0cac21287df0fc718e435e47df8cca2b341a68ad916e51eae01782db059a05bc52b87cc8dd319d406384d5098e0fc42f4805d0e0619a433284d9099e0b7c16d82d5059a0da422b86770b5a2aec3d582690ce21af431c83c70cf231dc1a38adb0a0604bc4d846bd801a2dfa338c16f1ec116b626c8703098e0da42f482d5059a278433886f1113e0d1c1348b6f190605bc31c85ac8cef133c26385e908ae13541f887df182e0d1c4f04675818e135426383f10bd201743818c231916314c65286770dd219d435e814902de1b1e0068b7a8d7b1c0c62984d9098e0b6c16a82cd046209a435e81db040a39b42128b8f06de05bc51e46bd84621c0c629802f09b2131c3e6836f065610940518e6d00f61b1a33acc8b0bd219a433284cf098e115c63e8671086208c457586bd15dd031e33a851b0dd2031c3b046e98a1e1c0c64a4675805e139433a8761018e135426383f10bd21c0c01784d90b021f740a4816f06de1ba455d81f51e460472374c5e916fa0d3437447dd8e0600bc26c84cf098e09740dd845b171e0dbc3e6c16f023d031e26a84c707e217a4381802f05c21364267836908ae1f3455d81f5023e01ec0b780c71db11f3626784c70bd2115c33289e10ce20d1c12e8c83157a18e4577476189aa131c1f8805d05be0b6c61587df0c72049c4e046758e062ff2062c16f09ca06ec08f405d80ba031428d87c2818b19d406285191e71176613187c6818b19d426c8703098e0da402e802f020e031435a85d9099e1d843e38c9308ae32143ee8be508663bdc3e647dd85be0b3405688c102911f36335866915a213d456747c78cce19945a247618cea041c06287031dfa098c6428ef70ec2327a33ac0130cea143c63346758026317c02e802f020e031435a8c6308621c0c63584cf098e17a422b84d906d20b7c16d87c70cea221429a812715091f1e009805d005e041c06286b50e06131c2f484d906d21764335866705aa0b3413487c70de22db47b0813b0a56319a3e3c76118cd1eae26784c70bd2115c26c870306d219d43788347189a2dbc4c884cf098e17a422b8665157a2f54442823f0a6a2a3233aca7513aa19d23b0c4d90e06) (ReplayFast.packedGroup 6 0x13563788c010b0228a478f857b0afe15f42e38a730cd6199c271852914be0ce43aa84cf098e115c335866709aa14dc54c89c314ba294c49185eb07ea32b45df83cb0e3d270e29b866b05be0b6c51186391856320c0848431024e270a491c537054e19ac33384d9098e29745218a5306da123423285eb004e187c642875308661abc5f280db01be248a2e3c02f14ce171a4f8c6690cca396a2e3c6690cca396c2e3866b05b6162c1668583040615f43348c551952309c0f089f309ea27c24f4c2630291171e2e38581195629cc2e385870b0218e465445c78de200bc4f48f1f0b8e0c0c333866b09c60b9c29449e994e61bc4335866914ea2a7451089e8953b1bc4333866b09c614a401782e70605288653986670cd6138c29486f1099e131c1f783e71532288c31c8a210672320c22b84311449288e6178cad03c2316a510c6670cd6138c2948669099e131c2f5833908ae288c27a8a2094eb29cc37886690cca29d42bd85d5153a31545dc81df184d2a76335866913d327cc4f8853513d60bdc28089e894eb13542638a750c72397c1fa8a9b9e0632aa53acf5f185520d641a80651245171e2e38a7507ce163a54ccc910c72324a541cc470c723112540c25d029104f661181db0cd2199409e8ae707de175253ac4d5098e0b6c16682050b1a0fd2539ca5f17f928a60178a66930f10c44c34a098cd6199c16f82d502aa14c2378ca5f1412136426386e506d2135416f82db14522dec3788311025e0652514c4d914be131c37283691dca00ea504c6e509b2297c263836909aa28a41888a0894db00bc2858ecf18d9299e791811a9453136452f84c70dca0da4335866909ee13ec514889f15ad28b62858ece941319ac3328a2d113e281429a8a0894bf00bc33586650a12157a52bc5090ab929562868326949f156c32c4a458442179251fc4cb0986107420b8ec8947b11cc22e4a33806a28aa063c0c70306066c08e4a2b857203c250fc229011d28762c48453074d286e01f8a17807228560ce8052942700140078cbe9137056c44d496d847625b2508c073141b105c0474a078c46280e78286dc93ef114c4c549ef83c606d24f3c0ef007d2786146819905c5277e274830093a715f42cd861893a30fc403a49c580e6105c1f849c187060c024dec97f0ded26e61de83a6936308ec3224985800e26124d6c589074e0e941ea89a486af0d5c30b49a98c32184c15b87368417186c308828b0c69081e10582c7040d269e2c48b32934b10ec22284dc9347186431a82c50cb1266e1de83a4931716241d449879d120e724c2c0011a4d260e18d89819d0e0e6a3f1c4330fc525fe33781348c2f0c3418046158c2e138c30a4977870a0da24b9c161026925c61df896f86820bb24b6c1e10c8925a635882c292c70d0c064803e92c3162c2888e6e92970874102493f89d624462888ece84b7093c12d82e291e3121414b8f4291ab1444275866c91830f1c1e58d6891570e0c0d485789137076c08f482986361fce1e2834306091f9e219830106060d0c1e287e386363a1c3a647df82f6046a3eec4330e9a08ec3808e6d1c8a076c09c815b023d1f562c587cb83ea07123e1c1f51df51efe39087668f57162c13081c28eaf10cc11d831b036a1b3c37b474d88660e723a3c56b0e6212fa3a0c53b0f951aae07c86aa8e67087476140bb81f202ea395ced110511c8e2048f4c8e3f26f433c427d84fa3cda38ec65f1e7d1c5e3308f068dcf088c74b46d9843a3af2320c65d0c81190e32e86428bbb19842ee46218cbe1882025c0fd0095011e07e8046810b03ec042408181f60202041c0fb0105189632f86248c3f197c30f46238cbe188a2b5c6630ad51ab637386ac8d631c8c35846cf8db21b3a353c6d90d4d1a9638b86a48dfb1ccc37e46c58e661b1238ac7410e291c363a0870c8dd71d0437546f98eae1be2351c72b0d4512fe38f84be8e371c7425f47198e3612fa371c719097d0b0e37182c28dc31b8416140d781ee035a06cc0f701b1036e07b80da809303f402440dd81ee037239bc6651e8d1c963348eb28117040c045470584fa2d32381c0fd0f7d1ba60178f1c80a7041402940c38202030a027c105009d030608080c0817f040405f46b5805e1ad2079c0ff01e503be07f80ee8aef19ac2bb45758cd615d22b9c66b0ae515c63358570811f040c047408982060222372c50d1ce918d633386348bcf19a42f346598cca19622f2c6690bc9178e33485e28bc319a42f040ed81fe03b2078c0ff01e1195e33286568cab199432a46538cca194a328c6650ca118ce33386328c63199c318462f8cce18ba36dc1031e491b2e0178ec48d8f0a4c75d46bd89d638da35bc7410d6d16b60da85ad026d1ae616184bf0e4a1b92350c6db058519d616186e70dc919160da81390b5b3a34365423381be00e20eec4e906ce0c120c3c3c7030310c4099c31b1d0e0e72063c1810592061a02ecbf500ba00bc3348665018e04cc2c285d107d208cc28785ad0d6a077401782df05b605bc37445ad9e66307a279c16f007d0bd62c284e483bb00440068b568267031c02e802f0cd2199c33284d5098e04cc0ee85190b061f1c30885d30ba208c421281db078a0fcc0ff8c0f1cda306a0eec0c7005e19a433284d5098e08cc271851b0ba617441f981ff03b90b8619580a3007d08ce3e180c683bb)) (q (ReplayFast.packedGroup 6 0x143c295813b0dca1d84359419585ea0c1c017830080bb065402e8a6d18e501760ca82cd05aa1c7c635805d05ea19ac33484fb09ee31b433c8ad7073218e43744195859a0b5438f82f5032a0d1c1848b2e832b04340ad866b0cce13541e7805d032a147c5044195859a0b5433586670a620cb418b86ef0e4e142c271871f05ea0c1c086815b005e19a433286c30aca065226ac2cd05aa1c7c02e82f5021a056c504832d188213dc39642d58dca1364263836906d6142479442cd80ba0434335866705be0b54166817f0a1223aa1e7c52b0a52052c19689c285eb0bd42ea850f0dca0f3c2d584d5005e0b7c16d84e50af632ac09788588bab221417a45ab80ba2c4c26784c708ae176422c42f5879e1b941cc82f518fd159608785d285eb0f3c2d586cb0de21f1c0d683990dca04340ad82df059a0bd42b285d50eaa216408786d902fe05f435a871f13220d0c55e867318851d560ed8645188d175637887c7073200bc33586690cce19942e985d50b0a0f14294832d1956261c6474565879e16ac36586f10f8e06b41cc856485eb0f3c2d586cb0de21f1c372802f099e131c17a46f1835a0e6401786690cce199416a82cd0462099c13285830c2217442e9842508a60f140ed8e6d191d1b2e1e785ab073200bc272858718a90bd617a84568b570f3c1cc86e5021a00bc334866509b2133c26382df05aa0b3427185090a16174c0bf810f1e66099c655885908ae2c4c1b48e57123e314c48f890f188208f44b543998dca043401786690cce199416f82d5059a15ec36585d10b3a0eac2d585090a1605fc0878f3304ce1bc442c8c5b07323c0c64946f1899e131c1cf84568b5715ec3b143cf8dca043433486670cca133c26385ab079e0e54378850b0eaa30042be8f010c2618442ce859f046204ec21284590756071c1308e7f18651d8602e810d005e133c16a88ed06023d0c01a80a48eab142c086815b0cd6199c332852b0a52052c19681350d82395418c84250ec11bc63788aec879f1bc41e78a9b19251c7e017866b0cca295a1e7c5ab079e323c285810d02b619ac33386650afa3c0429486130c22052c09d832d084a30e44de8318879f142c01783ce8b571bc43728c850a1616ac63f46f18e3e248c3aa82310de204c4086815b05be0b5409c86c11caa055433586670a6214ac4ca832d05ca138c18c842508620e9c64749c78a1213924e1c9bd062d1d563728131021a056c017866b0cce19944e18c7f19521d5431c8ca10a121574779834312ff0cb418b852b0dee052c4bf47558cf213d43aa49c38bd21b9426784c71e06265422b88591d4619a43338f1505ca16924cac66b0cce14c41728e628eab17a4372810d0cd2199426784c7152e1d5411e84571e06273c78589cf18aa043c44fc58d0389216642c889e93270434017866b0cca0b7c166817f02fa14241b3855c92471c7c5f688ed85ce3b7244fc99513aa2a12442c50f021a19ac3338a7690b319ac334866710b227542f58a91152a140c4c948598cce221442c8503138e17b44c648598cd2199c57d85ed15111d56334866515fa275454b471f8e3e3c0c600471f8de217a437284cf098e115c38f843117f11c7e3358669156613d455846f18dca2fda374c6e5190600bc33586650686295c73446c397fa30142a18c088d1f1b0c09c45ab805e3b3a26ac10d0cd6199c53b8858821b043428685aa821b1354017810d0b5b143c27245ab89aa1d8a0d8cf050e3104f672c86c0821b135401782d5059a1394285871f04ce04340d8813d0c7216b462185ab18a916b63aa86f08b5718e433c86690cca16b209ec71f059a043409e81db0362135401784e50a160b541338a5f0cd2199c33284cf098e3104629823d0d1e2a5c54a85eb0b562a22347c23d18fa199426784c719423c0c22b8c8b08623bd42d48a8c827b06c437884d5005e139428582d5059a1c7c1338a5f099e131c08f868f027a28ec2d5c5ab08ad1a3e08681b10b4e135401784e50a160b54166871f04ce19a433286390cf23c644f8815f181e16b627a823d152d06c638f84d5005e139428586690cce2d44655410d8e3e1bc426a802f09ca142c16d82cd021a32b479086e914ce0802086c10d188a1c7c62c823d09aa00bc272850b05aa0b3413381b1072a3d420d8cc830cd2133c2638457192210c4347410d8e3e1bc426a802f09ca142c33486670cca133c26382df05b60b541668b131e42174422b81db078a04346188c37187210c41ce8e6d0e0e1b3c0d881c70b3e1592086c4d50de22c4c01786690cce04346268c7711da31fa086c4d50de23c8401786650cd217441e281db1626297c3358667021a322c627823d0c8a16b40da889f02961b342988e55065a0c5a086c4311dea314c1ce8701021a0c6c44f8e468e3f00bc38f86690cca13542e98c0514e600bc38f811f09aa1394285892313e218e460449238e3e29cc334802f0cca13542e986f1023e1394285892317d2057c3aa8c4292472a0c31c8a608e3f1bc426a802f09ca142c52f871f16261ba40fb84cf098e115c5fb8923177e003c617492397f219a4333843112462e7c5dc8ba30b3e27c451281b70bda27e2491c00f17d11c7e52f8bfd09aa00bc272850b180a2fdc60086690cce199426784c70b3e3c0c0db845717f230242188639110a13d457e45c78cce19ac2718a390a55) (ReplayFast.packedGroup 6 0xffc3df41e989b60b742bc407f89a20b4c2f4863301fe040443b8b7716e622e45458471050624d424d82a9020620fc08287d70cba132407a84db05ba14cc2ba8a870a6e065c1be85350cce29bc4b481e906d20db40138a63097e1b8c35c867d0d5e012403f80dc94c7100c2068a7d05ee298a4b4c103107e04143eb80ff126a03d416e82cb02fe060c0138969146a043c4c68017042e2dee024867d0dc107a626882d30bd218cc5bb8b7309b60b742998575150e04143eb81970c7203fc49a810111722a2c23882830552040c41f865d01ea0b2c5bd8185020e2df44c6810f146a018c10786a10daa07a25bec197042e19d43af862496f72b6c0b78c65002630724b4c063041e25a406e4b7781fe04042f885ed0cf12dce07f81010bd619ae335893a96df161c0e2496d82be25b25b6c21b041119de11f843715d218e433b4b69954e09ba5b1c2bb0aae0614277865896bf06640ac4247848e070a5adc41d011d2d5e0b7811a8a8305842a04b5180e212a40774b4d8a360c9a5a2c2270b32179a59bc1a300a52cbe1df83c104dd2c8e19c832896333bac36189de962707fc52a4b0d86060e041824b03851a0742580c2950332055257fc50b0afa189c30c4afd88ea0d022a3c54715f70e0c2bb416782e6059c1364af989c6167411385a29317070c10d81c492d70dfc2c486e50b12262c4b583a695e71fe424f832894a30f2c16a4a4b8376139218bc2d901fe0b2c0818073062e01d24a9c0ff0206292c4a9806310a1255e07f810314a2255c031885495e30f1403a4aed81fe040c4068067128d2bae07f810303fe01ca573c10501fe00e256dc10501fe2b5e1af803895ab03fc0818b0095a7077c6084ad1820a03fc01b4acf8d2a1b7a4bcc58103811f3e082810312f220b400b87ce959b182432b4acb836e0742564c21f02392b1e111821b02391366239849d09b12b0606f8991157f029455ec4791e852aee60a81e517551c3e0e0828503890fee10c840f01061c3c02443f787f6130c1fb4ab588260fc2559c029054a0372234c37908d21c6a558c21d1da52abe10c85dc95573a2c15780f107c6128c1d44aa989c6137c08f811d03820714156819b0446073c1364aa7883210441814a9f856e129c2e68658953b0d7c1934563860a15842b1851110b127061c689c10aed2a6e75589c10af12a660cf89a5071a26523efc4eb0fbd2a5e28b8a9589de3a7a542c51306c60c9a541c1fb023d29de20983f494eb0af425780f094e711dc319456789d6159a240c6330b450a2e240828a8f8f128430586548c37185430d857d0c690a2e3e386330516051a536c4ab056e1952533c51b064e2e3c18083050d8712743614a61895228aa4c1c4311305297e0d8862294bb14540a24a5789063d0a1c6c38d0aed2956275817b023d294e218839c948712ac5274a3b845201ca51cc4f1023d281e0b7851509d6281c58247e3878e1f8a514c149050e0512512c1650352046a361c4130d8509360a9824d028d288e19b830f04dd288628d8a0989e20524503c11b028a0aac10e89f2940305244f9814493ff146c0a349f383420a1c13649f1886e17e24f4c11b022e137c155814893c32f140578b8685b703fc08182da93ab041407f89cf82de00da378c4ed0de1272e13380a49023041407f810310921dec0158810937b16341d249ad890218c24d2c3830a9a067c2bb499589e20c024c9c4df0a5e14ac1c4857692ff12a4076496b8822129413748ab8c1607122b3c55f0ace22ac08d493d8b16070a491c2af0946028c077491f8b160702487c053033a051247fc4150bc923f6208839f07e912f625b84bb097a17b414f8a0691db0fa42c283a491d708ac2f34885842a177242cc4a7056e173432a47f9867229523e3c2950a4e18ca3b1c423045a023a3b0c1ab00a51d56211808c8e3f3b3c31a46f187de0c12374c44f06511b9e2c18b648dcb11d423d83a6805f00bc4f046d9805e26b2365c02f1349096e017825a8d8700bc7a246bd805e3bfa26ec02f1d990b8e01786e684df00bc26e426d805e0b8a0ebc26d058a09ba0eac1d7059e07522b8c5770ae2067c35ac15102891ace01781450236047c0a8821d05c519e6183895c8cd7025445f46698a261392333c9ff140217ac4fc466586be0caa2ecc49b05523b5a2eac2a90c85171e24d82a90d7116c608a83028b5721b403187fe8acb218403287f88a3f160c74e44ff88a6029a27bc85b11fe025c47e44d9873e116226ac51904c6051a267c15b0c89131e1208138879f23cc4be806510350e6628c89e8862f0fbc10143079516024c47342f5847a191216fc437048219ca16dc1f500e50b5631c8ad8859b114419441959266245c0338808821b17ac49e402f805e2fea02ec6390b6100be3728bf7005e01745f6402f805e0bd4335866905be0b6c35e812709fe13ec27b89ca80bb00bc284805d032a0d0c086815b0cd6199c4bf8ef2805f0b345f6810d00ba0b3401782d509ca142c504832d1326065426c86e5098e0db401a834302b6133c18b86f70cde04e4118830716263ccc22b80ad16310c1e02e819506860b34504832d062e1bbc393810d02b600bc16a84e50a161b0a16ac5c7059b017401782f5060e043418184d9032a1b94263836d0cd6199c267850f1e461394295813b059a2bb442c83a108ad0b36086866b0cce))) (q (q (ReplayFast.packedGroup 6 0x136c16e80b50f7d033e24d85d4816b040c0c9883f032a2a242078219096e040445c81050fae03fc49a82d901ea0b740cb837d019e02dc05880b51e62005c097898c819f040c41f81050fae03fc49a80d1019a0a9415083fb13f228d400b8ab1131902de067837d032e1ae416180b3016e1a2c34c870301960202067c19701aa034c06782c30d161a644b44195896e064c081883f020204143eb80ff126a01fc26b8549032a085c1078213131a28d451781e90b6e2a1c43b837d093623ac081883f020222e407f893501ea16642cb8a79060e11b42048a5e896f064c07f893500fe040416984db09a20b74331865d0cbe2c3c5438877060e17ec2ba85450e3d06560c985bb0a920654081883f020222e408287d701fe24d403f84d705b203d416186dd0d323c1425d898d002e1c8c53c84b70bcd12ee0c985bb0a92065408287d700fe07a425d837d150d16ee07f893502020aa415088770b6e28d22a4c101032622e407f893505a6134413d8283145e1b7c18344bb820620fc08088b901fe24d426b80f505861b7434c8f0511d612dc53c846d0812015c35c80cf010112de2ca830708e2188a0cac1050fae065c0f48a86832701fc08280ff01ea040429a8195012609dc3d48193096612ec25b84090806103c4a7895112b60a6425a88770a9216ec36a86748b77135c07f8217042623e448a859911d5152626b82d901fe1da43af86410b4e178c2ca8808896b135c16c83d38b76179214cc0ff02020a6414f89210b6e21da0c9c0ff032a024c08287a904ee14d403f80f502020f4c47c80170326085c25a88770a922564331837d0b9a0a6449085b70a06256a2e6c2170326005c16185cd0d161c6a2a4c10501fe1ea407a84db05ba15d42a4854b129200f448683771eb20a6c5838b7a896b14d410b810501fe024c3d48193002e09dc07a84db05ba197414f85cd0cea0b0c05787690d16012c25a837d0c862564299857487a703fc0ca8093020a1ea429a807f01ea040416984d10e2a0f4c15f820f0432084c490895b122a07a44ac837d0b6e21dc2de85a70b86254424986410ece1c8433386df8b2e18d22dec4d705b217922dbc4d705b216f42f243d3832a024c07f807f02020f4c14d8299053e24344908877021e16dc36f855111b6132416c82cb0caa080c2c5861891b7191c64e46df89920b7416586de8b6f132416984d1059618cc31a85fb0b6e19642e58ece8dbf196432b817f0b06146430c454b89b60b742a5857487a70654049810501fe1ea41e986d5832e1b521e9c19501261c5407f827700fe135c07a86750ebe0f4c48a86df12b623ac2cb86671013188c4ae46df832a024c07f81e909ea25621e9c0f5032a024c38a82770dbe1a5429a805507a6021238dc0af00951c5607f86630dab07a44ac43d3832a03fc0498535020a00543d441958a6a0b6408280ff01ea040416984d105ba21bc3c7829d032a239c31a83d30b2e165445188d904e6084c02c84091612173409788808b9b005c0c98acf01090f4e08083d28b6f155c7674195820206541e9c8e502020b7426d857909ea238a11cc587038a17347a041958c3a01fc0ca81e78c2a32720cac61d09ae132416c82cb032a196432a85e30a2215f430c419584f2197c30e80ff020221bc14e81050f1e14d403f80f509b60b7408185a70b6e16f42dd88a900ee018c1078bbd0c8e18642ba851911c62e840cb823b0d421b540f3407f899203fc08082cb020617a403f86550cae139c11c85b70b7a16ec03b819507a6090429a871b0126236c454806b0e291c6e07f810300ee24844a880670e2b39245d043d381fe040c26882d30bd218cc08280f50202136c16e89350fae2a2c45c883f14fa28d432f84710506100c24a820f054215e4543819706fa1ae20cac5e909920b2c32a85a70cae1344169863301fe03d40818429086a10bc49c87450cd6197c53780951012065449984030e361c541e94a6f81fe040c03b810110c62294531c063176524e607f810114c508e603f84d105a617a431980ff020208e449c8a638132025c2f78874927317a426482cb0caa169c32b8105020222f449c8809012a1e141be83771176152445949398e8a103c10c84d105a617a4319866b0cbe10bc214868d81ea1a3245ec0ff020224e404a88bc8cd703fc080866a9013041407f879f06fa0ddc49b8549125d1d1607f810102061fec04a88088d1b1c843a185dc847317a426482cb00fe19542d384d105a618cc08280ff01ea136c16e81030af2298c11c89350fae2a2c41f8a89150e197c1418219081e065c3a2868d0d3619d406880cd12d31c0c05780808473041407f80f5046e08e429a809312b625743d4896912b1298e08280f50202040c45c88e711ca1e3c40088e3046e08e44b4c65f0432103c0cb86750e8b1d142ee481391ca024c4ad4667812611c44ae453581fe040408188130126200203fc4d105a617a4319810501fe040426d82dd10ee2ddc5b987d700fe14d40cb87be8a6b040445c84d105a617a43198a8b08e20a0c07f893509360aa432e80f509b60b7429a86750ed22b742d386670f7f15e4543466781ea040c41f81050fae135c16c837d0d72103c2f28a888a6b03fc49a849b0552040c41f81050fae197426b82d901ea083c10c8213146a2a2451781e9150e0df42f28b450b4e170c53c8add14fa) (ReplayFast.packedGroup 6 0x40404b8099084e21dc2f8848d053e072443a82790c4208de3a98eb90c82169c2f241c981fe040c08087f70b2a165c435885f00b22e52087c4d705b21794054810f060e10b4331853500c22ffc57f810501fe03d40808237012609dc3d48299032e109c43b849316ee08fc2ca8597129e245402b82130391124e07f81010152018457f8093084e21dc14c82770b4e14d407a84b707f6199c31287530ebe3ae433a8641041e124c49085c312a112de07f8595129e12d602b8b94846f2ffc054810f060e10b4331806115fe0b64082810105a60b74165878f032e301c07f81010152018457f842710ee21bc14e853501ea08dc5bb823f0b2a165c46c88a3042601640e4c6dd0da20722183c061060e2ffa216c0ff0202238c0498958860f0c1c2de442b96722cd431c8b2c860f136c16e857b021a15da087c0ff020202a40308bff15fe109c43b8307021d109e26482cb0cae19542dc8509111d0c1e08088b905b20b4c16e82cb0b2a165c53c8a2f00b62e0a087c2d909ae0fec2f28101117211c414186250ea63ae43af80ff126a126c58580a90b7604143eb8103107e0b6407a84db05ba169c56e85330aee2a1c0cb84f90a6e19d44c689f9041e049c087830686a302a41a88a8887f702a407f81010cf10d4607f810110250c1e05480ff020228d448b809511490b0607f810300e909ce27784e4846b186430a8583148507a62bf89b883cf041407f89490fca00a450741958b0a0f941d4410d8a122d92069c1970ad503460cb837d0e8d033631c85b4815303fc08080a9178102d61a58161138501fe03f85ef0bda257a03fc10d1269018603080ff020202a45ec406181fe040416984d100fe02d40308099012e0344069853303ce21dc066829f0c66190c43a876508ca09e40ca41e7816a018404c809701a6040407f81e910e201fc46d810101fe135c16c85e509ea21ca06ac01316c1034e07f8101016a018404c809702061fdc26482cb01a6035432c85c90b9601dc436886100ce2eca06ac0d309be01fc16984d10c363272069c07f05a61344069863503ce040405a8061013203fc04b84d105a618d443a827908ca0344082877f03d221c41be866300fe03d406a8a5e832b3c1431140d5820203fc08187f70806103c43684b510e5034e0688101016a018404c810501fe025c3bf81e910e20df40cb866302061fdc03f80f501a621d423282790c461d7439084090806103c435886d10e6166425a885f10ee084c25e40d381a2040405a80610132041407f80970efe07a4438837d032e198c08187f701ea0b4c26886330afa034c2cb859b10e621ac2728e9d0432103c23185fb0e4221dc14f82c3046a30ea069c4d105a618cc0688101016a018404c810501fe025c3bf81e910e2065c33181030fee01fc07a84db05ba0b2c42f82730426034c43b861b053e145c28c82c30cea1a2c3b486430a6e21740c180270e060d040ab8867004613da069c4d105a618cc2be85fb09c9034605a80610132040407f809709920b2c244848d085a10ac245886d10ee21a406a8061016a026404b80ff0202123443b848b10d2156c2aa854f091221b425a887303d221c403f850110ca0bdc069885918e2047c0098c2c80c3136c16e857901fe018405a80d1117a064e27a893681a7191c26b84c905a613441f885890c32034c1d340d58cb2195c2e485c501aa145c27240d58992136c1b483e518e9034606a80ff00c202d40808193032a0344244848d126612d443b40d581fe018426d82dd0cc603520cac0ff00c202d43a28409081a24c4174892a832703fc082879f09b60b741be80d481a302d407f810100c2218c23380f50e421c643ae870b01a103562bc893681a302d407f810100c2218c233874500fe03fc080886305a6134438e893b0c6a165449880570769018605a8745020a03fc07a810105a6134404a848f0f0a018443b865d03d222ec1be80d10c6618d430d851701aa22f42ca8597116a2284231840900b21c645c6870b08660eca06ac101016a02540f484f511750346030807f03cd033616984d10a22186a030c101016a025426d82dd00c215e445d4061820202d404a874500fe135c16c80ff020603340688061117a16dc25a88a500ee018c5de86470bc901860828101012a1e14449802906fa198c247874501ea103c06a86e30d5e018455940d58202041407f82d309a211942318427117e22d431986350bf603542aa803d077a2dc2068c0b5012a04040668893020a1e14247874509920b2c32c86570326169c45e840f032a119445f85fb01aa2abc2e485cb0e7622dc45286af00d62aca066c0cd016a123c04a87450992040416e82cb01a2196432b85a7032622f4207819508ca22fc2fd80d5155e17245b185cb0e7622dc01388a50d5e01ac06e4195816a1d142078219020a040404a878506fa198c247868c8327040404a874501fe040c2db84b5114a01dc53140d1820a040404a878506fa198c247874501ea14cc2a885570ab622cc01580d501a222f42db84b5114a22dc03184030d11034620780d081ab040416984d108ca118c45f88b501a73d2c31a40d1820a04043c2837d0cc6135c07a84db0dc61bec1a8850105de0c4445740cd820a040405a80950f0a1d1407f82c10552034406682a5054221dc44988a50a9616dc45d88bd06fa00541fd40b58326)) (q (ReplayFast.packedGroup 6 0x3752383c1c70b451c0e276851e8df70fbc0ee46f9847610cc3ee83c5060a0d0c3ab889b0ce51bde0008cba8dd30a2405f46e783b628e2370c36506b209ba36fc3eb06ca0c1230dc61b03691b7621987070dee20a43a6432988aa0ca236ac00319651b3e1b3817b0fbe178c01d46c59cf61ce2359c23b1c691aae1af8adb14cd1a8619583270d370c744ca86c303191a361ed83028cf70abc077467981ee1c82335c15b12c5199e11e81388cc312b40774643817e0a24310c293028d186e04e86a50d9917ee0ed8a548be300446b145ef88aa0caa2f6c11f043a046a2f1c1a70b99176611d8136899f076c26741f183e2047a2eac16f0129173608d811f043a04ba2e5c1ff0239172636787508113105c04445c784be051a2e2c4c1099a0da22dec1f70f9916ee0fb811e8b6f0ae407745b582e2047a2ccc26d170a135c1f94597878a06322cac26b0389164e1958327093a11d422d446781ee119a2abc2b3005d028605085568b230aac13645638556158a2bac2c505a20b3c1028f0e8ac70ab451c45578512030a2a8c1ef147604722a5cd1d1a3e0d1c68d40f3857203ca2a4c2bb0cad14d6052845c8a4b10cc18c452386ba0cac58c83268a4307d40e0450183ee070227ec2411c6913e60cc818489ef11cc23d8328897b113c14c896b065512ee12e81c2896f0fbc18144b58792124e11f84351cd9123e22d8044891b1b0c19544698a1e1aca233c65d0b8d034607e80d088c703dc2ec446189d2158a22fc30d144510be5048a38885b0a0c35544298afe266a213c33915e50fee28886e686f305b44f44351966e243a198ca21147102ee32f80ba81a70df4069432f8a1a2c8a095c58d075104a609582d702510c1e2078aae853f281c52a429d893a23f2126c51904990a6628b86e884f70aec527427988e21c7213ac51b0651072615a8b50832f0a4c52b419388362d120c6c4f1060905ae278830282cf107c475414f87221d820a6c22d0ea9043e15887c681eb146c0a440b98842287a05bc58d038502c623f8f48809f0e1402740a9848a059a04cc4610982117a04bc4eb02d6047a04ac4ef03fe047a049c4770c61018616b82d1159501562388624808b02a4030810501fe03d4080810317fe2bfc022805506a2198404b8093126a20fc3eb8095081e21dc24d809904fe09ec05c80b10506276c5178a8b0b36149c53c8a690cf611a204cc05501fe024c49a8101015201845ff8aff012a21dc154804506a2040c41f8219020a1f5c04b866101ea02644ed8191003e1b84362814e8133015404980f5015203fc49a81050fae025c081883f008a0d443308219020201845ff8aff012a21dc154840f016e2a1c24d85230a4a0fec53484710c4a0de40d84093812e011402a83510cc201845ff8aff0152041407f80f50202136c16e8535012609dc10c87a9012a21dc14f84f5085a02641fd8b770cce1c743a9875f0aee3ae433a8533031a190c4868497134a252204cc0a900aa03d4030804506a2025c13b85350432041407f80930f5204045ff8aff012a21dc14f84f5085a19842908523128613dc010819116a61b8412086c50299025e022805506a2018405481011172025c13a82791116239c29184f50859025e04b80ff0202015443780a900c22ffc57f809510ee126c45c829d008a0d4408188010432103c082878f0cc203d404c8191032e043c445842d07f6149431088cd1e0a0de423787188133198407a84db05ba1a8475c864309ea14cc0c9409781fe0404054806117fe2bfc02a809510ee22e4022835109b60b7411f8b770132025c27a81938aee10b2087c101020a1e3c45c80a900c206440cb888b0a4610b204cc103020220042c085910b26236445180591715025e030850900aa0404022835105b20b7427284eb09fa04b4440409589920b2c04a405580c22ffc57f80a9099203fc08082cb00aa025c2f88877012b195c32a807f8af6043202ac06117fe2bfc03f80ff02020154431848f020a1e140548745008a22f4207866101ea10dc214809511620de438c86f9065d0256054842901fe040402a8863091e04143c28745008a22f4207866100c203d404a873d0e863c14390837d11761484292866b110e189204ac05501521d1402288bd0432103c0308bff15fe132407f8101059617742d384f50caa22ec43b852116e501560548745008a22f4207866100c2041407f80f5012a119c3cf80550cd6025c21b842f013224b4290819281330de401087190df20cc204bc06117fe2bfc03fc2d905a60b741658c0680ab03fc08280a9012a1e7c2338745008a22f410c840f0cc201845ff8aff099203d408084db05ba0b2c14186250ea61d643ae84f51d721cfc49b85dd0aee169c299865510ee01fc24686430e420a9c1bb8905134a24ba022c06117fe2bfc05480ff0202043c04b8745013202542138877008a2dcc02a84b51261015607f8599122601545ca404581fe0404054806115fe025c04c8095084e21dc246865d020a1e7c233874501ea16542cb89311226102402b82130089026605480970e8a018457f810501fe03d4080878510c6109c24788770cba02642ca8597116a2284231840904260164022cb95086a0ecc388870b167a1a6c38c80450109026607f810110c60aa424784d705b219ac5b98465046e187a04bc06115fe02a426b82d901fe) (ReplayFast.packedGroup 6 0x1efa0e9c31705de135c26d8311062e1d143d08aeb0b4e06b4612805f09ae0b6408082d305ba040c2f38b31025a0c240908879103a267c20782190bba1d0c34c8f3503a625d23a2c31705de1d143de47a782b205123a2c74515d60c5c3d3801318311e9e07f810300e601d41e281db0f4d1e8618b82ef0f791d1618b82ef0f7a03fc08181ad091e01cc03a85cf0eaa03fc08181ad091e01cc03a85cf0e8a1efa18bc0ff020601cc3d0831717fe1eec0d680ff0206076c3de8075078a173c3d3885a8f7b135c26480ff020627423d0c7bd03b61e823dec0ff020601ca3d0c3170f7603fc0818af118ba132426887a717a2116421987a100890c5e5ff87bb035a03fc081831700e601d41e281db0f791e9e07f81010f4d1ef627881ad01fe04043de87a7814a1e9c05347bd8f7a123a3ddc7bb18c1216e362848e8f77041459587bb035a03fc646885b1396273c0008b709397123c07f810105a60b2c4e5485b9136321a3dececf0e8a145c3df448f8992123a3ddc1ad062d1e6626480ff0202134451080448aa7135c26480ff0202134402280a51d92288c22c83f90a220e84737436b8992041407f84db06d6154c01b4021820a03fc3de802110b600943cc80310f75216e08280ff02021e0c018877e804303fc08080230056008442d47bd8f7a008451747bd820a04043de80250f11251e0018b249023132426d836b01fe297c4088a4100c6251a537c4eb138d29a60ef81e518ad298e0ae8c3e94bf297c62e813d18d1297e1a4834d18f5293e033806b100d290e07f8101014928d60058c10945f03fc0808897005221a2511c4c905a613441658a2293d727ac3e0802b1205289608280ff06ce00e23dfc4c905a6134416587be89ff03fc08082d3059613fc4e549e993d22d82511c26b08ba0112510c0a508b114d626480ff02020b4c26882cb04ce14d40224a1f85b20b4c16e82cb143d259616982dd02a91d0626b82d90bca259416c82cb0412041407f834b0e82320455d89f4943f05840b18e8e941f032c3e4c0ff15da246a0f3c10501fe1f240f3413d868e0d2c5b54135827a04d23dfc2650f7d28265b080091739281e0908be693f300245a049e9801e2d524edc00100162c824eac90f09da296a4e1c0a508b526e62bf84d7099216741d285bf07f1266e1b1817e9303132408280ff09b600dc01c817b06d125ae158826a8227138408981c0857325a408f82b904d918d627781f712d118be3178635087611f448b4969823a066c08f47378cb21cdc253812a92c70ab454145018b0e14024aec1a700a5256e2bb807f0af12566120823d1b2d253e15982ad058e0b140ec81d10b020712077c07901dd24f6124893c9297137c2944949834605524a1c943160a07c412e820492870804104825d15023b040178146917b0a3c7a143bb877622f22e3c2a501b5164610d85908aaf086c2e3855716951ca6313850b15fe184c250847308b1150e2a186390e5124ee0bc8a82927316040e149358a2a13ac512855e926724c46d38d9d0862366a498ceb5086e10d46fa492f91820f246f840c58a360314582492d96d20dba495c51b04a205b40a4492183e6045a48bc58d074d16ce0d785b31ccd245628d814491cf11d422e47298bf2014439448d991ce0262112c1eb0aa2089446c49138b0e07dc27785da921f227c5b680b6921b1bbc482c7270a85188631080a491fb369431c8da0844b07b4112807291f30fdc1fa84130601239e22d84751699239605b893d01310ad605282b50389198601b86610075238e2c681c091b70564287814891b313840e048cd83ea045a45fc25d028122f62bf83a6916f15f42d1859d083e089c2f248b587ba023c03948b388e6104424e826e845b108c11685e4916305740b08e208d9f13a436740d18cc60342231c65d08c512f628b84bc885b197c21641fd89de07f22dec4ef0b7916d627585b4915f161428045c78a32171a213c50d084d12de27684b6853f275414f48a582e213ac08d48a38f9a2d5c58281f10556252a450c1a91535226e2be8e9a8e3f275438f4287850e0992445c6270c2107c6277816f13aa07c4445489386ba3baa447c50f1609222e5ab816f03fa28023b3c35f0ecd221e1af830490ef189c75448738c4e14aa438c231160921be1a387e28fe715f43f943298a2e0ca22f7c5170bdd21ae277851e83fb07f40bb811e8e0f0f1c16a45f79cc201440d987070bed09ce2bd827280d339840344867847e06ba432c6270a5117ce31c85f282a7143c0a9824b028d218e219831a90c3129c328485f89c2189c57f861313260b2439b48298c721a3a409c15b098d17262e485f89013058426348019d5e06ba39dc6270e762bfa3f9c6270b451f96065816312051b1628b8ece819b10c406686c507391f1e33b87f305a91efe22c80448f53143c4474525886626042924069836a01a404e479f82c204e23c7c53b0bf11e16218823d0ce5123e16584d105a609a4247476987ba0bfa3b3c301091a0c123b2ce45029617623b0c26900891a060b88515085d037656e80dd0d021da23aac5171d3d123656d835f091a2a723a8c58b16651d3621f83248cdb145c33647478b163a723a2c5191d9d1cee308873985621962230c36702f6118452a471f82de10ba38ec5a30b3a1c6e11388fe8a47144c29147078c3a1c1a38ac23b047e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x182c2e841578042058c09e82d905a608640ab81d90b0e10a41de83a70c1e17fc42d889e8433008409e82d905a6086448b83bd03b2055a10cc02102c608642f387ac8583041407f82dd059605fc01e883716c108660108163027a0b64169815703b20e7c06a8ecf1372173c301889e82af008409e88af0f5904f65e08185027a000c595413d8042058c09e8a9702ae19b209ec18502c60084264810501fe136c26882dd05961164022825f07f6086427784ed02fe0da401e813d0022317210cc1850f32011412f8231030a10cc10c8343058219cc0ad800f000616ec59042c1928e061210cc04504be2b9c09ec1850866002406a82d905a60b74165818316f2003c5b081f71472166409e8b6b07922b120b1c2d30596058c3ce881d04d5058e010858705b20b4c1658163008a245c095826b077a08642e781d90381086601080450b0e061452d85ad027e2b440048b7482c700842c384c905a61344165845d02c613bc0fb8e4d0b29058e40e8185001e040616582d304d6061416c810105ba040c5a18b89164227843d1807d0ff5057619c850d0a5100860ae81630b0a0084273866883a71fe42bc402182c6057406a82d90596008410087ad0b0a132416584ed07ca39342ed82c10cad058e0c2848f07f600440ae8021030a058c56d81d282c7008410c80d505b20b2c100818518922b4c0b1431f85ba0b2c0bf8185020a03fc08080cb0ab21e6c42e801f11f5077e16e82cb02fe035416c8201030a2d645e28bcd0f42077c1b5421989da08620aec0d505b20b2c0108201030a135c264831f091e1efc0ae851f0b062e4c27683f30f921eba18fc2cb063e288c01082dd07f605fc56887ba863f008426484d106420c7c22e432185960b4c022826900420c7e283815789da1eb2010c4c905a6134416584ef043216140108e4d10d61d82010c4ef04321614272818505a60b741658265008a2044286831f0a260c840ab8ae710ce060c2ee80210f5d219e1f2818c9023288c1fd84ef04321614272850b102216c61f285b09023136c16982cb04ca011457e896509920b741b4898103061d540108b748ec311743b047c994be132426d836d030a040c3e4881100d60194417485b8b86167241bc18505b203fc16982dd059630545e28e8f18420d2c0658161120d20760c2810501fe003c00187bb139e2c823ddc7bb03091f3e48580631055179e2c1891303ee22aa2e8c5e70ba11ef62768e948f77000c0048b148f5f00445b541bb830a00440dd8b268f5b06140078011182114d616e82cb15b614d23d1cc0b178a090461647a19792057c5ee479d808a132407f810109a2270a3ccc00316511d5606a89f916751d1e286852e8bbb06140088b4885f305c452e418581aa2e62093c83700ca293208ac12709c20bec08a818483cf03544f4418585ba0b2c278815d09d206141cc84ed01aa0b643818201024e0bec17c85dd171e079a2eec4c909a211641738b4c83cf28242ee81e70e8e003c5cb474781aa1d1c5d7843317551d1e08280ff14d2283c065836b005a1e72381c15d05ba0b2c5a58e530e8d14d61ae8184824f049c0b584f109ff035426b84c90a3e13fa093cb1f01aa14d43cc8127173114d60ae82dd05962d2c4b08184824f049c50380d505b20b2c100875517de035416c82cb0402281c29a81e30e0630a23aac10502061d5229ac10501fe077c29a88f30f5e00ac4bd479982ba2d723aac7cf0f5e006440d412785b20b7409344ff8a0e0fd20aec10501fe05744e784fe8e8b13b43d4453581aa0b6408280ff0596040c0d681df0402206c47987af00ca00644be82f70f9d13fe00180d5000a2e7216dc58b04be07120e9c00f182106ee06a8003174d057606a8b1b020a03fc4e7800f164103560dd800109fe0b6c0dd815d03a603540028c1083a71d1427f41bb82ba2c9c06a8b1509fe0b6c4ed40d581fe040c27f807300ea2b5406a810515ce00dc17e8adb0f3206ec207415d800e13fc16d8013164103560e980d5168e0b6c06a8b43000a2c4206ac0d5008a0b4c165830904ca0b6c5f382dd059614d40bf815d144a004c5f9453581fe14d40aec1d302ba2d9c3a2cb1505b600145b0415d97d60b7416c8745024a0b2c0be810517ce2c7c0ae804102421eb23a2c1d305b62fba2acca1f14c5035608280ff05ba0b2c27f82db01aa156401b899b0071156627f82db0ab2002c2eec005162915664ed8b6086d7041407f89ea8043041407f810100421e8c1b589d7003e22521b5c029005a250206ac4ff099203fc08084d101aa1164776845681ab13fc16d8ad501aa163416e82cb15a205fc573836b0ab2139229ac105006d035627f853509fe2b545b582db01a914d616d8ad5001a28d227fc1d317dd0b0616982cb089e011427f826483a70b040e98ad517e5058e5b58c110992041407f84db05ba0b2c634818506de058c4f5440f827e139218bc5130a2a14d2184c0ff0202029a160c3170612074c0d682d901fe0b2c08182c100e60fa4101430983a62b540d680ff05a60b2c081807303b60c2420786cd0bba0114132826904ea16243a445dd8d4a10942278007163a2c5c58888671671103e0da8231008a113c16c82d305ba0b2c603823f17810c264c08308862f06b40e984ff01fe0b6408282cb02060b0403983e90406273c184c00d16b90866247851f0eaa) (ReplayFast.packedGroup 6 0xb941448297152209f41658a8708ca130c32f829313ba0a3c51882cf04e212a42538937152603dc15485eb02ce188c4c7818f0ebd08462038289052e2a4413e82cb150e11942618487059e09c42018a7f0952129c49b8a93055217ac11b8622831f08440c78674880f0a24547855d080e155a2aec289151e0a242ab8289051e28c410a8297152209f41658a8708ca130c16782710aa601640e586d30cfe0ed22acc4651e0a1c2c31185eb1526129c53f8397076109f61c3848305120a5c548828f1462055c1fe8421083e10642098841151e29ec53f821300b211ac13e80818da61b4434c867f0e7a02041d983cb060d0b2e14482cb14fe100c14b8a91052627741478a31059e09c424384c30942128c24f8a93126e29c407b82e514f611ac2ac8a8f02ce263c108818f0a6e119a0b3c1670bca15ec2d1455988060a2414b8a910cbe0a3c51885a9110a1d0c29b87208aaf0b9453d440385120b3c1fe84030aa7023c420453786ee2e443ec453586fe1372291cd371162386228fc285055a04fa283c3b702ad08d628d85ef0732115413182348a070d1c0af867289ff0e144ae44db8bf204e431b815b1d41135e218823d13060e6c3808e450e961e3c09c40d985420362268c1211a89132636086a5013512f60d0852a891f006c0254485834a055223ec4f1031a2c3424f815688d313841d240d580ea01ec20e80d488bf037c03a444f894612a409542bd889e12bc15e81f1053e1962227c4af057a10be28c85150cad092e125862088570d2c1f9c90d06350fc631c824102be1a3a1e7c2410d1d030e242829701850e8620883f086db145c3b340218042250a1b5c0210aad0cc601088b2865700842c84321804224b215cc02105710c7e0108680862f008434d430980421a82171c0210dc10b7601084bc85b3008429142d380422cba054c02101510b2e01086c285830084554429d80422802137c02113e509b6010845e84b70084533421980420cc20f3c021085d07960108468805f008401741df80421b620e9c0210d9506ee010825a830b008435e417d80423b6a0b1c02105c5055e010826e827f0084136413d86660c9a096c02105fe22cc195412580420d6c1ae826f08fa0492093c02106720bb4187830d084e148c197826f08ee0496294852f034a0e3208ac35f0ff104160fc8b6e8207039c50d410181be27f407fc07501ab087c04740b789de296a022c50b1529008602284250042061408280ff000606ec40e87bb164a2b6c01c803716520d0c0ad86730462290a022c309004101062d588a6804306ec02082d3016e0b2c08a8265008a0b740aa82d901aa0084102818509ae132408280ff020613c4274810102fe0fd417e8037089e077c16081e7043229a43f2410385b20b74097804105a602dc165811504ca011406a8021040a135c264811d027e040c1fa829d0742113c09282f709ca136c268850b12dd049602082d3016e0b2c08a8265008a132406a84d700420b64102810505ba04bc08e813f02060fd4227829d02aa03fc01c817d0aa61964190821903ce2fac0b08740808302dc16581150042132426d82dd0caa288c020831709d20d740e9855c822b0b2c06a802105b202dc10284c905a6134416e811504d2011422e80f513fe2d7c3fc8f110a69045616c82dd022a04bc08e813f09fe040e0ab810282030b7401082d909e204b408a8126808302dc26482cb0042195456d810501aa0b64102818505ba060c51c81e70202156453487c113ea1d54020842a816f008406a84d709920b6416e80b707ea04f40928163027e055e0ab8184827b04f426480d509ae008405b83f5020a0b6407f84db05ba273c278818d025e173408e817106da146c3818a4b0f39058e26480d509ae0fd416c82dd059608240928103027f281c58f413d8992035426b8021016e0fd416c82dd027e04f40928961024d040e0c280ff02060f3a0abc15700d6019c7484157830a03fc081881f00c623da093c2d90596035410484c905ba19640bf832102c6049c18f81e50a6e055a093c4d705b2179452c84d705b2179416584c90cb203fc09389031252249429b85a91945049e26b82d90bca06140818065024e140c40d4163830a03fc0818163106a254a190c4db05ba15da0abc18501fe040c0ab87ce83cb06140f28c20863f061407f810312ae01ac033881884332d3c5ee8c21063e2de20f2c1e51945058e0c280ff0206254c03580671029055e0c280ff0206293a09ec4c901aa135c01080b707ea134416e82cb09e2173409e804508b22b6c4498182827b02dc27882dd05b204bc08e813f0b1606dc74c82d909ae00842f286010b3e04f209fc2d3059609ac3ce40b78042035416982dd059602dc0ab84df027e09ac511890f15b6144c0c185cc827f055c26f80b70042035426482d905a6134416e82cb0a3611740228917027e0ef40ec88e3025e046c1044157816e163401084d709920b6416984d10bca055c0ec8429077a13941d3859d05fa11743fc8a7282af163401080d505b20b2c4718e99041102de05b8917077a04f60c28003166102de2c6802109ae0b64169844f016e183c2ff88e503b20ef42f2859c816f163401084e509ae0b642c685e501aa0b4c16584f113aa082430188e31c960762010c4d705b20b4c010858702c604f40ab84ed07ca04ac21481d9016e)) (q (ReplayFast.packedGroup 6 0x60e274835d04b505f60db81b91351059e278811c824713a41808305061e0fb40ab40f1806e13fc01f40dd838a06f42718163028d03660fa8a3881af070c4c5802e818306a410e813e813f06a44ad88ea8117191c288855e810f126c018853b01b9021616282d1030502061dc82ed0746133426582f700d901be2948b010a5901b618882ec80b3104c0ab4055855609ba027c28300a9012e24b83750e41012607c8471036209e2023c1a9071900ce1f383a28047008c019881f00d6206a019c06300ca25f2011c8f7100a019c47940198512020400c87d900462e44176402388fe0a2400c87d905a2008c243809f14e20e14027815700661044042402385a20a2400c87d9052e2a44011804b1082014c07d80470eba0122025c2cf16b50126138838b14d611bc31240478cbe0dc41c5804b0e41008e144808114ca0b3c1fe840d0aa50066144808114ca0a5c548865f052627741478a31059e03f40c88047004629ac2418019096610042068a7f1082022c03780d70182017c0368a370d62024406c893680330a2414989dd008e008c535808114ca0dec0c880fd052e2a4432f828f14620b3c138805914f603c400c80870246119439084bf0eba19f4376804902ce29c40be862282cf0dec015893709520802091c4c314d60dec543849d0a6a128c53f8a71126e0bc401580490d0e1bac18540878512020453281670245006600c8087083a21020b3c2c505120a4c14b828f14620204532804713ba008c535848300b229ec54880f1031e29c40c88167150e08dc1bd82cf0836021c02486870dd6072c100ca7f05e20c2a0e5c2c5051209c41498297051e28c40408a65008e27740118a6b0906016453d8a9101e2063c538819102ce2a1c11b837b059e106c04380490d1603f432f8211152623fc2e18a37041a0a8c161416786f603f432f827108ca1c843ae816703962a3c1008a7f04222a4c2f5862284270a8c32042018cbe03f41bd84650dc61c4c25f86fd0e421d7413882c505e2188c2f485eb1526195432b85a70a660f44218834e8397197c390875d0e8609c41628215110a1ae431185a70c7617a432a8a9282cf059c53d418f86fe055c0b3c41b024713ec54740f18906121c258809f14e20dfc0ab841b03962a3c3ac8716813f063c060405985120204532829715220a3c5188059013e2102042ca7f092a24da02cc2130032016404286931e0a1c1204fc28905262774023802314d6120c0608297152211ac0408a6506f603f432f80f10e42121c0c7809f14e229fc1bf841702ad03c6144829715220a3c518875d0e09036e1bf8ec6813f12542448166808f0a240408a65052627740c880fd052e2a4432f828f1462011c342868b1e0a035c04f870514f5035e167827107fa10042068a7f1082023436d806d146e24dc10682a10585027e02386870d2a1a1478282890102299414b8a91051e28c413880f104f61194543809f126e035c20e8411108229fc109801900ca020a06bc28901e20a5c548827105260a3c0408a65008e1a1c3428f0504f61194543809f126e11fc2378a6b0962024435b86830d5e27740c882cf058a021c29a83c314e200ac06d80d70b8e0afc150805f13f628dc3998201131e041c091427b8c4a2a420e5c6950e7e107420d841110822a3c53f8019060e084c1e68082831f12642458167926e027c54340f188fe0302043c0190aa5012e2378a6a808f0a241478a31052e2a440b38a8f042a0204532840b06f60a4c4ee8191009600644208047004e0b3c13882c5011e021c26984c3082e107453f8a7b0b4a11ac0c7893701e2027c54383a3072e340a0c7c02714ca0dec015802908ce29c44fd8a9304f6156c25b836e82cf0a240408a6506f60a4c4ee8191009600643b1884081030a4c14489dd052e2a4413882c502ce29ac298846f010212e40c784c507020e3c53887d90322008c13e8685008e08dc0e58a8684fb3c143124237804e00ac49b809f01e1084616783d2839729c45358425062a340419185170a26341432b85eb1525063e1448081080629fc0b383fd052e2a441498a6b0a6208dc252849d094e29c45438a930c2a0c542f583251c5d020614482971522059c535846f051e28c40c7821114e20e0411b82710842107c20c841310822a3c53d8a7f0426016404081ca846f0a2414b829313ba29ac298828f14620b3c168815708fe014c0478a7b0fb22104011805919e108460c78289052e2a4414989dd02ce29ac237865f04e2084431283730eb61d7433e87210922126424b848b14fe24dc5498a87082611e404f815714ea0e3c01387d90322008c023421185120b4407e87d9071e014a0c7c289052e2a440b38a6b08de0a4c298865f090e08dc3ae821114fe1294254818e846f0a2414b8a9102ce29ac23782710c4905f626184c5098205f426e8a930bd62a1a108c487152211bc32f8f0504222a1c251849f126e29c407b83730e310846548865f08de1d741088a930ea63ae478284c3090e109430a85eb19361c641b98a71095a24dc15486410b4e16bc2d48a37148a2a3a108c4c3090e1314260817d095e063e538893706e619e20b3c289052e2a4432f827109060e1c13e848709860b2c543846505ca29ec108855902ce29fc1cb818f0bd62a4c0be84af14e224dc07b85370e31063e23286230eb21c341d84167880e) (ReplayFast.packedGroup 6 0x21dc032838d08ea10943f986270a1615f43098231009614ac1c4859d044e17a451680f90bca06e40ab85a704e60fec4ad809f09da17042df8487094611240c4819f035600f4067825f0142053403d801f00ce01ac05e806301f60eb41d78057010e197c30f87530eb21d7475c86950e42010c3bf82a90f29010e02183770106085c43d406380c6083c4a280291415083e015802d1211018e3f080630f8902f639587770eda00c43b8406b9a26345c6868d110a06343a033c20f075a0ebc020805700d6215442988490ef61974033406b881a197405e806b08c61dcc1bb882e817b1db440b880d00cf0ddc02440418082159403580670fed007e01e85e90396083c00f804107920024684401f844e17942d383890bd202f41ff840508120b0c411877b003e10b205ec157090e02f2107c403080e203c03588308397350c69d8d391a7a140c69f410f88d60ed4735861e810f234c4778875113a22b41518086817b02f424c846d08d621d403588ac817b0ed438487110cfe3ae4356875d0c3e043c0e5820f017a23bc10988ac841f1fd410987d2839727640358900821f27943f880bd11bd03e62be8627098621dc032838d08ea142c309804b072a033c130833908b1033e2be86270b3a01943f9850b0396184a032c8770a16189c29583890afa16743f9806508ea12840ab85df021e1392032c8770a16189c2958389044e15f457f8285056204fc2b68065092e1cea025c50b0afa012c272406589860f4a025c50b0c4e15f42ce804b0c32184c2dc810e80971fcc14282310afa189c2ce850b0a56012c1e288770712089c2f4849b08ea182c050820f137a06dc130825f04aa04fc2b681a9033e06ac0a6848900ee09fc01e80cf1ada0f14011806500d6019c2f2880704e603e2067c3c5091226f4212857d0c4e16743f982270a1617a4132856500ca055c2f28487089209cc27680cf050210344188773105e20e432e837707fe0122140c057080d01961fe841f00c909fe23a849f1d6d0536211814d00f6128c0ab4265937a122401e80771a2a35046c58d7d02c220944f680571121083e3f9857d0c4e16740e5c2850213089c0e8406580ca01ac033880d10161fdc046881680cb1594084849500ca1034416882f107219740c5c3750091042648d8919124e023624883750cbe0122025c8770a16189c29583890afa16743f982270936109423a804b0372074c0ab844d0942128c24e84490c260a140508a2d0bca169c13983fb12b6027c27685c10312067c0d58265007a08c42f4825f00f6023420180cf0212015c4708899119e229c43682a70b56021a084c82b1066207c07cc1090a45033e6a98d551ab6355c2818d58809721dc28586270a560e242be87f300960b4414285770c261514272404b8fe615f4313859d0a1614ac24d84e50afa189c2ce85df082a107c21183fd10ee11d4285852b07121fcc11385e9021e184c050827f027e151c0e5851f0aee0abc299804b15c22b8c4f18a191542213446b8ac3148e2534141818b08e203e2025c499019e012c46f88e1118e1ffc4448899119e229c4368281031603e61ba820f08cd012e07c80571086215442988490cba187c025875c84ff06240d4819f0356100c24c83b3155a279442989bf0fe2237c10b801d003e09fc02b86a88767197c30f87590eb61d7c386867d0766123c3ff888910fe226407d8281042e19d415388e0891f015c42188230ef6207c00f837b091d100e570840315c6278c4d98a19109a235c32f8281042e0a9c50182788937089c285857d071a2bfc1588285027e15b427285b90bca130c39d42c3844e2ab41618724893311b423588de819f0ecc384867f1d721d7430f8955019e2bd2132c577059215c4132410f8a16189c295810f0a8a217a24bc5b909c90dce195844702ad084645781f709de0dca0fcc49d07f2132c22e40d784ba2a0406b8146820b07e42c3810509da0844272448b839a073c09f423988a628743d582611df6166c4e98615056e144411c87368913128c07744838b9227ba237c79f02c2241435d44658b0a0ea220ec43510021e5a0c1c6ab0a1a04f419784270ff2049c0c184730641105e278811a882300e42db803a881b20ec035881888170dec38c440780ca019c48e440381fa03e43c543d38c9219342f282d70aed0a961e98063005a14ec1528cb7024223d21e9c9b702122922152c2a50a76021c65b81210045018e3f787a50ef21f441538063010d0aa6154864087a30a3c52b43cd8b1a07d41b981c087870d6418682fe87630ccc0ab41938836064c52281c0872f127c251803e871b15f4285888a846f161411b437386ba227a09ec35302790dc621382d306aa1fe21aec969023e2b1c28f434f87ce03544de432b87520e9c18ac3df0772055a034c23f086e0c6c37986a300d1018603081ca860f13842d042cb87020e3c01c42c38b061394276831081e712b401a80f2857f0ef42bf874905d90af6774899105123d0a150c0790ec6175a14bc4f102ce046c0ed815b136109f627781fd12d204fa13dc49d08b909c61c5852c846f13b42d84215874a0c14586849f08e62a9c0ab421189c613b418285db09560ac42a78acc841b0af453a42018a1e1ad20e5c285065506e624f837f02ad06461d5832d0a49063e1f6835b05fd022e273808a814f02b4053828914ad))) (q (q (ReplayFast.packedGroup 6 0x2a74246849d08aa063c178402d87d600b2178c41100a6285416489e681630cdc1d8404181620102162c50d017604f4198832e85870bb41c08326858315fc4e342b7942e3d8215aca9d08ea19920c7c35f031e0ccc17f83dd02ad0abe1de8016855316240ab81d307c60ea2153ce3b07ce138418242a581be264405281bd051e2af2151c4f1074a04241d4419589de06541f2810907490626221818885370acc15582c9058a236c0a042878a1e1c7a141c1f50581006600c88ba8503163451c840f038909fe227867a84f3070c0e2890f04360b140ec4277888610e428389bc84030914100813e84e30d0c0ad8f60842f122c10b42658b16071430c86150a222a7a12cc62f052224f212ac2610f560ca422a83d10155090e42c8a6d060908be1a48186825b04b40e0422d852a149c5af41cb8592072a068c0d1038108761a581610ce5085e49e891f03d604fa109c0070026331a107c36102ad075618783d50605072e0d38660835706ac007819e835706ac6868005196106ae0058009035506e6187868c81db25fc07684ad060906de1148ac88363047c2f685cd05920812042c0850b9906ae0008cbc833f00240018cb483330b1c09741978dce3afa0c5c51b171e13cc4918b04831310e40ab417d8afa271a0a8c59f0b46106c522414d8a0207dc096c35d0389049e45a807a821f07fc03d410988e62a9c23e41038e52005a07ec4f10df103ee1af812c81df131408140db80be24ba069c25305690346111888c819f0e1c02940bd88ea036a05dc50d024d02862748356811b059449a4055843a0152043c36713bd020e23a81b880fb13ac49d407789da1b7a035c5d7094e174a033c1650401019654c841680c707d403c4057882a055a027c12f0252087451c404b87160d02015c1d50055012611d84c902710106478852e807b0e44138403188260e3c0ab402d87b6055a015c129045d00a63158612803f0aec1568612802f007c3f9828d0afa189c2ce8227002e069409f850b0056193c014402b803e005c3f9828d0afa189c2ce8227034a04fc285857709a6179432580298c2609540e84023894e1ce200ec6190942184a00dc17d13520aac10140178c4e1fcc00f828d0afa167411381d100561fcc2be86270b3a089c00f802900ca008c2f283fd098622dc38d822d0a1614a414685e9137a13940cb802d056206dc130825f02c6196407789490a6613ac274803101f2006c00b87fd0f0e232446188c71196231407d837d0922033a00dc0770036007401e8041197500f600e80570a0a2b7c66c88c119a1006e01e8067017a006c659402d8c4e142c294801f0fe615f4272859d00461c6c0158227005217941fe84c3099622dc116861902ba00b200bc0490cbe013c00b80830ee9012642380571549005e3ac875b0d2a1cc406988451546005c3914031806201243d889a1133226744cb847100d50126025806306f6197c02780490eb61cc406989bb092226aa025c7b70f6602343dc403190f621e43c0887d10fe220c248837501fa021a016c197137a06b4032828d0a1617a422c80911df60e6415b817d02c604fc29984eb12920624104805f005a00c407e807d10f621e443e887f0096220a03ec06301760a0c02787530eb61b5c398807d01a6015c410407d9312259c14d824280c726d44df89af139a11b403540318f021dbc3da87b900ae043a016c0f900c603ec018807d0cc6020c3c487870f261e2c3c684910059020e02b87e90fc21fb43ed8491031501f63c880570fd500c610b801701061a4434986970dae3c14376873101a600c41bd830b00fa234417888dc80fb09e402b8ae48063299450280311191018e031806680d7124406840678ef61dac3bb8775011a1df2031c06310a2215c401884f1096211432f846b04f21244782806680c70df42b5872f0dae141441e88270ffa00c614d8277048500ae014862700461fcc2be859d0e36089c2858529003e00ac30c831d006226f427280a10aaa26a477d40318fe6007c146857d0c4e04242ce402b805215f4313859d0fe6089c01185e509860ac432c8555138d00a62be87f30c4e1674113801f0a16008c38d85e50996130c309838d005200ac1648151050e26f40ae8458805b0dd406740298c4e142c2be86130fe6007c146859d044e09840e840238fe615f4313859d003e0a34113850b0a52177c0148023027e192c015c01f0fe60a342be86270b3a089c09f850b0c2609640aa4029866a0cec0ab84490c920e32011c01f0332022c0d181a102a20b242be86270b3a177c28582730b4e14a43f9833f067a055c3248613071a08c4212844d0372010c25186c7050e06dc52d807b029a13b401e819f004600a4035804100562124765880c80570a0402b8ac2805302f4031805710d21e240148896804700f4011802d00d602f4031805710ba00ac3c1402d807a010401680bd00ae018a016c54b015e33ba011c03d005a01ac03e8022805b02f40318031005a015c3bf407d808200f403e81ab054a015c05e8cb2835732d4670834d19b901f601e807d024202f4690419f8396008c07cc4d11971033e1ff80878cbe11ac04340a18a16186430984a108b2132c26684750bca14a4323809f834a15da043c7191e0a187a033c0fd0802102a032c2bb005d012e32f846b0c3e12441ba81b0808711d424e8156803f) (ReplayFast.packedGroup 6 0x11c6274820a8747163406b84df074611c223ec0031acd085610a83fd0016085223dc00f1ae511de51487a6810b0b44042433d867a0bb2153c3e7137a163471d82a7147911c62c6825d156e0a6c487421588e20854278820b1a610856238800108ee13c410a8cd688ef00040048cba88eb056c0f344739b7e0abc6dd4471833e0f9c199c4291b7d067e0cf8d6286070d0c57442a787ce0a9a14ac3bd0605072e19c82948337066c0e542c386660b0a18ac3b706290a06278828087d713c41f5436186721d1a19bc33706c104262788108837313b40dc446f8a1621ca236c4ef02990c9e1998326870313bc2e541258702049200dc21b003503de07b868882eb14540ba4341847e10dc1a040d7956e035c1598a8088d7011c032443d800633621b9c373087a0caa234cae905be1bcc0ad8e61032d119e00486d488c70d2c23743bb887a0eea230c19108b30014665444f87de12dc22f8421020111260078d668323100c0c88349055210ee0028439801e32ea0c8c0050846100c669819119ad10be0098400885b003c0098d6888470014668441f86b2185a124c24907490b2e16582b68493162471d843b07ce0f0c124441b886608ec4d887570cd6186a20cc3ab083206ba132c2b711f105d60ba83670142099220ccead0d3909862128433069209844c8440f9dd211fc15e42b781be0ada154c2610f56037c560828f1dd909961a8803a803f142c43b8873065a15a4396401d8c4e15f4285826307320074309801f0cb109662b48540803f142c2be8627003d08e64fb845304721eac77d826104ca086c0ec862b04b109261db82a88323024400b8191049110362c187bc84bf08c4081c57d020509262c58103145a189c43b825f049212144a542bb800e334211ac007199108b622a832904c60e6426a822d046a0aec30a440b800a334a204c96d1ae9101e0028cd4880b13b43b3440380260ffc0c78401800a33321ffc00b07fb001465943fb8016349a15ac00b1965063e28b866508920ad41af8a9d031e09b417f43db9d5e026a1ebc371002d0ed600982bf07a608ae1158d9886930d241b58d9886930f4c15f822b89e2364a0cac349045606521a4c3b50457367c1578da280d701ac115812e857f0d2415f8da30f52367a1e8c16f03610d261ed82bf07660f446cd83af072a0d246d24119825e04621e8c3b307690ebe1ff8cc28693369c6cc8d9d0692061c14f8da0840308042da439596ae05bc2e682c905a2072c0d080d904d205021a4cda71b4a366468c822f1b3907ee5ab88a30f9a05bc0f781fb05390afe1a483fc832b0f6c0ca82bf1b450d261ca83db1b360ea46ca83af064602540ad8da71b3a36641e88785068e0d221e8c14d1b2d0ebe2c18e951b3d0c8e04a81ff0de20c8c2568a32872b36946d18395075e0ecc1ed8d9b1b3236546cb8da707a210c41e3822f030e3bd468c85fb1b410e561d983fb072a02641d783db03ae366c6ca8da71266330c4ac83d70d9e0ffe0008d1887f70fec6d143af876610041d783ff1b5e366c1ed8d991b4e08bc0c38d191b4229540fa80111ab90ffe2c083db07fe13921d7cda308020ecc1ed858109ca0a0c1d78dab002235821d7c3bd075d10066d183db0b023a641ffc28307fb330c0018d5c87f7082c6ce43eb88c222843ef43e18562294a1ebcda711fa1bd4546834310c206321d4c3e907510d762c581f506b90ebe1e683ae8623273c0b785e316ad0796287816f150628a40f242bf83d210a415f83e107ae0c441f2c4cd08b90dae0038cc285b70dac16d43db87a6364a15fc3bd057e10a4176849d11cd0f4e0028cc2830f0d1c0c343d184f636721dacda304f70ef421481e9060609ea105c20b08510ece6d18a2d1b3d0ec62c089c6875f245c0fc89bc842b0f9c10a436b8b16097c1b581c2840305c42758243082e023402741f78756005a0dfc07314c201e205bc1f70b0e13bc0b38635016e04bc1678ac7045608040df406b89de174c0358549023d085e7538216829b161c0a642b18686165a100c06b056104161f78104815302a41288200875313bc2c288ed03fe11942ed84a1147a181c27242b18ba60ac4304842f12d5082e1f283df07aa0ef4181820b02ad08562bf8215167d0e8e2c683e7042a38ea0cac58503290d261a48da1162634621c8c43b0775015e24e805680b3127402c438d87aa0b8a1c3c4ab0ca10b0627582c086bb14841ae8ea480f713642398e9300f50d4e1f380fe864f0c341a9832686470fbc03d42cd86460b321c1c3830ff10dfe1de8429030a0bb20d9c23f03650a56286815d065e0a54296420f86aa083a14ac29501250c9e19384df06010df657d87f90ae503a61f180e901a90dee234811a86ef163415143758832104c4de43618872020419242a781aa12b425182a6866b0c3c1764307866a2a7207fc0ff00f5089e27082910bca0b3c11384808523138418382910b390d5e23a847b07450d360d3838b00a50d0631c848283130edc0c4433b8cca0cd626f888685230a44319432389c60e9a0acc29d028a28a41648158827b04f41ef83d501620d4c17b831505d904f61ef83d5016204f426f861707be0f540588189064904f609e818906450cc60c481570dca0c92185c41100620c02181c57f0e3a11dc0f4420b861a0bb41bf86168047082c01189a2831f145c09e866506be)) (q (ReplayFast.packedGroup 6 0xa9c16a42ab865e072c21f838306fa027c168863106c10a9e212832e81ab0354176427f81be16040e089fd00e6073450641a5800e004465d409385de090c049827f0492069400682a3000e0f5c66b42a3800e32ca12ac28f017d069628682768127095423682970502095413f80930b0209241978425000e069214dc6390a7a17cc2b4861d02b9069666a8cd10c720f1c0088ad9197608c43e540939c1a0cbc0e5837d034a0b440498360852f001c66c4281800e336a13fc249043e09e60038cd683b316340ec889e84ef0ce4197842708b6132c26684f700d909260038cd2848710bc10a4237800e3352113c007199d087e3fc8339066e0dfa10acdb50417001c663402b8c5a0cfc1768af90b4611ac015407580ea0332102c3c504620b520a1c475085502360b888a50b9a068404686050285080e11f87c683bf08f40e940e5932203920e9c4310c720b5415886f48157008c6688005004636e400a84f10156008c0e98e008157008c0d68cd1002a02ac0eac0011a55074e3d48e04834f115c23c80a4815702ac0bbc4f10e3e2d5c0b785191506173416881a1034e05044e780df04d100560118cd1000a008c6dc84f11b96334400a8001000634ac6b686cf01be15440cb812702b605a40bb8a9903b604fc3228e01046208f40528e0911e20a4c796419781e2105a00ac023002a04862118db8802b0c4c0d683490046372c14b84f119a204840008d2b083e257411d8e05145a24c404c8e0903ae11a43eb8343002a265405c883e8243008c70040e781be03c203ac3c50101014e6b28d7102ea342a01ec1970ccd00e6218842a806b008c11983050072039c47c4033847e1072011c02307ce0854019835f110e0c1c17f84e105ca0e92019c02307ce10a46fd803d00460c4c01982a7004600cc09082148067008c1f3803308523782019c035020e014c189803d004608dc1f384290066032470a819503c2120409e403380460f9c03a835301aa28fc019413d800a336a029c215004608dc1f380df08be27f410f820305920acc01f803706b2014a09dc15f05e9048606f834e806b0c4c01e802307ce00d409082a6806b008c1f3803502760cca040c45f13fa087c14d8202806b008c1f384291b7e0854011803d07ce10a418984f1031a07541718357010204041a98425032a032401a8a3903b6378438a861a8277008c1f382150e3e138c151412b800a333a01ec21500460f9c2c48248804708dc011402b960614c2011c02300560b6c1138d7300460854015813d07460b6c113827904fe077c26f812b07720edc17482e305fe00fc01c8315027600f40e9412b804604ac0158215027a0e8c16d89bd122e0f7c17e845d099a0bc20efc023005604f42c682db044e16b40e9c00f1c4504f610283768243163410a89bd07860edc1b9402b887600aa021c121195d00ae0218023027a08e4015413d8086074c0ef8023044e04f20efcdbf042a0ef41c8842903be0e341ef82fb08220e2c17641d38046163410a81d50416107c13c83730656074c1554043804608542c684f106ee075420f83df06e60cac18a804305da0bdc1784207886e09040d74205842a13c40b7828116ae0c442e681c9034222fa0aac005199104f62c682ab04f101be0b4819b082d008e011806f044e35ca011c00f004502ae27883d0804701bc01182150156137c1e8820b1b7d02ae10a871f005501be21d806e8113001465d406f8046085428c871f08e5013643083870609008e0118d73001e0812011c47100de01340448023044e3782044c08900de0134055813d044e38747158e2d001e357c6c084851b0904f6037804d1bc20abc2248e1a809b01bc102804d0046089c23d4089840a003c6b2404d840a0134044822702790226102804d011204f60078d8c81130abc0aa8d70809b081402680ab032a003c204404d815601341138d7f0112389a055c21506be0c9c09e833b08860bc2044ce251b520d04714404d840a01340078d7e809b0abc6e6402b844e36fa011c215040e16244fb8453143a0f541ef8089062a1d240f483b905d21784171802b083e137c0118041015606ec2b7804d0725081603782051af6089c1578d78840b01bc102800319c5081610282af044d08160018cde83c718e44f8406f80de13c410a836714aa0fac4d3817b04863a82037c4f1041601bc6c6806f09e2082c0018cec82ab000c675406f80de13c41058de080df13c41058d73061613c41058215083e0754299820506e6138c0d8857502b605a454c815500de373470a81e305ea385a037c06f135a14aa102c4f1041609dc0018cc481cb081407280ac866314343b3430b84ee1624278821503aa3a5420f837309e2082c6d6427789e2024418582770662075c1058d7f1b06363c6c88d89052e08ec299863908d210dc1a18829031a265429c8861008e2a4a198c27709e21624241430b812213c410a835f0ece221c27183d507be0c2c266833084ef13c4105833d1c2a09dc0018ce6867b13c4105800319c909de278823b03c619140ad81b0832f056c0cb422784160ef4214829507aa0f7c17d8157067a089a095c327027a09dc09542cf82d606341ad826c833325a40b38199018d0aae0ec82ab04120b3c13542798b1a09e20ecc1c10e1e0764163826a890b10dc1f844839d2a35ba240c23f086e186a23fc01b02a1) (ReplayFast.packedGroup 6 0x332401280031ac9009621884f1083e037c0cb82b702b60d0c18d844f0dde24146e9401980b203a418980e5034e02ac26b83ab09e2077c20f8019000610f466b8077037209cc2bd81570056334a00cc0ab09ae0eac21881df047a13c420f83131ae633cc6ba82730af601dc0dc851d0bee055c37986bf067e18b418c831b0cce04dc1768af90b46009429c846b03a20a1400c41a799b6000c6bb40e589e2107c06f8197056e15440ad8365024e076c0ff86450462069c07240e980b201cc6eb8dc701d201cc6f78ccd04d209b60018d6884d301cc6f9823d1bd210c410e8d2700d637c4106c13304e220a202cc059041a08da12bcccb049300146d9420d80e60834124832703e2109c05d82d3055509261fd8db4846f34a40008cce845b332c0008d24841f1bdc685420d80e605640f88109858a0cbc08480ba83e334b40008cd283cb0c9c0c6899507ba0fb4173874d02ad061e69a800119b5056669380011999016602c815902c704ac6db415980e603a41af8327056e03c465d800f198d03c600280031ac503a62008db480b301cc02c8de71b9237646ff8ccf047a13c40018d6b01be15440cb84cf024d016603980591bde0d7c278830101de09b43a680f080b301cc0748115065e1fe419c8371199a10fc1aa820f05da000c02c842108be35a2074c07301d210fc22580f11bd503a60748dea81e30d7c19384f106020c3c0ab40e986be13c418080ef04da0c9206bc16f01ae2adc25d88bf09be07cc0b18b5680e703a412480e9012200dc02282b10b1a07d444f8ab7155601ca074c213008a00dc05481a48127037c038402182de008423b4037806e024400382a6806f061c01b8091062603a404982b107520922049c31301260692074c2a301220bbc18981e5034900de01b818680e305bc27989cf01e20e1408d84df06a100de15183130122011401b819500e2084c0b78b0514520562038c21309be05bc5ab87cd07a2076c0788189019201c424084291c2d00de109804506260bbc01b81a480432c1412b816f028a0b5c0d08021022d024e476809301d228f20f2c2e911d9061e0c382a28383002469a4187802601140488187044d062e0018d6a830f082c088c51b160a05bc0fd8a290222056613482c7059204bc1bc414d85ae07b411a40c58a3624ac062816f03162454540866106aa2cda087c4ef021e01e40db82b88123024411b411386862bbc10684f2818b24ac062816f03ea138448a88cd02c60702048c22d0122011416d822d0311024604882ba815302a40ac40918022084c0488045030e13bc0a68d670baa003469240a9911e05bc0f280a9119a088c089415983ea05bc3e688cd09be044c111815881230044177824303e20bbc0488242849709741254091808a0a5c28d82ef0566024413b42b38566069214bc045057a084c28d8297050210d4383887105450af61098d6f05670dac00382a304fe332a156c58101ad099e0058db8845b08b413382a28513010c67a4267834a01142ea821281eb115c15e40a7814e09d2070c7f9084e072c1c1836e8147038405180f509f227fa07fc51b171e164c46c84c3094603fa0f8c0450a3607c4151422d845a084a125c0df1322092c55f422d808a099c15d822d05120d240038ccf10de3362144c51904c62c14151422d8806082c11682bb052e14641e38007054632e46578b05015e08c4144842507b60e72144c32f19a508b6116836a84cf099c15d800719b6336421a823f0e0d099e1338186806f05bc14c867101be00dc1cb897684cf011428d8013000e082c66181a5054619c406f835506a2273a0eccb4d171e112c05841cd8b1a09fc0fa8521113e1c3c0ec81cd04d60b24156812f1241094e4c88ee904a60a2413384e112c5094e20783a6844b3a0c0d7408f88a2037c053840f059901ce513822500e60f640474235891625e20cec32908aa029a0bfc0df138a27f201fc0df007e08cc0ce817f04a60acc1524045808a08da049c3e908c9011611a804501260b940c482130b1a001c0d2821103ea227c66b83bd03d210a413d86030e390b96172821285d30edc14c839f02010b960d282e504fe0a8a172c04503110a86277858503fe0fa41504235857608d410942799a420b946e1423584f208d40d242e58862087211ac093008a062415181f508da0d1c11a827f06921f8c70a427f83ea037c4fe8225142108d61a3827f06921f8c14b4045846a01140d242b1801a00446854249801a004c69040458126011413c824904250a8e00682a284930d1c12481950752001c66c867719b60a9e66982af19ad09261a3800719ae0ef40f48a1d11da109466d8cd9026708f431c86f4813f00446b540458426011411a40958002348a022c2bb0492024c13c8095008a027c70a834705de0f1c3f181330692109400680071966069414cc2bd099a171415b409f808a005c14b8347078e1f8c099800d0692109400381a5081e32ca04ac2790126027c003834719b61e14008815b012a32ea13cc093044d01ae2bd809503fe0e040b4806a830f0aec04fc281000e333c0c38cd8812708dc049809f0313001c665409f8492084c04f804706720a62023c21f06721fe419781cb070606241768ed5008e26941bd409f846a09e412483390a1a0a9c43288770706027a153c2bb042609242868273000e336c66c823d078e)))) (q (q (q (ReplayFast.packedGroup 6 0x335a030c019002a0184033cdcd11363742030c015003213c4030841f00ce226c74a80031ae6142c06f82b700d2065c1a184250bfa056c54c8f3d026901a627880df0aa226440cb81690375019e00a801909e2107c0018d6f01be0adc2a8819706ca05a40dd8991014a383422088f1117a15f416985a280c313c41b680499bee226c6fd4019803200ce0398158803301cc666801500320164010c519020e05bc0fd8399045637a40108de71bde10cc28c8b05046201c40648deb03ee3ac2010cdeb07ae37ba00cc073199a016400a801900e636646eb8de9002a371c67c823b1a9200cc6f38433035e00846f5403399f208ec6a48deb065e10940d780219d5a1c041cd81f71bdd00660398ccd04da037c00c824f00420e040ff8a3b04f9008603980df033a0a64226860d0c0605fc03081511bdd006606f819d014a02b456088f1089a0a4c0398deb0a1614ac297814f07120da4119401580e600540118ccd00b201cc00a8023199a261400c8073002a008c66680210222008c0018d69075209ec6f74021804601cc0428ccc803301cc00a80231bae37cc6a48ccd1b8e261400c8d990042379c67c8437047a02bc0d780490d461a94379874f0f1e2ba2010c073008e008c6f540198046371c6668dd71be600646f38021084a00cc6f882a104d900ce04a826c8043008c129826c8033008c047826c802b005411680150042006401989330102061c053834909e2019c0008ccf04060d2c03480a280cf13c41a48d290406119c0338d3280670054019809383aa3342033c3231a1500ce00c8021002a00cc0c380670126029e03580d4812708fc21a851b04320c240ad83430a86119c0498001014733641918cba812734c41398d3280cf006400a83ae806700540108019030e0ebc019806680d700040534067999232e40338cb2806700cc0008d06806700046778033075602ec0f840158042006403580151bb6332c0498dd90146371466580750491028e4ac80051b66074c0018de30646359a049cddb1b2e10d4665835f00b637144ac80051b6606341e282d51bc6000c3788d66810302ac6fa4015804201ac00c801500b624cc1a4809900ea058c0408cb9000a3512040c129047e024c28786430146020444080af000a32ba051ccf51b7e06bc3a286a51b821d3c0f14093825208fc6dd8081131a1ba444080af19f9020611f8043035e042c75686c90369016e28d835f153a164c17382fe809f06bc7418ba8802b0084027801501d1013e00c81d700d60084049809912660d240278d471a9632e400280fd1a89013e1a4823f00b6013c094898d02c60a2405781af11721a9c05f80c30dba0b441498992809f13c402780fd0dba33dc35381ae809f372467d80af009222e40ad80bf082e0b44027405b847e37dc040834310c6260c37986a31cc2016c04d409386be04546cf8d4d010308fc21a8081012606bc657800519e9024e35186bf1b9a1acc6dd4081847e10d40c683c50cb61c0475681af19f901ae010801919b601ac012807589e20e52035cde51c1200646d380211baa00146e184f101fa37fc1988e0e80cf10d440481610d821afc0248e7b1cc20e6c02dc05b036500860398ccd130a01cc66680051b6a01cc6eb8d49003236640108de719f201cc6f98de91bde333421a823f035e000c3528d690e9e01ac0f18df0804301cc6eb8d491be637a400c8d991bde10d411f8cf91bd606bc28687f90d3e1a9413983430e4e1d3c14d8df080330064010822d19960924665809308f9008601080a30032019c0128081198e0ad466380ab19a6335c3a2800f19b232ec0f080748103019c0008081014f001469040818156019c012807902a6029c21880051b82000c6b18081040a2b02053c44f01e101e60028dba80cf02ac053843100ce335c66982870e8a143c659814319b1019e055843109e2000407984671a1634c469687450a1e054c0338d3303ce27040b6813f03de06dc03c83c514a6261c380832d0e9614a430e85f281e70a1c04980031add029e66d80a7000234d2053c093034d028e00c8073199a016466680011a4e0216049826c804300840428019014e058c05180d5856a331a051c1ab01460cbc058c0011a59028e058835b064e10fc051831d02ae0c3c1ee80d4816307641878768814f08dc27883270432096c1ad80b101e6029c21f831702ae0c8419a40b189e2096c1ad8327016209d421f8157061e0f740b540b1859e0f7405840e99bea045470040218042021400c80e9199e03a40028db681d3146c193835f153a0454355840503b20a2c270830f05fe03ec38e8e0c8043021400c8021050e37da042c0731bce00640398ccd130a01cc666802100b300146da40218a3605bc58282e106aa0d444e780df12460cbc010401980b203a400c8085045a02ac012802b086208f410e83fd04f1021600c80e900b2095c0128085021f33240028db0810b0214663800f027632ec0f0844f19b102160558431010a13b40028dc10006358c04ac23d041902160558431083e0014078844f056e37041a18132804b04f46e1401981d2016400c822d004a00ae04a8cc8804b02ac2788187047a077c218821d08ce02146998d0b03fe0fbc087401981d213c402c841f0032376c6f28ccb0862000c6b380df032e0adc227815b06860fcc6f1401981d2016405580191baa) (ReplayFast.packedGroup 6 0x414094806509be1384321802f04a2194c0428639139203e40838129139223a40578042805f05240a381c5038605cc0f6802e80cb005402686dd0d4e001465c8caf19b202bc0d78639046223a466b82551271017602d812a80a300e400a808f004a016c1a4893300ea370c6df8581198e03c408280771b7608c42878149028e070c0e28173043600ba01cc02500720ffc00a843b04ba092c06f8ac109c6029414782468073009400a80391b76143c1568dbe8073009400a808f00f600e4233820e807309740fa80d902ce05b406e4025804a372c704808f002a00e46ce824100ca34ac40486bb0d7e1c9c028806b1c0e041402e406b82c218e423185f50a7e37d430e856902ba3802032c0250072023c00a81211c12372c6ce824109e202dc0268e070c7201bc04c893310522a340ad856304d60b442e64039804a00e46958267004a00e46958015011e02c402ec0091ad900e600a802519a200e40028db88073334413f80031ad9009601c802500c2009401c803f80d60ad2012c039011e005401f8065021e0c4c4998349004a017c02e80c3011213b436e866f09fa028a044c3130692022405f4025804a025427681050dba358c33784fc812b090403b83f10113300c04a8d5080ef35146e08ba9044a33d2032c03f0072023c0328dc9022a3732032c08f00ca017c01280c509da01dc20f80890165031600780bf9b82364c21a80c280cb023c00a806509da01dc20f81051ad602261af82f080cb023c0128089011e01941e983f1010901964998435022a367a01fc03900ca00fa051c0f1198d01960078003198d01760078dc2807f023c00a8039007e0414032403f807e00e40518065011e005418980bf02020f1443080c514a6060437f8343000a1cd411982b719b201740a7830d0c7213d427d8ab8818b10c46e080cd05aa076c11882a4817f132c26180f4814700e4012403f811e00e4051803e8167003c6db402d864e0b9c3a6802c8147003c044cdb7022a36ea01fc039007e01960448d62807f023c01c8015007e0d7c0b14039811e028c032801508da02c401c8dd51a46374c6b2834b0796060201cc015016211b401c8d33001235d201cc015016213c401c83cb0166074c066823103b606f451c894f018d02ce0e080399a1635dc0b0803880cb028c047801500ca02cc6ea84f108da374c6e88581025a076c0fa80cd07963592059c08f002a02fc1898349126611b421e80b30187090452840bf86260d2400a846d017e35dc6ba824103a502fe27880150dba19bc0fa80d9025a056c2c084c71c2d01960518015011e09fc236806501760d0c21e83cb030202ca05dc4f1031a03bc47c40b38006336a032c4f1083e005413f846d1aee35d40e98065046235bc6b98581127204b44c581cf03b607cc09f80cd02d20f1420b818d02d606841b2830f05ce055c31685308147028c0478015016202cc69480091ad502ce00a808f021202c42338d6e816313c40fa819901b1028e0478015014611b40378dff1b9237f41a48933048218e41e78a5102b603646b5406f88da13c43b3888706be138c4ca812d082607d40e483f500de2b5c24e80cf0649028e04d827f0316333a04dc46d09e21d9c443835f09c62654096841303ea03bc1fa408f80e6028c6da83fb00e6026c6f38015011e028c0c88db48147026c00a808f00e635246f3858b1bd211b467c8deb014636642198def015b040c00b862704620eac0c98af70b65028e3e1809d9ad2000c666409b80e60564039808f002a100c6da8ea7199a026c0018def1ad2085c0a681f50faa05a408b860304de0d846f5409b865e37aa04ac43102be090427e83cf05be0874360863f0c7a0d143528e7b013602743cb80b3075a003c07b408f8486013e0398015011e05646f48df31bce10c40278dc70b7a37c431c807b0132025402f80db07ee044c0c04095815235a203dc16f01ae138c540404f8862352403d8d99048211b467c804f1be1023e0398015011e01cc00a80c502b1023e0ac8dc71bd235246f9846d1be233e403d8d99048210d4027407b999a09fc1364019802e37ba00ac073003200540118deb055e37ba03cc0791bf500762788d29030634b200cc01d014e005400c801d00d301a4058889b000234c2032c4f100ca06a44e04049803a006400a804900f6100c030407b9a52002c6db404989e2012428b86c500f313c470682c5067202ec0c6816b154e0492030cd2100830004663401d8032010400e8ccb002a146438f8248803b005400c804100c20c4c28c871f011e00741a48433012a103403c8005197233640f0800f19ae32ec2be80170c4e190c657847f015e01ec454407980f2097c6df401d8a321c7c1318095081a093400e8ac1087636fa04ac5190e3e01c2030c5190e3e063c0b1404180c2095c0308041021d023e04084031b7101060308041003200540c78349010208ec0b1843300e2103403c896d010b001466c40799a8a36fc00b841919e901c603c8cd280c3006400a80611bc2226c6ee4061802a00640338019002a13c41b6808100820ecc07e80488083018412b8061003200540388cc9198e057c0078cbb19a6037c227850b19b207843228cd70462005c05282eb008101c60308019002a01e428580f1000a36fc00b82eb077e0f0443282e3029e08ca030c01900c20054034ccd31136)) (q (ReplayFast.packedGroup 6 0x5641168015005e02ac00c801f063e00cc36086cd007a00aa019c4311caa39ec1f0831a803f007c0c3402f80520b6411b4029802a006600c8d2e804f14540b888a50b6a0be402a8148803f009c0348029005e24fc6f38d271bda37ac285834b02c2007c0a58973016a1aec196872704b22192017c0691bdd00a60348def0d8a13ac0214027804e019c6e3402782b2005427885191d9e3a740468e108033000466a401780e600e4008c0170022000c14f80188023000c0178010802f0044001802d002e000c00cc0230085005e0018011005a0112008c0110006008c6eb80730022000c01482c11bc100460018023002e0a7c0084017805200641898003002e295416081db0066065438a81b50d9a1b2472a8e450e9637442758e17086e009a014c0190626000c0118011006609ec7064019805200640018037058237ea01bc0030052006401180368033000c16e80030032011a01bc0371bcd00be039802d89d6269a014c017003237da00bc0030046004601b804280070044001801711361b3c00a8e10804300546fc401780221b3c00a8e0a8023004400b801102de000c5a58020802f0a7c03940118022000c0148deb00861f7c00b8dee805301cc275800300221d4403940178a22085c313856d0979004600880171c0200bc70240118022005e00b802d00523784017c4eb02fa000a016c0171bb900a600b80911bad005e001802d00520d24024804f005e371c6f78433002e0eac292839b065a1c043b28876809300b40178de68053000c0278049006613ac0bd85ed0fbe2954285858303fa022c3238028809f00bc6f54049805e010e00a8dec805315b406081bb005100be016802f012213ac00187df02f617b4021812f0ada06842378dd0808729540ed85110fbe13ac0bd80430b0607f4589808b0c8e0304750862b0686184c12783490eae027a021ca5503b613ac0bd85ed0a221f7c09780330ada0d242b083430eae089a017cdcd012200b4001817b0a22159c3238a5503b600cc1a4841b044d00b61898019008a01246f640278606136a00ec0811bb500460488de880070054008801d005a0a7c09880270006014a016c011005a05dc00e402d82de01ec054802d09be138458281451452094433081a3027e07ac0688116805b02a403d816f0f9a2d5c2f681f303360a7409f84e3048a070c1468140803b004414f8091005d004600e80110d9e0054701401d80221b3c27880151b9e384c6a7801d005a37e421880430692090436e86a7035e33fa021c6cf04fe35c4001c00319a900b604d806e803b004436780151b9e13c46ef801d1bf2335407e82bf000603946b8401d8d9e377c7098dcf09e20d7c4438995078a010c6d0802d0039010e32d84930e02076c7228813147100761af80bb06be0792008c0111bd200446e38011003a010a026cd87000633a2021cdf3005e379c21884eb14aa076c0218dd71bde0ec46f54043847a3afc36686c91caa39143a5831b0686136c6f540118576010c00e804d09de0afc2368011012237546e28a551626076c25a8d6480230134021801d08da13bc15f809114aa2c4c0ed8051013e00440278d6680a337946ff8d7707921f72026c2bb009a010c0488d951ba6375452a83c703b6124c6e281f500223592026c043003a02442758a5503b6013415f805108360622028cdd91bfe37f41e38492809f10c475f8f1b0d9a0bcc72c4007800e004466040438122010c52a804d83ea0692021c091006600e658981a480671f7c275817b01ce06c200ec019003a00be0278dec803b0064039401b802a01cc6f6401989d60d8c0bd8a8500760d3408d40158036008c2998073002a00e46da40158036008c2998073199a09b400d80230a6601cc00e80151d4e084439b82391b3235242c687d506ba148411884df038e00bc2128cf90b660eac00c8dea805f163401189170c22166c6f7401d8036007401185330065007600d80230a6601cc66680590a6601cc00d8023199a007400a80a904d9007600e802e807314cc00d802300e61002017c01b004b008c121401d8a66006c00a80230a6601cc66681cd04d9006e00e8121003a14cc00a808f0036024c38f807b0a3201d200ec533002a006c16d801d020e14cc017803e803b14cc00e8039005e023c18983490a66005403084f10fce119c10784f101b207d408e80b9037d006e02880a70a66023c00a801b00860144012840d1bee06b42308dba8037014409080650a660054012804300a2013402e84df003601ac0218349086614cc00a802500b603c421c406b9b6e003c6b5401b8b163bec3d5821b0036082447880d280cb0144038404d8a660054012804d00bb01440908533002a009415480510a6600540128043069201c40d6816304c2118402dc58b1a8a33d40568dbe80a314cc00a8025011e13c41ae804d8b163a546b7800319a5010e299808f004a063c20180610a66005404780250a2e162c74c401d805e00e4012808f002a061c00e8349013224cc6948db709e202dc6fe804d0c72010c6b580ed0196257a021c4f101b207d40b68165025a08d42718078803b023c012802f0086067c27881831ade002400e4043804a00bc01c808f002a03fc1ad804309e20182021c1831b7608640fa81bf145606dc093402f80a200e4047802500b60d24499809900ba10ec00a813d020e) (ReplayFast.packedGroup 5 0x10400385e9001209ec21482ed1daa1274209802307f20a540188233001501061de802311da10b410a401988520ef4176841303d2127400c8009800e17a401180090a26006a00cc0070bd20ef401181e907ca01b2009c3bd0026073c4de80070bd215fc011802508da1c7414a86330582006a009c3bd137a15fc2d088e3082a08842e185e4800f0064009800700460132009c01300320ef4476804100220a0c004827a8027004c6e180198026002c15783bd143a15fc01181e9074a0e442228019030a00c4208803b11da01141098e1e8033008c0f4844505ba0ef450e8391055e0bb402580bd082200ec47680451c3e0b741de82ed07220abc02581e9017a006401d4045802205a410b40198046006c0bd82128027011400980230031011614080231be5010e36e866f0bb10106020800305420042020c27f000100fe00a8dbc807b000c6d84039922200de01c8013006d00e62748401006f13a42758db509d6082a019c459000b0014017c015080d001621784e9000a0ec42054005800a335a016c02306ce021c0ee802d01de29da016c0df010e0d9c165402b856e0e2c11940298046020200ec0230039007e0018db8802f005c000401180220002001c0030001002e0058001007e3482005c0010016010200cc2af1bd5002610f8008801b1614011810d008500262bf83bd03d2139416183370522015c2144001801200bc00040098046006c00c8211003200242c6801f0b1a29bc6fb4009801a0064016831309d60f340228008801b0064023858d14de007c27583cd009e00262c68a6f1c190006000802900321b5468581f500fa025c11a8d30800300a4000801909d600ca000c001001200346f84009800200a400c802b007223542758009007a07d404b811d025e08a42a8806301c60f1455a83a105da0cb40068df3130e379a015c0190052000401b88d509d600ac01e81f5012e047408f812f045206fa01ecd691aee08bc6b54037806e000402f83f701b600a4275801900720d2449980990196254407582c7059207cc0244039806e0004015c029003200f40158e0c806f00a427587510031000601484eb00320004019ce0507623802000c019005200e4275800900a200dc16c84eb00a61bdc0fa809701b2059c0ad812f044606f411881390d8200040198cda80a737dc1d88dfa80a3162c74a835d1add013e01183bb03d210a422383f909a60dd44b8404580460112024c1790231011e1088018808b07a40fc8428807b160400f403988da0b6c100402b89d600641d8802a806f37341d88dd0805f11b400cc2a3003100ae07084eb0ff2072c2b6854d0b99007e27586688033))) (q (q (ReplayFast.packedGroup 3 0x84a00bc1310023004400c842f0022006400a800b02ea101a008c00102aa00f2001c0010802000c6da400d800600060088001001a163400d800d000a36fa006c025002e0034012401b804629bc00d40198032000c0118027003500661058db5001605d401f401385b200a2008c0011c19003600680108013008c01a80ef06020c141c78264800f008401c8dfa800300040048429000e17a42bf801307c60f640f486e501061174015800a8027008c0098019085a17c200cc023142636d2009c013077a008c00b801111da0272000c429077a008c0f482ed093a0104000801907763b54018803b02f6006a020c3bd03d2) (ReplayFast.packedGroup 2 0x1a9c10340058002005c00c800305b200dc0058367000e002415f8039126602640ee83c50066001409e80130e2a075c249810b1319001e00080110032000c005801b0066001400a8e0d022a00740078d731c2200dc05089c70a120d9c091802d0b1e0cfc31483b5000e14bc0a58042803700346df4019801a)) (q (ReplayFast.packedGroup 1 0xfc000807f1b75000600680150002101c6de40018002004400380190006002c006803705b200e41b3800902520afc002801f19ea35146db8dc30dba) (ReplayFast.packedGroup 0 0x50016000400c8003000e1bec21d4007805e00160068dbf001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28858 : (runProg 6 (evenMask 217) (s28858,get4 s28858 0) p28858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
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
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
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
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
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
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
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
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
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
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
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
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h52 h66 h98 h116
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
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
  have u54 := (R u52 (R u50 (R u49 Z2523 49) 50) 52)
  have u58 := (R u52 (R u50 (R u49 Z2524 49) 50) 52)
  have u18 := (R u52 (R u50 (R u49 Z2526 49) 50) 52)
  have good : Claims4 f s28858 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4916,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1407,Z5541,Z1407,Z1407⟩,⟨(R u48 Z2247 48),(R (R (R Z6392 u18 18) u58 58) u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3140,(R (R (R Z7547 u18 18) u54 54) u82 82),Z3140,Z3140⟩⟩,⟨⟨Z588,Z5083,Z588,Z588⟩,⟨(R u32 Z1534 32),Z5740,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2388 112),Z6622,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3339⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5220,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5870,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u52 Z2645 52),(R (R Z7011 u54 54) u70 70),(R u52 Z2645 52),(R u52 Z2645 52)⟩,Z3701⟩,⟨⟨Z1197,Z5359,Z1197,Z1197⟩,⟨(R u112 Z2061 112),Z6168,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2928 113),Z7345,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4752⟩⟩,⟨⟨⟨Z262,Z4948,Z262,Z262⟩,⟨(R u96 Z1446 96),Z5577,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2286 112),Z6434,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R Z3180 u54 54) u58 58),Z7614,(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨Z654,Z5116,Z654,Z654⟩,⟨(R u32 Z1578 32),Z5768,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2430 112),(R Z6692 u58 58),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3445⟩,⟨⟨(R u52 Z999 52),Z5253,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1911,(R Z5978 u68 68),Z1911,Z1911⟩,⟨Z2774,(R (R Z7082 u18 18) u82 82),Z2774,Z2774⟩,Z3762⟩,⟨⟨(R u96 Z1238 96),Z5380,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2121,Z6246,Z2121,Z2121⟩,⟨(R Z2996 u114 114),(R (R Z7407 u18 18) u82 82),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4774⟩⟩,⟨⟨⟨Z354,Z5008,Z354,Z354⟩,⟨Z1486,Z5681,Z1486,Z1486⟩,⟨Z2331,Z6480,Z2331,Z2331⟩,Z3234⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z5147,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R u32 Z1629 32),Z5815,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2472 112),(R Z6778 u68 68),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3524⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5277,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R Z1974 u70 70),(R Z6038 u70 70),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7181 u74 74),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3861⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5407,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u98 Z2179 98),(R (R Z6294 u18 18) u82 82),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3034,(R (R Z7499 u18 18) u82 82),Z3034,Z3034⟩,Z4814⟩⟩,⟨⟨⟨(R u3 Z517 3),Z5061,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨Z1511,Z5706,Z1511,Z1511⟩,⟨Z2347,Z6574,Z2347,Z2347⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z762,Z5182,Z762,Z762⟩,⟨(R u96 Z1657 96),Z5841,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2512 113),(R Z6814 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3617⟩,⟨⟨Z1164,Z5329,Z1164,Z1164⟩,⟨Z2018,Z6118,Z2018,Z2018⟩,⟨Z2836,Z7300,Z2836,Z2836⟩,Z3880⟩,⟨⟨Z1375,Z5487,Z1375,Z1375⟩,⟨Z2227,(R Z6340 u58 58),Z2227,Z2227⟩,⟨(R Z3099 u116 116),(R (R (R Z7519 u18 18) u58 58) u82 82),(R Z3099 u116 116),(R Z3099 u116 116)⟩,Z4876⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z4926,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1411,Z5550,Z1411,Z1411⟩,⟨(R u48 Z2255 48),(R (R Z6400 u18 18) u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3146,(R (R Z7551 u18 18) u82 82),Z3146,Z3146⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z5096,(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨(R u96 Z1548 96),Z5744,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2402 48),(R Z6636 u54 54),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3395⟩,⟨⟨Z941,Z5228,Z941,Z941⟩,⟨(R u52 Z1828 52),(R Z5887 u74 74),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u113 Z2708 113),(R Z7044 u74 74),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3707⟩,⟨⟨Z1201,Z5366,Z1201,Z1201⟩,⟨(R u112 Z2070 112),(R Z6184 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2936 113),(R Z7374 u58 58),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4760⟩⟩,⟨⟨⟨Z308,Z4971,Z308,Z308⟩,⟨(R u96 Z1456 96),Z5581,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2305,Z6442,Z2305,Z2305⟩,⟨Z3192,(R Z7686 u58 58),Z3192,Z3192⟩⟩,⟨⟨(R Z668 u69 69),Z5133,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1582 32),Z5775,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2434 112),(R Z6704 u58 58),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3452⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u116 116),Z5257,(R (R (R Z1038 u68 68) u82 82) u116 116),(R (R (R Z1038 u68 68) u82 82) u116 116)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z5998 u68 68),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R Z2781 u114 114),(R (R Z7087 u18 18) u82 82),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3822⟩,⟨⟨(R u96 Z1245 96),Z5392,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2135 u73 73) u97 97),Z6260,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3005,(R Z7431 u58 58),Z3005,Z3005⟩,Z4779⟩⟩,⟨⟨⟨Z378,Z5030,Z378,Z378⟩,⟨Z1499,Z5692,Z1499,Z1499⟩,⟨Z2335,Z6498,Z2335,Z2335⟩,Z3249⟩,⟨⟨Z724,Z5153,Z724,Z724⟩,⟨(R u96 Z1645 96),Z5825,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2476 112),(R (R (R Z6794 u18 18) u68 68) u82 82),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3557⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5287,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1990,(R Z6066 u70 70),Z1990,Z1990⟩,⟨Z2821,(R (R (R Z7206 u18 18) u74 74) u82 82),Z2821,Z2821⟩,Z3868⟩,⟨⟨(R Z1330 u58 58),Z5411,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2204,Z6302,Z2204,Z2204⟩,⟨Z3042,(R (R Z7504 u18 18) u82 82),Z3042,Z3042⟩,Z4821⟩⟩,⟨⟨⟨(R u3 Z529 3),Z5065,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨Z1515,Z5720,Z1515,Z1515⟩,⟨(R u48 Z2359 48),Z6586,(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z768,Z5186,Z768,Z768⟩,⟨(R u98 (R u66 Z1753 66) 98),Z5853,(R u98 (R u66 Z1753 66) 98),(R u98 (R u66 Z1753 66) 98)⟩,⟨(R u113 Z2613 113),(R Z6855 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3644⟩,⟨⟨Z1180,Z5334,Z1180,Z1180⟩,⟨Z2024,Z6128,Z2024,Z2024⟩,⟨Z2840,(R (R Z7311 u18 18) u82 82),Z2840,Z2840⟩,Z3886⟩,⟨⟨Z1385,Z5522,Z1385,Z1385⟩,⟨Z2231,(R (R Z6352 u18 18) u82 82),Z2231,Z2231⟩,⟨Z3105,(R (R Z7532 u18 18) u82 82),Z3105,Z3105⟩,Z4883⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z4931,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u32 Z1424 32),Z5562,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2269 112),Z6414,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3152,(R (R (R Z7561 u18 18) u58 58) u82 82),Z3152,Z3152⟩⟩,⟨⟨Z618,Z5103,Z618,Z618⟩,⟨(R u96 Z1558 96),Z5748,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2406 48),Z6648,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3432⟩,⟨⟨Z969,Z5234,Z969,Z969⟩,⟨(R (R Z1869 u68 68) u116 116),(R (R Z5954 u68 68) u70 70),(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨(R u113 Z2718 113),Z7059,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3715⟩,⟨⟨(R u32 Z1215 32),Z5370,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2076 112),(R (R Z6216 u54 54) u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2978,(R Z7396 u58 58),Z2978,Z2978⟩,Z4764⟩⟩,⟨⟨⟨Z320,Z4995,Z320,Z320⟩,⟨Z1466,Z5604,Z1466,Z1466⟩,⟨Z2312,Z6450,Z2312,Z2312⟩,Z3207⟩,⟨⟨Z677,Z5139,Z677,Z677⟩,⟨(R u96 Z1602 96),Z5779,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2456 48),(R Z6732 u68 68),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3465⟩,⟨⟨Z1042,Z5261,Z1042,Z1042⟩,⟨(R Z1948 u54 54),(R (R Z6018 u58 58) u68 68),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2786 u114 114),(R (R (R Z7092 u18 18) u58 58) u82 82),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3829⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5396,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2157 u34 34) u58 58),Z6268,(R (R Z2157 u34 34) u58 58),(R (R Z2157 u34 34) u58 58)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7489 u18 18) u82 82),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4789⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5043,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1503,Z5697,Z1503,Z1503⟩,⟨Z2339,(R Z6516 u54 54),Z2339,Z2339⟩,Z3258⟩,⟨⟨Z738,Z5168,Z738,Z738⟩,⟨(R u96 Z1649 96),Z5829,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2480 112),(R (R (R Z6799 u18 18) u68 68) u82 82),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3564⟩,⟨⟨Z1125,Z5298,Z1125,Z1125⟩,⟨Z2002,(R (R Z6092 u58 58) u70 70),Z2002,Z2002⟩,⟨Z2828,(R (R (R Z7213 u18 18) u74 74) u82 82),Z2828,Z2828⟩,Z3872⟩,⟨⟨(R (R Z1354 u74 74) u82 82),Z5415,(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨Z2210,Z6314,Z2210,Z2210⟩,⟨Z3046,(R (R (R Z7509 u18 18) u58 58) u82 82),Z3046,Z3046⟩,Z4842⟩⟩,⟨⟨⟨Z557,Z5069,Z557,Z557⟩,⟨Z1519,Z5728,Z1519,Z1519⟩,⟨(R u48 Z2364 48),Z6598,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3322⟩,⟨⟨Z774,Z5194,Z774,Z774⟩,⟨Z1770,Z5857,Z1770,Z1770⟩,⟨(R u113 Z2617 113),(R (R (R Z6912 u54 54) u70 70) u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3665⟩,⟨⟨Z1187,Z5338,Z1187,Z1187⟩,⟨Z2030,Z6142,Z2030,Z2030⟩,⟨(R Z2887 u116 116),(R (R Z7316 u18 18) u82 82),(R Z2887 u116 116),(R Z2887 u116 116)⟩,Z4737⟩,⟨⟨Z1395,Z5528,Z1395,Z1395⟩,⟨Z2236,(R (R Z6360 u18 18) u82 82),Z2236,Z2236⟩,⟨Z3121,(R (R Z7537 u18 18) u82 82),Z3121,Z3121⟩,Z4892⟩⟩⟩,⟨⟨⟨⟨Z159,Z4936,Z159,Z159⟩,⟨(R u32 Z1432 32),Z5566,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2279 112),Z6422,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3156,Z7571,Z3156,Z3156⟩⟩,⟨⟨Z634,Z5109,Z634,Z634⟩,⟨(R u32 Z1573 32),Z5764,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2410 48),(R Z6684 u54 54),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3437⟩,⟨⟨(R Z984 u81 81),Z5248,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z5964 u68 68) u74 74),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2725 113),(R (R Z7068 u18 18) u82 82),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3758⟩,⟨⟨(R u96 Z1229 96),Z5376,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6238 u18 18) u82 82),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2988,(R (R Z7402 u18 18) u82 82),Z2988,Z2988⟩,Z4769⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5000,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1482,Z5660,Z1482,Z1482⟩,⟨Z2326,Z6468,Z2326,Z2326⟩,Z3222⟩,⟨⟨Z681,Z5143,Z681,Z681⟩,⟨(R u96 Z1606 96),Z5785,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2465 48),(R (R (R (R Z6750 u18 18) u68 68) u74 74) u82 82),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3517⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5265,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u98 Z1956 98),(R Z6026 u68 68),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2797,(R Z7175 u74 74),Z2797,Z2797⟩,Z3856⟩,⟨⟨Z1284,Z5403,Z1284,Z1284⟩,⟨(R u98 Z2167 98),(R Z6284 u58 58),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3030,(R (R Z7494 u18 18) u82 82),Z3030,Z3030⟩,Z4797⟩⟩,⟨⟨⟨Z475,Z5053,Z475,Z475⟩,⟨Z1507,Z5701,Z1507,Z1507⟩,⟨Z2343,Z6528,Z2343,Z2343⟩,Z3262⟩,⟨⟨Z747,Z5173,Z747,Z747⟩,⟨(R u96 Z1653 96),Z5833,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2484 112),(R (R (R Z6804 u18 18) u68 68) u82 82),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3613⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z5303,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z2010,Z6110,Z2010,Z2010⟩,⟨Z2832,(R Z7265 u74 74),Z2832,Z2832⟩,Z3876⟩,⟨⟨(R (R Z1359 u74 74) u82 82),Z5452,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2219,(R Z6330 u54 54),Z2219,Z2219⟩,⟨Z3050,(R (R Z7514 u18 18) u82 82),Z3050,Z3050⟩,Z4855⟩⟩,⟨⟨⟨(R (R Z562 u67 67) u73 73),Z5078,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1523 32),Z5733,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2378 112),(R Z6612 u54 54),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3331⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5203,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1797,Z5864,Z1797,Z1797⟩,⟨(R u52 (R u50 Z2641 50) 52),(R (R (R Z6950 u18 18) u70 70) u82 82),(R u52 (R u50 Z2641 50) 52),(R u52 (R u50 Z2641 50) 52)⟩,Z3672⟩,⟨⟨Z1192,Z5353,Z1192,Z1192⟩,⟨(R u48 Z2045 48),Z6154,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2892 u116 116),(R Z7327 u54 54),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z4744⟩,⟨⟨Z1402,Z5537,Z1402,Z1402⟩,⟨Z2240,(R (R Z6376 u18 18) u82 82),Z2240,Z2240⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7542 u18 18) u82 82),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z4917,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1408,Z5543,Z1408,Z1408⟩,⟨(R u48 Z2249 48),(R (R Z6395 u18 18) u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3141,(R (R Z7548 u18 18) u82 82),Z3141,Z3141⟩⟩,⟨⟨Z590,Z5086,Z590,Z590⟩,⟨(R u32 Z1535 32),Z5741,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2389 112),Z6624,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3392⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5223,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5871,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u52 Z2646 52),(R (R Z7019 u58 58) u70 70),(R u52 Z2646 52),(R u52 Z2646 52)⟩,Z3703⟩,⟨⟨Z1198,Z5360,Z1198,Z1198⟩,⟨(R u112 Z2064 112),(R (R (R Z6178 u18 18) u74 74) u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2930 113),(R Z7350 u58 58),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4754⟩⟩,⟨⟨⟨Z263,Z4960,Z263,Z263⟩,⟨(R u96 Z1450 96),Z5578,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2287 112),Z6436,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3182 u54 54),(R (R Z7624 u54 54) u58 58),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z660,Z5122,Z660,Z660⟩,⟨(R u32 Z1579 32),Z5770,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2431 112),Z6694,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3446⟩,⟨⟨(R Z1010 u18 18),Z5254,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R Z1918 u97 97),(R Z5980 u68 68),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2775,(R (R Z7083 u18 18) u82 82),Z2775,Z2775⟩,Z3763⟩,⟨⟨(R u96 Z1241 96),Z5381,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6248,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R Z2997 u114 114),(R (R (R Z7408 u18 18) u58 58) u82 82),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4775⟩⟩,⟨⟨⟨Z360,Z5015,Z360,Z360⟩,⟨Z1489,Z5683,Z1489,Z1489⟩,⟨Z2332,(R Z6484 u58 58),Z2332,Z2332⟩,Z3235⟩,⟨⟨(R Z720 u74 74),Z5149,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1642 32),Z5817,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2473 112),(R (R (R Z6779 u18 18) u68 68) u82 82),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3525⟩,⟨⟨(R Z1090 u81 81),Z5280,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1977,(R Z6050 u70 70),Z1977,Z1977⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7184 u74 74),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3863⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5408,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R Z2185 u74 74),(R (R Z6296 u18 18) u82 82),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3035,(R (R Z7500 u18 18) u82 82),Z3035,Z3035⟩,Z4817⟩⟩,⟨⟨⟨Z518,Z5062,Z518,Z518⟩,⟨Z1512,Z5712,Z1512,Z1512⟩,⟨(R u48 Z2349 48),Z6576,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z763,Z5183,Z763,Z763⟩,⟨(R u96 Z1658 96),Z5842,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2515 113),(R (R Z6815 u58 58) u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3618⟩,⟨⟨Z1167,Z5330,Z1167,Z1167⟩,⟨Z2019,Z6120,Z2019,Z2019⟩,⟨Z2837,(R (R Z7307 u18 18) u82 82),Z2837,Z2837⟩,Z3881⟩,⟨⟨Z1376,Z5488,Z1376,Z1376⟩,⟨Z2228,Z6344,Z2228,Z2228⟩,⟨Z3101,(R (R Z7520 u18 18) u82 82),Z3101,Z3101⟩,Z4877⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4927,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1412,Z5559,Z1412,Z1412⟩,⟨(R u48 Z2259 48),Z6402,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3147,(R (R (R Z7557 u18 18) u54 54) u82 82),Z3147,Z3147⟩⟩,⟨⟨(R Z614 u74 74),Z5097,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1549 96),Z5745,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2403 48),Z6640,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3397⟩,⟨⟨(R u3 Z944 3),Z5229,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R Z1840 u34 34),(R (R Z5899 u18 18) u82 82),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u113 Z2712 113),(R (R Z7054 u18 18) u82 82),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3708⟩,⟨⟨(R u32 Z1203 32),Z5367,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2071 112),(R Z6190 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2937 113),Z7379,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4761⟩⟩,⟨⟨⟨Z309,Z4973,Z309,Z309⟩,⟨(R u96 Z1457 96),Z5585,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2308,Z6444,Z2308,Z2308⟩,⟨Z3193,(R Z7727 u58 58),Z3193,Z3193⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5135,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1599 96),Z5776,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2435 112),(R Z6708 u58 58),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3456⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u116 116),Z5258,(R (R (R Z1039 u68 68) u82 82) u116 116),(R (R (R Z1039 u68 68) u82 82) u116 116)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6002 u68 68),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R Z2782 u114 114),(R (R Z7088 u18 18) u82 82),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3823⟩,⟨⟨(R u96 Z1247 96),Z5393,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2136,Z6262,Z2136,Z2136⟩,⟨Z3006,Z7454,Z3006,Z3006⟩,Z4780⟩⟩,⟨⟨⟨Z379,Z5032,Z379,Z379⟩,⟨Z1500,Z5694,Z1500,Z1500⟩,⟨Z2336,Z6500,Z2336,Z2336⟩,Z3250⟩,⟨⟨Z735,Z5155,Z735,Z735⟩,⟨(R u96 Z1646 96),Z5826,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2477 112),(R (R (R Z6795 u18 18) u68 68) u82 82),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3559⟩,⟨⟨Z1095,Z5291,Z1095,Z1095⟩,⟨Z1993,(R Z6076 u70 70),Z1993,Z1993⟩,⟨Z2822,(R (R (R Z7207 u18 18) u74 74) u82 82),Z2822,Z2822⟩,Z3869⟩,⟨⟨(R (R Z1333 u18 18) u58 58),Z5412,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨Z2205,Z6304,Z2205,Z2205⟩,⟨Z3043,(R (R Z7505 u18 18) u82 82),Z3043,Z3043⟩,Z4822⟩⟩,⟨⟨⟨Z531,Z5066,Z531,Z531⟩,⟨Z1516,Z5721,Z1516,Z1516⟩,⟨(R u48 Z2360 48),Z6588,(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z771,Z5189,Z771,Z771⟩,⟨(R u98 (R u66 Z1756 66) 98),Z5854,(R u98 (R u66 Z1756 66) 98),(R u98 (R u66 Z1756 66) 98)⟩,⟨(R u113 Z2614 113),(R (R Z6874 u54 54) u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3654⟩,⟨⟨Z1181,Z5335,Z1181,Z1181⟩,⟨Z2025,Z6134,Z2025,Z2025⟩,⟨(R Z2864 u54 54),(R (R Z7312 u18 18) u82 82),(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z4733⟩,⟨⟨Z1388,Z5524,Z1388,Z1388⟩,⟨Z2232,(R (R Z6354 u18 18) u82 82),Z2232,Z2232⟩,⟨Z3108,(R (R (R Z7534 u18 18) u54 54) u82 82),Z3108,Z3108⟩,Z4885⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4932,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u32 Z1425 32),Z5563,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2273 112),Z6416,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3153,(R (R Z7563 u18 18) u82 82),Z3153,Z3153⟩⟩,⟨⟨Z621,Z5104,Z621,Z621⟩,⟨(R u96 Z1559 96),Z5749,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2407 48),Z6652,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3433⟩,⟨⟨Z971,Z5236,Z971,Z971⟩,⟨Z1871,(R (R Z5956 u68 68) u70 70),Z1871,Z1871⟩,⟨(R u113 Z2719 113),Z7060,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3716⟩,⟨⟨(R u32 Z1218 32),Z5371,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2079,(R (R Z6224 u58 58) u74 74),Z2079,Z2079⟩,⟨Z2979,(R (R Z7398 u18 18) u82 82),Z2979,Z2979⟩,Z4766⟩⟩,⟨⟨⟨Z335,Z4996,Z335,Z335⟩,⟨Z1473,Z5657,Z1473,Z1473⟩,⟨Z2313,Z6452,Z2313,Z2313⟩,Z3208⟩,⟨⟨Z678,Z5140,Z678,Z678⟩,⟨(R u96 Z1603 96),Z5780,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2457 48),(R (R (R Z6734 u18 18) u68 68) u82 82),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3467⟩,⟨⟨Z1044,Z5262,Z1044,Z1044⟩,⟨(R u98 Z1951 98),(R (R Z6020 u58 58) u68 68),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2787,(R (R Z7093 u18 18) u82 82),Z2787,Z2787⟩,Z3830⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5397,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2159 u58 58),(R Z6274 u54 54),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7490 u18 18) u82 82),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4791⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z5045,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨Z1504,Z5698,Z1504,Z1504⟩,⟨Z2340,Z6520,Z2340,Z2340⟩,Z3259⟩,⟨⟨Z739,Z5170,Z739,Z739⟩,⟨(R u96 Z1650 96),Z5830,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2481 112),(R (R (R (R Z6801 u18 18) u54 54) u68 68) u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3569⟩,⟨⟨Z1130,Z5299,Z1130,Z1130⟩,⟨Z2004,(R Z6098 u70 70),Z2004,Z2004⟩,⟨Z2829,(R Z7220 u74 74),Z2829,Z2829⟩,Z3873⟩,⟨⟨(R Z1356 u74 74),Z5416,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2212,Z6316,Z2212,Z2212⟩,⟨Z3047,(R (R Z7510 u18 18) u82 82),Z3047,Z3047⟩,Z4847⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),Z5070,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1520 32),Z5729,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2375 112),Z6600,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3324⟩,⟨⟨Z775,Z5196,Z775,Z775⟩,⟨(R u3 Z1783 3),Z5861,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R Z2626 u116 116),(R (R (R Z6918 u18 18) u70 70) u82 82),(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z3666⟩,⟨⟨Z1188,Z5339,Z1188,Z1188⟩,⟨(R u48 Z2032 48),Z6144,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2888 u116 116),(R (R (R Z7317 u18 18) u58 58) u82 82),(R Z2888 u116 116),(R Z2888 u116 116)⟩,Z4739⟩,⟨⟨Z1397,Z5529,Z1397,Z1397⟩,⟨Z2237,(R (R Z6366 u18 18) u82 82),Z2237,Z2237⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7538 u18 18) u82 82),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,Z4900⟩⟩⟩,⟨⟨⟨⟨Z160,Z4940,Z160,Z160⟩,⟨(R u96 Z1440 96),Z5573,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2280 112),Z6424,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3157,(R Z7583 u54 54),Z3157,Z3157⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5111,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1574 32),Z5765,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2411 48),(R Z6685 u54 54),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3439⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5250,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z5966 u68 68),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2726 113),Z7073,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3759⟩,⟨⟨(R u96 Z1232 96),Z5377,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6240 u18 18) u82 82),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2991,(R (R Z7403 u18 18) u82 82),Z2991,Z2991⟩,Z4770⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5001,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1483,Z5661,Z1483,Z1483⟩,⟨Z2327,(R Z6474 u54 54),Z2327,Z2327⟩,Z3224⟩,⟨⟨Z694,Z5144,Z694,Z694⟩,⟨(R u96 Z1607 96),Z5786,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2466 48),(R (R (R Z6765 u18 18) u68 68) u82 82),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3519⟩,⟨⟨Z1070,Z5266,Z1070,Z1070⟩,⟨Z1958,(R Z6030 u70 70),Z1958,Z1958⟩,⟨Z2807,(R Z7176 u74 74),Z2807,Z2807⟩,Z3858⟩,⟨⟨Z1293,Z5404,Z1293,Z1293⟩,⟨Z2168,Z6288,Z2168,Z2168⟩,⟨Z3031,(R (R (R Z7496 u18 18) u54 54) u82 82),Z3031,Z3031⟩,Z4799⟩⟩,⟨⟨⟨Z478,Z5058,Z478,Z478⟩,⟨Z1508,Z5702,Z1508,Z1508⟩,⟨Z2344,Z6532,Z2344,Z2344⟩,Z3264⟩,⟨⟨Z748,Z5178,Z748,Z748⟩,⟨(R u96 Z1654 96),Z5836,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2485 112),(R (R (R Z6805 u18 18) u68 68) u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3614⟩,⟨⟨Z1148,Z5304,Z1148,Z1148⟩,⟨Z2014,Z6112,Z2014,Z2014⟩,⟨Z2833,(R Z7274 u74 74),Z2833,Z2833⟩,Z3877⟩,⟨⟨Z1360,Z5459,Z1360,Z1360⟩,⟨Z2223,(R Z6332 u54 54),Z2223,Z2223⟩,⟨Z3051,(R (R Z7515 u18 18) u82 82),Z3051,Z3051⟩,Z4861⟩⟩,⟨⟨⟨(R (R Z564 u67 67) u73 73),Z5080,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1531 32),Z5734,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2385 112),Z6614,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3333⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5208,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1799,Z5866,Z1799,Z1799⟩,⟨(R u52 (R u50 Z2642 50) 52),(R (R (R Z6951 u18 18) u70 70) u82 82),(R u52 (R u50 Z2642 50) 52),(R u52 (R u50 Z2642 50) 52)⟩,Z3680⟩,⟨⟨Z1193,Z5355,Z1193,Z1193⟩,⟨(R u48 Z2048 48),Z6156,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2921 113),(R Z7329 u58 58),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4745⟩,⟨⟨Z1403,Z5538,Z1403,Z1403⟩,⟨Z2241,(R (R (R Z6384 u18 18) u54 54) u82 82),Z2241,Z2241⟩,⟨Z3133,(R (R (R Z7543 u18 18) u58 58) u82 82),Z3133,Z3133⟩,Z4910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z4921,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1409,Z5547,Z1409,Z1409⟩,⟨(R u48 Z2253 48),(R (R Z6396 u18 18) u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3144,(R (R (R Z7549 u18 18) u58 58) u82 82),Z3144,Z3144⟩⟩,⟨⟨Z591,Z5087,Z591,Z591⟩,⟨(R u96 Z1546 96),Z5742,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2390 112),Z6628,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3393⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5224,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5872,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u52 Z2647 52),(R (R Z7030 u54 54) u70 70),(R u52 Z2647 52),(R u52 Z2647 52)⟩,Z3704⟩,⟨⟨Z1199,Z5363,Z1199,Z1199⟩,⟨(R u112 Z2065 112),(R (R (R Z6180 u18 18) u74 74) u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2933 113),Z7352,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4757⟩⟩,⟨⟨⟨Z267,Z4967,Z267,Z267⟩,⟨(R u96 Z1451 96),Z5579,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2295,(R Z6438 u58 58),Z2295,Z2295⟩,⟨(R (R Z3184 u54 54) u58 58),(R Z7664 u58 58),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5127,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1580 32),Z5772,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2432 112),Z6696,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3447⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z5255,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z5982 u68 68),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2776,(R (R Z7084 u18 18) u82 82),Z2776,Z2776⟩,Z3764⟩,⟨⟨(R u96 Z1242 96),Z5389,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2133 u73 73) u97 97),Z6252,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R Z2998 u114 114),(R (R Z7409 u18 18) u82 82),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4777⟩⟩,⟨⟨⟨Z366,Z5017,Z366,Z366⟩,⟨Z1497,Z5684,Z1497,Z1497⟩,⟨Z2333,Z6488,Z2333,Z2333⟩,Z3236⟩,⟨⟨(R Z721 u70 70),Z5150,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1643 96),Z5823,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2474 112),(R (R Z6790 u58 58) u68 68),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3531⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5285,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1980,(R Z6052 u70 70),Z1980,Z1980⟩,⟨Z2818,(R (R (R Z7202 u18 18) u74 74) u82 82),Z2818,Z2818⟩,Z3864⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5409,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2189,Z6298,Z2189,Z2189⟩,⟨Z3037,(R (R Z7501 u18 18) u82 82),Z3037,Z3037⟩,Z4819⟩⟩,⟨⟨⟨Z519,Z5063,Z519,Z519⟩,⟨Z1513,Z5713,Z1513,Z1513⟩,⟨(R u48 Z2351 48),(R Z6582 u54 54),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z764,Z5184,Z764,Z764⟩,⟨(R u98 Z1749 98),Z5848,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R Z6826 u58 58) u68 68),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3619⟩,⟨⟨Z1175,Z5332,Z1175,Z1175⟩,⟨Z2021,Z6124,Z2021,Z2021⟩,⟨Z2838,(R (R Z7308 u18 18) u82 82),Z2838,Z2838⟩,Z3882⟩,⟨⟨Z1380,Z5497,Z1380,Z1380⟩,⟨Z2229,Z6348,Z2229,Z2229⟩,⟨(R Z3103 u116 116),(R (R Z7521 u18 18) u82 82),(R Z3103 u116 116),(R Z3103 u116 116)⟩,Z4878⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4929,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u32 Z1414 32),Z5560,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2260 48),Z6404,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3150,(R (R (R (R Z7558 u18 18) u54 54) u58 58) u82 82),Z3150,Z3150⟩⟩,⟨⟨(R Z616 u68 68),Z5100,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1556 96),Z5746,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2404 48),(R Z6642 u58 58),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3399⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5230,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u98 Z1845 98),Z5946,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2713 113),Z7055,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3710⟩,⟨⟨(R u32 Z1209 32),Z5368,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2073 112),(R Z6202 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2939 113),(R Z7392 u58 58),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4762⟩⟩,⟨⟨⟨Z310,Z4992,Z310,Z310⟩,⟨(R u96 Z1458 96),Z5586,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2310,Z6446,Z2310,Z2310⟩,⟨Z3201,(R Z7730 u58 58),Z3201,Z3201⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5136,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1600 96),Z5777,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2436 112),Z6712,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3458⟩,⟨⟨(R (R Z1040 u68 68) u116 116),Z5259,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨Z1924,(R Z6014 u68 68),Z1924,Z1924⟩,⟨(R Z2783 u114 114),(R (R (R Z7090 u18 18) u54 54) u82 82),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3824⟩,⟨⟨Z1254,Z5394,Z1254,Z1254⟩,⟨Z2140,Z6264,Z2140,Z2140⟩,⟨Z3009,(R (R Z7480 u54 54) u58 58),Z3009,Z3009⟩,Z4785⟩⟩,⟨⟨⟨Z389,Z5036,Z389,Z389⟩,⟨Z1501,Z5695,Z1501,Z1501⟩,⟨Z2337,Z6504,Z2337,Z2337⟩,Z3251⟩,⟨⟨Z736,Z5160,Z736,Z736⟩,⟨(R u96 Z1647 96),Z5827,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2478 112),(R (R (R Z6797 u18 18) u68 68) u82 82),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3560⟩,⟨⟨(R Z1119 u54 54),Z5292,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1996,(R (R Z6084 u54 54) u70 70),Z1996,Z1996⟩,⟨Z2823,(R (R (R (R Z7210 u18 18) u54 54) u74 74) u82 82),Z2823,Z2823⟩,Z3870⟩,⟨⟨Z1337,Z5413,Z1337,Z1337⟩,⟨Z2208,Z6306,Z2208,Z2208⟩,⟨Z3044,(R (R (R Z7507 u18 18) u54 54) u82 82),Z3044,Z3044⟩,Z4825⟩⟩,⟨⟨⟨Z545,Z5067,Z545,Z545⟩,⟨Z1517,Z5726,Z1517,Z1517⟩,⟨(R u48 Z2361 48),(R Z6592 u58 58),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3318⟩,⟨⟨Z772,Z5191,Z772,Z772⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5855,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u113 Z2615 113),(R (R Z6878 u58 58) u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3656⟩,⟨⟨Z1185,Z5336,Z1185,Z1185⟩,⟨Z2027,Z6136,Z2027,Z2027⟩,⟨Z2870,(R (R Z7313 u18 18) u82 82),Z2870,Z2870⟩,Z4734⟩,⟨⟨Z1389,Z5525,Z1389,Z1389⟩,⟨Z2233,(R (R Z6356 u18 18) u82 82),Z2233,Z2233⟩,⟨Z3109,(R (R Z7535 u18 18) u82 82),Z3109,Z3109⟩,Z4887⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z4933,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R u32 Z1426 32),Z5564,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2274 112),Z6418,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3154,(R (R (R Z7564 u18 18) u58 58) u82 82),Z3154,Z3154⟩⟩,⟨⟨Z622,Z5106,Z622,Z622⟩,⟨(R u96 Z1560 96),Z5750,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2408 48),(R Z6676 u54 54),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3434⟩,⟨⟨Z980,Z5242,Z980,Z980⟩,⟨Z1873,(R Z5958 u68 68),Z1873,Z1873⟩,⟨(R u113 Z2720 113),Z7061,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3719⟩,⟨⟨(R u32 Z1219 32),Z5372,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2083,(R Z6230 u74 74),Z2083,Z2083⟩,⟨Z2984,(R (R Z7399 u18 18) u82 82),Z2984,Z2984⟩,Z4767⟩⟩,⟨⟨⟨Z346,Z4998,Z346,Z346⟩,⟨Z1474,Z5658,Z1474,Z1474⟩,⟨Z2314,Z6460,Z2314,Z2314⟩,Z3210⟩,⟨⟨Z679,Z5141,Z679,Z679⟩,⟨(R u96 Z1604 96),Z5782,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2458 48),(R Z6735 u68 68),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3500⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5263,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1953,(R Z6022 u68 68),Z1953,Z1953⟩,⟨Z2795,(R (R Z7094 u18 18) u82 82),Z2795,Z2795⟩,Z3852⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5401,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R (R Z2162 u34 34) u58 58),(R Z6276 u54 54),(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7492 u18 18) u82 82),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4792⟩⟩,⟨⟨⟨Z471,Z5046,Z471,Z471⟩,⟨Z1505,Z5699,Z1505,Z1505⟩,⟨Z2341,(R Z6524 u58 58),Z2341,Z2341⟩,Z3260⟩,⟨⟨Z740,Z5171,Z740,Z740⟩,⟨(R u96 Z1651 96),Z5831,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2482 112),(R (R (R Z6802 u18 18) u68 68) u82 82),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3572⟩,⟨⟨(R (R Z1142 u70 70) u82 82),Z5301,(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,⟨Z2007,Z6106,Z2007,Z2007⟩,⟨Z2830,(R Z7231 u74 74),Z2830,Z2830⟩,Z3874⟩,⟨⟨(R (R Z1357 u74 74) u82 82),Z5417,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨Z2217,Z6320,Z2217,Z2217⟩,⟨Z3048,(R (R Z7511 u18 18) u82 82),Z3048,Z3048⟩,Z4853⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),Z5071,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1521 32),Z5730,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2376 112),Z6602,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3326⟩,⟨⟨Z777,Z5201,Z777,Z777⟩,⟨(R (R Z1786 u33 33) u51 51),Z5862,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u52 (R u50 Z2639 50) 52),(R (R (R Z6946 u18 18) u70 70) u82 82),(R u52 (R u50 Z2639 50) 52),(R u52 (R u50 Z2639 50) 52)⟩,Z3668⟩,⟨⟨Z1190,Z5342,Z1190,Z1190⟩,⟨(R u48 Z2035 48),(R Z6150 u54 54),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2890,(R (R Z7318 u18 18) u82 82),Z2890,Z2890⟩,Z4741⟩,⟨⟨Z1400,Z5531,Z1400,Z1400⟩,⟨Z2238,(R (R Z6368 u18 18) u82 82),Z2238,Z2238⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7539 u18 18) u82 82),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,Z4903⟩⟩⟩,⟨⟨⟨⟨Z161,Z4942,Z161,Z161⟩,⟨(R u96 Z1444 96),Z5574,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2281 112),(R Z6430 u54 54),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3158,(R Z7585 u58 58),Z3158,Z3158⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5113,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1575 32),Z5766,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2428 112),(R Z6686 u54 54),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3441⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5251,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1899,(R Z5970 u68 68),Z1899,Z1899⟩,⟨Z2731,Z7074,Z2731,Z2731⟩,Z3760⟩,⟨⟨(R u96 Z1235 96),Z5378,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6242,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2993 u114 114),(R (R Z7404 u18 18) u82 82),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4772⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5002,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1484,Z5668,Z1484,Z1484⟩,⟨Z2328,(R Z6476 u54 54),Z2328,Z2328⟩,Z3225⟩,⟨⟨Z697,Z5145,Z697,Z697⟩,⟨(R u96 Z1608 96),Z5787,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2467 48),(R Z6766 u68 68),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3521⟩,⟨⟨Z1077,Z5267,Z1077,Z1077⟩,⟨(R u98 Z1962 98),(R (R Z6034 u70 70) u74 74),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7179 u74 74),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z3859⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5405,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u98 Z2170 98),Z6290,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3032,(R (R Z7497 u18 18) u82 82),Z3032,Z3032⟩,Z4805⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z5059,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1509,Z5703,Z1509,Z1509⟩,⟨Z2345,Z6570,Z2345,Z2345⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z749,Z5179,Z749,Z749⟩,⟨(R u96 Z1655 96),Z5837,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2487 112),(R Z6809 u68 68),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3615⟩,⟨⟨Z1160,Z5305,Z1160,Z1160⟩,⟨Z2015,(R (R Z6114 u18 18) u82 82),Z2015,Z2015⟩,⟨Z2834,(R (R Z7293 u18 18) u82 82),Z2834,Z2834⟩,Z3878⟩,⟨⟨Z1362,Z5460,Z1362,Z1362⟩,⟨Z2224,Z6334,Z2224,Z2224⟩,⟨(R Z3075 u58 58),(R (R (R Z7517 u18 18) u54 54) u82 82),(R Z3075 u58 58),(R Z3075 u58 58)⟩,Z4865⟩⟩,⟨⟨⟨Z567,Z5081,Z567,Z567⟩,⟨(R u32 Z1532 32),Z5738,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2386 112),Z6616,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3335⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5211,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1808,Z5867,Z1808,Z1808⟩,⟨(R u52 (R u50 Z2643 50) 52),(R (R (R (R Z6954 u18 18) u54 54) u70 70) u82 82),(R u52 (R u50 Z2643 50) 52),(R u52 (R u50 Z2643 50) 52)⟩,Z3684⟩,⟨⟨Z1195,Z5357,Z1195,Z1195⟩,⟨(R u48 Z2050 48),(R Z6160 u58 58),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2924 113),Z7336,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4749⟩,⟨⟨Z1404,Z5539,Z1404,Z1404⟩,⟨Z2242,(R (R Z6388 u18 18) u82 82),Z2242,Z2242⟩,⟨Z3137,(R (R Z7544 u18 18) u82 82),Z3137,Z3137⟩,Z4911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z4923,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1410,Z5548,Z1410,Z1410⟩,⟨(R u48 Z2254 48),(R (R Z6398 u18 18) u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3145,(R (R Z7550 u18 18) u82 82),Z3145,Z3145⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z5091,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u96 Z1547 96),Z5743,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2401,(R Z6634 u54 54),Z2401,Z2401⟩,Z3394⟩,⟨⟨Z936,Z5227,Z936,Z936⟩,⟨Z1818,Z5883,Z1818,Z1818⟩,⟨(R u52 Z2648 52),(R (R (R Z7039 u18 18) u74 74) u82 82),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3706⟩,⟨⟨Z1200,Z5365,Z1200,Z1200⟩,⟨(R u112 Z2067 112),(R Z6182 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2934 113),Z7369,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4758⟩⟩,⟨⟨⟨Z300,Z4969,Z300,Z300⟩,⟨(R u96 Z1452 96),Z5580,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2302,(R Z6440 u58 58),Z2302,Z2302⟩,⟨Z3189,(R Z7685 u58 58),Z3189,Z3189⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5132,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1581 32),Z5774,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2433 112),Z6700,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3449⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5256,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z5994 u68 68),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2780,(R (R Z7086 u18 18) u82 82),Z2780,Z2780⟩,Z3820⟩,⟨⟨(R u96 Z1244 96),Z5391,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2134 u73 73) u97 97),Z6258,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2999,(R (R Z7410 u18 18) u82 82),Z2999,Z2999⟩,Z4778⟩⟩,⟨⟨⟨Z377,Z5019,Z377,Z377⟩,⟨Z1498,Z5687,Z1498,Z1498⟩,⟨Z2334,Z6492,Z2334,Z2334⟩,Z3248⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5151,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u96 Z1644 96),Z5824,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2475 112),(R (R (R Z6793 u18 18) u68 68) u82 82),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3555⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5286,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1989,(R Z6058 u70 70),Z1989,Z1989⟩,⟨Z2819,(R (R (R Z7203 u18 18) u74 74) u82 82),Z2819,Z2819⟩,Z3866⟩,⟨⟨Z1307,Z5410,Z1307,Z1307⟩,⟨Z2203,Z6300,Z2203,Z2203⟩,⟨Z3041,(R (R Z7503 u18 18) u82 82),Z3041,Z3041⟩,Z4820⟩⟩,⟨⟨⟨Z522,Z5064,Z522,Z522⟩,⟨Z1514,Z5714,Z1514,Z1514⟩,⟨(R u48 Z2352 48),(R Z6584 u54 54),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z765,Z5185,Z765,Z765⟩,⟨(R u98 (R u66 Z1751 66) 98),Z5849,(R u98 (R u66 Z1751 66) 98),(R u98 (R u66 Z1751 66) 98)⟩,⟨(R u113 Z2612 113),(R (R Z6836 u58 58) u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3620⟩,⟨⟨Z1177,Z5333,Z1177,Z1177⟩,⟨Z2022,Z6126,Z2022,Z2022⟩,⟨Z2839,(R (R Z7309 u18 18) u82 82),Z2839,Z2839⟩,Z3885⟩,⟨⟨Z1383,Z5521,Z1383,Z1383⟩,⟨Z2230,(R (R Z6350 u18 18) u82 82),Z2230,Z2230⟩,⟨(R Z3104 u116 116),(R (R Z7531 u18 18) u82 82),(R Z3104 u116 116),(R Z3104 u116 116)⟩,Z4882⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z4930,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u32 Z1419 32),Z5561,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2261 48),Z6408,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3151,(R (R (R Z7560 u18 18) u54 54) u82 82),Z3151,Z3151⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z5101,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u96 Z1557 96),Z5747,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2405 48),(R Z6644 u58 58),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3412⟩,⟨⟨Z967,Z5231,Z967,Z967⟩,⟨(R u98 Z1846 98),Z5951,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2714 113),Z7056,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3713⟩,⟨⟨(R u32 Z1212 32),Z5369,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2074 112),(R Z6208 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2942,(R Z7395 u58 58),Z2942,Z2942⟩,Z4763⟩⟩,⟨⟨⟨(R u3 Z318 3),Z4994,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨Z1463,Z5603,Z1463,Z1463⟩,⟨Z2311,Z6448,Z2311,Z2311⟩,⟨Z3206,(R Z7811 u54 54),Z3206,Z3206⟩⟩,⟨⟨Z676,Z5138,Z676,Z676⟩,⟨(R u96 Z1601 96),Z5778,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2437 112),(R (R (R (R Z6717 u18 18) u68 68) u70 70) u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3460⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u116 116),Z5260,(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R (R Z1041 u68 68) u82 82) u116 116)⟩,⟨(R (R Z1945 u34 34) u54 54),(R Z6016 u68 68),(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R Z2785 u114 114),(R (R Z7091 u18 18) u82 82),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3826⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z5395,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2143,Z6266,Z2143,Z2143⟩,⟨Z3018,(R Z7486 u58 58),Z3018,Z3018⟩,Z4787⟩⟩,⟨⟨⟨(R Z403 u70 70),Z5038,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1502,Z5696,Z1502,Z1502⟩,⟨Z2338,Z6508,Z2338,Z2338⟩,Z3252⟩,⟨⟨Z737,Z5166,Z737,Z737⟩,⟨(R u96 Z1648 96),Z5828,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2479 112),(R (R (R Z6798 u18 18) u68 68) u82 82),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3561⟩,⟨⟨(R (R Z1121 u18 18) u54 54),Z5293,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨Z1998,(R Z6086 u70 70),Z1998,Z1998⟩,⟨Z2827,(R (R (R Z7211 u18 18) u74 74) u82 82),Z2827,Z2827⟩,Z3871⟩,⟨⟨Z1340,Z5414,Z1340,Z1340⟩,⟨Z2209,Z6308,Z2209,Z2209⟩,⟨Z3045,(R (R Z7508 u18 18) u82 82),Z3045,Z3045⟩,Z4839⟩⟩,⟨⟨⟨Z548,Z5068,Z548,Z548⟩,⟨Z1518,Z5727,Z1518,Z1518⟩,⟨(R u48 Z2362 48),Z6596,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3320⟩,⟨⟨Z773,Z5192,Z773,Z773⟩,⟨Z1765,Z5856,Z1765,Z1765⟩,⟨(R u113 Z2616 113),(R (R (R Z6887 u18 18) u70 70) u82 82),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3663⟩,⟨⟨Z1186,Z5337,Z1186,Z1186⟩,⟨Z2028,Z6140,Z2028,Z2028⟩,⟨Z2882,(R (R (R Z7315 u18 18) u54 54) u82 82),Z2882,Z2882⟩,Z4735⟩,⟨⟨Z1394,Z5526,Z1394,Z1394⟩,⟨Z2235,(R (R Z6358 u18 18) u82 82),Z2235,Z2235⟩,⟨Z3115,(R (R (R Z7536 u18 18) u58 58) u82 82),Z3115,Z3115⟩,Z4888⟩⟩⟩,⟨⟨⟨⟨Z158,Z4935,Z158,Z158⟩,⟨(R u32 Z1430 32),Z5565,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2275 112),Z6420,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3155,(R (R (R Z7565 u18 18) u58 58) u82 82),Z3155,Z3155⟩⟩,⟨⟨Z628,Z5107,Z628,Z628⟩,⟨(R u96 Z1561 96),Z5751,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2409 48),(R (R Z6680 u54 54) u58 58),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3436⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5247,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z5962 u68 68) u74 74),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2724 113),Z7064,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3756⟩,⟨⟨(R u32 Z1221 32),Z5374,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2084,Z6234,Z2084,Z2084⟩,⟨Z2985,(R (R Z7400 u18 18) u82 82),Z2985,Z2985⟩,Z4768⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4999,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1476,Z5659,Z1476,Z1476⟩,⟨Z2315,Z6464,Z2315,Z2315⟩,Z3211⟩,⟨⟨Z680,Z5142,Z680,Z680⟩,⟨(R u96 Z1605 96),Z5784,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2461 48),(R Z6744 u68 68),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3510⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5264,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u98 Z1955 98),(R Z6024 u68 68),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2796,Z7100,Z2796,Z2796⟩,Z3854⟩,⟨⟨Z1281,Z5402,Z1281,Z1281⟩,⟨(R u98 Z2164 98),Z6280,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3026,(R (R Z7493 u18 18) u82 82),Z3026,Z3026⟩,Z4793⟩⟩,⟨⟨⟨Z472,Z5052,Z472,Z472⟩,⟨Z1506,Z5700,Z1506,Z1506⟩,⟨Z2342,Z6526,Z2342,Z2342⟩,Z3261⟩,⟨⟨Z746,Z5172,Z746,Z746⟩,⟨(R u96 Z1652 96),Z5832,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2483 112),(R (R (R (R Z6803 u18 18) u58 58) u68 68) u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3589⟩,⟨⟨(R Z1145 u70 70),Z5302,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z2009,Z6108,Z2009,Z2009⟩,⟨Z2831,(R Z7258 u74 74),Z2831,Z2831⟩,Z3875⟩,⟨⟨(R (R Z1358 u74 74) u82 82),Z5422,(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨Z2218,Z6324,Z2218,Z2218⟩,⟨Z3049,(R (R Z7513 u18 18) u82 82),Z3049,Z3049⟩,Z4854⟩⟩,⟨⟨⟨(R Z561 u73 73),Z5072,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1522 32),Z5731,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2377 112),Z6604,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3328⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5202,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1796,Z5863,Z1796,Z1796⟩,⟨(R u52 (R u50 Z2640 50) 52),(R (R (R Z6947 u18 18) u70 70) u82 82),(R u52 (R u50 Z2640 50) 52),(R u52 (R u50 Z2640 50) 52)⟩,Z3670⟩,⟨⟨Z1191,Z5352,Z1191,Z1191⟩,⟨(R u48 Z2039 48),(R Z6152 u54 54),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2891 u116 116),(R (R Z7319 u18 18) u82 82),(R Z2891 u116 116),(R Z2891 u116 116)⟩,Z4743⟩,⟨⟨Z1401,Z5536,Z1401,Z1401⟩,⟨Z2239,(R (R Z6372 u18 18) u82 82),Z2239,Z2239⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R (R Z7541 u18 18) u54 54) u82 82),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4904⟩⟩⟩,⟨⟨⟨⟨Z261,Z4946,Z261,Z261⟩,⟨(R u96 Z1445 96),Z5576,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2285 112),(R Z6432 u54 54),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3179 u54 54) u58 58),(R Z7600 u54 54),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨Z648,Z5114,Z648,Z648⟩,⟨(R u32 Z1576 32),Z5767,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2429 112),(R Z6688 u54 54),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3443⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5252,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1905,(R (R (R Z5974 u18 18) u68 68) u82 82),Z1905,Z1905⟩,⟨Z2770,Z7078,Z2770,Z2770⟩,Z3761⟩,⟨⟨(R u96 Z1236 96),Z5379,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2110,Z6244,Z2110,Z2110⟩,⟨(R Z2994 u114 114),(R (R (R Z7406 u18 18) u54 54) u82 82),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4773⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5007,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1485,Z5669,Z1485,Z1485⟩,⟨Z2330,Z6478,Z2330,Z2330⟩,Z3226⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z5146,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨(R u32 Z1628 32),Z5813,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2471 48),(R Z6770 u68 68),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3522⟩,⟨⟨Z1083,Z5274,Z1083,Z1083⟩,⟨(R u98 Z1967 98),(R (R Z6036 u70 70) u74 74),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7180 u74 74),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3860⟩,⟨⟨(R Z1302 u81 81),Z5406,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u98 Z2176 98),Z6292,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3033,(R (R (R Z7498 u18 18) u58 58) u82 82),Z3033,Z3033⟩,Z4812⟩⟩,⟨⟨⟨Z512,Z5060,Z512,Z512⟩,⟨Z1510,Z5704,Z1510,Z1510⟩,⟨Z2346,Z6572,Z2346,Z2346⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z761,Z5181,Z761,Z761⟩,⟨(R u96 Z1656 96),Z5839,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2511 113),(R (R Z6813 u54 54) u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3616⟩,⟨⟨Z1161,Z5306,Z1161,Z1161⟩,⟨Z2016,(R (R Z6116 u18 18) u82 82),Z2016,Z2016⟩,⟨Z2835,Z7296,Z2835,Z2835⟩,Z3879⟩,⟨⟨Z1374,Z5462,Z1374,Z1374⟩,⟨Z2226,Z6336,Z2226,Z2226⟩,⟨Z3081,(R (R Z7518 u18 18) u82 82),Z3081,Z3081⟩,Z4868⟩⟩,⟨⟨⟨Z573,Z5082,Z573,Z573⟩,⟨(R u32 Z1533 32),Z5739,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2387 112),(R Z6620 u58 58),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3337⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5217,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5869,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u52 (R u50 Z2644 50) 52),(R (R (R Z6955 u18 18) u70 70) u82 82),(R u52 (R u50 Z2644 50) 52),(R u52 (R u50 Z2644 50) 52)⟩,Z3699⟩,⟨⟨Z1196,Z5358,Z1196,Z1196⟩,⟨(R u112 Z2058 112),Z6164,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2927 113),(R Z7340 u58 58),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4751⟩,⟨⟨Z1406,Z5540,Z1406,Z1406⟩,⟨(R u48 Z2243 48),(R (R (R Z6390 u18 18) u58 58) u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3139,(R (R Z7545 u18 18) u82 82),Z3139,Z3139⟩,Z4915⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28858 ok28858)
