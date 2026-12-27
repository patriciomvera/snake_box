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
private def s33185 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440925) (lf 57349) (lf 57349)) (node (lf 99517145063557) (lf 8043681221830785957916) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630403) (lf 1071945231530573838) (lf 1630403) (lf 1630403)) (node (lf 1810593) (lf 693632412504244238) (lf 1810593) (lf 1810593))) (node (node (lf 110511187435657) (lf 3408225) (lf 110511187435657) (lf 110511187435657)) (node (lf 34637770711055) (lf 8043708250025619996712) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028197523471) (lf 1157562554328760358) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735787) (lf 9224119719063502241818) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 44531361898509) (lf 981897981551394894) (lf 44531361898509) (lf 44531361898509)) (node (lf 16443187381) (lf 9150566945342316298294) (lf 16443187381) (lf 16443187381)) (node (lf 1098999269854716114) (lf 141303619682412) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1684412239320891446) (lf 1125990074984267812) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 50029859676187) (lf 7896134284241535614992) (lf 50029859676187) (lf 50029859676187)) (node (lf 16845856947) (lf 141303216980001) (lf 16845856947) (lf 16845856947)) (node (lf 122610245001371) (lf 1071931485487398920) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153060609204125884) (lf 1107994367903711300) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 4630618117) (lf 3457321) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 8043555122140730982430) (lf 127005875364007) (lf 127005875364007)) (node (lf 1468220762757849094) (lf 909815645750247450) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 892965) (lf 747675610717143054) (lf 892965) (lf 892965))) (node (node (lf 15944059559947) (lf 3539313) (lf 15944059559947) (lf 15944059559947)) (node (lf 131404458745999) (lf 7600878309163263246382) (lf 131404458745999) (lf 131404458745999)) (node (lf 131406606491791) (lf 1157560356110778418) (lf 131406606491791) (lf 131406606491791)) (node (lf 9372026984762097385646) (lf 945840591391571994) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7674638256168252850312) (lf 8043465042451602014224) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639155) (lf 9371909862027747311674) (lf 12416639155) (lf 12416639155)) (node (lf 14967038163) (lf 6051162634893771505672) (lf 14967038163) (lf 14967038163)) (node (lf 9372058511608756486326) (lf 1098969576328691750) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 119859250970779) (lf 7600842268271616311320) (lf 119859250970779) (lf 119859250970779)) (node (lf 12685058221) (lf 141296371859464) (lf 12685058221) (lf 12685058221)) (node (lf 6241869853) (lf 1107960283043561480) (lf 6241869853) (lf 6241869853)) (node (lf 2105473) (lf 137447141638212) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1122439) (lf 3408193) (lf 1122439) (lf 1122439)) (node (lf 11879653543) (lf 7600896314765679738910) (lf 11879653543) (lf 11879653543)) (node (lf 13490512009) (lf 1157522971775352868) (lf 13490512009) (lf 13490512009)) (node (lf 15503794345) (lf 9002902898769591320590) (lf 15503794345) (lf 15503794345))) (node (node (lf 774704907479523460) (lf 3277179) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879653521) (lf 9150548926545760272430) (lf 11879653521) (lf 11879653521)) (node (lf 14027448521) (lf 141303753916484) (lf 14027448521) (lf 14027448521)) (node (lf 16577880243) (lf 7453286336677250744356) (lf 16577880243) (lf 16577880243))) (node (node (lf 116558702772356) (lf 7600770206279531741200) (lf 116558702772356) (lf 116558702772356)) (node (lf 3825655833) (lf 8043744299713359953998) (lf 3825655833) (lf 3825655833)) (node (lf 8120901657) (lf 9224011622776840503304) (lf 8120901657) (lf 8120901657)) (node (lf 68727731871803) (lf 9003083055948826001446) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 10551960982613844549658) (lf 7822131141761518780444) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 12819325103) (lf 88520081833996) (lf 12819325103) (lf 12819325103)) (node (lf 6376087631) (lf 6567779557548658819084) (lf 6376087631) (lf 6376087631)) (node (lf 3293443) (lf 945866979670638666) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40133852274697) (lf 3457353) (lf 40133852274697) (lf 40133852274697)) (node (lf 12483674284) (lf 9371873817837565493278) (lf 12483674284) (lf 12483674284)) (node (lf 59928551710789) (lf 1157522971909570598) (lf 59928551710789) (lf 59928551710789)) (node (lf 8389533805) (lf 6125057707475405668378) (lf 8389533805) (lf 8389533805))) (node (node (lf 81605370723245044522893318) (lf 981891931351760920) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 133053390700723) (lf 8043618185729653817398) (lf 133053390700723) (lf 133053390700723)) (node (lf 120410953392339) (lf 111061479817290) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664576181) (lf 7748524313849688014884) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117659959279768) (lf 7895990169053459496976) (lf 117659959279768) (lf 117659959279768)) (node (lf 16711622825) (lf 9372026969911710318676) (lf 16711622825) (lf 16711622825)) (node (lf 52232909840411) (lf 6567788562548890320904) (lf 52232909840411) (lf 52232909840411)) (node (lf 9372076526007534436538) (lf 9002920932959310135346) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1319071) (lf 7895990175650529263644) (lf 1319071) (lf 1319071)) (node (lf 1564861) (lf 738678859104550926) (lf 1564861) (lf 1564861)) (node (lf 17114587343) (lf 801717706734059532) (lf 17114587343) (lf 17114587343)) (node (lf 3293455) (lf 1126030756914511980) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 155655) (lf 3440927) (lf 155655) (lf 155655)) (node (lf 98967322140804) (lf 8043744272225569259548) (lf 98967322140804) (lf 98967322140804)) (node (lf 5167980613) (lf 1107974028549603342) (lf 5167980613) (lf 5167980613)) (node (lf 2105553) (lf 6567779558648170446862) (lf 2105553) (lf 2105553))) (node (node (lf 7379382255801213173892) (lf 3514795) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879702671) (lf 9371765739143089799212) (lf 11879702671) (lf 11879702671)) (node (lf 131405666967751) (lf 1157533967831318578) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735727) (lf 9002812833374113513498) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 82209907429036952849072140) (lf 1144031966183538774) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16443154597) (lf 9298276005921082507318) (lf 16443154597) (lf 16443154597)) (node (lf 52232641470535) (lf 141304022384748) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204444672183) (lf 9076897052742051069988) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 50029859659787) (lf 9372026932528314974224) (lf 50029859659787) (lf 50029859659787)) (node (lf 4094124085) (lf 725157614459142152) (lf 4094124085) (lf 4094124085)) (node (lf 138003407855771) (lf 7453376393276635529224) (lf 138003407855771) (lf 138003407855771)) (node (lf 69826975227999) (lf 1071967769371164740) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 11074084997) (lf 3227955) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981128999046) (lf 8043564129339985739806) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 127008023109831) (lf 88521021685786) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958119) (lf 7748434229762512535566) (lf 1958119) (lf 1958119))) (node (node (lf 42333143965709) (lf 3309943) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288702993) (lf 7600896323561772761134) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125297806) (lf 111059332055108) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577380161132323242032) (lf 9076897047244492931098) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 5570453523) (lf 6862891436130552741904) (lf 5570453523) (lf 5570453523)) (node (lf 16577405111) (lf 9371927876426256826426) (lf 16577405111) (lf 16577405111)) (node (lf 14967038151) (lf 7453115184498247565320) (lf 14967038151) (lf 14967038151)) (node (lf 13872528070710259515448) (lf 891803992932794406) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85837127663781805736280076) (lf 9371864807339775852568) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091053) (lf 1157559253780561928) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 9224470989938833129480) (lf 8389369885) (lf 8389369885)) (node (lf 1056881) (lf 1108019656671526980) (lf 1056881) (lf 1056881)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 11208351879) (lf 11208351879)) (node (lf 97318121808009) (lf 9150422816960100646942) (lf 97318121808009) (lf 97318121808009)) (node (lf 1663051) (lf 1157533966891794468) (lf 1663051) (lf 1663051)) (node (lf 16711753897) (lf 9076707889463073259534) (lf 16711753897) (lf 16711753897))) (node (node (lf 918828892453707908) (lf 3416479) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1466419) (lf 9298276001523035996206) (lf 1466419) (lf 1466419)) (node (lf 16174948557) (lf 945864784204152902) (lf 16174948557) (lf 16174948557)) (node (lf 9224480056519836713138) (lf 9002812838871671652388) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671562887) (lf 9297870661063897497616) (lf 10671562887) (lf 10671562887)) (node (lf 8120639541) (lf 9371909873022863589454) (lf 8120639541) (lf 8120639541)) (node (lf 14564384921) (lf 9002704737087451774984) (lf 14564384921) (lf 14564384921)) (node (lf 1702429936633724986) (lf 909824986230325298) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 14966579355) (lf 9150296715071022415900) (lf 14966579355) (lf 14966579355)) (node (lf 12819292319) (lf 909815644810723340) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 738667311950757900) (lf 8523604055) (lf 8523604055)) (node (lf 3416479) (lf 1107996566927278154) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760533807327459983364) (lf 3293515) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15704998062) (lf 9150566932148176764958) (lf 15704998062) (lf 15704998062)) (node (lf 114912724082829) (lf 1157533967026012198) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129722466349) (lf 7453223280784909303834) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938927759) (lf 878304192522305566) (lf 96217938927759) (lf 96217938927759)) (node (lf 64324987412517) (lf 9371864823832450269238) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089988771796639938) (lf 1098989367538040865) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 139104664330421) (lf 9076689887159191650340) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1261056277933719577) (lf 9297942718657935556624) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 67624059232283) (lf 9150666042126304673878) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626072694811) (lf 8781397851398063046664) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732084797) (lf 1071954575231909938) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1351717) (lf 9371765730346996776988) (lf 1351717) (lf 1351717)) (node (lf 2105535) (lf 801729253887852558) (lf 2105535) (lf 2105535)) (node (lf 778321) (lf 945832893065232396) (lf 778321) (lf 778321)) (lf 3490065)))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 1597573) (lf 1597573)) (node (lf 10846928735012546469894) (lf 9371927859933582409756) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 5167947781) (lf 738678859909857306) (lf 5167947781) (lf 5167947781)) (node (lf 1990887) (lf 738668411462385678) (lf 1990887) (lf 1990887))) (node (node (lf 7379454317793767399556) (lf 3285391) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11745419407) (lf 8043708252224643252268) (lf 11745419407) (lf 11745419407)) (node (lf 131405532717255) (lf 945853789087875122) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773452495) (lf 945840589646626842) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 97316511015053) (lf 1144034165206794330) (lf 97316511015053) (lf 97316511015053)) (node (lf 65424767508519) (lf 8043699252721969889338) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856315822150) (lf 1126030759531855982) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 140204310323415) (lf 7748434242956652068902) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 85232590957989897410068490) (lf 6198808653873847435288) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8389107765) (lf 1157516372826439688) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675162) (lf 8781559980984648679432) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138711701987074490430) (lf 115455969345604) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1105927) (lf 3391797) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 9371729702649489375262) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466157489704943750) (lf 1157559254988521498) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577847527) (lf 945833992576860174) (lf 16577847527) (lf 16577847527))) (node (node (lf 86321394720901) (lf 3424633) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583703057) (lf 7600959373956556062766) (lf 7583703057) (lf 7583703057)) (node (lf 7583965263) (lf 10805411908) (lf 7583965263) (lf 7583965263)) (node (lf 16175194289) (lf 7305658340891777351716) (lf 16175194289) (lf 16175194289))) (node (node (lf 12147957893) (lf 6198817656675055681552) (lf 12147957893) (lf 12147957893)) (node (lf 135801968418983) (lf 9372026963314640552008) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401685) (lf 6051171642093026263048) (lf 5973401685) (lf 5973401685)) (node (lf 16712130805) (lf 8781559997477323096102) (lf 16712130805) (lf 16712130805))) (node (node (lf 121506572230797) (lf 6346391615862070296604) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228341791) (lf 725157614727577612) (lf 4228341791) (lf 4228341791)) (node (lf 14832853149) (lf 6124958620587021942796) (lf 14832853149) (lf 14832853149)) (node (lf 2105585) (lf 9002920943954426413126) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 13356032135) (lf 13356032135)) (node (lf 11342749833) (lf 7896107270340352737310) (lf 11342749833) (lf 11342749833)) (node (lf 120410416455883) (lf 141298250907684) (lf 120410416455883) (lf 120410416455883)) (node (lf 136354878521512) (lf 9002956941965119864846) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 43431850270731) (lf 3539325) (lf 43431850270731) (lf 43431850270731)) (node (lf 1378131176279400466) (lf 8855256909476329340980) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 16174948497) (lf 1157555959406379078) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867061) (lf 909817289648930852) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429659271) (lf 8043537100045640073232) (lf 14429659271) (lf 14429659271)) (node (lf 12416639157) (lf 9371927887421373104206) (lf 12416639157) (lf 12416639157)) (node (lf 16711885001) (lf 7305649318299359805448) (lf 16711885001) (lf 16711885001)) (node (lf 140204578660539) (lf 1098976173398458418) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 12819095695) (lf 7379454319987958022172) (lf 12819095695) (lf 12819095695)) (node (lf 17114325151) (lf 1071945231396356108) (lf 17114325151) (lf 17114325151)) (node (lf 8523603999) (lf 9224110704167666089996) (lf 8523603999) (lf 8523603999)) (node (lf 3547567) (lf 9076897073632771997770) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110510650499207) (lf 3277139) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879686309) (lf 9372080983420424912926) (lf 11879686309) (lf 11879686309)) (node (lf 990906280989769868) (lf 1157540564095877158) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69826572574799) (lf 9076536759274302636058) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 783713206245908614) (lf 927848737299611694) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 103915996995749) (lf 9150512902146787754038) (lf 103915996995749) (lf 103915996995749)) (node (lf 64327403610195) (lf 141301337915474) (lf 64327403610195) (lf 64327403610195)) (node (lf 1135041812513849524) (lf 9002920925262728740900) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1515673) (lf 9150404794865009737744) (lf 1515673) (lf 1515673)) (node (lf 12685107379) (lf 9372081016405773746266) (lf 12685107379) (lf 12685107379)) (node (lf 121510733439131) (lf 7453286321284087955464) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658288700) (lf 9003083062545895768114) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3557105701) (lf 7822257242551085383708) (lf 3557105701) (lf 3557105701)) (node (lf 2105533) (lf 891801246435426318) (lf 2105533) (lf 2105533)) (node (lf 106390194915959185433296928) (lf 1107962482066489356) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3424537)))) (node (node (node (node (lf 872488965) (lf 3309863) (lf 872488965) (lf 872488965)) (node (lf 100617059377319) (lf 7379454321087469649950) (lf 100617059377319) (lf 100617059377319)) (node (lf 47834057990151) (lf 1157522971104264218) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990851) (lf 9224110705267177717774) (lf 1990851) (lf 1990851))) (node (node (lf 1812062219) (lf 3441009) (lf 1812062219) (lf 1812062219)) (node (lf 16040452239) (lf 9298276000423524368428) (lf 16040452239) (lf 16040452239)) (node (lf 131405532717199) (lf 1071954578654478386) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372026984762366017742) (lf 1107970178647883802) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 97316510998665) (lf 5829855753602429288464) (lf 97316510998665) (lf 97316510998665)) (node (lf 11437260579666835947558) (lf 9371873833230728282170) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 14564384967) (lf 1126035157578367094) (lf 14564384967) (lf 14564384967)) (node (lf 9372063017957968363702) (lf 909818389160558630) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 102265185861787) (lf 6862900447727854010392) (lf 102265185861787) (lf 102265185861787)) (node (lf 12685107381) (lf 891801246032773128) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 945830695786921992) (lf 1810525) (lf 1810525)) (node (lf 9445881521099734106334) (lf 1126015363751493700) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2617368583) (lf 3522871) (lf 2617368583) (lf 2617368583)) (node (lf 101716168335525) (lf 9150404802561591132190) (lf 101716168335525) (lf 101716168335525)) (node (lf 40136939708425) (lf 1157562553523453978) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 1107963581578117134) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479126669) (lf 3539321) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686383) (lf 9150512897748741242926) (lf 16174686383) (lf 16174686383)) (node (lf 7583965257) (lf 141303216980036) (lf 7583965257) (lf 7583965257)) (node (lf 16443662547) (lf 9076545771971115532324) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295474309) (lf 6715326490739862650896) (lf 14295474309) (lf 14295474309)) (node (lf 16577454263) (lf 9372026965513663807564) (lf 16577454263) (lf 16577454263)) (node (lf 8120901717) (lf 7748272096877392019464) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302812229816) (lf 1071947978162143270) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1302559) (lf 6862900449926877265948) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 747686058225090572) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 6125012663782550487052) (lf 16980353229) (lf 16980353229)) (node (lf 3227907) (lf 1071965570348187718) (lf 3227907) (lf 3227907)))) (node (node (node (lf 40133315338245) (lf 3260743) (lf 40133315338245) (lf 40133315338245)) (node (lf 12550791341) (lf 7896134291938117009438) (lf 12550791341) (lf 12550791341)) (node (lf 1053962173263995074) (lf 1107975679092113444) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1958123) (lf 1107963581578444814) (lf 1958123) (lf 1958123))) (node (node (lf 25840603750411) (lf 3473791) (lf 25840603750411) (lf 25840603750411)) (node (lf 133603213631667) (lf 9150512901047276126260) (lf 133603213631667) (lf 133603213631667)) (node (lf 12470404365078758055954) (lf 1126008769299300422) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 8389566517) (lf 1098968476817063972) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429905055) (lf 7600833256674315042832) (lf 14429905055) (lf 14429905055)) (node (lf 12416622761) (lf 9372062995410194464846) (lf 12416622761) (lf 12416622761)) (node (lf 51133398278171) (lf 8781388844198808289288) (lf 51133398278171) (lf 51133398278171)) (node (lf 9372081034555501134010) (lf 891810590002561074) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 270367) (lf 8043555121041219354652) (lf 270367) (lf 270367)) (node (lf 516145) (lf 1107974028415385612) (lf 516145) (lf 516145)) (node (lf 14967070879) (lf 9076545758776975998988) (lf 14967070879) (lf 14967070879)) (node (lf 3326217) (lf 9003083080138081812562) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110510650499205) (lf 3424597) (lf 110510650499205) (lf 110510650499205)) (node (lf 12684992653) (lf 7379517376979811090472) (lf 12684992653) (lf 12684992653)) (node (lf 44535523106831) (lf 1157559255793827878) (lf 44535523106831) (lf 44535523106831)) (node (lf 1648386740367253582) (lf 7453232287984164061210) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 927837191354310790) (lf 981894683016511560) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 134702322573477) (lf 9371900852629469298742) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206611) (lf 1157560358258262098) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827109511223) (lf 9224317882944665042980) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12416393353) (lf 7600959357463881646096) (lf 12416393353) (lf 12416393353)) (node (lf 12819325107) (lf 9372081032898448162936) (lf 12819325107) (lf 12819325107)) (node (lf 122610245066955) (lf 891787497708224520) (lf 122610245066955) (lf 122610245066955)) (node (lf 139105067245757) (lf 945864778902454340) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3557072901) (lf 9150422815860589019164) (lf 3557072901) (lf 3557072901)) (node (lf 1450145) (lf 945844441963970574) (lf 1450145) (lf 1450145)) (node (lf 2105567) (lf 945832894810177548) (lf 2105567) (lf 2105567)) (lf 3244315))))) (node (node (node (node (node (lf 90117) (lf 3490077) (lf 90117) (lf 90117)) (node (lf 810742502202318980) (lf 8043699236229295472668) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1663171) (lf 1157555955648282638) (lf 1663171) (lf 1663171)) (node (lf 1777873) (lf 693632415188598798) (lf 1777873) (lf 1777873))) (node (node (lf 110512261177481) (lf 3440993) (lf 110512261177481) (lf 110512261177481)) (node (lf 61026049777679) (lf 9371873823335123632168) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858300615) (lf 97867339956274) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192090799) (lf 801725400631099418) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 26939175854089) (lf 1135020368882270286) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685058213) (lf 9298140897932261146678) (lf 12685058213) (lf 12685058213)) (node (lf 1761367) (lf 135250735710316) (lf 1761367) (lf 1761367)) (node (lf 1684415537855774774) (lf 9003083054849314373668) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 50029725442059) (lf 8043708236831480463376) (lf 50029725442059) (lf 50029725442059)) (node (lf 138001260109979) (lf 137449759055994) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003676356763) (lf 1098953083654275080) (lf 138003676356763) (lf 138003676356763)) (node (lf 2089087) (lf 1126008766681628740) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630814725) (lf 3391789) (lf 4630814725) (lf 4630814725)) (node (lf 819750800968704134) (lf 6862972508620426952734) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 118211393167559) (lf 1157536165243994138) (lf 118211393167559) (lf 118211393167559)) (node (lf 958533) (lf 8781397854696597929998) (lf 958533) (lf 958533))) (node (node (lf 42332338626571) (lf 3211639) (lf 42332338626571) (lf 42332338626571)) (node (lf 8781505959783715618958) (lf 7896026214343152943150) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125297862) (lf 1157562555134066738) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372022478413690945710) (lf 1098962979259252762) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7674638256168252833928) (lf 5829873768000938803216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802102669491) (lf 8855419042361449857082) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164807) (lf 6124949611188743929864) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 1107976775717650470) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 7379517368183718068248) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 1071945231127920648) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 9003083039456151584776) (lf 6241820749) (lf 6241820749)) (node (lf 1056895) (lf 1099009158747635780) (lf 1056895) (lf 1056895)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 11208302727) (lf 11208302727)) (node (lf 101716168335497) (lf 7896044219945569435678) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027399305) (lf 90170758561828) (lf 14027399305) (lf 14027399305)) (node (lf 16712081609) (lf 9076689875064563744782) (lf 16712081609) (lf 16712081609))) (node (node (lf 918820095555379332) (lf 3309947) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16174686377) (lf 9371909855430677545006) (lf 16174686377) (lf 16174686377)) (node (lf 16174948559) (lf 137449758998596) (lf 16174948559) (lf 16174948559)) (node (lf 16846315731) (lf 7748434241857140441124) (lf 16846315731) (lf 16846315731))) (node (node (lf 116560313417880) (lf 8043492064049366286352) (lf 116560313417880) (lf 116560313417880)) (node (lf 8120639543) (lf 8855401038958056620110) (lf 8120639543) (lf 8120639543)) (node (lf 14564384981) (lf 6125012661583527231496) (lf 14564384981) (lf 14564384981)) (node (lf 69827243499579) (lf 9076897053841562697766) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10551960982613844549646) (lf 7895918118056491204636) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12819325087) (lf 141296639967244) (lf 12819325087) (lf 12819325087)) (node (lf 8523604059) (lf 738667309266403340) (lf 8523604059) (lf 8523604059)) (node (lf 3318163) (lf 8781596046065551425610) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926016521) (lf 3195211) (lf 40134926016521) (lf 40134926016521)) (node (lf 128655344124076) (lf 8043735266125826129950) (lf 128655344124076) (lf 128655344124076)) (node (lf 42336231399437) (lf 91270270189606) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194637) (lf 6567779565245240213530) (lf 7584194637) (lf 7584194637))) (node (node (lf 87420906365063) (lf 878288799225069596) (lf 87420906365063) (lf 87420906365063)) (node (lf 1482805) (lf 9297996782744185028662) (lf 1482805) (lf 1482805)) (node (lf 133605092925651) (lf 141300801044554) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028053) (lf 891802893421166628) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117659959230598) (lf 8043564121643404345360) (lf 117659959230598) (lf 117659959230598)) (node (lf 16711622809) (lf 9372081013107238862932) (lf 16711622809) (lf 16711622809)) (node (lf 67626341195803) (lf 747672309497905160) (lf 67626341195803) (lf 67626341195803)) (node (lf 2072701) (lf 9076707909254282559538) (lf 2072701) (lf 2072701))) (node (node (lf 1319069) (lf 8043564128240474112028) (lf 1319069) (lf 1319069)) (node (lf 1564857) (lf 1157515273717448718) (lf 1564857) (lf 1564857)) (node (lf 14966972575) (lf 9002812825677532119052) (lf 14966972575) (lf 14966972575)) (node (lf 3408145) (lf 1108019656671527020) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 155659) (lf 3490079) (lf 155659) (lf 155659)) (node (lf 98967590576260) (lf 8855419025868775440412) (lf 98967590576260) (lf 98967590576260)) (node (lf 5704851525) (lf 1157560353694859278) (lf 5704851525) (lf 5704851525)) (node (lf 1712289) (lf 738668408778031118) (lf 1712289) (lf 1712289))) (node (node (lf 7379454313395251101828) (lf 3539297) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040468655) (lf 8043618180232095678508) (lf 16040468655) (lf 16040468655)) (node (lf 114912858267791) (lf 909824986230177825) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507191861423) (lf 9076599809669085937690) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 82209907429036952849072136) (lf 1080983770423492698) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9002857885867424759972) (lf 9372062982216054931510) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426781003847) (lf 1157559260625666158) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775308983) (lf 9224471005331995918372) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 50031738740763) (lf 9298275985030361579536) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124061) (lf 725164211529007112) (lf 4094124061) (lf 4094124061)) (node (lf 138003407790235) (lf 891787500258377736) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138711704186634747966) (lf 1098989367538040900) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1155205) (lf 3277107) (lf 1155205) (lf 1155205)) (node (lf 1035927981531652230) (lf 8855220868584682405918) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7896134315035445444742) (lf 141297579819034) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2023655) (lf 801718806245687310) (lf 2023655) (lf 2023655))) (node (node (lf 42334217707533) (lf 3342711) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703085) (lf 8043618181331607306286) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125265038) (lf 141300800766020) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577380161132323012656) (lf 9224470999834437779482) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10537345157) (lf 7379400270195359711248) (lf 10537345157) (lf 10537345157)) (node (lf 105015642841255) (lf 9372080998813587701818) (lf 105015642841255) (lf 105015642841255)) (node (lf 16577716439) (lf 7748263089678137262088) (lf 16577716439) (lf 16577716439)) (node (lf 113643749955258445950812216) (lf 8781541983078813581350) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10478164998020239958028) (lf 9372026936926361485336) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 16980091037) (lf 1107974028146950152) (lf 16980091037) (lf 16980091037)) (node (lf 14832853205) (lf 9224479997138087886856) (lf 14832853205) (lf 14832853205)) (node (lf 2105599) (lf 1126034055449444420) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 13355835527) (lf 13355835527)) (node (lf 11879653541) (lf 9297996769550045495326) (lf 11879653541) (lf 11879653541)) (node (lf 1486230763086635018) (lf 909817295487451172) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 136355549855944) (lf 9224281842053018107918) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 7527046286980976582788) (lf 3441021) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 32439284441139) (lf 9372062977818008420398) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432081) (lf 1157540566243360838) (lf 14027432081) (lf 14027432081)) (node (lf 2007157) (lf 9076599815166644076580) (lf 2007157) (lf 2007157))) (node (node (lf 12282224793) (lf 9371657637358869921808) (lf 12282224793) (lf 12282224793)) (node (lf 3825541145) (lf 8855419053356566134862) (lf 3825541145) (lf 3825541145)) (node (lf 14564368585) (lf 6125057697579801018376) (lf 14564368585) (lf 14564368585)) (node (lf 140204713140459) (lf 945853783786160178) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 105014032031887) (lf 9297870667660967264284) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325175) (lf 945844441829752844) (lf 17114325175) (lf 17114325175)) (node (lf 6376054815) (lf 8781388846397831544844) (lf 6376054815) (lf 6376054815)) (node (lf 3449251) (lf 9003083075740035301450) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79791760605864921497911300) (lf 3342667) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 9298140884738121613342) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 909818394999078950) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389500973) (lf 7748371185964799000602) (lf 8389500973) (lf 8389500973))) (node (node (lf 113811198713999) (lf 981891931754414110) (lf 113811198713999) (lf 113811198713999)) (node (lf 11363716799950966136868) (lf 7822347328837284118582) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1089990970819895490) (lf 1107996569813041226) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 1135043461982863572) (lf 7748542328248197529636) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10330573028833030774792) (lf 9371729694952907980816) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 67624193450011) (lf 9372026971011221946454) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626072629275) (lf 9076545756577952743432) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727732019293) (lf 1098976173398786098) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 29140078370853) (lf 7379535384781250838556) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548473) (lf 1157522970298957838) (lf 1548473) (lf 1548473)) (node (lf 761945) (lf 76973062258700) (lf 761945) (lf 761945)) (lf 3522833)))) (node (node (node (node (lf 1597575) (lf 3211559) (lf 1597575) (lf 1597575)) (node (lf 1324083581899038726) (lf 9372026939125384740892) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 5704818693) (lf 747686059164614682) (lf 5704818693) (lf 5704818693)) (node (lf 1892547) (lf 8781388847497343172622) (lf 1892547) (lf 1892547))) (node (node (lf 1006739467) (lf 3309935) (lf 1006739467) (lf 1006739467)) (node (lf 16040452263) (lf 8043735273822407524396) (lf 16040452263) (lf 16040452263)) (node (lf 113813078204559) (lf 1157540564901183538) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773452463) (lf 84669643653146) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 114908697059469) (lf 1144046259834699888) (lf 114908697059469) (lf 114908697059469)) (node (lf 34638307680295) (lf 7896134307331279798330) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311441748167) (lf 1157562559160598638) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310192311) (lf 801732000385220646) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 102815008792731) (lf 6862891440528599253016) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094009373) (lf 801729253485199368) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029609626) (lf 9002920909869565952008) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204578889967) (lf 1071972167417741380) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 1006706695) (lf 3424565) (lf 1006706695) (lf 1006706695)) (node (lf 10920724719606218145800) (lf 8043591150937750011934) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1646665) (lf 1107974029354909722) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 78072573886478) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743109) (lf 3449251) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702701) (lf 7600977388355065577518) (lf 11879702701) (lf 11879702701)) (node (lf 5436465169) (lf 8657928260) (lf 5436465169) (lf 5436465169)) (node (lf 1153054011731607728) (lf 7453232293481722200100) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14295441541) (lf 6346391609265000529936) (lf 14295441541) (lf 14295441541)) (node (lf 16577388723) (lf 9372081006510169096264) (lf 16577388723) (lf 16577388723)) (node (lf 5973401673) (lf 639585918440816648) (lf 5973401673) (lf 5973401673)) (node (lf 136905775554745) (lf 9224281855247157641254) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12684861581) (lf 6420178592157042720796) (lf 12684861581) (lf 12684861581)) (node (lf 8523341883) (lf 725164211797442572) (lf 8523341883) (lf 8523341883)) (node (lf 14832804045) (lf 639588117464072204) (lf 14832804045) (lf 14832804045)) (node (lf 3187075) (lf 9076707920249398837318) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3162439) (lf 1122313) (lf 1122313)) (node (lf 11879653513) (lf 8043681222930297585694) (lf 11879653513) (lf 11879653513)) (node (lf 129206509478091) (lf 1157555957124677668) (lf 129206509478091) (lf 129206509478091)) (node (lf 136355549610152) (lf 9224317870850037137422) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 25840603766799) (lf 3359103) (lf 25840603766799) (lf 25840603766799)) (node (lf 1378133375302656018) (lf 9371765743541136310324) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 1728595) (lf 1098987171535028294) (lf 1728595) (lf 1728595)) (node (lf 8121131061) (lf 945846087204765732) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429905049) (lf 9150341744470226436112) (lf 14429905049) (lf 14429905049)) (node (lf 12416639145) (lf 9298239990318203011150) (lf 12416639145) (lf 12416639145)) (node (lf 14564270233) (lf 7453223270889304653832) (lf 14564270233) (lf 14564270233)) (node (lf 138005018534075) (lf 1107983372787417138) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 14966579343) (lf 8043537106642709839900) (lf 14966579343) (lf 14966579343)) (node (lf 9371806279240076607646) (lf 1157555955514064908) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967070935) (lf 747674508521160716) (lf 14967070935) (lf 14967070935)) (node (lf 3178761) (lf 9224471026222716846154) (lf 3178761) (lf 3178761)))) (node (node (node (lf 92919001325703) (lf 3293523) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879686285) (lf 7600833269868454576168) (lf 11879686285) (lf 11879686285)) (node (lf 120960038027404) (lf 91270270517286) (lf 120960038027404) (lf 120960038027404)) (node (lf 69826572574767) (lf 9224110711864247484442) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 927828394321764486) (lf 981891933230809140) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12685058227) (lf 9298086854736732602422) (lf 12685058227) (lf 12685058227)) (node (lf 64327135158341) (lf 1157555960211685458) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982617780) (lf 9076707901557701165092) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1777817) (lf 9371765723749927010320) (lf 1777817) (lf 1777817)) (node (lf 12685107355) (lf 9298276037806919712880) (lf 12685107355) (lf 12685107355)) (node (lf 138003542139083) (lf 7748434226463977652232) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672121417788) (lf 9224471013028577312818) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 2751766533) (lf 7896044218846057807900) (lf 2751766533) (lf 2751766533)) (node (lf 1515697) (lf 1157533965415399438) (lf 1515697) (lf 1515697)) (node (lf 1827037) (lf 1125976880844406796) (lf 1827037) (lf 1827037)) (lf 3473689)))) (node (node (node (node (lf 2483101701) (lf 3326247) (lf 2483101701) (lf 2483101701)) (node (lf 96218610196615) (lf 8043537107742221467678) (lf 96218610196615) (lf 96218610196615)) (node (lf 12027664488512367419398) (lf 88521021358106) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 133056612319426) (lf 747675608032788494) (lf 133056612319426) (lf 133056612319426))) (node (node (lf 5033287691) (lf 3457393) (lf 5033287691) (lf 5033287691)) (node (lf 105015105872015) (lf 9372080991117006307372) (lf 105015105872015) (lf 105015105872015)) (node (lf 131406606491847) (lf 1157555958064201778) (lf 131406606491847) (lf 131406606491847)) (node (lf 9372026984762366017710) (lf 1125984577425801242) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 114908697043081) (lf 6198790635077291409424) (lf 114908697043081) (lf 114908697043081)) (node (lf 11437512784544570728498) (lf 8043735281518988918842) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 16577667287) (lf 1157562559697469558) (lf 16577667287) (lf 16577667287)) (node (lf 9372063017957968232630) (lf 945847186716393510) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 119857371906203) (lf 8043492068447412797464) (lf 119857371906203) (lf 119857371906203)) (node (lf 12685107373) (lf 1157533965012746248) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 9076743914961557405704) (lf 6241869909) (lf 6241869909)) (node (lf 9445881521099733975230) (lf 130849266565188) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4764852231) (lf 3359035) (lf 4764852231) (lf 4764852231)) (node (lf 92919941079177) (lf 9371765731446508404766) (lf 92919941079177) (lf 92919941079177)) (node (lf 12101460473106039078920) (lf 747687708901818404) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15503777959) (lf 1125977980356034574) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552868493) (lf 3187075) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686313) (lf 9298086850338686091310) (lf 11879686313) (lf 11879686313)) (node (lf 5436416017) (lf 134151224066116) (lf 5436416017) (lf 5436416017)) (node (lf 16443662515) (lf 9224119724561060380708) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295670941) (lf 6862900443329807499280) (lf 14295670941) (lf 14295670941)) (node (lf 16577388711) (lf 9298276018015710412876) (lf 16577388711) (lf 16577388711)) (node (lf 5973385241) (lf 8781289765007005958152) (lf 5973385241) (lf 5973385241)) (node (lf 2056315) (lf 1098969576329019430) (lf 2056315) (lf 2056315))) (node (node (lf 34636696870927) (lf 7379409283991684235292) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341871) (lf 1157516373094875148) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 693631312992616460) (lf 14832738461) (lf 14832738461)) (node (lf 3252619) (lf 1098987168515063878) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40133852209157) (lf 3293511) (lf 40133852209157) (lf 40133852209157)) (node (lf 15772016813) (lf 8043708244528061857822) (lf 15772016813) (lf 15772016813)) (node (lf 1053962173398212802) (lf 1157560355171254308) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250187) (lf 9224443971639603740686) (lf 16846250187) (lf 16846250187))) (node (node (lf 43433863536651) (lf 3506559) (lf 43433863536651) (lf 43433863536651)) (node (lf 102266796671155) (lf 9298122882434240004148) (lf 102266796671155) (lf 102266796671155)) (node (lf 1522263958689046546) (lf 1157562556476244038) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 68727329169461) (lf 1107975676206022692) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429905031) (lf 7379481334988652527632) (lf 14429905031) (lf 14429905031)) (node (lf 12416622745) (lf 9372081009808703979598) (lf 12416622745) (lf 12416622745)) (node (lf 67626206978123) (lf 9002749773083725561864) (lf 67626206978123) (lf 67626206978123)) (node (lf 9372081034555501002938) (lf 9002902918560800620594) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 270365) (lf 6715398554930970476572) (lf 270365) (lf 270365)) (node (lf 499761) (lf 1157560353560641548) (lf 499761) (lf 499761)) (node (lf 14967038159) (lf 801717704049704972) (lf 14967038159) (lf 14967038159)) (node (lf 3244301) (lf 9224444009022999085138) (lf 3244301) (lf 3244301)))) (node (node (node (lf 92919001325701) (lf 3359063) (lf 92919001325701) (lf 92919001325701)) (node (lf 846773498580074636) (lf 9371765736944066543656) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61028197556295) (lf 1107976778603741222) (lf 61028197556295) (lf 61028197556295)) (node (lf 1648379043718479918) (lf 7748380193164053757978) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1187857) (lf 981896882039767116) (lf 1187857) (lf 1187857)) (node (lf 16443154611) (lf 8855401025763917086774) (lf 16443154611) (lf 16443154611)) (node (lf 14832804051) (lf 1157562557281550418) (lf 14832804051) (lf 14832804051)) (node (lf 66528440148023) (lf 1071946878650515492) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1269787) (lf 7896107262643771342864) (lf 1269787) (lf 1269787)) (node (lf 12819325083) (lf 88520216551438) (lf 12819325083) (lf 12819325083)) (node (lf 138003676356819) (lf 909801896486141960) (lf 138003676356819) (lf 138003676356819)) (node (lf 1153060609606975676) (lf 108858899480644) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10773132750418941878276) (lf 9297996768450533867548) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 2105521) (lf 1157540562485264398) (lf 2105521) (lf 2105521)) (node (lf 1826977) (lf 1098955282677858316) (lf 1826977) (lf 1826977)) (lf 3277083))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 155653) (lf 155653)) (node (lf 98967590600869) (lf 9371864809538799108124) (lf 98967590600869) (lf 98967590600869)) (node (lf 1728707) (lf 1098966829294845966) (lf 1728707) (lf 1728707)) (node (lf 2105561) (lf 9002704740385986658318) (lf 2105561) (lf 2105561))) (node (node (lf 110512261243017) (lf 3473761) (lf 110512261243017) (lf 110512261243017)) (node (lf 11142328850567662002190) (lf 9372026945722454507560) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 131405666967755) (lf 141299190104114) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735783) (lf 7305712378589747757082) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 44531361898505) (lf 1144027568137027662) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702859460773) (lf 9150666024534118629430) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106587207) (lf 141303753916524) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775538391) (lf 9076870031144286797860) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 50031738724379) (lf 9150512881256066826256) (lf 50031738724379) (lf 50031738724379)) (node (lf 16845856923) (lf 725156514947497992) (lf 16845856923) (lf 16845856923)) (node (lf 138003407855819) (lf 1107960283043233800) (lf 138003407855819) (lf 138003407855819)) (node (lf 69827243729007) (lf 945866977925742660) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 9463472261) (lf 3359023) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531660455) (lf 7379481342685233922078) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 113812943986823) (lf 945844442769276954) (lf 113812943986823) (lf 113812943986823)) (node (lf 958501) (lf 801718803561332750) (lf 958501) (lf 958501))) (node (node (lf 42333143932939) (lf 3252619) (lf 42333143932939) (lf 42333143932939)) (node (lf 3288719377) (lf 9150404811357684154414) (lf 3288719377) (lf 3288719377)) (node (lf 8191291231262545068174) (lf 108862456250436) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974385) (lf 1107970178648211482) (lf 1974385) (lf 1974385))) (node (node (lf 3422773267) (lf 6198808649475800924176) (lf 3422773267) (lf 3422773267)) (node (lf 12416639143) (lf 9150566947541339553850) (lf 12416639143) (lf 12416639143)) (node (lf 14430134471) (lf 6567671468958578475016) (lf 14430134471) (lf 14430134471)) (node (lf 66528440393817) (lf 1125991174495567910) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 33537051025421) (lf 9371765728147973521432) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091061) (lf 1157555955245629448) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 9224443968341068857352) (lf 8389369941) (lf 8389369941)) (node (lf 1056893) (lf 1108016358136594500) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13355786375) (lf 3473729) (lf 13355786375) (lf 13355786375)) (node (lf 12416524455) (lf 8043618172535514284062) (lf 12416524455) (lf 12416524455)) (node (lf 14564270217) (lf 141298250580004) (lf 14564270217) (lf 14564270217)) (node (lf 16712081577) (lf 7748542316153569624078) (lf 16712081577) (lf 16712081577))) (node (node (lf 918828891648401540) (lf 3342715) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16174686353) (lf 9150666020136072118318) (lf 16174686353) (lf 16174686353)) (node (lf 14027448465) (lf 141304022384708) (lf 14027448465) (lf 14027448465)) (node (lf 16846315699) (lf 801730900873592868) (lf 16846315699) (lf 16846315699))) (node (node (lf 116560313385092) (lf 8855148803294062952464) (lf 116560313385092) (lf 116560313385092)) (node (lf 3825639465) (lf 9150548944137946316878) (lf 3825639465) (lf 3825639465)) (node (lf 14564384969) (lf 693629113969360904) (lf 14564384969) (lf 14564384969)) (node (lf 1702429936701104186) (lf 9224471006431507546150) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 10671579279) (lf 8043492070646436053020) (lf 10671579279) (lf 10671579279)) (node (lf 17114325179) (lf 891801246301208588) (lf 17114325179) (lf 17114325179)) (node (lf 6376087583) (lf 7305649320498383061004) (lf 6376087583) (lf 6376087583)) (node (lf 3326211) (lf 1071967769371443274) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40134926082057) (lf 3244363) (lf 40134926082057) (lf 40134926082057)) (node (lf 15704899756) (lf 8043744273325080887326) (lf 15704899756) (lf 15704899756)) (node (lf 59928551710733) (lf 141298384797734) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 738675005847797786) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 96216999387271) (lf 878304192388087836) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339638579237) (lf 9150485880549023481910) (lf 31339638579237) (lf 31339638579237)) (node (lf 133605361377491) (lf 1071967769371164705) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028021) (lf 8781541981979301953572) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117659959279750) (lf 8855220860888101011472) (lf 117659959279750) (lf 117659959279750)) (node (lf 9150418326558640242840) (lf 9298140915524447191126) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 67626072694859) (lf 7305658325498614562824) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732084845) (lf 945853785531105330) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319065) (lf 9371729701549977747484) (lf 1319065) (lf 1319065)) (node (lf 1564849) (lf 747686058359308302) (lf 1564849) (lf 1564849)) (node (lf 17114587295) (lf 891789696731480076) (lf 17114587295) (lf 17114587295)) (node (lf 3440913) (lf 1126034055449444460) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1161938600137375748) (lf 3178789) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1368103) (lf 9150566931048665137180) (lf 1368103) (lf 1368103)) (node (lf 4899512325) (lf 1125988427059118094) (lf 4899512325) (lf 4899512325)) (node (lf 9445732885817342951584) (lf 7305649321597894688782) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 7379454317793297612932) (lf 3211631) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318524477583) (lf 7527172396562072010796) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967695) (lf 909824992068845618) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773485263) (lf 891797393312874522) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 82209907429036952849055752) (lf 1117012567442522202) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1499191) (lf 9372080996614564446262) (lf 1499191) (lf 1499191)) (node (lf 65427317907527) (lf 1108016361022341230) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204310421719) (lf 9224480012531250675748) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 50031738707979) (lf 9372080975723843518480) (lf 50031738707979) (lf 50031738707979)) (node (lf 8389107771) (lf 738678858701897736) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029675210) (lf 8781541966586139164680) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138711704186634616894) (lf 1107996566926999620) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11074117765) (lf 3309875) (lf 11074117765) (lf 11074117765)) (node (lf 1384489) (lf 9150368773764572102686) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 1071945232335880218) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892551) (lf 891790796243107854) (lf 1892551) (lf 1892551))) (node (node (lf 42334217805837) (lf 3375481) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288670225) (lf 9297996778346138517550) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092016033906830) (lf 115459526115396) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132188794928) (lf 6567788577942053109796) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 12147990681) (lf 7600761199080276983824) (lf 12147990681) (lf 12147990681)) (node (lf 12819292339) (lf 8855355999663247949896) (lf 12819292339) (lf 12819292339)) (node (lf 16577650887) (lf 9076428662987640897544) (lf 16577650887) (lf 16577650887)) (node (lf 13872528070710259286072) (lf 7748542329347709157414) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10537361549) (lf 9372080980121890029592) (lf 10537361549) (lf 10537361549)) (node (lf 4228341815) (lf 1157560353292206088) (lf 4228341815) (lf 4228341815)) (node (lf 14832853197) (lf 5682236762817187397644) (lf 14832853197) (lf 14832853197)) (node (lf 2105597) (lf 1126035154961088580) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1368199) (lf 3178821) (lf 1368199) (lf 1368199)) (node (lf 101716168319113) (lf 9371783745845017919518) (lf 101716168319113) (lf 101716168319113)) (node (lf 1486237360156401674) (lf 945846092506480676) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 136355549855912) (lf 945833994321805326) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 1171471) (lf 3473789) (lf 1171471) (lf 1171471)) (node (lf 11289668611578937106450) (lf 9372080992216517935150) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 16174948553) (lf 108862456561734) (lf 16174948553) (lf 16174948553)) (node (lf 8389599349) (lf 9224173767756588924964) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429708441) (lf 6862945479326081286160) (lf 14429708441) (lf 14429708441)) (node (lf 8120639529) (lf 9150566958536455831630) (lf 8120639529) (lf 8120639529)) (node (lf 16711885013) (lf 6567779555349635563528) (lf 16711885013) (lf 16711885013)) (node (lf 139105067163867) (lf 97863783186482) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 122606218076303) (lf 9371657643955939688476) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819226783) (lf 1157540562351046668) (lf 12819226783) (lf 12819226783)) (node (lf 8523604047) (lf 9002749775282748817420) (lf 8523604047) (lf 8523604047)) (node (lf 3482023) (lf 9076870052035007725642) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79791760605869319544422404) (lf 3195219) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926403915789) (lf 9371927861033094037534) (lf 59926403915789) (lf 59926403915789)) (node (lf 120960239378634) (lf 1157536166049300518) (lf 120960239378634) (lf 120960239378634)) (node (lf 68726792233005) (lf 738675008532152346) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 113811198697607) (lf 981891932425502760) (lf 113811198697607) (lf 113811198697607)) (node (lf 101716973740197) (lf 7896134305132256542774) (lf 101716973740197) (lf 101716973740197)) (node (lf 1089990970954113218) (lf 1157560357721391178) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982863540) (lf 909817291930681380) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10330573028833030774792) (lf 7379517363785671557136) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 67623924949019) (lf 9372081014206750490710) (lf 67623924949019) (lf 67623924949019)) (node (lf 121510733439179) (lf 801715505026449416) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 1107983372787744818) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3020234789) (lf 7527109337371195686940) (lf 3020234789) (lf 3020234789)) (node (lf 1548465) (lf 88520216051726) (lf 1548465) (lf 1548465)) (node (lf 1056857) (lf 1071933684510654476) (lf 1056857) (lf 1056857)) (lf 3375385)))) (node (node (node (node (lf 13020217476) (lf 3227943) (lf 13020217476) (lf 13020217476)) (node (lf 1324087979945549830) (lf 9372080982320913285148) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 11953868503918762827780) (lf 1157516374034399258) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1990891) (lf 9002749776382260445198) (lf 1990891) (lf 1990891))) (node (node (lf 1812045835) (lf 3342703) (lf 1812045835) (lf 1812045835)) (node (lf 12819226767) (lf 9298140892434703007788) (lf 12819226767) (lf 12819226767)) (node (lf 131406606491851) (lf 97867340283954) (lf 131406606491851) (lf 131406606491851)) (node (lf 131407143362735) (lf 1071941381092048922) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 97316511015049) (lf 1144052856904466556) (lf 97316511015049) (lf 97316511015049)) (node (lf 65424633258023) (lf 8043708259921224646714) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415315) (lf 1157560360539963508) (lf 135804250415315) (lf 135804250415315)) (node (lf 135805189939383) (lf 9002812839971183280166) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 120409073885339) (lf 8043483061248158040088) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107757) (lf 88519813398536) (lf 8389107757) (lf 8389107757)) (node (lf 9224362949183415074970) (lf 9076707886164538376200) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140204578889919) (lf 1098993765584617540) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 2617319431) (lf 2617319431)) (node (lf 10920724719606218129416) (lf 7379517371482252951582) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 44535120453701) (lf 1157560354500165658) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 1071934784022282254) (lf 16040911015) (lf 16040911015))) (node (node (lf 112709673787525) (lf 3473785) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702697) (lf 7896134300734210031662) (lf 11879702697) (lf 11879702697)) (node (lf 7583965261) (lf 17247862852) (lf 7583965261) (lf 7583965261)) (node (lf 16577896691) (lf 747687705345048612) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295670937) (lf 6420178585559972954128) (lf 14295670937) (lf 14295670937)) (node (lf 12819292327) (lf 8043735291414593568844) (lf 12819292327) (lf 12819292327)) (node (lf 8120901719) (lf 7305550239107557474312) (lf 8120901719) (lf 8120901719)) (node (lf 16712130745) (lf 945847188461338662) (lf 16712130745) (lf 16712130745))) (node (node (lf 14832345229) (lf 6641539521041959993372) (lf 14832345229) (lf 14832345229)) (node (lf 4228309023) (lf 738678858970333196) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 7453124193896525578252) (lf 16980353237) (lf 16980353237)) (node (lf 3195139) (lf 945864780647383110) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13745036271623) (lf 3211591) (lf 13745036271623) (lf 13745036271623)) (node (lf 12416524425) (lf 8043699237328807100446) (lf 12416524425) (lf 12416524425)) (node (lf 129207314800843) (lf 1098968479837356068) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846282987) (lf 1071934784022609934) (lf 16846282987) (lf 16846282987))) (node (node (lf 43432789811215) (lf 3383707) (lf 43432789811215) (lf 43432789811215)) (node (lf 1378133375436873746) (lf 8043618184630142189620) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 50033618231379) (lf 1157559257941311558) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528305913909) (lf 90167201792036) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282224775) (lf 6420241635954756255760) (lf 12282224775) (lf 12282224775)) (node (lf 12416639129) (lf 9372026966613175435342) (lf 12416639129) (lf 12416639129)) (node (lf 16711884953) (lf 7748371176069194350600) (lf 16711884953) (lf 16711884953)) (node (lf 138004481663163) (lf 1125997771565334578) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 8191210140627843104910) (lf 6862963500321660567580) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 516157) (lf 1098966829160628236) (lf 516157) (lf 516157)) (node (lf 14967070927) (lf 7305658327697637818380) (lf 14967070927) (lf 14967070927)) (node (lf 3211529) (lf 1071972167417954386) (lf 3211529) (lf 3211529)))) (node (node (node (lf 84122371432581) (lf 3342675) (lf 84122371432581) (lf 84122371432581)) (node (lf 12684992677) (lf 7600842277067709333544) (lf 12684992677) (lf 12684992677)) (node (lf 120960239378572) (lf 141298385125414) (lf 120960239378572) (lf 120960239378572)) (node (lf 62129856700463) (lf 6567788572444494970906) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 927837190414786694) (lf 1144021519950659638) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 134702859460787) (lf 9371873831031705026614) (lf 134702859460787) (lf 134702859460787)) (node (lf 12544308438262711230532) (lf 1098993768604794962) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 2023543) (lf 9224281854147646013476) (lf 2023543) (lf 2023543))) (node (node (lf 12416393353) (lf 8043618164838932889616) (lf 12416393353) (lf 12416393353)) (node (lf 16845873339) (lf 9372063014101892137072) (lf 16845873339) (lf 16845873339)) (node (lf 121510733373595) (lf 801715507710803976) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792886373586534460) (lf 9224480020227832070194) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3557138469) (lf 8043618171436002656284) (lf 3557138469) (lf 3557138469)) (node (lf 1515681) (lf 909815644944941070) (lf 1515681) (lf 1515681)) (node (lf 1827033) (lf 891789699281633292) (lf 1827033) (lf 1827033)) (lf 3490073)))) (node (node (node (node (lf 4630585349) (lf 3375401) (lf 4630585349) (lf 4630585349)) (node (lf 127005875314855) (lf 9150341752166807830558) (lf 127005875314855) (lf 127005875314855)) (node (lf 1468216364308684806) (lf 891801247240732698) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 958573) (lf 7305658328797149446158) (lf 958573) (lf 958573))) (node (node (lf 5033385995) (lf 3482023) (lf 5033385995) (lf 5033385995)) (node (lf 131404458746023) (lf 7600869301964008489006) (lf 131404458746023) (lf 131404458746023)) (node (lf 122609439662223) (lf 1098976176418750514) (lf 122609439662223) (lf 122609439662223)) (node (lf 8855513644349823500462) (lf 9002902905366661087258) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6493974569610265067656) (lf 6862873421732043227152) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11437512784544570728486) (lf 8043744288718243676218) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 122609976631495) (lf 5239505895649074839560) (lf 122609976631495) (lf 122609976631495)) (node (lf 9150697582724241866934) (lf 91266713419814) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 981886983952629915) (lf 6862945483724127797272) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107357) (lf 945844441561317384) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 9224317867551502254088) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099197104318) (lf 134148204101700) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4765048839) (lf 3350935) (lf 4765048839) (lf 4765048839)) (node (lf 11342766245) (lf 7379535385880762466334) (lf 11342766245) (lf 11342766245)) (node (lf 14027399367) (lf 1157516374705487908) (lf 14027399367) (lf 14027399367)) (node (lf 16175128777) (lf 7453376396575170412558) (lf 16175128777) (lf 16175128777))) (node (node (lf 112711552835717) (lf 3219847) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879686289) (lf 9371873826633658515502) (lf 11879686289) (lf 11879686289)) (node (lf 7583965201) (lf 141303619682372) (lf 7583965201) (lf 7583965201)) (node (lf 16846348531) (lf 801730898189238308) (lf 16846348531) (lf 16846348531))) (node (node (lf 14295670917) (lf 7379409277394614468624) (lf 14295670917) (lf 14295670917)) (node (lf 9076653869361651925158) (lf 9372062994310682837068) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901705) (lf 9002650693891923230728) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979483) (lf 1107976775717978150) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 52228882915343) (lf 7526983236581629083676) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341855) (lf 801729253753634828) (lf 8523341855) (lf 8523341855)) (node (lf 16980353181) (lf 9002704739286475030540) (lf 16980353181) (lf 16980353181)) (node (lf 3260675) (lf 1107994367904022598) (lf 3260675) (lf 3260675)))) (node (node (node (lf 40134925950981) (lf 3342663) (lf 40134925950981) (lf 40134925950981)) (node (lf 15772115117) (lf 8855364983772758523934) (lf 15772115117) (lf 15772115117)) (node (lf 1679437) (lf 1125990077601628196) (lf 1679437) (lf 1679437)) (node (lf 2056427) (lf 9224470993237368012814) (lf 2056427) (lf 2056427))) (node (node (lf 43433863667727) (lf 3539327) (lf 43433863667727) (lf 43433863667727)) (node (lf 133053122248883) (lf 9372026952319524274228) (lf 133053122248883) (lf 133053122248883)) (node (lf 1522266157712302098) (lf 945866983227408458) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 7852433461) (lf 1125990074983940132) (lf 7852433461) (lf 7852433461))) (node (node (lf 100066162573446) (lf 7527055287578597376016) (lf 100066162573446) (lf 100066162573446)) (node (lf 16711622837) (lf 8855419056655101018196) (lf 16711622837) (lf 16711622837)) (node (lf 67626206978075) (lf 9076536749378697986056) (lf 67626206978075) (lf 67626206978075)) (node (lf 9372081034554964132026) (lf 9076689894855773044786) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 270361) (lf 6862972507520915324956) (lf 270361) (lf 270361)) (node (lf 466993) (lf 1125988426924900364) (lf 466993) (lf 466993)) (node (lf 17114587351) (lf 7453286323483111211020) (lf 17114587351) (lf 17114587351)) (node (lf 3211535) (lf 1099009158747635820) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110512261111941) (lf 3318163) (lf 110512261111941) (lf 110512261111941)) (node (lf 1433647) (lf 8043618178033072422952) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 1157560355305472038) (lf 43435743043599) (lf 43435743043599)) (node (lf 13503584177088541343790) (lf 747682207786909722) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 9346855575561) (lf 1144026468625399884) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622757) (lf 9298122883533751631926) (lf 12416622757) (lf 12416622757)) (node (lf 16443416787) (lf 141303216980076) (lf 16443416787) (lf 16443416787)) (node (lf 69826975031351) (lf 1098968476817391652) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 17044376608787) (lf 7600977371862391160848) (lf 17044376608787) (lf 17044376608787)) (node (lf 16845889723) (lf 141301337702433) (lf 16845889723) (lf 16845889723)) (node (lf 122610245066907) (lf 945830694041976840) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445872513900345000124) (lf 1071965570347876420) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 99517413531813) (lf 9371783744745506291740) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105505) (lf 88520216379406) (lf 2105505) (lf 2105505)) (node (lf 1810641) (lf 1107962482066817036) (lf 1810641) (lf 1810641)) (lf 3293467))))) (node (node (node (node (node (lf 90119) (lf 3408159) (lf 90119) (lf 90119)) (node (lf 94569275629700) (lf 8043708243428550230044) (lf 94569275629700) (lf 94569275629700)) (node (lf 46734412161093) (lf 1157559254183215118) (lf 46734412161093) (lf 46734412161093)) (node (lf 1777825) (lf 6125057700878335901710) (lf 1777825) (lf 1777825))) (node (node (lf 6198790635083801870468) (lf 3490145) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879702695) (lf 9372080988917983051816) (lf 11879702695) (lf 11879702695)) (node (lf 114912858300559) (lf 891810593559330866) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735759) (lf 801725403315453978) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 44533509398537) (lf 981902379597906006) (lf 44533509398537) (lf 44533509398537)) (node (lf 16443220149) (lf 9372026953419035902006) (lf 16443220149) (lf 16443220149)) (node (lf 65426915254343) (lf 137449758998636) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204444672215) (lf 9224443983734231646244) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 50029859659795) (lf 9371873810140984098832) (lf 50029859659795) (lf 50029859659795)) (node (lf 9224227824150620029082) (lf 1157502079175065608) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 120410684874907) (lf 1125974681821151240) (lf 120410684874907) (lf 120410684874907)) (node (lf 69827243663423) (lf 111057922768964) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 1122437) (lf 3195187) (lf 1122437) (lf 1122437)) (node (lf 1035923583082487942) (lf 7600842271570151194654) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 118210990497927) (lf 1157540563290570778) (lf 118210990497927) (lf 118210990497927)) (node (lf 565285) (lf 7453286324582622838798) (lf 565285) (lf 565285))) (node (node (lf 24740957921293) (lf 3277175) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703087) (lf 9371765740242601426990) (lf 7583703087) (lf 7583703087)) (node (lf 8781587041621250719886) (lf 111055641018401) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577380161132323242064) (lf 9003083049351756234778) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5570256915) (lf 6420169578360718196752) (lf 5570256915) (lf 5570256915)) (node (lf 135802102669479) (lf 9298140900131284402234) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577650899) (lf 630578719186059272) (lf 16577650899) (lf 16577650899)) (node (lf 66528440393785) (lf 7453376409769309945894) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10478020867438799962124) (lf 8043618169236979400728) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12684992669) (lf 1098966828892192776) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 9076897037348888281096) (lf 6241820701) (lf 6241820701)) (node (lf 1056889) (lf 1126030756914511940) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1171591) (lf 3506497) (lf 1171591) (lf 1171591)) (node (lf 11342766217) (lf 8855274911780210950174) (lf 11342766217) (lf 11342766217)) (node (lf 972891882211819656) (lf 891802896977936420) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16174882985) (lf 909805197302775822) (lf 16174882985) (lf 16174882985))) (node (node (lf 918828892453732493) (lf 3391869) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8855234388183685070992) (lf 9372026949020989390894) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027432137) (lf 1157536168196784198) (lf 14027432137) (lf 14027432137)) (node (lf 16309182643) (lf 8781451909986754379812) (lf 16309182643) (lf 16309182643))) (node (node (lf 116560313417860) (lf 9150296708473952649232) (lf 116560313417860) (lf 116560313417860)) (node (lf 3825639449) (lf 9298122896727891165262) (lf 3825639449) (lf 3825639449)) (node (lf 16711885015) (lf 7748326140072920563720) (lf 16711885015) (lf 16711885015)) (node (lf 1702428837122097210) (lf 891810587452407858) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 12819095707) (lf 8855148809891132719132) (lf 12819095707) (lf 12819095707)) (node (lf 12819292335) (lf 1157533965281181708) (lf 12819292335) (lf 12819292335)) (node (lf 6376054863) (lf 7453223273088327909388) (lf 6376054863) (lf 6376054863)) (node (lf 3350935) (lf 1098989367538319434) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79790579942186610048679940) (lf 3260747) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15704998060) (lf 8855419026968287068190) (lf 15704998060) (lf 15704998060)) (node (lf 59928551661581) (lf 891803996489564198) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930605) (lf 7305649328194964455450) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113809185431687) (lf 981891931620196380) (lf 113809185431687) (lf 113809185431687)) (node (lf 33538661834789) (lf 9371846809433940754486) (lf 33538661834789) (lf 33538661834789)) (node (lf 981902380739748034) (lf 1157555959674814538) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 136905641074869) (lf 9002902910864219226148) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1253401) (lf 9150368766067990708240) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 9371927891819419615318) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 747672312182259720) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732084829) (lf 9076743938051301589042) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1319057) (lf 6863008536317934354460) (lf 1319057) (lf 1319057)) (node (lf 1564833) (lf 1157516373229092878) (lf 1564833) (lf 1564833)) (node (lf 778329) (lf 909804095509397516) (lf 778329) (lf 778329)) (node (lf 3457297) (lf 9224471046013926146158) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 1106053) (lf 1106053)) (node (lf 30239724216359) (lf 9298140883638609985564) (lf 30239724216359) (lf 30239724216359)) (node (lf 5704884293) (lf 1157562552718147598) (lf 5704884293) (lf 5704884293)) (node (lf 1925351) (lf 7453223274187839537166) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793767399558) (lf 3244399) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12819226791) (lf 9371864818334892130348) (lf 12819226791) (lf 12819226791)) (node (lf 122609439695047) (lf 1157536166854606898) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203773485231) (lf 909811792090791962) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 79724190736521) (lf 1135026965952036954) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772796967) (lf 8043681238323460374586) (lf 31339772796967) (lf 31339772796967)) (node (lf 12617996333166656897094) (lf 1157560360137310318) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 135805995245751) (lf 801731997700866086) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 85232590957988797898440714) (lf 5829873772398985314328) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4094074909) (lf 747686057956655112) (lf 4094074909) (lf 4094074909)) (node (lf 8191345281055680184474) (lf 909801898767892488) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138711704186097745982) (lf 1126010965704917060) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1351813) (lf 3326259) (lf 1351813) (lf 1351813)) (node (lf 26940786663461) (lf 9297942726354516951070) (lf 26940786663461) (lf 26940786663461)) (node (lf 8486466154191170060422) (lf 1157555956453589018) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892519) (lf 909805195021025294) (lf 1892519) (lf 1892519))) (node (node (lf 81000834017446539126980612) (lf 3408249) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703081) (lf 9371783754641110941742) (lf 7583703081) (lf 7583703081)) (node (lf 5436465229) (lf 7248314401) (lf 5436465229) (lf 5436465229)) (node (lf 16175194321) (lf 747687702660694052) (lf 16175194321) (lf 16175194321))) (node (node (lf 14295474329) (lf 8043483056850111528976) (lf 14295474329) (lf 14295474329)) (node (lf 12282388647) (lf 9298077857433082495048) (lf 12282388647) (lf 12282388647)) (node (lf 9076798002144061571270) (lf 9224002615577585745928) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872528070710125068344) (lf 909818391442309158) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 14832345243) (lf 6198817663272125448220) (lf 14832345243) (lf 14832345243)) (node (lf 4228341807) (lf 1125988426656464904) (lf 4228341807) (lf 4228341807)) (node (lf 16980353243) (lf 6051171644292049518604) (lf 16980353243) (lf 16980353243)) (node (lf 2105593) (lf 909835983628353606) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1630343) (lf 3195205) (lf 1630343) (lf 1630343)) (node (lf 12416524453) (lf 7600959365160463040542) (lf 12416524453) (lf 12416524453)) (node (lf 1486237360290619402) (lf 90170758889508) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 131956832010408) (lf 8781596013080202592270) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 25839664226315) (lf 3506557) (lf 25839664226315) (lf 25839664226315)) (node (lf 1378133375436881971) (lf 7600878312461798129716) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027399313) (lf 141300532609094) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867093) (lf 891802890871013412) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282175623) (lf 7379454313390888255504) (lf 12282175623) (lf 12282175623)) (node (lf 8120639513) (lf 9298140911126400680014) (lf 8120639513) (lf 8120639513)) (node (lf 14564368537) (lf 738665110243147784) (lf 14564368537) (lf 14564368537)) (node (lf 140204578791643) (lf 1071954575231582258) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 122608365592731) (lf 6862945485923151052828) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325167) (lf 141296640294924) (lf 17114325167) (lf 17114325167)) (node (lf 6375989279) (lf 9076536751577721241612) (lf 6375989279) (lf 6375989279)) (node (lf 3514795) (lf 9224444004624952574026) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92918464454791) (lf 3227987) (lf 92918464454791) (lf 92918464454791)) (node (lf 90673421238059478307602444) (lf 9372026940224896368670) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114362968260748) (lf 945847192018108454) (lf 114362968260748) (lf 114362968260748)) (node (lf 1957999) (lf 9002749782979330211866) (lf 1957999) (lf 1957999))) (node (node (lf 113811198828687) (lf 981891932693938220) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416622771) (lf 8855364996966898057270) (lf 12416622771) (lf 12416622771)) (node (lf 1744981) (lf 1157562556744679498) (lf 1744981) (lf 1744981)) (node (lf 1117027414004367540) (lf 8781559996377811468324) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1253513) (lf 7600878292670588829712) (lf 1253513) (lf 1253513)) (node (lf 11585104751533025091634) (lf 9298239996915272777818) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 138003542139091) (lf 7305712368694143107080) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 1125997771565662258) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 29139809902597) (lf 7600896313666168111132) (lf 29139809902597) (lf 29139809902597)) (node (lf 1548449) (lf 141296774184974) (lf 1548449) (lf 1548449)) (node (lf 729121) (lf 1098955282677530636) (lf 729121) (lf 729121)) (lf 3408153)))) (node (node (node (node (lf 1089541) (lf 3260711) (lf 1089541) (lf 1089541)) (node (lf 1324087980348203014) (lf 6862945487022662680606) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1630279) (lf 801729254693158938) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 9076536752677232869390) (lf 1925315) (lf 1925315))) (node (node (lf 5033271307) (lf 3408241) (lf 5033271307) (lf 5033271307)) (node (lf 16040583343) (lf 9372026947921477763116) (lf 16040583343) (lf 16040583343)) (node (lf 122609439694991) (lf 141299190431794) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203773255855) (lf 1098962979258925082) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 114908697059465) (lf 5756068777307456864272) (lf 114908697059465) (lf 114908697059465)) (node (lf 65425170161703) (lf 9298086856935755857978) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564384979) (lf 1157562559563251828) (lf 14564384979) (lf 14564384979)) (node (lf 9372063017957968363734) (lf 891803990382641190) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 120409073901723) (lf 6198817661073102192664) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389107741) (lf 141296371531784) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956382669815962) (lf 9224281838754483224584) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140204578824383) (lf 1108000964973576260) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 4764803079) (lf 4764803079)) (node (lf 97318121824421) (lf 8043600158137004769310) (lf 97318121824421) (lf 97318121824421)) (node (lf 48933166964805) (lf 1125988427864424474) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 1098956382189158414) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293082253) (lf 3506553) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702673) (lf 8043708253324154880046) (lf 11879702673) (lf 11879702673)) (node (lf 5436448785) (lf 130852689133636) (lf 5436448785) (lf 5436448785)) (node (lf 16846332147) (lf 9002758795676143108132) (lf 16846332147) (lf 16846332147))) (node (node (lf 12147990661) (lf 6641539514444890226704) (lf 12147990661) (lf 12147990661)) (node (lf 135802505322663) (lf 9371900864724097204300) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401625) (lf 7453124191697502322696) (lf 5973401625) (lf 5973401625)) (node (lf 16712114361) (lf 9224317884044176670758) (lf 16712114361) (lf 16712114361))) (node (node (lf 8117414157133615939724) (lf 6715326497336932417564) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523341879) (lf 1157515273583230988) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 639588120148426764) (lf 14832803997) (lf 14832803997)) (node (lf 3219847) (lf 9002956972751445442630) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13745036271621) (lf 3227975) (lf 13745036271621) (lf 13745036271621)) (node (lf 6789194545579406164104) (lf 9371864810638310735902) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1053955576194228418) (lf 1157559255659610148) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16040943819) (lf 1098956382189486094) (lf 16040943819) (lf 16040943819))) (node (node (lf 43433863553039) (lf 3441023) (lf 43433863553039) (lf 43433863553039)) (node (lf 102816619602099) (lf 9371864822732938641460) (lf 102816619602099) (lf 102816619602099)) (node (lf 1522266157846528083) (lf 1157560357452955718) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 8389566549) (lf 1071946878650187812) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429708423) (lf 7379472327789397770256) (lf 14429708423) (lf 14429708423)) (node (lf 16711622839) (lf 9298276019115222040654) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 738665112927502344) (lf 1794139) (lf 1794139)) (node (lf 9372081034555501134042) (lf 7453376416366379712562) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1318945) (lf 7379472334386467536924) (lf 1318945) (lf 1318945)) (node (lf 516153) (lf 1157559254048997388) (lf 516153) (lf 516153)) (node (lf 17114587355) (lf 747674511205515276) (lf 17114587355) (lf 17114587355)) (node (lf 3293449) (lf 1098993765584830546) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92918464454789) (lf 3391829) (lf 92918464454789) (lf 92918464454789)) (node (lf 11611185293) (lf 7600869298665473605672) (lf 11611185293) (lf 11611185293)) (node (lf 1695823) (lf 1157555957258895398) (lf 1695823) (lf 1695823)) (node (lf 69826438094895) (lf 747682205102555162) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 927837191354318991) (lf 981891933633462330) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12148170917) (lf 9150539923744552026166) (lf 12148170917) (lf 12148170917)) (node (lf 14564368595) (lf 1157559258746617938) (lf 14564368595) (lf 14564368595)) (node (lf 69827109511255) (lf 945846088949710884) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14563877001) (lf 7527172381168909221904) (lf 14563877001) (lf 14563877001)) (node (lf 138001394393243) (lf 9372081028500401651824) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003542139035) (lf 9002812823478508863496) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067245789) (lf 909835981346619460) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3020201989) (lf 8855274910680699322396) (lf 3020201989) (lf 3020201989)) (node (lf 2105529) (lf 1157536164438687758) (lf 2105529) (lf 2105529)) (node (lf 1827025) (lf 9076689873965052117004) (lf 1827025) (lf 1827025)) (lf 3522841)))) (node (node (node (node (lf 2483134469) (lf 3424553) (lf 2483134469) (lf 2483134469)) (node (lf 100617059360903) (lf 6862963501421172195358) (lf 100617059360903) (lf 100617059360903)) (node (lf 1468220762355195910) (lf 1157533966220705818) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 892997) (lf 7453232281387094294542) (lf 892997) (lf 892997))) (node (node (lf 1155085) (lf 3506545) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 7379517380278345973806) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532684431) (lf 1157559256599134258) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762365821102) (lf 909811794372542490) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7674638256168252850316) (lf 7600743184681767469072) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101717107957927) (lf 9298122885732774887482) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068499) (lf 5682227753418909384712) (lf 135804653068499) (lf 135804653068499)) (node (lf 9372063017957162926262) (lf 1071947978161815590) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 119859250954395) (lf 8043537104443686584344) (lf 119859250954395) (lf 119859250954395)) (node (lf 16980091067) (lf 1157540562082611208) (lf 16980091067) (lf 16980091067)) (node (lf 8389369947) (lf 1098953083654602760) (lf 8389369947) (lf 8389369947)) (node (lf 9445881518900173848766) (lf 135247849947204) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9597689991) (lf 3375425) (lf 9597689991) (lf 9597689991)) (node (lf 97318121824393) (lf 7527109338470707314718) (lf 97318121824393) (lf 97318121824393)) (node (lf 14564270279) (lf 801730904430362660) (lf 14564270279) (lf 14564270279)) (node (lf 16711999657) (lf 891790798793261070) (lf 16711999657) (lf 16711999657))) (node (node (lf 112711552966797) (lf 3244411) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686381) (lf 9371900848231422787630) (lf 16174686381) (lf 16174686381)) (node (lf 14027448525) (lf 135250735710276) (lf 14027448525) (lf 14027448525)) (node (lf 16577880275) (lf 7305712384087305895972) (lf 16577880275) (lf 16577880275))) (node (node (lf 98966516727940) (lf 7526983229984559317008) (lf 98966516727940) (lf 98966516727940)) (node (lf 1515577) (lf 9372081008709192351820) (lf 1515577) (lf 1515577)) (node (lf 5973286937) (lf 9076437670186895654920) (lf 5973286937) (lf 5973286937)) (node (lf 69827377979451) (lf 1125991174495895590) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52231030431771) (lf 7600770212876601507868) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819325111) (lf 1157522970164740108) (lf 12819325111) (lf 12819325111)) (node (lf 6376087639) (lf 6125057699778824273932) (lf 6376087639) (lf 6376087639)) (node (lf 3285391) (lf 9076870049835984470086) (lf 3285391) (lf 3285391)))) (node (node (node (lf 22541666230281) (lf 3424585) (lf 22541666230281) (lf 22541666230281)) (node (lf 15772115119) (lf 9150512888952648220702) (lf 15772115119) (lf 15772115119)) (node (lf 44535388921925) (lf 801732003941990438) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925323) (lf 9224480000436622770190) (lf 1925323) (lf 1925323))) (node (node (lf 81605370723237347941498886) (lf 918841536568459288) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 133053390684339) (lf 9372080995515052818484) (lf 133053390684339) (lf 133053390684339)) (node (lf 1522266157846519826) (lf 1157540566511796298) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 139104664576213) (lf 7453376408669798318116) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117658348617862) (lf 7600842263873569800208) (lf 117658348617862) (lf 117658348617862)) (node (lf 12416524441) (lf 9298140914424935563348) (lf 12416524441) (lf 12416524441)) (node (lf 52232909905947) (lf 9224110701968642834440) (lf 52232909905947) (lf 52232909905947)) (node (lf 9298289549712696230074) (lf 8781560004074392862770) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270353) (lf 7600842270470639566876) (lf 270353) (lf 270353)) (node (lf 96718788214909369626001440) (lf 725164211931660302) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038111) (lf 7748434228663000907788) (lf 14967038111) (lf 14967038111)) (node (lf 3244303) (lf 1108016358136594540) (lf 3244303) (lf 3244303)))) (node (node (node (lf 92919001391241) (lf 3375457) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941189316623) (lf 9371864816135868874792) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028197556239) (lf 1125991177113255974) (lf 61028197556239) (lf 61028197556239)) (node (lf 1648386740299874350) (lf 9002758790178584969242) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 26939175854093) (lf 963883583041880142) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702591025317) (lf 9371909859828724056118) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443449557) (lf 134151224066156) (lf 16443449557) (lf 16443449557)) (node (lf 1684415537923154006) (lf 1107975676206350372) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 32437673631771) (lf 9371864802941729341456) (lf 32437673631771) (lf 32437673631771)) (node (lf 12550824091) (lf 17247862817) (lf 12550824091) (lf 12550824091)) (node (lf 138003676356811) (lf 74774039003144) (lf 138003676356811) (lf 138003676356811)) (node (lf 1153060609606779068) (lf 1098987168514752580) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 95119098552453) (lf 7527172387765978988572) (lf 95119098552453) (lf 95119098552453)) (node (lf 9445588753034933305504) (lf 141296774512654) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105565) (lf 6051225688587089690638) (lf 2105565) (lf 2105565)) (lf 3391773))))))
set_option maxRecDepth 524288 in
private def p33185 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22f43ee4cf7a076085a432c525009e059236dc0e50caa1ec43d5904f19ee039432a87b10f5a1eac23b86db0eba1d5c1b386110d6e1b0c34d8fed04fa096414c905920ce33e461a8cd7181634542488039013233b42b3844f10ca1eec3dc8829001a0b4c81c801705c6082c62d5067862a2bdc41387b71026085c01c9063980e18745ff5059807a1ec43d7864b0c9a10cc116841d04263fde42d887d10311b6e23b8cf7041a0fa41fb833d01ca1ec43d7855720b2161424c84911fda1b6c01e8ff719f2418c3db8855083a10cc832c6290c95418e3d787ad10da13742778cc109e6345435b86ea9fef00f432a87b10f5e1eb43d5831520c61edc41382d506ce1d64308869b04fa085c40c87c310b63fdc20e5063807a1ec43d7881310aa085420e822d0866194a36dcfed01ca19543d887af1996335c5f9831500721b6c57b88270f6e18a43268813045a085236dc7ad0f560d9c3ac86b704d2335413e86db042e1efc40b505981ca19542ff85f920b2163a830c41d20a321543db8863089d41260dc816499ef039432a87ad0f5617fc2fc8ca1183233dc35b875720a241242c7905f880a415a824c4770aae161424c84912092324a82ec4df20b731042105051a0a2039282cc4050d86415e314861aa0a319543d887ab209f18a434c504997d6322401c90478a163fee2108fef1883215445e886c859b229443240e58f5a1eac32e80e50eba1d5c35b86bd0d861b1467b85ff0c0a14041f4820d07ee0cf41b38fed1ff6413482487af0f562bdc18a882d0f8621cc30e82cd19692bde18a82d4859b13cc26d8af70dee2be2072c65d0bfe17e4166858f08060394620861b0d6e1b1467b4fe98d8a186a620c65d0f5a1eac3088759070203946208cf7993e187464b4c418f5a184407287af0dda0c2464286271881039616685570cba1eb43d58fed208e18443ac836701ca414482a8cf71fd20c543158cf89fd318443d687af0dda0b8c37582c91fd2209c3db881310aa18ac8274aef8cee19cc577504f841a0fdc1f4833d209d415630887af0f5a415426f84dd09de1bac3158d150a1618b466a50558c221ebc3d688730f8620b416a82d3062a0b8c376862b1a2941463d787ad19e6342c37586ed09de0b8c54c40e586ce3fb42ab905101ca18ac3168d0f19a22dce18a850b20792d5e020801496771b443678a9985a6404426e46d390fa21ca072cfed06ce41442ab80e5105a1f0c43984dd09e61b4a4c5c0ab179d1b4e30e8cb481cb0fa41b38fed0bfe17e42c78403041a1ec43d787ad0f560fec16990390db21b4c5b98b790ce619c45648b5704b20a8c07584511532262c59d80ab0cd22f3c0728c50a0a72244438505199e618ac164820d07ee0fa419e8cf9062a0b5441387b710262154827c7b10f5e1eac3168ccb007a085410b822d0ca610cc20e86750cee2c1a823d0470d6e413a582c7b10f5e1eac5858b050ce22bc2827d04b209b340430f8cbca09718743118cb4905700f410a46db8f5e1eb4415887105a21b6c26e50498c3a3412823c2cd0bfe17e42c78403208b197430d4fed82523fb281ec4df05aa4046439887d1059315e01c8283042d0b3632e84050d860b3430d4c2b8f5e1eac2938716859b19743d687ab0d861d641c082cd192e187481b8c9e859b197436185850f5a1eac3ac8557185640dc16681250c3a30c2166c65d0d8616143d687ab0eb240dc2ab8c2b20220b34171865d0d8616143d687ab0eb2155c615836718ae10140178209002a08b4018903c8db71b5436d8b08a07b085481dc8130f6e209c16a5013805e051a166c65d0d8616143d687ab059a1d62808c30d062a404436187af0f56149c38d4ad182a20052166c557202630ac1068c572076101482185ff005e0fc41fe81b7059a40f40208acf8f621ebc30486050c5a2ace2238652859b00c41b387b10c1217e4105813f04b2013c023814f0c56128c5598315059a2b4433a8acea08700bc00a42cd859a085c7fa8826a07b0b8c11681fd040240f41325041807200f45f94ab38bfe18242388ced18162f6c23f828308ca2aca81ec36704fa0054018821310261edc41382d2a077101430485ff08da039262bd0370c3a188462b4c2b9856338a406c8bb101930ae1b38405041a30ac81d845d207a039481fcbcf08c632d2072c3fb07d200b413b80c504ca0a8c0728014a07b314481b86251a0130ae04e8c2aa0771ebc3d6844d10ca1eec414903b1856049481e8d010dda0b8c169503d8f5e1eb416986d30db22cea81dc6090bfe11b281cc2e905a5404e8098cfca06f1ebc3d684fd0dd540d6448882aa0671134818c00d10ca22943dc502f80e20482816c10f007e03d2815c62b1a1d40a637e8acaa04f1bec5ac50258f5e1eb417c86eca04721f4434502188c2113280fc09d089d40760258014a03711ec80cc44f202f108480ad00710c5404e30f8cb89957187c65550118c3a34527fecffd1a15400e8018cd4a01f011c00a500d85f61bb2805c03f002940263108c44a00f22f442a5005985e339c2b38cf2a00718746674a9d8f5e1eb454e8ab90da22aea800cb510ce62d2a7ffc52509d93ff630e8cfc9ff733dc30e8cf09ff3107c7fbc4330c953fd645e88129fe711ec2104ff18f621eac149869a9fdf049c26f4fed824a309a7f4cfe905993fae01e82169fd304a409284fd184d) (ReplayFast.packedGroup 6 0xfec1fb83f121ce07f4029827b221206f604f87ab0f622c1c3d78b0b084e2b9c29e84b90f420d3c39788b10f9606a40ee87e513d202dc4b982b1021906a604f87ab0f622c1c3d78b0b084e2b9c29e87ad161a1e8488681a90cca25cc05d8ae880e71eb43d58b0d0f5e2c2c57c86cf0f622c1c2138ae711ea18242ff83f709622ba423a809f0d5234043338a89017602f405f897313d206f41a6834f069229ec4d28ad3002a01cc02690e68d531ec43d787ad0dd614e6308864a896319942038cb4884f1eac3d88b070f5a2c342138ae90cca12c457c840f196912c63d587b1160e1eb4586842715d2199425880530c1218141fe83fb088e013c29c8123179e25cc0549115027227a229cc02b0962014c3028609088e013c88a44278962014c3d887af220e109c29c8d010c1217fc3d986a908e91ece3d787ad0de632d4313830918a11aa6213822d08ba12c402984330c0a13bc8718cb5003a1054426884f0f661edc40887d50d521eac47a8a3b80560052354c4b108661eac018804b00a210940358bff18ea2bd406b82108a7312c402987ab0f5e2c2c3d68b0d11ea182430285ff07fa0fec1fb86cf0da22be456990e3027611d401580150096014409090e70181109e25880530f561ebc58587b1160e1eb458688f50c1218142ff83f70cce1aa4544910512e611d4223809f017a02fc4f4842703521b4456990ad21cd109e3d587af161623d429a8aff084e00520d4c7ad0f562c341cb85a90f622c1c25e82b103be1ebc58587a107fa06a20dec7ad0f562c341cb85a90f622c1c25e82b103be1ebc58587a107fa1b3c29c81a98e5e22bc45887c90f961ffc3f28883035204242f8817b037a03348708a3aa22b1eac47a801489631eac3d88b070f5a2c3430485ff0962199c3328a8915d211d404f80bb017e25cc4f481df056216a41cb84b50fc61f243ff81aa8d531eac3d88b070f5a2c343338a890f5e2c2c47a83f7069a0d3c1a486a914f6269456990e70262444e0268014896b027c05d897303be444a258c7ab0f5e2c2c3d88b070f5a2c343d08ba10882445425888990f9622c435484b515f21b3c5bfc5390e5d12d63d587af16162e8435484410f622c1c88a84b111321f2c40f8cb5096a15044d2808514f6189c11a46a9869a0d3c53d8085134912d65d084410f561ec45839115096222643e588b10fe22dfc3d78b0b0f5a2c343d0872f0da22b4c0b5910889631eac3d88b070f4218242ff85f90d5a1aa425a84b1097a19bc5748af512e611d408784aaa22b0abc1588a7b010625ca889c4bd021944462b58cdea21f0ac425e86aca21b0e5c2d4872f0eea22bc885c8c9118d442609a89a4a20b18241fe83fb2209441e567864ca20b02ec09150378d7240da428c87d10a1440e320861a8fef1f443fb407d80fa0052350c5a903551a7e350860f0d3d44061f883e901ca0e1a879c6c321e50e0e362838305c143fe04d844aa1fb336c23d8d12a04b1aec812503d825240f287dc4df10e3003443888910f7943e63188698a1ef18cc87250f5838a066a45dc06b10221f4e45d87d2a1e71eb43d587570b1203925fdc81b17f6107a878c52521c943be02790e4a1db159426e50eb8c4e314a874c3090dd9439e15d81fd04ad43962008430a1c7131c22350c9a19206aa870c3e90bf20752866c5f1219a220a86fc5f10f1a234c43f50dd90620baa83ac6290cb241d286dc1e3073a0efc1ff50d98d6e186a86bc5b308d9435642a841e97872f045e183fea1a721041ef4a4f949e035c06a8a24949f293c0698ab0a18b18bc115471fa18a0f7a38dc71b0c221c7a868c6190029433e3e8888aa19b1cb4865c7cb116143262f887ff11922202863c1e30b7602fc0db4877919221da443c7cf110e17c2862c83f11a7235446950c39df2159c77a50c1914a1fe2622cc4518860ffa85fc28f04d12ede5db8bb507fd42f60d582eb100222cc41950bb8d7a186a85cc6b7208942de0fe83a1061542d6263846ca16718ec30d50b187420aec1ff50af8c5e186a856c051002942ae17e8239041142a6785861d1e01429e17b813ea14b11f47bc47dd8fba22f443150a3859a21ba850c87d1185427e07087df10ad42767fa8862a137197c30d50998cb2186a841c3972105425e32c908aa12b038440a87df914a1f7a849c27d210d424632b84030d82422a847c4030cbe116a846c2f705b9422e318861aa11321543db88630895421e32e90869077235441d5087870209a2842c6290f261c823ddc7df0f76205410947918f461e42841c7a50b520f7c0d58841210323243ff507f8f521aac83ec3df1136227442247bf800a000c0c887fb0f7e219c227507b9192225a83cc86f117f229445f507784ee030283ac6c10c3541ce46a887aa0e30c241054b538f621eb43d58b5b0ce62d4a837c6090bfe010400a906d804a11d2835c569208d30ae30483fd07f602ec08f46db8d7e30aa072c7ad0f56039432a86db20d31b14833c3810eb13fde7fb841ca09f21f442d5015807e03ca7fdc00d0f871f0c3e04c93a02a10723e3c7c71035306640d842117f71f1c42e46db81ca19543d887af0f5a1eac2ff85f90db61af431887570eb230ac34c869b0e2e1c642ab83670b1e11dc281830d0532124460c8fed05aa40f44138bfb19961edc01c88550841306660c8beb1926322401c8ffaa077)) (q (ReplayFast.packedGroup 6 0x20d247ac7ad0f561ec45bb87af16ea04bc47a8b610d9e1eac3d787b116ea053c0a880730e362dac37d8d1495cf027c23a4ad7916e2b4e44487f495672ea421c8cbc954f16a42f84a8f80920052544c39703552426402887e8fcf1fc445988828f9b1f343f3480591aa201225cc16d097206aa451c8bd114519b6484866d0f5e1eb430c86ea9213032c3d887ad0f5618142fc84ef09fa19b42008613122624543f18665199e33c464b8a7f0a5e3414285890894ff04a43d787ad0f561ad438b87190dda140c18682e314f7136c80882d094af009c00a4a058f5e1eac1fb83e9067a1ad431b852d0e2d27a640b903505a126a6297833d134b05bc0b1466d8cda009c0d480148cdb19b447e4973999e33c42858d0491fb181430484470f621ebc3d686530c9620cc30890e88cdb06a406587b10f5e1eb41fb83e9080218b432687e312e623f433686ed0d6a33044d287b7067a14e463249a5996a28ec430466d8c5a1ec43d7864d08020fdc1fd88fd196a0fc41f483090c423112334c7b10f5a1eac336866916ed23f60d487af0f5a23f409ec6ed0dd604f400a486187f60fc413d866d10c123f635a87e30c3e23f24b9c7e30352032c64b8973190925fe01680148fc71ebc3d687e292e7119c51d8bbe91fb1a9c11e862718a11a9e64b8d0507ee0fa435348f58f5e1eb4097812d0de523263d787ad0f562de437d8b6c918f1bb409d86ea8cd319a454d48618f5a1eac3d88b770c120ff41fd83f1024609ec4c68a9b015619a45e741a990c201040d4466d8f621eac33641a98f621ebc3d686090c0a013c22381a890c30c24020886100a222c641987b10f5e18143048ab290c31ec43d783fb07ee095c883484d8f621ebc329466d8cca19b454b48338f621ebc304860507f60fdc12b84470c5e192a065c7b10f562ce43d68b3f0cc2032c418c2eb18a1208e3d887af0c5e1fae123864c8fc71aec80642ab85561eac47e801500820aac06587b10f562ce43d68b3f07e20fec13d8a8f0cce1f8c4bf88fd002a2f3c62883f7174203f45ff804904ae31d41188a7e8fc71eac1fd82ab11fa18241fe81232016047a3e8c291044d0aae06587ab0f5a2cfc3d88b3907f60fc4155802b04f62a3c333802717411a863e887ea855700ac15542eb8c4e32d2155c05307ee0fec06587ab055629fc12b800f0f5a2cfc3d88b390c1217fc1fe83f104f6048c547897f0cce2f3c05380fd140a2ffc0db829104c2064c07842ab8f5e08b402987b1220d032e065802d05d6081c13b80ca84df0aac333839504de1ab483d882285d7032c01687ab0f5e2cf43d68b3f05d61b443678ad7166e07f409d80c885d7032c016809f03d21ebc3d58b3d0f5a2cfc175897f0d42281406485a9072e07f456b834903b642f2350c0cb005a1eac3d68b3f0f622ce405b8a8f0cce41c468042eb8f561eb459f87b116720bac0fe8a8f0cce0c2468042eb8f621eac59c84bd0562077c065809f03d21ebc59e87ad167e1e8456b8391069221344d482eb106220cc3e487cb0fc62104400810907be21843508a0490c303343d787ad0f560ff40d6812f21c21bcc52b81bb1861213e3d088af0e5d21363d787ab167a15041a487ad167e0e440ef81e905d620c43e487ef02d11ece32c8ff08d530c24017820a81971ebc3d58b3d0f5a2cfc3d88b390f662b5c42686a903fa032c5478a050cce340409d86cf166d1aa63d587af167a1eb459f86cd0f621ebc32687ab109a1ecc56b86a905ee327a426c7ab0f660c2456b40cb8f561ecc56b87ad167e1ec459c860907fa0fec0fe820104a22a3c09180cb12fd1ede3d887af0c5e08f432647b38f5e1eac59e87ad167e1ec41fb83e905c61b443d98d01204a1bb464b86110d6a1934682823d0d4f1a9c63a47b38f561eb459f87b10cc22ce2354c2c907ee0fa4317862b18f23454353c33d0a730c5403944b98ffe23243f744b58f9a226a213c02504f5032e0d1826b0cce029c0658bce854f1ec43d7864d010a192a0dec89d10c106a629c86ec80e71eac3d88b07084e2b9c25c87af16161eb458680731512199c3d082ab0d5a22643e587f1035226941a781dd0a7a05a2039c7ab0352269403987af1616109c57387ad161a23d430483fd07f60fdc1f881bd0da22b4c25a8ae90d4e09ec09e813b054e0054061805300ca048453d804921cd1a9e3d887af03fa194a153c7ab0f622c1c3d68b0d0cca2e843d78b0b084e2b9c0d489a5069e14f425c87a107f60fa435486ad0d4e0a9c15782b10cde2a9c53d8973048e043c15146a983ba1ecc44c44b58f561ebc58581a9134a0d3c0ee842715ce14f43d88b070d5212c405d8973056212d43f287b38f961fc40b544b18c1217fc23a41bd8f5606a44d284b10f622c1c3d68b0d0c1217fc680866515d21aa40de84748d531eac0d489a5084e2b9c0298061220a25ca0d4c0730f561ebc585842715ce14f43d68b0d0f420fec1f887b30d5204d40978ad313d20e441a4872f035222bc13d87c903d24372354c0730f561ebc58587ad0d522c323d9c4b100e61eac3d88b070f5e2c2c3d68b0d1512199c68086a98da204d456944b180e61eac3d88b070f5e109c57384b90f5a2c343d086cb0c96184437684b115120aac33383950d5a225c3e488c70eea16a409d89e889631ebc3d687b1084e192c30886ed0c5e194c36580730f56) (ReplayFast.packedGroup 6 0x109410d87ad0f5624543d783fd0c120fec25b8441024226340c981a7029a052c586871b11922eb407e8a3b17b5069e4578425096e11041fb83fb10821eb43d58a71096e109430483fb07fa1104090898d01aa2d6c211821b02ca034c56682190685064e45783f707f6109425b84410f561eb44d6860907fa04844c6850f109e017c5438257041a04f41f885ff0c0a1404458830b059203f43d78b790a820d3c0ef821b0bf20fa41978169161a05743f687f103aa2354459817b106a200418c83d5075a069c59581931429143e3d687ab0f5e2de44d68541069e109425b844100e218241fd83fd0242263425e82b103be18b420b821b0f4217e41f484d30a4a43c40b48b6d02be1fb43fa81d511aa222443d889f0a1e1aac2df866f16e2161c25448b18f561eb456f89ad0f5e2de43d08b630daa1f22457c21b0f5a1eac48a9042909f2e5c09e8ba90f5a1eac30285ff173e14042798b62909b0d3411a44b7884a1ec43d7862d0c95109621287ab0f5a086c25b4425884a00bc45848238f5a1eac25bc915002910963d687ab04360f6e48a8a568437010402787ab0f5a18241fd83fd024226341ed87b10f5e17e41f48653096e12ac212821b054510963d687ab16b601c4566867510450f6e1ed84250fc701043048605088d1ab65cd80fd178d0f6e3d587ad0fc626343d883fb07d22d6c356804d10460a8c31483da90471eb43d58b5b0f622b3434f80d718051fa644487e88fc70ff430483fb205d1ab63d687ab00e20fec1f4866f0cea2b3402682a2835311d459f413da06e213441187e303521ab430285f907ee0fa409e86b5135104f63d687ab122a06a43d7813c909b06a435688fc9083095c1a1413182620052403c65f10071ad43ffc62b0c351ab62008a3b096119b62d48a890d5a1dd2258c4b10cd91f3e292815e8207040c06547cb8d6a29fc27786ea8f9307741a7854102d22b5c39746ad919e19a644488028a6b1ad430d4431880218b421843438f621ebc3e740ff81fe28444fe818b139903fe07f8a4d03022ca2155c6b903571004316861a829f189c5db410788021ae47ff4105a0fa1ab207fc18502fe29b2040c045002901c603880410f561ec4038802715f101c604087ab0f6218241fd83fd020e048c4c4810500e2284c489866d175203fc542805f135604ac47a8014820b1eac3d8807114261eb45bb87af16ea1b3c36887ca81ff1eac3d8860907f60ff40838123131204143d68b770f5e2dd407f8add0da2041c3368bd7019634042338cbc820b032c08387b10f562a5c334898a820719a45e740ff87f60fc40fe827a8103041c258407181021f243ff81030f561ec408383f107f601c413d8a970c1203fc48983fd014e2624837812281ff01c408387b10f560fec1f880cb04f62a5c33480ad179d01c608386090bfe11d408280ff0052032c03880810f921ffc08140718f621eac48980a9131201c400a410581fe094442641038f561ec43d68b77072e02162d4808481ff1eac3d8860907f60ff40838123131202043e487ff0f5a2ddc1cb85a90bfe02140548475055502160ed81aa81031eac3d881db0f5e2dd43f78081135615041a781688103041c3d587af0f6218241fe83fb010a2624091807f0102194a042c7ab0f5e1ec45ba80ff16d614d444088070f5a2ddc2d481db020e1e8404283d7068601cc0a5816f14de172c2f881c3020a04045c34085915e1eac3d8808515ba1ebc5ba80ff16d614d448987a115ea04c439586fb00e6053c00a40ff8f561ec40428add115e1ebc5ba87a102a601cc1a18af5026a2dfc5b040859082201c3f787ad0f561ec45bb839703b6041c3d78b750f4218241fe83fb06922ce44d5884f0bce14d45b5814d02a629bc03983b507be070c066811f131202143d887ab07b203fc0e1814d14dd02163d587b10f5e2dd4427853d166214d45b585e70fde2ce44d583491082201c3d68b77072e076c08387a1029a054c5378073076a0f7c0e182ad02062a140428b86909f1eac3d887af16ea0d243d68b770da2213a59cc34903b615040b44b3783ba16a45444821913a208225cc1dd09712bfe45987f0820f041c57f4b0b90860f7a3e7c62d0c991a563d787b10c120ff41fd812100e201bc32944b78f621ebc83243db8cb21a621cac6290c99041e3d587af0f622dd408389ab069e150404f87ad16ee0fdc1f8869507b60e5c1c8839514262b7454b81ad218e02dc0658989096e2c1c029805f150a439c0fe805110651a563d587af0f622dd408389ab069e15043d68b770f421a542d485a514262d8409d8add0da21f3c3974b0783ba05b40868ac78fe222cc3f247cf83ba22dc3e787f502d11f2e5b0813b15b91a563d587af0f622dd408389ab069e15040ee809f0f5a2ddc3d086090c0a17e41fe83fb0082011c027816902421fbc3f889890f921f2c3ff884311062a2450981ad21c229bc58385f10b9e172c5aa8b6b0956056c03983b507be111c1528ac70d2a192a583c7ab0f6218241fd83fd0242262430284bb088e2cc2083c09f0f5a1eac3d88b770f5e2dd43d0860907fa0fec57f81490082053c0a8804711ea29bc039871b16d6048450981d906860ed429a85cb0df626242d48397210643240838bac95ff00ac3d887ab15f3244c00a4af58f5a1eac3d88b770f5e2dd436786d116c204d456e4ae991aa))) (q (q (ReplayFast.packedGroup 6 0x12043f84b1799b62c5c68d4a89951231f2542c7650ff2184430787ad0f561d5c1c28557220231a45428c7c8ecb18ac3b24b1398d2120463b4afb8bf218243fc80cd0956184c30787ad0f56116c56b8abd15762adc54e873d1a2d2b5e5958afb19a11d963b28cd70ff2033430786090bfe17e41fd83e9163e346c31484ab054609a41bf8591211e2a6a561c7ad0f5617fc2fc8b49168e2b8c39f859106fe2c4a559c6eb1a152a26634850b18e12a166388c150076411a3b2c6050bf214bc3fc80cd0c26183c30485ff07f60fa456b9025163e18a425582a304ca09a413b837f158616448478b0316422d5c18682d715122cac3f889730eca31a466a828315391d963fc86050bf214bc2ff85910c120334255908f16062a1455987850eca040a595c47f0902331a590c61121192c7e308860f0f5a1eac8334ad78ff203341fd83e915ae2c6631482a2962f142c67d4ad78c0a17e429787f9019a184c30787b10f5e0ff430485ff07f60fdc134908706fe16448708ad7061a0b5c31484ab211e2c0c54484330ca6095c586c04116ae01ec0af4b038bf2182406684ab1a2633446738afd08fa2b8a544c5f90bfe164430487f9019a12ac84786110f5a1ebc3768a8918d2331c66a828308fe2a72544c5f90bfe1644302852f0ff212045428a8905062b7a57eccd10a1633ca56bc5f90bfe421c307826906fe1644302852f0ff21bec56b866f050631a45448c8095af17e42ff90870c1e09a41bf85910ff2033430486290956344c63b8cd1211e00e456b8afb88fa339a3fcc62f0ff12b06059827a8ff318b43fc4aa7954e44446134aa78ad2159461149cd939a303a484c90911fa1eb403989090e7e2c0a54bc7b10f5a01c45b7873f16451fe6308860f0f5a1eac54b8759070a03945f3862b0f56184430787ad0eb20e041c280e518c230540928c690eae155c1b386050bf20fdc1f4833d18fa18a455385850a5e31c428584df10de229402381650ff22b040dc8bbb012a0642553cc7718c20fa41fb833d024a31a430986090bf2128c636847b013a113c43388910ff606440dc804702ba03cc4c48014952f2a9c54b4af998ee33cc617900519ce00f457ac1271fde02744384ae38f5a1eac5a38b490e7a2d0256fc03d1fee3faa49fc7ad0f5624fc47e8b210e7a2c7a538ca71084129b65368856911f22944474add8ace2d02553c61307f60fdc0238015005e009c5534a898f562a2463b4ad799e641ac6174a9b8f621eac6878ced19f211ec2b28a9a950b17e42ff85910c221ebc3d68c811a3633ec61c803d0a16049c566908f08ee108442a88bd10da136c2778a84959b2b3487e8cee959f40c42274acd9902346c67d8c3919de00f42b3904695870fec1f8827b03fe00a45674ac18c2600541fd83f7004a00b4553c257159d2a163758a84954b0274551c56b089d2a5e3158a969537400455b493f8f5a1eac49f8b1c952f303c605862918061e1408180710cc22ffa4c4c02b07fa18241fd89888f8700343e1881892bb00f44ae49ad808e26b254ac3e907ee0cf43d68d1318ee343c64d8cf3062a142c0398afd0e7e1cf481e4a8998e230543c2850b0ad22d9a543d04304ad2a1668b861d1a1129fe1f483f7067a334466d8cd718d214e46444a7190ae29be3c28a6d914a223c33f4a5d862a04941b68cf68fe31ec43d587f11569293613e8cf6942b2bb437c8b4494271ec43d78b690df22bea508c74920f2137a4fec6130c22161c27649cd87d20fdc19e8c0317ce302c5f585398f0a14e24d6c1c502c926ae59d9054935307140d0498d8842262e0068855117a1ed24c4c075024525f645e90d492f30c5467b49658f0a19fa37dc7af0f561bea3f8cb490ce62d0a37dc7f10df61be437b8aa28df71eac3d787f100e61bec5614963808e071407c488d917a22324aecc19042d24fe5b2873f16cd24562818420922731d46828315192d24263d6807315c21cf457148fd8e861d0408148f591922d4439f8b4e91931eb43d58b1516321cf458b48b18ce2259406a8a2a915f0c3410b489995161cfc54a46758cee19d4038487b985e15ac689486192ba25f406e893e909f21044a180dd12c5210606a80d7145120d63d887ab14c229743398a2690471ebc3d581030d9a2d62400cb2f151a199c5964091949e25e2047c091001e023a0b6c1db069605b236fc6df0c351fd615e811e8fe32a948148ac08fdb05e40a247e787561dfa3b9c4c70b5a1832374c7a90d55143e37485b50ef912de3d6835d0dca1ce2212c3970ee50f6e02380f087ab076425780dd063317c448481c2835300bc104414b83b61e94553413d8d72101427e84ea82630d3c2a085f10fce05a2081c14b020600fc3d687ab07b5040e3d687ab0f5e2de41fe860907f60c64091898d03be04c44d6834f0a82040c45987f102d104c6304814b008e1eac3d683fb07fa0c64091898d027a1ebc5bc89150bfe04c456f8015025604cc50a8b630daa2f5c05481a8868709ec13041038f561eb430483fb07fa0c64091898d00e212f415881df029603343d086050bfe1f9444c810b221e018402f8b33150e11d42238b3f0206012c43081ff10450c663d687ab122a00ac00a80470295086e35e8758834f1ebc3d8864c82071eac3d68b3f153602ac081419397f608520a6c29104d1052e457814b17c604f43128c068297) (ReplayFast.packedGroup 6 0xa8c309860f07fa0fc4132826906fe438403d813315ae115c61590c7029618ac37d848119ad052e3d787f9019a0fa41fd82a304fe0abc30786130bf218242558ad708b61d9430887b10f5a1eac320814b01aa25ac4b488b10dee258427086cd1565052e3d7827f0f621eb43d587a1126a28c45158a2f144a26cc25e82b10b9a22c429e814b0d5612d4442427f945a03544b3413380f60ff43fc80cd0c1e18a41f483fb054609a41bf90e104ca2c7c2fc860909560abc11686130bfe0fc4513827f0c5619040998c7d186a2ac42c980390426026422b8819218e21f44ef87c102fa00342068cc084ff01ec58f87f9019a18a41f483fb05461ee203dc3fd0ff20334307862907d20fec151826906fe438413285f90c1212ac30987b10f5e1eb43d583f100f62b5c58980d701ba19d422b828104fe2e046688c2b218e11e44a48923128a252c4a383970df61be449c82d720fe0d2449b407b8ff218a403d862b12a731f41418d0e80f70ff43fc80cd0c1e18a41f483fb054609a41bf90e104ca2c7c2fc860909561d9430987af0f5617fc1f881330b26115c61590c700f60b5c41c887b0dee26042708a8290f7298406989869073297c069898480f71fe4066862907d20fec151860f04ca184c134837f07fa4384157861107ee0b74873804116ae01ec0ae41338c52183c3fc80cd07d20fec15182650eca0abc309861107ee13b4275813302b620d600a81ff004e095a099c3fd0ff20334307862907d20fec151826906fe438413282af0c2618441fb82dd21ce01045ab813302b9208e3d787ab1046409c03948238dee1bf457847b98bf218243fc80cd09561ebc55c87a1062220d456187b9156a0b5c0a98a9d0f9226823dcc7ad0f562af455d8aa915861cfc640895d19b51da61fe860907f60484012811e855f18bc15747298f720032157c7f9019a0fec1f48b19055d0d364a9895c855f18b415788230ed20abc30782690eca1fe406686130f621ebc3d687ab0c1217e401c90f3069a440431484ab062e2b5c55e8abb0c56194c66b8d1b19da10cc39e809b20c10d363fc8769055e03343d887af0f5a1eac3d086090bf20b2431484ab0c56194c37d8cd70866120455e8ab9157629d456f83b7069a0c6c41c884b0d9a22e43944769855e1da4411c62b18f91da615787f905061bee314902a855f18b441186f50ff203343d586090bf20fdc1f482af0c5212ac63b8b13157a0c443c2833d163e3202157c8230dea183c13487650ff2033430986090bf20fdc1f482af067a440431484ab06222b5c18bc58708b50abe3b2860f21e61fe401c882304ca09a406686130c221ec43d787ad07fa18242ff85f906fe43843148653095610cc157830d05ae085c376881915f621f42c9885b08ae0c5c2818b2d083e31243128cd4862f1d9430986110c0a13a4871804112e10abe2fc86090ff2033425587650c1e43cc30986110f5e1eb43d586fb055e0c4456b848108b6336c27087850dd6040c5658abf0d9e3352188c83515410abe37d85030bf218243fc80cd09561d9430790f30072184c30887af0f5a1eac5c08cd11a26107c42a885b117a21f4431881910f6085c109845b062e0c4427086eb1a1620d423c82af0df2040c3678abe855f1ec43d787ad158a2b241578768906b1ebc3d58abd0df22ae2411c60f04d21d943fc80cd0f621ebc30485f90c5218b432984ab086620d44fe8c6918ee2c4c01d841d10aa22f44318a39070a32043c28823206e31e251cc7f90c22183c3d687ab07e20fa41c38c150eae28e404c8557089e31b24fec6f507d20fdc19e87af0f62194c219862d0c520d9c3b287f90c22183c3d6803921e60a0c8808a7f19360c544fe8503083e215445e8827059e0b8c37681a91a160ba462949fd80e61d942fc86090ff2033425587af13fa2b5c57689538dee2bc241ac62d0bf218243fc80cd0c5212ac307826904ca184c3d583fd07f62c7c1bf90e112a631dc5898c81106a1e14069898702422bf45ab495387fa1fe4066860f04d20dfc8708765163e1ebc3d88653086618b42fc86090c5212ac13286130c221eb41f8803905062e046688d13165e140c20f8855117a218c43d845708b630ac86384e10dd6342c4a982d71507054c0a1495384fe0a0414187b10f5e1eb44a987271506035c06e8479129225143b4c76920fd2a0e3d687ab15062bcc3678aea9507083c37c8a8290f730bc04c8ad719ce21ec2274b2f8ff203343b28b1f0bf2182425586130c22183c2ff84ed0b26115c65c90eb165b18242ff8b2b84ee11d251cc7650c22183c3d687ab0b0a1d5a50ec4210e022164453c891114d230644888c092e30054099815e92a7254c1078a3901a625c24a9ca1d01a6254a57ec3fd0c120fec059811e8ecb18b43b24ac38f5e1eac55e86f7157129662c580e48ecb18bc3b2498194b2034c4c04a15942a2d22542cafd1a1d26ae2fc85ff0b22181429787b10f5e1eac13e89ab162e2a9c5a68b4b16a21bdc3398d0e93571fc45618d128ecb18ac3fc80cd07d20fec31482a30bf21824255876507ee0cf4302852f0c1e1ebc3d687ab04d20d9c5428a7f16422a545448b1709020a0c37d8abd15722aec6508cf90e7a04a44d54a858c1e1fe406683e907f618a415182690eca0e14542910116252c8606683e907f60a8c2fc8609095618142978a7f152a)) (q (ReplayFast.packedGroup 6 0x181429787f91a262c5c49c87f08ff317fc2fc858d069a09fc1f483fb0546182425586050a5e22c454d8b030ff1252e13e807b08ee41621a6c34d120f100c03d87b10f5e069c32588fd8c1214e6302807d80fa111a1a6c27f00f618242fc83f107d2128c1a688c9029a0cbc4818386869b17fc2fc858d0c1209fc25186050a5e0fdc1f48907152a0cf429c8c811946346c18a834c8a730fa41fb833d11fa252c23d8ced0a72323a4a5c6050bf214bc3b289ad2201241e2ff85f90b1a09fc06687f91162252c1bf89a8916317fc2fc858d0c1209fc25186050a5e23f4458893f08f61d941bf8906927f33b42858cde920f182413f85f9094601ec4d590588ff317fc2fc858d0c0a14bc13f8d1319e62a14673893f0aca0dfc48387f892d30a4402480f892cf100c22d819701f10a0603d87af0f560a024a9c65d128d252e30485f9094633bc87e85f90bfe163c302852f19de33ec58b8add18712526304827f0bf2128c03d860507ee0fa463b8c7d18da320423d865d02960cf4411852f080a251e361861a9047208c3d787ab1429251601d901890d31d24850886892732b5c23d8bf6926f01dc09149358076120482e49058c1209fc2fc84a30e760fc41f48ae3127e2b5c23d838717ee240e148896291fb17fc2fc873b0b1a18142978a8918da11ec57147bd8f7a003247ac04d02c923261488049045504ae30285f90a5e1cec03d83fd0bfe1634026832f045605940b1829121c20dfc0cf82e102564342458c5ff0bf21cec2c687ab15c624fc23d837f19da2a9c3c28b6690f70dfc2c8485b8522012430d82d904550d360398d130f621ebc30485f9094633bc57790fd069920d610680e51599206e13e89628ff309fc5428c0315f2011c3f1c01700291f864c4870f82ba1c3c0af421b8f5a1eac10d47c186ce40f23dcc5ff0bf21cec2c6860904fe128c3b28ad708f6323c5fb89a90bfe17e439d858d0f562a9c6118a9706da19c45944765919223f43b247b38f5a1eac48089030e7a24123b2c7ad0f5623d237dc0fd01bd09fe03d87b30f561ec432c869b0532182434c85f9094a09fc20186fb10061b3a03ec04100f91bee32c87ab00f61ec434c84770d3609f414c86090bf2129413f86ab08061bce40190028d5b401c413427f8c121eac03d87b10cb21a642fc869b0532129420187b30d5a1bec03d87b30d5a31a43d587b10cb21a6c14c8be7007609fc30486990bf2129420184770f5a31c4544842110aa22f4413886d0eca318409484df09b6155c27786f3070a1d72379cc7118c204a403d87af0f5a320447e82d305c61bcc364861a8ecb1eac03d87b10cb21a6434d82990f661ab42fc8609094a100c30d86bb0d9d1bee03d861b0d721b3e63a861d18f11ab613f86090f5601ec3d886590d3217e434d8299094a09f423b87b307ee0fa482086cf067a1b6c3558bf319ae336c6448315042e2064409887d117a1f8443988270df6161c484836719ee0b3c00580e101be06e409e81a7033633540d682e90d5a094462446fb862a01cc3d787ad199604a457b88fd0e7e137c37b8b088db71eb43d5838514b21d72367c07b0f561ec432c869b0532410413f86090d3217e4252840304fa11dc3d7860502960dfc133864d0c36416411686bb0d8e335c66d8cd5199614bc1098819103621f441e887311561b6c16d830d0d9e18744b946cf8f5a24fc380855709ae1b543678ada8db707f43128c48869308b4109427f8c121eac03d87b10cb21a642fc869b05321294201827d08ee1ecc3d787ad0bfe0fc41f4827f06921b6c40186fb18c230546388c791fda14f435e83871902164437cc36d0df11bee3d787ad0bfe17e407291010b221aac66d8c89183e3354665836d1fda1be62b48b2516762c9a355c07b20b10d2613f807b0f561ec432c869b0532182434c85f9094a100c23b87b30f5e0d245f38c6918c2305401d81250132192c219841d10aa22f43da800d002e1f8c00a434984fe01ec3d587b10cb21a6c14c827d0d3211dc820905901ca0d2234ac56909b919d6186850312b91906201853d80f6186a1a4ccd719b6322452e8c1e84ff18243d5807b0f62196434c85f90d360a64252840304fe1b1c30d4311a12a085a157c87d0fc109fe03d87af0f5609fc140c6c106661c6213fc6090f5601ec3d886590d3217e434d8299094a100c1fe90e10f5e181429781a7161a111c32541a780f6069a0a5c7ad0f5641a2099c5691fdd01ee316862f00f61d943fc80cd0c26183c30485f907f60fa431484ab054609a40998ad716260c5c88041338c1e1fe406683e907f618a4151826904ca17e430484ab00f60abc3b286130c220fdc3158133062e0e1453f803b04fe052c0cb84ed02ae20d213fc62b0ff203341f483fb05460abc11687ad0f56254c63e8ced1a362af455d821301361cf440d844f107a21aa0a5c7f900760fa403d83f70c560cf406683fb05460abc11687b10f5e1eac1fe86090622208c210885b10fa20640a58251024209fa0a5c3e900f60fdc315833d0ff203341fd82a306220abc11687b10f5e1eac12b814b04ff21ec41c86f915de085463b414b855e1fe406686130d2a01dc00a413387d201ec1fb862b067a183c3fc80cd07f618a415182690bf21824255910118d231f401d8a391046405a03dc62f0c5a18a42fc86090ff2033425583e907f6) (ReplayFast.packedGroup 6 0x1f6c057483f880218cc86c43d587720f5241ec16f028120e644388da906f013c200897e906b25f40ec466d807619b2419c1ad033d20be2008812904b1194225482385aa1fec435481f8ace3fba409c04f002919b623e842083bb1c0c26f87830aae1d82098c1dd0261076e0ed866c84df1e94137416d8a7605b23f6c0270fd91f263d387c8884b1e94212480b86b242c2397c7a70e5d1cb63d3872c8f1b1e8c3c6478f8f461e3a3c5c7a30f151cae3d3872a821b077c086410983be04220b4c1dd02d105ae0ee816a8ee31e943b847758f4a1dd23fec8891015003641e800c8ff720f441747d9907a1f623fcc87d0ff91f5e43e87d68feb22cc43c47f19166217a3f3c8b3106d1f8644887fa8fb722943ed47d5917a1f522f8c88b0be11f1644285f08f73220c2f847b5910217c23d9c87f0be10f7e42383de8f4321141ef400d8f8a00320ecc7b5001907060ec81c08217077c08541c383b2070a287c7ad0a1d1e7e3d687e68f3b079c3fa479b8f52443a3ccc04f21e11e062a590e28eff0d64873477d805a41da3bdc359216d1da601790aa8247079c091411d83ce0472090c1e70241047e0f3811e836f078c0db44578806115a359c7b10d6513a620284e889cf1014273442f880210ba215c401085510b6200842c89d7101427544ed880a13b222dc40308b5116620184588ecb1eb43c047398f561e7a387c7af0e7107560f081d48df31eac3ce46f38f561e6a36dc7ab0f311b3e3d6877e8d571eb43be46418f5a1dea2adc3a7218d14f602089a48a7308cc1ef88430a1b22cc40f44ad87be17c48678848894f18847e043fd907e0f7a1a6c3df10962122153c1c501e50a06319849f04ff012c872421b89de155c26e41ed821e03c2095c50b0aca04ac0038009034f113c0a5d0a309bd04ae28585650256002c82e412b8a16159480c410382522dca072c4ad0bee129a065c503135901c603d87af0f6219343258071080a23f203ec6b90c3501ce46a882480e31eb43d585ff0bf201c432e80730d7a086c3ab83850c82163a039c0cb0c0a17e429780710cba052c13f860907ee0fa419e807d19a2322466b8c69062a039403986db0946208c58286710dee284a03ec0710cba052c1f483f7067a18142fc852f04fe182403e8403020612ac22d8a5918ee31f45f384811045040e03e840300e219740a583e907ee0cf430285f90a5e01ec3d887af135a039460a8a8918e2040c2ab8fef10da22f442a864b0c9a186c21986b7083e31e401b86251722094461e41038cba1eb43d587570d6e1b3a03ec0710cba052c1f483f7067a18142fc852f0e7609fc1fd8949106a0e1413489ad054501c603e80710206100c32f86f2820701c403e8cdb199609fc30485ff0bf2128c663858d0aca09fc6688cdb020604ac37941038f621eac3d989110ce2242a038c07d04fe336c6688cd70f0a01c40818661199d064e01e8192825701ec3d787b10c9a192c30b88fc80fb182403e807b0f5e1ec4326864b0c2e14e203ec07d01971edc03d87b10f5e1934123883280fb09fc0d38d13190201f4607848110f501f60d38c8101960a0403e81ed129604aa0d3c0cb050201f4201880304fe18242ff85f907f60fdc1f482a709560a8c22b845b04d2099461585570b220d9c0cb81a7216e0d341fe848120c50ff63d783fd18e22f9c6308c7902522a745a98b3b10710ff63d786ab05062d4c60386cd0db22b621a6c403100609fc7fe42a780fa100c065807b0f621ebc1fd83f7008e0d340e2853d0e1e19341538a86869b032c140807d03da11dc20188030f5e1eb42ff85f907e20fa42c8838704d209f43558c7118c231e460a81290df107b6023840307fa18242ff85f907f6115c22d8591038a00540d380f3016a24da095c04708060fc41f48269070e071432080150fc20f6a03ec27f03da01f46898c81181e24e443d407d84fe07b42ff85f90b1a182425180cb050201ec3d887af0c0a04ac49c87b30c9601f432641ed8c1209fc2fc84a301960a041f883e903da320467790fd0d5609f41348963070d07b60658281008e182413f85f9094601ec3d887af0c0a0fc41f4812b0f720e1c0e280f30c9619340418446825701ec3d887af18ee326c6798ce7007a04a42b2812b0a06137c43688bd10aa3fe2095c12900f61ec43d787ab0e2e1c6c35a830d0c9a342c11682151032204c43e88bd10e6209c26e86dd05a1032e1a687f90256241c2fc860904fe12ac302852f116224e40658cfb1946346c58b8cef181e04a441187f111fe00ec04d821f0fc62632065c27f116224e42ff85f90b1a1edc30484ab0c0a14bc48287650f6624fc02680150ed225cc0658cf918b62a6c2b2825904322a440f68a8081971eac3d086090bfe1e14285850d0a0e040c0388b51130e2df42ad84bd0be2221444e889b221e199423680ca92e71da4026807b104608a467c8c0b048e00ac2b28bad17b603f44c1412b8ff21edc2fc860904fe0d3425585ff07f60fc4095840308ae116c2c8837f04ce09ec05e9112825717e4304827f0956181429788b1025624e468d832f104522c62ff85f90b1a18142978d0f1606300a3fcc5f904fe0d34302852f0ff22a544e68b2109022a2443dc2830d551fe61a6827f07d20fec15185f90c1212ac2ff87f90806116c43d82688ff30d3413f83e907f60a8c2fc86090956)))) (q (q (q (ReplayFast.packedGroup 6 0x1162510c2bd1581287e3e18214940b048c4ebc2b704c926ae32a862921b117be2f585ed0bde1cfc1d98ab29343149c35f84e892af17741e587130de5242632f826904ca0e6c15e827a91ff0ea4367487390e602a4056895690e7275c055892a90170b1409147b78d061aca31ec6b30d9e18f432a87aba1b21d923b9c1b30dc300ac09f46a7809e14b487246998dc20e9430d86550d9d183635e908a8c1309941e082668c0b16b42d984ea8bff032406182bd024101c60388a9a8bf301c44d5457b80e221ca258c07111fd0ffe03889a087f701c42bd43f180e21dca1f4c07110150bae03890da84df01c4306426d80e20ffa03dc025008e05dc37b4071a09601c403d826f0806411435b904c83ff00ec20e40af8aae11dc22d407184de01c44848615080601ec2ff85f9015e124c025908f08ae10b43d58591201e071458180b501e502be13789090c2a0fec1f480af00e21a64151826508060fc40279043147609ea057c07100a209bc20180151212185405783f100e2014403d8265044e0fec0ff8a04815f0bac48480af0d761812057c0af05d6242435a8604815f01c402880af04de242420180150d9209bc48486150c1217fc1fd83f107d200bc015827b08ea099c5978386815f01c4028826f0806005417582910f6e00ac81b86a70d3212c45848a1f015e300c64d809302522cf465c40af8d32242481b8a1f0d4e1e146058ca118b604a41368093004e2be45d68467015d287e5778cf2940b00ac13d4a03968a29aa489c18113f52426137840300f6426a46ccaad155e1cf4555483191b21ba234cc26f0cae1a62353c6a71a110fde249845a84df09bc1fb807b00e2100482286b70c091f2e2e883bd21bd09be1fb826f0d4d1f0635e90448f63234c3c747af940629540bf8b108f5b26c45108185143d1bde08780888d4f187c662445f8cba0e1413342eb85d61edc62843f787ee20c2137c3f704de117c80446058c3e187465e445f8c3e09ba1fbc07108022d2c821426f8e7601c45a487af0bfe17e45a8858d19e2159441887b704de409464b8a050f96341448986a71602242437b87c084df07a45a48cf10aca17fc39d85f90b1a32d4304846d0f621eb43028d010a0213cc59a8b5f16ba118c22f83f704de09dc5494b51996a188c81b8d008f9701ec3d787ad0f952d362b590509697013c0384af38cba2bca5a4ccab19c52d1e296833c968b2c9c0bf8a0e88c3149427643f787f60fdc1f883e9207e11945e18461207d2d0e197815c968301441144b3f835a032259eccfd005600bc0138bd318a62e94233826d015d2cee01581ad028d2ce6026822696671e145084b31807e2a82597c58708b12cb63b784ac965311f401d8c9321fd2c86028842e908702744214b1f84ee00b41034b1780522c5a37fc7850dfd2c6618a895c962f08ec1034b138a060c34586c47712b92a660948a9894ff08b453f47aba1ca1394847469980f61ec43d584910d312c0e20186090bfe17e41fd845b0b22403c0e28b0301e52c265e9878517b52c1614180390425295e0228a56960701e40914afda2161ed257dc199016203c257cc6b70d6a33143c28cc095e70e141344af1812602ba577ccf90f0a33ea576c37f04d12bae07884a891b312d446c4ae384762b7602182268f731a5c39c43dd83be1f143dc87cd15fe042c1ee816a95b70e740db4ad98b56164a56bc6c505ee0b7a15cc2b90d652b36028822a95970f340ea4ac997da2fbc3064ac58d8616242754ac39316107255fc4330c9d2af607c80f3056e048a55dc7230e012ae623d844a8d5b1ab41684ab58bc2128a543c129150d2ace3b8910b21a528561288441142a081c21682bf12712ac632a9056955316244be4aa788ee1a8a550c40500292a76184820895370e8415983fe952f00bc1034a958c6610b24c4c7610eb216bc4c44a89979a2f2c1ff4a87862a0b42542c46508c2376a541c46508c2374a540c2bf0d6529fe171820894eb187c7bc4a61914e205a516c62f1459297e0ae85490a5d2976186821494b3142c4584a398c3e28c630e8f94945f18747904a2d847a089a38fc71f0f1d28ae17c82dc944f093c512c2ff0411285612884410c9d284e18682d493fb00746a549cd804a00524d5c5250f3210bc26089aa929700dc4a549ab885e25f421f857a934b40d43de49a18d8613ac27485130af526261d28764930f0d5c3874507891210f42164437886e141c458498589f613aa4c0c5570a0625f22bdc56f0af618324bec6c309d9044608880c092e718bc12283250451252e0198e0c929311ec8448ff2927f1324359493989861aca49bc44f1223428c26e490b8c3a3852483c037083d2416120822691ff066c0f181b10c191f6e2b387da91fb21c426d475d8c3e3b5a3adc75d0c2a1d6a46ac3db098a128a45ec1ad03311ff63fe83de9167187c70548b1807a107a452c64f0c960d8444ec5470e1d226e0198d629123187c757488b82de009c04648898046006c6b1488585d20b42441c7010dfe1e8c1db88390f1d220601d847d202e112a43fc0331ff521f67fd882d05a121ee435844a90f307141ed48738d6e19543b0875f0f2e1de41ff485f8996048242ac5550289212e181820a909304a475e48478f061a8a422c50308ee4392421c567085a10bc23b85030fb7113c851881e815f00cc07e80190e52) (ReplayFast.packedGroup 6 0xa8c285905d12c2278406880a117612c4e58980c709a602540498bdf0b162cf43644bc183ce07845ec809318c23022564c0d90c0e0fd438781e703c61df45e08ac918aa32ea5e0c1e703c61df430383f503c2182c1fc8c7917822be45e8844704ae1acc32940d98806200c31580d90c352b2630083ef018e134c30385010bf60fd40f1860b03ca188c564809918362cf46474c859912321206cc557018e1b0430085fb09a61af42c88c9701b1326e64e86231905325e26986070c02079c0f1850107de0fd40f2877d191f0c2c0a14c898c4631563138c54990b32ec3128c4281b31a9c06c4c758c4e2f8206cc0d903c20794026833b02b9036e5e2809317e103660f381e101b22f140498c6117e103660f381e101b22ee40498c6117c903660f081e317aa03641b3819881b31b0463e86bd0c56002c63a80cf180a3034642830d05aa20b441486d3117e137436b8746819f079c0f080d901b6033c4a04c8584fa1af40f081e50016001c60681610a061c3482e86a3180219dc5084c758d8231f40f081e50016001c63a8cf719030c340b04c7d977a024c5f44c758c56002c00385030e0a137c43690071fea107c1098c53886608b43284bd583ce07846304bc183ce078480a4b1397aa188c5e040c7962618ac063865f0806314c63a8c7799ea188c6564c759626031c638c65f0806200a051c1e703c6028c4bb80a113fd2f460f381e118ed2c4e63880c707ea079c0f083ef07f20f9c5898099012a2ec45448c7915f216145ee8c7517a231de14c849901ed31d65dc8bc517b2011c0f381e103ca03c4079827d08ee259444a87c71fd62fd6186815c962731c406381e703c207945fa809318ea31e457c8c770b0e3074609804707b60574079827d1626057a63bcc2519922cf41fa83e7067a31da63cc1e703c2012c24980f298ef181c2fd81e103ca105c297816098eb2fe42c38bde98e3079c0f1877d18da313e313861f189d31b6621862119612fd61fa83ef07f20f9c544858717652f2660e84391715031e06381e703c631b45fa8093179131b6063809701362ec40f381e30efa31a65f0862117f9319601580c2818f079c0f080c705320f6a063c5fb03ce078430580c70946318602380f2818f31941fa81e703c20fbc1fc83e7009603c46308097013a031c3e78a88818f079c0f081e30efa031c12c8199187d30ee61d862718c53196305860108d9318666e87cf83c207943e74bc997921df4625862119c1316e39886ec98a71afc30d4c518c4e31320a7c02b029d30fe61f8c1a98932bfc5854c45872e1dc261fc627182130f63138b8c94f31cc432849a38d760b720a7cbc107ea0fbc1fc83e7005e053a052c1e703ca29e44d1805f12d9028e0f381e3014602944954bcd898a2f3261cc35906a208a261ac441008a10b2618c087011a133c3ce4c2f807611f44c64c2b856212f43744ac7869e15040b58ac70215309e2028401184715142974c1f81a60ee40e1472b869e1caa60ac04102c91a560938694981f185430782f5845608a416e82e107820ad41ac82f504d9302e2a58543085d143e1d2850e980f124c22b4c038c5e193a5ffc63921752fde32b849908ad2fce026833504552fbe11483c706a201c25f5c27704cd2f9e2d786ce97c713140914201801e08041134bd784e22f5a5edc26704d209d4138828f04d92dd6317823d06ba0d5c5ba820897af09d4317823d04b228b4112800f077e08241a8826c972f09dc5cb4bd386ae09b25e7c62b0f812e5e13282670c122e5a47fc5b911fd2f3615b80eb023d2f2e2f98474978f175c3a886f2977f197c5ddc3cf078a09a25a4c65f078e2d225dbc3cf0f712eb63ad87610d6e1d9247fc8ff0d9e0e7c13345e18bc20f2c3794ba98cbe115c847842d21ca0fc62e983f09737177c5654b97805a09dc58f8b81172e082a49bc565126d2bf657e8770942b003c1338265040e082c5c883991735141e316802904a2011450a82070116141c24f879c972f0e645cb4ba58cb209925d0c385033d2e7e32f8b5504ca2e6e1e08b97856a09b25c8c20b06b2081a5c3c029049a08225c0c277005a2c7c1ac820a96ff177c0ea4b79805208ec5bc4b7d809218d414f822a96f3081c1d0820896ef08f4317820716eb003c1144b7380a24392239c56509bd11be23985fd08dd2dc62f086f88f7317843dc4b6f86be0572566c63b1599069e2b281a696c30a4402486590c6a2d840a64b6d8a161f6a5b5c2690736099256ec24715b90fc62a283f096d311fc2274b6786ea099a5b2c65f16c718ec028826916c3089c13283bf16bf0d4c5a94b5d84d22d4c1324b5b81ca01442f180e5095218ec2608159085d2d6623f87dd889e1f740704aaf8cb20a4c31a8aaf07860994026822b044e0c945a94aaf8cb22aba5aac65f04cd2d4e15d839b04d92d461a9826c969708f4317865096930efc1344af980922be259ac1e703ca010c0148b34968707840f28b42967b07840f1837f03312cd611d80869623079c0f08af8961300bc0f181e5214d2c0e1c0859095f30a4407846a78c6e1a9a577c1e703c62be4060802d15dd2c065808be901262be45de4b0183ce07841ed825903ce07840f18aef0efa2ef404a8199182d2be613b8aef99062b063138c3e95671b1c2744aaf852609a2556c5431537176c1374a938c621e4c38b4a558b0a)) (q (ReplayFast.packedGroup 6 0x78c0f28a4512ea2c9c4fa89a7164a1e942d4834f0a821cb445a88b7096a30ac5918687162a173c259888687bb18041f7873b0d9e079c0f081e30c16079407f87a30e7e1cf45228975164e27d44d385d10b5214e436682a905620ab41528899164629f446c8a810c8a191c3458b25161e2c542a08061097603541ee46cd83c627d430083ef0e761b3c59385a9072e078452285d1077a07944d381e712ea1e8c0eb8743069a22e43d08b230d9a2c943218b0f097614fc25646cd8c020fbc39d86cf164e07944d385410d9a1cba3d0c1d7069a22840f38c2b12e91d0e0f08a450ba207944d381e712ea1e8c0eb834b069e29f45928645164612f432486e9161e227c29f88868a7318041f7873b0d9e07840f180ff0e7e1cf44fa8b270b5229142e883bd03ca269c0f389750f4617ec0eb860b07f219bc3598b230ce612f433888d9162a14e425184a9019a1d0c18c41c3900a070a3a1c5370a7e2c742118b0e8217042c3e687a08a7318041f7873b0d9e1cfc39e860b07f219bc3598b2303ce25d415886730f0a078452281e313ea05f459383970ba20ef40f289a70f46075c1f387430546083429c8a7d04322b841a083fd15d20c7229cc2b100be0d2c29c47438cde079c4ba860b07f21acc59182b103c627d41cb81e5134e078452281d7019a31e4148874315c219846668d0318e600f467b833319291d0e1a087fd03851cfe0f081e30e861cfc501473d83c2078c39e89139226292a434c09d06da15ac551878510d1335e650803d10ba107266acc0b04dd33461e78693054618e439c4ccf856609ea665c6590d39331e2d881b6998b1bcc4d587389983197c22b4cbd857a048a65dc54f0a0132e604c8125001932d632c829904d132c609490fa995721d426f4ca3a1ee0fc454a4ca1807a00323edc09d0fb51f7623f82830fb9130621784c121c9327e22c84bf08b53276019847f159d325e435844e96a30dfc01782f705b60b7c30a8aed04ce082415983c704ea2d42644c37f16a931f62f286f298db00a48054c6588060c5c2c38c618c2a13b262ac295051209b25afc6eb06ba1bc25a6c2df06a20b82556c3bf04162d7c104497d813a11ec5a68ff28c0b12fc36186050d8625f455684ea959313dc28b84e693c3009c5ab44d98cae116a22ac0252015114626e90790e8d031e32f83e106fa2efc5d640a18c02078c0f085fb018e134c050858f01b716341c28198814708f432740a1818e079c0f081e303ca155c050845508a2036c05184ef18ca136404989e11592036459e8be9027e0b8c0cc8367153127860508557018e078c0f3845118ca003c56489e089b313bc23b800b000e13640f081e50016001c281850b02c22f64186833b06662ee45de84dd10da21d47fa87fb1783085c16a8b4784fa0d9c13449e183c2078c0f280d9167a066463e836713c1028e0518ac981b6028423b80c703c2079400580070aae2f0460040a3968e036c20b80a108a2181c0f381e30c162b240618025088e028c636843918792f460f081e5001e057a26cc421188213625a3c0db0142114423b8403018e155c5a38ac917a2403a600c403201d2f460f081e50016001c5e0c00f12d641725a3c1e703c600b40614ac98142036c23b80c70aae07840f2800b000e2b2418681611627140c82e4ac981b2078c0f0819906ce2cf463e81e5207a140c0af89e5801e050206dc0c713ca2b2458080d9167a31f406d805103c2078c0f2800b0aae06641b38b13028613bc26e88750ff62fd416a4b1381b2078c0f0819906ce2cf463e81e500160b8c169882d0da625ac26f4b0183ce078457c4ac98142114456449e593ca02842288455180e2b2406c8b3d12f12796050845113ca2b260f381e318c9279663380a103ce07840f180db178a025460e8b3d190e06641b383db03c20794005800704fa03b45fa8cf692f30fd40f083e703ca013c0ae8b4702bd036606c809301322eca06ccbb1012a2f7a068c79321f1028632f80a08147028c0a740a181b2031c26986070bf607840f280cf061a031c06c80a101a2100c26986070bf60fd40f0860107f20f9c0f289e512f216444d590d90c5e18b419e852f02be011c151908692f3078c0f081e50aae06644bc82d70dc125e61b383f503c20f9c0f2833d120601345f4897902bd279630085fb018e134c20181e103c607942ab89e50c5e013419790d902be1644281819906ce40f457749e5819a100c06384d307ea0fe41f3833d0d76186c31482a3167a17ec30090870b2125ae281815e819f05740b0804f0a5d02860f381e118c2031c2ab80cf0142024c04c8bd917662cf45de81e103c607940cc836712d62ee402689e182ba057c18689798a0640f24b5c00b000e25e2050c0cf018e17ec0f081e307ce155c5d88c09012a2f7c2c58b3d0de630345f4819906ce2784050800b000e25ac149897917c925ae1fc83e7054630043c28a110a06142c5b98bf08143079c0f186a318021e144f280a112d5033e06385fb07ce002c2ab827d019e2ec4604809517be162c1348265167a1bcc6068367160227843518c010f0a2844281850b21de2fc24f0c62f0c5a2f9408180da81a3079c0f080d104fa033c07b8961980a18745fe40d181b22b245e081e703c23184063840309a6181c2fd81e703c60fe41f3800b000e155c589861b0c5e18b4314852f01b6) (ReplayFast.packedGroup 6 0xeb61ef8ad302d10dae2d484bd0261042e0b6807311ee07944d381e313ea079c4ba81e1148a0c6c30383f503ae0fbc30083d702160d2c1a0834714fa2b8456a86450e122c8c07f84bd0ba20dac3b2870f0c922d1437a8b0f0b5214fc3e5436b83ca269c0f189f503c229140eb86cb0dce1b9458d8b450b4e14ec57e416d80e623dc0f08a450636078c1f7860b0c020fe43d487a30f4a2e0c59180ff168a1d2c35986850f55042e03984b507ae042c0f289a703c627d40f3897503c2291418d81d707de18041fc83df21a62c2c3f48ad30716442c2868b0f075a29f402f816d16360dac3b28b450c8616a42128235164607a425e8667021a2a2c04f827a875b01cc25a83d702160eb225ac8f703c229140f183bd076a03fc3848ae087af078c03989f503c229141f78601071e0e5c56a84b716890eb60f289a703ce25d40eb83df07161924587438b95a614fc3b5436b8d961b8c5a285a90ee1042e0f38975055a0ac453e8645164501ce18d81e703c2075c0f1873d00e605fc1c588eb1286042c2f385ed0bd614ec29b853f0a82298c5328a5314d20dac1b780ff075a0f5c1a682ad0562286c3238a6687af07841a5864914350eb630383f503c22374468878d0dea1c3c36586e30da10dbe30385fb07ea0f9c3838cc50e1d0dae0f088eb03c60eb41d98a370e1203fa085c1e100e605fc0f3894311d60e2c39e81d703c60dbc50d805f055a0d2c1eb80ff0216299c3d484bd06d60eb451b870914d22c1c1a582ad00be07840f183ef07f2027c05387ad02d609ec3f981e9104221321b5c34b06d5042e0f381e11286075c30583f90d661a1c2e68a5b01ee28a42598841075e2dec08543d78e7a0d2c0f381e102fe250c1c581d70f460ecc1b5436f83c201cc0bf81e7128623ac39e831b03ae078c1f786010e820dbc1eb8341069e0d1c51b8a691466191453384bd0e1203fc25a86f50e1629942e4878d11b6221c39f84b78dca1d9225ac1e103c605fc475870901fe079c4a184bd0716181c0eb84b7130e1cfc535875b0d9634643b888cd119e12d4443878918551c2630385fb07ce1c24662898686df01cc0bf81e111d60c6c0f1836f075e0eb41d98a29146e03fc10c85cd14ce1dec53586890d1e1e2c3d0c5fb07ea0f9c379833d0d8a1d7a3c5c7930cc2341a344c5fb07ce1a223bdc3ef0c021b3c3b6c2850ec91a2639c86f90d7a0f722e6c60b07f21a24359436f80e605fc3a081e703c2250c18d81d703c60fbc305860107f20dbc15282b11452299c3db86b30c8e19bc345868914a6296c07f8bad09761734367878f0e7e20e21b7c07302fe1d040f381e112860e2c39e81d716162bfc3b58a5306de192453446d18ee229aa1b7c07302fe078439e81e71286075c3a0838b16162bfc3b58a530c8e299c1fe883b069a234445c83ef0c020dbc3b286cb0e5d0dbe039838b02fe0c6c0f081e30e7e29ac21287710da2199c3658a330f5a1dec164836e8ed701840b5474183c21ea43d38a670c8a29a21d8c6e50dc6050a1b5c05f055a31240b5407383c601cc50781e30c020fbc36787650d6e239c14282a98cba1d82142c5fb07ce1d2c4018cc480e707840f189c50762079c497873d0c161d8c1c6836b141a0d3c2a087410eb601cc15482a5056227644f18a0b0d122a02039c7630eb615041a787a503c6079c49781e1138a17ec0eb83e7069a0ff445c88a100e61cb437a87390cde1dac83f8a0b0d0e1a2450389e301aa0a123a0c1e303c20c6c2fd83e71a0e1d0437980ff03c2078c4e285d10f4a079c49781d70f16282c15884bd069a12b445c876d0e5d1e2e0f081e3138a17443d281e7125e075c30583f90d6619bc3c788d711b62374865834d0e5e0a943b689e3110e1a2c2598a068e831e940f181e7125e0c6c0f081d70c161bd439688ad1172234c1a682a9054a0ac44ec89e314162a04344866f0f1603fa1b5c7630e7a0dac3ad831b1a0e078c0f3892f03c21d0450586650cce1ebc4ec8427175e018402f8a010c92274a213c1e70c1618040f28041084e19248368086884f079c1f783f903ca023c0448251084d1d060f181e7125e0794322864313a61576047805f175d0dae3b186070bf60fd41f3836b0e721bcc38786550d6e1d7a1eec65d0ebd0c6e2fd83e70e760f74379831b06d71c2438381e103ca058218dc3dd0c020fbc39d86cf03c2078c18d836b031606143a089ca86d71cec2fd83e70de61bd437c81e703c61c4c1b5855d030224a425e84b313ee1a1c4f7436b86d614e23b3c1e703c224ec1588a468e2707840f18a49030227e22b1c1e103c6244a2aec1e703c224ec25e84b3148e1a1c520453983c2078c0f28993030226621b5c5630aba0da60eb86cc86371cec2fd83e707ba1bcc37a86f90c020fbc36781e103c614e41b6836906d61d9c18d8a0d02fe29a218dc73d0dea079c0eb81e30f4e0d3c2a0872d115a22d445c8ae9096a0d343d086cd0f9a05fc2e785cb125e281c504831b054a1a5c38989da8f9b19bc0f381e1128630ac1528a670d1228a23d0c66f03ce07843b5817f128630ac2598a670d0e296a3b5c66f03ce078c4978c2b0966282c3438a068ecf18041f7873b0d9e07840f1873f11ce283c3b3876b19fe1d0e32c88028e7f05fc2d48a6a8e7b07840f181e5133605fc4ca46cd8f4e0d3c2a090cc8a7319bc0f381e103ae))) (q (q (ReplayFast.packedGroup 6 0x190c32389c9135e0d3c02f816a810b07840f281e3131e14fc2a089bb0c86272202bc05503c201cc0c5818503c6238c30583f90d6606fc4e5838d0f4a19bc0f3892303ca263c18d81d70bd212cc25d89bf137603b4345864301fe26cc4e483b3054a0d3c38f405580e60c6c0f381e103ae078c1f7860b0c020fe429c805511d226e449d810d00ae1c4c1a780850bd212f425984bb148e290451e86b301da1a2c31e866f01fe288c2b183bb054a0e5c38f408580e614e402b87130a820d3c08681e103c601544dc85a103ce24ec0eb808501fe170c2f887f702121dac0d28a3d00be191c50b410980e614e402b87130a82075c0f081e300aa26e42d0810d010a03fc2e18887113e22dc1a781e71276291c397861d0f350216039853900ae1c4c0f081e300aa26e42d085fb03ae0f9c04281090e721bd43664109821a01cc29c80570e2615040f081e300aa26e42d081d7010a17c435081e71276084452081c30b9a288c15280d7031204220e1c1e100aa19bc08680730a72015c389854103c626e42d081d7010a221c44f81c2842319bc08680730a72015c389854103c2078c02a89b90b42075c0428887113e03b40e1ca470ece1ba20d2c7f702d5042e39c86f90e221c34085865b0c35042e2fd860b0946148c66e408580aa078403985c1148203b42df8a430a72015c3898541069e079c49d88e90bf60fbc305860107ce021439c86f90dea1c3439688b7071628f42118ab50cb6200c3b2875e810b01540f08a4700e6078c4dc85a103ce24ec474831b0cde06fc6158563113e225c334910b084a19940428a3e81db182c1fc86870d65015e08681e100aa23a403981e3021603b402b85bf0b86290c1b780fe821b078402a88e90636078c1f786010f461e945c180ff0eda292a076c1e100aa078c47480730a720c6c29b853f148628f41b780ff0312190c3b381e1148e23a41b7810b03ce24ec2fd83ef0c1618041fc83e703ca192450b805f069604343f287e90a1a227c11982350dd208340f4866f0ce619c45118a410546108c07684a30cbe2d545d6845904f62ebc05e8086831307840f3893b03c626e43058601013e02a423a8a3e821707840f3893b097a12ec52386431479015e03981e103c601544dc85a103ce24ec29c81d7110e1ed42f888cf21021fdc02b8a470c8a190c50b8a3d06961daa02bc07303c2078c02a89b90b4214e418d83ef0c16180402b86cb0eca158c2128665147e2b9c59b408583c2078c4dc83970216027c042410b8c16180423a405783c2078c4dc83ef0c0207946228a4b07621d9202ac07303c60fbc30081e500aa1d9402b83b10e25015e0f180730302042c2e281e100ae03fc3d1860107de01543b286cb0d9e2eb432d8539069e15040f381e3125227dc25e81d70c16180439788b7110e167423689ec80ab079c0f18073030224a408589f7097a0ac40f0805701fe1e8c02a85c50a720c6c0eb85630eb6167c68386670cca27544f681890e260d3c2a084ad110e1dbc45b872e8313079c0f18929084e2ebc030805f13d619244e7416d90621e3a085c1e103c6015c07f87a300aa079c0398181125223942e285390636182c1fc81e50d6619bc0df878f0ac61d6c46b88db11ba167c68390cb02161c4c32286430aba273a085c1e703c624a40eb834f0a821cbc443876f09660d344f782a50d16277202bc05503ce078c0398181125223942e2831b0c0e0fd40f081d70c160fe402b89f70d66173434286870d0206fc4ee89ef01ee05b42b182a501a612cc5fe8c0d0f4a1e4c4d58c090e1e301438987250e4e2cb202bc1e300e6060447281e103ca042c02b81890e25015e33781e703c6060449484bd05621ea42e2853903ae150402b81e311ca167c0df89fa821701cc0c081e3021627740f389290b8a14e42fd83ef0c020f9c39c81a50dea1c4c2a082110b3e27ec3b286cb0e5622b44028c1e8217015403985c5030214e42fd81e307de18041fc83e702161ce437c86f5034a1c4c2a082110b3e27ec3b2874b0d9605b43958cd1115a03340e1421180e614e40f381e3030224a425e85c506d106960f1818111ca07840f281898e120dbc0b0410b83ce078c0c08929097a1ea447285c50a72075c337868f0d261a5c4f780d502da042c389836f13e614dc18c410b8a82042a0b6c1e311ca0fbc300859f0b3627ec4f886df0ec9042e0f381e3125212f415887a903ae015e443889f0dd101560f381e300e6060449488e5030e062429c831b03c20f641de81bb07720ed407f89dd13ce173438489f70e2612f4563805500be015c7fd89cf10321dec10c82110d1231fc34787930f4101ce0f081e300e629140d28b2302160ef41dc80ff0b9a2aaa085c1e300e627d40f08a4511ee182c1fc81a516461acc0df8b45072e16a433781e5134e042c5928541069e05b40f389750636075c14280ff0ba21e3c46d88dd110e0d3425982a5162a1a2c55542858c160fe435981e712ea078452281d70b9a1a1c5558b15054a173c25984ac837f0fbc30086cf13561d920d2c1e500e6269c0858b250a820d3c0b688f703c627d40f3897503c229140eb83ef0c020ac425e81bf168a1b3c3b286b7050a0dac1c78393034a2b545458b0700a6017c53e877f075b18bc822428591ee078452281e3077a0a1407f436b85620eb20dfc2b10a820d3c1cb836b037e) (ReplayFast.packedGroup 6 0x427c20e47a184fa084a3cfc58b08b51e6e01d80991ff51e3e3c1867e8eff00ec3bf478b821e0302101c24d05fa080a3c4d05b09b51dfe04c800c864f0c9c11540af90ba21d4057477b8a3610923b8c50b083d1dbe14882328edb00dc21c841c8ed70e0413347678ace02740ef475f8be617f4251474b866223223a0c29304551cfe28584208e7b09cc133472f8baa2b62396c50307791cae292842e8e4f06b40a0472588d209bc24184568e3f17f42d985fe8e27116c22b85d30b5a1642388c48f08d11c36060885f01911c2e18583a302811c260f181e70181068e0d1818e8da30e8c1d086d107da0e8c1d0812101811c1e265846c8def09ac5aa46e9a022136a373c3c700e11b9601581b304f20302371c6030dbf11b42ff46d18192132c060459d877e09b2234c4690b391476247851d08611b3621c89068d43116c64f8a9a8d3301341928b6f04511a4e136832704851a463c987568d1f010c1144243848608a2344c1e503c604fa343c2b702411a161e786f88d0317dc2c94673894a17542ed84b68ce306d428046698ace1132333c293044d199619882dc8c8b1834280463d8922116c6518456815f3fbc05784208a33013c21f8519085d153e280854f027d18362d585b308b117e60bc808c8be30ba454345ef805605122f6c16700d9145e28b84e88bd7108405784de8bd30e041b744ad8b0a12b4302845a8bcf109c18d8bd3084917460228441085d17362b3809d206517161bf82de8b8714b42e0c04f085d16fe1c287608b4f0b543a4830d0f061c8218dc2790635168613e86a28b3f0db42b4903c8b3b11ac137459b8b2201521f8c3f108b5165e43a86948b2b09cc145826483bf21c426e410583be04122bdc09b185d141e28383ba8ac7003c57d45618c5a17e22aec09d16d914ee5b18acc8a73026c440453780aa15ea098c7a70261076e1cb81da8a6b00945ab450d8caa183227accbd140913665b28acc897b009437b40738c5601ca25dc0490fa112de36384ec81a3195406844b580562cfa259cb6116f912b632d8a5488a7078455744278d7a4212212c6bd1525108e01e821287bf0dfc0d04317880a0c5a1ecc65f08b108ce026823287af013c3e743bd8c762dca1ddc62d18690ee61e88c7c876b18ec59043b189a2202a1d7c3c5178d0e4e32f8268871b1b1c170438b809a25ca1b7c6c705bd0dae2de879e86d3100c84d434f8aae140c276434d87520d2e2da86ce86831004859431b8cba2d9a18cc48105062572158c37118a90a962cb85f30b290a164478814846718e419d822a84331b0419982dc84231aec37741d78bae1be20e1c5fb07ce18ac3148738837f13d443b87ee834b1fd427a4105856212f4082418b813a159c65841898c72186a0c2c75f0eb61af43dc416d83ce078452d898301a62ada0b5c6310a69052e24c84d8821b1e14381410b8d760bec16f410984d61aa207fc60b0c02100c23640ed84a2021a042c251040d01560f081e3033a0154614861f183501ce398864c80bf052c22640578a162c6202ac1e703c2078c18d807300aa062c0c2892300ae271c15884bd00be021433780ed01fe0ecc0b640ed810a19bc02f81e300e601540c581e703c206144918057138e12f43d488e303ae0fbc30080ed0c5230ac44f88870b3e166c4e589c10d9e1d943a586de810b07840f1807300aa062c0c288e30bf60f9c042860f0212042c40187388217042436580850c1e017c0f1807300aa062c0f381e1030a248c02b89c7097a0ac43d481e5131e0c6c0eb83ef0c0203fc5d683b30d9e272c2cf838d0ee2233c468862f0c5a221c1a68c7f19b214dc29f834b0682064a084c08500be078c03980550316079c0f081851246015c4e384bd05621ea40f2898f0636181c1fa83ef0c021d9408489cb01fe167c1c683b302161504315870f1391021602f81e300e601540c581e703c206144918057138e12f415887a911c607944c7831b0c0e0fd41f7860b0c0202143b289cb0b3e0e3408480ff0eb60ecc6838d110cca19c44de89bf021614dc2a089c313921c3c382846d08a6186a085c1e103ca078c4c7860703ae1ecc25688d306820d3c3c689b713921bd44c341098c020fbc3b2868881db078c0f088e303ca263c29b854113860dbc4e4408580be078c03980550316079c0f081851246015c4e384bd05621ea447181e5131e0c6c0eb86cb010a272c2cf838d0ee2233c443853b0a6e15044e089c313921b9c1b789b501fe0d1c2f740858c020fbc367807300aa062c0c280850cba2eb2042c1e303c218041f786cf0d6e238c3a5861a80bf01cc02a818b03c607840c288e30bf60f9c2df85c30ac2157c2e089c301fe26fc08581e300e601540c2818b03c217044df85c301fe238c1f786010d22017c1c68389139626d434c876480bf0154039818b030a07840f185c301fe17044df869713660ebc33781e5131e238c2df89c306de27241a781e71246015c4e384bd0562075c83f405780e601540c2818b03c2078c30583f90d66015c2e185c101fe1a1c4df405780e601540c58185010a015c0f081e311c6182c1fc86b3037e272c1c6859f0f4a079c49181e5131e0c6c30383f503ae221c2f888cf0fee1dc4365805f1376018407689c90c8a1c3c0478baf0f261d6a076c1e103ca078c4c7834f02d5017e04281e103c6079c49181e5131e)) (q (ReplayFast.packedGroup 6 0x13c31e4b2590c622344b247b98f720662591c32106b60572590cb2b19810e262c885ad198102de15e80b704f508de31486a2840308dc100434587120d1258ec6c705b92c6e36082e09623184416e43fd8b7606da100c2711622183c1004345868a0ff2111c04d065e088a58bc2c5023d2c561bc83810de52c46138828704c92c3e55682de8bff1ae427540e78186131407385fe96171844307845909d613b42d98b078a861a82348c6550d21215642a86ee960316ac27e859095ff025c231844c95fb0d441ab86ec8cd3207c851866895f7140c39049cf8126273a392c2b30e491bee3ef86fa8b7f16fc3cf4ae9835a1c3249dc819105a24ea573c62d07e127c651d8dca927724ec10b49c3887208c40c9469390ba21d42f545cf8c721a4a1eac5cf07a916fe32e85be9223049c4e147f7824e24423d4c09b0fed04163d481048fbb026c3ee4561809e1582474c63b13e122de20188b68f6f100c474423b808608ea3d2c6570f6d12b632d84ac83b71e940ed42438082090a3a5c6390e95212e017884a92a710144a947418c6a1d02101c02f04051dae32e876a897b00fc25e45198c5a14622e8c62d0ba1170e31b85c289672c042594ae3809a2d0a570c025021e00fc0454ad586b2095a569c61f14791c960d083cd0545116e392858108b52b1e1ad830a957f06e40d0472588b615d43924abb8c4e2a6a55bc4ef02892ad63138eb0955f100c00a4aab88024072553c61f1aad2a8e1498635044d2a6e30f8ee2928b100c4a248cd851609b2248c05111990c9e2488a94853718e4024829116220c9c14d4a93892243da545c1290ece103c2e64a7d8c4629ae30f8fba94d329947734a67899a2a02100c2050402081a532c4030c5e196c86c468f8c5e091c3474a45809219743178a4494c7011451d4a578802295a4f8c05113e12986013900a853712ec148829b16b9296e398842494ab0c24529c2510351293600e8d5e87e3124c02583f093e30eec2208247004e27c2525c403151d09fe249827e9077012c41d49d593aa27aa1d8c3b101e9292604e85670a161fda467c65d119d0bfe17f8b86948f11ec2ae49eb807a401c7fa841d13d6108a522cb110522053425d826506fa09145a948778cb621da3cfc65b0f3d0d9612a8364948718e43e046e98c5642ea165c50b0dd2136c43688751fea1fec54382e305960824520c22d10551ba628586e915ed28fe2a1871c947b197c776429b866e0a6c1154a378f461e943a24a338ca20b0c3594a298c3e3cfa0b5c65702d5288e2858b3294371ad462d4a178d6a0da23e5c0210f95284e4238748941f187c79d48dd8c5e2372506c4ef0ec5282e35a87310dd5282630f8f588ec740d446082d30ec61d1a0c4c6b50311281e3608a058c560da2501c50b026516fe2df8af29403206458249f98c3e27e24fdc6230c4e3b224fcc6231ed527de3138ec493eb159c80f49f394c204324f8c227179a022a090c2c1024127be35d861a9083210413349ed934a2bda4f5c22d157d279e1a9833c8e730f4439c49e38c3e3bfa4eec61f1d69276e35b89d98c463c224eac6a50cf5274e01c8099139f1f0c62b476990961da413649cb862a315a4e4c36d0ad22cca388c565021a1c4426f49c78c3e3cba4e2c4631bad270e1b6869520222bda4e0c869108a2cca4dec23d040d26e630f89b89377187c3138eec9373189c77b49118ace24443344511a0e614424dbc6231fad26d63118e568b370f9c30083ef070e166a4d9c565135f026c64e49a78ace3cca4cdc819042926662ee86f8928f19544a3482186da284c46443f1885a0fc4872471790421c5a4caca7f150d1ed601087b49327229c086498f8e621c62425c2751095261e5c78b971a4525d604b8db884772cd411d49738526196429d49438d6a250a4b3c55707b1251632d90ba92871cc437743f198f2124c1f88c0692770b5413e892f86ce0e4a494c2770d51245613b820a92271cc438b49078cba09a2283c25108822c7c28348f78e62082c1a6c6ef069a1bb221ec43d0d6523ae1368c5506f60982474c65b1fd12396362904484772de4571823b162e08a410482b3078e30e413648e3893e0eea46eca2d047a08245f7820691b730e403848d98cb22e5a468c3c50e71233e5cb82770e11233658882910a7515ce32d8572916b00cc65c463d8cae18f23b1c763116922e655d86ee916f196c4a348b585c61bc21a4c349040d22b61e7869716e122860f2860107de078c1fa86070a02323a121c3250485227e01c8cb891330a0c07048978f862c12443c49d091609ba3d5c7ab05a922062b3887510d6207c28190e508ee407a43bc58b08b11a4e14386928cfb1e0c33e45bf976e162c2df485f812a36d2349c28f0d2521361d487588eef1ddc2c7457f821e030a2b9c45b0afe15cc392484184ca0d9c52647118da622a222dc45b0e22116241dc49318f22ea241cc819105a2f02418cb47042d208638e83cb16e1202e04e8567204119a604e8668900b027423e877f192d1ff63c98aa68fef11f44a247f586fa09a220cc419103d112e649844a8fe721ac55c47ef804600846e347e99bf6025475147e586ce32d23e8c47712291f3e3c987608f9b024c6ff47cb812a00323dcc3a704cd1ede65a82990932259a3dac0951ff51ebe0498ffa8f5b0a4c11947ab83221fe441647a78076) (q (ReplayFast.packedGroup 6 0x2be45f489bf182e32342fd860b190e129423e892d01fa2e4c0138ba70151250605189bf182e32342fd81e10c1607941068979190e25dc5f484a508fa24b407e8b9300822d9c0af830d0a062552496c1e703c2078c49689410302260a4bbc5fb03ce07843058bd507b60a64251496d96122f844e18bec92c330242858bf0929f0b5c344491f846207ea439c1e703c225b454f80d31469213e5848c4c9003019448f4683808e079c0f083db161a03ca2cdc0a10aae11f422789df10c511c65f68b0918e90b3e28180a307ae2f3206ac1e703c2253c06a8a18838730ac63540a983ce079460f40a783ce078c43989ff12ee029c54640a38152009c05140ab84be186a051c59b07ae070c05489b103c20794007815d17a2140c29384e109ca11c42fd860b061a18bc202860703c6180422380a302860b8c30d865d0b2619640cc8367059e209c4518c4f198632fc0868cb6814718bc516861b01461a0c05546ab987a2e52238c62f06d102a60e1859b03c2078c0f28c050386166c0f081e303ca02a45e940ab8c160fe435940a9808e01345f7859b07ae213c0e182c907ea0f9c19e89a10c561afc20282c907ea0fbc27e86890616186c32f860107de1aac3058607088e17ec0f381e103c60fe41f38593094a1df484b819908e20a8c359825d10022f0c4b080a901552fbe2cd84050d862fbc822484f8b360b241fa81e703c20f9c0f2804116ce021c0af8247109d2fbe2cd81c305920fd40f081e307ce0794317862b067a2f4e5f781608387166c20282c907de0f9c02a89bf070e1b0c32e904503861d5c1f78601027a1d921d6c6c3080a0eb25d3c60703ce182c0f28bd3088d26fe0f081e3033511c612e84709363166c16483f503c20f9c0f2800f17a20574427c527067911c60f381e30c16180406084708f771eec06f40ed83ce0794020802901d9201e4d88cf48eab08c4608459b8b362e9a38ac47b0895166e4df84170592181c2fd81e103ca213c2cd81e103c61c5400981990336201c3aa8802900f07840f1859b0e2a066c2fd86010b1a004c40347158b361ad40f081e502ba057c38a836901b5256604a876a8b370b244df84170c0e17ec0f081e50b36213e5fe80ce8b370b240f081e51852057419d82c90b3630a4398862b0d6e26fc20b860707ea182c1fc83692172004442784470ca22edc12b484f8bf618042c7805506ce07940f0815f0a06057418689bf12b224cc427903c985318ac2cd801321712ff630385fb07ea07841f381e50a5e0cf4026815e937f2e9c4df8129059207840f181e517fa013c4bc815d02be0c342818c2909de136c43a87fb05aa0d9c0cc886114ca166a614c63b080204a416481e103c607940a182e305a220b436984df0aae066c85c859a97fb2e9c5db8c470c4e32925d3c2c9114126964d282d2937f32b463b8bb718a1228630386010a02078c0f28141005e22824d8c6251899166e2fd859a92b301040f081e516ce057c186833b0a0614b46378cc912ab009c499c1e703ca021c044822d0866064a493c04102bd248e5d58527173921862fd81e103c6180402a81990b1d02b60f081e5185102a60f381e1015203f443040ab974e188c5ca40a983ce07844ac80a9015602b449980dd12a902ae0f381e103c6249c06e8922815307840f180ab01aa02a44d8495992b202a44df495983ce078c4ac80ad12592f0e1fa83ef07f20f9c5c28bc508722f0a400c09103ce078c5d88bfd10e62002112c23d0c5e0892617c7d503b130ae23e8be498530ccc0ae4b0d84fa2c324efc03d03c207948038ff508423fac2818c80937f07840f189df01a626fa60fc0410111213e6358c6f0ace304a0b6c1e703c2213c0b64c0582be2fbe270814097a7091c04340db8bf607840f1860101b6066a5e6c7a9190d2f1e2408420875f182c3008b2b189d08de32f840307de0f9c1c982370ea20ebc83a83868d231af43484bc187022eba5dbc02f06121a22527c03300722e3a048c1e703c202424adc40320150246527809112b6037449e409183ce07840484b1182e613fc0a04a2b8d7628aa176c23905da2c44104421d8c22087416e421185f20842114c229056a08aa5c1c64117ce2d6c3674b11801e2c4411446658d8219925bec23d03512dee160812296f3387c711847b1c392dce0fe86f096e3150c2da826e96df195449c4b6d8792058a5b3c04102b90ff615a8086817302e41fe4b1789a22c5a5b2c6170e792d8e13b8260849309c4124820696c300e43d7899a961f1aec17c8b0e93cf0f244f347af80721eba2dec3a704da0aec5b043ab8b7a0eac3b24b61857a021a5adc4f90bfd16761a8859c8ed7049c7fd42f58d76184c00982f4869300c400783488dcf0d443b586e7210d0c8e19182ef05b90a7614e8bf2968f0104013816f18612d1619d804d045116de09f81450b6e06da5a1c6bb05bd233614b88cc966f2cdc59fcb3f0ace15a47c74b3f9f3215ac7c24b379d363a442b28e8e959b2b347398e6b0aca39a2566d0c30ad615a47754acb81ca2d6c2f18acb1599216e32f840310b6053259accd509552cce32f8379217d2c1e026815c934f269c79b8e7b0ad63cb24d3c9a70ad2159473c49a7934e3a02345c60d160d0ae6261868b05712cb632f8264964f0be410241359342149c1998219026a05821c4c3890549080614382008c7b) (ReplayFast.packedGroup 6 0x78465286070bf60104056815f0a5e10143138c4700520052053c091014e028c59e81e103ca0f5c027815f0a0620bc05580d901b6295c0518ae3167a2e2c5ce8a4f024e43ec2ab856917820152055c1e103ca028c027815d02be0f5c20081e717aa0f6c2148c7910c20b6405540db971200a463440a7802e029406980d5014e2e1400f8b8c81ab2f1400f8c4681a7079c0f180c301fe00545ab804f1731029e22080a8814b2c24051409183ca036c30385fb03c2028c048830d019e2c7458482fb190902460518ae301222c2461d409183c20794052850302be011c048847101450246053803701462b8c09a80a50a06034c42e841d08fa11dc0f281e102be011c0b08bd100a6105c303860b07f20f9c22380910546196423b805301462b8c1fa83f916121a2412b82d701aa099c1188c4b18860ebc22b40d383ca0784051816117a22cf42fd86010f8e3fac415827d0462421c42784b70b26253c1c940a5814e014c20b86070c1622c442e87c71fd60294076844703ce07844bd80d314a103b6341896d014502960538683014625b430384170bf6036c29788b110ba1f1c7f5827d014e064c341803700a603b405181e703c2078c3058099014a056c22380910ce62abc00b814f001a03f4495817d1279029611680a700a6105c303860b088e0292053c13501b6105c0518ae30c0e078430581e50692101420a80a702c22d9c2818b8f116221743e38feb04fa111c4394415882e036c09a834901462b8c0f081e5082a2e245c7804712d61a0a20ac405004e07940f080a30082057c2818ae3201624cc5f243498c0e17ec0f081e50a5e249c5ce40a7814607840f280a70a06057c020820f96121aaa053c03b01462b8c20f885d0f8e029c0078041171e0c647f58ba304fa19644a78268814f28ec20b80a30c0e0fbc305860107f227845c28b0904f6111c23a80a681db028c59e820f171603b461f420f814604d459e8c250d8e10145718c13007a07840f28585041e140c0b0815f15660c3402384ef17be0d2440c904f10a2107423b847d1842330422e841518350d260518ae3167a304c62b8348841f083c0518b3d15c6304c3418bdf026a3094363840506320d2661682378cb2415a107c0a3167a2b8c609868317be00f420f841b10ba1f1c42b87df10a620343e98585026a30940f081e5061a2c740ae838d05c6003c2c78bb301fa01ac118820f1822037c23b847d09020d246108c2d04b208da341c1e103ca1a0a20dc0a315c62cf460981e103ca106c5ef8683808e2fd4341441b81462cf40f381e3019a03643be8c3e826b036c20b80a315c62cf430385fb03c20794269852f019e057c1868041026a304c5c58c330a1616840c9413583ca07840518607082e17ec06d84d30a5e057c0238031019e0c345718b3d024e04d420d850b12c231ec04c870903b2335c7fa847708fa12047f58ceb1a1a09f411bc237211d1c260f381e30032006c5ec877d18b1106e09a812703ca07840518607082e17ec06d84d30a5e057c0238031019e0c34571841f10b2217482988a70f8e106c362865d0702421c0ee827d042e31ea09ac1e503c2028c30384170bf6036c269852f02be0104067830d15c62e3c5d5850b14b2216442e90530f8e04cc7f59093175d036e0518b3d03c2079437a83330d8205845b382e10a060e0406d885920a604d45c5892302662eba09ac1e1014604d410c870916120bec403470983c2028c09a81e50666058428186c105c20e0406d885920a6070c429880d0fa621740568047001e00c410c82e3167a106c5ef85850b1e2ecc07e806b0b432c243aa458f8b0a028c59e81e703c61df43848c1104d6247a2c2c0a3167a079c0f1801900362ecc3be8c108837079c0f18127026630343bf801900362f743be8c5c8387028c5718b3d182631bc0998c7e81b717ec30080a3167a078409a83330d820b841c0859103ca058428180ad008e00c4571841b116211dc84781c28147028c06d87c31905036e40080a30b1e2e4c2d08c87006e036c32f85fb03ce07841f7860b07ce320c00e89410142161c2c288a103b20e1c1868ff504d2099c13e83af1fd624b422b494181462502400c0a3100226fc60b81271922250609e8c9a9003028c2d08c870b1e2e4c06d865f0bf6079c0f083ef0c160f9c4008c910b0e16141c38c8304d2099c21c827d075e115c23b88a1061a2b7c496cc5f15f20a4c25548a183c2078c0f2816102ba13844f248018146320c26980a30f8722845db8ac08b43028c64180a301b6013c20190431581166e7f5803d17f5163e06d82cf880627820b6c03d0f86108a06dc0a301b62bbc5de40db8146079c0f080db17d22be44bc897681b705b42ab80a3191a025c2fd81e703c2182c0f280cd0b1e305c06d83d7190e129401d847d059e113c0b0815f10c60c340268041200e3fd462f8b93042a03f4400841c8b1f03340b685570146323404b85fb03c2182c30081e502f6163c2c983d7190e129423e859b19320b3c227816102be218c186804d1fea315c62f459b81460f5c643865d0aae0fd40f083e703ca0b3c0b0815f009a317c19e859b0f2618c42d0416d814632340f381e103ca26fc60b894118be013457c815f17d2140c49683d71922159c40f886f059a255464c829302da11dc4fa495588fe27d2496c1e10146250462f804d03ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13419786bb05ae0bd430d4891878e1672443c129024e3a22439c49b086121861718ab6830b197c3cf8af30b160e140c248578c1e2292429c4c516f521462858934909f049c87d47cd812a1f32412c01d00423482408c3ed07c2099c13086590545203e0e881c501de09a45b58386901b14ec64f8525009e12b4249848f09ce1834238480789020a0c3dd479d8f3a3b22400c6271ad91f4e0e2815c8f9f177c2974489891205fa3e1c231003605b23dccb6d03a91e763118ebc8ed304a4169475591223ad2397c6271f0d1cae3138b368e37175421847098c760ef426085d502fd1bee02381c502bd1be6027872a8c7b18b4027879908c214940e185190baa18f4260857102fd024619d852d01211bde2f283d10cba196437c46e786fe0b82355c3730f71024631b83bd076a01441158b410c920244456871a8d4311fc592844e8d1705bc0af46898d7a19543e746838c4e19ce3108e928c7b13a439784ec8c171104022808a8c0f0fac1ac85b68c0b150c29746018c4239922fdc61f1ded179e30f8ea28b9f04a409f814105c613bc53d43f18cb60fc22e1c129013611f40d345bd9832108a2d0c0110c35015602a8b0e85eb015417a459d80aa236a2c7c0551199161602a8b708ae70154345456180aa1a8229dc055161514e602a86e689b301542ce44ad80aa18f2238c055166911a602a85bc88b7015422d442980aa1da220dc05511b9105602a897287ff015447543fb80aa23621fcc055172d0fd602a85ce87df015444343e980aa15ca1f3c05509590f5e02a8468875f01542f342b180aa0ac21c6c05516a10d2602a8bda864f015462a42d980aa2ab216bc055181d09be02a8bd684db0154302425f80aa2d72107c055173d07ee02a8b5283cf015450a41e580aa2ea20f1c05509b1078602a853a80e3015403841c380aa15820c9c05507fd060e02a83fa830301541f4417f80aa09ba0bec05504d9017e2b2805e82b70ccc58d40bb817632f20a7c1cd157904d604d847d01ff00ec4c581fe81b7142c29c40d9823e1e744eb40d586663052033c22d00cd034e23d8aa4819f159422640ad8a0620d2051c6c709fa028a042c029010902ae37d872881530a4c5d240a780763fea052c2fb0bd1028e17d86f081430a0c4af40918d7a1c72032c09710490186362838105c1016e1c0838c80b3100c5e74055812210cc02c80a300aa083a02cc027015101560518ae300aa00dc01a80a718cd015602c80a315c62cf402a8c1300c2016c032406181462b8c02c805518c6016402a80a315c6016c6378091167a304c1fc83f500a6029412b80ab03c2079421c8c670802013c0af8a3b0a062ee404a87cb21f621d4056405b8122028c57183d718ce10e4631405980a602440518ae307ea079c1fc81e500b6016402e80a1123501560518b3d00c2033c2d08054819f014c04880a3167a0f5c067405580c2014c04880a3167a0154067cbc9183501560518b3d184a024421981e103ca013c2e1815f02ba30cc281830d042a206440888170da620344538703019e155c02a8381186e1e142b28c2d064e3082067c0a3167a30940f181e509ae13bc584814318220b8c16b81fb0dee2182030c061014f07840f280a3009e05741eb8401012210cc59e85fb03ce182c300862d085a23942c8805505b20da430d825f0cb22baa032c09101462cf42fd81e703c2078c30081e500c6019448b8919030205fc4908b0312390286584825680c3018404880a5188e10e4621406180a602440518ae307ea078c1fc81e503d208c412b80a70142033c03089910306267a067c0a103ce078c492818312a1029e048823107f2028c57183f500a607a412b80ab167a17ec0f381e103c618040678061124a24c47fd817f030225340538950819f028c59e85fb03c2078c30081e51322265c7fd817f030226744cf80a78702164c32f80a6815707840f181e5015601844c8817d132d02ae0f381e103c624940be8930814f028c30385fb03c207944078819042a084c186827d04ca09ac0fd82e304322c7406740918146079c0f180911612029c015868901860bec07f8a3b009e311c3128cd2814f0fe40518ae307ea029c0298b0904ae024459e81e703c2078c05580cd0066036406980db178a319c06a8c4701fa08c4035892512621f540be81d881b7034c0518b3d0156033406c80a700662c2457183f503c20fbc1fc83e703ca0f5c027815d061a036c5448bb9176a049c118801b143d03b6617806a81b702ac05380fd003207840f280a3009e0574186815f0a060f5c0698b3d019a03640198b0915c603b406d8c6f024e1ef487d9053015b155c05681c281b708c406d40ed83ca0784051804f02be140c1eb8c4d024e43ec2ab856900aa0e0462e40db91760852069c0a7015600cc0518b0901222b8c59e81e103ca304c60e8bb30b0a304402780fd04620574035830d0fae266a055c09101462cf40698c1d01562f7a069c3f901462b8c1fa80a700a62c2412b80910c0e079c0f081e30c160794069804707b6057413e830d01562f146338c47006a08c410b8447194a20644e88a1902fa1ed2069c0a31612029c0488ae3167a07840f28bf101b22ec45f28be107ae013c00c803504622fe40ae876b061a266a056c38100a9029e04881e703c6029c3be80d3004a1aaa053c091014e2e6404880a303ca) (ReplayFast.packedGroup 6 0x10ba29dc5870a752da630f8e6c96bb187c7624b599f42188476e46018c023a4a5a9ce970c3a3a4a5a8c021003a34725a0c61f1fc926de30f89b6967b187c79a45e78c3e3d922bcc6230bcd0cc62bc8330966b187c30e86211db12c0e5818dbe96632cc400f80191a9d2cc66e1801b1a4d2c9621f817e9637189c7cc4b0f8c620ee21a1c3c7077e0f941f083428ef3024c07e88068ddb1adc3bc86ec91430aec450459197ee052c24c85ad12c62b6c0e98590961b0c5449d466d8a1619b2585cf250aca3c6a17ac289052a01c417a82669613027404d8dac8a9b1534559470980a21c22583c09b1ff52c0e01c8dae92af097c1bc814c8bc3255c2f090e495df11f40954aeb8252142c34949918a062642574c1b909352b8e186904895bb009455748cb80562ba21e0c3c111952b6e02380f8958b0d6417a4ac184f2204255ec3a9199d2ade1ad807095630de4191817c915b0ee40cc81a10b6222b2556c037007a352a519c49702fd20c618a883115ed278e2fd8ed2919b278c76d41e184fa0782325ca330c9519961f983eb04f60f2e4668266866315b40bf41d78e62209438e83cb03ad08a6332833104520b823c0c6b10729131e483831b064d10c62638781009610c247ac33b11e91c262d58c0b0e11273e398862b00e619444dfc4cd088d1fb618087ec923f011c48f497987ca25e2218c5f7086114a602585288ecb16bc3b247bb80721eea42ac4ff10a9253601c89ce8177196405d43b58aa20ed2489c2751299233e04d8b58900f00f440346a181361a820a7c5f7029d173609385cc8ecf049c3b343af8b2a0eba2a4c5f70a911c26028870882d7100c0b54429805e10a23eec0390fb90b4609482d08f4700ac3d148258d6a244a2e4c02310490ede1db85c88d1701043454249805209223d5c02d119d08ee014823a83f70d4c0fd4739893e26fa263c54b098d17963178adc853b18d414e45dd8bca1ce22cac6590b290b2e09482ca899f04943d54429840210a21d2c7310d6a1bac1d2894282431c742ee87188107133c0418120953f3c743108eae953b3d343108ebc952b1884719460988ca025c2b29032856f0adc30482a295270f341e3815c951b176c2ee86a29513120423e8fc48a93180c19c852e8a8715242a14a7b8c4e38d22dec03d0b7927fe07984a113fd150e2a1814094a3110c0bf4a4f8c4e3d4a3aec75d1df529063138dea947f04bc0cc4a358c4e3de2516c557203528763128fd08f6718847e445118a221eca50cc6251f4528562c1817e93ff12340bf48d18bba23424f2c57d02fd016e02d85390bd11bf61bf8aed0dfa099a4efc04f098115c62b884fb09cd17be0938567135d06560138b3082870bec5a1849d09fa04f40a185ef032a16c456d44c989922a024ebc6bf09d9274601b843908f62b0a4e1c309202502ee14c8265017603d24dfc04b15290b6e1bf82da93630fac13c88dc90ff014431d82268f630afc03947a3835a03023a9c31504291b860a5875319691ace285905c89a3006c43f43b3879205f21a2c7a307661ec41a242c589a20b1431486b288e314b431b86bf08e22682115c71d0e320f144cc4229845208ac61c82f489c306b4370419589c206540a142c387e622743078857058619424d1c6110ddd1476243845688e3013c26087990c7a1184549827f0a3a15b4238449b82de2d9a073c0e708ad122624d8488933f16cc0bf499d809e410a075c4c501d5266e17d821889b7142c26d46d585f6268a356c1290a16287421087890daa1ab24cbc61f0c46367a4c8c5570f51262e00e8023154d1fde20884130fed260e803840d083d25de0118977003a2a9a4bbc62312ed25ee2e9859292f30bd41e6819892ef25dc1848b7c92ef007430f8d9e92e71b0c2028ab0863f188c7ee42ed863e0bb24b6c09b16d124ae362892a85df0c8417782da92d706e44b0c50302c9257e31b852312a313b44a7c4e921ca13042ea85ab181605fa26cc39909b125361388bbb02f925062a8870e887b18b4328843d0c9924f615a83f307ca197412f49358e621ad44a185b50dd924ce2d484b89263153451f49138c56244a2a3c6310a8d24ae1c0868785be24ac170451789ee145a2efc5df0bc63192075c0eb0d0d24b623f846321fd24ae1a8839316aa2d240384891865a0de416d4221805e212c104820b057605f2035c06b0425087e10f82211121249e0178a9c924b185c133826504162e4415a82f492472e442c78ba492430c34520491f87b6214c07c491d97e60cd41e68b0685730ae4329488b8082222a385c70b0289246e0ab81a092332b142c483850272067a46ec26704ca0dec1b988dc922f0e1465a48eb864a05f2472c58b1741039e00780e691bb0a1c0be40d78ae22612035c0d700d5039e0d680e691b7429471846fd85be2d3403843838d8a0e0c29c85c48b93172437e45478f26195434d43f580860fd21dac6030a8e0ed425548d98baa12a2466c387078209920fdc3bf03f5232e1cf817c8a9f1014008854f028d22ee2028403115b175c2c648a58026178c2ed815e80ab015451548a186c205f23c6c39b0aab0df40be449d8d7213f427441bd837a10ea218c447093a10c20eac5d903a914a60bf83ef0a5210c2263c5b3098e05fa05dc4cb01750d8e2aa83630e1d1bf637e878c834b069446542f587320f040be42d78c5e)) (q (ReplayFast.packedGroup 6 0x241c13382b305460f845b6406387d2304415680630cb608d406c80591db6007456e8d5c846b049437440638cb603640c68403046a196c06c818d007a1cec44f80af076e049404c80a71032274c1878062855b0ab43e6c40318362fe2374c03d090717ac58642ad81b2276c1f4803d1822049432d8ca10ed620640c6893b015e0c3c15683b78cb6100c37484031db63c144d589d8855b196c39d840300c608d63748e1680c700f439487df194222545828481050603fc06f8063055a08d440e88d3076e19fa1f4c0d909061f341f48ece929b013c55747cd81b21f3400b801d155e01040278d508f9b03643e6809918151f3606c8c168907304406c87cd1d9e370c241801716620114557448381b2382c2568ed7024a253418a84831db51f363e68c1b802e172460cc041155d2c0e6e284ad1b95276e04a80991b5d1f3606c820d0f9a36bc581809913b51f3606c817b0f9a305e4ed80391815276e608812501b2280460b86bd13b5305e32d8403182706ac60945eb8da6413c28585ea98271ba47744c1181b230444958ebc982303644958b5c981f188c7734c0d83721a2a605c61f1c2103661f380d91813189c5f64c079f2a200c7cb4bf180462fb63108f9096e300ac6004a198c4e301206cc0d916e2189c32d840317da28645f84bed8cb603645b88627080606345f84b718c4e24ac6024a19807a28645f683150ff62dc2602c6211e992dc60f782d089ab049c27784d516e10636093803d1402049c01e8a190a160c5458687fb05aa1b4c0c684de97fb189c5fa4bfb8c4e2fba5fcc9e116612fd63128f9497e31ba45f7c6211f3d2fb601e87530f8e00f450c4be98c4238aa5f2c6211b6d01ae011803d04621db421c806a97bf13cc26d4bd98c621c5a50cc50b015d2516285884e81b303641f48bc8912f006c1f842b7856e099206ccbc90cb62b9c06c43f18c4235fa06cc0d90c4e0fc4305c035007234ca1f8cbc901b2189c59884ad07e2196c2018521024e28645ef8231112e2a52241c637128903665e4865b15ce2f241f8862701b200e454a40d98c4e12b432d84030c5a43641dd848301b22864305801717ca2f62305c3bb090611042e884030cb618b486c84ad0c1609544a2889d0c952f960938897045a009c30548978132225a5f0c09514012f7e3128d8297bb18946f74bdb8c4e2f663128e3697af00d469a4bd580562aba370c65b08061b825e9c62b0c523efa5e8c03514012f3604c84d0978302645e04bc98c4e29d63108f7a87e30fc43168a74978300e45004bbd86fa241a53ac3e7146928067fd8b0c916f29d47da47b78c4e3df21f8c65b08062f0486c88b7177a0fc4201865b0f6e251486c8a0107d314641f44a01979228043128e509403049404c84d1140220644e58a571b352f267148ddf01320a0c52b8d73046203f43dd8bc388ee013c0f24a0180722f0a268c23109a228025e2c6211ec92f0e7fd8023003e37a25e0c65b0806436445b8bc1095a18947ec4bc18806196c86c8bbd8c4a3eda56ec04115b92eee3138f928dc31b8430d4bb985322e925dbc02b201d2ed60388268873f028c09e810b073e2f9a5b7c28312c928b62048bb4930b04f44c2849c866b025c6dd4325897623241488325066a097a4c2c50314590b0e1618b6e8683197435e8340920b1594567428d80920a34482472d959e1cb487d4981931a260456745e18bc21a6a3e8c56f13091c5e7fa90070f26195401e882b08460c3413e84270fa21a8a296c7310d6a14b438b468d8a062ec2296c6b503561a9c296868d10491c5e353852d0e2d24d620981348d9f24d43674bb599421fca5d9c02b15552ec6199871c975f0954043476985c61da2505c527084d14e629c8060842b0c3410a49d5880a1ba427e813d0e9a282a446c88d13a92eae23d812a975318847504ba783e221f257fd03115fd0ee61dc80f8974711f43b64ba18a4a041a537ca6f10291b160278a3a8a731b141c0853905bd10b6025842d085d2e6e5b48e648c0318043138b6892a3013c292895096f700e45834ac582ba2e6c0b145ed82c608b42f642418c722d14119821902b60904562499393262162114c6c104511cb623b872c963b142c3664a51803200324a7c2f711220882458c481050616f23a7c31510fa3fec1718819041208b43a945d78bae1d3c56c42d9805e0bdc16c4215807a401c7fa88b118a60852329c4430d5e194a1b1c36316f6051227cc4f914a1144e58e8e8e820f1ae4027894f020d10b6289842c963b187c74f42d9963a0b641b74b8785fa2e1a536cff308f629b24cfc33b0d1d211642290fa897f12fc4cf423f8232010c11f8086973f14942734b9d8c4e3d4208fc0890e4e047a5ccc6271c5907360e680f2972f189c7654b958c4e34ca289c51307dd2c2e5858f1897273afc5c7c6271e8d2e363138f488dbb1ee40af445182521b6436e84508e7f00ec39f4b8b98c22cba1a5c39f069528ce1b682d2890f121c51944598a96151455944578cae115c22c848506612e165c28c06854f011c1534b898b5a16cc27342c18582132c05a807702452e16307827e91a3097c1328b6b07ca09ea3abc3dd11a21d5a5bdc35d11392dc60d1814696db333c48345218c5a43620c1c6c302fe060c29084ec828705bc0a14b2588c2149430890ee8e1318ec274870909d9130631684c1164a) (ReplayFast.packedGroup 6 0x25cc7a741878bd20bec31286270ab103be02c8061024a2e3402c80890bd20bec42f405b824a016c400406b80c208bc044805900d608c41d180ef12e61b0c31e87b681df026401c828308fe061c582406b8d8601ac4b9842480d71b0c09281d500d6026401c828308fe03bc0c3c819055e408c070818712d9109631e8d8c81df03bc62b41d58c7a35ba035c63d1b110186117808900c2075404c803903b23fd43ea800d10ba016429b823100d61d4c415830d084a13c22acc9731f4513c62788a0b1f1914de01c809900b215620eac061013208bc0448537038600e40ec8ff504621d4c2688bd312a50186117808900b2075404c803903b23fd43ea800d10ba157c0358061084a3d222afc0990072156621287a683ab022411785370ab2070c0ea4559807202640ec8ff500c308c40304537838635e430f8d8a8a1b2c1445888190a06408c276855712d913c66bd84d11f1111e63e387fb1061109e0ec8ff5062a2e9c3a9442588fa26021d1c6c30c7a2022117c08903df10144f040ad886602b20eaca091e8d068e36187d08113068c04480231529068e0d18bf1011105062ad8140837b1cc441286750e31068e0448059045e006c00f8023000a000421281a308fa159c1d1905d208e140c0de81d51a4e36141d78339084d07560bd804102de1a2c29e89e107921ee445281d5120106f632e8ded1b023e9418d80d10a79068e212801b003e008c0028de71af6197418d850d037a3e340f785570f2618c435e8023003e379c18d865d003635ec00284791f160ba41b381a288f31cc4068871883df1e4c35e8023003e379c2ca831b0cba006c6bd86890d220df41d7817d02f218c400b800500021cd412a87190ca60c3426c8841028a09645468584837b008c00f8de70b2a0c6c00d8d7b194e32a400280010a160c540f784db1fde13bc2ab855f0ab214dc7c585f10d5a13c44138479200e1f140de841e8a6f1fb42aa85368a1b105c0bd80e51f12120414180571f1a01040b789e101a22b144784425804614e4602422f811214e411784250a1a18cc20085670036008c321867d0f82295c6c2467d8802006c00f802303de3fbc28185d10d8a349a321ca571ad9143621a8088886f163c3fa817c83df21d43fd886d1fea00043a981ef150d0ba63c986bd0caa1a243b2875883470ba400b8005000640e454c882d09de1fe40d1883c886b008c53a44258112006c0118059084908be044801b0046016411783a31b02295c7be44259eee295c6bd4407808a11043168842874725544318ff503e62c12117c02307d108562f38f4a8113022460441318c5629e2044c50d0112016409387f1013a32844358875026227d423d86250c42207c72b8e550a06296a098c7f1013a00f42b389450c423962068c03d061a0ca419c8841017309cc0be408980b2143444f8539007a049c04c81d90e76022405c86bd0c5604c43e68717045a08c406886251116364a068c43301fe20d423b850301a2190c2124131824e19f205cc1270efe21d44728a1d024e1e6c41685f119d208ba044c127007a02640ec86b7011218ac398867d0f9a1e4c21287190a060852044c6b70cba049c01e879b105a206439d88d30d4a18a44d585a1011220c43d940898026234c093803d013207643ea877f10ea21743cd88a9103205ec6458f631e92142c4a2841f09b601ac21a84370abe156421984ef080e35c4441816f026220f40a2808911be0e8c05c46a59f9a3d7c672822e8cfb18ac3cd8893007a02640ec84810506274c4c689eb061a140c352867d0e4123967b18f6117be3d22469c127007a02640ec903b0efe2174240828309a2274c4c6873f01c23654186850303723052117c1270f3622a44168819013200f428589450abe08ba44fc1270ace2012286c50d116e1974200852117f914362868b99080219742908bda903b189c54a450d824e026401c800d10d6016440e8401113e255432e85390a421884093876b105a2064312865d1ed63f74418850d1fc5227e20080590cba148442fc6210c4a3f1a40ec127013200e4006886b0ed620b440c88090ace255429c865d103a20c4658850310be18947dd880b1efd217e42f880b1efa296c7c0485f9f72296c7de481d9e8e202c7ac48098c4e3dda3f8c6211c8d1f363108fc48f4f18846c7406194ba01823adc6211bd51bd63128f9c8d2f11942e643e98c423e1a1a2c6251f1509b6496909d160908be18a89cb0ea62bdc5438703045e0d12077c30d00c1036604e809910bd02fe30f8efa80b30f9c02c80bf13c5031e01f80ba817f016405f858b10ee1e7c1368c08817f036402c83e7175101661f4805910ee1e7c2c580c7070a2bcc22f80ef017e0672063c20d10ee11ac2c5879f0cb60c6c1c28af3018e1cf45d68697054510ee43b88e5017e117a0c2c8031cdd01660c280588383070421d87f110110fa603183e88dd32f2c25543e987d2016602c8b9a8177011c05d43e980c606121dbc9e11ae9061631080590c4e3a4a031c58b070a2bcc22f8abd030a0f3c3ad40598806018c5db80588177126405d8bf6831b2a6c76740598f9a196c1db8c11031a036402c88cc876f018c1db801718010ede0318c1101b2196c20182cf076e036432d8ae7024a37147748d51012a2f421dbc6f50d7a304a187c90b1c210ab6240828315be1e9c1868ae8846b))) (q (q (ReplayFast.packedGroup 6 0x16f62e48b308b6b101403e40118022249205bc3a7016d162631c8b4486471b04191405b83d2016a2bbc6b5118d127e00e89d080f3196403c413986da208c5524107893e04e4292862d020e15bc31287548adf283c79045599e1e14de30f8f12827318b422481390c0214944a890ef0b82041c04885d10c2a11dc2b78acb0a6e219418685591c12386470b88691c2515662ac83a88adf014431682930cce1d0432385e08a6f14948778477020e11245658865061a15bc8548aa510ce21ac81a85770a6e27ea2bbcebd116a353a2b7c5590c4e14ca2accaa510ce40d42f4853786da049416a45338c4a3eaa0e4c6211f4104e62248051080a005420a862d0a4a43bc4ef84a911b207240cd8139173d148e31990988a431b9c37e83c715d913c631384a78c423c7224fc449088b1b1c31e44439dba10b630f8f0087bb22cc708419d876e04be31e86bf0a4a18b44ef8799009e23642548b9f039221940af8355025e0cf41df819c876f149431687990a3208ba1d4c6271c7508be2b88488832717dc36f40b3813a049c11740798c66100480e849f0e720a640258ccb01ea09942668079016632f2074c503093901ae1c2860080b710b402d806b01d214845798385046a0edc2538c0904fa04a431086271afe1f0c04b81931bd503a65798385196a117c32e8a6101d20f7430c832709e21aac1d485dd0eb10f7622f8af3070a1974530861901d20c9c17a83a9074e0f742bb854e81d3009c01f825502f2148c0438445088603a40cc81a1035e2852291c02704aa17e2290c06b07062862278c2950e6201cc12a81810dda0c9a216c6270a4101ce0988a6700e5101e807813921e90fa600f80230eb506f63108f9c8327071445e418393563d3a08fc16f0df501ae02d8183002e016408f81bd080a402c00d801f0046000c00081931af601ac161cd830c3a35fa0dec01b003e008c00b8de9037a35f20c9c405080e11546f2862d0882068c216418380b2180402d819305861b0c313853907d2002c0928f490a2e068c0c184f11e9e18a414c848d0d5e332a278c03d130a17a21f4c03d07d202740c3862109e1148631086f489e325cc7cd43bb807a2ae438a894910c610cc2818ff50a6d0c4e358827a8327064c31689530587047c6044193832618041db809d0586101432e85390c4e35e47a38035046204943128ffb1efe206440187531f010b0e08f8a348327047c02d86271792100447183bb088217440c9865d0625064e245862d0d8610b429181930ade2d6c2da87570586215a08fc11f0036008c1f8811f003e008c00b805b037a1d6a203c017155635e208fc11f0c020edc04e8567080e00f40c589450c42140c27886270dea296c7cf44f1824e0274650886b084a131e31086271f35101e1db860100b6129c31384070c4a02740938f7f1b06012c31684c6880f18942038f7e898f220401a800c894f1adc32e81ab179110d604a8de6876f0164174c6210e5d0a2e35b81aa843718847cd41c184a61ec208fc05b023e005c011801f003614e46ed81bd1ad9047e02c8601024e016c0e0809d0ace14e4313821b1e8e00f4650894510d6109408f421b8cba100429085e8838314e45c641bd808e05bc0878087127a0954080411f8cba3d3c7a989f5053218a43fe41018636155426340718136024c6f3405b8202016c3008071046a2fc2038c1010036008c1f884d3037a105c02d8601041a01c432e838515e6117c18d8535117a1cf40b783cd054605f4270830106a20ba408f407195e601c422f41bd820210d400b882e8203207402c805b0c0204040de862707d208d45f6845f15e60e1404d80390252003443a802b106622f40e08557079a137455b84ef0e4d070659d821b106504060de805900b618040808af3046a00e422f81c10c4e37a40948b7b10320edc0388d268383189c6f34101837a016402d8601020204a414581c0846b0e142028589046a2aa2145c05b0c02117c579827d0cba024c106828b0c4e01c46be823101fa129c46d87ba894f1004189c52117e901c6013816f00822d1c549825508d201c409f41c18252083414584a6820300e40de805900b618043d7881909e2188457983b70072024c32e862504fa1ebc40c81d92076189c2ac8f7b08fa15ec09a8feb01be038429983130202172c0e045598802295c2908d828a6f222c490853c89e31ebc40c809300722bcc22f83b704fa189c6bd8a571eee05b41168b46876f08c43d08af2851716244b98584846b24642ac41bd80b6180429b84f1046a0e14579845f04fa0a2c32185f117d211f40de8bc50c420eda0dec6bd0f2606f417443b788fa105c7b6850b12ba16f41868231076e047c6ba4643870a1014361858913560f741d5819e85d3195435e8793109a0ba22f8cb8f0c4210044d585f0846b016c300820d0cba0e14579845f046a0acc1518605879a22f22f8c6251ed517a63128b9c8b0b0e14579872508bd157e31086251fb9156648d80148a6f01642788b8c823f0044020849b02de14f40e487cf0c0a309c301811e837b18ac0de44f180b60e0c300442588f627d21d1c47b159d08be006886b13e9075623f90fe830f11ec4c0405b80b62072077c30702f9022609e8991093901ae20289851356360202dc05b045e0186011889680b708bc0448061024a01ac02d80ef0d8608c428681870c4e) (ReplayFast.packedGroup 6 0x21f21a2c28b068911160be828f17e510c62d685b10afd10ae220824715c223a220dc00f0502003c4dc428197da3b4a13fc0390fee2a2a11fc40f0b99070e3fd87c7132a1d4a097c91d047e05f2007c525001e012c52b812f092609fc5c2842b0c2210c4274412f907a18b409781c305020d1631186271de10a060e183451da1070e2248445096e070c09789f88387003c0258a570836083424584010386410c30041c3907a12dc3138623025e070c007804b0bba14941408f031e123c2c3168470896f12dc007804b080204bc82185e88983027426044b78836083452b848b025e20f420d81c3001e012c2ee8601033a18b404e81250ad60db43cc8477089e219c81a88c10e122bdc248c7470db23ea2245c00f009617742928401038a403c37d89ad06aa0cf41f283c7077e03e41ed85630916048a20dc44903861494007804b0802106c25b8ab30bc22b640e289708837106c09784910386003c02585dd0a4a0a043118f451e2a3d0c7a0862d0a32277c3cc852908ee15c44348e7e88371124222867d0386003c02585dd0a4a0a0420d8f251e3e3c8c787862d0a32277c3cc852908ee15c44348e7686871bec4d6835506860cf2384c125146519f600785250502070c248804b0bba3c9478f8f231e1e18b428c879907de11dc2b8867c8923149400784910c2a1c2242fc023004236fa39cc01d0e71215e54189c4866b189c779432b813a0cd2178c2ed06560bc2426c2e91da1210e30f89f6907b1004007804b208520de01689149047370c04b8ed0903f187c6b3443d848a10f220dc00f0096106a40ac277056e1df2007c00f102710044ce480d87022b5a083c12506da041a404c6230c3e3f1a400cf870c3a3e2a3f7c9c71e311be617e817c8be300740108d28891f3b740108dd0891318b41b44107807227b2007c00f095a041a007c7ef0912003c316848e89531ae42a944898c5a1222247c5250802277c3cc84a911b22002244c00f0a4a25444ef86f90f32185424785f10b0e12241984801973e178c4b847fd8c4e07223fac6271f1d1fbe4a681068fdb2d7475e47d1928219323e6c6251fcd041e08387c5020e0ba21a2cba106891f1676887c38c3e3bb23e0c7ef1bce007c768439f9d66008c78c40a5814a0e7a3b2c61d1e391d6e3b2875a8f733b5c00e8d588f6f3abc00f8dd28f67187c6e447b18b7a1b1620086c48f4f3b7400d8d868f431ce400c8dba8e2b1c546b180191ba5041e2008107002e204a331c8890cc51e765a88db3003234ca3b2c01d004234923adcd6d0032376a3abc7571b0e00846974757803200746f947399a8a008468f472f8e5e36140108d2c8e5f006400e8df08e3737bc30e8dea8e2b007438a47179e4600846ec4715804225dc69146fd800a000418a81f303f227a43a9467d90d21802331c9fd1d5d13061b684c08c7b2fbc76d45a7803e37c2260c56b099d041e08384490b4d11c63cc847710d1041e08382ab85561186719861d1c6d0aae30f89b4825f149424e41078386041c16c867c820f11c415581070892130423085a7025d11862248f4f1eaa18f42ab856b08c104be08382ab0982083422486231ee63dc4097863d0ad63a22230c6630c22118231ec283007225b43ee886303723fd44578864898311242d384c108920aac083863d024a18b4331c20d0f32198c23b8815111e04bc74a8e9916de3a6a331c525041a277c3cc84a90bc62194186812f18ae3a5231ec09b00722c1c006886b1126206438a847f0506272c33d81d50cc63e7a260c4490982169e35c863c898311241558107041a1304092812f0af1130601c8b0710320c7c30f862313963f8a155c5a70c662e8415583b793f21bf2155c2ab0e2e130409283b716a5130638b81250a4a013c439804f0a4a15e42b884c08e2f041c38b8039160e20b440c863312a2185438d87259f5218747cf471b807220c238bc63300722c1c40c882d0072187c31189511fc6185441847159f4618747cd431f8c3e0c7a37ecf510c3a3d3237ac2fd03511b7e04d803908fe226236ecbfb11991ab630f8fe28a47100429146a5812e36ba348c81d07b919f63168ba10aa50aae32c82aa8ceb11fc1418a6f139517a62f4879c861f2f6c18745a78d7e100484b4553966a14cc37a8ed48a67188c3138efc85e308040be82f106e20dba283c6590a4112262a986dc845f15ac552836d10ce40d446085a6833b14cc76e4107820e0b6422481070a0e0674244862d0a4a1e6428c8f0f024a08bc73b44898c3e11240838507033a12240978f13024a39f2244c1070a0e067431685250f3214642448f13024a15c473e419d8cea041c16c819d1e1d19d630f810705b23c4c0cec107033a141e028841b805e106a0cec62d12a6041c33a85070cfa0672283c5071136386a33ec62d174228ba33ac1070cea187c2838d670066388233ac61f033b041c33e800d10d60b243168449033a19d2117c22f025d19f604b809b106e36c233acf3f1cfa1e6423b8aa48ccf18541fc41078386041a329c61f1e79191e30f8e1a8c8704945e0431180720c420ebc62b03ad18e635a88f68c0f102c49a45f986e22ac22fac3e312f10d7e1af86068be32034592452d8c5a14b2218c54b08610ed62fa83b48bc3174c38d45dd8d7e257a114c6390451172e2c38b8a847f009411f45c9880a251a2e0c0971611)) (q (ReplayFast.packedGroup 6 0x2cb2034c65f038a1aac201900f002e011c09486930c461f643fd849702ba1b7c201865f1006059c6ad843900d203ec0b886608def0af41ed46df82ea01d4330c32707b5125e186832905aa0c9c497422984521b72239c1d3101e0e248474229890627720ffc12911ed047e32f849681ab3b5c08f8ed31d7a08a42398e0b1da211ec29c8edd1756159476d87a912da1b0412083330a06218c43586e71d5e401c81d8ff50c021b7c58281ff024e1dfc0dc805d01aa353a239ced108f614e476e8bab0aca3b6c023874b0d820ccc0ad8eaf0dce0d9c01e860112fa19840594229823e3af44958edd0dee382c01d848104523abc1418a07112d08a64958edd0cbe01341148aaf112e005c13e8aed08e51bde08f8ebd1256100c8078047002e0604757803d0cfa281c239cedd1da639942b48403147611ca33ec65f06fe071457686ab05de0c9a0c0cb3310b60a441978611165a088c0c082dc8cf311ec285855d0f5218042ab85848cc325ac3df45ed8d761a1a2bbc65f1d9639c416dcb33065e14845768c89009a0b6c308859c888b1aec29043e5871618bc22243cf9d761dbc70c422f8e8a198433c414d999e09ec1c983e5070d047e0a682c912363b4c4248ed108f6047c705803b013615dc76e83cf0c0225540598567045e19f21e7ce0b0136117c57982b30d7a1974705803b0c5617b42c282a30aae0f3c19c8afb20b917b613e899f07160a3c6a7817d015626c46e14577813600ec23d82c910923b4c2b285c312da2b3c117c50310c6401c7fa841d045e3abc3ee8c57160a06e4186805d182a353a117c03b046617b413e81b9119d047e768847b008e1dbc757803d023e032c300809d0166159c4fa867d002e218c4338503002a40d4117861306ce241c13e888c845f1efc57182d4819719741c28af3038a26a43558557064e417419480ca823f3b4423d876f1d5e00f476e856520ba140c3158577023e1804059822f002e1864805411f8ede3abc01e8ed11dba159482e8503023d15de3158ed108f61dbc757803d1dba159482e8503008e353c48e8dc30aee1804059822f0c321f8a2bbc76f1d5e07144d6857706d6154a2bbc6ab01a10dae30a882503ae1cc437b819b06d615da48ec09700322b3a48dc14d1233100c32f891882ef05dc28d86fa9233200c2a949159c2a3adc6e68d5b0506242e04980aa9203200c70a488f88f6120470744978c5e0c920a6c2c9092e19747698849111e3b6c4808ed108f61574732838515e609f458c8eaf009a0534705803b10a215ec5368557002e1e0c86882a8920301640318eaf1cca013455780171202382c04c88d29203016447aca451d5d23ae480850b11a6291c70746a588f602ca21dc43b11ea1a94707443b91a6263423d8e0e80c710ec031449785923b4c424888f1db63b745d58ed109063abc24b89c91cc9120e01e8482892f3b6c7698bab1da2197c20b890b007600dc7058d4f052207140a68af9092e2dac1bd811511d5242e0268edb1da62eac768865f082e17ac454810d061a125c705848110e2225a24bc903092e226a480ce17113e3bca47ec0951b8d23de2b4836d144523d62bd80931b8d23c623d8904890704a432f84828cfb159c80d428593960a1433e40ff887203fa474c61f08c63722472c49f1ab9238e6a68037130a17a22e5cbb71ba115ce27e8552880f101420384ea81c32afc07045618ae613b20abc587080a28ec0d68ac90336177c0ab83d70b95139e2028587080e43d456484e709d606bc30a856091bf299478448db8fee02ca46cc4130f11234e01d84811319231e006885d0a161dc420588fc847f08fc3b3464b888e192a2f6c50311ea223a2c4c1270252398a19dc33b0bda1622460cdd11b9e3734459c6d5061a0432458c05913b922be28588209137011c0e28a5f135921264248ed2913312046054897911e29c476d488f9da6142c76d4889954e353a441c0491541220629389d690ff00ec01e8e0690e70c344b540ab803202aa438c27d218921964388694821b142c0864845941a1a5241ec7310455208601e8481050629c233ec48116dd1666240873e8ae3310426d442f812a10ba239cdc31db602544a2442f8ad225121f7c9e11ab906fe2408099158505a602786270cfa016c20d812914ae100441e81691b0a3eb401a85650c5a1cb404b857082d3295c20d81290cfa20f402d84010c5a208411880350c4a1d4c40c88170fae1b4c5bd8ffb206a025c54382e5108a219487684730a62140c21790e5086610fc1f7806d0b3206fc0b44865947637ca422ca3b1b652086316867d062a016c106841b02520b2452b84011b0e159442280791b021c4441085030c0228ec1a148458252182c699809b084d20f600080030036109c6c2482182520db44e04799813600cc396c845159d19f63138261094d177652b84bb05222324186891f0372071426086008ac721d423942618c4e106c0948563003618b42bf8a570c42177433e862100a210047198291038a28ec130467d813600cc39685651f411776028841b0c0222043fd88b502523e844108e328aff197414585528ae328ec6f8456394ae0fc2213c6fd084d14a60078401180d14964b28f9684c3247c43f41db86e609820c7c74703b6063a0eac9cb213a075228cc02115fd12de7fd8819105a20c2245c327120d11c601c8b6114fe) (q (ReplayFast.packedGroup 6 0x1f0c2028bb70cbe139c33280b50aa5035609287b4816b197c02386b9027a13f428b856d0662121c28e88ff099603d417a86f080d3002403480b507ce035205ac069001202d406aced10006000406a40b58cbe005c2028aaf01f6382c09b80b51da904de76e8ebd1db60a140268eae81f7005c202900e80d3002403482351d7a399409283e71da211ec11a8e65013a260407d803b1c1503ee11a8e65013a260401e88f480d301a40048573134103e62028bb6819b1a14134406980d2002476e80cd1c1600ec04d80d5930a154a066c47b1d7a3b6c4348e65001210140e280cd032a2edc0688eaf06860c5428180ca81a3011c148896915f2247c26282270c1e13d2058c1c5080a403c4b48af9098a02c4251857d21e903360048405201e00dc0138d4e817b15ec1a78ace80d33b4400480690d7e281205ac61d10063b62034c0691da2002420b865f016a02ac75e81251cc902d675e812509ce3992034c0691da2002420b865f01563af476e8edb1daa3994705878506da1e6c2408893118608ba055c587062e2cbc64f84ab0be6177c03ac19b035a11d2034c00900d23b4475e803d09ce197c202900f1dba3b6c7328785096e0c5423c836d012a210446287491b8602f44b340699da2047c7574009801202fc06a4009816a01a406a800900ea049c300837f0a72056c07d4075801201a406a84170a7201d436082410666056c37383670c022b3431180ab08f627d404e88670fc206440dc80cd10fe236a066c15b04320ccc0238b2302ca0ac429588d501f102ae19986d51de101d629c80fa801303540348009140e02ac0938481007601d406a80690012281c0558127019a24ac32f8403082e06141bf8c890a422bb44f0810b05de1844159825705462d241e6889107be066409d8581026e04b40b08c2306c6194203ac92b059201d42bb8e730a16057a055c481007603344958403015606040c2809901a2005c00e8b5707de198c4578d5e830b39cc73088af1ce10606240803b009a2abc00b80d101322da2055c65f08060dfc644852115da1aec159807505460f340cc81ad13c2188c48a40758cbe0b6a004c06901aa002403a81271bfe0dfc085830e80eb197c2018075030a385a03ac92b1c32197c3118e150d761a1c29083671bfe15a4511400980d203540558a07024e0024495807508ee19f47398e710a16108431188591cde229c45940ab80d2281c03480d5015611dc33e80470806403c0c0892b0cbe08cc01e8ebb1d7239843c2850b0ad2284431183670bda3ada119c017080603441198e71012a28ec6e742338a1617ac311869311522f5446087cb1ce622cc73740d1918e0034561840b1e1a165c73840ab80d201d6847892b0cfa01d40e9838880d303542fd806901aa03442648b5d01aa223c605836b025208cc001801d01560ab430f8eb51aae10441dd42ad803a000c6a9839f081a0ab2055c021007602ac4bb88db0c3e180457983f506363722119c41d0f8502ae119838b04fa0a3c143817d063602aa20ec03b0252026c09a800d08121fca055cdc7133e024c0558d5286d7302c01d8129111e19741b5843b083a026c33c8135145a3ae221dc1290876136c300809911d5136e18d865d070a1cf41f2443b8076223c1b5843b0a163bcc6e7809b206224b2264c0630b12132402c840314862772264c06308062264605803b16d20264264801d07de142c46c44c980b2231c75c862311bd034606a80d116b9057e538827d02bd034603480d1111e035460584c9081a104459487c2899304a401d87c3013604d4006840910f50dae01d840d0822104c59487890a163bca114c607126d034648c80d0830b188c48040d180d20354068822906d6120401d8403009a28ec0c2436b9c3237fc0ff8e1681a303540688228830b197c20b81850aae0a6e1ec908f193e1ba2068c0d501a2197c1c588dd02be0a1c12c83e5074e067c2ab8c0b0076061609486b30db9057e1c5862f0cbe2fcc12f8b3881a304a423b84811982423c70c8e170aae142c26f8a2310da0d9c317900711462d5458e86ff099234c439187ea80d301a405a40cb93263fca05ac5fb01a901d6201900f008e197c660871301e6132c0af80b500ea13d2034c0d516ba01a40c2836b0cba0a6c06a84db01a211ec09488db0196180224bc27304c90dae0c280d50ede03440c280d506d6160c23d88db0c020714355861f0a6618ac35a8731092e09a4132822b03f601ca2c1c06909b71f0c06a4497852a0c9c19489ad08e7266438c436b81aa11cc23d88db0c0204a430f85331e020dac2b28b1288e72b4c06a418580d203540c28a4501a2197420e847b11b6180432e8129082e07141c28af30d5626a419385570b06417444d850306aa1bea20ec1291de63acc1e7c47910ba21d452c840b09b5061603480d501f710b430f86dd17563bb2034c0d516ba035408f88b100d2034601e89dc80d308a402381290cbe01a40bd818501a215a41b680fb0a06059418682d5104e20b441489dd200e1b4c45f8cf70d2a1d242058677083903ee2b4817b0252167c82e830d08ee1c4c0b240d1808e04a406683cf01f603444b041858cbe11ca068c65f061a24ec42087b51ba209e406840fb8252197c20186930f96172a034c2290cbe100c0348623030901a632f81c50d5601a428189ad16920ca40be83270dee) (ReplayFast.packedGroup 6 0x38604787c511120f7431d805103ca11dc0f1827d025e1ecc1174033811e038470c8dd11abe00cc20a8f068067003c77c812901260064019800d10d604bc77a892d1db9088e015822284c3188c7ad4245809a0782111c727158e2cea0fdc7e1206a03b20f0c65905262a8c3a080a903f609a20dcc6b90ac217fa09bc0990e5243042b4813709aa43ea0c2c4770431023e5e4808f143104de04c8864825f00cc028863b025d023e047881c81db414c075408f8c4e023a075c12906da15a4099818505a9023e0478a5700a218ec070841b025203ac076801b037204dc20a8f8881db10546c040eb811e106c0948a5701c203ac00d87fd13660ba2075c2611af5024601980ec811f003c07084ad011e03ac5dd8627001e023c11180510c763e646be865f03ca078423b80911bd2091474888b50c4a22544b28528812318ec02881e508ee003c32f81e1011e35f40198f99012603f406f82af0122224c292408f8ba2091c347844102a6023c6018add162d03ae070862701d50616439819081d704a425680510c76003c0f181e5051e0a1c07581850c420da404886c91bd61b940be8737087909160f18287051e18ec02881e50cbe12b44d8845b02fa10fc1da82450571061631d805103ca11dc0f1827d04320fc2076c09301d904be0f1818503c903b607e80ec81c303845c980e10cba0c3a070c12f0afe3b3c07083171dc103862bf80e10c6a0a42070cecf1c1a0b6c070802700863b7c77282d10c022bcc22f8015051e184c2ce829c85a311fc01381290ace25543ed816f10ce140c0b1903520a60c3426e886105a103860948e0d1dbe026c6a889771296003443580e11dca0a4c5798e6710163b8a070cedf0bde1804579838504fa00cc04d87290fbe26bc23f855701c104be1d68325025d090e1838772825f04bc313840100a228ec04881691bce29945ee412f825e28d43138e2d1af2379400d831b005635e402684db155e3a347bb85ef1efa16541f2412f8086189c6f28a3b0636184c0b78243025d0c961d683250252106c51a4325864a0d0452b865d0c4e0f7c40e863b00a2079423b81e304fa189410c8a651b050f7e312828b1f150d063138f770c4a29947bf432597920d040b4429d804e05bc1218469027d0a461498b3908a61a6432e829d04bd0a363108a408247008c00f8df280ef291403b411f8046169a068c47b003600dc4c04077801210140248a3b0c5e0c9430a800909660a3408f84490522179403b8049218a003c09180d103a605642c984ec877b361c7d3803713090eee0e2819886c7101435c90ae80d301a476f42278c6a172208fc11f06c6089c1744363823e089c3e24077801e01da08fc363023e0ba21b1c009001e01a40c642238046088a004ca450011090609381291d09088e00d8d7c843b006c01b876a83bb142c0ee41c994ca154a0dccf8f04c23d520c0cbc91d9d00260048c0913c500260e486270482002411186010c762ecc0e4821d0856232418680d1037210b40c084c116b906063008ec103020d8a111c3df001312cc0e4862700122a6a0e4c21d04820eec1118bb307be295c30081c907ea30141b1c63b11920c3425d856906da167c267850303720ef44298af8839307241dd422387760904024811f06c6088c5308a3b0c5e2cdc30083f507de28621fac09d08690fbe464830d06da133c0dc80d086c7090408f84b304462a3c3008a61002e3e3c7c18fa706c6361a1ddc3bb176618ec1ef8ebd1dba177476843df8c7620ea1ddc4b300123b3a113c2271495017e231809700bd0e7e0048ee0848309041118a60848301241118a3b04810cbe31380b08447184c30b8324828f051c2d5854e832b1d7c0ca414f8baa053a10ec291065e088c464821d0c1e0d644ab438b8c4a3f4a1c4c6271b090dae04e90230da61dac20c8aa486c700dc35243339fb63e646ce847b0ed90b060878025010d0a36317828c853f1f4432742278c6a126414f822717ed048e2fe875f024603d2113c04901ea0b04113433186fe1a1c308883a83571aec0d542db85b63b3a18bc00f15350c3e14585e885b7188c53442ad8096197c24983f70bc20e22120c1c501a108ce31b8a16845f353c6e182198066242a0cac5d50b19061613e84771215055632f8ae6826f15943cc40bf880a28ec363837f0dce055445e40b5949a3b72058c00900d202942a94077910602c40e28af901a201dc09b8611097501a605a8069017d02d676b8069801201a405a8185032a262c00b840516ad065611a8601013a10140ca88e3075a3ab402083bb139a118c6e04195846a180404e847b080a04944c0803b007a06547038a611559065623d82350c0202740928981007629146054185816a01a400483e70f85060647e8600816b061405a8069001206040ca887f1816026c30f89850a650656202804d14750606605803b030106160c28b5d00d106160ca8185016a01a43e18009080a197c30f85331c223ad440182850db90656034862f0f86002432f807d880a187c03e85328157197c0554185885a01a205ac069016a2d7209bc903038a101c2ea8af9022e128a05ac0b500d20024202813714c22ab45db8180826f02d40348009080a01245308a3b026e10b20c0c61f0a6637240b2c097130904de23d876f01a207143008125013a21a447240fb83a20e1a05ac00900d2))))) (q (q (q (ReplayFast.packedGroup 6 0x154c0fb80a7027201ac02b816b024e18041c187ec82d705ac7658381021505ae04d847d0076142c2ae80db131a180420883831d79015e094809b08fa00ec02b86b3159e3b6c208840d1651015e2b3860115e609f402b88cc80d702c40fb8553014e04e403587930f52140c412413982d6077409c86bb016219640ff8521024e18020ffc0b10cb211f4224803b03fe2bbc3598ecd088a2b320eec16b016219640ee81270c02089c3f641dd8162196431886b508fa112401d873103ba3b342908acd0d1a41720eec0b10c62026c23e81a7015a140c5d88ebc82d704a40b581dd03ff3c340568eda83bb02c432c8129007607fc336416b816218c435a86590e62110c094809b08fa00ec2e185650a06113c38e9023050d02b604d847d0451029e2a980a700b202b429c8ec0815b016435b80b10caa00ec09480ad1de6142c18a8629107211e4420904f0da622ac39f81dd0e0611dc12c8846815b04a402c80b100761e4c0b58dc70f82024c0ec8bd9045a04c4056882482d71e4c31886b70b2a0c6c10f873306521c62053c55302d600ec058865905220a7477a8ed11de63b0428586bb0a42180409980a7130621b214ec0b10c52196420189ef0fd90a460588659007604a41488ed1079e3bca148c4830db905ae0b580b0850f0c3441c424786e62b02035c5570ace01ac34442278d82148209ccecd15de3b2a06ec03906da04e426080dd19ed07de00781f70319087e32e8436843b25cc05841f7895207da0ffc47910b907de058865920bd01f6314807c82d7154c0b587c483e73b3c0528c0e83c70dfc085855283c300ec5e341c98d760bec2e241bf8cbe11120ddc0951c01001600280010ae21dc206fc0dd0321029e04c8569109d00ce019804385ae154a019c03300860914058404d8076037a021c81d0376029c0268033037e010c0f041bf839211f420b80e5037d072602181e10046105c0728f89090206fe0fc81f703e6091c3478a730bca087c53b41bb814e013402184030fc5029e31380a7152906267a581271d0504167c485991f1903b604c80931b75029e05381ef009903ae23e8064814f286407580330076013402182e91812154c04d847d113e04a41238acf0c02029c55185570aca224c07687fc81d7013402181e1089200cc0828c0901d6154a030c09d20461b4c3b5841913e901360308a19009a20720c1c6271c65018e04b8db2809b154c01980630112013205ec47d013600ec05e404d8aa6018c35c804d05d214ec1b4415f8e621ae437583a5170504be7c8876d1b3104160e482e880c71884313806302523e42031cc09006600ec2a9804d00c6026c23e8b07159e224c2ab85650ffa2bcc14980ed8d6e197457983850ec209f43c784c680c70914019804d0aa6018c17480eb8806197c0c4803b0dba131c3fe850b0902057a031c06305d10386239871c81bf026c23e890481a3120423e8fca809b013450c408f83063d52026c04d00c2180404780d1013202743f840d18806023c04a809914762f92047c033011e037c40e836d024a00ec053877f0f7a20b442e887510d61f8438482d52072041417282e7061a1d040688fcb1b2203ac7e1849d0a061b347c440df811e00cc32f81e101be0384312862706c638da070c125006603847278d3b006e08743de882d0fc203b2070c403024a00cc31280e1006e34e469e81ff100634fa070c403001a189c71b8189045d037e0f0865f06da04940538625105a1c2416a82e505ce0c3406f80d10c4e0d8c7d140d18076076481d80a701a1037e09280a7105a1c24172865f03c2083406f8bbb024a0db4053882d05aa00ec3de87e10efe21d4461856902662bac284819103760c743f388d70f221d2206fc12506da029c41682d5061a1c2417382e50076076481d80d19126188443880de811f0494019812f037e023c0708d411c961ef481a80d11ca6078c72d8741053a0c344428e5c83c7127c71d40d1824a003443584250ace396c4a287ad1cbd023e0df812f024a00cc04780d1044e29ea068c7f101a22e52047c08f03c229ea047c12503c62e5401b849f011e38c20f1c1251a6e391471780370872076441a87d50a06142c19d8e48837f04bc0928033014e1dfc416885d03c606fc1438291053a36947e78ba307790a7631a86590b690a461c587cd08fa1d0418688851f561db46d442878fea227c58d41bf824a234c28181bf093a189c0ce41bf807604940df866f0efe2174143808f06650a1e6cb84391f1d078e01981e30cba04943bf885d03c2189414383631f963e8c5d18da2850f07843138f9300763e2423e80b283c700cc3138625024a234c281803b03c612740c38f8a83c704943bf886b18121094174412f824a00cc0f183a90cbe0f9c313812f006e34ca097c40317fe1894006812e845f38c45758e3883c70784019862503c618843138fe1024a1dfc4698503045e12740ce422f890200ec32f885d080608bc3b68d9d1b522bac0c48daa845f100c7d58f9903122bac7d641e38cbe049401d86250efe100c1f38bff025f29943108fd715d63f8a082c47d1549037e01d84810cf619fc06f87870209038601d80371a81023e04e85670745014624082188067023c0c6808f0fda00cc0288401147500ce52b800f011e00cc09485fb109100ce019808f00a218ec070841b0aca16f4444879907b9) (ReplayFast.packedGroup 6 0xd8c5e782ab0c4602840928ea71d5236f423181d48143029c05e407580ea0172047c4fd138501d6036807510110176036836300ea0aac036808f12e60d8c2028bcf01b60c54425818500ea0abc0be800f01ca1eac01783a50f5608d408e82c308fa0cac01e86c3014237b46dd82830a1a049456f805d1301028616b80fd024a25bc74a83c70141036e11a87ab065600f4361802f1d323e9409281870a1a0cec397408f80da1eac11a851307ea04946f3840512e60d8c5e78f891c5e3e341418481062a2c6410c83110a0630346bd40758d86101427e813d0d52249c1848b730dde1d3431f861a80db203403a806d042901d6406807500da197414583b680eb01b40dd865d005e023c06d8aaf03ce09c44258031080601b40c28bcf043e1e344898075072609f44fc86b7124e0c2485c82a9045a18fc2ab82130dde206427786d309ba135c09382410a163a2a06dc06d0376023c03689f90d52249c138822d10961eac0c2825102fa0a5c06d861f1c563da41368de081b73d5c7138ddd1ae21de47af408f80da036c7a4808f1c4a06ee1db884b0d52249c0c2824b05b5023e0368f4708061cec3d58ddb076e249c1168251011e1de46b640db80da3d1c06d8e250f56212c01e83b7061206ec7418385030a122a0ddcf4d1bb61a5c529875a81b71eac7a38f4d150a036c1db83ad1ea5018e224807100c503b607681bb1b6506a643e8ffb05c620640d4822d0ea60ea21c5c0711c5d01b6409806c85b71e3424542cb909609245c3817c825f212c1248b8705b5041601a8a5081ab0714023815c80db212c32e83f9030a041435b86a9124e0c241d682710f1a08b41288221091601b415c80d5177e0e4c1b482a904fa18fc4d18557042613bc40c86d3116e04a426e40d5852e051c06a87531032187c8118e3f1f7237d44968fae81ab390c6fb8fb304da3efa036c185109619741fc81050d5209c43c6848b061208844938251045a0eb435b86cb005e00f4097840316920e4c2df83691356440c13e863f0716108c40c87d7079e120c18a80d50872007403687c915c904be01e86b70cba0fe414b838b079e1d4c40c8817209e229c165861f1c9a2a2409743cf8c3e0ed672c8da11fbe1de46fe438b807a0eac3a98817114e0b2c7c98e311bd21de46be4105820a0e2a0a3ce2d1eee3dec7c08f7d1bca11940ea4105830a212c157817d028e04141da83a9090626da06acd4701aa34aa1dac72509060e8a082c18510960abc0be814706c619741fc802f052e0414199c2510665041608283b5136e0ef601e81c310ba2c744cb43b58752041639283a3007a070c42e82ab074619b408243ab9c7237c47d287791b09051e1be865d005e1af45e787950ec226243ac83ab028d0b2e18a82cb0a1613bc45c43ad924e092c12883090d6e06143158731075a1bb43c9817d06721c621d6c6b70c56250c39884ff0dda05f43ca88250e32152432543a98c461ab21d2c08504a22d1a1d1ca311f2101d632d858b10ee1e7c64f84ab0bc617cc03a438b871629ac7bf438b8c4618747bd40a7881a029a1c0c64d14ce194214bc37d0cba18a43cb82970d360c7435784a50be617545d64363909606141578327177a05f21a0c1c711790cee1168333968e081a192c50302c10c762c786a2863700f44158213061a09f41e943179c0a187470142af84e2092c54b41cf839e0aba187c129024e3a1a173c2f504c90b9601c80351a6d0ae601c82b885b705f40e8849a85af006423842d186ce284a166c36d0ec50b0658f827704960ffa15cc03d17ad0abe2c0837b034101461418050855b2c7c41b8277049604ec386429d8b1e19644918269052309c4127c37b02f908fe00c86088467081c12588ca8453003c15641078132041a0ebc6b503ad024600c80908247048c24742278e721e8210bc85f0f6d07fe263875c83ef1b042fc41e5807e0b020b4c1e902d107760128430832700ac393407780ee00ca0c2c24f0de90026004803282d71ae482f4045808a0f7209cc1290a1611e42b140df825211e205ac7f7047d011602281f713c5015e2f98192808b00cc3aa8057031a15fc0228a570f61011652b81f70aa6015c0b58045016a037c3e281dd050606140f286c50c5a197c09c8bc3050600e40ff8479112a25920ffcd5d0432373a09cc2831a9a3704027813883cb154c05a82330f89061601c8ecd1abe1b146e880930432280423b86a71e19037e01c8eef1d8e04a43628b03012628042968f04816b07dc2a9816b008a295c3d8809b007202d4141847f01be159448286a1025214b476540df94ae3b346af812904321b146e840b5813600e47838ec71dae15940948729001a0b3443a844d081e43b2022c0df0d76042c36a837f061a061405a804518ae206436984890c023b442098694830b12247778601024e274a06fc44902161b541b3837f061a1804566818501be011676b84010f72008402289f0830b315c84e8954816b100405a8a63091d037e093809b00722dec39480b31032430406f821682d719642a9883f02d612b43e2416b8aa607dc52b87b1030a026c32c84010072200c0ee8b7b103220b40b585651d9a20c478641dd82522d7442441858d76148a0b5c633009e1cb209cc18503c9015e0fb805713c501ae201865700d5029e5948411026901ae31489ee80af015c019875480af)) (q (ReplayFast.packedGroup 6 0x17408281a301d61d5c113872f06da0c5408180dd1eed03ae094802f001a072c4358df11f023e7c0758f8c820b04a402e871b01fe053c4168105044e00641b6870908a2360a082c02f020904de02e80911096197c1e5802f0252014410a82e306121c6c07f882d029e1c241138317020b04dc5a9409180a202447188de9020a204c7bc410580a23e4451c8051005e35f44258927045a1de41208f928123204c028805d020a04a404881a50d52249c0d18271045a0614094802f0c16212c14e817d028e0dec0e383ab0342070c285855719550696017860b10960aac400871b030a0abc14e817d06f6071c0d08557030e2474161418788fa11fc7be4105805e212c1db8d6d1bb638947a3892701fa024c0c2822d100e0a747a74091805e01440948091041208b40c281290cbe00bc028860b1096017414e81bb053609f42ab821310321f1c36984df01fe068c0c3810500061cbc28583151bca0b5c6bc4187845e38b2082c7af1bda37946f982851be103fe155871b0f5e006416140918cbe00bc55781e704e2212c17e8309053a06ec0be82ab079a0f1c2fa8091025a21b443a8161200e140c07f8093020a0b0a07fcded03c23792048c65f005e2abc0f3827110960bf414e817d03760a6c0e380ff0be901460d78051012224a44db409180a20694425809100ba061c0e8c25b03a1098609289a4812301440c385e7136e187c35489271d4239346fc8d9904d608b40928090843300bc805861710962e1c07b418780a2061c0d2ca55136d061e0c382190465061e017882f00ba00bc0c38c010349061e0c2802f1096014414e89b70c3e249c7268df91b323f540c38fb4835f0bdc41b81ae846709dc017823284bb163c0e741cb82521d3a0dbc02f12990146017882f00a20bdc41b8051035f0e3412d894e826f0db409480390f5e04dc416876880a306dc028892903960fe2028c84b036e00bc028825b064e0974165900b007e256c30b8269078603c40d78927061201fc2db425d836e096c425805100ba0746017900f0c2e0f2c13881d084b700bc17e835f04110746193817d03a2075210cc277005e06b4088884b17020ffa0dbc051005e212c0db8b872016185c07b41b780a201740ca41a5909600bc807806d038a185c0ea80f704b22e420cac84b005e06140ca40e184ea0dcc408405181c2294c02881a5043101460708a53061229f40708309034a00bc4258b87053a014402e81b684430dec0d685f516c506de30f83a9017a0aac4048a890255069616780e19096014402e802f057203840db88370412082c116826b042a069411080d90c3e0c3c4638f6d1d4a396413f8fc8842b00bc2db865f02e60854663825b0c8a404a10ac65f042a0f64847855b092a12fc809425b8cbe331c809860d160217dc2ea8b20836f03840db8219861206ba0dbc30914fa0c240288219076d038601780e1106e0824105822d04d606dc110c61f1b163d6471f8df5025202420dbc02f01c2212c02881b7048206140178209045a082c41b82b91096088448981cf06f60f3430f831b03420ed440c85570a16413c369841f0816135a120c185053906de01780e1041208b410588371096014402e86150cb2197c12d825d115a06dc1a687231142071c1e9831b0c3e0c3440b83b5114e142c38041b7836e038618480e114f9086624183a881c30c241db802f061201441de83a880a300bc02880e12016185c165829504d20efc09740d981b2170428940e181c2014210ad08f07b2327c59585f30955072e32f81ae81c30b2c017804102de0ce45b38a9307862d8c199405180ba01440e5802f106e082442580e106be088419381fd04d20f0c48f41fd8c2e403a070c84b005e082c10480e1030a03de19381ce81c3183c30a865901ee0f8c1b0835301c1075656d83db098a13d20e5c02f00ba01440d181cb180206be0d78a7c839f09a41488264839700bc17e8303032b0a740ca40f7864e06ec138827704ba05f40e580f683772cb41488392832b0c9c15782c102fa0ffc1bd81cb072603de0d08199032a16c407b858d0bee32f2028c05d005e014410581a304d6082411688370376188c30f82ab132e221c0488dfa8377017402881a3036f06140178209045a212c41b829d0c46187c53e831f0556265c3bc8dfa834b17c43fb822680a30bf41818309055e05f4028805d067206940d786231eb6390474e827f1f6106be40480db0af106960e3837b034206642d8812d0b1a174c0b040ff8aae04b419284de80a30bf4181865f005e2abc0f3827102fa07f448983f908060c2431587ff034a0aac53e865f00a20c7423b86230c3e265c44387e9003a03fa028c6230c3e0c7c4cb888700a237ea0d2c62b1692073c0e3837b034206642ba812d02c2146c382817f0ca2133432641a3861200bc31c409195e210240484187845a1de20a7cfab0c3a3e8208ec391034a1dd206dc03d016902f63118b40814f05c43e9407580720b9452b8e3c80db26a402381c5077606bc2c685d30d16053a02ec06d07ce01b416c806d0346003c11a87ab109606dc047805d00ea09847a3407580da01d402e81a3046a1eac42581b7011e02860078a7c80eb01b4007805d0f5610144b98363179e051a02ec05d00da08d43d581a3109606dc04783b680bb017403a806d034608d43d5884b036e023c361840512e6) (ReplayFast.packedGroup 6 0xbb4105862f047a0a7c1078b4b08b226fa107c89d0a9a1c3a105c03305e228aa104c0970a31081626c8204840713c402241ef8022016c022413b82760e1a0f3c1e1057a21e20f0c96317c621e20aec37105e60dba020c3e300820c840ba816316fe05720ecc1ef1f0901d601e80748153010c054829304de09a20ebc12517c10746198822881eb00fc14c8499121203d20e6c01100b1072e1ba8554838701041948ac4837708ec004412d821e00fc0e282a7025a27fc24681dd0961010e0218076836f191c71041b58156037606e801100b6087206ec05b002202c4022829915e6180409280dd002202c40228cb506ce278c2b380db02063b6a06ec05b002202c43148045196a0df432a829916d62ee401e86bd0f26151c35186b108ee09ec10f83af0e6a140c38c80dd084102ae008805b008a06a420d8a57015618045558017002201145d981b511d2173401a8aa6836b004476a8d4f1b8600d434b40ab8022016c0228af30512117c0258401147602ac13d41a980b60044771873b0c3e06a20d7c6270089029e32c8299177232d443c804716d60dec15e817d0652029a0d4c0111d9e016c7c14005918e1034209800482970a6465a8591017612640a582990dc200fc3a8869f058a03d20d2c1a5024a04a473d41a59cea049c78841a388f610e401b844a834313f44ea815e833313c40f48076832b374c0498e1a83134244174418785f623ca0b5c1f70215059e189869c8227004454d40e381c6044c4f2819a829f18ac41e41478daa360a0a0c0110c0104f61ce878a82770a841e183da826f159c4a24117807e05fc08b89fe826b00442a9412f86da15a40949053108904b6087803f09420732075c02901d504161c289a90b0903fe35c823681db03b4138893d040d03ae12480eb01db1974076827505b503b6173820a81d7093451240e58052306206ed04f050d031e06387a480df2a8403780c0817b02f417c86bb14562d0c1bc837102fa2bf439b834b042103661bf86e7169a0eca068c37f033d02f6138824b164d021631483950ca21abc223407384a201cc04240ab86ee0e9c1dd40a18cae05aa038c52700cf1ae40eb84ec809f07ec3de401180220b64027405d927224fc660404f809e004402e807100cd024607081ad04ba2052038c277040610144e6802f0596212c58f883707f2083c03782210c2a1df406281b5027611b434084ea80cf013c0088405005e402c199404f80221014017900f00ba004404783b7009e034405e805d0022013c047807101420abc02e801101b203b4047800f0572019c6bc8f831efe3ddc6f28e8d00320db42b58cb904c22314048406780ba004406c884b02fa023c033805d1002053c0558b5281b300bc13b83f9055a1c3430a84eb09d216c44bd40ab824a03742b58805062a1cba033c0110c56014435f85271342220419c806680e3212c02e804f0cbe0f2c050884b04e205f432f89130022003c01783f900a202ac0388d791f02379474680190c8502ae5a48aaf0cbe1014314858f0c360c741c98485092a0f0c05584e509c605440a083d8815705840b98457171205fa038c05d0cbe0fe4008800f05720a6c2ab814f00e204941b680ff161a20b416988c30921024636c874680e33a541428e98809f06140508011009e212c157817d08c208cc008802f10960a74055807100ba003c1bd8091038e051c0d081990aae15f436d80d908fa1ea4227850310c63fd418d822d041204ec09684e902c218541e381ce81b33e3c7c482851f1903465c0825a8157003c05540a1814202f602e8011011e0aaa050c05d0022023c07280bd0142004205ec05d0022023c0c2800f057202f431180eb01a20fec06c81051b26369c6a48da9062a049406e41058c46007421c8105062a15e409281a8820b3f447548125026903460688105024a02640978da31b26369c33a8da8825f007421c8cd6820b144c7548ea70cea3aaa075c579132e0ea400e8642817b212c02e802f053a02f418f828507510396008805d011e003c31586bf080a425c1b4818510960abc0be809114fa15e44cb831f1012049404c849e81230dec29389a10672071c51f8160811f13f43548927027a023c35c8b73074e2f9a033c5d70e41014620286bf0ffd013e202802f09fa0c2424e8ad102890046008804f04ee0212027c011009e212c5c3832704320924017816f025e403c2db84d90c2e09a2027c3a5002306bc0278277163e00445db804f109609dc5c08b1f041e0174494864107f6014411982a5166e0e8c3628929076e039402e892904ee04a41558801029e061c04d8a91126e2d3c36b866b1f39013e017804f1556013c02e806710960742033c05d032a013e425805d00a200bc305809101da013c7a58e311f3235f46f48e91024a03f400c836d03b226943ea82e30b6e08240b38066809f03ac02880910c1601740db804f1ada3d546ed81891e9208fc7a6404f80ba024402880eb036e2cdc076860b00ba013c0d287570f3a04dc0828817124e068c11687530e5d069609487bd026e3e8474d8df30d2e3e3a09bc12903f635146dd8e93047e144a075c051012203b4305805d01d63d543ad8e251e8e3a0c0c48569009a25147a48f530806197c3ff86b5076d03ae028809100ba04dc59b81290c1601740758d331b6638ec719823f1c5d03ae09480ed0c16))) (q (q (ReplayFast.packedGroup 6 0x1641a240c1900615ba05fcb750c9902ae2b780918c461d9202bc0570156024405f84290011024605580830122015c0d6802b03261384060827304f205f41a8830101aa1c7c37185008183064c04884b501a2435a05fc0ab012206b40158171017e0dcc0be80c304e616543d180d102220adc23686170b5a28ec0a4819a817f05c405581ad117a0eec560814902fa2d9451d40ab86f60d02048c1ad00562f5432f8b71012220cc0cd83d9211e327c1b9846b0bc605fc588894d09561654080855281232f5432f8091032e2d54134873d17d609e41e6817d01ae02ac27040918b0215d45b8865f17aa100c02b80bf035a00ac35591130a6a039c1eb8b110a8605cc079816106a2024418540ab8602154a02bc15700ad01be34f8b0f1995015e01581ad154202ac27d84f700ae038c06084fd04ee154a02bc0ab0ae6015c0d6802b04ee01bc1034057815613dc27d802b035a015c0bf80d104ee03e2080c149038e1be427040f98ae602aa06bc171029222f41cd8273049d03463d184cb096902ae0158aa1017e034407c80ab0326054424e40d1835a09dc3be8667096a035c38340bf817e0dfc06888bd19120e4c1398279079a0bbc0be40f3967632ec27040f189e201d206cc4f10ea9030e0d6802b01860af425a40d1835a0e0c1bf80d1117a17642c685ab0b5a064c59d84b506b60bcc13980d902fa18542fa8aec817319645d2826706e6163a055c02b04462cec0c9816f0da1023604e89748117188c2b7404f824e013a041c0250a6901fe012845480f72cf478d40698c3e3ca2012c61707f20092020c0411e4e11fc7954041890211f479840258072010420281bb0802031403f817900d2020c03f8013004a01ec046840509c2064c180854b0b56140203dc083015601fa034c039080a06ec034804500f6100c0458627161502ae1ac84e080d301ec02080688117020c03f833f00f6027c029817911c213840c981ad06ba143c473890d121e15041cb8932810701fc1f583e300f601041c38cb5007210140dd820280ff00e40208405037610040628595080210140dd80410072022c062807b0806269c1528617004a027c02980b904f22dac0558267078201141ce8399121e030447388f303d616a4041807f11f2238429f8347041d03160cc8074817305f400986170c26163c13480b9028a0f1418e869b098607b42008403094a176c60a408b818a022c0be811904e61e8a062c405037602ac123408b8c2e0dec302826880f700e420281bb040601ec0bc825503c901ee30b813d092e040203ac0b11d6101a60788299027a01d40ba80c4807300e4020808b00d201ec03ac10f0c32184c078813d065205d439a80750d0a1c62078c10f0c2e40b440783da8157185c1f5813d16d501ee034808b0072043c020807b177232d413c813a80f705dc096406980b60104200840300f602c4055806880f7022c01c80f100f615443bd40f1811603c419c8039075e043c295815302b207941ed8117056a077410a868881e3022c01c840101e605bc0f280f1097903ce02d80b1035103c630c86130f26192438c408b8072010404540c5821e10140dd801303ca12f403a8c2702c6046c078833c80eb004c0e980748117043c20281bb002610040b781e5097a03142a287cf0a5e01d645280f280730104022808b007201d420281398252302203ac1ef08062fa403a8a4e80730104045840503de0114200840300722fa409c8f5d1ece3d4c7b180ad1ee904e62018075971a101420086271e8e3d545778f4a80730114313808b03de1014200861700ea00e471c8e311c5a38ec01e8138807301d404580450072026c21386dc80eb022c0b780450802100c01280751f1a3ddc71781d9084e0c5428580990b9e06b430041458c2e2dac13483c302f9046e009817506a6058a062c53d13ce1a2a045c0410c32184c04583e107c60ce4062830b09360f444c740c581160f840f780c501931b3c50d40c581160ce420286190c2600940b78145027e24c4338408b81160314045811b02fa0e84064411b8082004c194817502c6140c02281ef080a10042018a190ffa30245e482e90b862072064c16f0082100c01283eb048606cc38580c10192046c86b40c582de1dcc0be83290e6a0d92045c553038204640cf8013004a094c0458403058e031406084cd0b7611b20cfc013080600940cf811905660ad404580c5018216ec85a419f833e07bc02284050376100c0be824704f22b041528399036223cc0fa88ee836307bc20284030e55067e30986190e6a0ca438e851b03de05d40e18121033e08642d785ab0439067e0ba8013004a2ebc30c8025023605fc0d8819f04b203242d985b9043b2d7c2a94219880a186420186130b1a22ec2e98720827b185c012832704f204f413342138c32185c17a82b105bd02e630b826916d609941df80b883d723cc47681eb11dd0106108861904320104190821305b9086630c861704320b8416f832d176a099a10cc0130c2e00941bc837102fa0464139826502de0ff210ac21506aa0d4c0f24215877e0094175817d07361e2a109c35b06b20792078c013078e0f2407842118c32185c29041bb8c2606ea107c38f0971068e301870f1695068671d8e351c5e2eac71c414388c6068a019c03303420aaa019c2ab028600cc0db820b80221a42019c00f0066) (ReplayFast.packedGroup 6 0x532018c1210e3208ac066402d85061a841a78820804b197c0d58023826a0002010c80f03a900562818076800f38cc7c88fa113663e6a000c001002a2df400a830905fa00040178201060605f41478007048a0002003c9bd044a0cdc003401580860002003c007047a18bc14f8a6703462a02003c0bf16ea299c5a54005808e071432c8cb505322ee4355837b03aa21e44b18595016e2884250817d033600545f3858d0c3216ac5af400181b201a40108005006e000408c861701e9001601680250c3e3c4c011802d000e01ec0348129000a00c2011c02d004604f2018c07b025200b40118007015601a402e87ef093e187c6b380731e7900b601080ab1252374a010c023000e009403d80ab00d201743f7809f008200040108f0f1e3e3c74094847b150601944a4886b0a1601cc38b800c804301040008023000e009403d806900ba1fbc29b80210059000605582ff005200040348031007600540db861701ee0714355404180d2010401b881f1ac5010604f87150046001c000802500f601a402e87ef00823c3c78f8d63025211ec478891d0276155c0824041813e1c540118007004a01ec034805d0fde14dc016c4630252003430f886b15723ce2011c0230002038406b402381560fec32c800105322ee4073827105fe0782003c02f00ba1fbc04b809b036e02ac0008a27000e050c41b400781f2374a000c08f01b200bc03d806900ba1fbc000889f036e001c09d80d90f56096c07640018046000402e87ef00f6159c05580d9000e04ec3d5808d0d6e1974034841701221c5412482ff01d6072c020855d0e2e4064281802d04c609d40be879506720aa43ac83d30bb21dda016c2a3079a0ce460a402381560364003813b0f56197438a824905fe072c10f827504cd001e0128091034a01ec034841700ba1fbc39d8023009a00b40db80070062017c03a80c480bf01ec0128091034a01743f78069004601340db802d0062001c39d805f00eb19643148cb505322dac1c383bf078a0f0c351847712c2069a02fc023005a00c4003807b004a02440d2805d0fde01a402681b701821cec152805f1a8635846b481fb10ce034a02fc05d0fde01ec2b28c6d00fe0342011c05d0fde01a403d8025012206940008003004602ac06a8075019e1cec152856500be31b403f846f011e23ec05a80a880bf1fbc2b28417036e0104056844f00be219a06ac0ab00460fec04880030002017439d82a50fde01ec2b28025034a01a406787170d6a425c068c46f020223ea067c00501aa39da060c06900a600dc01680758cc602ac4948714805b009404881a500f601a402e87ef009a06dc03a809d011a18041fc802d03f901d603d80250122069402e87ef00d21594055800d0f7a077c87d886b0a16033c207805f9e1e39dc0798f22804b02ac07280ab0d7601a420b80250a0e03c2012c05f00d22a7c30080d1004a01ec034805d0fde227c0db853902760dac46185670156042c1b387490f06027409386590c520a645dc86a30d3611dc15f812b120a05ac01b8d6a80bf02ac35d807b00d2105c02e87ef018201d40228eaf0a0e14e403f8601027636fc093805f0a16266c75c40258156005c02a80238cc6085c0128023153d0396017805480f7024403d406980d20444313811700d1035e0c2812c80d301a478b4091801e024478b800f00d20246048840501fe02aa011c02301c9024600780f1021208d404880d682870c141604109812215bc0848143028a023a0a4c47b159e0d3c4c6414580ba1fbc04e8405130a00c482141439e3e04f630f8f388213003c03a80910ade02940cc40f5806200dc4bf8d2281cb005c331900b008902f605d807f01e9023e73e861f1ced017602e80bd07ce0b3c07280bb012215bc047820281cb017405e83e7001e13c4048807501af023c2b740bd817a01ec02ec05d008502f606b80bc817f08e431780be81af134c02e8008817b02f409e40c18c4e2a7a05ec0c10a72035c31180bc81af030429c80d68183156409e81e9022e0394060810900d1030632f813d07f2117407281e9022e0f642ab8cc108ee050c09481450d66100c0608dd91006022a060c40308ce188c0608f3c828b37542338f28821303940a481450211052609e865f07f2100c09e8c6d036e050c094865f0c4615bc07c840301260014401865282130424638808a821304f432f83f9036e04f409481491bb235ac3118af1021215ba0a4c1430252001404980f8828b04f42018047208503960a1813d03d204a432f8403022e3c5c0a28015012215bc1fc88031e462bac07280470e2a06540064145805e04f20a1c13d0062100c821413d827a189c253813d89a601140a5811700e904ee5148f24818b0024062406d80ae01b209bc09d026d04be35a814e81cf039c0e7404180822de2096c65904b9046e00887c08073004401c407780ee0d0a08cc011130d045e08b811913ba044208cc02f1555045e4098044822313c44098eae821f11dc0b340c98022083412b8ad507d60322080c857015103e630f8dd681e71ad409740e784ea076a071c03d084d035e78e862101223abc05ec0bd0add03562858bab0cd23c7c1fd80a995063c7202ec2010cbe08f4054805d01aa2ddc1028b5481ab18bc11e864d04de2dd41a440d1882e189c03a40c39ee2378c7b08d771ea2025c0a140598022)) (q (ReplayFast.packedGroup 6 0x2aac0158dc709e63bc47778401003a00d430f8a3d00b2200c77a8ef3062a037c25b87851156025402a405d8c4e00ec019800100ba197402c405d807600cc0008011008a055402880010022012401d8033008a01e420080351d823bbc77a8bb30c463bc430f8a3d10063bcc18a80df12221e1445580558282005438140518002004402889bb0c4e0004024803b0066007401a8011008a2ecc47485cd03c60502028c0010a7200ec019801103a206ba024c627001e012201dc627001e00ec024c001002217ea01dc0530c4e003c30f8001002202c4022814b0076036c0a08917000a154a01dc00100223bb201bc09711e100ce019862702260002019c03b000100a604e8127006a006c059876715ea173421384af0a62171c2d18510801300040078009002200a45e28ec2805300a4007802d80220a02014c00f0022189c6aa839f00fe18a45dc8659196a0a641cd816700ca128458a40098022002401b884d006e00a40088049005a00cc75e805b1ea900ce39d812b175611dc6b68f4f007e18a432c829907721a8a016c50b007a004429c802d0282159c52390471fde00cc23b886f117e07fc3148659196a0a64168402d8a7200441bf8cb501621ff45d5837f196a00b46c04033807a004409b80331b0d012601b803b8022060201bc009002200dc03f804900aa01fc01d40498022189c6a9403b8022036c300803b06fe32d4197403b8022189c6a64037801200a400880370076036c300832f1772196465a829906fe0dcc48b86290c4e3b34087812a8077004455d4037802200dc3138ede806f046c008803d0c4e3b040588dc70a7232d477a837f085e0502016c21114c100a6004802914c2004431e8011005a189c774402f8d2e1802016c011066a186430b801101b618042908b96805300441c48d5c801301240288029005a003c00486230c4e15bc058806b1d5900b6016802f12b600ec6b04029801e100c01480371ac900a6007895b0052002455a405180920144008840314c201563138d5080a30124007801102960cba024c0510092100c02e805f00aa29846bc405f801e100c5308d7c80bb100c5308d6c80ab003c0e680110806052c0588a611b0e360402a86d3140619f46a2405591520434312830d028d01462018a61001e100c6b18037806e0022024c40314c23612020c00114ae182a01cc5950056196435d86d505f6042c4f78855077e0dc401c817d0e6e0d4c042403b80aa022a01bc049208500ce03f8122805b00bc525402180ae16f2007c00f014a008a007c00f006e00ec044805100e601bc7ce400f801e017401086270065008602e86270042003c15586b9000200ec01e805d00b600dc2028e3b1c7208dc18a8e3501d2032a010c00f05560084202880280430174310800f004200b432c861500e6000402e805b008201c47ee4041806e00ec000850d00ba0004118822d00bd00b632c8615001e00ec000805d00b600dc02080511c563da47b7802d1ed90106007805d00822fea028c62100b9010602e80410c420082020c00100ba016c3fe865900ba00dc0008675098d00860c1805c801f0174313807300ba003c4d084fd0379003e2028bb700ba0a3403380210c2a19642028bb70002403c00b803b007a017401b8011012e003c092860100ee101c28185572036086a007c001007600f402e8037084e003a010c405201e005c02380670002017402d80510d72298427e8bb7134200840208075038a1aac193830102e21f4c1ab86ee80eb000401d803d006e0044300832b024a12dc007404184ca09a45b581e701f60752010c29900420102028c03b00ba10140338073000200f401b801114c22edc6c18def0462025c0288fa90ea6038c40c8125209e18040e2807703aa140c14c8ff30abd019e202806714c20004039803b007a00dc2248bb7018601bc7a781651bb501ce312805c80df189c02e405f880a1afc84b805d0c42189c00080111afe017c2a9400f801e3e040a48fa480cf0004008840501fe17a2032c62906261a6a02fc00100ba016c033815f0262147c28a84f8806700cc712405d806e000402f806501ba00440588659008a0a645b58bb9196a0174202900f00d2203c51083da80d3258c07d8ada80cb0004008805d1d7a0004008805f0162196403e405f801e0004008818c80bb0004008800f00ba02c40f9405d880a1b1c11b404185322b6c02383b100dd00de00080110076010401b8045017a02c201bc04100020734008803702ba2e0c0518552806f2864020865f080a008c40180010082197c3138037004606e42c3849d0142140c0e6803b00861bf440e831500ba0c647d3405d820e0a1474a40438002004436e4037880a2edc0208405059200dc53080010c4e197c0e6803b007a010c0dc849d0b0e140c02e8e9b1d2a351440182311d320c544f9875280bb010432f80430372155c164803709fa1ae401d840514c2000400885bd0c4e0174118828d024a00040e6803d03ae02543de8a1f02da0b34186827d1f5a04bc1c9405d808210145308001002216f432f803b007a349c40181d71b09010e2028a61000200442de80430c4e010432f8001007600f431280511bde075c7d440438082189c31284e71d2d0106174800100221f1201dc0010022003c0c6800f179100de00081cd00222ee465a8299018e126405d839b205a) (q (ReplayFast.packedGroup 6 0x18840fc8709105a20a43fc88bf031d002e002801d0002004454e4009801e00740168000800f001c0158008800f008c003862b0d6a0da40248001002a00cc01e800b0252002402d80110026185c32c805713c2008401b4013800e1ad4024873100020054019803d001604a4004805b00260064012830d00362104183834c804b1cc431586b500021c7428d89cf01920fcc15d80b880370ca419c858f02fa097c3c040198c560004018830d06520ce4420801902fa0aec1c040198002004410683ed04ae0e02009c0071006004c31586b50b421cc40008015006600f400581290012016c0b7801900620c341948339108211a40e080ef027d0066003862b0d6a0da40248009014e0ba40248057002a00cc000800b00120fa4094805b0ffa013440e4015800e0004004805b0a59002e005800980020044003801d1cca003c0008011003a3b4c0028ebd0252011402b80150066295c02580090c6e353c41d80351da2208c0da872d0aca3b7200ac0010022011405380b0800f003c002801d0002004400380451da6399476d8ebd00ae006476881b51dba159400a803301621f940814015801e0004008801d1da6001476d80191da23af40da8edd062a04a402280791dae00543884019801e001400e800100223af476980450cbe120c5738032800f001c005c01d000a3012003c04300160124007800100b6006c019803d004a009c3a98817206a001c00c4027804e29840008057003600cc18a8005002208b403b816f1116140c6138433114a206c2cd4027801e000402b801b0066009401e801d004e08c46be8d271af604a404b8426804f003c000801b0066009401e831500b61d4c40b903500da0d9c09c82d4804b003c000801d09062fb200dc16902aa003c52b800100b60074008841b1af604a401a82310ea6205c81a801995ee0d9c036400b8086002c0198a570d06015c0078001003a182c00c8001003a109c3108e3301260a32005c00b00860124000803d003a015c00384270036120c1c5401b801e38c40498de8803304a45f6400b8002010c00e8169009200cc02b803d00c6109c003c129005500160008011000a001c03c80450cb218a4200801d0c4a18844f78f9c800f003c00e800100220a04002802500020074008884d004e0014003862d1766295c55580170096007400080110aca002c300832b024e1cb401a803a8017003c003853906fe01b2003c00700020044022801d0c4235fc52b80048013100400b80810041001e000801100121804003800100220ba4022400786fe000400880450462007431280070016015c0858def17b6157c07e828308fe1eea003c00f000200440228621000d0026093800900020044022801d1c5e2f347c44009801e000400880450c42049c003c01b0a7200740034005800200440028045103a003c01f801d0032000429c80230d7600bc2838b3700920024019803d013200e444f89451f1900e600c8023005e18a400080510072046a028c00f007e007400c80010a72008c35d802f0a0e2cdc0248629001200440028045006600f423e90470072047a01fc00f0012006401186bb005e141c0248127000214e4152801d166e004400280450066062401f880503f2061c3a1403f84160002017c03f0032002401180010022001402280330a7200740d081c9001e00740008049166e049c04c802f10a213447c68d85113e020c08f402f9f1229247d240198012008c35d80010022001402280330a720074201865f037e1a1c1b380190daa0c34401802f1c76380471c8e350ad2049c511402f8002010c2858319098d006603580228013003c0028001002230240224005801200cc0028051000200442a9800f0032000401e801d00221aec0298ed301623b4476a8507005d014e007801d17da00041188019000200f408586d506fe0c34024882b12b22062028c00f0012001400c8001006600f400e8011029602c41188051004606fc36a830d105620644ac867280a3003c0008011029602c4015c00f181100160198005001e0004008814b01622dc414640058012014c0198001003a0044002801b005602c43148ed50c3a00e476c4005801e000400e8011050200240008033007a0074008803f004e00140588ed11db632d409b837f028100160078053000200cc01e853900222fec2a982e9026e2eac0a08005098d00fe00080111336154a013c0010a7200740088b5880130b240048027007d00de14681ff05d200dc3fe40498282000201fc001003a004401dc3f11a9d00ae00885bc803b0074015803b00020b240088627008a295c004800100220114013c15b007e01fc000801114c2009c0b7832303ee185c109811511a2021a01dc001002200ea015c01d005600040088627008a02c4019840114c20004008801d0077189c553402b8056189c01d800f00020044022814b0f8500ee0078001002217ec0078001002206d402280790066052c06d81410076188c0028d5a80770004008804500fe32d403c803301b605041bd8bb907360a6432c862902ce019425086f304f607042a9402b80020044421401d803a189c01d8033000200440228bb30092000401a802b025206d400887b30412187c2b28f0080570004008805116b9007601d803300020044313804502aa012402880010022189c760812900ba00ec019804500f2) (ReplayFast.packedGroup 4 0x10022007400380090016000c022800d1da206d404e8edd000a02c40198aab0096295c00b8d4f006a013a002c00b000e000c00e80010022003476881b51dba002404e8045000a32d45dc82990736011c03481fb08ee219c4fa400d801e00040088003008a001c0bd81cd029608a405880328007003c003800100b600740018b3f0c4200240058f870ffa32bc6598013005200cc52b8d7e800718940058009000e007400084030cbe000c04a800d006600545b884831be2200c6f74015800e000c04c881c801b001c00180990002016c0bd82291039000e31086250006000402d800b000e0024093817b003a006c01982290082109c3b5800d105a230c43a80190d2a005429881328033197c201800100b6007400880188037197c20186210c4a000c000805b0012002c0038127003a004401e848319421dac43a88c5015e20b4282801500333eb4401819c802b00240058007003a15a41b686950e121d1c2d2811c8027002c003836d001215a40008003007a049c04e87670316173405980610f7a269429885a311861f840f88a3703220f540b640038002016c00e80110026000c3d34013803e000402d801d0006020c6f940038016001c004812706da18942b4801f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33185 : (runProg 6 (evenMask 217) (s33185,get4 s33185 0) p33185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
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
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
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
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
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
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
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
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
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
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h50 h69 h74 h75 h85 h98 h116 h118
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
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
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s33185 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3454,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z923,Z5152,Z923,Z923⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6154,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2480 112),(R Z7072 u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z185,Z3759,Z185,Z185⟩,⟨Z1165,Z5392,Z1165,Z1165⟩,⟨Z1996,Z6448,Z1996,Z1996⟩,⟨Z2815,Z7422,Z2815,Z2815⟩⟩,⟨⟨Z357,Z4632,Z357,Z357⟩,⟨(R u74 Z1349 74),Z5699,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2183 u98 98),(R Z6680 u118 118),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7560 u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z622,Z4877,Z622,Z622⟩,⟨(R u85 Z1510 85),Z5938,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2336,(R Z6844 u98 98),Z2336,Z2336⟩,⟨(R Z3210 u118 118),(R Z7739 u98 98),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3512,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z980,Z5217,Z980,Z980⟩,⟨(R (R Z1791 u33 33) u51 51),Z6318,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7102 u118 118),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨Z249,Z3832,Z249,Z249⟩,⟨Z1194,Z5524,Z1194,Z1194⟩,⟨Z2023,Z6528,Z2023,Z2023⟩,⟨Z2838,(R Z7469 u118 118),Z2838,Z2838⟩⟩,⟨⟨Z404,Z4746,Z404,Z404⟩,⟨(R u75 Z1389 75),Z5742,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R u75 Z2228 75),Z6717,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3051,(R Z7594 u98 98),Z3051,Z3051⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4971,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1556 96),(R Z6012 u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2352 48),(R Z6876 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3264,(R (R Z7762 u98 98) u118 118),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3615,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u116 Z1022 116),Z5260,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 Z1854 116),Z6360,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2664 116),Z7142,(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨(R Z294 u69 69),Z3870,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1244 96),Z5574,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2061 112),(R Z6564 u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2934 113),Z7514,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4776,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1419 32),Z5823,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2261 48),Z6747,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3115,Z7627,Z3115,Z3115⟩⟩,⟨⟨(R Z747 u11 11),Z5066,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1600 96),(R Z6062 u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2403 48),Z6948,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3325,(R Z7798 u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z159,Z3656,Z159,Z159⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5291,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1930,Z6408,Z1930,Z1930⟩,⟨(R u50 Z2745 50),Z7398,(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨Z326,Z4104,Z326,Z326⟩,⟨(R (R Z1306 u73 73) u81 81),Z5658,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2110,(R Z6610 u118 118),Z2110,Z2110⟩,⟨Z2979,Z7532,Z2979,Z2979⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4820,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1457 96),Z5849,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2310,Z6807,Z2310,Z2310⟩,⟨Z3157,Z7709,Z3157,Z3157⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5109,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1643 96),Z6114,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2435 112),(R Z6987 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3388,(R Z7845 u118 118),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3463,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z933 u81 81) u114 114),Z5178,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u50 Z1724 50),Z6162,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u112 Z2484 112),Z7084,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z189,Z3763,Z189,Z189⟩,⟨(R u85 Z1177 85),Z5453,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2009,Z6500,Z2009,Z2009⟩,⟨Z2822,Z7441,Z2822,Z2822⟩⟩,⟨⟨Z377,Z4692,Z377,Z377⟩,⟨(R u74 Z1353 74),Z5705,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2200,(R Z6688 u118 118),Z2200,Z2200⟩,⟨Z3032,Z7564,Z3032,Z3032⟩⟩,⟨⟨Z633,Z4900,Z633,Z633⟩,⟨(R u32 Z1520 32),Z5958,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2340,Z6848,Z2340,Z2340⟩,⟨Z3228,(R Z7744 u98 98),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3557,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z986 u81 81),Z5230,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1808,(R Z6330 u118 118),Z1808,Z1808⟩,⟨(R u116 (R u113 Z2602 113) 116),Z7121,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨Z262,Z3856,Z262,Z262⟩,⟨(R u32 Z1215 32),Z5534,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2027,(R Z6539 u98 98),Z2027,Z2027⟩,⟨(R Z2862 u52 52),Z7486,(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨(R u1 Z426 1),Z4757,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u75 Z1396 75),Z5746,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u75 Z2233 75),Z6723,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R Z3074 u52 52),(R Z7600 u118 118),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z695,Z5028,Z695,Z695⟩,⟨(R u96 Z1560 96),Z6020,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2364 48),Z6882,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7766 u98 98),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1027,Z5265,Z1027,Z1027⟩,⟨Z1871,Z6368,Z1871,Z1871⟩,⟨(R u116 Z2674 116),Z7150,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z298 u69 69),Z3875,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1254,Z5584,Z1254,Z1254⟩,⟨(R u112 Z2070 112),Z6574,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2942,Z7519,Z2942,Z2942⟩⟩,⟨⟨(R u75 Z543 75),Z4782,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u32 Z1426 32),Z5827,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2275 112),Z6790,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7689 u98 98),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u75 Z763 75),Z5070,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1604 96),Z6070,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2407 48),(R Z6954 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3331,(R Z7810 u118 118),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z163,Z3668,Z163,Z163⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5304,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1954,Z6416,Z1954,Z1954⟩,⟨Z2750,Z7403,Z2750,Z2750⟩⟩,⟨⟨Z334,Z4212,Z334,Z334⟩,⟨Z1316,Z5679,Z1316,Z1316⟩,⟨(R Z2133 u73 73),Z6617,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2991,Z7537,Z2991,Z2991⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4824,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨Z1476,Z5857,Z1476,Z1476⟩,⟨Z2314,Z6814,Z2314,Z2314⟩,⟨Z3165,(R Z7723 u118 118),Z3165,Z3165⟩⟩,⟨⟨Z883,Z5137,Z883,Z883⟩,⟨(R u96 Z1647 96),Z6126,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2458 48),(R Z6994 u98 98),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z957 u17 17),Z5186,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u50 Z1731 50),Z6294,(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨(R u113 Z2512 113),(R Z7090 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z193,Z3823,Z193,Z193⟩,⟨(R u85 Z1186 85),Z5483,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2015,Z6506,Z2015,Z2015⟩,⟨Z2830,(R Z7446 u98 98),Z2830,Z2830⟩⟩,⟨⟨Z382,Z4708,Z382,Z382⟩,⟨Z1369,Z5720,Z1369,Z1369⟩,⟨(R Z2214 u11 11),Z6698,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3042,Z7581,Z3042,Z3042⟩⟩,⟨⟨Z644,Z4905,Z644,Z644⟩,⟨(R u32 Z1532 32),Z5980,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2344,Z6859,Z2344,Z2344⟩,⟨Z3236,(R (R Z7749 u98 98) u118 118),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z88,Z3564,Z88,Z88⟩,⟨Z992,Z5234,Z992,Z992⟩,⟨Z1817,Z6340,Z1817,Z1817⟩,⟨(R u113 Z2612 113),(R Z7130 u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z284,Z3860,Z284,Z284⟩,⟨(R u32 Z1221 32),Z5543,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2038 48),(R (R Z6550 u98 98) u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u116 Z2873 116),Z7492,(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨(R u74 Z499 74),Z4768,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1401,Z5785,Z1401,Z1401⟩,⟨(R u48 Z2243 48),Z6734,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u116 Z3080 116),Z7608,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z706,Z5058,Z706,Z706⟩,⟨(R u32 Z1575 32),Z6030,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2378 112),Z6888,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7773,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u116 Z1031 116),Z5271,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1899,(R Z6384 u118 118),Z1899,Z1899⟩,⟨(R u116 (R Z2678 u114 114) 116),Z7155,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨Z304,Z3879,Z304,Z304⟩,⟨(R (R Z1278 u17 17) u57 57),Z5594,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u112 Z2076 112),Z6588,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2959,(R Z7523 u98 98),Z2959,Z2959⟩⟩,⟨⟨(R u75 Z547 75),Z4794,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u96 Z1440 96),Z5831,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2285 112),Z6797,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3147,(R Z7694 u98 98),Z3147,Z3147⟩⟩,⟨⟨(R u75 Z767 75),Z5078,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1608 96),Z6086,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2411 48),Z6958,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3339,Z7815,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z174,Z3703,Z174,Z174⟩,⟨(R u85 Z1122 85),Z5312,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1974 u118 118),Z6424,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2795,Z7409,Z2795,Z2795⟩⟩,⟨⟨(R Z347 u69 69),Z4392,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1338,Z5684,Z1338,Z1338⟩,⟨Z2139,(R Z6636 u118 118),Z2139,Z2139⟩,⟨(R Z2997 u114 114),Z7543,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4846,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u85 Z1497 85),Z5868,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2328,Z6831,Z2328,Z2328⟩,⟨Z3181,Z7727,Z3181,Z3181⟩⟩,⟨⟨(R u50 Z898 50),Z5141,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1651 96),Z6134,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2471 48),(R Z6999 u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3505,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z967,Z5198,Z967,Z967⟩,⟨Z1783,Z6308,Z1783,Z1783⟩,⟨(R u113 Z2518 113),Z7094,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z205 1),Z3828,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u85 Z1190 85),Z5506,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2019,Z6518,Z2019,Z2019⟩,⟨Z2834,(R Z7451 u98 98),Z2834,Z2834⟩⟩,⟨⟨Z391,Z4734,Z391,Z391⟩,⟨(R Z1381 u11 11),Z5731,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u75 Z2224 75),Z6710,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3047,(R Z7589 u98 98),Z3047,Z3047⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4926,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1546 96),Z5994,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2348,(R Z6864 u118 118),Z2348,Z2348⟩,⟨Z3258,(R Z7753 u98 98),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3579,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1017,Z5255,Z1017,Z1017⟩,⟨Z1822,Z6348,Z1822,Z1822⟩,⟨(R u113 Z2616 113),(R Z7135 u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z288,Z3864,Z288,Z288⟩,⟨(R u96 Z1236 96),Z5563,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2047 48),(R Z6556 u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2927 113),Z7499,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u74 Z503 74),Z4772,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u75 Z1405 75),Z5813,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u48 Z2254 48),Z6741,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3101,(R Z7623 u118 118),Z3101,Z3101⟩⟩,⟨⟨Z724,Z5062,Z724,Z724⟩,⟨(R u32 Z1580 32),Z6050,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2388 112),Z6933,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3321,(R Z7787 u118 118),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z154,Z3647,Z154,Z154⟩,⟨(R u85 Z1070 85),Z5286,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1922 u69 69),Z6394,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u113 (R u85 Z2720 85) 113),(R Z7165 u118 118),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩⟩,⟨⟨Z314,Z3884,Z314,Z314⟩,⟨Z1293,Z5629,Z1293,Z1293⟩,⟨(R Z2105 u33 33),Z6598,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u50 Z2964 50),(R Z7528 u98 98),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R u75 Z557 75),Z4805,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1450 96),Z5836,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2302,Z6802,Z2302,Z2302⟩,⟨Z3153,(R Z7700 u118 118),Z3153,Z3153⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5097,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1629 32),Z6094,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2431 112),Z6969,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3359,Z7827,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z180,Z3710,Z180,Z180⟩,⟨(R u85 Z1129 85),Z5353,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1984,Z6440,Z1984,Z1984⟩,⟨(R (R Z2808 u51 51) u53 53),Z7415,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R Z352 u69 69),Z4572,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1342,Z5692,Z1342,Z1342⟩,⟨Z2168,Z6648,Z2168,Z2168⟩,⟨Z3006,Z7551,Z3006,Z3006⟩⟩,⟨⟨(R u74 Z605 74),Z4860,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u85 Z1503 85),Z5872,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2332,(R Z6839 u98 98),Z2332,Z2332⟩,⟨Z3191,(R Z7734 u98 98),Z3191,Z3191⟩⟩,⟨⟨(R u50 Z903 50),Z5145,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u96 Z1655 96),Z6142,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2475 112),(R Z7017 u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3456,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z930 u81 81),Z5160,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6156,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2481 112),(R Z7077 u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z186,Z3760,Z186,Z186⟩,⟨Z1167,Z5396,Z1167,Z1167⟩,⟨Z2004,(R Z6494 u98 98),Z2004,Z2004⟩,⟨Z2817,(R Z7434 u98 98),Z2817,Z2817⟩⟩,⟨⟨Z359,Z4644,Z359,Z359⟩,⟨(R u74 Z1350 74),Z5700,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2189,(R Z6682 u118 118),Z2189,Z2189⟩,⟨(R (R Z3025 u51 51) u57 57),Z7561,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z627,Z4878,Z627,Z627⟩,⟨Z1511,Z5951,Z1511,Z1511⟩,⟨Z2337,(R Z6845 u98 98),Z2337,Z2337⟩,⟨Z3211,(R Z7740 u98 98),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3528,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z983 u81 81),Z5224,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1796,Z6320,Z1796,Z1796⟩,⟨(R u50 (R u49 Z2530 49) 50),Z7103,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩⟩,⟨⟨Z251,Z3852,Z251,Z251⟩,⟨Z1199,Z5526,Z1199,Z1199⟩,⟨Z2024,Z6532,Z2024,Z2024⟩,⟨Z2839,(R Z7480 u118 118),Z2839,Z2839⟩⟩,⟨⟨Z405,Z4751,Z405,Z405⟩,⟨Z1390,Z5743,Z1390,Z1390⟩,⟨Z2229,Z6718,Z2229,Z2229⟩,⟨Z3052,(R Z7595 u98 98),Z3052,Z3052⟩⟩,⟨⟨Z671,Z4992,Z671,Z671⟩,⟨(R u96 Z1557 96),Z6014,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2359 48),Z6878,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7763 u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,Z5262,Z1023,Z1023⟩,⟨(R u116 Z1863 116),(R Z6362 u98 98),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2671 116),Z7143,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R Z295 u69 69),Z3871,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1245 96),Z5576,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2064 112),(R Z6566 u98 98),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2936 113),Z7515,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4779,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1420 32),Z5824,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2269 112),Z6780,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3121,Z7630,Z3121,Z3121⟩⟩,⟨⟨(R Z749 u11 11),Z5067,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1601 96),(R Z6064 u98 98),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2404 48),(R Z6949 u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3326,Z7799,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z160,Z3663,Z160,Z160⟩,⟨(R u85 (R Z1090 u81 81) 85),Z5293,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z1931,(R Z6410 u98 98),Z1931,Z1931⟩,⟨(R u50 Z2746 50),Z7400,(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨Z331,Z4124,Z331,Z331⟩,⟨Z1307,Z5661,Z1307,Z1307⟩,⟨Z2112,(R Z6612 u118 118),Z2112,Z2112⟩,⟨Z2984,(R Z7534 u118 118),Z2984,Z2984⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4821,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1458 96),Z5852,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2311,(R Z6808 u98 98),Z2311,Z2311⟩,⟨Z3158,Z7710,Z3158,Z3158⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5110,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1644 96),Z6116,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2436 112),Z6989,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3393,(R Z7846 u118 118),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3465,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z934 u81 81) u114 114),Z5183,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u50 Z1726 50),Z6164,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u112 Z2485 112),(R Z7085 u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z190,Z3764,Z190,Z190⟩,⟨(R u85 Z1178 85),Z5459,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2010,Z6501,Z2010,Z2010⟩,⟨Z2823,Z7442,Z2823,Z2823⟩⟩,⟨⟨Z378,Z4696,Z378,Z378⟩,⟨Z1355,Z5706,Z1355,Z1355⟩,⟨Z2203,Z6692,Z2203,Z2203⟩,⟨Z3035,Z7565,Z3035,Z3035⟩⟩,⟨⟨Z634,Z4901,Z634,Z634⟩,⟨(R u32 Z1522 32),Z5970,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2341,(R Z6851 u118 118),Z2341,Z2341⟩,⟨Z3233,(R Z7745 u98 98),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3559,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z988 u81 81),Z5231,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1813,(R Z6332 u118 118),Z1813,Z1813⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z7123 u118 118),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨Z263,Z3857,Z263,Z263⟩,⟨(R u32 Z1216 32),Z5537,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2028,(R Z6540 u98 98),Z2028,Z2028⟩,⟨(R Z2865 u52 52),Z7487,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R u74 Z496 74),Z4758,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1397,Z5752,Z1397,Z1397⟩,⟨(R u75 Z2234 75),Z6724,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3075,Z7601,Z3075,Z3075⟩⟩,⟨⟨(R Z697 u10 10),Z5053,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1561 96),Z6022,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2375 112),Z6883,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7767 u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u116 Z1028 116),Z5266,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1894 u33 33) u53 53),Z6370,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u116 (R Z2675 u114 114) 116),Z7151,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨Z299,Z3876,Z299,Z299⟩,⟨Z1255,Z5585,Z1255,Z1255⟩,⟨(R u112 Z2071 112),Z6576,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2946,Z7520,Z2946,Z2946⟩⟩,⟨⟨(R u75 Z544 75),Z4783,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1430 32),Z5828,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2279 112),Z6793,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3133,(R Z7690 u98 98),Z3133,Z3133⟩⟩,⟨⟨Z764,Z5071,Z764,Z764⟩,⟨(R u96 Z1605 96),Z6074,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2408 48),Z6955,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3333,Z7812,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z164,Z3670,Z164,Z164⟩,⟨Z1095,Z5305,Z1095,Z1095⟩,⟨Z1959,Z6418,Z1959,Z1959⟩,⟨(R u50 Z2752 50),Z7404,(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨Z336,Z4236,Z336,Z336⟩,⟨(R Z1333 u10 10),Z5680,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2134 u73 73),Z6622,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R Z2993 u114 114),Z7539,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z590 u11 11),Z4825,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1482,Z5859,Z1482,Z1482⟩,⟨Z2315,Z6816,Z2315,Z2315⟩,⟨Z3166,(R Z7724 u118 118),Z3166,Z3166⟩⟩,⟨⟨Z894,Z5138,Z894,Z894⟩,⟨(R u96 Z1648 96),Z6128,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2461 48),(R (R Z6996 u98 98) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3500,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z959 u17 17) u51 51),Z5189,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u50 Z1732 50),Z6298,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R u113 Z2513 113),Z7091,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3824,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u85 Z1187 85),Z5489,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2016,Z6508,Z2016,Z2016⟩,⟨Z2831,(R (R Z7448 u98 98) u118 118),Z2831,Z2831⟩⟩,⟨⟨Z383,Z4720,Z383,Z383⟩,⟨Z1371,Z5726,Z1371,Z1371⟩,⟨Z2217,Z6700,Z2217,Z2217⟩,⟨Z3044,(R Z7583 u118 118),Z3044,Z3044⟩⟩,⟨⟨Z647,Z4910,Z647,Z647⟩,⟨(R u32 Z1533 32),Z5986,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2345,Z6860,Z2345,Z2345⟩,⟨Z3248,(R Z7750 u98 98),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3566,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1014 u52 52),Z5242,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1818,Z6342,Z1818,Z1818⟩,⟨(R u113 Z2613 113),(R (R Z7132 u98 98) u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z285,Z3861,Z285,Z285⟩,⟨(R u96 Z1229 96),Z5551,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2039 48),(R (R Z6551 u98 98) u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2890 u118 118),Z7493,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u74 Z500 74),Z4769,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u75 Z1402 75),Z5788,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u48 Z2247 48),(R Z6738 u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3082,Z7611,Z3082,Z3082⟩⟩,⟨⟨(R u74 Z714 74),Z5059,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1576 32),Z6042,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2385 112),(R Z6891 u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3318,Z7774,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3642,Z141,Z141⟩,⟨(R u116 Z1034 116),Z5272,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1900,Z6388,Z1900,Z1900⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7157,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z308,Z3880,Z308,Z308⟩,⟨(R (R Z1279 u17 17) u57 57),Z5597,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2083,Z6590,Z2083,Z2083⟩,⟨(R u50 Z2961 50),(R Z7524 u98 98),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R u75 Z548 75),Z4796,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1444 96),Z5833,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2286 112),Z6798,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3150,(R Z7695 u98 98),Z3150,Z3150⟩⟩,⟨⟨(R u75 Z768 75),Z5083,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1624,Z6088,Z1624,Z1624⟩,⟨(R u112 Z2428 112),(R Z6961 u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3351,Z7816,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z175,Z3704,Z175,Z175⟩,⟨(R u85 Z1124 85),Z5319,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z1975 u98 98) u118 118),(R Z6430 u118 118),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨Z2796,Z7410,Z2796,Z2796⟩⟩,⟨⟨(R Z348 u69 69),Z4452,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u74 Z1339 74),Z5685,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2144,Z6640,Z2144,Z2144⟩,⟨(R Z2998 u114 114),Z7544,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4848,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u85 Z1500 85),Z5869,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2329,Z6832,Z2329,Z2329⟩,⟨Z3182,Z7731,Z3182,Z3182⟩⟩,⟨⟨(R u50 Z899 50),Z5142,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u96 Z1652 96),Z6136,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2472 112),(R Z7000 u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3506,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z968,Z5203,Z968,Z968⟩,⟨(R Z1787 u33 33),(R Z6310 u98 98),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),(R Z7097 u98 98),(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩⟩,⟨⟨(R u1 Z207 1),Z3829,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1191,Z5508,Z1191,Z1191⟩,⟨Z2020,Z6520,Z2020,Z2020⟩,⟨Z2835,(R Z7452 u98 98),Z2835,Z2835⟩⟩,⟨⟨Z392,Z4735,Z392,Z392⟩,⟨(R Z1383 u11 11),Z5733,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u75 Z2225 75),Z6712,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3048,(R Z7590 u98 98),Z3048,Z3048⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4932,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1547 96),Z5996,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2349 48),Z6867,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3260,(R (R Z7759 u98 98) u118 118),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3589,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1018,Z5257,Z1018,Z1018⟩,⟨(R Z1844 u52 52),Z6350,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2617 113),(R Z7136 u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z289,Z3866,Z289,Z289⟩,⟨(R u96 Z1238 96),Z5564,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2048 48),(R Z6558 u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2928 113),Z7500,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u74 Z504 74),Z4773,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u75 Z1406 75),Z5814,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u48 Z2255 48),Z6744,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3105,(R Z7624 u118 118),Z3105,Z3105⟩⟩,⟨⟨Z738,Z5063,Z738,Z738⟩,⟨(R u32 Z1581 32),Z6052,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2389 112),(R Z6936 u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3322,(R Z7788 u118 118),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z156,Z3649,Z156,Z156⟩,⟨(R u85 Z1072 85),Z5287,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R Z1923 u69 69),Z6396,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u113 Z2724 113),Z7169,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z316,Z3885,Z316,Z316⟩,⟨(R (R Z1301 u73 73) u81 81),Z5641,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R (R Z2107 u33 33) u57 57),Z6600,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z2965,(R Z7529 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u75 Z558 75),Z4816,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1451 96),Z5837,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2303,Z6803,Z2303,Z2303⟩,⟨Z3154,Z7702,Z3154,Z3154⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5103,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1633 32),Z6096,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2432 112),(R Z6982 u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3375,Z7829,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z181,Z3716,Z181,Z181⟩,⟨(R Z1147 u118 118),Z5362,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1989,Z6442,Z1989,Z1989⟩,⟨(R (R Z2810 u51 51) u53 53),Z7416,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z353,Z4604,Z353,Z353⟩,⟨(R u74 Z1343 74),Z5694,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u74 Z2169 74),Z6652,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3009,(R Z7557 u118 118),Z3009,Z3009⟩⟩,⟨⟨Z618,Z4862,Z618,Z618⟩,⟨(R u85 Z1506 85),Z5883,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2333,(R Z6840 u98 98),Z2333,Z2333⟩,⟨(R Z3206 u118 118),(R (R Z7736 u98 98) u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z904 u17 17),Z5146,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u96 Z1656 96),Z6144,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2476 112),(R Z7028 u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z931 u81 81) u114 114),Z5164,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6158,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2482 112),Z7079,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z187,Z3761,Z187,Z187⟩,⟨(R Z1172 u21 21),Z5414,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2006,(R Z6496 u98 98),Z2006,Z2006⟩,⟨Z2818,Z7435,Z2818,Z2818⟩⟩,⟨⟨Z360,Z4648,Z360,Z360⟩,⟨Z1351,Z5702,Z1351,Z1351⟩,⟨Z2191,(R Z6684 u118 118),Z2191,Z2191⟩,⟨Z3028,Z7562,Z3028,Z3028⟩⟩,⟨⟨Z628,Z4880,Z628,Z628⟩,⟨(R u85 Z1512 85),Z5954,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2338,(R Z6846 u98 98),Z2338,Z2338⟩,⟨Z3222,(R Z7741 u98 98),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3536,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z984 u81 81),Z5225,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1798,Z6322,Z1798,Z1798⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7118 u98 98),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z256,Z3854,Z256,Z256⟩,⟨(R u32 Z1209 32),Z5529,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2025,(R Z6534 u98 98),Z2025,Z2025⟩,⟨Z2840,(R Z7481 u118 118),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z423 1),Z4752,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u75 Z1394 75),Z5744,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u75 Z2230 75),Z6720,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3055,(R Z7596 u98 98),Z3055,Z3055⟩⟩,⟨⟨Z679,Z5001,Z679,Z679⟩,⟨(R u96 Z1558 96),Z6016,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),Z6880,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7764 u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3617,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u116 Z1024 116),Z5263,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u116 Z1864 116),(R Z6364 u98 98),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2672 116),Z7145,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R Z296 u69 69),Z3872,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1247 96),Z5581,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2065 112),(R Z6568 u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2937 113),(R Z7517 u118 118),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4780,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u32 Z1424 32),Z5825,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2273 112),(R Z6783 u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7631,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u75 Z761 75),Z5068,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1602 96),Z6066,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2405 48),Z6950,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3327,(R Z7808 u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z161,Z3665,Z161,Z161⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5298,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z1934,(R Z6412 u98 98),Z1934,Z1934⟩,⟨Z2748,(R Z7401 u98 98),Z2748,Z2748⟩⟩,⟨⟨Z332,Z4148,Z332,Z332⟩,⟨Z1309,Z5669,Z1309,Z1309⟩,⟨Z2121,Z6613,Z2121,Z2121⟩,⟨Z2985,Z7535,Z2985,Z2985⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4822,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨Z1463,Z5855,Z1463,Z1463⟩,⟨Z2312,Z6809,Z2312,Z2312⟩,⟨Z3163,(R Z7713 u118 118),Z3163,Z3163⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5114,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1645 96),Z6118,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2437 112),(R Z6992 u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3394,(R Z7847 u118 118),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3488,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z936,Z5184,Z936,Z936⟩,⟨(R u50 Z1728 50),Z6166,(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨(R u112 Z2487 112),Z7086,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z191,Z3820,Z191,Z191⟩,⟨Z1180,Z5464,Z1180,Z1180⟩,⟨Z2013,Z6502,Z2013,Z2013⟩,⟨Z2827,(R Z7444 u98 98),Z2827,Z2827⟩⟩,⟨⟨Z379,Z4700,Z379,Z379⟩,⟨Z1360,Z5707,Z1360,Z1360⟩,⟨Z2206,Z6694,Z2206,Z2206⟩,⟨Z3037,Z7566,Z3037,Z3037⟩⟩,⟨⟨Z638,Z4903,Z638,Z638⟩,⟨(R u32 Z1523 32),Z5974,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2342,Z6852,Z2342,Z2342⟩,⟨Z3234,(R Z7746 u98 98),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3560,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z989,Z5232,Z989,Z989⟩,⟨Z1814,Z6334,Z1814,Z1814⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z7128 u98 98),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z267,Z3858,Z267,Z267⟩,⟨(R u32 Z1218 32),Z5540,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2029,(R Z6542 u98 98),Z2029,Z2029⟩,⟨(R Z2866 u52 52),Z7490,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R u74 Z497 74),Z4760,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u75 Z1398 75),Z5757,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R u75 Z2235 75),Z6729,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3077 u52 52),Z7605,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u74 Z702 74),Z5056,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1573 32),Z6024,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2376 112),Z6886,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7768 u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3632,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1029,Z5267,Z1029,Z1029⟩,⟨(R (R Z1896 u33 33) u53 53),Z6374,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z7153 u118 118),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨Z300,Z3877,Z300,Z300⟩,⟨(R Z1275 u17 17),Z5586,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨(R u112 Z2073 112),(R Z6582 u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u50 Z2957 50),Z7521,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨(R u75 Z545 75),Z4788,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1431 32),Z5829,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2280 112),Z6795,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3139,(R (R Z7692 u98 98) u118 118),Z3139,Z3139⟩⟩,⟨⟨Z765,Z5072,Z765,Z765⟩,⟨(R u96 Z1606 96),Z6076,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2409 48),Z6956,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3335,Z7813,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z165,Z3699,Z165,Z165⟩,⟨Z1114,Z5306,Z1114,Z1114⟩,⟨(R (R Z1971 u98 98) u118 118),Z6420,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨Z2754,(R Z7406 u118 118),Z2754,Z2754⟩⟩,⟨⟨Z345,Z4296,Z345,Z345⟩,⟨Z1335,Z5681,Z1335,Z1335⟩,⟨(R Z2135 u73 73),Z6624,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R Z2994 u114 114),(R Z7541 u118 118),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z591 u10 10),Z4839,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1485,Z5862,Z1485,Z1485⟩,⟨Z2326,(R Z6829 u98 98),Z2326,Z2326⟩,⟨Z3175,(R Z7725 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u50 Z896 50),Z5139,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u96 Z1649 96),(R Z6130 u98 98),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2466 48),(R Z6997 u98 98),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3501,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R (R Z960 u17 17) u51 51),Z5192,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R Z1734 u33 33),Z6300,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2515 113),Z7092,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3825,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u85 Z1188 85),Z5501,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2017,(R Z6514 u118 118),Z2017,Z2017⟩,⟨Z2832,(R Z7449 u98 98),Z2832,Z2832⟩⟩,⟨⟨Z385,Z4732,Z385,Z385⟩,⟨Z1375,Z5727,Z1375,Z1375⟩,⟨Z2218,Z6704,Z2218,Z2218⟩,⟨Z3045,Z7585,Z3045,Z3045⟩⟩,⟨⟨Z654,Z4916,Z654,Z654⟩,⟨(R u32 Z1534 32),(R Z5990 u98 98),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2346,Z6861,Z2346,Z2346⟩,⟨Z3250,(R Z7751 u98 98),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1015 u52 52),Z5248,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1819,Z6344,Z1819,Z1819⟩,⟨(R u113 Z2614 113),(R Z7133 u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z286,Z3862,Z286,Z286⟩,⟨(R u96 Z1232 96),Z5560,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2044 48),(R (R Z6552 u98 98) u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2921 113),(R Z7496 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u74 Z501 74),Z4770,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u75 Z1403 75),Z5797,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u48 Z2248 48),Z6739,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u116 Z3087 116),(R Z7613 u118 118),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u74 Z715 74),Z5060,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1578 32),Z6046,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2386 112),Z6893,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3319,(R Z7777 u118 118),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z146,Z3644,Z146,Z146⟩,⟨(R u116 Z1035 116),Z5280,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1911,Z6390,Z1911,Z1911⟩,⟨(R u113 Z2718 113),(R Z7163 u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z309,Z3881,Z309,Z309⟩,⟨(R (R Z1280 u17 17) u57 57),Z5603,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨Z2084,Z6592,Z2084,Z2084⟩,⟨Z2962,(R (R Z7526 u98 98) u118 118),Z2962,Z2962⟩⟩,⟨⟨(R u75 Z555 75),Z4799,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u96 Z1445 96),Z5834,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2287 112),Z6799,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3151,(R Z7696 u98 98),Z3151,Z3151⟩⟩,⟨⟨Z774,Z5091,Z774,Z774⟩,⟨(R u32 Z1627 32),Z6090,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2429 112),Z6962,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3352,(R Z7823 u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z178,Z3706,Z178,Z178⟩,⟨(R u85 Z1126 85),Z5332,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z6432 u118 118),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z2797,Z7412,Z2797,Z2797⟩⟩,⟨⟨(R Z349 u69 69),Z4512,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1340,Z5686,Z1340,Z1340⟩,⟨(R Z2162 u10 10),Z6642,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2999,Z7545,Z2999,Z2999⟩⟩,⟨⟨(R u75 Z599 75),Z4854,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u85 Z1501 85),Z5870,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2330,(R Z6834 u118 118),Z2330,Z2330⟩,⟨Z3184,Z7732,Z3184,Z3184⟩⟩,⟨⟨(R u50 Z901 50),Z5143,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u96 Z1653 96),Z6138,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2473 112),(R Z7004 u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3508,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z971,Z5205,Z971,Z971⟩,⟨(R (R Z1788 u33 33) u51 51),Z6314,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u50 (R u49 Z2527 49) 50),Z7098,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨(R u1 Z212 1),Z3830,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1192,Z5513,Z1192,Z1192⟩,⟨Z2021,Z6522,Z2021,Z2021⟩,⟨Z2836,Z7458,Z2836,Z2836⟩⟩,⟨⟨Z400,Z4740,Z400,Z400⟩,⟨(R Z1385 u11 11),Z5738,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2226,Z6713,Z2226,Z2226⟩,⟨Z3049,(R (R Z7592 u98 98) u118 118),Z3049,Z3049⟩⟩,⟨⟨(R Z668 u69 69),Z4941,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1548 96),Z6002,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2350 48),Z6868,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3261,(R (R Z7760 u98 98) u118 118),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3613,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u116 Z1019 116),Z5258,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1850 116),Z6352,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2660 116),Z7137,(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨Z292,Z3868,Z292,Z292⟩,⟨(R u96 Z1241 96),Z5565,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2050 48),(R Z6560 u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2930 113),(R Z7512 u98 98),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u74 Z505 74),Z4774,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1408,Z5815,Z1408,Z1408⟩,⟨(R u48 Z2259 48),Z6745,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3108,(R Z7625 u118 118),Z3108,Z3108⟩⟩,⟨⟨Z739,Z5064,Z739,Z739⟩,⟨(R u32 Z1582 32),Z6058,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2390 112),Z6943,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3323,(R Z7789 u118 118),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z157,Z3651,Z157,Z157⟩,⟨(R u85 Z1077 85),Z5288,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1924,Z6398,Z1924,Z1924⟩,⟨(R u113 (R u85 Z2725 85) 113),Z7171,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨Z320,Z3886,Z320,Z320⟩,⟨(R (R Z1304 u73 73) u81 81),Z5649,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R (R Z2108 u33 33) u57 57),Z6602,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨(R u50 Z2966 50),(R Z7530 u98 98),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4817,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1452 96),Z5843,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2305,Z6804,Z2305,Z2305⟩,⟨Z3155,Z7703,Z3155,Z3155⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5104,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1636 32),Z6098,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2433 112),Z6984,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3384,(R Z7843 u118 118),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z183,Z3756,Z183,Z183⟩,⟨Z1148,Z5368,Z1148,Z1148⟩,⟨Z1990,Z6444,Z1990,Z1990⟩,⟨(R Z2812 u51 51),(R Z7418 u118 118),(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨Z354,Z4620,Z354,Z354⟩,⟨(R u74 Z1347 74),Z5696,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u74 Z2172 74),(R Z6676 u118 118),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3018,(R Z7558 u118 118),Z3018,Z3018⟩⟩,⟨⟨Z619,Z4868,Z619,Z619⟩,⟨(R u85 Z1507 85),Z5926,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2334,(R Z6841 u98 98),Z2334,Z2334⟩,⟨Z3207,(R Z7737 u98 98),Z3207,Z3207⟩⟩,⟨⟨Z920,Z5147,Z920,Z920⟩,⟨(R u96 Z1657 96),(R Z6150 u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2478 112),(R Z7029 u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3462,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z932 u81 81) u114 114),Z5167,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1723,Z6160,Z1723,Z1723⟩,⟨(R u112 Z2483 112),Z7082,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z188,Z3762,Z188,Z188⟩,⟨(R u85 Z1175 85),Z5417,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2007,Z6498,Z2007,Z2007⟩,⟨Z2821,(R Z7439 u118 118),Z2821,Z2821⟩⟩,⟨⟨Z372,Z4676,Z372,Z372⟩,⟨(R u74 Z1352 74),Z5704,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2197,(R Z6686 u118 118),Z2197,Z2197⟩,⟨Z3031,Z7563,Z3031,Z3031⟩⟩,⟨⟨Z631,Z4882,Z631,Z631⟩,⟨Z1515,Z5956,Z1515,Z1515⟩,⟨Z2339,(R Z6847 u98 98),Z2339,Z2339⟩,⟨Z3226,(R (R Z7743 u98 98) u118 118),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3555,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z985 u81 81),Z5227,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1800,Z6324,Z1800,Z1800⟩,⟨(R u50 (R u49 Z2532 49) 50),Z7120,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩⟩,⟨⟨Z261,Z3855,Z261,Z261⟩,⟨(R u32 Z1210 32),Z5531,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2026,(R Z6537 u98 98),Z2026,Z2026⟩,⟨(R Z2861 u52 52),Z7483,(R Z2861 u52 52),(R Z2861 u52 52)⟩⟩,⟨⟨(R u1 Z424 1),Z4754,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1395,Z5745,Z1395,Z1395⟩,⟨(R u75 Z2231 75),(R Z6721 u98 98),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3056,Z7597,Z3056,Z3056⟩⟩,⟨⟨(R Z692 u10 10),Z5007,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1559 96),Z6018,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2361 48),Z6881,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7765 u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3618,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u116 Z1025 116),Z5264,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1866 u98 98),Z6366,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u116 Z2673 116),(R Z7147 u118 118),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R Z297 u69 69),Z3874,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1250,Z5583,Z1250,Z1250⟩,⟨(R u112 Z2067 112),Z6572,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2939 113),Z7518,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4781,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u32 Z1425 32),Z5826,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2274 112),Z6786,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7688 u98 98),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u75 Z762 75),Z5069,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1603 96),Z6068,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2406 48),Z6951,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3328,(R Z7809 u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z162,Z3666,Z162,Z162⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5303,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1943,Z6414,Z1943,Z1943⟩,⟨Z2749,Z7402,Z2749,Z2749⟩⟩,⟨⟨Z333,Z4172,Z333,Z333⟩,⟨Z1312,Z5671,Z1312,Z1312⟩,⟨(R Z2131 u73 73),Z6616,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2988,Z7536,Z2988,Z2988⟩⟩,⟨⟨Z565,Z4823,Z565,Z565⟩,⟨Z1466,Z5856,Z1466,Z1466⟩,⟨Z2313,(R Z6813 u118 118),Z2313,Z2313⟩,⟨Z3164,Z7716,Z3164,Z3164⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5127,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1646 96),Z6120,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2457 48),(R Z6993 u98 98),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3395,Z7850,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,Z5185,Z941,Z941⟩,⟨(R u50 Z1729 50),Z6168,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u113 Z2511 113),Z7087,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z192,Z3821,Z192,Z192⟩,⟨(R u85 Z1185 85),Z5480,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2014,Z6504,Z2014,Z2014⟩,⟨Z2828,(R Z7445 u98 98),Z2828,Z2828⟩⟩,⟨⟨Z380,Z4704,Z380,Z380⟩,⟨Z1362,Z5712,Z1362,Z1362⟩,⟨(R Z2211 u11 11),Z6696,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3041,(R Z7578 u98 98),Z3041,Z3041⟩⟩,⟨⟨Z643,Z4904,Z643,Z643⟩,⟨(R u32 Z1531 32),Z5978,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2343,(R Z6858 u118 118),Z2343,Z2343⟩,⟨Z3235,(R Z7747 u98 98),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3561,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z990,Z5233,Z990,Z990⟩,⟨Z1815,Z6336,Z1815,Z1815⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z7129 u98 98),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z270,Z3859,Z270,Z270⟩,⟨(R u32 Z1219 32),Z5541,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2032 48),(R (R Z6549 u98 98) u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u116 Z2872 116),(R Z7491 u98 98),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R u74 Z498 74),Z4763,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u75 Z1400 75),Z5759,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2236,Z6730,Z2236,Z2236⟩,⟨(R Z3078 u52 52),(R Z7607 u118 118),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u74 Z704 74),Z5057,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1574 32),Z6026,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2377 112),Z6887,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7771 u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3633,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u116 Z1030 116),Z5269,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6382 u118 118),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u116 (R Z2677 u114 114) 116),Z7154,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨Z303,Z3878,Z303,Z303⟩,⟨(R (R Z1276 u17 17) u57 57),Z5590,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u112 Z2074 112),(R Z6584 u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2958,(R Z7522 u98 98),Z2958,Z2958⟩⟩,⟨⟨(R u75 Z546 75),Z4789,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u32 Z1432 32),Z5830,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2281 112),(R Z6796 u98 98),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3145,(R Z7693 u98 98),Z3145,Z3145⟩⟩,⟨⟨Z766,Z5077,Z766,Z766⟩,⟨(R u96 Z1607 96),(R Z6084 u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2410 48),Z6957,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3337,Z7814,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z173,Z3701,Z173,Z173⟩,⟨Z1121,Z5309,Z1121,Z1121⟩,⟨(R (R Z1973 u98 98) u118 118),Z6422,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z2787,Z7408,Z2787,Z2787⟩⟩,⟨⟨Z346,Z4352,Z346,Z346⟩,⟨(R u74 Z1336 74),Z5683,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2136,Z6628,Z2136,Z2136⟩,⟨(R Z2996 u114 114),Z7542,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4841,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R Z1488 u21 21),Z5864,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2327,Z6830,Z2327,Z2327⟩,⟨Z3176,(R Z7726 u118 118),Z3176,Z3176⟩⟩,⟨⟨Z897,Z5140,Z897,Z897⟩,⟨(R u96 Z1650 96),(R Z6132 u98 98),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2467 48),(R Z6998 u98 98),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨Z35,Z3503,Z35,Z35⟩,⟨(R (R Z962 u17 17) u51 51),Z5197,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1765,Z6306,Z1765,Z1765⟩,⟨(R u113 Z2516 113),Z7093,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3827,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u85 Z1189 85),Z5505,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2018,(R Z6516 u118 118),Z2018,Z2018⟩,⟨Z2833,(R Z7450 u98 98),Z2833,Z2833⟩⟩,⟨⟨Z386,Z4733,Z386,Z386⟩,⟨Z1378,Z5730,Z1378,Z1378⟩,⟨(R u75 Z2219 75),Z6708,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3046,(R Z7588 u98 98),Z3046,Z3046⟩⟩,⟨⟨Z660,Z4921,Z660,Z660⟩,⟨(R u32 Z1535 32),(R Z5992 u98 98),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2347,Z6862,Z2347,Z2347⟩,⟨Z3252,(R Z7752 u98 98),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1016,Z5253,Z1016,Z1016⟩,⟨Z1820,Z6346,Z1820,Z1820⟩,⟨(R u113 Z2615 113),(R Z7134 u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z287,Z3863,Z287,Z287⟩,⟨(R u96 Z1235 96),Z5561,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2045 48),(R Z6554 u98 98),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2924 113),Z7498,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u74 Z502 74),Z4771,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1404,Z5801,Z1404,Z1404⟩,⟨(R u48 Z2249 48),Z6740,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u116 Z3093 116),Z7617,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z721,Z5061,Z721,Z721⟩,⟨(R u32 Z1579 32),Z6048,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2387 112),(R Z6896 u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3320,Z7779,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z152,Z3645,Z152,Z152⟩,⟨Z1036,Z5284,Z1036,Z1036⟩,⟨(R Z1920 u69 69),Z6392,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u113 Z2719 113),(R Z7164 u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z310,Z3883,Z310,Z310⟩,⟨Z1281,Z5624,Z1281,Z1281⟩,⟨(R (R Z2104 u33 33) u57 57),Z6596,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R u50 Z2963 50),(R Z7527 u98 98),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨(R u75 Z556 75),Z4803,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u96 Z1446 96),Z5835,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2295,(R Z6801 u118 118),Z2295,Z2295⟩,⟨Z3152,Z7697,Z3152,Z3152⟩⟩,⟨⟨Z777,Z5092,Z777,Z777⟩,⟨(R u32 Z1628 32),Z6092,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2430 112),(R Z6966 u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3357,(R Z7824 u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z179,Z3708,Z179,Z179⟩,⟨(R u85 Z1127 85),Z5344,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1977,Z6436,Z1977,Z1977⟩,⟨Z2807,(R Z7413 u98 98),Z2807,Z2807⟩⟩,⟨⟨(R Z350 u69 69),Z4536,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u74 Z1341 74),Z5690,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u74 Z2166 74),Z6644,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3005,(R Z7547 u118 118),Z3005,Z3005⟩⟩,⟨⟨(R u75 Z600 75),Z4859,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨Z1502,Z5871,Z1502,Z1502⟩,⟨Z2331,Z6836,Z2331,Z2331⟩,⟨Z3190,(R Z7733 u98 98),Z3190,Z3190⟩⟩,⟨⟨(R u50 Z902 50),Z5144,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u96 Z1654 96),Z6140,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2474 112),Z7007,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3510,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z979,Z5211,Z979,Z979⟩,⟨(R (R Z1789 u33 33) u51 51),Z6316,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u50 (R u49 Z2528 49) 50),Z7099,(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩⟩,⟨⟨Z247,Z3831,Z247,Z247⟩,⟨Z1193,Z5522,Z1193,Z1193⟩,⟨Z2022,Z6524,Z2022,Z2022⟩,⟨Z2837,(R Z7463 u118 118),Z2837,Z2837⟩⟩,⟨⟨Z403,Z4743,Z403,Z403⟩,⟨Z1388,Z5741,Z1388,Z1388⟩,⟨Z2227,Z6716,Z2227,Z2227⟩,⟨Z3050,(R Z7593 u98 98),Z3050,Z3050⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4947,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1549 96),Z6004,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2351 48),(R Z6875 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3262,(R (R Z7761 u98 98) u118 118),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1021,Z5259,Z1021,Z1021⟩,⟨(R u116 Z1852 116),Z6358,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2663 116),(R Z7140 u118 118),(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨Z293,Z3869,Z293,Z293⟩,⟨(R u96 Z1242 96),Z5571,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2058 112),(R Z6562 u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2933 113),Z7513,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4775,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨Z1413,Z5816,Z1413,Z1413⟩,⟨(R u48 Z2260 48),Z6746,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3109,(R Z7626 u118 118),Z3109,Z3109⟩⟩,⟨⟨Z740,Z5065,Z740,Z740⟩,⟨(R u96 Z1599 96),Z6060,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2402 48),Z6946,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3324,Z7792,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z158,Z3654,Z158,Z158⟩,⟨(R u85 Z1083 85),Z5289,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1925,Z6406,Z1925,Z1925⟩,⟨(R u113 (R u85 Z2726 85) 113),Z7172,(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨Z323,Z4088,Z323,Z323⟩,⟨(R (R Z1305 u73 73) u81 81),Z5652,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R (R Z2109 u33 33) u57 57),Z6604,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z2978,Z7531,Z2978,Z2978⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4818,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1456 96),Z5845,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2308,Z6805,Z2308,Z2308⟩,⟨Z3156,Z7708,Z3156,Z3156⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5107,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1642 32),Z6110,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2434 112),Z6985,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3385,(R Z7844 u118 118),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z184,Z3758,Z184,Z184⟩,⟨Z1154,Z5389,Z1154,Z1154⟩,⟨Z1993,Z6446,Z1993,Z1993⟩,⟨(R (R Z2813 u51 51) u53 53),Z7420,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z356,Z4628,Z356,Z356⟩,⟨Z1348,Z5697,Z1348,Z1348⟩,⟨(R u74 Z2178 74),(R Z6678 u118 118),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7559 u118 118),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z621,Z4875,Z621,Z621⟩,⟨(R u85 Z1509 85),(R Z5934 u118 118),(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2335,(R (R Z6843 u98 98) u118 118),Z2335,Z2335⟩,⟨(R Z3208 u118 118),(R Z7738 u98 98),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z921,Z5148,Z921,Z921⟩,⟨(R u96 Z1658 96),(R Z6152 u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2479 112),Z7068,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3452⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33185 ok33185)
