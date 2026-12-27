import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s37594 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3277107) (lf 1062958370958917654) (lf 1106053)) (node (lf 1319071) (lf 9297996769550045495326) (lf 1319071) (lf 1319071)) (node (lf 1056817) (lf 9372081013107238862932) (lf 1056817) (lf 1056817)) (node (lf 6376087631) (lf 17247977588) (lf 6376087631) (lf 6376087631))) (node (node (lf 1206988891270283277) (lf 3408241) (lf 1071941381897699354) (lf 1206988891270283277)) (node (lf 102266259734699) (lf 9372080988917983051816) (lf 102266259734699) (lf 102266259734699)) (node (lf 128106595147913) (lf 882794047046451212) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803241) (lf 693631311784656908) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 82209907429036952849072136) (lf 7527091316375616405520) (lf 1071950177722286122) (lf 82209907429036952849072136)) (node (lf 7583703085) (lf 7600959373956556062766) (lf 7583703085) (lf 7583703085)) (node (lf 61028197523471) (lf 129753177489430) (lf 61028197523471) (lf 61028197523471)) (node (lf 1675407239156768852) (lf 1062927585304739854) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 50029859676187) (lf 7379409283991684235292) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416524441) (lf 8043699252721969889338) (lf 12416524441) (lf 12416524441)) (node (lf 65427317907527) (lf 909820594022334506) (lf 65427317907527) (lf 65427317907527)) (node (lf 3187075) (lf 1062930883705405460) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 1071986461069115414) (lf 11208302727)) (node (lf 3691323431) (lf 9371927861033094037534) (lf 3691323431) (lf 3691323431)) (node (lf 2105505) (lf 141296371245064) (lf 2105505) (lf 2105505)) (node (lf 17114587343) (lf 74774575497224) (lf 17114587343) (lf 17114587343))) (node (node (lf 95118293049477) (lf 3539321) (lf 8560181053094384680996) (lf 95118293049477)) (node (lf 95119232770189) (lf 9150395803058917769260) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410282221707) (lf 1157515273717448718) (lf 120410282221707) (lf 120410282221707)) (node (lf 1639378441399271468) (lf 7305676342096147333132) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 1220629) (lf 9371873810140984098832) (lf 1062960569982206002) (lf 1220629)) (node (lf 1378133375436881971) (lf 9150666020136072118318) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 8191291231262545068174) (lf 1157532866709061658) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 113643749955258445950943320) (lf 6272586620770541846548) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 837756402579759242) (lf 9297969746852769595420) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 855787295844155546) (lf 9372062984415078187066) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8120901705) (lf 141300800766002) (lf 8120901705) (lf 8120901705)) (node (lf 3293453) (lf 84670180179990) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110510650499207) (lf 3260747) (lf 7231889373497756303386) (lf 110510650499207)) (node (lf 57727112224777) (lf 7379517376979811090472) (lf 57727112224777) (lf 57727112224777)) (node (lf 116561924366468) (lf 725164211529007112) (lf 116561924366468) (lf 116561924366468)) (node (lf 2105567) (lf 1071931485487251464) (lf 2105567) (lf 2105567))) (node (node (lf 1216014782356914191) (lf 3539327) (lf 91267652796454) (lf 1216014782356914191)) (node (lf 1433647) (lf 8043699245025388494892) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114897932) (lf 141296774627342) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735087) (lf 1071933685047869452) (lf 8523735087) (lf 8523735087))) (node (node (lf 117108525670533) (lf 6715371531134182948888) (lf 8560181070686570725444) (lf 117108525670533)) (node (lf 103366241058964) (lf 9372026952319524274228) (lf 103366241058964) (lf 103366241058964)) (node (lf 14027448525) (lf 1157516374705487908) (lf 14027448525) (lf 14027448525)) (node (lf 68727732084797) (lf 747678905359712276) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 121506572230797) (lf 9150666010240467468316) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091067) (lf 9298239987019668127816) (lf 16980091067) (lf 16980091067)) (node (lf 67626072629275) (lf 141300398506052) (lf 67626072629275) (lf 67626072629275)) (node (lf 3391773) (lf 1071947978161569814) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7379454317793767399556) (lf 3490139) (lf 8707745992987516633114) (lf 7379454317793767399556)) (node (lf 6789194545579406164104) (lf 9298059825442386935848) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 48933166964805) (lf 141296371925000) (lf 48933166964805) (lf 48933166964805)) (node (lf 974959) (lf 8707529812508821061644) (lf 974959) (lf 974959))) (node (node (lf 113811198828687) (lf 6641602564839673528336) (lf 891806189405749290) (lf 113811198828687)) (node (lf 131403384971407) (lf 9372062976718496792620) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132676) (lf 88521021014038) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 111225898279995991998988336) (lf 693632411296284686) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5838921751) (lf 9297996766251510611992) (lf 1044943973120802886) (lf 5838921751)) (node (lf 3825655833) (lf 8855392018564662329398) (lf 3825655833) (lf 3825655833)) (node (lf 64327672045637) (lf 91270270042150) (lf 64327672045637) (lf 64327672045637)) (node (lf 69827243663455) (lf 81371645493268) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 52231030431767) (lf 7379481342685233922078) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819325111) (lf 9298276018015710412876) (lf 12819325111) (lf 12819325111)) (node (lf 6241820701) (lf 141300801126474) (lf 6241820701) (lf 6241820701)) (node (lf 3424553) (lf 127550328553494) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 9463472261) (lf 3277113) (lf 108859839004694) (lf 9463472261)) (node (lf 1351717) (lf 9150485867354883948574) (lf 1351717) (lf 1351717)) (node (lf 1564849) (lf 9372062999808240975958) (lf 1564849) (lf 1564849)) (node (lf 8523604055) (lf 6051198663690790535176) (lf 8523604055) (lf 8523604055))) (node (node (lf 86321394720907) (lf 3506545) (lf 7231871364596804927524) (lf 86321394720907)) (node (lf 1417261) (lf 8855220876281263800364) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 1157552656979132428) (lf 128107668906121) (lf 128107668906121)) (node (lf 131957033337000) (lf 8781343810401557757964) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 114908697043081) (lf 7527109330774125920272) (lf 1062957271447273522) (lf 114908697043081)) (node (lf 11879702701) (lf 7600977388355065577518) (lf 11879702701) (lf 11879702701)) (node (lf 131405666967751) (lf 10805477398) (lf 131405666967751) (lf 131405666967751)) (node (lf 69827109511255) (lf 747678904554274836) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 3959676955) (lf 8043492070646436053020) (lf 3959676955) (lf 3959676955)) (node (lf 67624059232299) (lf 8043708259921224646714) (lf 67624059232299) (lf 67624059232299)) (node (lf 103367511432038939215052822) (lf 1071950180607967274) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3416479) (lf 1071938083362816020) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 130849669234710) (lf 13356032135)) (node (lf 100616656707719) (lf 9372080983420424912926) (lf 100616656707719) (lf 100616656707719)) (node (lf 1459212463857270853) (lf 88521021857818) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778321) (lf 738665109035188232) (lf 778321) (lf 778321))) (node (node (lf 6346382602072256233604) (lf 3309947) (lf 909817292601770020) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 7379535393577343860780) (lf 97318390243469) (lf 97318390243469)) (node (lf 119860459298954) (lf 88520215904270) (lf 119860459298954) (lf 119860459298954)) (node (lf 139104127393965) (lf 1044912086343630860) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5704491029) (lf 9372080975723843518480) (lf 111058862293042) (lf 5704491029)) (node (lf 64324987412501) (lf 9372080992216517935150) (lf 64324987412501) (lf 64324987412501)) (node (lf 8781650092016033906830) (lf 909811795781828634) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140754200363192) (lf 7453178241490100633620) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 981886983952621706) (lf 7527109337371195686940) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 103366643761306) (lf 9150503904843137646664) (lf 103366643761306) (lf 103366643761306)) (node (lf 14564384969) (lf 141303216980018) (lf 14564384969) (lf 14564384969)) (node (lf 3408145) (lf 90163309215766) (lf 3408145) (lf 3408145)))) (node (node (node (lf 92918464454789) (lf 3457357) (lf 765696606833295386) (lf 92918464454789)) (node (lf 97318121824421) (lf 9371765736944066543656) (lf 97318121824421) (lf 97318121824421)) (node (lf 5839069255) (lf 1157516372826439688) (lf 5839069255) (lf 5839069255)) (node (lf 2105565) (lf 8781541966586139164680) (lf 2105565) (lf 2105565))) (node (node (lf 113809185431691) (lf 7526956208386795044880) (lf 882796794617561126) (lf 113809185431691)) (node (lf 34637770743823) (lf 9371864818334892130348) (lf 34637770743823) (lf 34637770743823)) (node (lf 121509793849541) (lf 693635715132768276) (lf 121509793849541) (lf 121509793849541)) (node (lf 140203907735727) (lf 8781316789903305113614) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 954848893111279748) (lf 7822194189957278826520) (lf 8781695121958818873412) (lf 954848893111279748)) (node (lf 30239992635415) (lf 8855274924974350483510) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027432137) (lf 1157533966891794468) (lf 14027432137) (lf 14027432137)) (node (lf 114852675792889672658419772) (lf 7231889370199221420052) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8117414157133615939732) (lf 6346436652957855711262) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12684992669) (lf 9372081006510169096264) (lf 12684992669) (lf 12684992669)) (node (lf 14832853195) (lf 1157552660871446598) (lf 14832853195) (lf 14832853195)) (node (lf 3522845) (lf 93461844148246) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13624254603) (lf 3408225) (lf 8781541976481743814682) (lf 13624254603)) (node (lf 8560118009301034123400) (lf 9371864816135868874792) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 44535120437257) (lf 725160913262510092) (lf 44535120437257) (lf 44535120437257)) (node (lf 974887) (lf 747674506507763724) (lf 974887) (lf 974887))) (node (node (lf 7600842271574581174410) (lf 7895981161854204739600) (lf 1071950177184923690) (lf 7600842271574581174410)) (node (lf 7010555477762724118670) (lf 7822239238048180518958) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854107422429315212) (lf 141298384551958) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192107217) (lf 765690009897746446) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 84628054252200188107210772) (lf 9150503878454858579992) (lf 1071965570885075014) (lf 84628054252200188107210772)) (node (lf 8120639541) (lf 9298122883533751631926) (lf 8120639541) (lf 8120639541)) (node (lf 12544308438262711230484) (lf 909818394999078950) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 140754603065566) (lf 882786898744475668) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 105014032031887) (lf 6715425577628246376478) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819292335) (lf 9371909873022863589454) (lf 12819292335) (lf 12819292335)) (node (lf 14832853205) (lf 141302814376040) (lf 14832853205) (lf 14832853205)) (node (lf 3162411) (lf 7919255574) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 10000375941) (lf 3350935) (lf 111058459639830) (lf 10000375941)) (node (lf 99517413531813) (lf 8043708244528061857822) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548465) (lf 9372026973210245202010) (lf 1548465) (lf 1548465)) (node (lf 8523603999) (lf 666607519426314248) (lf 8523603999) (lf 8523603999))) (node (node (lf 112710479093899) (lf 3309941) (lf 882795691481907236) (lf 112710479093899)) (node (lf 59926403915789) (lf 6862999537914772619308) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443753096) (lf 141296640376844) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1941613) (lf 738667308058443788) (lf 1941613) (lf 1941613))) (node (node (lf 7674638256168252850312) (lf 7600959357463881646096) (lf 909835981346619442) (lf 7674638256168252850312)) (node (lf 11879686313) (lf 9371864819434403758126) (lf 11879686313) (lf 11879686313)) (node (lf 113813078204559) (lf 17247977494) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523800663) (lf 891794094777614356) (lf 8523800663) (lf 8523800663))) (node (node (lf 87421711769739) (lf 6641602571436743295004) (lf 87421711769739) (lf 87421711769739)) (node (lf 67624193450011) (lf 8855419042361449857082) (lf 67624193450011) (lf 67624193450011)) (node (lf 1777753) (lf 93469293887530) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 765696601867108374) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133852274697) (lf 3408201) (lf 8188231702) (lf 40133852274697)) (node (lf 95668787273862) (lf 9150359772062875484200) (lf 95668787273862) (lf 95668787273862)) (node (lf 117111747322053) (lf 10805583994) (lf 117111747322053) (lf 117111747322053)) (node (lf 1056861) (lf 747672312719130632) (lf 1056861) (lf 1056861))) (node (node (lf 7527046286980775231620) (lf 3441021) (lf 882796790993535014) (lf 7527046286980775231620)) (node (lf 130303739076749) (lf 9150422824656682041388) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710789) (lf 909815644944941070) (lf 59928551710789) (lf 59928551710789)) (node (lf 138554371571884) (lf 76973733199884) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 46732801155093) (lf 7895909108658213191704) (lf 127551268519986) (lf 46732801155093)) (node (lf 93091568025198314593337380) (lf 8043618184630142189620) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7583965263) (lf 1157554856941944858) (lf 7583965263) (lf 7583965263)) (node (lf 69827377979483) (lf 693635714260353044) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 51129237069837) (lf 9371846795140289593372) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107771) (lf 9150512912042392404040) (lf 8389107771) (lf 8389107771)) (node (lf 16711885013) (lf 10805526578) (lf 16711885013) (lf 16711885013)) (node (lf 3522833) (lf 90167872618518) (lf 3522833) (lf 3522833)))) (node (node (node (lf 110511187435657) (lf 3424597) (lf 891797393312727066) (lf 110511187435657)) (node (lf 128104984289447) (lf 9150422822457658785832) (lf 128104984289447) (lf 128104984289447)) (node (lf 118210990497927) (lf 1157532865501102088) (lf 118210990497927) (lf 118210990497927)) (node (lf 1777825) (lf 7231763265011608305676) (lf 1777825) (lf 1777825))) (node (node (lf 96217938927759) (lf 7526974222785304559632) (lf 8781559997477323096102) (lf 96217938927759)) (node (lf 97318524510375) (lf 9371873825534146887724) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793849485) (lf 1157532866306408468) (lf 121509793849485) (lf 121509793849485)) (node (lf 139654084812974) (lf 78068681195534) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 7822230220957885309060) (lf 7379508360984463310872) (lf 8560199086184591867974) (lf 7822230220957885309060)) (node (lf 93696104730988573316399126) (lf 9150485880549023481910) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14027399313) (lf 1157554857613033508) (lf 14027399313) (lf 14027399313)) (node (lf 139104127525053) (lf 765693308432629780) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 17044242358287) (lf 8043537107742221467678) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341807) (lf 9298122895628379537484) (lf 4228341807) (lf 4228341807)) (node (lf 122610245001371) (lf 141300532674630) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473695) (lf 1044928579017981974) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11476885643) (lf 3514795) (lf 1044919783730774042) (lf 11476885643)) (node (lf 1342104577880981547) (lf 9150548923247225389096) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 99135754527527676485877768) (lf 141296639590412) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7584161865) (lf 909804095509020684) (lf 7584161865) (lf 7584161865))) (node (node (lf 9346855575561) (lf 9371720687753653223440) (lf 882798993238163498) (lf 9346855575561)) (node (lf 8781505959783715618958) (lf 9297978763947629002798) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523139599) (lf 17247387670) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507057856721) (lf 1062927584633176078) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 119307280490633) (lf 9372026936926361485336) (lf 1062960570653573194) (lf 119307280490633)) (node (lf 94300641405253634983526424) (lf 9372026953419035902006) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14832804037) (lf 1157555957258895398) (lf 14832804037) (lf 14832804037)) (node (lf 1056895) (lf 8781541973183208931348) (lf 1056895) (lf 1056895))) (node (node (lf 999903581619609754) (lf 6863008537417445982238) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 17114325167) (lf 9298276019115222040654) (lf 17114325167) (lf 17114325167)) (node (lf 14832804045) (lf 1157555961956515948) (lf 14832804045) (lf 14832804045)) (node (lf 3309867) (lf 1044942872669356054) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 13221666949) (lf 3473729) (lf 1071984262045827094) (lf 13221666949)) (node (lf 94569275629700) (lf 8043744273325080887326) (lf 94569275629700) (lf 94569275629700)) (node (lf 1515681) (lf 9298276037806919712880) (lf 1515681) (lf 1515681)) (node (lf 14967070879) (lf 882780298318888968) (lf 14967070879) (lf 14967070879))) (node (node (lf 112709673787525) (lf 3424633) (lf 1071946878650040356) (lf 112709673787525)) (node (lf 97318390292645) (lf 7822230229749414133804) (lf 97318390292645) (lf 97318390292645)) (node (lf 181425459003467) (lf 88520215674894) (lf 181425459003467) (lf 181425459003467)) (node (lf 68726792233005) (lf 747674507313201164) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 417813) (lf 7896125277042280857616) (lf 108859436351538) (lf 417813)) (node (lf 16174686377) (lf 9371873826633658515502) (lf 16174686377) (lf 16174686377)) (node (lf 122609439662223) (lf 1157518573057687578) (lf 122609439662223) (lf 122609439662223)) (node (lf 2039929) (lf 1071938082556788756) (lf 2039929) (lf 2039929))) (node (node (lf 120407060603019) (lf 6862999529118679597084) (lf 120407060603019) (lf 120407060603019)) (node (lf 67623924883483) (lf 9150666026733141884986) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973401625) (lf 108856349179937) (lf 5973401625) (lf 5973401625)) (node (lf 3178765) (lf 909811792090447894) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1188989886728896521) (lf 3539273) (lf 747682203894595610) (lf 1188989886728896521)) (node (lf 22542605918217) (lf 8855220874082240544808) (lf 22542605918217) (lf 22542605918217)) (node (lf 116561924391109) (lf 666607520298729480) (lf 116561924391109) (lf 116561924391109)) (node (lf 106390194915959185433296928) (lf 891787497708077064) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 43432789811215) (lf 3359103) (lf 1062940778772709414) (lf 43432789811215)) (node (lf 8707655931444491223180) (lf 8043681230626878980140) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132458639373) (lf 1157554856136638478) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584210991) (lf 8707754992490189996044) (lf 7584210991) (lf 7584210991))) (node (node (lf 117108525703317) (lf 7526983234382605828120) (lf 130849803452466) (lf 117108525703317)) (node (lf 846777897163456660) (lf 9298077846437966217268) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 5436448785) (lf 88521021767706) (lf 5436448785) (lf 5436448785)) (node (lf 1702428837122097210) (lf 738671706104954900) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 85837127663781805736280076) (lf 8855419025868775440412) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107741) (lf 9150548940839411433544) (lf 8389107741) (lf 8389107741)) (node (lf 16711884953) (lf 1157554859760517188) (lf 16711884953) (lf 16711884953)) (node (lf 3473689) (lf 891803990382395414) (lf 3473689) (lf 3473689)))) (node (node (node (lf 7379382255801213173892) (lf 3359063) (lf 1071941381091901466) (lf 7379382255801213173892)) (node (lf 128104984289445) (lf 7896107275837910876200) (lf 128104984289445) (lf 128104984289445)) (node (lf 117661167575174) (lf 1044923633363648520) (lf 117661167575174) (lf 117661167575174)) (node (lf 909417) (lf 666609714020384780) (lf 909417) (lf 909417))) (node (node (lf 113811198697611) (lf 7379409277394614468624) (lf 1071947978564812838) (lf 113811198697611)) (node (lf 105015105904807) (lf 9298140892434703007788) (lf 105015105904807) (lf 105015105904807)) (node (lf 130306155323533) (lf 1157555956050935828) (lf 130306155323533) (lf 130306155323533)) (node (lf 1974385) (lf 1062927584632946702) (lf 1974385) (lf 1974385))) (node (node (lf 47830836387863) (lf 7527091320773662916632) (lf 909835984299442246) (lf 47830836387863)) (node (lf 12349530278) (lf 7896134305132256542774) (lf 12349530278) (lf 12349530278)) (node (lf 1794261) (lf 90170759004196) (lf 1794261) (lf 1794261)) (node (lf 1153060608667254972) (lf 909808493555761172) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 52228882915343) (lf 7527046288075924013086) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228309023) (lf 9371927886321861476428) (lf 4228309023) (lf 4228309023)) (node (lf 6241869901) (lf 1157552661139882058) (lf 6241869901) (lf 6241869901)) (node (lf 3195173) (lf 93466407550998) (lf 3195173) (lf 3195173)))) (node (node (node (lf 24740957921293) (lf 3309933) (lf 1062934182240288794) (lf 24740957921293)) (node (lf 102816082665643) (lf 9298239969427482083368) (lf 102816082665643) (lf 102816082665643)) (node (lf 128106595147973) (lf 1157515273583230988) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642281) (lf 76973598752780) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 44531361882121) (lf 7527082309176361648144) (lf 8781541985277836836906) (lf 44531361882121)) (node (lf 3288719377) (lf 8855274920576303972398) (lf 3288719377) (lf 3288719377)) (node (lf 61029271330891) (lf 111061479538710) (lf 61029271330891) (lf 61029271330891)) (node (lf 68727597867093) (lf 8781541969884674048014) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7969822190145161560200) (lf 6346391615862070296604) (lf 1071984262582747240) (lf 7969822190145161560200)) (node (lf 16711622839) (lf 8043681238323460374586) (lf 16711622839) (lf 16711622839)) (node (lf 121510330671253) (lf 141298385240102) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105599) (lf 8781695095570539806740) (lf 2105599) (lf 2105599))) (node (node (lf 270367) (lf 8855256897381701435422) (lf 270367) (lf 270367)) (node (lf 499761) (lf 9371927890719907987540) (lf 499761) (lf 499761)) (node (lf 14832738461) (lf 141303217029230) (lf 14832738461) (lf 14832738461)) (node (lf 3506477) (lf 107760058925078) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 1138821) (lf 3391797) (lf 1071965570347876374) (lf 1138821)) (node (lf 1319069) (lf 9371783745845017919518) (lf 1319069) (lf 1319069)) (node (lf 96718788214909369626001440) (lf 9150666042126304673878) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604059) (lf 17247977590) (lf 8523604059) (lf 8523604059))) (node (node (lf 1207006483456327693) (lf 3441009) (lf 84670315135002) (lf 1207006483456327693)) (node (lf 95669055742090) (lf 6641611587432091074604) (lf 95669055742090) (lf 95669055742090)) (node (lf 128107132035269) (lf 882782501436162060) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789159081) (lf 7231817308207136849932) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 82209907429036952849055752) (lf 7896026197850478526480) (lf 891820483057057842) (lf 82209907429036952849055752)) (node (lf 3288670225) (lf 8855337970971087274030) (lf 3288670225) (lf 3288670225)) (node (lf 61029271330831) (lf 141303082745878) (lf 61029271330831) (lf 61029271330831)) (node (lf 1675405039931916340) (lf 1071934784559497230) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 3959660571) (lf 7526983236581629083676) (lf 3959660571) (lf 3959660571)) (node (lf 16711622825) (lf 8855355991966666555450) (lf 16711622825) (lf 16711622825)) (node (lf 65427317907479) (lf 1157536166317735978) (lf 65427317907479) (lf 65427317907479)) (node (lf 3252619) (lf 1062930883839623188) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 129750157590550) (lf 13355786375)) (node (lf 3691372583) (lf 9150666011339979096094) (lf 3691372583) (lf 3691372583)) (node (lf 9445588753034933305504) (lf 88520082333708) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14966972575) (lf 74774709714952) (lf 14966972575) (lf 14966972575))) (node (node (lf 112710479093893) (lf 3187075) (lf 8707755005684329529380) (lf 112710479093893)) (node (lf 130303739125925) (lf 9297969755648862617644) (lf 130303739125925) (lf 130303739125925)) (node (lf 119860593524939) (lf 747686058359308302) (lf 119860593524939) (lf 119860593524939)) (node (lf 139104396091597) (lf 882782497342373900) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1946361877) (lf 9371900831738748370960) (lf 1071967769371164722) (lf 1946361877)) (node (lf 1482805) (lf 9298239972726016966702) (lf 1482805) (lf 1482805)) (node (lf 8781587041621250719886) (lf 891797397272313882) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 113643749955258445145505848) (lf 693635709831168020) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 981871590655615114) (lf 7379517370382741323804) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 104466222637226) (lf 9372080998813587701818) (lf 104466222637226) (lf 104466222637226)) (node (lf 5973286937) (lf 141302814277682) (lf 5973286937) (lf 5973286937)) (node (lf 3326221) (lf 84670314397718) (lf 3326221) (lf 3326221)))) (node (node (node (lf 92919001325703) (lf 3293515) (lf 7305676349792728727578) (lf 92919001325703)) (node (lf 89464347790445215167578120) (lf 7896026211044618059816) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1630279) (lf 1157509775756574728) (lf 1630279) (lf 1630279)) (node (lf 1826977) (lf 74774575726600) (lf 1826977) (lf 1826977))) (node (node (lf 1216014783430656015) (lf 5756068777307456864272) (lf 7305793449980110340134) (lf 1216014783430656015)) (node (lf 26941189349391) (lf 8855355984270085161004) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912724082885) (lf 88520618328084) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449731119) (lf 76974002192396) (lf 7449731119) (lf 7449731119))) (node (node (lf 117110136348821) (lf 7379454317788934766616) (lf 8781541999571487998020) (lf 117110136348821)) (node (lf 846777897163456660) (lf 9372062981116543303732) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14027448521) (lf 1157518573728776228) (lf 14027448521) (lf 14027448521)) (node (lf 68727732019293) (lf 8560036929110215540756) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 103914386137229) (lf 9372026939125384740892) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058221) (lf 9372026963314640552008) (lf 12685058221) (lf 12685058221)) (node (lf 12765570287955624935450) (lf 909835987185123398) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3440925) (lf 91267250044950) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9597722763) (lf 3539291) (lf 882790197145141274) (lf 9597722763)) (node (lf 8560118009301034123428) (lf 9371846801737359360040) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729259987013) (lf 141296371941384) (lf 57729259987013) (lf 57729259987013)) (node (lf 909383) (lf 666609718449569804) (lf 909383) (lf 909383))) (node (node (lf 6420178585566483398790) (lf 6862963493724590800912) (lf 909820588183666730) (lf 6420178585566483398790)) (node (lf 105015105872015) (lf 9372080991117006307372) (lf 105015105872015) (lf 105015105872015)) (node (lf 8117504253868195217548) (lf 90170758299670) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 111225898279995991730552880) (lf 738668407570071566) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 47832447049751) (lf 9371783742546483036184) (lf 8781713137456840015942) (lf 47832447049751)) (node (lf 8120639543) (lf 9371900852629469298742) (lf 8120639543) (lf 8120639543)) (node (lf 51132995510293) (lf 141298384650278) (lf 51132995510293) (lf 51132995510293)) (node (lf 115457138711704186634616894) (lf 81371779710996) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86441664369572614550798358) (lf 7600842271570151194654) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325103) (lf 9372062994310682837068) (lf 12819325103) (lf 12819325103)) (node (lf 8389369933) (lf 141300801159242) (lf 8389369933) (lf 8389369933)) (node (lf 3457321) (lf 129749620244502) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 10000343173) (lf 3309881) (lf 1044946171204288534) (lf 10000343173)) (node (lf 160531650773029) (lf 9371846796239801221150) (lf 160531650773029) (lf 160531650773029)) (node (lf 1564833) (lf 9372081014206750490710) (lf 1564833) (lf 1564833)) (node (lf 6376054815) (lf 6124985639985762959368) (lf 6376054815) (lf 6376054815))) (node (node (lf 95117487743115) (lf 3539313) (lf 7305658340891777351716) (lf 95117487743115)) (node (lf 24741897609229) (lf 9297942734051098345516) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769540) (lf 1157554856002420748) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136355079848104) (lf 693631316213841932) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 6493974569610265067656) (lf 8043618164838932889616) (lf 1071964470836232242) (lf 6493974569610265067656)) (node (lf 11879702697) (lf 7896125293534955274286) (lf 11879702697) (lf 11879702697)) (node (lf 114912858267791) (lf 17247928342) (lf 114912858267791) (lf 114912858267791)) (node (lf 69827109511223) (lf 765693303332192276) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 6107160603) (lf 9371657643955939688476) (lf 6107160603) (lf 6107160603)) (node (lf 67624193450035) (lf 8855364999165921312826) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564384967) (lf 1157555957527330858) (lf 14564384967) (lf 14564384967)) (node (lf 3449251) (lf 81371780251668) (lf 3449251) (lf 3449251)))) (node (node (node (lf 891803995215036551) (lf 3342661) (lf 130849803452438) (lf 891803995215036551)) (node (lf 100617059360903) (lf 6420241649148895789096) (lf 100617059360903) (lf 100617059360903)) (node (lf 178125984563269) (lf 141302814277665) (lf 178125984563269) (lf 178125984563269)) (node (lf 1056863) (lf 7231862342004387381256) (lf 1056863) (lf 1056863))) (node (node (lf 7526974222789667537028) (lf 3375485) (lf 765703199473877030) (lf 7526974222789667537028)) (node (lf 130304007577765) (lf 7527109346167288709164) (lf 130304007577765) (lf 130304007577765)) (node (lf 119860593516682) (lf 141296774037518) (lf 119860593516682) (lf 119860593516682)) (node (lf 138554573168844) (lf 1062926485121548300) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 5704687637) (lf 5829873772398985314328) (lf 1062977062656868402) (lf 5704687637)) (node (lf 64325255864357) (lf 7896026217641687826484) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712209) (lf 1157536165243994138) (lf 1712209) (lf 1712209)) (node (lf 140754200232120) (lf 8559982885914686996500) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 1286173) (lf 8043618171436002656284) (lf 1286173) (lf 1286173)) (node (lf 104466155389082) (lf 9298077857433082495048) (lf 104466155389082) (lf 104466155389082)) (node (lf 16711885015) (lf 10805477426) (lf 16711885015) (lf 16711885015)) (node (lf 3440913) (lf 891802890870751254) (lf 3440913) (lf 3440913)))) (node (node (node (lf 110510650499205) (lf 3490125) (lf 765696606967513114) (lf 110510650499205)) (node (lf 101716168335525) (lf 7379535391378320605224) (lf 101716168335525) (lf 101716168335525)) (node (lf 1468220762757857351) (lf 1157518571849728008) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810593) (lf 891787500929466376) (lf 1810593) (lf 1810593))) (node (node (lf 87420906365063) (lf 7822104113566684741648) (lf 8560181054193896308774) (lf 87420906365063)) (node (lf 61026049810447) (lf 8043708252224643252268) (lf 61026049810447) (lf 61026049810447)) (node (lf 130305886871749) (lf 1157516373631746068) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507191861423) (lf 693632409685639182) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 954862087519273109) (lf 9150359763266782461976) (lf 1062957272387125316) (lf 954862087519273109)) (node (lf 65424633258023) (lf 9297996782744185028662) (lf 65424633258023) (lf 65424633258023)) (node (lf 16174948557) (lf 909817295487451172) (lf 16174948557) (lf 16174948557)) (node (lf 114852675792889672658288700) (lf 7305676346494193844244) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615939724) (lf 6715371534432717832222) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980091053) (lf 8855365009061525962828) (lf 16980091053) (lf 16980091053)) (node (lf 14832853147) (lf 1157554859894734918) (lf 14832853147) (lf 14832853147)) (node (lf 3359007) (lf 882798990016725014) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10403045515) (lf 3440993) (lf 891797396534116378) (lf 10403045515)) (node (lf 8560118009301034107016) (lf 8855364989270316662824) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729259970569) (lf 666609719321985036) (lf 57729259970569) (lf 57729259970569)) (node (lf 581671) (lf 76969169567756) (lf 581671) (lf 581671))) (node (node (lf 7600842271574581174406) (lf 8043555114444149587984) (lf 93466273398826) (lf 7600842271574581174406)) (node (lf 8781505959783715651750) (lf 7896026214343152943150) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898083468) (lf 93469293232150) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192107185) (lf 882783596854001678) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84628054252200188107210760) (lf 9298077831044803428376) (lf 108859570946118) (lf 84628054252200188107210760)) (node (lf 3825541145) (lf 9371909859828724056118) (lf 3825541145) (lf 3825541145)) (node (lf 102762974726248130400518164) (lf 1157552658723962918) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140754602934462) (lf 882786899012911124) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 122606218076303) (lf 6862999530218191224862) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819292319) (lf 9150666037728258162766) (lf 12819292319) (lf 12819292319)) (node (lf 14832853197) (lf 127554154315880) (lf 14832853197) (lf 14832853197)) (node (lf 3195179) (lf 8187691030) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 11074117765) (lf 3375425) (lf 111058593857558) (lf 11074117765)) (node (lf 95119098552453) (lf 9150512888952648220702) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548449) (lf 9298276025712291807322) (lf 1548449) (lf 1548449)) (node (lf 14967070935) (lf 693629111150755848) (lf 14967070935) (lf 14967070935))) (node (node (lf 112711552835723) (lf 3252619) (lf 891802890870865956) (lf 112711552835723)) (node (lf 90671650296583557193433100) (lf 7379508371979579588652) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1663051) (lf 88520082276364) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 7305649320498383061004) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7674638256168252833928) (lf 7822320286348798918672) (lf 1044943972181000242) (lf 7674638256168252833928)) (node (lf 11879686289) (lf 8855364992568851546158) (lf 11879686289) (lf 11879686289)) (node (lf 131406606491851) (lf 1157515274522755098) (lf 131406606491851) (lf 131406606491851)) (node (lf 8523800631) (lf 909808493555531796) (lf 8523800631) (lf 8523800631))) (node (node (lf 102815008792731) (lf 9371720694350722990108) (lf 102815008792731) (lf 102815008792731)) (node (lf 32439015923739) (lf 9150566947541339553850) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973401685) (lf 141298653675562) (lf 5973401685) (lf 5973401685)) (node (lf 3383707) (lf 84665750994966) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40134926016521) (lf 3424585) (lf 8188248086) (lf 40134926016521)) (node (lf 100066833784966) (lf 7379481348182792060968) (lf 100066833784966) (lf 100066833784966)) (node (lf 112713432342661) (lf 1157502079175065608) (lf 112713432342661) (lf 112713432342661)) (node (lf 729169) (lf 747672312853348360) (lf 729169) (lf 729169))) (node (node (lf 7527046286980976582788) (lf 3473789) (lf 891803990382493734) (lf 7527046286980976582788)) (node (lf 130304812884109) (lf 9297996777246626889772) (lf 130304812884109) (lf 130304812884109)) (node (lf 42336231399437) (lf 1157536164438687758) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135039063399170220) (lf 882782500563746828) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 46732801187861) (lf 8043483061248158040088) (lf 1071986461069115442) (lf 46732801187861)) (node (lf 93091568025198314593222676) (lf 9371783757939645825076) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436465169) (lf 1071945232335880218) (lf 5436465169) (lf 5436465169)) (node (lf 69827377979451) (lf 693635714394570772) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 51131384569877) (lf 7822338307344378200092) (lf 51131384569877) (lf 51131384569877)) (node (lf 8389107765) (lf 9371873840927309676616) (lf 8389107765) (lf 8389107765)) (node (lf 14564368537) (lf 17247977522) (lf 14564368537) (lf 14564368537)) (node (lf 3375385) (lf 765703198936973334) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110512261177481) (lf 3473749) (lf 909811792090644506) (lf 110512261177481)) (node (lf 101716168335497) (lf 9297996775047603634216) (lf 101716168335497) (lf 101716168335497)) (node (lf 118211393151111) (lf 891801246032773128) (lf 118211393151111) (lf 118211393151111)) (node (lf 2105553) (lf 5682263784414951669772) (lf 2105553) (lf 2105553))) (node (node (lf 113810124972175) (lf 7822122127965194256400) (lf 8781695105466144456742) (lf 113810124972175)) (node (lf 131403519221931) (lf 9150539918246993887276) (lf 131403519221931) (lf 131403519221931)) (node (lf 130305886871693) (lf 1157533965818052628) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957436039342) (lf 882783596853772302) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 2080579607) (lf 7822230218754297856024) (lf 8707773038774536716358) (lf 2080579607)) (node (lf 104465954168998) (lf 9371846809433940754486) (lf 104465954168998) (lf 104465954168998)) (node (lf 16174948497) (lf 1157555957124677668) (lf 16174948497) (lf 16174948497)) (node (lf 140754468831452) (lf 765693308701065236) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 34636696870935) (lf 6420241643651337650206) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341791) (lf 8855419052257054507084) (lf 4228341791) (lf 4228341791)) (node (lf 14698504347) (lf 141300532691014) (lf 14698504347) (lf 14698504347)) (node (lf 3490079) (lf 1062942977795899414) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13624369291) (lf 3539297) (lf 1044919783864991770) (lf 13624369291)) (node (lf 163830319906859) (lf 9150566937645734903848) (lf 163830319906859) (lf 163830319906859)) (node (lf 99135754527527676485861384) (lf 725164211797442572) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8121032777) (lf 1044912086343401484) (lf 8121032777) (lf 8121032777))) (node (node (lf 26939175854093) (lf 6715398548333900709904) (lf 882798993640816682) (lf 26939175854093)) (node (lf 8781505959233624260750) (lf 9371765740242601426990) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232104534087) (lf 107762944606230) (lf 52232104534087) (lf 52232104534087)) (node (lf 9445818464107209818288) (lf 78073110609934) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 828750302635262088) (lf 9298275989428408090648) (lf 1071967769908330570) (lf 828750302635262088)) (node (lf 12416639157) (lf 9372062982216054931510) (lf 12416639157) (lf 12416639157)) (node (lf 14832803989) (lf 141298385190950) (lf 14832803989) (lf 14832803989)) (node (lf 1056893) (lf 891794097865015316) (lf 1056893) (lf 1056893))) (node (node (lf 8191210140627843104910) (lf 7527091324072197799966) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325151) (lf 9372062995410194464846) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 141303082811500) (lf 16980353237) (lf 16980353237)) (node (lf 3326251) (lf 1062957271447273494) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 13221798021) (lf 3506497) (lf 127551134302230) (lf 13221798021)) (node (lf 98967322140804) (lf 8855419026968287068190) (lf 98967322140804) (lf 98967322140804)) (node (lf 2105529) (lf 9372063014101892137072) (lf 2105529) (lf 2105529)) (node (lf 14967038159) (lf 891787497707847688) (lf 14967038159) (lf 14967038159))) (node (node (lf 95118293082253) (lf 3449251) (lf 90167872733220) (lf 95118293082253)) (node (lf 97318390292621) (lf 7896017206044386557996) (lf 97318390292621) (lf 97318390292621)) (node (lf 181425459019851) (lf 141296773808142) (lf 181425459019851) (lf 181425459019851)) (node (lf 1639378441600868428) (lf 7305658327697637818380) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 221207) (lf 9298077826646756917264) (lf 108859570569266) (lf 221207)) (node (lf 16174686353) (lf 8855401021365870575662) (lf 16174686353) (lf 16174686353)) (node (lf 131405532684431) (lf 88521021210650) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528440393833) (lf 81371645263892) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 120409073885339) (lf 7379508363183486566428) (lf 120409073885339) (lf 120409073885339)) (node (lf 94905178124558541550665754) (lf 9298239979323086733370) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385289) (lf 108860308766770) (lf 5973385289) (lf 5973385289)) (node (lf 3195149) (lf 1044919782924828694) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1188989886728962057) (lf 3162443) (lf 7305658335394219212826) (lf 1188989886728962057)) (node (lf 57727112241189) (lf 9150368779262130241576) (lf 57727112241189) (lf 57727112241189)) (node (lf 954875284611965060) (lf 1157506477221642248) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1827037) (lf 909801896485994504) (lf 1827037) (lf 1827037))) (node (node (lf 43433863553039) (lf 3383707) (lf 1071947978161668134) (lf 43433863553039)) (node (lf 8707709976289488486540) (lf 8855337969871575646252) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551661581) (lf 1157555955648282638) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826572574799) (lf 8781541968785162420236) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 99516071190661) (lf 8043492068447412797464) (lf 130850071887922) (lf 99516071190661)) (node (lf 103366442524836) (lf 9371864822732938641460) (lf 103366442524836) (lf 103366442524836)) (node (lf 7583965257) (lf 141297579900954) (lf 7583965257) (lf 7583965257)) (node (lf 1702429936633724986) (lf 8560027921910960783380) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 85837127663781805736230924) (lf 9150566931048665137180) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107381) (lf 8855419050058031251528) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 1157555959272161348) (lf 1794139) (lf 1794139)) (node (lf 3490073) (lf 909818389160312854) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7379454313395251101828) (lf 3424599) (lf 84670180376602) (lf 7379454313395251101828)) (node (lf 128105521160357) (lf 8043681228427855724584) (lf 128105521160357) (lf 128105521160357)) (node (lf 117661570228358) (lf 1157552656710696968) (lf 117661570228358) (lf 117661570228358)) (node (lf 974953) (lf 7231790286609372577804) (lf 974953) (lf 974953))) (node (node (lf 96217938911367) (lf 8043492064049366286352) (lf 1071947978699030566) (lf 96217938911367)) (node (lf 96218744414351) (lf 9150666019036560490540) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960629957) (lf 141297177231380) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856946281) (lf 78073110380558) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47832447000599) (lf 8855256894083166552088) (lf 909835984567877702) (lf 47832447000599)) (node (lf 104465954168998) (lf 8855364996966898057270) (lf 104465954168998) (lf 104465954168998)) (node (lf 1794263) (lf 141298251022372) (lf 1794263) (lf 1794263)) (node (lf 2089087) (lf 1044916484390141972) (lf 2089087) (lf 2089087))) (node (node (lf 52231030431771) (lf 7600833264370896437278) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228243487) (lf 9150666036628746534988) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 1071967772794011722) (lf 8389369947) (lf 8389369947)) (node (lf 3227941) (lf 107756703334422) (lf 3227941) (lf 3227941)))) (node (node (node (lf 42333143965709) (lf 3342701) (lf 1062934182374506522) (lf 42333143965709)) (node (lf 96218878664843) (lf 9372026945722454507560) (lf 96218878664843) (lf 96218878664843)) (node (lf 110514274869385) (lf 1157516373094875148) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129453998121) (lf 76973732970508) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 82208726765350394861289480) (lf 7822230214356251344912) (lf 891806192627138602) (lf 82208726765350394861289480)) (node (lf 7583703087) (lf 9150422825756193669166) (lf 7583703087) (lf 7583703087)) (node (lf 52232104534031) (lf 141300800765974) (lf 52232104534031) (lf 52232104534031)) (node (lf 68727597867061) (lf 891790799464349710) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1269787) (lf 6641539521041959993372) (lf 127551268618344) (lf 1269787)) (node (lf 12416622761) (lf 8855337977568157040698) (lf 12416622761) (lf 12416622761)) (node (lf 990910679573102740) (lf 141298653085738) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2105597) (lf 1044916485195890708) (lf 2105597) (lf 2105597))) (node (node (lf 270365) (lf 9150404802561591132190) (lf 270365) (lf 270365)) (node (lf 499745) (lf 9150666041026793046100) (lf 499745) (lf 499745)) (node (lf 9298154428528259072156) (lf 141303217045614) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3359023) (lf 107760327360534) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 1138823) (lf 3424565) (lf 108859436351510) (lf 1138823)) (node (lf 1319065) (lf 7600959365160463040542) (lf 1319065) (lf 1319065)) (node (lf 1564861) (lf 9372026971011221946454) (lf 1564861) (lf 1564861)) (node (lf 6376087583) (lf 630578716099051528) (lf 6376087583) (lf 6376087583))) (node (node (lf 1207006484530069517) (lf 3457393) (lf 84670583586842) (lf 1207006484530069517)) (node (lf 102266125508746) (lf 7527055302971760164908) (lf 102266125508746) (lf 102266125508746)) (node (lf 128107668906181) (lf 1157532865769537548) (lf 128107668906181) (lf 128107668906181)) (node (lf 136355549880520) (lf 8559982881516640485388) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 79724190736521) (lf 9150404794865009737744) (lf 909834881834975282) (lf 79724190736521)) (node (lf 7583703081) (lf 9150485876150976970798) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300615) (lf 130852689133590) (lf 114912858300615) (lf 114912858300615)) (node (lf 1675407238955171892) (lf 693635708220522516) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 6107144219) (lf 7822131141761518780444) (lf 6107144219) (lf 6107144219)) (node (lf 16711622809) (lf 9298077849736501100602) (lf 16711622809) (lf 16711622809)) (node (lf 65426780905495) (lf 1157552658992398378) (lf 65426780905495) (lf 65426780905495)) (node (lf 3318163) (lf 1062930884108058644) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 129750291808278) (lf 11208351879)) (node (lf 100617059377319) (lf 9372026940224896368670) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 141296773898254) (lf 1613893) (lf 1613893)) (node (lf 17114587295) (lf 74774978150408) (lf 17114587295) (lf 17114587295))) (node (node (lf 112711552835717) (lf 3219847) (lf 8781541981979301953572) (lf 112711552835717)) (node (lf 130304812884139) (lf 9371756731943835041836) (lf 130304812884139) (lf 130304812884139)) (node (lf 981897982156300426) (lf 1157516373229092878) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 139104396091565) (lf 891789696731332620) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5704458261) (lf 9372026932528314974224) (lf 111058459639858) (lf 5704458261)) (node (lf 29140480991253) (lf 9372026949020989390894) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092566125297806) (lf 1157533966220705818) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 113643749955257345633878072) (lf 7231817312605183361044) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 981886983952629915) (lf 7896026204447548293148) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 104466222637210) (lf 7600977402648716738632) (lf 104466222637210) (lf 104466222637210)) (node (lf 8120901657) (lf 141303082745906) (lf 8120901657) (lf 8120901657)) (node (lf 3162383) (lf 84670582833174) (lf 3162383) (lf 3162383)))) (node (node (node (lf 110511187370119) (lf 3342667) (lf 8707628899397204787226) (lf 110511187370119)) (node (lf 89464347826477860678582280) (lf 8855256902879259574312) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 47834058006599) (lf 738678858701897736) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810649) (lf 74774709944328) (lf 1810649) (lf 1810649))) (node (node (lf 87420906365067) (lf 5829855753602429288464) (lf 8707745999584586399782) (lf 87420906365067)) (node (lf 25841409253391) (lf 9150503889449974857772) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323595) (lf 141297176461332) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826438094895) (lf 666610811652964366) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117110136283269) (lf 7895963151853741735960) (lf 891820486278299716) (lf 117110136283269)) (node (lf 1499191) (lf 9372080995515052818484) (lf 1499191) (lf 1499191)) (node (lf 16174948559) (lf 141298250432548) (lf 16174948559) (lf 16174948559)) (node (lf 68727732019261) (lf 747678909923115028) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 121506572181645) (lf 9372062967922403770396) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058205) (lf 9298276015816687157320) (lf 12685058205) (lf 12685058205)) (node (lf 12765696389844770185242) (lf 1157536168196784198) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3473693) (lf 91267384262678) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10403029131) (lf 3318163) (lf 882790197547794458) (lf 10403029131)) (node (lf 8560081976655523119240) (lf 9150503887250951602216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 40136939708425) (lf 141296371974152) (lf 40136939708425) (lf 40136939708425)) (node (lf 909351) (lf 666609718852222988) (lf 909351) (lf 909351))) (node (node (lf 7600770206283894702214) (lf 7379472327789397770256) (lf 1044928579018047530) (lf 7600770206283894702214)) (node (lf 131404458746023) (lf 6863008546213539004462) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707800064226900869260) (lf 141298250317846) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 111225898279994892218925104) (lf 747675606824828942) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1253401) (lf 9371846792941266337816) (lf 1062958371630317638) (lf 1253401)) (node (lf 3825639465) (lf 8855401025763917086774) (lf 3825639465) (lf 3825639465)) (node (lf 64327135043605) (lf 1157532867514368038) (lf 64327135043605) (lf 64327135043605)) (node (lf 115457138711704186097745982) (lf 8781532965983954173972) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 86441664369572614550798350) (lf 8043564129339985739806) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819325087) (lf 9372081008709192351820) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 1157554862176436328) (lf 6241755165) (lf 6241755165)) (node (lf 3506473) (lf 130849266090006) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 11074084997) (lf 3359035) (lf 1062960569982205974) (lf 11074084997)) (node (lf 160532187643941) (lf 8043699237328807100446) (lf 160532187643941) (lf 160532187643941)) (node (lf 2105535) (lf 9150666044325327929434) (lf 2105535) (lf 2105535)) (node (lf 8523604047) (lf 666607514997129224) (lf 8523604047) (lf 8523604047))) (node (node (lf 112709673787531) (lf 3178869) (lf 747687706016137252) (lf 112709673787531)) (node (lf 59926403964965) (lf 9371729710346070769708) (lf 59926403964965) (lf 59926403964965)) (node (lf 7969930299079227113608) (lf 1157555955514064908) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1117024664621220008) (lf 693631316616495116) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 7674566190327676371080) (lf 9297996761853464100880) (lf 107760058925106) (lf 7674566190327676371080)) (node (lf 11879702673) (lf 8043699246124900122670) (lf 11879702673) (lf 11879702673)) (node (lf 122609439695047) (lf 17247944726) (lf 122609439695047) (lf 122609439695047)) (node (lf 8121147447) (lf 81367216078868) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738740763) (lf 6641584557038233780252) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576050203) (lf 9298086856935755857978) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967038151) (lf 141298653626410) (lf 14967038151) (lf 14967038151)) (node (lf 3482023) (lf 738675003700232214) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 3211591) (lf 130850071887894) (lf 1122313)) (node (lf 819750800968704134) (lf 6641602578033813061672) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 178126521434181) (lf 141303082745889) (lf 178126521434181) (lf 178126521434181)) (node (lf 761945) (lf 738665113464373256) (lf 761945) (lf 761945))) (node (node (lf 7527046280383705464964) (lf 3391869) (lf 7305676356389798494246) (lf 7527046280383705464964)) (node (lf 103915460010125) (lf 8043618180232095678508) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 1157532865903755278) (lf 1679437) (lf 1679437)) (node (lf 138554573168812) (lf 1071933684510507020) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 29139004497941) (lf 6715317487938654404632) (lf 1071984262045827122) (lf 29139004497941)) (node (lf 64325524299813) (lf 9297978767246163886132) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436465229) (lf 1044923634571608090) (lf 5436465229) (lf 5436465229)) (node (lf 1153058409375531192) (lf 8707556838504631844884) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 15944730714125) (lf 9297996768450533867548) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548349) (lf 9371864833728054919240) (lf 1548349) (lf 1548349)) (node (lf 14564384921) (lf 17247928370) (lf 14564384921) (lf 14564384921)) (node (lf 3457297) (lf 1044925280483049494) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110512261111941) (lf 3539277) (lf 765696607235948570) (lf 110512261111941)) (node (lf 92919941079177) (lf 8043618178033072422952) (lf 92919941079177) (lf 92919941079177)) (node (lf 118211393167559) (lf 141296371384328) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777873) (lf 1071931486024613896) (lf 1777873) (lf 1777873))) (node (node (lf 96216999387271) (lf 6641530507245635469328) (lf 8781541983078813581350) (lf 96216999387271)) (node (lf 61026049777679) (lf 8855364991469339918380) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 88520618557460) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773255855) (lf 747675606019391502) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 954862087250813060) (lf 7600842268271616311320) (lf 1071964471239229508) (lf 954862087250813060)) (node (lf 65424633258007) (lf 9371783759039157452854) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027432081) (lf 1157536165915082788) (lf 14027432081) (lf 14027432081)) (node (lf 114852675792889672121417788) (lf 8560054943508725055508) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117414157133615890572) (lf 7379454321087469649950) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16980091037) (lf 9298086866831360507980) (lf 16980091037) (lf 16980091037)) (node (lf 14967070923) (lf 1071965573770756166) (lf 14967070923) (lf 14967070923)) (node (lf 3408159) (lf 891806189405683734) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11476787339) (lf 3473761) (lf 891797396802551834) (lf 11476787339)) (node (lf 1400875) (lf 9150512894450206359592) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 1157506477490077708) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 882782497342144524) (lf 1908841) (lf 1908841))) (node (node (lf 7600842271574514024582) (lf 8855211853688846254096) (lf 93466407616554) (lf 7600842271574514024582)) (node (lf 8781442908838841073806) (lf 8043600166933097791534) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1695823) (lf 141298653020182) (lf 1695823) (lf 1695823)) (node (lf 132507192074449) (lf 891790796242960398) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84628054252200188107194376) (lf 9371864807339775852568) (lf 8781695125257353756746) (lf 84628054252200188107194376)) (node (lf 8120639529) (lf 9371927874227233570870) (lf 8120639529) (lf 8120639529)) (node (lf 14564368581) (lf 1157554857747251238) (lf 14564368581) (lf 14564368581)) (node (lf 1153061708313116862) (lf 8560181044298291658772) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 855771900802187406) (lf 7896017198347805163550) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 17114325175) (lf 9298239990318203011150) (lf 17114325175) (lf 17114325175)) (node (lf 16980353243) (lf 141302814392424) (lf 16980353243) (lf 16980353243)) (node (lf 3244331) (lf 891820483057057814) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 13221601413) (lf 3408193) (lf 111058862293014) (lf 13221601413)) (node (lf 99517145063557) (lf 9371873817837565493278) (lf 99517145063557) (lf 99517145063557)) (node (lf 2105533) (lf 9372063002007264231514) (lf 2105533) (lf 2105533)) (node (lf 14967070927) (lf 747672307484508168) (lf 14967070927) (lf 14967070927))) (node (node (lf 86321394720901) (lf 3375481) (lf 1044925280483164196) (lf 86321394720901)) (node (lf 90673421238059478307651596) (lf 7527082324569524437036) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 50033081294923) (lf 141296640409612) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930605) (lf 8560027917512914272268) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 188437) (lf 9150485859658302554128) (lf 1062958370958917682) (lf 188437)) (node (lf 16174686381) (lf 9150512897748741242926) (lf 16174686381) (lf 16174686381)) (node (lf 131405532717199) (lf 747686059164614682) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826975031351) (lf 1044916484389912596) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 120407194837147) (lf 7379481341585722294300) (lf 120407194837147) (lf 120407194837147)) (node (lf 67623924949035) (lf 9298140900131284402234) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973401673) (lf 107762944606258) (lf 5973401673) (lf 5973401673)) (node (lf 3211529) (lf 882790193923571734) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40134926082057) (lf 3457353) (lf 738675004639838234) (lf 40134926082057)) (node (lf 100067236438150) (lf 7600842277067709333544) (lf 100067236438150) (lf 100067236438150)) (node (lf 117111478853765) (lf 725157614459142152) (lf 117111478853765) (lf 117111478853765)) (node (lf 1056857) (lf 765686706799460360) (lf 1056857) (lf 1056857))) (node (node (lf 1171471) (lf 3506557) (lf 909818389160411174) (lf 1171471)) (node (lf 6936768500368374268044) (lf 9371783753541599313964) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551710733) (lf 1044923633766301710) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 882782500966400012) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657349) (lf 6198817661073102192664) (lf 129750157590578) (lf 86321931657349)) (node (lf 101716973625493) (lf 9371846808334429126708) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436448841) (lf 88521021751322) (lf 5436448841) (lf 5436448841)) (node (lf 68727731871803) (lf 693635714663006228) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 85835946946058649289785356) (lf 8043699236229295472668) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094009373) (lf 9371900862525073948744) (lf 4094009373) (lf 4094009373)) (node (lf 16711885001) (lf 1157533969039278148) (lf 16711885001) (lf 16711885001)) (node (lf 3408153) (lf 91262820859926) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110512261243017) (lf 3490133) (lf 1044919782925025306) (lf 110512261243017)) (node (lf 128105521160359) (lf 9371783751342576058408) (lf 128105521160359) (lf 128105521160359)) (node (lf 117661570236615) (lf 1157533965012746248) (lf 117661570236615) (lf 117661570236615)) (node (lf 1712289) (lf 6051198665889813790732) (lf 1712289) (lf 1712289))) (node (node (lf 113811198713999) (lf 7895909104260166680592) (lf 1044926380934758438) (lf 113811198713999)) (node (lf 97318524477583) (lf 9298113870836938735660) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323589) (lf 1157552657516003348) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144046262788145326) (lf 891790796242731022) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 3691192343) (lf 7896017195049270280216) (lf 8781560015069509140550) (lf 3691192343)) (node (lf 104465954168998) (lf 9298077847537477845046) (lf 104465954168998) (lf 104465954168998)) (node (lf 14698602709) (lf 141298250973220) (lf 14698602709) (lf 14698602709)) (node (lf 140754468831420) (lf 882786895388885012) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 52228882915351) (lf 6641602572536254922782) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341883) (lf 9150566957436944203852) (lf 8523341883) (lf 8523341883)) (node (lf 999920078253801626) (lf 141300532723782) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522847) (lf 1071950177184858134) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13624500363) (lf 3178861) (lf 1044919784133427226) (lf 13624500363)) (node (lf 163831125213227) (lf 9298140890235679752232) (lf 163831125213227) (lf 163831125213227)) (node (lf 114912455614661) (lf 1157509776025010188) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047028777) (lf 1062926485121318924) (lf 7047028777) (lf 7047028777))) (node (node (lf 44531361898509) (lf 7379481334988652527632) (lf 7453376411968333201450) (lf 44531361898509)) (node (lf 3288719405) (lf 7600896323561772761134) (lf 3288719405) (lf 3288719405)) (node (lf 61028197556295) (lf 108862456250390) (lf 61028197556295) (lf 61028197556295)) (node (lf 9445818464106941382832) (lf 78073244827662) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 972878685320454292) (lf 9372062965723380514840) (lf 111058594201674) (lf 972878685320454292)) (node (lf 12416639145) (lf 9372080996614564446262) (lf 12416639145) (lf 12416639145)) (node (lf 14295802005) (lf 91270270599206) (lf 14295802005) (lf 14295802005)) (node (lf 1056889) (lf 891794097999233044) (lf 1056889) (lf 1056889))) (node (node (lf 999903581619609742) (lf 7896026205547059920926) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 516153) (lf 9372081009808703979598) (lf 516153) (lf 516153)) (node (lf 14832803997) (lf 141303082827884) (lf 14832803997) (lf 14832803997)) (node (lf 3391789) (lf 1071964470836232214) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 7231862348606289805445) (lf 3522881) (lf 127551268519958) (lf 7231862348606289805445)) (node (lf 98967590576260) (lf 9150566932148176764958) (lf 98967590576260) (lf 98967590576260)) (node (lf 1450145) (lf 9372081028500401651824) (lf 1450145) (lf 1450145)) (node (lf 17114587351) (lf 1044909887320145928) (lf 17114587351) (lf 17114587351))) (node (node (lf 112710479126669) (lf 3473785) (lf 8560172045895129923620) (lf 112710479126669)) (node (lf 130304007577771) (lf 8043591158634331406380) (lf 130304007577771) (lf 130304007577771)) (node (lf 120410416455883) (lf 725164211931660302) (lf 120410416455883) (lf 120410416455883)) (node (lf 1639378441600868396) (lf 747674511876603916) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 417815) (lf 9371864802941729341456) (lf 108859839004722) (lf 417815)) (node (lf 3691421747) (lf 9150548926545760272430) (lf 3691421747) (lf 3691421747)) (node (lf 131406606491791) (lf 141297579343898) (lf 131406606491791) (lf 131406606491791)) (node (lf 66528306077785) (lf 81371779481620) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 120407194820747) (lf 7822230220953321111580) (lf 120407194820747) (lf 120407194820747)) (node (lf 103916399583387) (lf 9372026955618059157562) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120901717) (lf 141300532297778) (lf 8120901717) (lf 8120901717)) (node (lf 3244301) (lf 1062934181702746134) (lf 3244301) (lf 3244301)))) (node (node (node (lf 84122371432583) (lf 3195211) (lf 747682208457998362) (lf 84122371432583)) (node (lf 57727112241161) (lf 9371729708147047514152) (lf 57727112241161) (lf 57727112241161)) (node (lf 112163609419908) (lf 88519813021704) (lf 112163609419908) (lf 112163609419908)) (node (lf 1827033) (lf 1044909887320375304) (lf 1827033) (lf 1827033))) (node (node (lf 43433863667727) (lf 3408255) (lf 91267250143270) (lf 43433863667727)) (node (lf 8707709974640019669132) (lf 9150485875051465343020) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344237589254090412032012) (lf 141296774578190) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826572574767) (lf 891789699952721932) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117108257235077) (lf 6346436649659320827928) (lf 7919796274) (lf 117108257235077)) (node (lf 103366442524820) (lf 9298113875234985246772) (lf 103366442524820) (lf 103366442524820)) (node (lf 5436416017) (lf 88521021800474) (lf 5436416017) (lf 5436416017)) (node (lf 2072701) (lf 8707601874500905631764) (lf 2072701) (lf 2072701))) (node (node (lf 86322065875085) (lf 9298140883638609985564) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107373) (lf 9150566955237920948296) (lf 12685107373) (lf 12685107373)) (node (lf 67626206978123) (lf 141300398456900) (lf 67626206978123) (lf 67626206978123)) (node (lf 3522841) (lf 1044926379994693654) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7379454317793297612932) (lf 3359067) (lf 84670314594330) (lf 7379454317793297612932)) (node (lf 128104447385737) (lf 8855337967672552390696) (lf 128104447385737) (lf 128104447385737)) (node (lf 1646665) (lf 1157554855733985288) (lf 1646665) (lf 1646665)) (node (lf 860231) (lf 7453151215494289850380) (lf 860231) (lf 860231))) (node (node (lf 113810124955783) (lf 6346436645261274316816) (lf 1071947978967466022) (lf 113810124955783)) (node (lf 131403384971431) (lf 9372026947921477763116) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 141297177247764) (lf 130305886822541) (lf 130305886822541)) (node (lf 111225898279995991999184976) (lf 78073244598286) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 3691241495) (lf 9371765728147973521432) (lf 8781695123058330501190) (lf 3691241495)) (node (lf 12752183462) (lf 9150512902146787754038) (lf 12752183462) (lf 12752183462)) (node (lf 14631485652) (lf 765703206922960934) (lf 14631485652) (lf 14631485652)) (node (lf 69827243729007) (lf 1062930883168059412) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 34636696838159) (lf 8043555122140730982430) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341871) (lf 9298239989218691383372) (lf 8523341871) (lf 8523341871)) (node (lf 6241869853) (lf 1157555959674814538) (lf 6241869853) (lf 6241869853)) (node (lf 3309861) (lf 108856349179926) (lf 3309861) (lf 3309861)))) (node (node (node (lf 42334217707533) (lf 3285391) (lf 1071941381495046170) (lf 42334217707533)) (node (lf 102815948431499) (lf 9298275998224501112872) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107132035271) (lf 1157518572118163468) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500509225) (lf 76974001405964) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 82209907356971112272592904) (lf 9371756716550672252944) (lf 891806192895574058) (lf 82209907356971112272592904)) (node (lf 3288703017) (lf 9297996778346138517550) (lf 3288703017) (lf 3288703017)) (node (lf 61028197556239) (lf 127554154201110) (lf 61028197556239) (lf 61028197556239)) (node (lf 66528305913909) (lf 909805197973864462) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 2080612379) (lf 6715326497336932417564) (lf 1071986461606002796) (lf 2080612379)) (node (lf 12416622745) (lf 9298059835337991585850) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 1157532867782803498) (lf 1761367) (lf 1761367)) (node (lf 2105593) (lf 1044916485330108436) (lf 2105593) (lf 2105593))) (node (node (lf 270361) (lf 9371765731446508404766) (lf 270361) (lf 270361)) (node (lf 466993) (lf 9372026969911710318676) (lf 466993) (lf 466993)) (node (lf 1826911) (lf 141303217078382) (lf 1826911) (lf 1826911)) (node (lf 3162419) (lf 909835981346619414) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 9262121092) (lf 3359031) (lf 108859570569238) (lf 9262121092)) (node (lf 1319057) (lf 8043681222930297585694) (lf 1319057) (lf 1319057)) (node (lf 1564857) (lf 9298276023513268551766) (lf 1564857) (lf 1564857)) (node (lf 6376054863) (lf 630578717978099720) (lf 6376054863) (lf 6376054863))) (node (node (lf 1207006484530167821) (lf 3482023) (lf 747687701452734500) (lf 1207006484530167821)) (node (lf 102266259726474) (lf 7600842279266732589100) (lf 102266259726474) (lf 102266259726474)) (node (lf 128106595131529) (lf 1157533965281181708) (lf 128106595131529) (lf 128106595131529)) (node (lf 136355549880488) (lf 8707556834106585333772) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 114908697059469) (lf 9371765723749927010320) (lf 1044942872669356082) (lf 114908697059469)) (node (lf 7583703057) (lf 9371846805035894243374) (lf 7583703057) (lf 7583703057)) (node (lf 131405666967755) (lf 141303216979990) (lf 131405666967755) (lf 131405666967755)) (node (lf 8523817079) (lf 738671705165316116) (lf 8523817079) (lf 8523817079))) (node (node (lf 50031738724379) (lf 7895918118056491204636) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 9371864826031473524794) (lf 1531963) (lf 1531963)) (node (lf 12617996333166656798742) (lf 1157554858015686698) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3350935) (lf 1071938083094380564) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 129750560243734) (lf 13355835527)) (node (lf 96218610196615) (lf 9372062969021915398174) (lf 96218610196615) (lf 96218610196615)) (node (lf 46734412161093) (lf 10805583894) (lf 46734412161093) (lf 46734412161093)) (node (lf 778333) (lf 6125057697579801018376) (lf 778333) (lf 778333))) (node (node (lf 112711552966797) (lf 3277179) (lf 891802894092255268) (lf 112711552966797)) (node (lf 130303739125901) (lf 9371765739143089799212) (lf 130303739125901) (lf 130303739125901)) (node (lf 113263389532298) (lf 1157518572252381198) (lf 113263389532298) (lf 113263389532298)) (node (lf 132507057627309) (lf 909804095509250060) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3557007381) (lf 9372062961325334003728) (lf 111058593857586) (lf 3557007381)) (node (lf 64324987412517) (lf 9372062977818008420398) (lf 64324987412517) (lf 64324987412517)) (node (lf 8781650092566125265038) (lf 909815645750247450) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140754200363224) (lf 7305604288900155785236) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 981886983818403978) (lf 9371765730346996776988) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 855787295844155546) (lf 8855355999663247949896) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14564384981) (lf 130852689133618) (lf 14564384981) (lf 14564384981)) (node (lf 3211535) (lf 747687700647411734) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110512261111943) (lf 3391821) (lf 8781415875692177211418) (lf 110512261111943)) (node (lf 89464347826477860678565896) (lf 9150404808059149271080) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5302198343) (lf 1157515273314795528) (lf 5302198343) (lf 5302198343)) (node (lf 1810641) (lf 74774978379784) (lf 1810641) (lf 1810641))) (node (node (lf 96216999387275) (lf 7379382255796850196496) (lf 882796794349125670) (lf 96216999387275)) (node (lf 61026049810471) (lf 9298077842039919706156) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724082829) (lf 725164212334313492) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203907735759) (lf 666610813532012558) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 810733705035423876) (lf 6641602569237720039448) (lf 909834884653596740) (lf 810733705035423876)) (node (lf 34638307680295) (lf 8043618185729653817398) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027448465) (lf 1157532867380150308) (lf 14027448465) (lf 14027448465)) (node (lf 68727329366077) (lf 765693303869227028) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8117288054694580748428) (lf 9372080982320913285148) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16980091061) (lf 9372062992111659581512) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357895706) (lf 1044943976006484038) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3490077) (lf 91267652698134) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11476770955) (lf 3375457) (lf 8560181047596826542106) (lf 11476770955)) (node (lf 8560118005452542083208) (lf 9298077839840896450600) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259986953) (lf 1157503178955145228) (lf 57729259986953) (lf 57729259986953)) (node (lf 974919) (lf 693631310174011404) (lf 974919) (lf 974919))) (node (node (lf 7600842263877932630150) (lf 7527046280379342618640) (lf 1062942977795964970) (lf 7600842263877932630150)) (node (lf 131403384938639) (lf 7600878309163263246382) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 91270269943830) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192107241) (lf 7231889366900686536718) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13745439023113) (lf 7822338305145354944536) (lf 1071965570750857286) (lf 13745439023113)) (node (lf 3825639449) (lf 9150548930943806783542) (lf 3825639449) (lf 3825639449)) (node (lf 12544200349672429617172) (lf 1157533967026012198) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 115457138711701987074490430) (lf 882786898610257940) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 86441664369572614550765582) (lf 8855220868584682405918) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325179) (lf 9150548944137946316878) (lf 17114325179) (lf 17114325179)) (node (lf 8389369885) (lf 1157555961688080488) (lf 8389369885) (lf 8389369885)) (node (lf 3522857) (lf 7785037846) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 13221568645) (lf 3522875) (lf 1071967769371164694) (lf 13221568645)) (node (lf 160532187676709) (lf 9371864810638310735902) (lf 160532187676709) (lf 160532187676709)) (node (lf 1548473) (lf 9298239996915272777818) (lf 1548473) (lf 1548473)) (node (lf 6375989279) (lf 8559955857719852957704) (lf 6375989279) (lf 6375989279))) (node (node (lf 95118293049483) (lf 3277173) (lf 7305676355290286866468) (lf 95118293049483)) (node (lf 59926403964941) (lf 6715425585324827770924) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443769480) (lf 141296640360460) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1117024664621220008) (lf 6125057699778824273932) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 7674638256168252850316) (lf 9371783738148436525072) (lf 107760327360562) (lf 7674638256168252850316)) (node (lf 16174686383) (lf 9298077843139431333934) (lf 16174686383) (lf 16174686383)) (node (lf 131405532717255) (lf 10805526550) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528440148023) (lf 882786895388655636) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 6107389979) (lf 7379454319987958022172) (lf 6107389979) (lf 6107389979)) (node (lf 67624193450027) (lf 9371873833230728282170) (lf 67624193450027) (lf 67624193450027)) (node (lf 122060287959238) (lf 141298653642794) (lf 122060287959238) (lf 122060287959238)) (node (lf 3514795) (lf 747682203089190934) (lf 3514795) (lf 3514795)))) (node (node (node (lf 22541666230281) (lf 3342663) (lf 7919796246) (lf 22541666230281)) (node (lf 100067236446375) (lf 8855211866882985787432) (lf 100067236446375) (lf 100067236446375)) (node (lf 178126521466949) (lf 17247928353) (lf 178126521466949) (lf 178126521466949)) (node (lf 761937) (lf 747672308289945608) (lf 761937) (lf 761937))) (node (node (lf 7527046286980976582794) (lf 3416479) (lf 8781415882289246978086) (lf 7527046286980976582794)) (node (lf 130304812884133) (lf 8855274919476792344620) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162635) (lf 1157533965415399438) (lf 59928820162635) (lf 59928820162635)) (node (lf 131957301805228) (lf 76973598982156) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 46731190542357) (lf 7379400274593406222360) (lf 127551134302258) (lf 46731190542357)) (node (lf 64324987297813) (lf 9371765743541136310324) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436465225) (lf 1157552657918656538) (lf 5436465225) (lf 5436465225)) (node (lf 1153058409375531192) (lf 8781343814799604269076) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 51129237069845) (lf 9371783744745506291740) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094124061) (lf 8855365006862502707272) (lf 4094124061) (lf 4094124061)) (node (lf 14564368585) (lf 17247944754) (lf 14564368585) (lf 14564368585)) (node (lf 3490065) (lf 1071946878649925654) (lf 3490065) (lf 3490065)))) (node (node (node (lf 92919001391241) (lf 3391829) (lf 882790193923768346) (lf 92919001391241)) (node (lf 128104447402149) (lf 8855274917277769089064) (lf 128104447402149) (lf 128104447402149)) (node (lf 113812943986823) (lf 882794046778015752) (lf 113812943986823) (lf 113812943986823)) (node (lf 2105561) (lf 639588114377064460) (lf 2105561) (lf 2105561))) (node (node (lf 113809185431687) (lf 7379400270195359711248) (lf 891803993603883046) (lf 113809185431687)) (node (lf 91277957943850287122137102) (lf 9298086849239174463532) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306960629963) (lf 882794047583322132) (lf 130306960629963) (lf 130306960629963)) (node (lf 139654084813006) (lf 765690004797308942) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 954862087519248516) (lf 6715425574329711493144) (lf 1071964471373447236) (lf 954862087519248516)) (node (lf 65424633159703) (lf 8855337975369133785142) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948553) (lf 1157552658589745188) (lf 16174948553) (lf 16174948553)) (node (lf 114852675792886373586534460) (lf 8707628896098669903892) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1302559) (lf 7895963155152276619294) (lf 1302559) (lf 1302559)) (node (lf 4228341815) (lf 9371900864724097204300) (lf 4228341815) (lf 4228341815)) (node (lf 14967070875) (lf 1157555959406379078) (lf 14967070875) (lf 14967070875)) (node (lf 3440927) (lf 909820588183601174) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13624270987) (lf 3490145) (lf 8781695098869074690074) (lf 13624270987)) (node (lf 32438747504683) (lf 8855401018067335692328) (lf 32438747504683) (lf 32438747504683)) (node (lf 99135164195684672269221896) (lf 88520081457164) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8121098345) (lf 891789696731103244) (lf 8121098345) (lf 8121098345))) (node (node (lf 1187857) (lf 9150359758868735950864) (lf 93466676052010) (lf 1187857)) (node (lf 8781505959783715651726) (lf 9150404811357684154414) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535523139655) (lf 10804936726) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507192074417) (lf 1044913185855258638) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 101715094446217) (lf 9150666008041444212760) (lf 1044946172144058442) (lf 101715094446217)) (node (lf 8120639513) (lf 9150666024534118629430) (lf 8120639513) (lf 8120639513)) (node (lf 14564368533) (lf 1071947981584711718) (lf 14564368533) (lf 14564368533)) (node (lf 2105473) (lf 8707754996888236507156) (lf 2105473) (lf 2105473))) (node (node (lf 999887088878043278) (lf 8043591150937750011934) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 12819226783) (lf 9372026966613175435342) (lf 12819226783) (lf 12819226783)) (node (lf 14832853149) (lf 141302814425192) (lf 14832853149) (lf 14832853149)) (node (lf 3260715) (lf 909834881834975254) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 11074183301) (lf 3440961) (lf 1062977062656868374) (lf 11074183301)) (node (lf 98967590600869) (lf 8043735266125826129950) (lf 98967590600869) (lf 98967590600869)) (node (lf 1515697) (lf 9372081016405773746266) (lf 1515697) (lf 1515697)) (node (lf 17114587355) (lf 74770146312200) (lf 17114587355) (lf 17114587355))) (node (node (lf 95117487743109) (lf 3408249) (lf 1062939679261081636) (lf 95117487743109)) (node (lf 90673421238059478307602444) (lf 7600869300864496861228) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 181424653697099) (lf 1157506477624295438) (lf 181424653697099) (lf 181424653697099)) (node (lf 62129722466349) (lf 738667312487628812) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 221205) (lf 9371846788543219826704) (lf 1071965570347876402) (lf 221205)) (node (lf 11879653521) (lf 9298086850338686091310) (lf 11879653521) (lf 11879653521)) (node (lf 131406606491847) (lf 765700457674129434) (lf 131406606491847) (lf 131406606491847)) (node (lf 7986667575) (lf 1062930883167830036) (lf 7986667575) (lf 7986667575))) (node (node (lf 102814874558603) (lf 7822203199355556839452) (lf 102814874558603) (lf 102814874558603)) (node (lf 67623924949019) (lf 9371927876426256826426) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901719) (lf 141300398063666) (lf 8120901719) (lf 8120901719)) (node (lf 3326217) (lf 891797393312530454) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1188972293469110281) (lf 3490121) (lf 738675009069023258) (lf 1188972293469110281)) (node (lf 1384489) (lf 7895990182247599030312) (lf 1384489) (lf 1384489)) (node (lf 117111747289221) (lf 1157503178686709768) (lf 117111747289221) (lf 117111747289221)) (node (lf 663585) (lf 882780298319118344) (lf 663585) (lf 663585))) (node (node (lf 25840603766799) (lf 3539325) (lf 1044926379994791974) (lf 25840603766799)) (node (lf 8707709976289488486564) (lf 7896107278036934131756) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 1157552657113350158) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751535) (lf 8560181039900245147660) (lf 8523751535) (lf 8523751535))) (node (node (lf 99516339658901) (lf 6641539518842936737816) (lf 129750291808306) (lf 99516339658901)) (node (lf 103915996881045) (lf 7822338320538517733428) (lf 103915996881045) (lf 103915996881045)) (node (lf 7583965261) (lf 141297579884570) (lf 7583965261) (lf 7583965261)) (node (lf 69827243499579) (lf 6125057704176870785044) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 85837127663781805736280084) (lf 9371864809538799108124) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107757) (lf 8855401035659521736776) (lf 8389107757) (lf 8389107757)) (node (lf 14564270233) (lf 1157552660737228868) (lf 14564270233) (lf 14564270233)) (node (lf 3424537) (lf 882796790993436694) (lf 3424537) (lf 3424537)))) (node (node (node (lf 6198790635083801870468) (lf 3539285) (lf 1062934181702942746) (lf 6198790635083801870468)) (node (lf 128104447402121) (lf 7600959370658021179432) (lf 128104447402121) (lf 128104447402121)) (node (lf 113263121064070) (lf 909815644542287880) (lf 113263121064070) (lf 113263121064070)) (node (lf 9445732885817342951584) (lf 6272559594774731063308) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 113810124955787) (lf 9371648630159615164432) (lf 1062940779444273190) (lf 113810124955787)) (node (lf 131403519221927) (lf 8855419034664868462636) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724033677) (lf 1157554856539291668) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654017433774) (lf 1044913185855029262) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 30238650343447) (lf 9297969744653746339864) (lf 909835984165224518) (lf 30238650343447)) (node (lf 12752191671) (lf 9371864823832450269238) (lf 12752191671) (lf 12752191671)) (node (lf 1761493) (lf 141298250989604) (lf 1761493) (lf 1761493)) (node (lf 140754468700348) (lf 891794094777843732) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 34636696870927) (lf 6862963501421172195358) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228309039) (lf 9298140910026889052236) (lf 4228309039) (lf 4228309039)) (node (lf 1810525) (lf 1044946175029739594) (lf 1810525) (lf 1810525)) (node (lf 3178789) (lf 93466273333270) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1155085) (lf 3244397) (lf 8781713113267584204826) (lf 1155085)) (node (lf 163831125229611) (lf 9371927866530652176424) (lf 163831125229611) (lf 163831125229611)) (node (lf 119310502125765) (lf 738678858970333196) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642313) (lf 1071933684510277644) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 26939175837705) (lf 8855220860888101011472) (lf 8707755008982864412714) (lf 26939175837705)) (node (lf 3288719401) (lf 8043618181331607306286) (lf 3288719401) (lf 3288719401)) (node (lf 43435743043599) (lf 141300532297750) (lf 43435743043599) (lf 43435743043599)) (node (lf 9445818463007429755056) (lf 8560181040999756775438) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 972878685320454280) (lf 9372080980121890029592) (lf 111058862653514) (lf 972878685320454280)) (node (lf 12416639129) (lf 7527172404258653405242) (lf 12416639129) (lf 12416639129)) (node (lf 119311307415701) (lf 141298385207334) (lf 119311307415701) (lf 119311307415701)) (node (lf 1056881) (lf 891794098267668500) (lf 1056881) (lf 1056881))) (node (node (lf 1318945) (lf 8043600158137004769310) (lf 1318945) (lf 1318945)) (node (lf 516145) (lf 9371909876321398472788) (lf 516145) (lf 516145)) (node (lf 16980353229) (lf 141303082860652) (lf 16980353229) (lf 16980353229)) (node (lf 3457325) (lf 107759924707350) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 9597689991) (lf 3547567) (lf 127551536955414) (lf 9597689991)) (node (lf 1368103) (lf 9298140884738121613342) (lf 1368103) (lf 1368103)) (node (lf 2105521) (lf 9372081032898448162936) (lf 2105521) (lf 2105521)) (node (lf 14967038111) (lf 1062924286098063368) (lf 14967038111) (lf 14967038111))) (node (node (lf 112711552868493) (lf 3506553) (lf 7453376408669798318116) (lf 112711552868493)) (node (lf 103915460059301) (lf 8855247897879028072492) (lf 103915460059301) (lf 103915460059301)) (node (lf 113813212455051) (lf 1157509776159227918) (lf 113813212455051) (lf 113813212455051)) (node (lf 1639371844329504812) (lf 765688905822715916) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 417819) (lf 9150512881256066826256) (lf 1044946171204288562) (lf 417819)) (node (lf 3959873587) (lf 9371909855430677545006) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092566125297862) (lf 882794047985975322) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66528306077753) (lf 81372047917076) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 120409073901723) (lf 8043591149838238384156) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911211163) (lf 9298276008120105762874) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385241) (lf 111061479538738) (lf 5973385241) (lf 5973385241)) (node (lf 3260685) (lf 1071941381091704854) (lf 3260685) (lf 3260685)))) (node (node (node (lf 92918464454791) (lf 3244363) (lf 765696602404110362) (lf 92918464454791)) (node (lf 31338833158153) (lf 7822230227550390878248) (lf 31338833158153) (lf 31338833158153)) (node (lf 116561655931012) (lf 141296371154952) (lf 116561655931012) (lf 116561655931012)) (node (lf 1827025) (lf 1062924286098292744) (lf 1827025) (lf 1827025))) (node (node (lf 1215997190170869775) (lf 3506559) (lf 91267384360998) (lf 1215997190170869775)) (node (lf 8707709976289488437388) (lf 7600977387255553949740) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947084) (lf 141296774594574) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856700463) (lf 891789700221157388) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117110136316053) (lf 6641584554839210524696) (lf 8188248114) (lf 117110136316053)) (node (lf 101167217803412) (lf 9371900851529957670964) (lf 101167217803412) (lf 101167217803412)) (node (lf 7583965201) (lf 141297579933722) (lf 7583965201) (lf 7583965201)) (node (lf 68727732084845) (lf 738671710668357652) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121506572230805) (lf 9371927859933582409756) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685107357) (lf 9150666034429723279432) (lf 12685107357) (lf 12685107357)) (node (lf 67626341195851) (lf 141300398473284) (lf 67626341195851) (lf 67626341195851)) (node (lf 3375389) (lf 1062940778772611094) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7379454317793767399558) (lf 3391835) (lf 84670583029786) (lf 7379454317793767399558)) (node (lf 128105521160329) (lf 9150485872852442087464) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120453701) (lf 1157555955245629448) (lf 44535120453701) (lf 44535120453701)) (node (lf 860199) (lf 8559955859918876213260) (lf 860199) (lf 860199))) (node (node (lf 113811198697607) (lf 7379454313390888255504) (lf 882798990016790570) (lf 113811198697607)) (node (lf 131404458746027) (lf 9298276000423524368428) (lf 131404458746027) (lf 131404458746027)) (node (lf 130306960629901) (lf 141297177280532) (lf 130306960629901) (lf 130306960629901)) (node (lf 111225898279995991999184944) (lf 78073513033742) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 5838725143) (lf 8043618169236979400728) (lf 1044943972986585158) (lf 5838725143)) (node (lf 3825655849) (lf 9371873831031705026614) (lf 3825655849) (lf 3825655849)) (node (lf 1744981) (lf 1157518573862993958) (lf 1744981) (lf 1744981)) (node (lf 69827243728991) (lf 1071938082557018132) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 52228882882575) (lf 6715398556030482104350) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341855) (lf 9372026965513663807564) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 141300801110090) (lf 8389369941) (lf 8389369941)) (node (lf 3326245) (lf 111055640870934) (lf 3326245) (lf 3326245)))) (node (node (node (lf 42334217805837) (lf 3375473) (lf 1071941381629263898) (lf 42334217805837)) (node (lf 837765199746654346) (lf 9372062974519473537064) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 128107668906183) (lf 88520081686540) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803273) (lf 6272586616372495335436) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 82209907429036952849072140) (lf 6863008529720864587792) (lf 909820591136653354) (lf 82209907429036952849072140)) (node (lf 3288702993) (lf 9371783754641110941742) (lf 3288702993) (lf 3288702993)) (node (lf 61029271330887) (lf 141302814277654) (lf 61029271330887) (lf 61029271330887)) (node (lf 68727329169461) (lf 1044913186795225102) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 32437673631771) (lf 6862900449926877265948) (lf 130849803501678) (lf 32437673631771)) (node (lf 16711622837) (lf 9371846811632964010042) (lf 16711622837) (lf 16711622837)) (node (lf 65426915254295) (lf 1157533967294447658) (lf 65426915254295) (lf 65426915254295)) (node (lf 2105585) (lf 1044916485598543892) (lf 2105585) (lf 2105585))) (node (node (lf 270353) (lf 8043618172535514284062) (lf 270353) (lf 270353)) (node (lf 1056825) (lf 9372062998708729348180) (lf 1056825) (lf 1056825)) (node (lf 6376087639) (lf 17247944820) (lf 6376087639) (lf 6376087639)) (node (lf 3227955) (lf 1044943972181000214) (lf 3227955) (lf 3227955)))))))
set_option maxRecDepth 524288 in
private def p37594 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dd43be8b7316c61be43bf8b710cee2d4c33c8a49008e01540cc9211029a49d2947c7910f794a360e689a6a5171de43be8b730efe19bc5b85289808e4a1e0268006a50b337438d8cd4969b0e8c5a6528396be183c4fe52818bce06ea93fce011b1a0e546d6527d9b0e322c1458d50a4f31dfc3bd86aca4eb336c3bc84150c9210840e689a724de048c4ae526f8c9e108420d817483331de43248421083610540cc926f00e2001c93a8cdb039a49f44d352759ba21de4329864f001600646308dbd091a11945a9526f9a6e323c3bc8649082a10840e589a7035a336c69b87790c82108420f841b082a103468581f113fa074465e806d000e002c93c920f12b9066664787790ca61924210841f082a066469b81cb134e49bc003806d197a494c08789fd120e05fc03c80b7169a2a9c13c8af2a4df066469b8c8f0ef2192420a84210396269c0d68cdb0ca6107c001800b0032044c939890700f62d5c271851101ce0b6c93741998ef21924210841b082a066466d81cd134e49d4003927da4fa35541a18b2f064a36b293ec7790c9e108420d91b5001a2d8c0bc812f12b949d664787790ca6108420f841524ea01c4035810f24e608cc483824d00f20ad4553419982f61de43bf8b710ef62dd4617876f083e10540908199134e179c1dc81b70f8e1e3c45a874f0d221a5455382bf057649de00b8b6d80e2001a0ccc779037a323c93b8199026a49e44ae41998ef61de45ba8007032e06645a68b6d24f71cd47005279991e1de43298421083e106c20a800b002e318408992731aaa241c0178a4904c2490416d8d8d056a0a2c55352778046009c93952759ae61de420f840d00e201ac6c68cbd05d20b145795273997a1de43298421083e318408880f1120d49c620a840d074949be3bc864f0c92108420d841524de003400b91b5002605e466d81cd16c6257409789a6a4df35cc6d68779083e106c20a8d5506762cbc1928cdb001631841308239149149b603581a8a4d71dfc3bc86cea4d3019400352678ca6193c00a800909214996259828b01e2239a931c41f081a00a401382e8a4c301ac003525f865e083a92ec77f0ef61aaa92dc7790c42195a2f7c5ef0332072a397c6810e5d49662ee85ff2459495e188821104c149562018723245e205a922c549248948b691681baa47319043bc9238a4a7103432081f2832f065c003525180ca02b2642c2030bde3212927c8030665493610183bf07c2108a918c3e92461492e18482baa48b10c42464c858c2a195a502c5430c2a49145028657093a16bc22046f78efe153c37b4c81990232142115249886217c427152478efe1bda922c5e90bd61102921c49d0a4148f640a8402940b150c91e865693c3281405d80b913c1281650280b71601490611a8260a47f0844135523d88ee148291dc44f000d48e63688526a46f019405452358b2e48b2919c79110e548c61128352a45f1e2c44c522d8c721f044578868a45748140da5229915e1fd2913c2030bf2029c0e552258c72488e2b38869244322bc427486f8f1e21bc31c521f876e486290ec63d0a41486e227802aa433178c34c829709821fe4425c871109522e645d88b8a42f22bc401521584d200a42475213872e437a63bc3110786084463c8c770845484618883c304220ad26accd591ab6108a907c20523ee193c211520d83760ccc3e1889b1009482e108920987860cea0b9c20502e507b610081eca40f10c424852058f8e100c3c7881a9abb35746af8422a4070f841d052018052001a8ffc3350496086a8fec5b323ed47ee24b91a7a34e09d28fcc2050b6e05da8fbc20502ed22a643288a8a3e30ee48f8480d917620328fac49509791d9e3b8860d0ecd47ce3b88766a3e31dcc2f38403037620548f7c8af0f8147b63bb86e323d7100c442888710311a763b987770d3947768ee883aa3d322bc44051e788f211528f2c067054202a28f1c00508b547863f48875914621d28efc7e923bb1e0443a86a097db1dfc3bd877917ea1af45f64a51858e0b346534a4f883e105400d8015057d292e3298421083e027c08747ed8efe1df45288a4b0cee293a3c1c7830fd9473e03191b88fe71dfc3be91ce8f0f1e1c3f951db8fe610ac8ecc7871055475e24d91d5a34e09da3d3c8a50f4d474e6d7811f1a75474600b800696df1dfc3be867b0cfa2dba8e7c67b0cfa300a41fc893107d473632f8de6a3971e1c3ef51c98efe1dec8dd51c78efe1dec20f841500d2005426686ab056e02c28e2c20f23871f5c3f451bf8efe1dec8df4b5b8d8a1af45ad51c180fa322a8dfc2a30d5946f623c8684a377132c35551b9802a001a8dbc13119b546d63278649002e006c2bd51b3869234323ebc8a30fad46c64518798a35f00642ba814e900321f440051ad808204428d5c105003e018c07351a98e2a2c9a591c70f17e52a2e3bf877b16462a2a8ced19d0855469e3f891a590ca210a8d1c0632343009c003519f893210bc8cec83b1043228c4104b238efe1dec34b869916452a2e54586931511466e0319199803e001a8cbc063000d4656258842e905b229441647ed8fda09d28c9c8930fd9464614784b51581463e33486651bf5463634b8699181d462e68382c719d946263bf877905ba1b428c3cd85058e379a8c2c53b060a19ec3715183883e106c1128262a303194c327844d0915) (ReplayFast.packedGroup 6 0x160c5ab869309f200b40cc86410842107c20d8415081a009c22881f5241e340c5b589fd02b225722c1c4f9005a1dfc3be86530c9e160c94684310d0e1242946c7790efe2dc42c18a4909f200b43bd8b750c9e106c9468695154e4a6c483802f25654a363bd877916ea1df45b98b630df206646f945838b0606649468df2a55b335c0bc895d2557059c68152a78022001a946c4f9005a06643bc877d16e61dec5ba86530c9e1924210841f08361be437d8b63165e10c4922857b02861384275801100d2001c01380290222495c054458389f200b40cc87790efa2dcc3bf8b710ef62dd4329864f0c92106c34a92b5154e4a6c483858309c213ac248848d00d201dc05280a70cda269c93a86df0df62cbc9009256a4eb1de43be8b730b2e2dac22880068dbf1dec3bc8b750772179c3bf8b710a7e0c1c0ff877d16e61dbc21086dea3031dec3bc8b750772179c3bf8b710a7e0c1c0ff877d16e61dbc21086f90b3a1b7e392889711321e243c587c10f5621ac0dc80ff0c7205ec0ec80b524a627f22c1c7790efe2dc43bd8b750d2a2a9c95a84f9005a1df45b9876f0c9e1924210841b082a10942188b630df216742ef85830cda1c9444b8789109e15ac090817912ba04bc94645838ef61de45ba843116c61df45b986f908661dfc5b884f9005a1a5455381990ca6193c20f841b082a123c1348029046a37a436d8df905ba4ac415d44f983321de43be8b730efe2dc43bd8b75083e106c36f866d0cf2292427c8c5d04d61a545538211165e1bec63044f98ef21dfc5b8877d16e61b7c33c8a490cda06643bd8b750ede4aac9568055008e014c026895d120e07f42d2853f24ea2d5c2f18693254a01dc08187a90f561eb43d787890f161e343c788470f6e21b444484c1097e05ac31c86e1084a13e45af918116d6160c6fa52a58ef21dfc5b8877b16ea1a4c0cc86490842107c20a8c8b00f601f44d38aa703962db415d52758ef21dfc5b8877d16e61b7c33c8a4900a6241c02a895d009a011c95692ab0332194c3248421082a4a9427584e708624a9c93a8aa700f2269c95cc1cb256f01cc00352a78ef61de45ba877d16e62d8c37c8c8ea54b1de43bf8b710a7e1df45b985a503fa01dc08187a90f561eb43c4878b0f1a1f043db881910da05ac0f089a72547024400341e18ef61de45ba876f0c82108420685e7077218e40dc840303c205ec0f889fc8dbf06643bc877f16e21dec5ba86530c921b7c34a8693154e2d5c95a92a7254a13ac03b809f014e241c4d381ff060e179c1dc929f0f521e243e092a303754ad63bc877d16e6193c20d836f255a4ace8fb895ca563024c00352a78ef21df45b98b630ef62dd437c92a718c14abe1088686a54f1de43be8b7316c616743bd8b750df21dbc39288990f161eac3bf8b710dbe1a4c5ab8695154e0664329864925564a7c27584871bd14a7e03b809f120e07fc94f46df83321de43be8b730efe2dc43bd8b750ede31746f28481090e4aac36f88830f16226495692a716c61be42ce8724a54f1de43be8b73033231749568de50902121c3bf8b7125561b7c441878b0fc2372c95385a512ba0154524866b04894ab61b6836f149201544ae52a7833231746f28481090e1de43bf8b7125561b7c441878b11321edc616877d16e61dec5ba876f0c9e192439287230df64a9c2bd8b2f02d604fc4ae46df83321de43bf8b710ede194c32486410dca1b7c29b85310a7e1ad45ab8b5f120e13ac0828526a5570c141838a4900a6241a954c64f083647da953c1990ef2193c3208de50902372c2c7858516d54a960cc87790efe2dc43bd8b7508622d5c3498c5d090e3792951c64f0c924a86090857aa53f14fc081529d860e14fc372529987661d3a946c9a7014e0732945c3b90bce1c943a788970c6f22bc45641998efe1dec35586ad25161a443bc877d16e62dc45ba876f0c92108420a819914920db4182863702424a6494e8725112e22643c4878b115a220c372862f0a7e1d3c48383b9013e4a3294ec63702421de43be8b730c9e108420d85a502ea257294cc63702421dec3bc877d16e62dd420d84150df60cf459746378ef21df45b9819914920db43bf877b0d561ab49458b750ede193c210841b24422d8c94c929d253e1c9437d8b2f0c6e4a8494d8907005e257409f8178a537194c210841f25354a863bf877d0d0e316a31bc7790efe2dc4182877d16e60db494586910ede00b412387e10fc61e2c3c688830f721b9431b853b0a7e05b45a9890700a2257294fc76f0ef61de45ba877d16e64a2c0cc8a4906da48845b185970aae2daa94ec7790efe2dc4182877d16e60db43bd86ab0d5a4a2c348876f0ca6108420f8899113a1e2c3c688830fc61b94123853f005a241c94dc09f0225488637c859d0bbe1c942b49221112d4a660cc877f0ef61aac25686ad05124a2c3bc877d16e62dd45b1929519aa15d46f48db70df64a5e93f842ea52b1df4949c77f0d0d49fe41591cb041d49ce3ee91d990ca20a20ccc77903321dfc3bd86ad083649cc94947df8fbe476421752738ef21df45b9877f0ef64a2c5ba8b4d8df61a146f441998efe1dec35687790efa2dcc5ba841b082a10349058b2f0df6066493f8b4c83331dfc3bd86ad083e106c8df82a70332323c0239273004a0982949d20b165d4a4637080b50d6a0bba93ac77b0ef2)) (q (ReplayFast.packedGroup 6 0x854564895d136e050c0e652b38ca6108420f805302254ab692e877d0ef22f8c3bd8be50efe2f7c3248421082a4acc59d92ad04224afc56489b70d2a07346f981430df22f3a956d29525594b060bc896ca57f1de49598b3b255a49743bd8be50efe2f7c3298421083e084410a825d1592044c4ae891ca57b1dfc3be824f0d0d4ace92e877d0ef22f8c3bd8be50df64acc6f952bba57635b2959d2ad0efa1de45f1877b17ca1bec20a925d083e1dfc5ef869515924acc15d52bb86aa4ad61a58198a567323c3bf877d0ef2194c210841f0d0e0974127811318c235cc48e866501e237e465e82e10da14ab692e87790ef62f946f28de9254b1cfc6f752a182323352948c025000d4a36215924fa4e6082a5b9c77d0ef22f8c3bd8be50836105437d86f916762f3c1a18121028604fc4db896d03f6179c1dc81bb0b4a0dbc0b68b718f8222bc3da4b5f8f1a22125abc0cf000d2d4e0128110965f1de43bd8be50c92190420a840d074e1754553cb870e6a2f62524c0130685269e20f8415057e019c15b495d83560a2434a80790166322a483c77f0efa37a46aa825d0d1d1b7e62a8c5108c6316a2c1c887106913e600d800f04d5078620f841b04c609a4006919883331dfc3be877b0ef21dbc327864916ea2dc45b984f916a614ec2d086770b061b7c4ae81fd06de292455383010d2a1b94441878b0f6e20cc0cc816d251a11ca0ccc19900ee1de436f895d09f22d4c3298421083e00b40188113120d06663bc877f16e213e45a9853b0efa2dcc33b877b16ea292455386950ede0c0437288850f1a21b440c88830f161edc44087890fea1f040cc8df30df62cbc1db86df12ba0dbc0fe85830b42106c20a829704120d0c090814302d207844d34a498ef21b7c4ae85830efe2dc43be8b7309f22d4c33b81990ef62dd43298421083e106c20a8b5f0df62cbc9278b570d26379494f8343056e0afc0a2814300ce4a4400380ab005a00d40888a49004a495a94fc77f0efa0844347529183321de43bf8b710ef62dd43498c5d0efa2dcc27c8b530cee37942f186df12ba0dbc2c185a10a761dbc20f840d00ee4a4437286dd05f60c1418386b515e629244838257020a0bc2948c1fd0c9e192444088830f121e2c42387b7098205b4946c4252541493e3bc877d16e61b7c4ae836f03fa13e45a985a10efe2dc429d924f251a01dc053809f134e241c183929f0f521eac3d687890f161e343e087b7103221b40f0816aa51b493c3bc877d16e61dec5ba8b5f0df62cbc36f895d06de1dfc5b884f916a619dc2d0853b0332194c324841f082a13ac15f8425041208442398a4910720c1412392758f221f9a5afc7790efa2dcc36f895d06de1dfc5b884f916a619dc2d0853b03321dec5ba876f0ca619246f987250d2622745ab878d106a493c2398b5f084a13aa927c7790dbe257427c8b53005a00c494d89068dbf160c3bc877f16e21df45b984f916a619dc2d081990ef62dd43b7841f082a49d4946926f024204fc09c8b2f134e0ecc1b487250dbe225c15f87890412493a946c5830ef21df45b9877b16ea1bec5b18b2ea4eb160c3bc877f16e21df45b984f916a619dc0cc877b16ea193c32484210836105455386951bca37cc37d8b2f027e15ec1a18179001e460612e821896c704fc9374b5f80ee1de43bf8b710efa2dcc27c8b530cee168429d876f06de1c9444c878b0dbe07f43d589a70136241c18381028dbf01dc3bc877f16e21df45b984f916a619dc2d0877b16ea1dbc94586df0d26241c04f8b568b071de43bf8b710efa2dcc27c8b530cee06643bd8b750b0610fc5278aa713fa1a546f245838ef22d8c27c89fd0c92194c0cc87790ef62dd43bf8b7109f22d4c2c18b5709d601dc27080690efa2dcc33b841f0836379434a8aa7013e02940538907134e46041b6836f06d229244ae8b2f042209ac021800693fb1dfc3be86848b071a4c2138db889f306643bc877d16e61dfc5b8877b16ea160c5ab869309f22d8c37c8df289f31de43bf8b710b062d5c29b877b16ea1a4c2f184f9005a06643be8b730ede194c327864908421054946842513fa123c336927516be241c18386e511021e2442384c100ee01ec4d381cd02862cbc941c6fb1be52d7e3bc877f16e21dec5ba858316ae1a4c27c802d0332194c210841f022203340678af316be1b5435f8df0a4eb194c27c802d0c9e27f4247866d251a10d421287790efe2dc42c18b570a6e1dec5ba86930bc61dbc210841f254a01dc26088470f1222043728307120e473c0884b6b84220d0a4fed28d086a10940cc87790efe2dc43bd8b750b062d5c3498c2d0a6e178c27c802d0efa2dcc3b7841f0836103423c8b6b1bca19e4524826b04d208d4952807713fa130493a88470f121ea443488810c724a0c48380ad060e03fc1509290a5071de43298421083e044406a80d125054a963bc858316ae13e401686530842107c08992a5120d4a363bc877f16e21dec5ba858316ae1a4c27c802d0332194c3278421083e12345b592ad251a044c645890700f64a940a089a6a51b4ab44fe928ca55b13e4016864f0ef21dfc5b8877b16ea160c5ab86930332108420d92ac93fb1de43bf8b710ef62dd42c18b570d260664210806500c6494c6988cb913fa0744681528d802213e4016864f0ca612340038b6b8ef21dfc5b8877b16ea) (q (ReplayFast.packedGroup 6 0x19f401a8c5a96a736bc8d98d7696771a4c34c8adc95931dfc3be86530c9e12343424a0f874a0a1a44bc6fb236d0d1e3928803115e225a198c77f0ef22f7c3bd8be5141e1a541a3866d06621df45f1876f0836105419d8b3b0df60da46aa8dad064a336c564823724422f3c2ba8dbd249e10ba564d295068d29a648e842a941f4974198877d0ef22f8c3bd8be5136e4a0c59d49b78836105419d496d890e10f248ed273041920a63bf877d04ae1a1a1c5c38b066249743bc877b17ca1dfc5ef86490842107c20a82bf15921a5493e8829123a25744db81cb00e2001c4b6838b066249743bf877917be1dec5f28415083e0afc564869524fa19242108829123a25744db81cb00e2001c6458d51083631740788cb9004a09846b6823914d125b66d2841b081a00846b683531a0622861a4819890530cc492e877f0ef22f7c3bd8be5082a107c15f8ac90d2a49f41c586530842044c087878580da46621c5c347066249743bc877b17ca1dfc5ef877d0c92108420f841507161e1415f8ac90d2a322c62e800b039a26dc03c891d0092012c347478587160d1c336833124ba1df43bc8be30ef62f943bf8bdf0ede193c210841b00ee00240088b7318ba30840bc869512da2b242d2836f012e1c9448e88a1060e14fc08187498f221ec21c5c33124ba1de43bd8be50efe2f7c3278421083610540168a0f002205e44b6838b123a025c04a8ac9136e1a5466b812d06862cea1c5c77d0ef22f8c210841b005a193c507801102f225b41b785a5002a01dc1a387490cda49743bd8be50efe2f7c183853f00620e2c56480a1136e1e1459d86fb025a336a3c2c4150662106c19c438b8ede1a541c586e51b72220c215878b105222643c287250fba1bec1064a0f805a106c20f83310ef21d2453482610006000492e877b17ca1dfc5ef86530c92108420a82bf02262b2448e869524fa322c03c80f1136e32e40e582db04fe064c07147498efa08dc9498347941e0cc492e8749134e1de420a841f057e004400381210efa2f8c3bf8bdf17b229a433c8c2b060a0db403b877b17ca1dbc3298421170e05ec0de89b701560ee4915834700422d4a1a3cda3083610346b5834723d30d4c0cc4b878efa1de45f1877f17be2f6453486791b4634bc9388def072e2e1a616c02f18b5283e3be877917c61dfc5ef8a0f17b30cc492e8749134e105420f82bf083609ac1318bad80422d360048006965f074465b4749866249743bc877d17c61dec5f2877f17be1924210841f0836105456486951bca19dc33c8bad14d24854135802d00a6013448e895d136e1d2493e8b6d03951d263bf877917be247429f925d0ef62f945648695185a0edc18083310ede01dc0568b730206019c03480650f522cbc3c488ad0e91283e53486792542368a198c77d0ef22f8c3bf8bdf066229a433c925d0ef62f945078b4d254a37925a6c77d0efe0cc43434a0f8efa1de45f1877f17be0cc453486790d0e37a2198d21700ee08243bc877d17c61dec5f2877f17be1dbc1988bad0a7619dc1c58ac904222d3459d438b86021a541db82970dca47a43fa4331a42e01dc10487790ef62f943bf8bdf071600b4029891d03fe0c1c29f81030f521e243fa8331167608445648695076e0a5a198c779071601544b68053123a1df45f1877b17ca1bec198438ba42e004c92e87790efa2f8c3bd8be50efe2f7c327842108360e2c37d86f916762f3c1088ac90d2a31745888143141d2c463298421083e02cc058806302210e2e90b801300ee08243be877917c61dec5f286530c9e108420f841b071624740888063162226dc05885e70772084459d836917b2048409692c097b307ec9064b11a42e49743bc877b17ca1dfc5ef809b2585283e0bc8cd7255625b21c5d25d0ef21dec5f2877f17be0e2c10892c287171dfc3bc8bdf0a7e0c1c0ff921700ee08243be8be30ef62f943b7864f0842106c59d83b306d20cc44b6817902420ccc40188050f121e2c3d488150f8603fc201838b250226da1c5c0b50ef210840de9253141e075c69b43318efa1de45f183690ef62f941d9877f17be0c1c0ff9217002608243b78649084210542d292ad024204b44db81c900ca4b143c48803115a0cc41c58403102e1e2c44c92be87171de43bd8be50ede2c445078193032a2e1c5ec838b0bb61d2a588c779083610341e983db07b22e1c5888199032e089c1a952c58efa1de45f183690ede225c95fc7250cda485400352ad8efa1de45f185a506d21dec5f283b30efe2f7c29f830703fe485c03b82090ede1904210840d0666200c3c487a90f6a205407f8169080602d40ee81f5141d485e104925d0efa1de45f1877b17ca1dfc5ef864f0c92108420f841b082a4ab433686770cf22eb453492b3123a4afc0ff92c50576084459d83b3259207344db921704d205e44b69189025a336436d8cd6a42f0da4016805512da1694096816d0666485c3da52c98efa1de45f183690ef62f941d9877f17be19e45348677175a4974090833310061e243da92c9005a01544b692cb8b4a05b2964c66d083e106c1348df30db646246fc52158ca6193c20f841b008e4852963c02904d14b1695f87790efe2f7c92e877b17ca4b0e56486951be54afe3bc877d17c61dfc5ef92ad0cee2eb433c8a692566247492e877b17ca192421084150df61be459d8bcf0422) (ReplayFast.packedGroup 6 0x4ee09a86f9114204ea4bac685008e1a1a493c7991bd1228601084ef883610346858d731b5a0d4c450413ba4f2194c20f8421027604440ce864f026a157c20d91f709dd1e663bf87790f3219dc94947998efe1de49408bc289df00040a68ac90c9e194c246877912ca0fec5b98bd9122e0c0453143fb883e106c91f43018cf230b209dc001026a067492e855f02421dfc3be87790ca6193c210841f0836105420680b5003e0094246920f0292053409d811324f2495c5b9868f17b2245c531867918b600bc4b2413b883e103420a841b241e193c329848d0ef201dc04e89fd12ca09a45b98bd9122e14fc0ff859d0df21dfc3bc813b01fa03fc0188307178504ee2ef87a90f12213c2b44135833a49742ef855f0efe1df43bc8c1b07f604d44ba859f027600040a4814d09de1e6403b84d3014e02740de8ae1124e0c045c3877d0ef21dbc32986410842494c2908a2717e6183c05c863901fe377c436479989de00143be87790ede194c3248421083e105427181cb02f62e1c3cc810f09562fcc49381950336289c5d0860f01720f4c31c81e509e6219a3ccc7790efa1dfc60d876f0ca61904210840d093a30543cc8927060e149c35a86e1110a1e3443686390c0a07d45134b878efe1dec20d801f004a2e1c92b86ac8f33194c210841f0f3113be3bc877d0efe306c3298421083e14c429f84ef17e6249c2698799819e043a09dd25d0f32002c09d855f0ca619242718c2f8c92108420a92b90291302631c89c58f6e226c43547998ef21df44ba86530c9e108420f848d178e04ec089892700622b2436f413ba4ba0044951855f029104d61fd877d0ef2067492e85df0242194c3248421026a27141dc87990dfe2d0c09d8c09000e30bc51392cd1886138c049808d246e018c92952cd8242194c32486410842103401692cd03e2348603984e2985f1df43bc86530c92108420f8d21005a4b342718073185e127c0378c9f17e6043c05c8926a59b1de43be877f183601dc049808d03762b8449387c5060214fc0818ddf8f1a1eb2690c7790efa1dfc60d876f0ca6193c3248641091a2f1c2cd853b1886138c03b8063245a14843078bf298871df43bc864f0ca612345e38073185e348469284651885302620f841b082a103490787790efa4b245138005138a194c320801f1bbe2fcc290849d09a6068c60452c98c9e1904210841b081a47dc00f81f49813194c32484e309261df43bc8c09144e4b245f9849d182a060430281b70f92170c3c88862a593107c20d8415081a483c6efc7790efa1dfc60d803d003e01140218927178e29fc34780b90cf632da604c641084210340f847998efa1de492e819d026a27141dc83fb0bbe157c090876f0ca619243a788b50f1e1f1c0dd81b700ee138c604813b185e1e640034c2f82f61df43bc8421094201bc60a92530302289a604c77d0ef2194c3278dbd1ba2053c005848d18c211945e341358efa1de432986490842105409a813716861bfc3cc80070122138c03981ca8f3337446de86530c9e1e64022848c8f331dfc3be8779178e11942318c611bd2010c34743fb8efa1de40fd81fd138a25d409b8c2f0dfe2d0a0ced25d0abe1df43bc86530842107c00c84dd087e0fec0ce81fd03fe25d4493805102251e063e581e4833b1de41fd877d033a164c604864f0c82163a279c8bb0f9506763be877907f61dfc60d925d0996006421285df0ede194c32084f3033a1e0431c419da4ba006426583fb0abe10fc3cc877d0ef21dfc32986411bbe30540ce8a270c1e2fcc28f852100d6001c06f86d0833b193c20d819d032a001c0a49223808a47da6efc77d0ef2194c32086010c0a2fcc513852101ba035c00347998efa1de432486410f32175460a47998efa1de43208421081a18140f88a268f0314c429f84ef17e6249c29080c9000d13ce2ef8121244513be3bc877d0efe306c32986410a6214fc5f98927019e14821fdd25d09ba132c21284ad0bbe04843b786f90b3a15ac42788510f121e2c43488b10e9e0fec1dc83b70ede37446ef8c8f09de125c41d87810f32021a277c4ef09e618e2962c075000d4abe3bd87791802194c3278db9084e2f24245848d0ef61de46f9877d183e300437e8b450836105419d800b04ba08643bf877d255d4b0e00c8440a58305b45b881baa57f0d340cc52bb80ca494a8d9c08b000d2f3e36f846b179d2cee3bf877b0ef22cec8d98c1c97c7107c20a82bf16762f8a956c011255701a40035273a4e610b2952cda51bea106c20692baa543044c49249a7934e001a949c67d14f54a0e6df84b11bc14a0633c8a6292cb194c32784910efe1df43bc897112ea2f644b252718066316a90bc77b0ef2194c32786410842107c20d840d242e009c014811103ea47dc4948a2912ee48844fe921b08a22fd460580b902b2326a910c77b0ef21df460f877f183a194c3278491179219dc0188c5aa42f1dec3bc877d183e1dfc60e86530c9e12344fe8bd9179148362c791b78efa1dec3bc8c1f0e1e302a8d9c69715c5308613180470d092f8e3bd87790efe30743298421083e105408982bf12522b8c03e869719152cee3bf877916752f7e20f841b082a1034010920e97b319dc36f8db7179f11946e44b878efe1df43278653091a1a3c3bc8bc712ea29fc01a86de96e71dfc3be868f0ef2306c4b88a7b1786)))) (q (q (ReplayFast.packedGroup 6 0x1dfc3bc877d0c82108420f841b081a009c01481f504d228945fc8685180a48ec0ac8bef0172326a1a3c7790efe24940028001027225c40fe807714f600bc181834716e60ecc3c587ab020603ec29980b517de48ec5f943b3860600bc3bc877d0efe306c1b785a503fa194c32787b70fc205ac1d9848f0cda091410f8c4287670014000877f0ef21904210840d2476009c5f78c3703ea02e451243478ef21dfc4928a7b060604e44b8802f00021df460d836f0b4a07f403b801f00460084030834702061eac3c587b7188605aa1a3c7790efe1df4329864f0c8214e4299833117de148426686870915064e3bc877f124a0fe40028001027225c40c983470a7214cc29e833117de2f0c91d8bff14f600bc61d802107652ffe000877f0ef2001491d86530c9e19040238bf3091a037c26686d10a3d064e1fc87790efe04e44b882f906060bfc5928a7b15ba089c0c98c3b00460ece6218cc4868f1de43bf892507f20014000877d183604e44b8836f0b4a01dc3bd8c1d0c9e19248f880311786064c0568cdb0df22ff4218857a832700b420d841f0ef21dfc0178a7b07660984104803117864854336877d18360dbc2d2877b183a1dbc0c9925716821bec1a3833287671dfc3bc8641084210340128227192e07d459280b71449064e3bd87790efe30743248421083610541dc83b30762270c5a08b9d0392495c0c98025044e289464b80b716490fe63bc877d0efe306c09c897106de169403b877b183a106c20a812117fe0fe41dc83b3076e270c5a08add037a050c913809b0662249429c91f1005a00c40178bc314f6485492b92c300522b225ffc1210ef21df43bf8c1b027225c41b785a500ee1dec60e876f08422ffc31785e70bbe178c4e18bfd066206f40a180a7013a2d0456e89250df60bfc6909253144a461c392866d23e200c40178bc3242a29ea8f8c1fd02da040c3db889b0f55461e0fe8899113e1e2c3c787ab102e1eec07f840303ba05a2690c64f004e007c012924513fa34825ffc7790efe04e44b88bff004e00946218bf69b5b2ff40a18b409a43194c327841f083609a42478b7298871dfc3bc864f0c82106c206858f06b630140ad8198985b17046084bff8ef21dfc320840d084207d4512813912e22ffc602815917ed21563c7885497ff190432787790efe04e44b8840d084207d4512858f17f31dfc3bc86530842107c229802308a22fbc0888bc3124a00c405c8c3697ef04843bc877d0efe306c09c897106de16940fe80770ef6307468581690df21bec3da8bfd16821e240a187c10bb6270a5f9c7790efe194c20f84210222249432786410a6614f429c8bef17860cc429084cd09192f663bd87790efe30743be8c1b0df21bec5fe813f1681201e1658d7085fb22ec4034139883e106c20a840d241e002403b877f0ef21dec60e877d1836193c210841b02ea048409c800700860114964803d003e29ec3478799144a24941b68c2b19fe32dc18181dd03a247c469781bd138504e6210841b0c9e05d4090877b0ef21dfc60e877d18361904206806303ea289417e89c3027202440478bfd06621acc56e86f9176b1a646f942fd83f2019403380770ef61de43bf8c1d0efa306c3b784150bce0ee42ed87c10f1220545da8add17b229ec1b682fd08060f641e9819924062e725ecc7790efe01540278bc3124a0bfc5c34bb58ef61de43bf8c1d0bce07e403b85db0f821e243d4806300ce00b420f8415081a022c0498925066214e408182f906062c9453d82e9049a497415b4b878efe1de429e81fb0f52193c20d8103005a00c459ad1f712e1298e3bd877f0ca61924531809300d21ab42704a638efe1de432986490842107c20a84e3094201bc039849f1822043c0e5925317de24944e18a250172060464f4a0b90e21eea4d8c2fb0dc925964b2819d08c6461c6b5419d9ace35fc1638dce826b1dfc3be86530c9e06742468685026925966be8dbb058e359248bcc6108ca36f209ac64f0ca60674246813502421dfc3be87790842107c09d8bc3178e2ed45c38c2b1bd21bec59a8143027e05144d8896506de2f6453183050602245c089811100ee018c8f880070196033450583db160d2f660ce813b0c9e194c24687790efa2f1c5c38de90df62cd43bf877b07f61ab25c3c649033a193c3bc8653091a04ec3be8bc70efe1dec20f841b0f3209ac1348017170e1aac356929b07f60ac448b8b3509c61bec64780f1197a2f3e0379290970f1df43bc8bc718c21c6c631419d8ca6193c00c819d091e2cfe2ba843e95c319ec9384a278efe1de417386d0924f036406f8006924737246ec84f51bcd06763bf877d0d0a04d43bf877d0ef61de4327819d17fe491435545db877206ea0cec1350cda1dfc3be877b0ef21dbc32786870d561ab4922929b17fa248c29f83070dca220444187890f1622b444c85db033a2fda2edc7790ede106c2ad8bf92416176c59f86df8df64a620cec7790ede106c2cb920b167e1bec1b4872482772f3c36f8db508ce36da09ac55f24ba067409a86f90276289c3278653091a1dfc3bc841f083631846de8dd108ca2f0c4938ae114c62b241354ae18efe1df411b86790d1e37a2493c77f0ef6005c0038ae10d5a084494f8926944f04d437c8a271bd219746e84ae18ca6192420a814f043a029c6909226944f3744414866b1ae5) (ReplayFast.packedGroup 6 0xee42f3876f0c9e106c3a786910fc604840bc8971025a2d0425e83b3092210c4198807b102f2cec6198211005e29ea25ec7790efe108420d864f024205e44b8812d1682194c20f80cd022624945e18b73097a084403c8adc8fc71de43bf8653083e10840668113124a1dec60e85e703f619242ed807b071613ac2188bc30aea1e063bc877f0ca6107c21080cd02262494327841b02f230ec01889708bc71de43bf8653083e10840668113124a22b442787c10ef630741dc85e703f61df460d876f0c921be42ce874f0d220f5c2ed856b00f61094275838a87af1dfc3bc864f0842106c090812f07ad12f63bc877f0ca6107c21080cd022624943bd8c1d0772179c0fd864f083606ec619812100620f5e0bc897087671de43bf8653083e10840668113124a04e43c488470f821dec60e83b90bce07ec324864107661094218833100f614e40dc84bd02f6124c64a85d518590ece3bc877f0ca6107c21080cd0226249409c8789115a1dec60e85e70efa306c3b786490d0e31c403c807b15ba0e2c10884eb16821a4436f41398ef61de43bf8c1d077207ec066877d1836194c32786490842107c3da813916820ecc4b885a506de05ac0b4802d024204bc0898bfd124a00bc0188a7b17860f5c104821115ba01e42bd82ff084a10c4198853924310f5e20d841506850ece3278421083605d45ec8d0a82731dec3bc877f183a1df460d86fb1a1503363bd87790efe30743be8c1b00ee04e44b881fd0b4a0dbc1d98b410f02178c1eb80cd0fc51e063bc877f0f02289409c8971083610340ab835703311f8e003877b0ef21dfc60e877d18360ecc5a086fb011e024456e86b3176a0cc23e5c17f17390fe69428cda87671dfc3be83b30d0e1de43bf8781144a04e44b8877d102e306a1ecc7b9110e1f8a1dbc1fd25810ece3bc877f0836482c56e83b3082a0cec12692bd041220543c08a25027225c43bd8c1d07b20edc5fe85df17ee1f2c1fc43b78ef61de43bf8c1d15ba0edc09083d7019a04e44b881fd00ee050c00389c3162202342f381bb086224943e08bc305fe22bc5c34817883610341ab819902ae342c67f871b1a19205620d841506791f2e3bd87790efe30741db83d70f0228941d980cd0efa306c09c897106de07f403b876f082a10341128b2507b60bd420188150f121fd4149826d04de2e743c6d26907410f663bd87790efe307456e83b707ae1e0451283b3019a1df460d813912e20dbc0fe80770ede194c3278491178604ec22b83d9044a2c941ed82f5080620543c487f5052e2cec1988a63000d0f663bd87790efe30741db8781144a0ecc066877d183604e44b8836f0b4a07f43b78199046a055c1ec878d124a0bfc018840302d6205c3d4c89b0f6d1e363298421083e035408843d78ef21dfc09c89710026004400a877b0ef21dfc1eb4781819a0fdc003801107ee03343bc877f000e0054009813912e21dec1ebcc1d0efa306c3278649083610541eb4629922e37422f1c9c30bce04b42ed8b7102d113fe40b840287ef108403192ba876703341fb80070efe1dec3bc8421083e1034033806300ca0ecc1749253164a289405b8925011a022c19886b31676361c07d8d6c87f3055c0cc43f78efe04e43be841f0836004c004826116e61a1c93343d78af60d0c5fe889716810ece3bd87790efe30743248641082a1034033806300ca01a41d385d519822e741a3c7351821079e3bf87790da103ee3bf8779083e103405a82c505d22c92066c7790efe04e44b8800501f6079c0138025019a033c5928bef0daa0d1c67b8ce91a0e462c27a8cfb0506027c25343478ef21dfc07d813912e2079c01380251885079e3bc877d0efe306c3298421083e04440118021008200fc3cc868f188633fa07dc77f0efa0d1c07d80470d0a1dfc3bc80fb0042107c206801f124a00b41a38047178614f420d826303ce0ba459280230ca648e40c984ff12c9079e10487790efe04e44b881fd00ee1dec60e826d05422b741db82ff0526040c3fa88af0f51064e3bf87790ca648e436a40fb868e1de43bf8925027225c4329841f08360ecc07d8bc30a7a064c4fe82690276089c91c84fe832700143bf877d004a1a140f040fb868e064c3bc877f124a0fe43be8c1b027225c41b785a503fa1dec60e876f0c92108420d8415242a19b42f180b5004a03ec5f7853303ce2c9406d8a250c1e0f5c1fb82ff15ba495c5a086fb025a1c944e1889503921e4c0bd878087af1de43bf813912e207f403b841b081a03fc3c683d923d1079e3bc877f027225c40fe80770836103417c80ff0f1a0f5c8f440fb8bc6009405a8347242a19b43bc877f027225c449283b303261df460d836f0b4a07f403b877b183a1dbc32780dd01be289459283db05f21e3407f80fb0c5214e40b3833103ce49143e58bfd0f261be444a87248f1b1de43be877f18360dbc2d281fd0ef630743b7841b0f561eb43c5878d1132206439284030df60edc5a0925715b9178e3bc877f027225c449283470766193c329848d000a0004320841f083610345f984ff0a4248e4266822705d202b4150826089ff0d1c3bc877f124a1df460d813912e216940fe80770ef630743b78bef0fc22c9436a80bb05f232ec65780ff09fe13d43d68cb30f1a133443683310bc618e23f0c77f0ef2107c20682270d9e0bc21d9c0050002)) (q (ReplayFast.packedGroup 6 0x12ec00b8dbd0aea110207dc331019a1dfc3bd877915ba1acc59d91c0818b03343bd87790efe30743be8c1b0ca6108420f841b082a103407d8113241e24944b880c5066201ec619802f14f6323c37d8b41026a04e63598b3b191504d620f84150422497415f40c58ef21df43bf8c1b083e103420a841b01f6483c4b8836f0b4a194c21080cd0226249409a877b183a0ee42f380c50df21bec5fe8b41027249245e18b73006230cc199807902422dac56e40c58ca6033409a864909c60a4c27386910ef21df43bf8c1b083e103420a841b018a03ec907897106de16942108113124a06ac3bd8c1d0ede31849458c8f02ce00c4017866d00f2336c5e18a7b15ba49241fd815081f71de43bf802d0ad62ff407d89710ef630742f383b902721df460d85a506de0ccc0968b41024220521ebcd2b096a31d2199c1fb07ad03ee09c81350ef61de43bf8c1d0772179c0fd80cd0efa306c3b786530c9e1924210841f083610540ba8bd9027e04845a081b70f861f1c3c5878f100a22d4199874f04121a4415f80fa8ad704d43bc877f0c921904210840d0ad605ec0f88a2503021754608456b8ef21df43bf8c1b0b3a1dec60e86f9026a0ee42f381fb019a1dbc329864f0c92108420d858712e205d409081b70f861f1c3c5878f10a222d42b5874f084a138c19884bb191d161e2ce81fb06de04bc1ebc16d16e206da1a3c0b9197104d63bf8779068e04d42e98c10826b1de43bf864f0c82108420681350c0218142ff8bef144a30140fa85110b1d04d62dd834700e606ac0d385bb02690e2e15a86ac826b0d1c039817b035603343bf87790ef630743208421083e105420683a309560f5c1c581a303ea038406e85110506001c00b800b057e1a4409a438b819a1dfc3bc864f0842106c0ba8c6d071625c21ebc77f0ef2193c210841b082a04840ba8971025a0cf45a0438b8ef21df43bf8c1b06de16943bd8c1d0772179c0fd80cd0ede194c210841f036e1f043c487b510d205b431c802d01f24a821a3c7790efe193c210841b02720d1c4b8817517b234da1a3c0c50ef21dfc2068641084207c40a98a2485271dfc3bc8019001e10cc21b8bc317fa0f5c3c04145882a107c15a877f0ef60cc43598b3b24f904e608d80c58ef61de43bf8c1d0772179c0fd80cd0efa306c3b7841f0836105409c87890f8222b4062838b0bc61a4436f874f0e9a2d0437c834317fa04845ec8145036e25c40bd85a506de05a43d987b70f261e2c42c886b05262b7415a8347000e176c3e5849d0aaa2fbc60286070c72161c299852f088624945e1804102691f2e1c5877b0ef21dfc60e83b902721e2445685e70ede178c348874d083603143be8c1b0dbe2d0420a874f06861be45fe81fb0f8204840db85db028a05ec1498add083e033415a8347000e108460884ab0302289406e92528bb7033432986490aea138a1a3c77b0ef21dfc60e86490c8201d413e834685271dec3bc877f183a179c0fd81390f121f0420d80c50ede1df460d88ad0bc61a4436f8b41082a0ee43a783430242176c37c8bfd028a0e2c06686530842107c1448079124a043c089801f0525178e0668c711a061de43bf80cd082a107c06282bf15ba0a44672438b818a03343bf8779083e1054198925d057e2b7459d807f191503163bd877f071603143554347973a17541a340c58efe1de43bd8c1d0efa306c1dc81390f1222b42f3876f07161a443a786f917fa1d3406287c103f6193c3248415081a10c42bd91bf02420e8c0db8b9d073233b21c5c0c502721e24427877b0ef21dfc60e85e7019a1df460d86530c9e1924210841b071613ac212843117fa1be42ce856b024204bc0ba897087170e2c0628331001a033463880cd0efe1de43298421083e105403d807f124a2b740878041057612f60368006818b0e2c00681390f1222b43bd87790efe30741dc85e7019a1df460d876f0ca619245e180c517fa1be43a78691087e13ac19883b3884e36f20f0c6910ca6192420f841500e201cc15d80fb89ce2cec19840c58ef21dfc062812103c203ec5a0812d24de25c20f0c77f0ef21df460d87990d1e33fa07dc0c502420e2c006820902721e243fa87790efe0844126825d15ba078407d42938766001a0f0c64f0c9215ec21e83b303c103ee3bd87790efe30741dc80cd0ca6108420f810f124a01e417f8c7b0526319c13680fa87671dec3bf80cd0ca6192403786ad09cd03161c5800d041204e43c488030f821dec3bc877f183a0ee42f381fb019a1df460d86530842107c20a840d0bb606dc0bd833316820ecc492810f003e12f4126825d03c201b406283a10f96289225ec77f0efa01743cc868f027e33521d9c77f0ef203bc03c83b315b90cce37d836906650ece006821116c601821c5c1390f121f043bd87790efe30742f381fb019a1df460d86530842107c08989250bc62ff43f186fb168212f42ed807915ba08441c58bc316e604fc3c0438b819a1de43bf8653083e108408989250ef630742f381fb02721e243e087e30efa306c37d8b41097a176c03d838b0bc62ff432783b3240d12f63bf87790bc62ff4329841f084203340898925108e1f043bd8c1d0bce193c324841b024212f40bc857b12e21094218833100f614e440b84c08fc71dfc3bc81390f12178c5fe8653083e10840668113124a22b43e0877b183a) (q (ReplayFast.packedGroup 6 0x1de42108649083e10542188be500f601f44e38ae303962db415a47e58ef61de43be83f9183d1f8e3bd87790842192420d8415024207341a189c7025a2d12044c77b0ef21df460f88f10fc623c4588898b090e18bc3bc877b011224a40ff802d0fca21c43d781010206200c4428887113a1eec3be8c1f0ede2b84540805504ba25dc2d2816d0e4a0484512480380ee03143bd87790ede194c32486e30dca2b7434888031b692b8611b92948fcb1de43bd8089125223c44c584870c5e2c44016877d183e03143b787e511121b8c35a8a63043e095c540836d04890226478898b090e00b4456877b0ef21df460f84210ca6107c025810f00a60144540897706da2284044808b23662b8a045c7790ef62f94062877f05121a5c3598df31b724abc53d8cd681131de43bd88a117ca1df460f85a500ee193c324857b0242001c044808b138e2b8c2f283b5076d18ce09785e1076d18be016877b0ef21df460f80c50842194c3278649083e18cc317853f0a6e24a45f2810f00a6014404f809d00ee2a044bb8ae3138e0db41da83b7025e2b824c5c6530c9e23c4245800f13152c9666a8343065e2d12588c0c50ef61de418283071502014c4944add8ef61de432986410d6a14042938bf494f71dec3bc864f0c9210942b28adc94c7194c320841f081a29ea512c77b0ef21df460f864f0c92106c20a83430af626fe5a286fd180123c63bd87790842190420681f5145226fc4bb89fd11e233fa4dfc77b0ef21904206842103ea28a40fc80c5179214ec01688ad0efe1df43b7864f083605d4005898b0d1e095c12e804f12520c1c00389bf02021ebc4388889134e1a4494e49a7994222b43bd8779000e269c5718cb905220a346338067194d26fe3bd87790ca6190420f840d017202dc5fa8b290a4201d4174498b8ef61de4320840d084207d451488ad0ca632dc6e48cff03a234bc0038073137d22b63bd87790efa307c062876f0842194c3278641081a22b45e4853b0cee1684512802303ea28a44c58cb71b9233fc4788977007a010c4948a81060e02e41b68bf50a4e1ad43718885110e2274531872291e31dec3bc864f0c8223c2570c12115bb15ec6004a7b8a4e0bc44b84a638b0a235a512c0c50ef61de43be8c1f115a2f2433b84210ca6193c20f841b022224a40bb8977006227f462d49c385e22ca24dfcdd90a4213dc5fa498b915a27f24b8c77b0ef22fd40628b290d7e26fa456c77f0ef61de43298641131624a4456844f0a4225c44e1923892e322b44b886b5089e03143bc877b131624a429f830703fe1df460f876f0842193c320840d005a011c02281f5150225dc514867906da16943718885110e1ee4478816a9387262c3bf877d0ca6193c20f841b081a123c2468687044e098417489c3144a29543358c4901e231ea52acc5501e2321a512c001000a0a8426680ac938732bc3358ca4937f1dec3bc8bf50efe2ca436a80bb197522b63bd877917ea26fc456898b12521dfc210864f0c82106c206817703ea25dc51480b9186e32ec01786d50fc22a024dfc8ad018a14c43bc877b131624a418381ff0efa307c3b784210c821034016804703ea2a04514867901721b8c08089af9112264e43887ae93171084329841f235922b63bd8779018a193c320841f081a1ad435f8b2905e22f7c115802912ee22b45ba49718ca61904227852692cb1dfc3be84210ca6107c0888041007e1a3a492c3070a7e03fa48bc1f503be28a2478c15911af163c60548ad8b1e17ba450c08d000d225e2ec91f4909f01945a6484792520c061808a80902f059c67f48158ef61de421086530c9e107c2489221179224a409d8027022120163bd877907ee01940318a29165e34ba401c4bb09d62f923fac07915c51f8e1b6836f150201544bb47d5a4d207223e5c5ef16e91f1e00580068f831dfc3be86530c82148422786848f6b02e45144793818a1dec3bc86530c9e107c20d826b091e2a043c8cae117911e3e1468d4e8f17019495347898032001a09cc77f0ef604e41984781818a1dec3bc869500f2271a3a7c00f08f610f22f7c77b0ef246dc2f78c0a8dbf21c43e345ef82b634320cac195137e26bc0c6898a832b06545018181172d178e6448d2f035a33522edc43109d50fee1fd85db072e0e646bd45db9b260e4c6d9456b8f221f521fdcd191a7e0e5468e41518efe1dec19886b316760542149d1eb0dc9065e062877d0ef22e8433c8a54832b061c0bf8a2082a31de420f841519160aec0a888d700fe23c20a8c07b00fa264a07dcd6b1bda0d2c6d140cd88f60162062c0fb02a2228420a80cd0c9210843bc877f018a270c0e680fb001605440e5877b183a001c0cb85ef173a49ec60840fb82a2033464780fb0ef21dfc329841f08420334089892502a2192420a80c51386072c0e6864f18c203c465e806b255225c40188bc30526000400c84e3091a1444255819501c90a4e3bc877f084203340a88649082a03144e181cb00d6001c01284ee81f71de43bf8653083e10840668113124a0544327841b18c203ec53d802f1669054620a80cd0c9210843bc877f018a270c0e6877b183a1df460d86f90df636b209ac06b234103ee3bc877f0ca6107c21080cd0226249407d877b183a1df460d813516821bec92e8649019a105421087790efe03144e181cd191e0cc420f8df3057e) (ReplayFast.packedGroup 6 0x11ec3178b11005a022409082090efa307c062876f01461ad437188851116221c40f87b90fce091c540805512ee0dbc965424786da091a051c04d011e120465b8089115a1dec3bc84210c82107c20680a3049a08c417781f519fe28a40e892771a5d028e6f38cb70ef61de420f840d014635aa047c02d0112005c0268443115a1dec3bc877d183e03143b7841f081a2f2429d86770b4211c441b8871111227f465b808f1252016c183824d0dc635ac180c6b501470b344e1408f8842194c20f810f13fa03143bd87790efa307c5e486770112005c4568007100a33fa044c209009a22b43bd87790efa307c06284210ca6107c04489290222043c00680a3179219dc483808f114210f2051c77b0ef21df460f80c508f61204029808f150219e46f44089809a1dec3bc877d183e0314210864f0c92105404480a3039a271c180847b090215ec0478c011bd2336c64781330cf201e45a28a8104222b8a180c77b0ef2105432484210112003405181cd138e00b4062853f01de013422188ad0efa307c3b78bc900b619dc2d0825d0bc611c441b800710e20784444929c814700b4062853f060e07fc02684430ef61de43be8c1f00ee040c3d887ad103e221c43988390f72028c5e486770b4211c2051c02d009a1dec3bc877d183e03143b784210c9e1924320840d08f612042bd8c010b3a0fe40478cbd1bd236f433c8563150218e402a897706de245c0b5408f8ef61de43be8c1f0c9e19242bd8c01083610540514089809a1dec3bc877d183e193c324841b082a023c03b801301422f240448cdb0fca11e42bd8c0101471bf419e8b4481131dec3bc807701422f24210841b0c9e05e44bb80ef009a22b43be8c1f018a192404489c7025e30042bd847911e20c02050c7790ef6108420d864f02f225dc3be8c1f018a00c41a38c6114f630ea047c7790ef6108420d864f02f225dc10480c50c9210540e680a1138e04bc0968c01168a15ec047807900f62b8c5f2821108622a0494a8790811f10943bd87790efa307c062841b081a30cc1a3802f17922a042188c77027101363bc877b0ca6107c210804d022224a43bf877d0faa1e4c051808f0d09028e3ea841f081a1de43bd86530842013408889290c82149c4b882ef17ea028c456877f000e09ec03881f30d5a28a405c89a6811f1dfc3bc877b0ca6107c210804d022224a43ea87930efa298c343866d011e031429f8307183e1dbc3278641082a1ad40c991890dc6089415a888516ea2b8c4438363028a22749228c010b3a48343914a638ef21dec329841f0842013408889290f261dfc3be841b1317098434347d581461de43bd8653083e10840268111125222b43bf864f0c8210343ea848f257a298c0c982e90d9e4b1429047d5811e1de43bd8653083e1084026811112521df460f80c5179219dc4fe8cb718b603c464447b58efe1df432783f7891a2f24342813a81471de43bd8653083e108402681111252028c00c801715921e4a051c08f0ef21dec329841f0842013408889290c9e192420d841502f207344bb89c70146006c3f180a198da30ec0788c96811f0134456877b0ef21084320840d011e28a40f983f724d24a9c050408f915a023c00892ab0ef61de4329841f0842013408889290efe19042908bf5017232cc65784f50d9e32ea314c4cd00d202aa047c77b0ef2023c4e380770ca6107c210804d022224a43be8c1f018a193c320841b02f225dc05080a3084a0d1c5e4848f0c5200bc54088f1192e334c05c8add17ea19ac66c85211996462495e91c68c5301343bc877b0ca6107c21081111252023c4e380a30c9e03143be8c1f00ee106c0bc8977084a0d1c5e4848f01421dfc61d88f10d0d0d1e2d2853f060e07fc33b8031020611cc3d881b3903e20e2051c7790ef6108420d864f02f225dc3298649091a15ec5e48c01006204bc61d40a18ef61de4329864f002a004c2468a250c522f22047c8ad0ef61de43278649014628a40478007002a004405040a3915a1dec3bc84210c9e1924320840d03e60fdc93492a7002a028605180a10af6022c571408f8ef21dec329841f084201340888929018a1dfc3208069011e02442908ae30d662f945fa8697068d02262108649082a04843ea404d915a1dec3bc877d183e031421086530c9e192420a802d011219b433b867917922a04588848b00aa014c0268977125207f41b785a50a7e1ed408191f10f5e1ec43d6812110e2207c443881b10e61ee40b581b30faa23c6090877b0ef2106c20a89c7025e04b46008b4508620d0c10880b283671dec3bc8641081a10840fa8a2902421dbc324841518ce07340ee81df138e100c0d986388f6b1de43bd80c50efa307c0448677179219e45408053125201544bb804d0ca6193c336848b162200b445684210c92105403b87b5049a298c35a8781024207344e38079025a2b8c1088b448f0301dc062853f0ef61de43be8c1f12ee16941b781fd0ede05b43dd887111121b8440189c70f0201ec5718be5042210c45a2814d18021bf466d48038842192420a81cb03c2001a3dac077018a1de43bd877d183e022433b8bc90cf22a0402989290a7e01544bb85a506de07f402686530c9e19b42458b11005a22b421086490c8210543f1816d0f6e226c3d581010fca200c0038149185e072c29081910f6a2fd2401c0770ef6))))) (q (q (q (ReplayFast.packedGroup 6 0x193c044808f008e19dc33c8bc915024a242474047811e02240238cd50032001c026877b0ef21084329864f083e106c00f802518b6123c134817717922a0401a8976808f011c0478089009a194c3278121048e006c21f8007003e123a023c08f009a1dec3bc80470aea091c66a801b000e007c93780a318b5011e04780890ef61de43be8c1f018a194c32786770cf22f24540848f086a011c003408f8112013405a877b0ef21df460f80c50842194c3278649082a018c035806d0396271c0fd808f0cee19e45e48a81091e014c0168b1100aa24a44bb853f06de169408087ad110e1ee40b6812f025a1f8c6008b45086208440a84089884a01343bd87790efa307c06284210c9210542218027065a2f2429d86770b4211b441a888710a602248e78007191201ac69781cb138e178c0d881ad0aea159c6004089801e006c044436985b60a1a196c04d004e1dec3bc8415081a11ec044801b000e01ac03683a107f62e8a0eecc01025e271a047cda3009a1dec3bc8415081a01ac036808e8147205c4bb408f874234bc6c2839317450226026877b0ef21df460f80c5083e106c20a826b150219e46a782470032001c8e7806d19120ad46c2828b15c501363bd87790efa307c062841f0836013404480a3011e04dc65b86770cf22f24540847b04d504de3bf877d2379023e051804d0ef61de43be8c1f0842194c20f808f026e24a4088848113f904de0518089184a03143b7866d03ba0cb409b89a700ee1a4449289af25390cb62af8089014632846568cbd144a1dec3bc800b002204f40a08c3718ce25dc4e38031005e01e4180d24f085907760518cbd01121dec3bc877d183e106c20a8c010dfa0cec5a241378ef61de40518137145222b463383471972001c0518c6701121dec3bc84210ca6192420a81dd0396327c4e3818100f6305c5f284a109c507763bf877b0ca6192420f841500e201cc0c8c2b509c61aca09bc0a3011222b43bd87790842190420f8415081a07cc934800718ce064403889c7056a1fd2051c04d0842193c20d80a3026e12040bb81dc83c300440efc067000d07763bd877912ee1de43bd8653083e108402680a3026e120408889290c82106c20681f5145202dc05c8b2917ea113460581590bde30fc5ba802f06b6089454041318ef61de4210864f0c92106c20a834302f228942bd8b4512ee04c466d413781460224026877b0ef21df460f80c50c9e192420f841b082a04dc1a18247168a19e4540826b08f601543f2857b12ee04c60988c00826f028c044804d0ef61de43be8c1f018a1084320841f0836103409b8679150209ac0298055125225dc0fa8a29016e02e45948bf5230611343e541378242028c3bd87790842193c20d813712ee07740bb41378ef61de43be8c1f0b4a04da0eec0a3011201343bd87790efe108432986490c82107c20a840d08f6002c028892903ea33fc51481d1017234bc5fa923b100a01c403981e1056a138c3598de4826f01340ee802d08f618bc09b41dd81121dec3bc877d183e03142108653083e106c088826b108d04de3bd87790efa307c1b78c2b018a1dbc62d816d16221eec438889f11121c8c33086e28147022402684430ef61de43be8c1f018a2f2429d86770b42028c2388835110e1ee44fe8c2b048e048409b897706de05b209bc7790ef607745a28089018a1df460f8bc90cee028c4fe8247185614ec2d0804d088611c4419889b10d61dbc2108641081a04fc09b81f519fe30044e38a2903be178431c41dd814603143bd87790efa307c5e4867713fa316c0448247001630ac6f48d4f0a761684026844308e220dc438881b115a1dbc21086530c82107c2068369065a001c0fa8cff100a28a40ee810f08060c1c49442479bd2353c3bd87790836105459240a38ef61de45e484210ca6193c20f841b005a0444494803102ee25da047ccbd196e1c6c65f408981461de43bd8653083e10840478111125207fc0448121009a110c3278641083610340bb81f512ee28a4018802f17922a04123844d17ea25c405c8c9b02ae48c45ba42478ef61de43be8c1f0b4a0dbc20d840d181605643058d0b02d21ecc45d88590b121c6c8db8cff16ea4af41ad40a3811e1dec3bc877d183e1084327841b02ee25dc2d2836f018a1de43bd8653083e10840478111125214fc18381ff0112005c09088ad0efa307c206816502da47c43dd88711112028c33686770cf248845e48a810f021ad436d8c5d048e46fc17742478d6a1de43bd8653083e108408889290c8225c48e48524814703143bc877b0ca6107c210808f022224a429f83070112005c02688ad0ede316c37289fd08f20d1a047c089024208243bd87790efa307c062802d011e2c44051805300a22a044bb867906da091c0fe85a507b205b2051c08f009a11ec3178b11005a022400b8121115a1dec3bc877d183e03143b7841f081a24a40ff80a30cf22a0402a824d12ee0fe46b9836f0b4a05b48f88cbd0f760d1c438888906021b821fcc7790ef6023c3be8c1f018a028c33c8a8100aa25dc126892903fe013423d862f162200b40448017024222b43b7841f081a1c7c38e816d23e21eec3db8871113622243d58101068e1b8435a82f116520b341658d6d237e357a1a3c0770ef61de432986490d22200c27589c700f62f92051c7790ef624a40ff808f009a) (ReplayFast.packedGroup 6 0x1af45c747e58efe1df43bc8af515fe2bec57c8ae50e161aec6fd47e3869e33da3dec77f0efa1ef45b78b4f0cf22d423eacb5306960d3c67847cb9a7e047c6d947bd8efe1df45228a470cee29023ddca6b14da19dc52b47b78efa1de43cc8a7e8f6b341c08e8da882ef1df43bc81768e1f379c67f8da30eba4afa0bbc1770e1e1c2c3848aea8e1f1de43be817703321c3c58f47b385121ab207dc41b081a0d5407d81988f6319dc53847af983229e433e8bc08f5b2d1c3988b4a8f571cdc39a80468f2737c427a8dca8f231dec1988b850e622e0238fc6bb11ee02e44f3471d95121aec54346e398f60a3c6b643d78ef22b4432984930c92139c3bf8abf159a2a1c35e872486871cc4559426f8926192420a842103960d0c32984e70efe1dec320840d074e175438f826f0dc60f5c48489a9170625745c243d789260f5c2e085ee8dc71dfc3bd86e284df1c7c32984930c92139c3bd826f0f222c3c399871c8e3f124c32486410baa1dec38f83d70bde1704317471f8926192432085d50ca6139c38f871c8f23124c1eb83990bdd1e06231842a8edf32341478df08e4b323425a8df08e3f2aac39b8ac08e3b124c32486410baa194c2738c951a7e37dc8c8828f155606344ec46e3972226ac5ca895d12150f5e1eb8d308c5f2ab43998ad88bdf325425a8df68bc71b1435f80c48ac702e405d89e489df2f5c5e98695158110d6198877f0ef62f2c35d8abf0d2a2f321fcc4dd0d550fde5808bb30d7a2eba030c9e11221017e030800100bd0f660fd812f06d605b20d9c16d08e206cc3de43b58626043a0bbcaef23522c72021c04302ed0d1e2a09242865b15242f58656848f1ddc37141dd840a07d20e6c551021d051610181cc82730ee43a64131801e25b2051c5a90c36150c32b40a183f60ebc0c381b6813b16640ac81688117005c10d408983fe01ec2f281ba80ff07ec1da8079037501f61b785a50c7227140b4404d8b5a05d2023c7790ef6011c4bb926f009a01f400f807f00da1f1a023c04d00fa007c03f806d01121f1c026807d003e01fc036804719b6001c0068a248113011c3bd87790842193c3248415024215ec04581cd03b901f63bc877b0ca6107c2108089022624a40ff80470efa307c3b7864f083605dc4bb836f0b4a4884336807d113622643db8725013a2f240188c5102da048453d409d8ef21dec210841b0c9e05dc4bb8653083e02240898929008e48843be877f0d0e1de43bd8653083e108404481131252011c20d864f02ee25dc910848d009a009c3be8c1f0ede16941b7866d00fa226c44c872500fe01b4050809d000d0286013841f0836103413082db06ae08d204ec77b0ef21df460f8215236a26fa03ec7790ef6194c20f84210112044c4948047244219b4062853f060e07fc02680b50ede193c32487ab11060404492929d006200bc3488bc9150213ac2468be500fa009c5f18213068d0226026807f00da02240038047242d01fe023804d0efe1df43bd87790ca6193c03f801f004e0fda03fc07f0112465c026408b8112013403191990ef61de432780470c9215ec6008089009a018c2108653083605e44bb808b138e04bc0038cd11876009c2468cd308ca2f22045c41b0ef21dec32780470c9215ec600877d183e028c37e8b45084205e44bb81310112013403180770ca6001c0138815091a2f2494f80a115c624a404e808a81471de43bd84210836193c0bc897718c2336c0b38d0a8113011c0048013002204c203fc0470ef61de420f8415011201fc006800b056a28945718d55191e0a2c6c6407f8c92194c023807f09c601340379199011101fe0268089003e1dec3bc84210c92107c20a8be524ba0aec5718139028a01fc00689c724c2072a047cde7058e35aa044c77b0ef21dfc2108653083e10540898929011201f435582ba80fb1de43bd8be515c601f409c40898ca6107c2108113008e01343bd877f0c9e192420a840d09c613ac0378089004e1444073926b05d6115c24892bd071502263bc877b0ca61ed4023c04d016a1dec3bc80c50efe1df43b784210ca6193c324841f08361054023866d026e023c044806300d601b403781cb138e07ec123811312520c1c29f83430d224a7444488710f5e0404492807b17ca0cb4051817912ee00c40978bc9248a3002196c7790ef61924026808f011201ac20a842100c6072c4e38653083e1df43bf804700da01bc1238113125203140fd80b50ede19b41a18691253a222443887af124a01e4571807b17ca04dc327832d0d0e4914908814e8687194c324841f082a0aec2738150865b27f40234247890e1a12051c04d011e02240318c6d19b61dec3bc864900d6105421081cb138e01b402381370efa307c329864f083e106c0898179187624a44bb802f006201ec03c8a8117922f945719245242226fa047c77b0ef21df460f84210ca6193c324841f083610540078015003600640e68113068605e44e38929168a25dc0968cdb18761bf40188c01086a2f22044c04d0ef61de4210864f08361054003801f004a05dc4bb808f067a13bc0448b45065233c40b38c4c811f0484044c7790ef6108420d804d0c9e007c0bb8977004a011c09b866d0efa307c320840d06a62dd4044815b11ad02262d2836f03fa1dbc0b48cf119d21eec1a58871113e1c8a023c77b0ef21df460f80c50ca6)) (q (ReplayFast.packedGroup 6 0x269e03281bd034d22ee25a8496915f1b4c36c869e914b004c93448a38646083a44dc1bd112700440a7488f8dc222365af886884df09b413741b38b4606ca443c1fb245921f60fd922a90ef07ec92c471f8d8a1c7a03ec1fd00f921c61ba92308c67167c31945878bc2161a432c68d13b1218603989a687b3167c1ec40438702010a42cc859018902760fe809c82731dcc09c419d8d1a067240fc77713611cbe3be872e8e471dd439147218eea1c820dcc1fb037106de0fd81b6836b07ec0da41bb83f606ea3b1c7710ec51d963b8876481fb07fc07e410383fe040a07fc1ff01fd1b763bb86dc8dcb1ddc372416d83fa05b20b4c1fd02d105ae0fe816a8e971dcc3a5474d8ee61d32370c7770dc1203e40f880e8f93207c3e4483790e22182408c871106d1f4e43887d28f4720443d1479790221e5a3d0c8650f41212644388488fef221c3fb485b9136216a428c89b10a120ce44d883290bf22bc42f485d917621721b8c87d06e121ce43e888e90db224c43b479d91261e723cac8a50f2921ae451888c8c7321cc31c486990da18e2433c86b0c71206e43486389033219c31c44039036100a404c81908050dc640483709017202c1b841e383f2078a0f2c1f903c904060ff810083bb187c0ee43478c2a0d1a1dac2070769073610381cc8c530054314404d840a0132492c1ff124902862ee80a094f71ddc94e4a798b5e491253bc37b24ad29ce2a4924894e3004c8f24a6f86f6482a536c01723fd29562f18bec8227081c089410d840e0432085c2070215044610381108393080c0e4410f840e043a0e3c203038d072e10181ca83eb08040fa41f1840207c237ac77f0de91bce3bf86f2948f1ddc8c24179840a05e20bac20502e91cb63be872c8e571df439547298efa1ca2393c77d0e4d07be10081ee83e708040f9476d8ef21db23b5c7790ed51da63bc87688eb31dec3ac47578ef61d5a3aac77b0ea91d4e3bd8752946f019c51b4a458792489a507c0750955279e3468d7e903b100c31c92331039204e40984029243100c40f881c8a53146c013845a8a47018c08280ac85e714a431f852285db0bb420482f2915312c421547cb8ef637f46a98df11b7637e466c873f0aca0cbc59e468d9152279c3bf877b0ef210843298641083e1f2c50785270d1a32bc6e78dd51ba61d74023882914d604446e8873f1b961aac8e484dd0fe62954490468d883610341ab88a90f96291403a86410ca6279c5078527094e107c95e8a47082a10344d383a5050a0afc26680a5050e1a343f080068d1b22a43bf877d0ca6193c346823300421232535c8291591291620d840d06ae19044f38a0f0c9e163c3318a358c82194c2938dfb19761fcc4424a0f8f96106c206835714291f2e4f3880513ce194c320841f082a103451a80750f96149c17889a7141d1f2e5228a3514d6174c3ea87ca94d7193c320858f146a01d425488a90efe1df4327855d0d0a1a1c922801f250d298e44285e302ed27d64fa8d7094b721fc3fdc8bb0ff528d632989e70c82147c3278a350b1e103420d835511421f54442819909ea1d746f14a59857e0a0a523c77f0efa194c32784cb0d0a20a42464a4593ce29063358d70915322a44f38a3b9b9e28e632c8dc8946b279c3da436980da0da24e2c41b081a0d5a442c9c50efa1de444248a98cc628d2421c73b1152210a51bc2a7050928d64f38de713ce196c6fd4a258092038a50ac2db004a08d23f6c67b0fd9284e39f8de893f712b424b49f59b520d2c6fd49e7a312279c6b386671aed279e33586691ba525c64b88798920727d405c890293b335fc6c284631af9271e50a80b71241247e50980b7123d27163be8779138a2c8c0cc49c58e121c545ae49c38efa1dec5e28731177926fe33c8a60920b27ec05c89049353282405c89148f771dfc3dd89a90cfa19e45d749a98efe1df45f5867b176125c64b887b0934f174c25548a790fa229a4b8c7150f7925b63be87791ad635dc4d3897112d9269e3bf877d146a2c5433c8b1292e31dfc3be87090d762c824b6c0c5164e19e451e47e587f61f92488c021000d22164428be8902f1df440b47bb8efe1df43dd4835882a10341d347f38fe624446e74817902e20d451d867714652576539867714b5201e3bf877b16261a5458b480390060b141668d8a9007201c6af47b18efa1ec44014917851a09d23f9c4fd0a0237123f1c7e31acd1ede48180b713e91ec63be87b70fe61ec2488c4f71bb9200e3db8bb90cf22962387c40d08360d543ea88030f7a1c3a483c00b0af523de3be8779018a305433c8a76902b205466048f18efe1dec0628c0f0e662e4246bc77f0ef20fda456cd2f1bb2170424d48178efe1df440b48039af237bc3de88031b6522866d7811d1a192016206841b06aa373c6ea8dd31ace20146ce47cb881a106c1aa819923a61d743e548999bf61614683488596b21c2c5f348598efe1df4601870b16c91ede3bf87b690a713b416086d48fab1f546748b53069a358a423c7990efe1df43d787330fda2e6433e8b7a8f5f1dfc3be877b0f5d1ede53787f3176d1e663be8779018a1e643db867b178d1fd63bf877d0fe920d633c867b1609205e5908a390cfa2c0a40ac40d08360d5465d8ca5197e32ac402c75d25691c3e3878dec90070d2468847f5963a28dc33c8b1a8fcf178c3bf87791716) (q (ReplayFast.packedGroup 6 0x2bc620f840d004e00a41784aef895a10aa576c02308b12ba601187c694a30a9c0338282949719643328def257a35e251ecb0104e91f9610587dd0fca1f6a4fcc289197906463bf877b0ca6193c32484e30322340c35949c594f626bc492495b96be1f1204ac06b0342025407148a18cb619646fd47e5a34a464c24d87b58f5609d207dc7b507f203ea38fc2b50d83006c00343f98d821ae406240fb87f234643be87790fca2c9c062871f07f2107c20d80fb1b7e04dc4ad8dec81f71df43bc87e5164e031438f83f9083e106c450813701f6256e33c8677147a30bc58348a19aca106c2068355256a365a40ac6651aed1f9620d840d06a61ed43bf877d0ef61f545778af111421d740bb855719a6271238fc7b50efe1dec35686ab07f2079c329864f0c82106c20687e5004e008c0148a4b03ea47dc1ab87d5102a066438f89f912b62b9c292849d08a615724adc1990c9e106c01191f7004e190420681f500521dfc1668b5b0d7a33a4229895b16c927e6206841b06ae1f540cc877f0aae156452887b7059a1af4674895b92b605644fc4a5183321dec5788aed02ee1cc470149c596c21af4574490795f22bd23f2c907237e29443bd877f0d5633dc21286ad07f2079c4e282130fc92be63bf877915f22bfa3f2ccf10ca6193c3f2824d257a12423f2c40d08360d546768415081a0e8c43087e4938b10542068907237e0e8c528877b0efe1aac67b842503ce194c327841b252a08c41aa870f092200340038073093e1f92483c77b0efe1aac67b84d3084a1ab41fc81e7083e105420682b500ea0a1c4e28c6d1a1a4a541d285d310c2001c38786530c9e19242268491120e15725a1c23106a929463bd877f0d5633dc26987b50d5a0fe45a18cd114a20a8c4e28d0c94a3294468cc9c518d93346037851101ce4acc22b4b4384624a5467b877b0efe1aac26987b50d5a0fe40f3841b081a0d545a191bf0faa33425a1c77d0ef2107c20d8415081a0ad419d8075050e0e944308511102a0b346b18d411ad635e46bb8d73064e1c6c3ae8b429a1b31b43bf877d083e106c131924109021a12528c41f083610542068a5119b23572685cd930eba363a681c213001a4a542484cf7884a1dfc3bd86ad0d56194c32484e3014a4ac257cc6bb15f1337666f875d19b933c622b8ced893e001a672cdef0eba37b2668c1990efe200c5ad8511102932b601482608f6b079c3da4c878c82103407380eb147301ac0f843f983ce321c6e78a410d1a1dfc51c877b083e105495e83f90715321e51c8cad0ca6079c320851f0d1a107c20a8cd119ca4af415a871d0cc6279c6a4828b190d339633186651acd32be27e84f5195d336e3358d5c99b30b2c1638ca499a319946684cd38df23802668c3f90cc6359a1fcc77f14721dec1fc8a6a999700948e7471d8efe1de438e4cc5851209ca65ec4ad0d6532e61268caa95a31ecc13941918efe1dec3298649083e10540c84a8d856a1aca38ec5e30e3a2a322f1c5e30efe1de456686bd15a132ce03484d3094d32b664f8a3983ce28e2655c0210461235e3bf877911ae178c58186bb160d28e651c8dcf0cba379a51cc6631471327e8e4868d0efe1df43bd86530c9e107c20a86850d5a1aac343848d09a6097415a4c979482373a62dc66b1b91312664b8c5b0476312264bc239048235aa647c3310e62126263bc6cd0ed90ff60ff886910ce377c3d4810107fa05b20e3c1c703960f140a64c75803610f2638c30f0de531b6014823498cf01541c0817898c316bc2d3845498bb0c340894c5599fe33f42114c518f462112626c11b1fc9310e08e8fc0987f0f0c18484229877093410c4c37851e09ca619c54b248d30be23d8268985b16cc0ba4c2b862a1bca612c4f7092d30762a284569837093c1184c178a9a0ed2608c28f0109303e12e84810d11302e1478b2097632ec44224b75890e2dd2059c0b3000602ba602c509172d30061f482ee97ff196c8ae4bfd844a2c125fcc3790e552fd65fa80aa97ef142423e84568f07117411b928c86bb1e0c3ed435986ba101c1ac4bf587920ada5f9c47908792fbe7de811d216d2fb63f88b11a3b246942158b11092d2fae1c1872a97d3199c32d90ca97cf09541184be38a961bca5efc5450de52f66204841705ae09441ab822e979b102420b835697930b5c5e3c25104612ef60d182030382195a5dcc48309cd2ede0148b6e885311742144bb5885602145d9c7a310552ec63c38272975f003c23d843e973b0dbc40e4b9788ea115a5c7c47908ad2e2e00c843a970f08e41054b83859609ca5bac00f087d296e52d82ce96e7199c33090cc96e31f4c2014b6f88f211625b6c015087e10f42d385f10cad2dae344868507062d8e2d5872a96bb0c9c1074b59801601725a9c1bf00392d461628272969f29fc3b24b47846a08c40f48b4586ea0d5a5a0c8690b0611c259dc54d02212cd62dc814c965f0cdc10e4b2585ae09241184b23896a2c860788084963f151418c9246963b08dc1054b1b85ce08c2582c23504660b0411b8b04962b0b041394b1188ba13b422b4b0584e62c068e1820a95931f743f88ac895f712c4572d19d092d2b8e14684b115ba125a570c82510da1a8256ec83b108a1f5c56cc7871593082c560c273151308dc1608230950301948dc4a7f90de22fa4ecc28f096a1a824d8c01b0439) (ReplayFast.packedGroup 6 0x12b420f840d05de1904292841b082a1c7415b891f0cf2361409b92bd19b6279a48fc80305964af46c24865895a1dfc3be8d8b197619e424b880310761f5c43a88651bce4af43438b1d1aa52196329864901f6138425686410a4a1a7c4328cbb0efa194c320841f081a1eec23d81110cde07d448f443581f6194c324841f082a0aec27383d7100e10d464682cb18f910d625a828f086a362a546c65d10ca1dfc3bc86cf10ca194c3208521144e2a32432c65d10c91a663bf877b0d312bc62588ad08d331a5c34c8bc095a31dfc3bd8ba70d2a2eaa546c65f1acd0ece1d98d0c94fb00a422c4a758542004c10c47bb8cda19c43dd4a53900632ea511cda1023a33ea4e0c4ad0e9e19ca3f6c0fb083e106c20a840d1bee35641468d928f5f49f43d78d43051e31e23d7c28d052231f23a2c021001a093402e4743801a30ea338c41f083619c2339cde309623702338c45700464b1a1d9c45d0ce2031435987af0e661cc43a18745076619cc3f64853804e115a423c0fb0ca6192421f8439002a139a3f6c0c501f61dfc3be86530c9219046068b9917b617540cd819f09ce13840bd89c1144601dc00a843f07be18440dc85750aaa1efc9378c0309e625bc0ac81e287671acc3d7873f0ce20314398845d01f61dfc3be84ad0d3219cc6068adb0766293c21e43b38efe1df42ac83b317f51ed63ae8df88f5f19c43bf877d0ef619cc60c471f83c615ac31c46b381f6196c6fa44f9832210f21c5c7b50efe1de413988530935064620f841b09f103ee3bf877b0ca6192407d8b5b03221174359838b1bb21c7c6f186ab0d5a0a9c13c84e31a321e643d788470e661fb24fcc39504ed1c7e5ad838b1b061acc53a8dd887170e2c359871f114322846c2471f9a060e2e1c589f90e3d29368ea84968f5f11743be877b0f5e19ec33b8a7c947737bc4fec6591bf91c7e0c8845d01f649ac578845687171acc38f89fd24d60e2c51d48658cb2373a1c5c71f0d1a27f493586b3032211745ad838b1246111427a846308ce36ec62f8cf709ba107c346819108ba1dfc3bd864f0c82105435682b5049a163c3d8438b81f60b043bf877b149a1c7c4fe868d0d66064422e877f0ef6107c20a88651b0a33dc26e846718961eec126838a93fb2d6c493c6530c82147c51385208e3f1a34359819101f60b043bf877b083e105420682eb05d249ac92e80df0d5a13b406c84ad051219e443284dd0e3d1ace0c8845d13f9064607d877f0efa1dec20f8415081a064435981370d0a1a3435686ab09ba10cc15a92bd05d60ba4493926a91ef0cbc10646b3976203ec3bf877b1bd21acc47b827b0d5923de5d88de916b637646c288f724d627e692e84ed095a2b4424b48f797621acc07d841f081a0bbc0358cfe8d672d6c5d88dd901f60b043bf877b0d661a3469b8d8524ba294c35646b3832203ec359926b15e2115c47b80068d672ec435991bf1a9e49743bf877b0d5a0a2425684ed13f220ec3eb820f064e368a4fccb5b092e3762359cbb116b637640c880fb1b0a498c35984ed13f21f6c546800695a303ec160877f0ef621143c38ad0951b006c00a80191a9e322466a87b38516497a359c0fb24c606443bf877b083e105422b80070036499c2198a8c83232ec407d841f081a34843d98d851a7e498c69584ed24d6115c1778191232e2d6c6ec8db701f60b043bf877b0ca6192464484e309661acc5f68cc499ff34bc08d8cfe93f303ec160877f0ef6464c41f827313f2125a69fcbb10f6634ac69bcb5b09da49ac4914d2b976234843d98d8516b6376407d82c10efe1dec526c6ad14a61aaa3d9c77f0efa1dec329864f0d0e1a1411b87b314d6123412e925d0d5a12b41448a4d251a35043358d48949b29ac6da866b1ac91ece92e84ad0efa1dfc34380fb1a42293411292bd24c61dec6958d7d1a8e1ecc5824d2b8efa1dfc3438a4d257a08dc3bd87b301f60b0469591db04e534ae9468d429a432d6c3bf877b0ca6192493c86ab1a3b0a9c27148a19bda228433491891ad534668df868d16b603ec3298641083e106c131826b23120b6c113847b0a4a115a686c65b1c052ec66818a758cda2d6c07d82c10efe1dec3bc88a10cb61b3c92e8de10d5a13b4529c4ad051219e65d88496832f19e40cb4a4d81f61dfc3bc841f081a0bac174851b0d9d06465ad9267032123de219925c832f065c3d588f68cf31dfc3be877b149a1eac3988b9b173e19e45294a4d8ef623c4685867914ea1ccc5264d0b8efa1dec609cc130e662e4a681c66d1142196c32f8d8f231235da67bc77f0ef6107c20a86b318ea10f400a82b499e310fc000845899d3342c6c54b7f8f561dec3bc8b7f0e622df2669cde708c6373a64fc77f0ef2107c20682eb05d214543674b5b96b6327c669865b0cba374a669cdc90cce37b25add1c916ca2d6c6dd86611b7d334693f842a96b72d943bf877d16b6117434288a096b71dfc3bd8b5b0d5922864508ded0cc2379a5adc28901f62d94578841f081a2d6c177806f0a22116c2ad84aa96b71dec3bf86ab01f62d9457891bf16b6144465ec45b0ab6283a617cc2f0cb219946b54c2fa39a35c25adc4ad083e10345ad82f11aa62d84215865b1056379c8e58b1d25292d963bf87790a1e1b3a5b0d1891bf52d6e32c86611bda12b494a8237164f4a346ab4af9914e1fba57ac3570465)))) (q (q (ReplayFast.packedGroup 6 0x9434392bd0f8225946538227056e13dc0c984351b16247c056419982ee00a40138ca50ca6107c01181110c8210340fa877f0efa106c1ad8d770332114c22886850ce235ac1d987bb0f321ef438589a8833305dc0148d77083610341ad8027194a288c3bf877d03321a1c1fc844f110a13f40f3d26b1ae106660bb80291aee106c206835b004e32940118a230efe1de420f82690f8222143f084fd0daa35c20bbca2301f61dfc3be87790ca619240f386870d0a1ec40138137089e11444b287e109c21b540bb8cbf1bea37ec94182cd09fa2c220bbc41b081a087c1ad877f0ef21b5432081f5110a05dc5318d0719760d3c0cc87b68f630674163c66b13cd079e0ce81e70d1a2a346c241e78ca6107c01180270222079c22784510cbe0b1a0ccc1990efa13f4482870924d637ea163c41b081a087c1ad864103ea1df420f8415196e31546f68885069e066448187091209079e20f841b043e008c134819d081a0d6c45087d50f7906763bf8779083e106c206826d058e06749318023004e079c3b786d50f82114c90d826906b60fe41628cb712e232fa1fccd6b12e235da0f3c19d004609b493182c703ce0a24511877f0ef2107c20d82730fe247641fc87b11ad609a43f18817089e1b544b68d708f6303ec6b6877f0efa1a1409b845d115235921fcc26d033a498c3bf87790da2463a0cec2c704da107c20687b111ba0b1c0f382890efe1de4368880514461fd432986410a3e21940ce866b07f235c2432c77f0ef60f5c58b480594461dfc3bc84ed0daa201427a8a408feb03ec6e580fb0cd635b23d8c2c7144609b43bf87790ca6190420f840d05d214840c9876f192e32bc58986b716310f5e33c869316250b1e1368415083e03ec0f382b70512288c329864f0052008401292bd151a37242478cb71bca13dc11482c10cf212b42588c751b6d08a65468dc9144632dc27b80fb1bca194c327848f0c8214840c98de711ae247c63a813a83cf000407d86530c820f5c0f382c700522a34290822904324af41138cb71bca064c3f98de70596201a114c2c700522a340f383d70efe1df432786410f1e1a1c11482270b1e064c32986410a4221645318a34858f079c1eb826d0efe1df43bc841f0836103417482c70afa1ec43fa86870f1e2a341ad885902ee25c43b7844f0da9216607d8c4a8feb1dfc3be841f0836308413047b1858e15f413681e7083e103417483d70002001407d877f0ef2194c324841b04321ec4011811104d20d6c09b87c109c21b54056876f02ee28aa3d8c1e704da107c20682e903261dbc163857d08360d544e442c7858e079c1eb877f0efa1ec4546886512ea1e3a3d8c26d083e1034174877f0ef2008c63c88650fc61dbc36a845324361ec23f1c81708a21fd23b7c26d19b2294a163c26d03ce107c20682e907ae00040028a2301f61dfc3be87790ca6192420d82190fc6008c08882690d0a04dc3e0845109c21b540568c810ede1b8c1638b0a8fc7000410c826d03ce107c20682e903261f8c12e8c2e8fc700ac0f3c3d70c9e1904012802703ce163c49e8667083610341ad885901f61dec6e587e30d2a2da2432c77f0efa107c20d898b0f1d079e20d840d004a15f41ad80270ca6190443289c903ce147c0ce8899058e298c6bb41e790ca079a515c0fb1bea0a3c64849c982ee24f66bb866b1ba52196012840d04da107c46e43d784da107c20683d7004a219446ec2eb01be49aa432c3d7004e0094329864103ce147c38e8c968e4b19ac6e743d78002219410c826d000a288c07d877f0ef2194c324841f08360f5c01492630046044413481370f82138436a871d015a32ec401872515092196136877f0efa219446e83d7194200a4931802318f235046238687058a353c11e8a2a91bb1dfc3be841f08360094013801f151a09843438d4e90cb1dfc3be841f083621940128027003e2a34130868718b635aa432c26d0efe1df4329864f0c82107c20d840d07ae00a4931802318f247dc0fa81110d0e312449e89c911ba28ac05b815319350f5e13686530c82148493586530c8214845468001000a288c07d841f081a33ec1778cbb1be2379c3f9896507ae21940564d31851a2c125ddc731177534be329864f00a64acc8e7848c937b2e540bf89bc9a57107c20d800924ce09ac3cc4d218b820e648eb4d19a4d234c2339c0fb0ce637da689ccdb17b51e463bd833117ae1ccc3c846978d2e18ba277c77f0ef613ba645c28f0cf1320620f841b082a103464584b5190212c4645c0fb1b7212cc6454d0d89624a3267fc067015933ee3298641083e103429282ef0e39148e004852299ef125c8d287dc958b03ec6a8877d0ef61ebc645820b09661f745638ac523b21be42174cdb8efa1dec5f086951589335607d8df3051a3632662d22f10cd32b66a684f51a913236014823298fb01940de80b098f3107c20d802319591e3e07d878f1bc9312e6fa828d1aad3066436869e868703ec3bd841f082a1034254807300d201d41d382bb0c5e1eac1a14c0d818a1a4c0234a13818a011c36d8a129807007c9304bfb80e6174c2544bb1851a4a325d5c73114052e9e03a828496b709b407d87ed073234c41468d12920f01d414347e78fce241a555c69315552c7603484cd094d247e32c8653083e103417786410a4a247c1fc8806923f194c32480fb09c2) (ReplayFast.packedGroup 6 0x2b1406b8415083e03ec6fa86691ada4af415b877d0ef2077c0cc8aa50e0e2a820ccc0fb1aa2288c06b808f026e1dfc3be86851b0e36e422e8687046e05dc32486411be6077c10687dd23b210b42b28cd700221e2c0cb81990baa2d6c2e08b3083bf03ec6f98d51064e36920c9c0fb1bea46243348d6c81af035c68180d7114105460bb800681b305dc0ef40d781ae196c51180d90b8209b407d877b0ca6192420f84151a76064c0a884e7057628ac1988731158d054651180d90b82035c32d8d3b02ee107c20d92690012004c1358150833303ec68c419782ee079a0a8c26d01ae03642dd83b302ee1dfc3bd8415081a065c1d38065000e499c69589c30e6226fc5e040d981ae192432080d90baa06640a84193944605dc07d8192833305dc51180fb0cb6064e6fa84b525062a04648415181f60ecc5118177093220ec41088750cb637d42158dff1b7e1cfc54089d91921036606b80fb0efe1df4329864901b213840a88bd50cde2f4a0a8c0d901ae288c35984b10cb636fa06cc26d082a10341d1841f0ca6023c0cc84ad0e9e0364089826d082a03ec15d80d70ef619240cb88f1032211042ba814502a21a5c0c941e7882a10343c6419984da05dc07d841f082a10340c9819909de1e440f382ba833303ec329864909ce03660cc80d704da05dc20a840d01b2079e54083a68333035c3be8779018a19bc60a41938d66035a06cc8f10cde342a06bc0d709da03ec6f2877f0ef237a439f804719ca1b3c6f340d781f63794511817701ae125c45684b1096a36dc5408c8881af21143c3883b10d603ec6f2877d0ef637b406c80d71bd21cfc023870717e1036607d8de514461dfc3be877b0ca619242708db709620cc43838be117b61ccc34a827481af023c6f680fb1bca1df43bd8de90e7e011c3838711180e1c04226855f108d023e06b8a8d18b6035c10f868d0efe1de420f840d011e0bac0ce8198811f19040c9808f01b21a3441a865303ce1ad428f83fb0fcd079e06b877f0ef2066427686d50e49066606b80fb03ce06643358dca83cf035c3358dd48333288c06b8193011e036416386490c82175434688350ef619ac69283990b822e5447886950d2647ea047c68d082a107c07d82b701ae087c5468a230efe1df43298649083602d40f3808f0d0e1a140cc8261005a121c270852319021ebc54288e706622b0c17d86bd0a7e091c4d78100811f079c3468415083e03ec15b8a8d0efe1de46c2878f011e13b436a8922811f035c54680fb1bca1a346c2821f14461dfc3bc82290da2023a114ca8b0cf1079e06b8a8d1446079c62d80fb0efe1df4343866b046e372c4f38d491baa0a343f241e781ae087c20f868d081a0bac3bf8779033b13b436741998efe1df420f841b0d0e1a1402982608327035c51186530c8214849358193058e1a3410f841f081a0ba407d877f0ef61dbc3358b13162e372c34a83d68327288c65787f31975036603581770efe1df4329864f0d0e1a1412e86c10919035e32986410326148428f8a270efe1df40cc86850d0e194c32081930a421a340bb8a2301f6193c20f841b082a10346ae819d04ba34bc24691cf0036001c15d80d701b201ac137419983262a344938d6a83272a340cc8d6b03ce0bd411480fb151a37943468d8514461dfc329864f0c92107c20a84e1091636dc2588331157e19e45e58ba505760b0435e8cd3027646ac0c9422985ea079c07d8a8d1bca1a346c2817714461dfc3bd86530c92107c20a8229056e2b3c5668693157e19e427382c10bc6473c0c98de685eb2a346e48a230efe1de449184f70daa0b9c65b422983ce1a340bb80fb083e1054206801b045230ec65c82bb239e0bd2114c01b151a37243468d8502ee288c07d86530c9e1924247843d095a139c8e78cb7045213dc160867883cf03ec5468de50d1a36140bb841f081a0a243c7828f1912004c61d81e7239e08a417ad26b05dd079e329864f091e03ec5468de5144619242708db702762bc20ccc68d02ee288c07d877f0efa194c327841f0836105420686870d0a06646ae819d04ba12340f386e3239e359c07d8d6d0d1a107c20682e9194a064c27b8803100d079e0cc8d6701f635b4206841b082a107c3468d5d1446079c1748ca5032613dc401886483cf066451180fb1ada079c25a8c7b0efa1dfc343840d0836105420f868d1aba067412e86530d0a193c2468177239d079e0cc8d670efe103420d8415083e1a346ae877903ce0b0436a86631ae1079e511867909ea079a0cec0fb1ada1dfc3be868508ba1a1c11b841f08363504130828d090e34346b24199a4d61a3420a841f01f64af415b877f0efa1a1c0bb8a23033206743c982f5195a0a345fe871c85eb06743f980fb14461e4c3bf877d0d0a117441492bd03321a1c11b817718be354c65d828d04162c143ec82250f2a00e40778c86833b1dfc3be92bd0332288c3468415083e03ec15b8687046e1dec0ce8df11aa60a345668acf04161a4c67b419d9446066407d819d0cc6372a0ceca6b084a4af43be877f0d0e08dc346819d0fb6198c6a4828d0415067620a841f01f60adc8c9883f092e126c25a84af033a1eac3f685e304e5067613b827505ea2954146921e83331a344f386631b1505de51180fb0efe1df420f841b082a10340028001033a05dc0cc868d151a279c6c38d5d1b0a)) (q (ReplayFast.packedGroup 6 0x105420680d7074602b407d877d0ef204dc6c38da51be637d41ca871b174104de02380c50db61cfc6fc40d78d1a023c06b8511004e32f206bc1370d1a035c04780750efe1df420f841b082a10341788283050e0e944308bfb033a001c91d80230d0a09a438741378d1a00a40cb841b081a0d5c119868d011e01d4003819101ae02b407d877f0efa193c324841f083610542068cbd07f60cf42bd84210012004c13587cb0d0a11342ae85d3093a0e940f3875d1bfe36bc69d8397026d10863468191011e03ec3298649083e105420684eb17f60e945d38213057d0fee047807501f6194c324841f082a103400b8011057e13ac1428bfb07490fe63ae8dae876726f450f435d967a255c09789a0845306044d641df8eba37d20cec0fb149e194c32480a509d5065e07d868d01ae077c6f8419395fa2bfc3988af682ef0d741074151a3b2224209bc73f008e1dfc3bd86b71735036648e842c815b1dfc3be80d91baa035c51d86870efe1df406c8dd501ae28ec34284811bfa292c20f841b046e02b413040d796ca023a056c0d91baa035c07d8df70efe1df43428137257a11746e08d5b0fda082c94687dd095a12ec8ec8c95085a02b470040d981ae364c3bf877d0ef2197433586631bde35e46fe8687257a356c3f686d1044a089c58240ad811e01a42af81371b821dfc3be86870842193c2b28cdf0022001c013896518f2010c05682110299035e047868d16ca37f43308e02811f023c06b8d10811f036425682290326035c0478a2301f6193c20d86730bde270400a91f718ca11040cb877f0efa1dec4b7869312e503661148a230326035c07d877f0efa1de4329864901b213846e081e717b6054422e842b104a20fc35b8497033a37f20a8c0d70efe1df43428ba9076637ba06cc0d90452064c06b808f02ee288c07d877f0efa1dec32986490c82103409b8def0766054422b8ba9178a2efc27684e70d2a1b6c55e8dfd0542027c28d8d93122a07d46608679016e28220a8c0d7011e04dc6f78229032603ec3bf877d0ca6192420f841502a2139c5ed8cdb0db60aec2778dfc82a3023c23d80d7026e37bc06c83f902a213bc4fe43f981ae3194327841b23ee036400d82290efa11044b4819782ce15d466f4151811e11ec0cb801b012605420cbc01b032e08a40c9817707f210d493483fa886b1dfc3be877b173e1a545cc43f981ae3194327841b23ee08a40bb877d12962ac40b38cdf0f160fea06cc22901ae023c07d877d0ca6192420f841b082a0fe425784e1026e036415b8def0fda0ecc55e847b04d610d451840d98ca6192407d84e1002a0362277c0d72312197c6bc44af8452064c06b808f0efe1df43bd8bdb17c21a546ad84af0d0e1a1409b823708ba4a346e044af81ae105420f80fb032608a43bf877d17b6336c15b8d5b0ef62f8434a808f095e1d3c6e08def07661b6c9468dfd047646246bc44af883e08a43be80d7083609ac53284359bde31941208d5a87f3064c07d877f0efa194c324841f082a139c15f8d12832304dc0c843d7930e055c498438b92fa0564496435b936a28340bf8b80866325e44ee818713ad08a606b82290e0e380a17ac115036d0b1e0dc826f924a377c3e2422981ae08a4137871b1c0109be04786530c9203ec0c981e709c204dc06b8dee8453035c701419381ae03ec6fb40d781f6035c0c981df8cc237d206bc1df0326194c32480fb011e035c09b84e103ce1d7440a41df8326194c32480fb011e035c09b84e103ce1d7495e81df1aad079e606833083bf035c04781370efe1df4342845d0d0e08dc0ef92831b7e2ec46c741df8452035c95e81930ca6192407d808f026e13840ef92830efe0cc4277879117a609e435e8b0c83bf077c3bf877d01ae1a1422e8687046e023c09b8a2303ce12d45938dbe83bf08a4329864901f6023c06b813709c20a440f381de8453064c329864901f6023c06b813709c21dfc3bd928306621cc435b8bdc83cf064c329864901f6023c06b813709c21dfc3be868508ba1a1c11b81770c8217540388007250636fc6488011066210ac66e882b239623dc6ff41df85121dfc3bd918d09dd064e04780d70efe1df434286870902107c20d81df04c208a45b08a23032609bc258822903be194c32480fb011e035c09b84e10ef6107c20a82b703ce2b1c42c82291b1d09be11480d7011e04dc6df42298efa1dfc06b8687083e1a1404784810836077c1308193046e04dc5118177045236ec6a391891afa0a3410587db15ba464c1c542298efa035c04781930ca6192407d813709c2288c3bd84b1066208a40f3c0d703be1df43bf8687083e1a14047848108360984511819309621cfc3bf877d0d0a117434382371aaa37e4946918919a9077e0c980d7257a077c0f3826f0e7e19a46b9426f8ca6192407d808f01ae04dc2708a2309620cc43be877b04531c1c5f041e781ae023c09b86691ac9077e06b808f026e36fc51180d70cda023c09b877f0efa1a14343823708ba194c32480fb09c2064c0ef808f01ae1dfc3be86850902318a0efc4b11152208c4128795107e00ec01c8c8f0efe1df43bd8bdd17c20dbc2d2853f060e1c8c123819996be22720c9c0fb01ae37c46fa81930cd235b495e89b7082a107c07d80d7011e37d43348d6d257a0adc51181370efe1df46dc86530c92138434382371be6) (q (ReplayFast.packedGroup 6 0xaa615482ad01ad22460378511094d1bde37b8c1d248d2216014879908b616a424845e3861e178c3c9879890cb009458d48598a2a129a423c10b164a09241898001043120d6010800d049a1d0c65c8b2504360b943a28046807308dc01c4829849a00340108c1b04361d0c40bc23307d20dcc0234745804200343a2837d04351d1602b81cd0e892016000821a842b000410a82308f970a64402427b84f60b4413c87ca902b0a14143829f0532201e16c80d684f7093c0018005043209ec60d4779849e0dfc1bc87790435201614f824f04f2306c117800107c2086c1b980d68f97093c14182850ef6085c16c83730f950d0615083408f5715142f1828305320a8c923434185060a141a087aa90070c3406a810e8feb0a8415184ea8fe7185c3b547ed87e20f9c48347e787d20f84483470f87e21c3a3f2c3c10509170e40c885d0b85106e310841a8fc718841f3876a8fc31b3c36b830f248d1f5622b845b0393184c0e447bb85461ac23d5c013054229d43d587bb04391f2e1dd80d68f8301c414247bd800a00041428283043208743d883bb0f791eee1dd87ba8f7b0f8c3ddc30b01ad1ede2fc81448f6b17d40a247b1843a0dec10c47a38f4621ea3d7c46b08551eae150801314ea0dec10e47998052115a3cbc0f100711e4e2a786f48f230034126877c8f1f009417382348f1b444c23291068eff17c407d477d84320f0c10d477b849e08643bcc00104651dbe014845a89d301d425344e589d2191c27247258f2e20aa38ec46508551c3e3108c768d6f01b416d80250d6e0da2380c287077a0a0a371c2d106320c5436dc231000a0a0a360c2dd05051ace12b8caa839316a40cb419b805208c43598286815f0a9c51b80af19fe0efc0cd801103911af6264847701f51ade11886b385060f8434cc3750ce51a5e1f5861f03e91a4e03382be8d1b0b74349868d0d2b0f940fa468d85ba1a4c27a828707d61a32349c6230c4a1b5a346c07103e519ce18883bd01ad19c62b2842c8cdf093c3454649804a192232bcce3187a194e10382050042003412680568c9f081c100864985b6038a320c3a3034118be00c81488bdf1ab435783c70a3f17dc3ab42f38bc6151437a851f05e60c6c31180e28bc71514365830f0de9148e35684f98a961bd227ac2dd050e001411a44ef8c3e07ba257c61b01f5123e36886d7163e08c221ac08500721e543cd419f87ca18640cf81f08847179c31b91ef24521d340dc83990529108630e841a883f03ac073861f07d628e220dc3ed0ed5105626584a6881b0c6c08943fb8b7205d21fcc011028d0eae2dc872c875324fc51f812f13190d0e16e8a508683019c14183e305090cfe37386d2865b02c405583130221071632281c505e315cc14ec14f02920df48fb427189be079e37386ae808f011c61f41df808e2db20cec0471779065e023832c8147011c0514191808e281209dc047190904de023924c81f7011c32b40d7808e108a062c3a9080a0eaa056c341081e0cfa047c29d0505011e06b80471b1e023c09b804716ca199c4f34047811e035c3bf8779026e1b4464f877d01f61a1c1128227257a011c0568395018a34c46a240fb808e02b41ca808f026e2d946d1865d1b390316056804701ae03ec6c383951b49011e09b808f16ca03ec0238dcb0cce37d2023c08f01ae04dc5b2804713ce199c6c740478efe1de409b86d1058202b404780c504e21fa43f78875114e04ec02386a10e7212b40c8413b87f6035c20f841501f603141a182bb0026023c03483f90efe1de409b86d1193e2d9405686530c9e10341d1819d03ce1cc40cb848b03be244409d41df96f61a4c5bb419d811e035c3bf8779026e1b4464f926b0a2a2d9405686530c9e0d1c266848b033a04ec5bf8b78818b0fec1fc808f01ae1dfc3bc81370da2327c935851516ca02b4329864f05120bc43a1848b02761a64568834703be1a545dd80c487f70fe4047813716ca035c07d841f082a0adc1a1828d0f1e19746a443438efe1de409b86d10582023c935851516ca035c0568415081a09c43f487ef10ea229c1a184ad068e1a841d18ab50e622ab21a1c08f01ae02b43bf8415081a079c1a185bb0e720e8c5558aae87f31dfc3bc81370da20b043be8687046e0fe41468b0104e10fe63bf808f01ae1de409b86d1193e4af45b28d490cce355a178c08f01ae1dfc3bc81370da2327c95e926b16ca194c327801b043230ec113848f19da13e20efc64f0ca6023c06b877f0ef204dc3688c9f257a2d9424580fb0ef6192420a840d09d6067409d83a316f9067600980211876093404f805a832f023c056801b032e11042ac8342832f023c09b926b0a2a2d9406b80ad01f61dec20f8415081a0d1c26682bb074618ba0c8c5bb068504de05680fb026e065c0c881df1be1065e3da8dfe832304dc06b8ce9015a065c1ca8415081a0e8c3bf877d0ef61cfc5cf8b9b032206746fd871b1bcd067636d8ce4832f0fe46d44191882a103406b83a3026e1dfc3bd841f08362e6c0c892bd05d60d5457e8b4b0d7a27d20c8c415081a035c1d1813719d202b407d877b083e0adc559828d10b21d746a94137826e011c06b80ad01f61df43bc841b082a10341d181911b0e36946f992a5072a4af45d0833b0df62cca0c8c047015a1cfc6ff86611bf104de05680fb026e37945098de6826f) (ReplayFast.packedGroup 6 0x80c0d280cd071e3452066c2010406069469e8d390c86102c3b5818306aa345c103865506d2327406682c1120e064c69985250eba0f744e341938e1a196c69640cd8306080410181a506aa345c1b4864308161dac51b8c731a7a10641038655083a08141ef82dd0e1a1b5c4838281050e1b442908d270546000c00286a50d4e08c40c9867904d612cc0668d1e87bb13b427e8a0f1a4d0e3e1008203034a19a469c43558402080c0d28355071e0f7c69e81830ca2190c20c84130c96102c3ab8d351a721dac395870d1a5a1c6c6098c14871f104c32587570c86102c1c7876b12150e3e1ef83550402080c0d28d3d0c86102c3b586b507ba080410181a51a6a060c614865108321fbc1c7872d0e1b1b9c368438f85f208040fb82050e620e3c1c4873512ee28a460f8605016e1c340f2473185f208040fb82051406258c5d18ba10c0a02dc1ed81e50e821c361b78b7087bb080410181a51a6a194420c875b0e6e180c398819314020f7405b81e50fa622fc8f9872b0e191fbe0c9873516510f7e1008203034a0f7a3d6c51509551c361008203034a34cc61481830d2207dc1028b95135a25845cf85dd0e361694696888f0dce2e6a1aac4130c96256c3ab890b0402080c0d28d3d0402080c0d28d1b072a34d41608651083234e4395835517462e8413b86fb0fde2004386832086ab080410181a51a72346c1ca8c290832102c3ae8d33137a32741738d1506aa0d2c3d649bd8ebe1d740c18691040207dc1018205137a1cc44d6896114022e7c2ee80b90b4a2e3444786cb173526f63838b9292bf0c1c370488f860e14fc44749298b4a2e72487c06909a612a2486c119198d242e1008203034a34f410384130c96242c3ab890c9217080410181a5121634f2486c90d0e6a1cc4487490d921a1cdc494495b8c86102c3b5490b840e242c1ca8d1a8673055c19c41838402080c0d281830eb3338408e8d1a8e6700c455446798cf22f5c39b8be489ff0dac27f4679954e1cc43998b8087bf34cc3308d38845313f4165867883b70dbc2d2925483af256c0db41d583aa1cd43998a2083ab2eac4ff41d3824206da0c1c1d3031e060a0e9c1830402080c0e9818512fd074e0c581838402080c0c189ff03a62e440ea83df07b606544e48af683ab080c0c189ab040227fc32a841d03a62e4437981d5137a0ee42f386b5040a257c4fa8b930b4a0dbc5028207121608a40fb81d7032a18443b288bf118221bc490853305f22e243658af683af195420e86f3040e242c10089ff03ee27243638af717120be4307853310390756209864b0eb1074e102818312be27d45c98a05040626ac103890b040227fc0fb84130c9627f418385a506de0ee40e981db03b207542018993141627020e9c3b90bce14fc18385a506de207431c81d703a61d2449281ad00f928161148c3093fb1d644de49c39416264c2d189c293eb194420c872a93cf08041e789d713ed26261b58303005e100c27f89931311275e3288bf89393195420e86c90de5270e018853d02da26260d681028307060c4c444ff805e0c0c27f816c93130804101818983122622114c64308161dac11449c1924a06b40b449bb937605fc50e493b82fe179c50f49338402080c102893b02fe24ca4dfc77506de16946628722936f1a0492342298402080c0ca864b08261d644db8229040227fc101817d135526de10082030e6e1ccc1d942298402080c3988229140126d644e80fa93530a2c10549a383f607fc04049a185b608c24cdc61f03e126562ca86070c71263605387b686270c4c089498b899612a24c3c2e1050d260622c854308b525f61e58309056925e62548541095525d62628bfa8877003c21d497383ba16b4203817492e315d4961496f88f62bb24b6c6250ed51e1600687848d330f8410e8699043525a62b6843e92cb00248cd4957882a185425449519aea197c6f5494b88f21a2249ec2070406104c32a864b083a1384059893d056d24fe148820a927b081c1018013015524c63328dcc925f0b74369491f840e0804013851101c9098e0118651040e1954102848b04c6017a48ac73f0aca0cbc382491384724a32467c0110155036623280d8918f469c24c4339836e078c27987be84c7106420e826b0042098a06cc651040e080c3258205122a247c00880d9119e231c19c812f0af6244a19cc91f00220ce466144ff8f5213fa19cc0d9067124b630883df03c90ce6103820111b208140a988c681b3036448f801119860474666416787721d2a06cc91f01b2004c0088205040624bc09384190826081419c895081b3247c004891501b2313c0b38cf281b3048c0018001123e004c00480d9005e0804101898102a630f2493c289041d036649384190402080c20e891d1302263c130892d044a268c0ab89310646049406c49318406266c1978d08925b080c1008981040e038c4ca80b7186a059c64c4927988a059c671492387a2100a48fcc7f023a31ba48ec12f025a036248ac015003231a408a8c6e920b11ac2318c5292070ddc11948038a8e200a47bc37b06e608ca075c01305620872074c0e9000a03aa478c4810046115a15ec6870d1216d41bf872a85730ae420882bc91bb12cc5da48d7860e14fc12348ad86ea0c2c1128268914318940fa489d8b5e169c22c48998052175430a858d08b50aae15782ab01ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ec148808693cb0cbc89a49d7862a491a4e8c3251cc527261458ac113510916523824524ea222a3c0c4bb0f01271e335866321a5270e1468ac8938343cc8328393221d26fe11a8375046126f618b89bb846208d41ba826a9373425411e90869357198c32e91488f0711ac120928c80b301643c1805693431f74107499f88ca19c24cdcc19104926667b686591ee12656331865d1ef1264e16e823489bf137c07d48b1805223c412b8cab04660bfc458498d837a05224c4c0a9167602c24c3c3c3056d25fe19d83c5029102be26980af196525ee1018207015125de08e8ed492c30f141e1896112ed24560a8891492ef10441e283c3022202a2057c615068602bc32385268e731cfc39c496d841e1a8443687da92d3111c24b42518812105c1288af492c7138419649618162153405444d187c2035a263c4c709a1257e11a8b4504610d562028411081e0d5c1358232831b257c0c6897b030e27ba0c6c18d06a9257e4cc8b31030227aa257c4ab12f212ba4adc065034d255e31d863d0af52556323864d0af5253e010823292772cac4f48159129d24de30c81ee926700844274929925227b40ab89549253058c0ad893692430fbc0fa491f8a121ba4369491d840a080c0a348b1889a22c4226868f0a8a1b2c379490b9932047465448db8b1611fc53e48b7905610ba45ac8b5023a047c76548b59da2046c77048b3823a046476248b1861e1a3a450c5ed0ea5225e0d085d4911f0b74380488d911a3bec32d8ef6911b199c32e8efe815f18541a180af0a8e149a425c6630cce3c0a424c2dd04611f5628784ab0faa129a423c7dd041920d62f485f10951010e2848bf708fa1bb4478804323ee0e14347405d82de0172414c11d1de9201e011848108b120061ca87f68ff30e5413a47f7851a471448b47ef85821b5a268c4d101f51ef60e484aa8ee747dc8fc874d8b5a11523a2c14723fa053a3a0c86d10491cc614d82d305051cbe0fe892887bb1ddc1ee429383fe0a4a38dc1ff111d076e0fe81da89ff07fc27f46e587c20d5a04ac00101290676032819c836707f40d946e183fa26fa363c52f13291af612687448d6f211c3298834815f019c05746a588ea1af20cdc19b18d9071600881c480fb1dd403e418f8a82063a33cc4cb12ad193e296889683070e0c0c140cd8b4a03320b3c5e702cd099e01289a084cb099c20b82648c9312144b4456385461ef2281c01118f913061bb8174897f1adc3c7442380da193a206c06d0c910fee16e86d687eb19a45b943f38cd22fa2021c20500850f7e1f5899a87670f244c643ab80da261a1c8c06f123d0e3e1f9896c871b0fcc45043618ca620a21adc38507550bfe2d58bf8852f154c2064295870a0fea0eac5b718cd06c611982350496092440341af8432000c142419580ea12a20c9c6e70d0d063e2a1843c8317168433b8722831317b43ab418586120ba20c1c5b10e5d04e617d824681ff008c1a340cd86de1c8a03fc0cd00fe063c03f80cd030a033403f82010406062c4bf407f840601fc4d580cd0402062203fc0cd03061a4410083df126605fc0d781d500fe0fd41c889e70326169407f838f127604e445887a9032a046c0b54195819a0f7c0bf8201040e236c49981af03aa01fc1fa81830d220e4407f893b071e04e445a89c3140e22cc5af83d113ca0f3c4fb802d005e2744456866d0d0629ec1d940ff819a0f7c499817f035e075403f89e703261694100820307aa06541e889e5079e27dc1c6820711b60ebc0c186910c8607dc32a81b1076614fc14a83310d52283403d85e5052e22244c9884b10de03fc25f84fb016a124c50886cd0a490a5e103820111b614fc321840b0cf2257a14ac53f00f20a543fc92291326220408186e5005a00bc33688ad13a106c6321840b036107561038201019a0f7c0bf88db0306080c3bb87730766287c35186a5141a02cc03d8c22835f081c10080cd07be05fc46d864308160be418389e5076606bc0d8c6c90ed906be1038201019a0f7c0bf88db060e0ecc0c1820305fe0cc43538a0d00f61a941c781d5192628dc6c883931b6101fe06683df126601fc2d289f5032501fe10080cd07be05fc499807f06c20dbc4fb89d7032501fe1038201019a0f7c0bf88db075e24cc0c186910ca207dc10186551012248491e84030fee21245af88b723de282c4e18a07084626240d8807f103a24ec2f281af0bc20d6c0b68a170d4600b421883b3092219b4149407f819a0f7c0bf820113a2281c10388db075e060c3488655083a189c28186e107661a0c37a807f071e1d340ea86c70d92158c508407f840e080406683df02fe236c1d7893303061a4410186a50d460cc45068079052e01fc48e84c08a0702d410080cd07be05fc32182030caa102c35a85031422149c2268a190c121db40ca41b183ee0f7c1d7923d0846248445b880916be377c1038201019a05fc46d81830d22190c101840b036203fc313807900f60cc41ad86a90d4e0e3c1d9874d12be075433cc6b50ed9108e1038201019a0f7c0bf88db075e060c34882030a7214fc1ad83b30d461a9c1c7833100f2108a0d8c809103a377c0d880fe87bf0334100817d13fd0a4e183853f05250f7629f888d14f50ece1008203137205fc50d4193819a064c5c9438f819a080410183b286ab05fc4cf41938402080c4dd40cd8402) (ReplayFast.packedGroup 6 0x420c841301260cf410d822700c232a408f8c9c8127080c102809281bf0af402c864b0caa1094271841300ae001410082030816037c1ed860f0e3633f408d88611a591c6e11e88f48c1f30f408d886118810bae205818500c2328c65a823d18690186103820100c1037e209841d00b20aec20c82bd00ae192c32a842509c61aa435386510e5a1a443978419083a09a421286510caa124410382010406102c10283910a0229744a189cd131e298452f88df052616942f382eb01be1ad452b860f0e351cbe209841d00b20aec00082b508320af402b82690436192c32a842509c61aa435386510e5a1244002869108160614149872f0956140421286510caa124420c82030826081419e81490aaa1152397c00509170804101841308160f6e24e83a180fe068c1d04293840e0804101820514ba250c4e6898f14c2297c46f8a330eee0c1c1b785e7077214fc1ed872f05261814307895d093a295a15ec0590c96195421284e30826107415d86a700ae000400282b50ca20af4108891d0916123491d886111b1122e32884190e561a1215ec2bd0435015e02c864b0caa1094271841d08260ad425680570402080c205848b000a0e8c0d088d88ca733bc250c11b1a35122e00684298826102c00392b709420e8403f4057883a104c15a800d00ae081c1018205123a0524537855f0852017a02bc41d08260ad4329800d05761094328820704061954102891d02920c8c537855f00ae017c011848b11ea225c6d5811d1a1123d66b0811d19cd225e41388730cca1c0c38c81931a0a04746d340938ab2052202cc0590126225c0ce82b1084a24f42e988d991b2047c48648d9999a045c68d4897814a080c10281490ab20672280c90518b211946e3406193c2018447a80bd11b10186103820100c1016604980a50a0212b4209841d056e134c35380588a03109432a864b0926138427182a70126124c131c6430402080c209864b081606741d18896833b1944321820108261954205807f033a0e9a02cc4250512190c1008655081608146a58d81122633e402c80210046007c1318d691b8606146588521067e0b146ed8501129a054c4f14059840e081402c49139a96244c9008c57084a194432a848d1b861194946823704822d12489cc571a96106420e82611ad2244c22e846b168b1a246eb45778aee15e407d4b358b622cd25a1c4b3233d2cf62d8872a967716d45fc4b33849e022a598c3170225217e2d385f301f517661e38756879312542ec881b10be171a1dac0d11685026e1e4809b076a191c0e543b581360ed2595c3e907c20a1a18dc553063513461b984d089bf137c139493b828e05342fa81ca925324a449d4a0385be280a4dac9b50a4d2ca600d821a964f01d440a4b13906a2c4a592c5450d9631c258fc07505051b6e12486da845b0094116431b8636043a36dc29905a21b6a58dc0ab0a8e033c1964b198dce2c5e35786ab079617cc3ab4b138b4e12ba2f4c5e90b4e184c07d4b1189661262586c3e507452c2e1d18b0987ca068a580c1c90992028c255477f887e10f42d3877e95ff11f460e8684956b42ac08e8fb2859b0b1416690e8954f06f44c4499980262ad21eec1ff07b91c6e3bb871a85271ddc149474380421d0a021c64d008526564ca89988d7b105c35e4a858cd62a9a448c017112127f632e89fc938f19744e3473180ce1cc225fc0711509108e25f802508451d362db874c95fb11fc0cb4af7837a068257ac37d06752bc62af889a86d32854133836907c22d12577c6d70f571eac3684a0385a6035a37bc029144e2194501831986321bda511c029084601b45114aed88d609043cb4ad18a1e116a567c4810d152b362a78c2a929f095c4a7434180ce0d02564c2c109da0cfa53dc02914f52b1e8fb864503951ef60378511004e1ef253dc8f10902095c0058a7a958b1b9c3424ac384ae1a22560c66122b12afe1278232956b086c10e824b05512ace34583190de52ac6173833e815f02bc4874aab87ea2a9c8674aa9a2ca19848b14aa78cca19a48b44a8da00e19848014a8b9df6198c7814a85854a0e741424a7b8462200c02d4a75862e0442535c61d0ed1299632d91389407146c29482e71406115c2d4891f0921298e3738688883f107c3738a2694ab12b414486ae94a7224453680d6949f4064330901c9497196c8154a47849e0862520c2a30d8128fe2f686aa94770b2c13b4a3589660a2c4634a318bde08723dec4570f7a116a515c327100119d633a842a91230a7c59747438ca61d0a0cdc2dd03351ef61c885110f7a2242514c5c109311e4623e86f28e871e4465c824d0e8608cc10d830907d223dc06b48179836093c10d88170431011e47b8046944f146c17386d294470b6c0cd4a2188ba2bba50fc34f1ec5287603d899c89bf478434f44d989b2137a50dca17138528661468272942f12c45884a13851201e414182c1017d215e3e488568a33146428580fa9423146422d4a0d96221f72504c409056d281e28b845a940b281432f8659217528168968665216d26f64cd842e916322c4403441f8a52146c173878f10ca280c4de841e940714a428d82e70f1e219420f805308ad27fe902808893eb12ac4fa84a693fb196432f90cc93ef0e5c87e49f5893a1e640e4876e93df18f40fa49ed8f421f724f5c28f04e927a65d9808693cf)) (q (ReplayFast.packedGroup 6 0xcea03cc0830832104c19d80eb03b2048406f807900ee020c1918207040619543258205002e33bc0a4811f19c215d40528cf319f2138c27d84f109662344464842f104e21cc38287030bce01f2075c55f01d5037e041819d19de0614075855f01be14042dd8575014a084e6798b4319f1037e05280eb0106157c19180df042620ec410886b0e0a1cf4149842f0aea33ca149ccf9095a12d43588d00842733e4209840b093616ec1d1807e81d7020c20c841301d60cea0fbc845092d03ae101820501d60766041819d8832104c19e40eb802e052203cc203040a03c461e83910016052406c80a5072215d467c83910abe01dc32a864b19e6138c259842f104a464c41f807901b3084c670407981e230f41008203092e13dc05c80bb19ea260c574807900e209cc67540a58402080c3ac40838ca20804101864b083a102c1498cf3033a036464c808301d631bc25d8d01014a08240ec821d054624742bd81f700f603c44c28657016e0ba44cb41f78ca2192c661857b0e5d0766328864b002e0034661857b187a03c439740a58526020c67980eb18de12ec68084ad0826192c05287570d6102961498083014a12b467980eb18de08141018ce306ba052c5fd8ce1024212dc25c80d919320674613820703ee104c20e8289056a065427484ed0aaa24740058c3d01e214840ec817d119a230c46a832b0b32302404e452181e2081c1008205018223143d287d71042082c01a842c86bb03ac6378083033a0a4c32882030c96330c2bd832f143a1cba075c293010602940ce8cf30ca2080c32582050d5201a4661857b06ba1f7a052c4ad19e6081c1018cf9096612c46378d01016603ac15380a481070674149865104061954325820501061484661857b11a6138427180eb0fbf338c19788968a4303640418c990526081c32a864b0d5231bc271891d0016005c61e8ce301e223e41938cee8107036464c819d052633cc1c886a918de247421780030016005c4118825187a338c3d3879d01e22c840418289051633ac1418a13058205f40618ce109da21821c8c7df198503660ce82930ca2195432580d900ee0e44661857b0a42234c271871b1195234e1018205166e26cc096896691970a4c0ce80d907222362290c293033a03641c88cc30ca2192c2bd872f040601ec4ce832919dd0e46679820704022474001800101ca038c2768521096633e41c8851519ea198c6824521885e209441f852119ea0e4424b8cf88a4319ac3318ce705ce34120cec29319e6080c102855f0aca052c66140d9852633cc103820318de1aa40318cc306ba338c197819d072233d406c83a98156015c4bd40d998de33cc00480d918790d761038203002629c402c419d99f20a4c67986a919861594328864b0af6081c1018413040a343c3ab835d0e7e34041d4819d01be16ec29043a981d6338c0318207040210341538ce712f600241d48c3c918f1cfc4b6471b8ba609f2149ccef0e360a4a44bc99d0246254a3efc11919dd1d662e9807303451cbe1038203040a23ec469812d119518a631480de8e37006448e46a980222472321c11d1b29190615182188c5f08e4106460f800210fa13ec201040609f215ec0650579148605984ad233d036632886550886036202cc207040625ec02c80aa81b3123406c45018402080c03881a2893f080c10285750c5d1246265843c87531064101841d040a087c11c82610751122e23c843e874312d41628c8a84fb01ac0d140df81be0e82131c24f045d037e205827d04c6001400180a501be10641ab823304222474149c119198509f66778263814a037c20c840b06ae047400280030466084408a891d1999037e06f88f4830b047c67040df81be19a44a840df84c6037c1d082630c86104c32a841d08160a4c0c28521067e09f415d4293874201ac1494429895a231a1d0c2bd05250bae08e8d9e84c70a4c13186430832081c100865508160bac05a8185074236246b78da70a4a0b141a98d0506922b9c47980b913bd0e8620582eb016a06143218413083a0af403282bb0ed61c3447a865f07410f6e08e83a7822a33321d0c6691bd5098e131829305d70af4035890a857b0804101841308161902149c40b0c86104c32583a70baa01fa131c6430caa1ad405a85250c86080410184130c96102c1d1807f0baa156c8f181a0814b029420e8413056a081c1018263015609f6032822684c7107420982b50006098a113c6430c9617540ce40a580ae107420982b5014a0adc26e8d950832104c08c8ccf06762472030d25f0aca1f7a02bc05700c2127411388610eb1089e08d8213823e33ba02bc057084a19543258d1d09c1037e335893080c3015c03f827d00fe080410181a30826102c1d24057884a080410184130caa192c205805909c6015c24e849f0741015e03080df000610742098059056a084c15d86a700ae081c10080e50c861074205823105de024e3b586ce80af0184103820101be000c072841d0826016415a821305761a9c328841900ae1cac34340578816061403080570826107402c82bb0d4e1aa4348864b0caa109427186510832124439684570a02024a06fc0610c96195421280590852138a049c419083a09a4175829280c3015c20e841300b20ad43258655084a138c00282bd01be122c4308005004a00a424584ab0a02109432886550922) (q (ReplayFast.packedGroup 6 0x1044079817486db0f2c1e384110a5614d429d8a95153e05ce2fb86a318662dd427540f38c9a16e42db85ad02262a845498a9b009e1dd451686c706da2a5c409880305ee2a0a05bca9107a605fc0fc840f075a10440f181e5016a05d40b98295009a19342c885b715422a6c549877502c62a3c05b88e1009e043c516807706da19f40dc87c30dbe1f2491784030d8e1c8c17b8a970e122a0c3878aa4816f1dd454883d302fe07e41d680b70a7a2a0c40d91ef037203cc40e836d10e228b2435c535103647bc0dc807700f604be08788e0825b04b44a3812f153104b6099812d1291217e05b82f902010e161c285b923ed011602291f890b317c42a480fa833b15340ce48278b720e1439547158e2a1d8a0abc82702ae25140b1894082af055c0ac8a42904f273c49a815b1395051e5b18385028d160629f8580902f209c40b90f705223a82413d0a31d260a3c8474817851a0a2c75c481582b205aa3f7c3bb07c6035a023c3e9008d1f7e038819a8fab1b9c36747cb80522fdc46d80fb0b1a281a248c4151316064424847ad8ada03ea3c6c6db01ae0e7c25b4735851e276439a82748eb700042b685b7087d1cee2a38b3084ef1cec13b875b0fdd1dfe2da854301f51cf686c832721751cce31286ce8e5f38bc71883271c4d1c6e7f48fb1064e40ba38cc9b90472090485b47039e6e08f479d423b8476382a233c78d08ce11ac881434b86920d2c78e46b98a1203ea358c1191e391aa62c680fa8d4b49cc10746999e7a0a3c72a4673865e396232bc119036d195632a8325065e44ba32acf7b064e3d6a305c60b064a2792305cf5d064e3e022c2c6e70d550ffe13a87e90fae2d721b3c6b50ec90cc6300852d079107f608880d583fa034c06a89d283fb276c0688a8683670bec491407d8b2218f432681fd0afa06cc096812f153a2a4454c8a93153e17fc0c385b10eee18e44338aa10f924a3c917883306de19dc0dc818b00ee01f40b5858508e106ce2c8864d03660cc4016836715ae19cc3bb8111022601dc443860b0c0e27740698aca86cf00b42c8864d03fa17fc1b388770c7201dc3e4811301421ccc4714367805a19340b28777155e2b6c55d81870b6200d4018814b145e23b4664895b16610cc62c881fd066217fc1b386390eee0ffc557818706650d9e3e4928f014205b41b38a908663164431e81fd155a2a7455c8ad706ce1ddc199816d02f605fc3dc928f0662377c36381f3159602d406988eb0b030c1c08041b38b2207f43ba836f0caa05b450587a9113e219c2ff8ab915ae19dc0c58581036519563ba87190afa164431e864d005a01f403b888710ee182c30389dd0ce62b2c069811080fb07f401681130caa195c33985dd0bfe1a643ba881b23de01f40968a930062238203ec07d02b206dc0bd81f106611a6655e803111dd19ce55c803111d5195e32b8abb0a7e239232bc0310a7623b232acab7006223a2329c411082e0cf2328c82b239620948c980051391192e145820e8c87068c1df83a28c5317a47148e2d065238222f4c5e91c860cbc70645e9864e0c9470845778a82120e241843c8ac70a2c59045218046002403c825d236614620efc43d09ae077a28cc4810046016a02bc40f06f624ea023c057008d140602b8a0289b3015c3bf44d180ae15da263c05710bd12e602b8b12895f015c25744b780ae2c9a250c0570bd1127e02b84d0886f015c580441d80ae26d220cc05715f9104e02b89988817015c52943db80ae13621ebc057102d066e02b819a8683015c1a043a980ae27d21d3c0570a310e4602b84c686bb015c3ea41b180ae06c2154c05705510cae02b88148557015c15542eb80ae158a0e4c05703910af602b86988527015c3e5427b80ae09ea13ec0570ce5089e02b86a483bf015c0ef419780ae065a051c0570145064602b81908427015c92d40fb80ae03ea06bc05701ad081e26182070006129a100c0570402081c25384ab086217a422a420580ae08041038b8f23ce0014102420788ea130c21e42058bd212aa101c0570996110421c8003000211e423b84750cf21f544c580fb0bda1aac35883150f2508060018437094d076603787ac833b027c18941858036086463a86a70d11037e037867881b3083c02cc9ed1641015e02b849f07b60162052c3d7134901fe2658415000610f202bc057014a037a03cc00d2301015e06c8057074e016202bc64b0caa01fc2718185002201e41018067040e015c91b822682bb29bc02f415380de216203fc0df00b201fc05282ea80ff01fc06f807102a601641038203022a047466688cf18fd054e20c840b06ae06142598059040208140ae89f302a625620aec059040208140ae815512710616321805880ff016408e807e81d7002c488407f8826102c1d18d9501d6194c03f85bb0402080c10281a1014a0af40018d9f18fe0524259855f233d03ae6ca8dab0826194420c864b067a15ec666856511a6194c05282bd1b3e12cc63f40df80b2128406cc11d00b1020e3f88879186e1ae434f4079840e080c1d440599a12106410382030826020c03c8c6f00b229c419d4059810601e463780d900b20194034822681b31064209801114910166103820300b225ec3148cf280f301e464c80df19c6036413e85bb010610641018413040a0cf400b81490e36127c2af821281bf020c20c84130412) (ReplayFast.packedGroup 6 0x2740fa89d480a705ec099402f878e0f2c2db89470b6a2a841b787750b522a6c1e689910b8e164431e81fb07822a4420783ad0822101405a802f01ee03e402980b1816206da029c7c30dbe47bc3d48403103602741e8860713aa2a0c0708a96805f16dc4a3802f145a00b42da8aa106de16a454d85c70b2206ec3df87c30f8a1fec3d48ddf02d224940ad8a9f151e1a0c45682690f262a0c10f86b507a20be41674051879a0f2c1e3899103f60f0454883ad08221014028894700a618f42c885b50b52171c5508a9b0eea0dbc06f802d0226044403b81bb0f861b7c3e487a9013a275406880d315062a5c1e881b30c0e100c54f863905ee14b45168a950d061a8c61940df86de0ccc058c17b02fe07c44ea4053878e0f2c028894703aa0f344c883c1075a104407d80b1039a044c05a802d00a628b41b5816b0242037c096416b952226440828333036e16643df8a9b09e60632082c17f030e275430c8a9c81bf0f2c1e384110162044c029802d039a007c0ea80fb00a2251c1e083cd081e10142bd8431026211ec54a872d15421dd42d2875301be04142968537152e2a7c064851d05e50416516836b016a17f44c881fb103218e4279928f031a05ac54d815b02b22a3c1da89d48163075407d83c7079601444a38077016200b40208053020a28b41b5884f07960f1c1d683cd132218cc54c83c11522101409981b90f7e22e4279885d067207b44ea43398bfa0f2c1e083c715220f4c0f181e502b22a6c30d8583152d02c60ea80fb0bfa0f1c1e58051128e0f344c883c11522103c1d68411080a0444031848d00020094065802701620d4c4ea8a79151e05fc1e9812d0671123607d91cf091a1634508848c831b17f4548861f0c2627540c683d987a60792028c40f00a247e20eac3cd07960f1c4c883c11522103c1d684110c8a17dc2f987510bda2a5454e81870b121f0c3e291ef0f52377c0ea853907b20144089889302f10f665488991153a061c54c8a950296251c1ec81130222018c0588015034e3c942468f2d09623ca428884a487b300b402983d9145914e64c88a9503aa2a4454e8187153207ec05988e100f614e42ed814b128e394c7328c6b0b3e206c2df8bfb1cb9176e8fc802d00aa040c1818a2c83ab0484096817903aa00b40288a2d11c201ec29c8303020516260dc81b700f6048409688e100a205e2079c53107960f1c097804d152e0f0454883d3079a26440bf81fb075a1f343e991ef117e06e40db870f0b122a4c2e380fb0bee17cc54a8a9900f603cc47045c78b5e16dc0964589875a14c41e583c1078e2a441e6899102fe1f348f781b900ee15ac097804d152e1dd40fd84110b4218e429e85350a76238454a8a9f021e17dc35186f30a2a139a298c3cb078e04bc0268a9707822a441e983cd132205fc20885d70c5a17842f285dd15322a5454e8615094203ec54d85b30b5e251c549815906de078c3e787a9102a00b401888e10226044404c808d16ad04be1e583c1078e2a441e983cd132205fc202863f0c9a04bc2f285dd152a2a740cb854d0a96150454988e1153e2a5c33b80b903ca1f445af82f591ae1ad435d876d154904be29583cb07820f1c54883cd132205fc3ba81fb081e0eb409787cd09e647bc40c81b70b2e16940908531153504be295864715220f4c0bf877503f6079409791ef103616842cb8a931536028c2a88a9701722382097ca9107a605fc0f183ad05e9013e548817f0eea07ec1d68a990b3a206c31c91ef0ad606dc09080b7025901361e583c1078e2a441e983cd132205fc3ba81fb075a10440278a9b025e01343df91ef117213cc42e81e5016a02e44708111005a160c54c859d0b0e206c4a3852f00a22a4a2c1c3cb07820f1c54883d3079a26440bf84a1098e2a7430e8aa5036b1cdc3b284fd0b8d04be1e383cb009e2a6c1e689910bc206d42d38a98809b0f1c1e5804f15360f0454883cd132205fc20783ad036e0484097804d025904be1e383cb009e2a6c3ba840f0942131c54e861d154a04bc2d28531809a251a097c3cb07820f1c548873707a60f344c8817f03f60eb4208812f06621d9454a86b50d762a7c0b9c6a30de5013e1e583c1078e2a441e983cd132205fc3ba81fb081e0eb42088597009e1f34279856b23de160c0dc86c7103201dc54985330a6214b44708a9f152a044c0b986a30bee176a2c1c411075a103c1e383cb079a26441e08a9102fe0f4c02787cf10b6165c20285e1153206d431e85b30b5e251c5498159088a162438481d38ed62a920dac3cb078e0f344c885dd153a175c0e980fa809f165c3ba81fb03ca078c05a80b902b223844a3810f0222013c03b802d00a228b4549867d0a5e111423888310b0647bc43481b50bc204846168a98825f07ec45e88bf23de1f4c43781b903ca14cc03b80b5025d074e1e583c1078e2a441e983cd132205fc1d684110c26185c54d8aa50b2e1c240e98767117a22fc8f787d303ca078c05a80b902c605644708a8f128e043c2608077024206d20e9c3cb07820f1c54883cd132205fc3ba81fb075a104435a86bb153e1bcc37a86a30cda2a542f2852d1032206c37084f323de251c0e980b68e1f17f431086150c362a9454e8a9b0e6e1c243b1413382fe061c4ea8a9d0c3207ca079c3ad0f9a47bc0dc80770ad613cc1e583c70266157c0968121081e)))) (q (q (ReplayFast.packedGroup 6 0x24c33683cb078e2a7403e86b507960f1c0178a93006a2a7c29d804d013a0f344c883c11522103c1d6841101f617dc2f98a951532109c2cd80f3154a1b34541813911121b7c40880a108e60484096802d02f101f61e583c1078e0f3404984ed0d6a19b40178035009a02741d68411080a02dc03e85b90d0901f654c85911522264454e818715262a7c29d81fb128e04b403e80a115361f148f785ab16be206c55088d7027218142c388e1005a07f205bc3cb078e00bc5498035153e14ec02683cd13220f041d68411080a131c05b4093806a01342028092816f2a6c2d9807d128d00d61e583c7006a0146552804d00a1028e202876c806b0f2c1e38035152a1a8c06f8752806b013406f80fb07960f1c01a8aa1005e2a4c1e68991075a12b405186110c1a18244ea8a971536131c2d68a99128e04b40a58427016e2a3c38584391ed102de34b83df01a605ec47080310b0d028e1e583c7005e2a4c29a804d01be03ec1e08a9107aa00d455085a1013a0f344c881fb075a18e440c87c91172028c35a91f30e121c2c54d8a8f098e16b4027812d13aa06dc0bd83de814703d41e683cb078e26440fd804d013a00bc54980351542168429a8819117212b406f80fb07822a441ea84110dea19b405b91f30e12028a05bc3cb078e0f344c881fb009a02740178a930b4214d44338833095a1d7437080b7128e2a6c2d98a99084e112423640f5879a0f2c1e3899103f6013404e802f152600d455085a10a6a206445c84ad01be03ec1e08a9107aa1d8c3848a9b098e16b454c812d029610e42138f6a81e714d40fd81870e6e0cc4301886b152e18e405a87c90ad60f640dc89d500f6034c47040df87960f041e38a9107aa00bc549803515421684026809d079a26440fd84110bee1d442f68a950de62a7429a86b50e6e180c5a740b787960f1c0178a93152a14d402683cd1322131c2d68a990872251c096814b084e1b843b08f6a81472a6c26385ad153210e4096814b084e3d9201ac40f0e520f2c1e3804d00a22a943408a2d013a00bc54983cb07820f1c54883d5079a26440fd840f075a2d8c3958827153616442d88947025a182454c803506d613fc319816d11c201dc3d4829706da219a04ec3c707961dc45528051880a1daa026c3cb078e00bc54983cd13220f0454883ad082218ec31e8105009a2a5405180510ee22a9431282130c2e2a5c54e81a5092a128c69440518a6a04142fe81fb10d618e405a856b07b2275430c86250c462a745528a970e6e0f22026c3c707960f0454883cd1322041431e85fd0c7600bc54981fb075a104402688e100a227541e9809d1182028c05b86390a5e14ec54b8a9f042618543518aa5153a1bcc39b8366816f0f1c1e583c115220f344c881050c7a18ec5498771154a084c30b861d152e069454d844508aa348a051c63d07960f1c20785a10e562a8204ec3ad08221f242b581b907b201dc05a810e80a304140fd86190c4a188c30f8a9d154a2a5c54d87370ee20f54363880f0f92195c1cd404d878e0f2c1e08a91079a264408285fd005e2a4c0fd840f0a7a013402889470b4602744ea86190c4a188c30f8a9d154a2a5c54d87370ee20f54222886710de20cc45f84710cb61d8a04ec63d0bfa18ec1e9809d01722a5c109861b154a2a6c3b881590e3d02760f287d109e6377c40c8401020101461d683cd07960f1c4c883c1152204140178a9300a206dc090840f009a14f42fe81fb0822028c4ea80b7013a1f440798ddf154216040808a9f06061a8c4db8a2c814718f42fe86190c4a187c2608a9d154a2a6c54787370ee20f542ca8a7f0e29027629e863d0bfa18ec0fd80b9016e2a5c27982130c362a9454d87710b2a2062028c53d15222644082863d0bfa18ec0fd87bf0f92037c45c885d01f2275405c8a970426186c5528a9b0ee2165431c404d8c7a00b401891f7128d00be1e683cb078e26441e08a91081e0eb40ea805111c200bc07d8105013a06dc0dc812100f62a54026802d02f204b42188956809b0eb41e383cb07822a441e6899103f6075402888e1005e03ec082809d036e06e403d8a95014617f4208804d154a189410989d5152e0f4c0f285330fa2377c2c0885f153e2a0c3648172809b0eb41e383cb07822a441e6899103f6075402888e1005e03ec082809d036e06e403d8a95014617f43b880f50c3218540e489d5152e2a6c496804d0a661f442798aa11032377c2cc8581128e2a7c33f835a81eb0eb41e383cb07822a441e6899103f6075402888e1005e03ec082809d036e06e403d8a95014617f454e87370b8a0f2c1e083c715220f542088863106e1d2445f85810eca2a7c35a8172814703ec2fe80f50146275430c8625153a2a941ea87370b8a218c40781190735028e07d85fd07a602e454b80a30426185454d8aa5153a1dc439b85c510c6217441b856b103222fc0f1857f0ec50276548899101f604142fe87bf1172217406f80f913aa02e454b82130c2a027207cc5fd0c3218943118a9d154a2a5c1ea81b481bf1efc42e84f31522264408285fd07b2275430c8625013b2a7455287370b8900be1e383cb00a223840ea83cd13220f0454883ad0822101431e85910b6a16a42db85c715422a6c4a3836f013a02d401783b702da01dc03d87b9152a377c2c08a9f0d46491c24284ea813b014c0db87c30f52) (ReplayFast.packedGroup 6 0x3f632f916081f3104420b833a81eb090418040f3a3b246944b4842a81bf11ac1208a68819b000406640d5823a3fba069c7df1fa103460e38148819b06f458d40b780020d1c22040b5831217641e6814e8167101420882ee81630c3408740a3874a03141f1828281431d541e587e4813b0fc43b54093864a0ca481b40898ae210e42ae86450c7611342c7407d8d5625f4357407b8a1e081c2b8856d040203ec002858d15a1014e24591bd129600041c18b6316dd01461f0827c809f0f0406b404d91ae26bc2c040358706035a018c485087d00be1e583c7079a103c4c8802f0c9a00d403e83cb078e00bc01888e10aa22a4c01a8a990a9a2a542138553153e1ddc20783cd132201442f0852b03f648941e583c7005e00c44708547152e18fc0274031806a00bc1e383cb079a26441e08a91081e0eb42028093006218ac0268a930a92150c2a78a95152e2a7c03d80890c1a181c18387c5154a2a6c6ef8b63124a108455080b5151e0d8c02983cf10f9013620283ad081e0f341e383cb07822a440178035012600c44c88051153217840268053036e1f0c428809d152e150454a84270acd0276017863f078e0f2c027c4050c1a074a026c405075a103c1e683c707960f04548802f006a024c018862b0c7e14ac323899103f602d40268a970c1a181c3008aa515362a745b184210eda2a8454786b506c60f3c0278a9f0a961b2454a8153150601ec2ea82f902f621f2027c3070cee47b2026c5410a8a2a5454f807b04de0222018c99100a22a642f0863f0a5607ec018804d153e1ddc051404d81de264454c85e10a56153c2a58a93152a02cc213807b110e2e2c64140319322014454c85e10c9a013c0bc8947009a1ddc61c8a9f0062153c549404d8c9a14ac0fd88870c7201ec3e48a95036e15240298a93016a01341fe404f93222a642f0852b03f600b404e8a9f0eee21a431c8ddf0f92160402781b6813b03bc54c89910a9e152c549843b152a02cc213807b1cb5024e20789910c9a01f609081750259014654c859d0b262a845b18a9a806b00bc1e683cb078e26440fd83c11522103c1d68035153e153c2a9854b1526238454a80510c6a16842ca85a315422a6c4a382ff030630b45478a2d02420f3c181835f13fd01461e683cb078e26440178035153e152c54a85e50a8a2a5c2a988e10a9e2a4c29581fb075a014409080890f8a1f246ef807d0c721b1c300809280fb0f341e583c7132200bc01a8a9f0a962a542a988e100f6153c549852b0eea10045508103030600cc5164051879a0f2c1e38991005e00d454f854b152a17942a988e100f6151454b854f1526193429583c11522103c1d68405009a0144426807d10721094237864f088a024e54e8555153501f64aa802e80a31f243a481b901fa013e05a8052809b00b40188179128d00d61e583c70ab22a74017804d0a822a5c30085491526153447083cd132217743bb863f0a5607ec20280351542168433b886f11120bd2026c3cb07820f1c54883cd1322156454e81870bba00bc29583ad080a2a5402685ff0c02181454d8a9713aa151c2a188e1152601ec18381b9058e1f1405a8ddf03ba040c0188946809b0f2c1e38a9507822a441e689910ab22a740c385dd0eee00bc326863f0a5607ec20783ad080a00d4550812f13aa013402888e100f6013c0dc9235153501461e383cb07822a441e68991005e14ac3bb8559153a061c2ee81fb0aa2151c5498a970b4212542e1404f8eee07ec03d81b9058e47bc05a881b12e616944a3404d8bba07ec09080a123de206c2d085970b4a2a4c54d8947244604f40ee8a39000d00d6017864d081e1caa017c3c707960f344c8840f005e178454c8035167a2a8201ac3cb07820f1c01a8aa5079a264401785dd153a178454c84a10bca2a5431886270bae0eb420884050a62275430c80fb0b5e16cc4a3804f009a2a7a027c36f15262a6c3848a9107aa19dc0c581db112a0c1c17d88b911c22a0c8f980d10d6a0bbc3e081f2809b1a8c450403587960f1c1e68991005e177454e84050fe500be1e583c700a20f2c1e38035153e01340178a9301a603ec02785b1154219dc049404f809a034c07d859100fa0f2c1e3802f152600d454f853b013a0f344c883c115220eb420280b1154219dc05b8691009e182454d85ad128e04b40a58f7f0ebe1d8406681990db9013e34881fb08221014437804f07ba222447086dd103e1ad435d8a83152e03544018a3705dd02c62c881fb0b5616e454d812d0c12028e31c87c9016101f61e583c7005e2a4c01a8a9f0a76013404e83cd13220f0454883ad08221014336807d01461a443a8876d01f62a9434285b10b2207ec2d585b9153604b4304886f0c72221c1ee88890f9201dc47086dd103e06dc08786bb02fe0352051c07d07960f1c02680a3154a1d4c069c04d013a0f2c1e3802f15260f344c883c115220eb420885f70be617b454a8a99153a166c07940b787960f1c0178a930b42013404e83cd13220f0454883ad082202dc07d85f70bda2a540798a9c816f19143a9409387960f1c0178a93006a2a7c29d804d0be6131c07d8a9b0b66182438486e1128d01f61e583c7005e00d454f804d013a01f42f680fb0126164435a866d07960f1c549853b079a26440fd84050d222b1436e85ab11121dac54d886f0c122a92049c8a100fb)) (q (ReplayFast.packedGroup 6 0x16a42c6823d0946172429880fa847b133c297407b8a6601ec287886109e632cc2888363000a00a401184ab094e17342e48937098a03ec2c5874d01a20d6429b86d70d9e1bac353853505d20bac13280ad047914d620284070a6914de1ac809d0ed61b4c202840708121a9c29ac33d04d2087411ec92902ae0c0411e45338a1e31841fc80050956129c41a85cd0a5f131407d43f98a1e115c568858d0aaa0fe4251407b80f6080a0b9c50f02e6081c102c205000a12ac25385cd0b92089c07d858b08a9081603d85110a1e115c5688205088105ce2878173094e128c00280690b9a172422b8ad10b5214bc298c54f020505ce287817315a2115400285490956173420c84338a621f820b9c50f0b1a162c0b98457000a12ac0ad81fd8a96040a0b9c58d0b160e441b1850f10c213bc2568511092611442a483f902e613ac2fc85f703fa0bd64e082f507320e5482742f5a42641020fec1fd1d6a452c17a90f283fb07f408d906083fb07f472882f51dcd07f606286b50a6607f417ac28f05e907f621981fd208114ce74181fd1d650bd613a87e910ea045417a8149029e147447887e1013a22ba17ac11d1ea9081610282270c3a0bd2298c09d0ed61b4c2048c328a5f03ec2758613094514b64f4842a86030c042f4452ba3b630da28ec37d0ee51446001800106b913ce287833f0faa1b9c279809c89ff11fc07d44f38a1e0f3430b8ad1000a12aa102c50f08f208143078b8e840b143c10244d98492092c06b44c78516472c56c44c388f20ff2260c28b096600cc0ba431189621a82019c7f10fd21e848ec87d7010a10ac019820a806b0c4401a44bd8c421daa257c4af1d3a199c74d44af8cd619a475e44a1851a28f20a1c1430f69127e735811b1d01023e04780d6892b0034488448f82323982246d19509622b82210c4210836116a243ca8902e912162598a0d135111ee00492aa86b708dc160835a88e70044553404f87c6013a1d5c4ab14e50dee1bd87ee813f027c60b41d980d603b2086c54d0219067e25d829100b224fa0cec07503b2054c28a83ab05c2067c141819d01d10336066878a88e3019457b442988d61e5a054c0a901560a2421441598052115c0ac845888df1174276845488db25e425484cf01f5112623b858b08b100be0178754888b144c07d443d887a111456986ff15bd111637e86fb15a910f65518aa10df22a620f7c4ef03de188c22d443b8702240a21bc235137e26ec20483568867451c8a6817321e1109e5598684883f028c14244138b9203ea208c6ef0d0d102e1278c8c831f006459f40c792de11ec0c780c708ad063e0c78b96816b17b405a41d38812074a0fdc50f03f506ee1b981ba819b01940664403804e12f2200c025083d0fbe00b83ee8457174c115435380220d4a1bac00d0e8501461ba805087fb146c42941b38bd606ca1fcc5af10b10fc6211868c87df1b6c20542d185a2023a1eec2b906222fd21ecc55102190f562a68c5c81ff007c07f43d382363ed21e7c11f02363b421e6c61b0c3a1b3a1e4c5450a490efe08e8fa2876f047489c429786520a5c3398e90876b1a64145828d1cc10eb608f903c8717047c7c74303822e3e6a11dc23b06061c0a0b1c5f90259056e2f5861301f50296052838b02c6056c495436f8cd23e8a06fce231f62407406f8ff886db173c07d436b8b9615cc2ae43678016300a194c29706520c9c72a436380de009c1ae42458cf609121afc5b100610bd631f82f486b700a41184353837a48da199c333023e0ce608e8f9e86673f9408d905880a711e434285b100a507c623c81f08663396408a8e6a864b0a445914303847209047a143018482195217fc325065e3f9a17bc11d1e090bd628987e085e70d2c786423d9c56427411e90888477383c11d8e08858f086410b80170ca50a5e74b89d11d5d09f62d485ab1589077e00a81de84df130c07d422b803205fc95b42078a0a081a109c1bd07f108062c6857101f507f639f81d083f72b44002845510b2129a0f9c8f701ad07c622c84570aee031a0f6c54b09b10796232844b093615f42dd842d0abe15720f1c5170d7107762f880fa808f08cc10d8231008e08620edc9610675072653681c883a3074450041d587c20fac0d041d38fde0fbc0d041cd85ca123c1f68234839700a48e841c988260cdc06b41bb86ae101419e41b98c9a4872046c257011906d61dd849e836718542a080fa834b16d439541318d161e4434340c78c361362058c00f100e2dd43a788f10b4e17c430d857701f502366558021090e003c098805b0a9a2444063808d0161066625d828f0d4106365b78b8f08f2056630d815882ff00040028575095205fc21f418b8ba6133426184c900e615d42b680fb0306061e3118860830706a40d183bf0f6d05fe21884370ab905ee03985d302f64adc0bf843108a215720bfc4c3099210fc2b680fb0b1a143422a417b8992000421984590b1612ba0bcc4bb0e3905d6145827282e7143c65e40478456011a0b6c071054619041428283043a1ec418587ee82d71ec4280828282d312cc5724159803210f421f854109a1052e0a683730279024652285f923a226c404883c5039504f64bf814c827312ec148896c82673ffc097c667203904b60d18695034d043e0328011037a269c8d181058d2a068a081c6d3013a1b3a080c28b0ff1) (q (ReplayFast.packedGroup 6 0x1ab22a8c02505aa2f1a0adc02907fa289c0ad88648a730a2458a4531896203cc4e140b98172150a200c65b0cc241ba1a6c2c1086d02e605c83458cb6161a190c6670cb6419a05cc0b903de150a138c4ed125d0896333866120d107be3338582835b00a450d40b98172150a0a8c029072a05441a283210ffa1ffc3eb9193041a2a244fc4151805208cc6368237058208348e189f8818b095c56740b9835a14f4014852f0a6202e4062866103de12c4112842102a2066c16e884900ce154436882370fba21e436c893f0d363a3439f8e8a82a341f484090590e7e0c9c0a881390aca3a240f08f2e844b00a41198993046e41f482c8327142e211a0f7c02920f2415c83b83270336212403382371d0e08342598a0c818b14c401486611162031411287cb03de413482290490e7e0c9c0a881390aca39fc0e285a2844b41dc840907d1456411a0f7ca1b0ad503160149057143640fa05cc53d005202e43308539066502e6297853d005214c406286610ace09c41a68251066614845fb8401022207bc2bd8395044a1b9c34880290cda31b45828b4913e223fc16082890516271405c8a4d095a079a1a6c02920b20d34582822584ba089420d434d85120a2c2d7427180520d145828289051616bc1a68f9f04e2399a2d7d0591d0209c613887ca8b5b018c95345398a72264a2d3c8430935169613a8af90e7105468ca81510e09137626e92c28b3f167c79145a39e6a3cc47918f2114563cb22cfc11502323e4a2cec33920b1166619189270bdd165614682c51432470c5c3453d8a7a19a42a140c782323caa029c94b237a014c5f5400f801e008c06345938cba41ca2c8ca631442079a2c4c4b11849161e7cd811d20a9160e8288581823a3e5a2bfcee1023a3b2a2bdc11d1f4915c61ca89168a7b14f47c7456b823a3e722b3d03f0aa704747c84551800a285a2a3c23704b90e9e01383a708b1150e1df905c8a7b047481c4537846e14da29dc11d20b906b60d68f948a730b7420dc70d08360cfa29bc45d14c5148612b848114c5146600891a284bb298c59d81928193003412e88f10a42303c28c80c9063514d62078744829700640a54457904e0bd40a643a7874e115a298c53120a514ce5ac88270d1514c608e8f988a5f40d408e8f8c83bb15040ee40a38aba174c051452b872a437228ec11d1fa9144608e91268a1f190c0d4434b87760e8a179c34b143e0bca1d3c58b074d13fe859811d1f7113ce310876889df047c7d144cf82363f22253d05d02363fa2251c28d05163aaa23bc11b1fbd111608d8fea87270e4c5f943cb8a0e111203fc5450a9e01fa0c4d1bb1316062435742078d5e1aac0c4c3cb031107f610381fc8827172404484a28633129c25485070825081e2b68477087107f61038319082614340fe44c5a2521cfc890443199e20c5c2a4843108ee0db42ae44338be21eb218bc5eb0be2157204cc00f1805012618b854d01320124089436386c643844fb904286c710cc1b18399223910ce828839520d90aee1e182ba87f315d42ae439792ae15721afcb6f05d200041af439380022dba1b7c4cd00e608ac0c14363872e0e4c87e435d8b16163413783190b1a162c1378505089a080421c4319840e104c2514303a022403439f901486030a44197896c85eb0dfc5b142e988f2109a137c4c904dd08ee11e846d0476129a134c4e9032a08ee2828412840b1bc45b541fd811203ea0fdc857036d071e4c084ff08b1070e0e180a2835b04748274181829e14740a441739f36024e32d8fa280f7024c03d415b8d060c620abc4bb0a55029625d80a4817b098434540a5933610aa049c5110a1e0d8c43081fb017a07f42e685c9126e06041ae83a9094e05cc011864d0b161d340ad847f06b210cc65980d1038e0294049810319661bac353820504ca1014203833d04d224a410e815704760c040d68e950cbe3a3a132c76b05d21b5a102c2eb04ca055c08b823a81270d6401182f50dae1b3c37586a7040a0ba41758265015a055c0498928840b1014203820485eb02743b586d3080a101c20486a7040b0cf41348929043a055c049c6290476024c38c41818a1e00148f184570b16060420941fd817a07ec28788610aba283c25584a30b1a162c0028069095a08f422b845d03fa081417a811d20ad0bd608e8e8120be40fc147873f15c210aa102c11d20b507f608d80bd8a1e21841b181fd000a01a403a91e308ae07bc2c6858b08ba060420980fb0946133c2fb84ad017a10ac412811f10da3fac7f18e6b1fce3f2439f8198817b03147d28f9d1d96399c7c88f931f420e5439f852b171a02f450041fd83f6143c4308511075212ac25385cd0b9205cc326874d02b6106410287e11966034417a81fd0cbe3e3a17ac3031e29081604e876b0da610249238cb301a207f4101c36f1f1d07f608b811f1e1905ce28784ab0b9a129c0fe841280f7143c03d81fb02e6081c101820483f7143c63083f9000a12ac2e6855503f505ce28781730c7e060422b800503fa129a0c0c63f0a1e14c20b9c15b030205cc209847f1fe1060628788611f2a3fec1b1855d141e128c2c6858b09de031417a823d1fee03ec7f9873f0bf217dc50089ad03022e52209c5cd0825056e287845708aa00142c584ab02b6129a0b9c50f0b9a172407d858b0ede197c7db407b82e6143c03d845715a2) (ReplayFast.packedGroup 6 0x172c0e083c7037e29ec096800304c90f1e78d8313864e05420a7c58d11b603ec3e5847d040a40a4515902080bb005402e811d017b19847e2405d802a017408e8fbc80bb02f402e845908b611fc62181e306d60bc202ec0bd188616342c58bf701f601745c788f1062501762c6858b17ee03ec2e581c1092611340f8831305e2002c0df857308ae01740a78ac506760f1c27285fa83e3172c0f880890006058a189c5cb038216342c5814500060994178c11d02323c22132c1bf05e105160038b53025902f60028001017a310c0a2864923ce15dc28b8110828b008c00080050926051422a845d08fa11fc088863b0b9e0e5c2ae855f031a0994216831284cb09941ca832d823a3f1a189c11d1f6d0996412919304ea04741458e68831b06f40d1832d071a1f542704111822203ea0a2c02300020014136849309da113c28485170222078c0a285bb023a04647e38fb71e120e5451a856f1cd226341c283591f8a169c38987070e222d9a0a2c1110aba04b42b785b10d162b143428a7509c21bbc1ee826124a2103c0a241118b9615742fa812c817b008c136858d08a2114c62181030dde09942038b630179005600a90951f52421c08d9035213604443309098822300a41288ee31f52236c136849306622fdc1708e29022242443e581c11d2203c425981151e7217c484b84e505720a3c47340158926005405c818d079e13f4165811b1a423faa0c6c3d3005209b4297818d066214820c6c52f062611140c6857a888b11142e08399023639ac51a8fda8627046c7f28313038a15ea00ac0150d6a09b424380290bfe1484300c661226117fe2ff86611fd244c40c685328bff17fc30086030c0b198488646038c06198477a4603859613043308eb08c0300a43c585468bff198472245fd9da2045476345478cc214de7f48533822a3d8a243c661217d00561368015004614cc243896f08922ebc60282008a6742ec896852184a2253c60086b2890f008c427852106623aa488384b3090a2fb424345218046213c85b8e992162120424282370a6617da198c521116100562498015066242ec896852580522edc5c784038b1a14942a2805286630054198840311b60b860148c0508f22edc5c781f10b1a08040f180030872172c0b1401585c2005472042e188060cc401487cb03820b847038e37051612140d68b05046e097471f4403802a38f2198ce2f002b0b8400a83311fca42ec896818d069b04547af433186623aa485b8fe1051600a421b8115160a0d5416b82e51eb6035c2ba837702950cc623c818f0bee0cc40148bb711b61e641458bf7040213b456e89fb0871005654081c1002a00a485b90bb0c92014c24581e30dda08048f342e184da124c17090b12216441c7758fdb00521f2c5e481c102163a8c14580f1022a3d542f884e50572442425a88e685c30b841a6840321763ab4014835b89820d6c2424403880614dc2fb802906620a2c2428547160917de7da81151e81100e136849309ca0ae42018029035a2f247788eab02164992201c4a31dca3a6486090b908060c9425980330f4221e439a434d9d5242dc2608029069914de2f88ee51d3203c414588dd0a6e01622f8c6e700521f2c31d81bf0b9615cc0968003029e23dc90485ee88073b9474c80f1051612cc5888c5101090b862498065012e0704189811505c200443c581bd005242dc20190b9051a12c42f885bb021e17ce31f89628be312648cf883b0abe1f5c451889a880706f403286e70be212b420185bb021e068c28b87328be306f40088b17019a0602201c499233e20ec2af87d70b32226a189cfe10f963ed2170cf410f963d6a0e0c0650c7607042e5812c812f3f9485d811500521e2c7af404b8806146c1fe806d05c2009c36980e70506153c0258097062517b608e81191e2917ae08f80b88bcb046c05c4117822e3d6a2eec6691fd10176005825f00b9176e08c811d1e21175e7ab85d5822a3f722e4c3a11fbd160e2c1811d02323c2a2e3c47101960d4a2e2c11f08ed14e619f853903cd170e08e8ed280b312cc02c820a8b073d1c08a8fc8874304547ac40b18162160c3f888f10046213c2768a1707423a8a2dfc6690b73199489c45b7896622da2d9c1171ead00d65318035158916be57687250f5d168e828807b20b1167e849811d1f55164e7f286591fc1161e005805a8b070b1450c40fd8cd203f200fc01f0f8d15ee08f811702363c32267c11f099d14be08d8fe087bf046c7ee43bf823a3f32190c06d05c20a0a0f7c1191e09066e0338bac81730f7c0cd80b906420efa05cc19b07be07bc05c853d0a5e10041df419b87be0efc0cd857b07bd150e16e8251132626fc1ab840507c20a1c349828084cf2cac1ab419b817214f404681ef00522edc0f88b8f002a099c0cd43df8a860f7c190859320d5150e1ef81ef017214f482a852f0cb24162297c0290a85142e32c907287bf14f405c81ef0b060f7a27ac2dd08360cfc38687e309e91036331907e87bf14bc82e426784ce28542858b3107be10322c1ca230335150e16e800f086d066e0148053176e07c45c785450006186c0cd8524831b00a40c64345822a3c8a0f7c543068a07ba2bdc6670b0114be3339050868b14bc05c853d068a00a45db8479031a2e3c30d859f0892014c2a2820101f610e426d81190b4515ae02785678dce))))) (q (q (q (ReplayFast.packedGroup 6 0x994722815908d603c40b488dd09da0a241478885226e152437486ae807300e41c0c65b0a6d00e606f803906f7196c886403980521e2c32d909b1dea3ac425985af0cb2391489c8ae90fbe43b424286510ce90056049836f028200547f08eef022a046c7ad90550072037c8834039a26200e4330912c807300a43c58ea90966005c1ba8e3d04ca03c40ac845d0856237441182890f2a00e410c415994fa1e642c581e28127046408f811d06de00a40a0849306f6024c007844902b202e4782801b012329b42ba897123ee02440a44159878e037e0148449001e056400c80de86f7046408f811d06de00a40a080151f363c541c0837502b2005c22480df8aea25c423a826506f5024e08f811d0126046408e80df07b204741e443d9878e0dd401481cb0f16005c038865b1dba40cc73d8fd91c4612cc1ca8bed0f5e09d441182890f2a086411b842881bf047406f83c98cb63fe206fc119023a037c1e3c65b1e39037e014878b023a196c819871b1cf6051c259807115d2037a1c0c119023e04741b780290282005480f8f9b1e2a3fc400b91d106ea49a4536807104ca39cc7e884b317da0e547f88e7309663b5c1ba8e1d01e200a42498a3b13f209d480c82c1051e1adc11a9017123e1b94271890886df05041b7837986f242da1bdc6a908610dbe1b7814117dd0de632d90be86df0474128c65b1f89054632c8a4a828f3ec47ec871b02a105060a0800d06de09440a084b1084a1a44249800d000e0bc41ac8017028e3ed47e38fc51f86047c136873f1f1e09943a9815506f2138423e850908a90de65aa871717a105562c5858d0aae06fc22b80fb000a2bfa0a3c2f109621094249811d023642fc81c866104ca42ec08e811b207243041ac82f10d2242f43a9873f0086139427081bd08fa1bb42848685028e1152021cb5502c205545e8896b0b16163402180fa84a30504006825106df0de4178836f1f6d0de608e82f121620dbe23c818e84a30504006825104da0504249800d04a2109400382f11f6a3f1c7df8017023e1b9c7c7826502da032455a84ad02620e540df835f0f0e09d41448a3086bf2114415849708de10aa128c425001a047408d90b9217e40e412882af8cc242ea128c00709260034178801704ca3b9437380c902620f642ac85cf083202d434286890d5a0e1453b814c826300140328bf709c5032637381e70d560abc3ab400d80520f5c009840b049e08c41f4825106ae103c1b98379042e003409882dd249500360c982a305dd001e011800d0192001a0a0c66d028107b61ae81ec84cb1914132420588fa0812182c64d06bd0626265818885eb01942394245860a09120e9c40703a5051e17a814680af0e0402b41ad835a1c9a100c56d04010c2e2e9836e81fb19ac07e41f18992104a0bdc17b17f5050e1e2814281a70c2c1bd4015828200541e38601225900560a0801509262fbc0698fe121ca046c3ef80b881a7047c08e80d30171050600a814103e211e40c782f185e217da0f6c0530b1a07b400083c9171d07b623c81ed17e50ba602982e917be105c395439396de479c1c980010a2e10cc24541f1802a05041ff81f1002a050424984450bd6046455a811d1e1201c47d38fc3064e06fc21685bb0b9e044422a84ed093620ec3eb820d041e08dc14486890d960a0a216c36b15d238547db84930aba157c2b781e308aa116c22e847d000210b4352818d104a0a247348a730f3a079c1928fbe837f156c0df444583e200540a084931f6a42ac84385e500e217dc57483d90b76172c2e7855b038e0004088845509da14240f1849b107646c43eb8445158a1b9c2cc8b34888b38bc24990b909c20c940668e98822311f423f811087b317dc5748e2f21623ed41ac8493037e0dac2ae856f03c6115422d847d0002063474c83d914e612cc078890102c224620dfc58b0b1a04b40df81e3020703ec376810283e300540a081f087ff3b9408e8ecc865b0cb486041f183e2047413641f1890e42ea0a0c4930052236c0a08525171e078c28b81f107fe133c05c41418926050405c84cf05c20ffe01482dd13261084386854285c3047c08d81c19fd219847f2414185c201c446d8029035a2bfc062801d800e00742c685cf08b6188c2ae83970282068a00ec14501f6070400e42e191b600a4170833117ee1f2c31d81450b050b8617083ff023a100e33090ec87ff19847ec42e18a3a43a2136cfc5029f19847e0405d9f62045479f4015802a124c2f5801500ba053c136811d1f5909b624988db04da0b84292426d84da0f4e08e86611f6109b646d8029023a3ebc19887cb17ee046431d81451e0d053e08e8fa680bb0054249805d0052053c35a826d150214941e9426d829e1ad413683c7823a293a136c26d0d6a00a4290811d078e3fec76f8e250596130408c8e7d0f163c7a1eecf1d0f1639ea1e3c02911b60f1c3c581ad15fe05142c6845b08b213b422e83dd0cc23fe21eec1690cc239ea0a2c78b01f6172c1328003028906b63958bf904aa32320a7c14f03590f4e08e901f1ce6406c1e7c39505160ffa0d6c11d203e0544193901a829f00a424988db029e2edc5c782e10805053e0a7811d035a0f3c1e3c119078d06b6014845b09da116422e878b06d61f2c7fa81691ced053e08e814f205a3fec0d690270be20f3e08c8f1e829f04642c688db029e) (ReplayFast.packedGroup 6 0x449c069c11d2025014e05e805302f601ec1ae81fd0996032406f816101a5037e62190ba81a7034c32c90b681a704741c540c994fa1dbc286822680a702f4064866101be11e40698141031e014c001858b0b1a156c2ab86ed025a03ec2fc843881bf032400380df028b42d408e8fba81bf02f400380df0b920474087c65b2015034e003852521a102f600380bd00f6043c893810f000e02f403d80d30cd242d2088c5e51fbd034e00380bd00f6043c088912700523f7c32d911f0662236c3e58bf70c7605140694111800e02f403d810f017201ec23b410f800e02f408e810f00f63eec3349012821f043c08e80bd023200a4003807b20263c4c32d900b0662236c3e58bf70c760512087c0bd00f617aa05ec0bd021e3f9408780bd0471043e05e8111021e16fc0018007224600040cf90ba821f044408780bd0cca000c000816d0262121a0aac58b0b1a25e40b180fa821f001c08780bd817a04740c08111017a0474001800102aa3f040cfc3330263174c5fd83a912f214340984155800e403a09cc3270e7e04e205ec3d30cca047405e81110006067c08e8001037e19847fc81cb197a143438d902f0cb2293c0aa88db0e7e09a409c83911cf5072e7ec8155145640ba0dfc11d0cc240ca0cfc11d000e19848094131825a17e420e80fb0b161572088c1110262067c2df90ba833f04c40888665090d04c60888131188604740c0c669205504c6088811d0cca09b2088c111026206040148443256e31342d1418d834a1a1a0c0c029256e08e40b6c11b02d7198482e4131823a04440988029256e057e08f8f9e82630474098811082ab0544330901d204a236c11d850d075104c601492b70cc213ba088c111000e404c330900e8223001c08e9123021f1984893410b823a42d2069c11d0741032605c80070b8902868d28a28812325c40e284d7113203ec2c683f8808705040b0401581be0242003c015000e072a011c15f13bd005600a80070cd220a200ec1191e31001e00380430465001e003804303bd001e0218007003a028400a40078232047c0218023002a19a400e824d1f463c748198007002e09940b680c902aa3f6425682c506be1e1c4fc4023802a00740218669084a046408f821f09260d6412690251f463c74819902f000e12c400b873f04ca1d4c06984e50046067a069cb55063a0c7c111822116722e1458780d314cd0286334824d01423fe2021c015008606fa050c01b0281010e00e801500860474334910d003605040f64043803a005408e80a10cd243b408d905d0a6e005c21284930086197c898800704ca03240aa84ad026206341af81110f0e298c22a8b5104b2142414482f509c5010e08e80150cd2109489b84b1227e44f489b873f003a14dc00b811b20ba005410f83590926197c898800704ca1d4c0aa819f0085028608d801d0682047400a8425092619a489f8eb1227a4174259811500e23d8c448801715d205b40b58e45226e1394050829901e21cfc085891a81170cd404540238b1a0044934810f037a008c22985550301071e08e8fb0803b00740e380150cbe19a489841c7803a005402ec11d0499007600e8233003a01720dfc11d0b7d007600a81c70bba00740e38015092619a410f811f023214f40df8f1c838f047400a801d043e124c33484a70a6e06fe0e3858b0b1a08142ab81bf01f6000c132845709022b120e3c80706d606340e38005000204445318ac508aa0e0c130838503c603e42b7814c831b0dac40386e700a618fc2e78a070a2e1574002800108aa06341d58b188163407c80b901b1f5a28ac7e8401d8162007400a824d8cd2197c80e42398cc23fa2058c015016200741004233802a08063348665205502c6058801d03bf177400a41cb802a19a476e40b1802a007405886691f6102c600a8669002a007410f80b120661c6c8128801023e04647ec853d1e3a01c40df40b1900e063c38d90251c463fe431784b123960d7a00ec1df0402007400a81cb1052087c08d853d023a426c89b80b121d9077e00a81cb03bd080600e80150cd2087c08d853d00e22ba408e853283db197c898401d802a007433481df8cbe0474898416188f207b4182805308aa1514174401d803a017600a81cb0cca0eda00ec05d02c2077c1008bf709261794038801c8403191431e858b038d05860b0801483bf11e4029818f02822e3c377858d03be000c592870114b1017600a805d02c319a4414811d2136391489b859521d90506029848b031e1bb4100405d800a0054249805d0afa063c0cf8161014219a40a0821f06b209345aa8233023a12c4886419f862e0cba0c7c0530dda0e4a081c73f0621017600280a1002a01741a4834f21363bd40818479031e14da081c34f069244f489f91370e7e391411c8493221a12c40cf81151d620bcc0e2836f0b161634229810286df2f44197c4e10a92150422a405d8396001402e8141823a44fa02ec0a1002a087c1ac811b0a7a09345b481bf015a050402e8b2d064e0cbc7b1424d84661cfc08e913c8467047489b41cb8cd200520a0c1151f15024e81e803982363f1200ac09306de050400a80390cb6129a0accfdb0236413a048c0170052003c224809080730e0406f837b007200a4452865b1dea196489c8159049a1af465c823305ca0d5a0acc6592272072c03890ed005222947588425002e)) (q (ReplayFast.packedGroup 6 0xfac07140c5a2b23af487d84c11c9502c603580250162143c4bc82e30189038e035802503b2038c39d823081cb198c07241379e32198478e41358cce3f62098c2e7004a10da089d13b02323e22087c6670cba45e2085c6671e39039e0c6868881a70ed47a782911cad02f60378025017a034c255404980de1454173804902a50396330865922c1034e0f480e112bd03260648b03160e1aec1fb40c985820fdc36286bf1785012601280e7009208c2062c02501c61cec0898bcd045902f60c184a8816f06a409b81a2816301bc07680e507aa1292051c02108f5027603880070146027404c407b8aea01ec8d740a38132174c487409d80ea12fc43085d317f625d43db81a3030e149a021c075008502662e9886117f625e4293863b030e186c18581a309d606f41cb407f882a19e40c4807f0a4d025e0e780c0812720bc422882b03c9024633381c6811f01cc0754089804a498203dc98d06fa076a036c667213501763319099023a3eba029c501011d012e11e8318808715d400c878902fe07c405b85cd163a13a4068875b04dd009e25985ae801b00344e14023873a09fa00ec28b096608a200ac28b04e9003e1088280801b469445d4007801e0054003800d0096010c003836900190056334800f000e00340258a23055d003e0078007001a012c011400f802a00340038027023a003c7e240158cd2003408e80070096288c0a7400f80da0b6c50a89bf04cd0036003801500a6003c00e90ed224e44fc006851b07fa14a4261845d0b1a44340149137096222a44128537232620fc436851909321cd4758400d803a003c00680438b7242fa00ec669001a00540078053000e009c85590b52182007428d83fd0a52130c22e858d216200a485c88a9096220945f6883f10da0bc424c87350a323a6200ec00f001a0aba007c01500a6001c013801d0a3614a4261858d001e04747ec90131ff240cc0148395204a12c45f68275023e046414783dd1f45003e3348007003a14a42c683fd08ba0054261851b00a60034013811d1f663eec7db8fc7072a00a47df84b111522fb4412883f04ea28a4146828f001e3e3a014c33f013a1f5200ec01d00470474100401d801a007408e8fc4803b003408e814e802b0054006837903da0054006866906f1005602e800d023a09447de400f9f4e2294734400d803a003c014800c801f001c013851b0f1e0b9c21086d6801b0074007800d00860d347f2400f800e009c224800f0126006400a8519026a008a021c00d00850076003807b003a146c558815a803b01ec02988db001a087c0038027003a43a48918fe5221606b40628e41066601ac08a80971ebe3ab48e8835b213100760068007004e04747ea833324c240a481683131f5e005c00e407b800e1bdc006807b14ca44b203dc00d000e1bdc021c11d02a24062006c6b5011200a4048800d1fd2196c7f0400d81220224003802700f6003403587890a8d00360068043068902460448007004e01ec35a811d02e62a049308099003610dc1aa82d50bc60ad403e8659016101f603e851f0d590226044805304720224048807b000e009c051806b017a474433086b0817b19840a390328147001c01380b907ae005c0f74091817a02260038027011201ac08e809111b606b4201860501464744127840b183619bc0dd82c108ba085c14482730fe219848ec913d0ce23d8a051c007004e014c08e809111b606b420186050cc2449c84d80c51c8a04547b185191d6212cc26384c1108a1b0c24b4091823a198432c9130811301ec08e816a80f7046c08f823880a71ef40034043800e009c2248019001e00540488093004500a60038027089206b423c8bb7171e2bfc1d384270ab6136c0444023886e0d5416a82e303e624ea003c0d3000e042c2bf400d86ba03240fe4007800e01ec006817b00461674011800d000e07f41ae80c902f6028c0118007001a0d740fe80c9023a043a011c007001a0d740fe84cb00a6006c02180c900f6047c502400d800e008c03d80290666008c0698029001a04c401180d30052003408e80a38cca40e2014c00700ea014c2e98bfb10c225e41a0850d025a17e427587f501f60bac25f8ba70b162274051400d81a6001c03d80530886003401481410672168a0a0c6610a15034e003807b05c102f633086592039008e003807b0046034c05e810b1f3e04c63328f8e821f042c10140d3804602f4003807b00a6042c00684011f4502f6011800700f6047c0e040238216034c221800700f602f4085835905da04c408d811d2072043c1a782cd071a008c5754131800e01ec535810b088602f41ac82ed02360474087d05f2072168c1a782cd0eba2bca085c00700f6014c2e98bfb00e6042c43083170aba141428681dd083a04b42b7800107661ec410e83c50679042e003807317f6174c0aa40bd805202f4069c11b0a7502f6029800d000e00a403d811b080100a6014800700f601cc0984093887647da003c007017a19a40494007800e024c33485108127014c049800d000e3eec00380530126003408540bd800e404a049c1410126001c0874093800e047432d911e80a7014c05e809300f607f4265816100f605ec06985930cca057a069c443023a199408d85a28127001c0499127000e034a049c66900a702f4029816302f60d740fe80c90125058e0298141800e) (q (ReplayFast.packedGroup 6 0x1cc4360888f08e2068c144839f0b761e0c06b919f222609542af822f06ee26320f6c661223507968888ea501c601c40758e3901e2057c16e80510d82223c143800105120e7c0f281ed2206009c46e911308ba00d20f6c575088210fc27a84ad08ba444c120843483cb3a9488a82bf031a1b8c138416382b6001c0ef8163014e038a0b1c07501d638e47768ea501c608ac5fd910302e612b42d7816283bf056c00385d6837f263457a889a82ef12b44b8910282c7444c27a806282b7001c4bb8163000e056c08f80b912660474804817703be3f320bbc07101d6176a0b1c007037e056c08e811f0172176c8048fcd072a0794000900502c60c9c73781bd015e05dc17a41e5823a1e2c0efc1df064e07647374177851205da0efc11d20090766080828b2389070e032807a837f056c08f80b900e204740038ffd0bb6070c00881bd037e400c1f88731111e11c40d1839f0ab2035c4c6837d1135070e0388e1b037e400c36082891cde40148038327041e1f743d083250cb6400427a8ffe837f1ad4546418d91763144192407b837a004403d405185ba21244c986c100a20a1a0b6c01100ce0b441538a3705ea070c4c4415b82b6001c0b6811f023a3e5c2e980a7121e40148008a2b1f99060e0d18187025903e62668bfa815f105c07c8744814f02bc034809917f6174c1f886c1014e068a0adc11d000e39bc003815b023a40240b1c11d1f9a0f3c802415b800e056c08f811d0bb6058c54684f502e63e5a042c291097602120b9c0750ba625e45fd809909d60fc42fc81a282b7001c0ad811d02da05cc737828b02021fa432d87d716ba45aa0b9ceb7051604043f487d716ba457a0b6c11d2011056e00383bf000e056c03a80070bb603ac03a85db02c6047408f816d0d820a247f68e1b1ffe3e5c0b5878282db058c08f816d22ba19848b0416d831a196472490690b5e05ae2568bfa82c7047408f822b1f2d051e7a3808f207d03b649980e387be4142070c5b320a1031612b825d129d02868a28661228501de3318fd480df04647c2404986d201bc003804900ee02560df911a80ef0124037819e809301bc00380492126438403b82e70f1e219420d86b3046e44541468a3d070e0d8c044816d012a051a03bc00700c7079488d40498092124c037802500ee0b9c3c78865083608dc05080e10172038c2e0816300c6031427680ed07d6257a0b1c16b0732128c51e40e38cce44fa070c0770f1e0b9c20d80a1004a2f9c2a8804900de01ac0b680b703b216ec27680c58936199c8d2816321d90286037806c80ef01bc003815e80df0da406280490926038403b800702e643f40628865046e1e3c173806f0092124c012841b0d6643dc08c8f4b0b5a205c75080e3041612d405c80a10fb905ce06280490926038402484930bd6031403b811905ce1acc01281470b5a044e3338f5080ef0314024849301c2044c0248493023217ac06282e70d661e3c20d806f000e00940a380770b5a3dcc0b98a2b1edd044e02480c50926038402484930bd6031417386b30f1e106c4328237004a01bc044816d028e16b404a8387023212843338f82818b001c062811301c905ce003817282b704747374113821e03160038113077e012424985eb022601240378007004a056c062914302323dc42d6836701c63aec72482c10981031603780490926001c0128661228a04647ba85ad06ce038c16080c482e73afc2d68f7682b701ac00380250f1204647b886611ee9044e0c18049092617ac024806f004a044c331815b0b5a0d9c07182c10cce05cc0e5411380d601bc0128ccb011a1e2407182c10cc6044c4fc82010cce1fa47608f870fae1eca0adc66702323e1a098c119023a3c7a05ec1191e9d01be0248493000e01bc05e80e18bd62194173802500d60224098816d144902f602e90a50cb24282037c049092617ac00382050f1e00941738be70d660224071816d0dca0252024c15b0092001c03782e70f1e106c0fb406f800e056c0bd80498092001c0af836900de012400381de8163047c2c0406f80de174c430890f017a007c05880e101c5056e101815b000e07b421181fd03e608841118a2b22a6199c8b84223a1ea199c87f4221a2ee199c8ad41f3a13e199c85441ed8406056c003817a82b70124003815b02bf07b40af911a82b701241b48007040a056c55481e38cce078a0adc049000e056c0c181f321f5056e1938049000e0094146811f0fee083c0ad83870fb6174c936919303d22c544af420580ba429433090a68407080c8ba80070cce455a101c0070092080c8b5866122cd080e02482018cce198c8bf417b82f62b048aa41fd835a44420fbc1f722b2196c8a841f78cce19748b741f38cce198487c41ed8cce0796330911683c7198c8be41df823e056a0edc28d0d41072e3318667229d071e26384b303ed070626385b6837f196c88941ad8cce449a0cfc65d0cce44c20c7c66321d106368a18659228103960728bff22d1060e33186672201060632e866322d9043e331810e82f7198c333917282e73b042608e4c82db0b9c0128b4682d7199c876415f8cc644e20adc15b02bd058e4e1913682c3199c825415f844a41aa0adc225081901260248bce825f197409741558cba3fc20a9c6671cf50546331814f8cce40aa0a3c2e701c505061d183bb0a69038e012823512be) (ReplayFast.packedGroup 6 0x7742b78f62812f199c886406780e20142017c06300660054221802f00ce01fc04b81c312e212b40af809d184a20ec33391b1015b43b42b18eb0813b01c436082dd0d4e0a1c368892f073e12f2033c063002a00bc27b80ad00ce00cc32e80970032027204bc01500c6025a033c0331c6a38fc1468066815b01640178063002a13dc01980710d820144144800100ce197404b809d8926070c2ba8265013a4b0c5dc843e812f199c29b40679c86391c71f8e170e7e045470681c31c0e12d48ee88ba80b3018c01ac0af002900be019801500c6110c0178035035900be0318033002a016401780af016a019c0568097224102b611580f9015a0ae425180bc812f025c07c81c30b91025e14682b901b208ac2ba84c51d4e025c96140d9815a172405ec0730ba612ac254851303161324137855d0ea616ac21e4067a24a01cc2e9822b01f212a47b08eaf095a019c08a82fe816b43bc87590e321ce1cfc03985d3045603e42548f471d3e12b41804097895a025a057c44302bd0166019801500b206b2017c033002a110c7218e3b1c8e08ac07c8059006a02b42f482b91c0e38fc148802e813b44ac0c68ea8806b01cc01a4097851a076c3d18b2080ff199c722406380c601fc00a4063802a025c27b8063013a047433180af0cce0c9c0a7812f20663fe47118a2b0126119481291cb15ca1b9c52a820e815f0054019832709ee198c05380190aea070c961843f0cce12b422e8497107a20ec4208845105a1f5c45387870896083c2be828b07f23b0c76085bb03220e5413b40a7823a04640854063802a047409a803300e2005404b809d023a046433184f700c6029c193814f0d820a2410791cb0cce388c0498ff8814f00cc00a810b003215d40e18265258610fc2a484e702a213d4097409d802a0474333902e812f0054031811d0cce404a037c915133d018e019801500c601bc03fc11d0cce3b72037c06f012e01fc08e8119013a0c9c2e9890f00e6029c04086631056472c107828d1e2e40844d381bd0956144c08240a79c4a28ac70f409d8ba6243c7fd8a2b1fe501fe2e9890f00fe04747108081104a464c81885712045025e0378097023a027419380a7010220ac8e5820f0516054a053ce2503b2381204ec3271cda07647fd409780de047403f8097010220948c99031020239e204bc11d1c4101fe08e8ff680df110c08e806f014e04d2037c06f064e047403f8134810311940b5842a80ff174c0398195095a01fc040846519a20a2436081508103199c711407f8ba606540868e191ff6174c507807312f2110c0b98e6d01e201fc27a815480ff3fe42e9807309e6149c7fa81870c361d740d1855d028623f2037c11d088601bc0538fd680df04747eb844302e61974333820109ea45ea033c28b01b1018e0198059045602b400a844300e600d407c8063064e019c03f806f03b2123a03fca2b0261019e11580bd064e03e415c822b0232034c7a9802f805e1cfc55140638456047408c8f1a80b3174c115809d032a0fc41854035806a01fa02ac4f708ca2bea021c6671d6100ce00a80330077199c2534035892210540c480010dd61b9c36589ba806717ac01a811f002a047408c8fa1064e00cc7d28a2b03b23e7432e8e67121e134c2ac803b000201547cd80b50b0900ee95686671e6500d608f8553004e00d40008005002a0164021811f01720ccc16e86c1111e0a1c14483a5080e10243f687e707f608bc2838513046e09ac38682bf041607143ec80fb0f2a15bc09e8165023a384c7ca84650075010e01380430029016633180148087110c08f80430171015608e81ee806b005408f80b900ea0144019c6630665009e08c811f05ed0056003859f000e056c00a80ed000e056c03381df002a009c8888011223a38e401980552206016407181bd038a02bc03182f505661d5c03d855f006a444c23380f4806b0acc03281bd0dce1aac53c8559006a2c244d3407b802206fa031d115037a004488c80af0e7e0bd4246898715e10166003815b03be0054008828901c606f405782f480ab43842ba911909ba445414681c321c2447482883630b821692019c00702b6018a013c011014601a47ee811b20a206f42e981a703460f940a0401583be001c0ad911d00ce43847768d991b363a9403d80812222005471c802101d6009c88184b30382071c263865109e213ec88d88450856126432d859b0b7a2d02013c00b00420a2c2ba8b05029605bc21f835700aa0b9465540158d6a0a2c6cc80f1012e440c25988dd0982009c02c803316421174233846905860b2411b823f002a1e84531838910f244548f6869e812f03c414580190aea446404b9115258610fc256845d164210d43d091b104821fc441d911302ea2b2424b4097864a12d439f87a110f2076a040c15b000e077c040815b000e019c8708ea50516077c77680f102c6174c115807317f6218488184ad09da00cc59080150f360e1c3d380970351058e003815b01c501ee0ad800700ce4384752828b03be3bb488b807b222200740bb822880f7056c003806721c23a941458eed222e2e0c3f887a10fd61e9c16581df00f603c4040ce3901d601cc071407b810202fc0d581cf02fa1d648284067800e056c7768163222217547ab81e500ce00440cd816d1c7244547ee811b20a206f403d9103096207b488b83f105ba)))) (q (q (ReplayFast.packedGroup 6 0xe92050c285050e0a94280405380921b0416e828705261eac1fd404f849629b411781bb043500d636d807514820a8c58f8ba704f600d4027824b0142085a01ac2a30a461eea016c075020a1b0416e8907052600b4083402f80ea00bc029825f0069014e16f807500a60a940698ba6820f01d4577410588460022047c24f011d040626c82ab165d023e0c98779011d03f6127818503261de40d240f98ace147c0f340f58a2601cc2e884aa81e3001c7dc40ed800e3ee4072c6671f89038e8668b83215903864fe89c7219503661fa90db0cc62aaa059c66b0cd202ca06bc1fb0ad101a603481bd0ba6060a06ac0cb020e0db40d140d385a615aa066c6690cd6446a019c5cd006500fe934803f246d02e607081190171016639f8058818b096410c831501cd030e12c84110dde069434440bd8e82040a05cc11f1e4d02be3358669000e02bc88d40b597be2f8c274405980b2020a059c007223502c600380b08057001c01540b180561e2a057c6690cd60474056c007200d028e038850100fd024e049893a80af005c19a8057043502862f786f509f2191c2ec87ba80ff0a1c03f8282813b06f40328b0b134d026600b8337055a0872049cac70e89024600380b0811f298c0d28192811b001c07e408b8b1e0c5a042c39f042605bc06b4031810a0064018408589aa120a041c39513d501fe14c839f01ad01f60e580a080ef0544546406f821e0392036c01113190126024800880c7096c0454061851e020a02dc63b0be501668f089d880a3136c2bc92c2806b00d428986e70326298c2da877f047a28fc2364035941e00a430b87d48063134401880fa8067144c507402f867e1c34289802d8fda1daa013c009000e007485380070cd2422a00ec66b0cce423200ac61903e9002e32d8ffe80130024005806d0029002e00a80910013002400580330029002e00a802f0012002c01380630b86110c0168667003a2a2a016c0210cce3bf477485311e01009e00a802f0012002c010811f0172019c03880eb0232198c764400b805e0024013800b002a110c00ec0c51119002e004884b0029002601780150012002c00e80c5033d007600a800b015d003608b90548017002408e8015001600bc062812e8017002c08f80b9005e24cc004800d129e1acc1f4802d0232047403880eb026d003601a8015001a002c08f80b9005e24cc08e80510cba01dc80c801d1ce5014603880eb023204742f686591e3100d60058015023e02e401789330232047400480631356253c35983e9005a01c40758f0e801b0054005811f017200bc4998119023a00240c0894f0d660fa4006802d81660bbc187830900f9003603880eb1e25002e0048015005e00840058051023e047408c80a3018a00340478f91005a41c474283cf20e900b632e8014801b03140108051005a19740068f7f03b2397a016c65d1e9900360628654801700540178021023a04643318f1900164adc1994009802a016405a803500c601640178021002a00b4006800913861e848ec91a50b12016c75389330221016e01084bb010a279c3c0842b085e03bc094911f08ba3d6412b85868013008487184f70cba12c42c490e515ca20f441d82570d6611743d391b110420b048ca80c301de016c00580091e8e01fc74f400d8042437c88284f7001a3a8c4998158805b00d40318059002a00bc037809700c20084051828d0d6a00b410f819f0d660b0450c87e90fae083c1058365011a0a5c00592b7093d023625d8157048a137a030d0eb01463a7c25d829100c2133c0a3406f814602f4010818f0cc63ab432e912d04ae253c35982c107d20bbc0ab830f061a1174347805f00b6002c14a4035805e008401a88491326094c12b806e806b016401a407f8252279a02cc01500c600bc010802700fe023402c811f023a02e4499900d09ee3f4c0e38e7480b301fc0468021023e047408c80b91266024c005809909ee12c45718ae500b2117412b86890636016a04cc9331f9e39c401084c710f60c0c0cc409380423c4c27b8ae31e150236046807f0042047c08e80b91266035427b8e6d001a3f2a03fc02100fe047c08e8119017201c407586631e31020627b88ba804f005401780270042020408f81190146024c00592b70cce41ea049cf4f1cc23e1430581d8810300540178063004e0204010811f0232028c049800b256e058433390851456420a049c02101a6044c4e191d901260ca44008e648127008425d84c70f0210ac43d845d0d3e199c36c8ac31ef90206040808d823a3fca040c021023e0464040800b256e41048328a2b20c502067a48f6b14563d9a013c015005e0084221807500a2026403a80eb004d01fe03385ea80a301d4028406380c600bc046819f002901be0e6835680c700bc0468015023a04ba02cc65d1fa100be00a8063005e00ce3338ef4805f018c0198015005e01bc04084f700b2025c03f84650126472c3c38ae502d2199c256809d0cce067c89e8eb121da14e40f380cd0512497c7b1409d86863ac2040c06f005e0054031803300b201fc04b81ad0ba602045fd890f104a12b404e879d0cce02b205ec663221501be00a8063016a00bc031801500de01fc02a8096816b199c89b406f80b200bc0318033002a01fc0d685d310c22fec2768513012e11940408823105a112c333857d227a44fc89b855d00de) (ReplayFast.packedGroup 6 0x43461540158c9a1caa008c0410ef22b343374003800e13fc33180df000e011400a866700220514089801d00320cb400190d7003e0ffc0408055107638cc43a80790512040a00fc011028a1e141908e33051202f40bc401d803a199c00f90bf023e046481e80091e89007e08980150cce001c0088145217e12bc19384b3003e0ffc612883b0fae2084196820f041a04e414482370b22435a00fc32706420a2407989a0802b005433390c68033001c1a084ae802b044c3338007003200540228f45217e15d419692c3095a00a400e801f023e435c81e80510dce00c42e783cd07f100a600c86671e8a001c0228015217e224403180a30759007e39f832712da047c148903d001212ba00cc667023242fa008c02d05e2007c01680110ba601ec00f802d0031007e00885d3005a001c09840198cce00e2008c0750952004400c802912f213ac01780330c8a001c04580fa8023012c03a80110056007c00480350ade05240a683c5083e00b401a8007013629bc02f84890089012e0158171006b00bc03a803307220c62017c02d000e0052015c02d000e00ac0ce8014805700b401581e0805301d4003802d008a005401786e70066012c032802904fa157424e8206805b012401a802d00921b6c05a806f00a6010403e406f800e01ba020c24b008101161f98045219d006600c878903e205fc2ba822b0b9a03443ad826f12e101fe12780c48047008c03f4031803200c2042c4170185008e0388022808b19ac022407d8f1a0e7425b407b8cce40f2011c29f004501b60598fb480d71cfc14791df010501a60038fdc801b003408f80c680a71b6c03a8105049e014c05a80690ef603d45d34069849e1a1c14987790655000e15186e70ace03e4088840f0782000c0504065963229e45628a6307062cf2012c0010efa009202ec249058d0096000802504360bbc203833c80b7093c131823103762012022c44307e6197486a40418ef21a1a01ec667217d00de2ed85d6804f02cc8594015950a0362004c1bd00ca004493480090ba601a44d381a318060f940a080dd141d00260089269037a00dc2b9856f0012005491b803d134e0ef404e801100ca06f493480370ae615bc00480150156009c0f580fb0a960f6c0f480db01ba001c6018a79095a48dc14480250aea157c15086d30eda00fc089805d02761cbc39e8327019242cc23290b0807f001c542403d8ab200da013c01100ca06f493480370ae615bc0048015015648dc6018471034606cc074827907c6050200ac06501a9002601b856f0ae615d40089269000e06f4032800900f601f4013803f05120054055803d0212084c07d83230786173c4d381a3013a0e3c31182a704f21b5c0364015806e019403d81bd0ae615d401f856f00fa027c0208015054e138431f806a802b00541de8b0c802b06f403289a7002a173c202840907b60ada020c56f037a019423881a3077a173c0cb83db00b60a6c042813f02b900fe03e806500f6002401b856f0ae615d42af801124d2001c0de83530a0604d4022803f01de0104256821309c203ec2e789a703460eec0e7833b013a0dfc528868b058202340a283ff017e1e943d38821107a10bc61290c280fb01ec0de801100fa00fc10c407d801202bc0a2806500f6026401b856f0ae600449348007037a0a2415080d3027a16ec2e780fb021202ac07f854b00fa11c449080e280fb0e1c1f383e30152050a03dc009016101b610787dd234a2a141ff8aab02f601f42c481e280b70ef450483a280130194004810f00b60404158840905e9016e0088065021e00dc2ba81bd00b601ae2ac812c808b0d4c2a68502806f00dc09b8116806f0d0444d806d06fa05940089269000e06f40328121008a0d4c2818135019603bc256847103460d2c1dd83e70b7610240e9807b131202bc10c8025019e051411b86d7093220f43ca80372166198c85d4037823a00dc0354045913601b41be801124d2001c0de806501d6051c0128137070a29dc05782a90562011414e81e903a61a2c326847113ae0f9c36880e0828f226c036837d037a01940a3800904220aa40ea81d3045d051e05880eb91360f0c04e85cb0b9e16ec144806d002249a400381bd00ca03ac4b2803d02e202ac07d84ad068e152c09e81d3015e051424c88450f0e038c238838707ce09d40a1c6d5028642b2071c0ab095a0ffc24c88450f0e0e3436a80e3028602a4114852b2175050e33190ae827b0e8c00a40cb837a01940088353026a032c4c491f7081227ba09dd297218a231c8644137913601b41be878b00f648241dd85c6826b01941a9803d169904c681d811f2165045e032807b037a226c20283bb002901ae0358e15003e3c22089d0bd023a3f0a07bc28f137a10bc412879d23263044590827313d603dc46b83d114b500560d380150341017602e908a818b0314073830f04290436326872b0cdd02de08680b710950436003810c82230a8c518410d9df602dc3308ef8816f043400480b70203005c53682ab0202086205bc0070012005c536840905ca044410c822f04620fb41f583e1000a1b5c36885450d4e22d40d080b717f606e409d41118012001c127888c821f1254004410d916617f2083cedb023a3bca082c24f0db60a8c0d7877b01eb06d410b40d381320272016c05301ea00b2029c07505ba223c02989070fda)) (q (ReplayFast.packedGroup 5 0x184123887f1112222c440888316be1fec17e885524ea18dc91785690e96020c33380b30e420b3c223812b000a0454092824306a20dc440481f903fe0302015c0290976008c015819910f221ec8ec8787085627ac23083af005900ae1dc828f097600c4608802b005e0292018c3b909761e74412803080570ee425d802b006310ac017c461005b04a42f080d680570ee42f084bb23b2018432e88d711121b7c09481b680530a3c25d8023085e26f4411882510564764416879d232621b48e58c111346021c61b89eb03320c1c29f83b90bce0f44333802901060184059865d11ae03dc8f6887f1112222c441804d05fa1b7c93a922f017606dc08a812702460d44325824310161c842cb85a1089500a61dc81671156009e406800b0735008e3338023023640ca011c001099e002c00c839902363f8c03689eb00921fc48ec878102f23f841b08e168033008c0108023000e009c00580192125009e0058023000e446c3308095011e445a011c00b016600f4003804902be023c0cf40218016003a00fc01b0002093c5238b2901fa2f6415d40178022291a005c007023a007c05780210046009c2ed80f11ffa002400b8089005600a40038e6f1fda12cc536801700023f34803800b1666093c523807f01ce0a2415d86e70452400a005c007001500a600f80af023a009c07880070042176c00490051cde00047e68971095a4024803806b0cc2400480180fd0015009e010811d004e029c00f8029025d00ae08e80011d9e02dc0838e4f1db2016476f40299666005c5238a6d0012093c000800700fe039c03b86e70575009e057811d01d9008e011811d0232001c08580368047047401085d3003e005c039800710c2008c25c861b08ae163c2d48027015e001c076866f0265009e32e865b0159008e43085d3000e0dac2ae856f079601da010c091023a047c3338fa2803f007c08e8007009203c43349006803f0474024866b01c900661048049001f001c013400d800e3bb2000c00d000219ac33480ac801b04740598000800b0a440958129041e27b44f34003836a0af2000c0010006001c007811d000a054401b40038032000c00282dd00b5000600380050032000c00f82dd001a01c403380230002013a006c00d0cba02e200fc007001e04640028994803b153c379400f800a14dc3338007006d001600c8341000600141f78018800b003c00280030032005c0108405080e0b6400e802301250076007800500060b6414180190422003c002800305b20a1c1f0822e801f00648e880710032005c001804700ae22441f783750362024c16c83e1001d006602480028023004412780e7159a) (q (ReplayFast.packedGroup 4 0xd8c0e84005800a002c00b800900750016002801d0016025a00ec0150092007c00840058016010c2128667003244dc002910c8037004416b82e50092006400082190efa492c0e48017800e002c00b86670bad005e0058536802b002c003819f0129004601f801500de004400580190002198c85d8049002e3f941278263157e1dec00e8309004a046c0049058802f006c00b4015802a0d6200ec01100160064899910b000a3ab2008c01d004201bc00c804900221dea00ec021002b01bc00c8049049e004402e821706e6039c00e80150de50076073801d0d15001601480050046198c32e802b0ac215940168c37004e27aa016c28f09761fc43f487a110ea304404381990d3e235c3a381d6804f19743318029051e001425d802307a200b43ce87a1104a21e421581990d3e117c39f874705f6009c123402d87a20b04002802b0aca158433186670cd600a414784bb0046304404382f9075e06dc3df87fb059e302c0058e45217e32e4024402b8cba198c014828f000a12ec011842f137a20943ce919310da30440438c3713d6066446b83b907a21cfc013c02710fd00a63338001001643b2002c0050002002c875400589760a3c014802b0a5a021c232846108be118c3cd879f0f421e9c3f88879186e27ac0cc869f0d3a0ec41e885df05f6) (ReplayFast.packedGroup 2 0xb000e0334000803d001d00060088049002a093c1b08865000a000c00e800b00320004003911d1d4a438471c9119222a003488184bb0e7e302c3d18198800700140088049002a093c43280850032000400380130efa006c00580690eaa005c131911d2232445400681c90012000c39f83eb20a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37594 : (runProg 6 (evenMask 217) (s37594,get4 s37594 0) p37594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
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
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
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
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h75 h105 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u122 := (R u121 (R u113 (R u105 Z2927 105) 113) 121)
  have u123 := (R u121 (R u113 (R u105 Z2933 105) 113) 121)
  have u125 := (R u121 (R u113 (R u105 Z2936 105) 113) 121)
  have u89 := (R u121 (R u113 (R u105 Z2939 105) 113) 121)
  have good : Claims4 f s37594 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3559,(R Z7365 u75 75),(R u65 Z19 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5266,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1640 32),Z5852,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2403 48),(R (R Z6708 u122 122) u125 125),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z3827,(R Z7485 u125 125),(R (R Z268 u2 2) u5 5)⟩,⟨(R (R Z1090 u81 81) u117 117),Z5417,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1854,Z6062,Z1854,Z1854⟩,⟨Z2672,(R Z6935 u89 89),Z2672,Z2672⟩⟩,⟨⟨Z378,Z4840,(R Z7683 u123 123),Z378⟩,⟨(R u32 Z1216 32),Z5543,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1996,(R Z6274 u75 75),Z1996,Z1996⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7165 u123 123),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z622,Z5063,Z622,Z622⟩,⟨(R u96 Z1456 96),Z5720,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2206,Z6462,Z2206,Z2206⟩,⟨Z3318,(R Z7284 u122 122),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R Z7388 u75 75),(R u65 Z117 65)⟩,⟨(R u51 Z945 51),Z5306,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u96 Z1657 96),Z5874,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2435 112),(R (R Z6776 u75 75) u122 122),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z290,Z3864,Z7533,Z290⟩,⟨Z1127,Z5440,Z1127,Z1127⟩,⟨Z1906,Z6116,Z1906,Z1906⟩,⟨(R (R Z2759 u50 50) u53 53),Z6973,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z459,Z4882,(R Z7707 u89 89),Z459⟩,⟨(R (R Z1276 u17 17) u57 57),Z5581,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2025,Z6312,Z2025,Z2025⟩,⟨Z3073,Z7190,Z3073,Z3073⟩⟩,⟨⟨(R Z665 u73 73),Z5125,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R Z1513 u89 89),Z5751,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u48 Z2259 48),(R Z6504 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3378,(R (R Z7304 u75 75) u122 122),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z174,Z3666,Z7424,Z174⟩,⟨Z1005,Z5353,Z1005,Z1005⟩,⟨(R (R Z1763 u97 97) u114 114),Z5970,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u112 Z2475 112),(R Z6835 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3886,(R (R Z7587 u89 89) u125 125),(R (R Z322 u3 3) u5 5)⟩,⟨Z1148,Z5476,Z1148,Z1148⟩,⟨Z1950,(R Z6168 u125 125),Z1950,Z1950⟩,⟨(R u51 Z2805 51),(R Z7032 u123 123),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z503,Z4940,Z7735,Z503⟩,⟨(R (R Z1358 u89 89) u122 122),Z5649,(R (R Z1358 u89 89) u122 122),(R (R Z1358 u89 89) u122 122)⟩,⟨(R u112 Z2058 112),Z6352,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3165,(R Z7216 u89 89),Z3165,Z3165⟩⟩,⟨⟨Z706,Z5187,Z706,Z706⟩,⟨(R u96 Z1549 96),Z5784,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2315,(R Z6568 u125 125),Z2315,Z2315⟩,⟨Z3452,(R Z7328 u75 75),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z193,Z3739,Z7448,Z193⟩,⟨Z1036,Z5380,Z1036,Z1036⟩,⟨Z1820,(R Z6020 u122 122),Z1820,Z1820⟩,⟨(R u51 (R u49 Z2586 49) 51),Z6912,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨Z346,Z4800,(R Z7634 u89 89),Z346⟩,⟨Z1190,Z5507,Z1190,Z1190⟩,⟨Z1971,(R Z6234 u75 75),Z1971,Z1971⟩,⟨Z2864,(R Z7071 u89 89),Z2864,Z2864⟩⟩,⟨⟨(R u9 Z528 9),Z5010,(R Z7785 u123 123),(R u9 Z528 9)⟩,⟨(R u32 Z1419 32),Z5689,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2153,(R Z6406 u89 89),Z2153,Z2153⟩,⟨Z3225,(R (R Z7245 u89 89) u122 122),Z3225,Z3225⟩⟩,⟨⟨Z743,Z5225,Z743,Z743⟩,⟨(R u96 Z1599 96),Z5814,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2361 48),(R Z6624 u123 123),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3510,(R (R Z7347 u75 75) u89 89),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3585,(R (R Z7369 u75 75) u125 125),(R u65 Z62 65)⟩,⟨Z883,Z5274,Z883,Z883⟩,⟨(R u96 Z1645 96),Z5861,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2407 48),Z6750,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z275,Z3831,Z7491,Z275⟩,⟨Z1095,Z5427,Z1095,Z1095⟩,⟨Z1864,Z6080,Z1864,Z1864⟩,⟨(R (R Z2677 u114 114) u115 115),Z6942,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z392,Z4850,(R Z7692 u89 89),Z392⟩,⟨(R u96 Z1229 96),Z5551,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2009,(R (R Z6282 u75 75) u122 122),Z2009,Z2009⟩,⟨Z3005,(R Z7175 u75 75),Z3005,Z3005⟩⟩,⟨⟨(R u9 Z630 9),Z5068,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1475,Z5727,Z1475,Z1475⟩,⟨Z2214,Z6478,Z2214,Z2214⟩,⟨Z3331,(R Z7289 u125 125),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,(R (R Z7392 u75 75) u122 122),(R u65 Z130 65)⟩,⟨Z970,Z5312,Z970,Z970⟩,⟨(R (R Z1733 u33 33) u50 50),Z5895,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2458 48),(R Z6795 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z294,Z3871,(R Z7544 u123 123),Z294⟩,⟨Z1133,Z5454,Z1133,Z1133⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6126 u89 89),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2780,(R Z6986 u89 89),Z2780,Z2780⟩⟩,⟨⟨(R u9 Z466 9),Z4903,(R (R Z7711 u89 89) u125 125),(R u9 Z466 9)⟩,⟨Z1317,Z5586,Z1317,Z1317⟩,⟨Z2029,Z6319,Z2029,Z2029⟩,⟨(R (R Z3100 u122 122) u123 123),Z7194,(R (R Z3100 u122 122) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨(R Z670 u73 73),Z5139,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R (R Z1517 u89 89) u125 125),Z5758,(R (R Z1517 u89 89) u125 125),(R (R Z1517 u89 89) u125 125)⟩,⟨(R u112 Z2273 112),(R Z6520 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3393,(R (R Z7309 u75 75) u89 89),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z179,Z3675,(R Z7431 u122 122),Z179⟩,⟨Z1016,Z5362,Z1016,Z1016⟩,⟨(R u51 Z1773 51),Z5980,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2479 112),Z6852,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z330,Z4742,(R Z7596 u125 125),Z330⟩,⟨Z1162,Z5480,Z1162,Z1162⟩,⟨Z1955,Z6175,Z1955,Z1955⟩,⟨Z2822,Z7049,Z2822,Z2822⟩⟩,⟨⟨(R Z507 u73 73),Z4959,Z7755,(R Z507 u73 73)⟩,⟨Z1374,Z5659,Z1374,Z1374⟩,⟨(R u112 Z2067 112),Z6368,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3180,Z7228,Z3180,Z3180⟩⟩,⟨⟨Z720,Z5193,Z720,Z720⟩,⟨(R u96 Z1559 96),Z5788,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u105 Z2326 105),Z6580,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3458,(R (R Z7332 u75 75) u89 89),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3759,Z7457,(R u65 Z227 65)⟩,⟨Z1040,Z5389,Z1040,Z1040⟩,⟨Z1831,Z6034,Z1831,Z1831⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z6919 u75 75),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z350,Z4807,(R Z7639 u89 89),Z350⟩,⟨Z1195,Z5525,Z1195,Z1195⟩,⟨Z1975,(R Z6244 u75 75),Z1975,Z1975⟩,⟨Z2869,(R Z7116 u123 123),Z2869,Z2869⟩⟩,⟨⟨Z588,Z5026,(R Z7792 u123 123),Z588⟩,⟨(R u32 Z1426 32),Z5696,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2159 u41 41),Z6418,(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨(R (R Z3258 u123 123) u125 125),(R Z7255 u123 123),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨Z764,Z5235,Z764,Z764⟩,⟨(R u96 Z1603 96),Z5827,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2375 112),(R Z6664 u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3517,(R (R (R Z7351 u75 75) u89 89) u123 123),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3613,(R (R Z7374 u75 75) u122 122),(R u65 Z66 65)⟩,⟨Z920,Z5287,Z920,Z920⟩,⟨(R u96 Z1649 96),Z5865,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2411 48),(R Z6761 u122 122),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z282,Z3848,(R Z7512 u89 89),Z282⟩,⟨Z1114,Z5432,Z1114,Z1114⟩,⟨Z1870,(R Z6096 u123 123),Z1870,Z1870⟩,⟨Z2734,(R Z6948 u89 89),Z2734,Z2734⟩⟩,⟨⟨Z404,Z4860,(R Z7697 u89 89),Z404⟩,⟨(R u96 Z1238 96),Z5558,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2016,(R (R Z6292 u75 75) u125 125),Z2016,Z2016⟩,⟨(R u51 Z3016 51),(R Z7179 u75 75),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z646,Z5089,Z646,Z646⟩,⟨Z1482,Z5743,Z1482,Z1482⟩,⟨Z2242,(R Z6490 u125 125),Z2242,Z2242⟩,⟨Z3339,(R Z7295 u75 75),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z159,Z3653,(R (R (R Z7396 u75 75) u122 122) u125 125),Z159⟩,⟨(R (R Z985 u81 81) u115 115),Z5324,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1749,(R Z5951 u125 125),Z1749,Z1749⟩,⟨(R u48 Z2463 48),(R Z6815 u122 122),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z298,Z3876,(R Z7578 u89 89),Z298⟩,⟨Z1140,Z5461,Z1140,Z1140⟩,⟨Z1930,Z6138,Z1930,Z1930⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z6990 u89 89) u123 123),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z475,Z4915,(R (R Z7721 u89 89) u123 123),Z475⟩,⟨Z1329,Z5603,Z1329,Z1329⟩,⟨(R u48 Z2038 48),Z6332,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3108,(R Z7199 u122 122),Z3108,Z3108⟩⟩,⟨⟨Z680,Z5156,Z680,Z680⟩,⟨(R u32 Z1523 32),Z5765,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2280 112),(R (R Z6530 u89 89) u125 125),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3399,(R (R Z7318 u75 75) u123 123),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z185,Z3710,(R Z7435 u89 89),Z185⟩,⟨Z1022,Z5370,Z1022,Z1022⟩,⟨Z1800,Z5992,Z1800,Z1800⟩,⟨(R u112 Z2483 112),Z6891,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z334,Z4759,Z7608,Z334⟩,⟨Z1175,Z5487,Z1175,Z1175⟩,⟨Z1959,Z6196,Z1959,Z1959⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z7057 u75 75) u89 89),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z511,Z4981,Z7770,Z511⟩,⟨Z1386,Z5669,Z1386,Z1386⟩,⟨(R u112 Z2074 112),Z6384,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3204,(R Z7236 u123 123),Z3204,Z3204⟩⟩,⟨⟨Z735,Z5203,Z735,Z735⟩,⟨(R u32 Z1574 32),Z5805,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2336,(R Z6592 u122 122),Z2336,Z2336⟩,⟨Z3464,(R Z7337 u75 75),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3763,(R Z7476 u122 122),(R u65 Z237 65)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5405,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1843,(R Z6040 u75 75),Z1843,Z1843⟩,⟨(R u51 Z2634 51),(R Z6924 u75 75),(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨Z354,Z4812,(R Z7649 u122 122),Z354⟩,⟨Z1199,Z5530,Z1199,Z1199⟩,⟨Z1981,(R (R Z6252 u75 75) u89 89),Z1981,Z1981⟩,⟨Z2878,(R Z7123 u89 89),Z2878,Z2878⟩⟩,⟨⟨Z606,Z5053,(R Z7810 u123 123),Z606⟩,⟨Z1437,Z5704,Z1437,Z1437⟩,⟨(R u105 Z2167 105),Z6436,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7261,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z773 u75 75),Z5247,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1607 96),Z5835,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2385 112),Z6676,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3524,(R Z7356 u75 75),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3617,(R Z7384 u75 75),(R u65 Z70 65)⟩,⟨(R (R Z932 u81 81) u114 114),Z5298,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1653 96),Z5869,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2431 112),(R Z6769 u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z286,Z3860,(R Z7518 u89 89),Z286⟩,⟨Z1122,Z5436,Z1122,Z1122⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6106 u75 75),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2754,(R Z6960 u89 89),Z2754,Z2754⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z4870,(R (R Z7702 u89 89) u122 122),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u96 Z1245 96),Z5565,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2021,Z6304,Z2021,Z2021⟩,⟨Z3052,(R Z7184 u75 75),Z3052,Z3052⟩⟩,⟨⟨Z653,Z5116,Z653,Z653⟩,⟨Z1486,Z5747,Z1486,Z1486⟩,⟨(R u48 Z2249 48),(R Z6497 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3372,(R Z7299 u75 75),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3660,(R Z7412 u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨Z992,Z5336,Z992,Z992⟩,⟨(R (R Z1759 u97 97) u114 114),Z5963,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2471 48),(R Z6830 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z309,Z3880,(R Z7583 u89 89),Z309⟩,⟨Z1144,Z5468,Z1144,Z1144⟩,⟨Z1942,Z6152,Z1942,Z1942⟩,⟨(R u51 Z2794 51),Z7004,(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z498,Z4928,(R (R Z7728 u89 89) u123 123),Z498⟩,⟨(R Z1354 u89 89),Z5623,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u48 Z2045 48),(R Z6342 u123 123),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7204 u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z695,Z5183,Z695,Z695⟩,⟨(R u32 Z1535 32),Z5776,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2287 112),Z6552,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3436,(R Z7323 u75 75),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z189,Z3716,(R Z7440 u89 89),Z189⟩,⟨Z1028,Z5376,Z1028,Z1028⟩,⟨(R (R Z1815 u97 97) u115 115),Z6006,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u51 (R u49 Z2576 49) 51),(R Z6906 u89 89),(R u51 (R u49 Z2576 49) 51),(R u51 (R u49 Z2576 49) 51)⟩⟩,⟨⟨Z342,Z4774,(R Z7627 u122 122),Z342⟩,⟨Z1185,Z5501,Z1185,Z1185⟩,⟨Z1966,Z6220,Z1966,Z1966⟩,⟨Z2840,(R Z7063 u75 75),Z2840,Z2840⟩⟩,⟨⟨Z519,Z4993,(R Z7774 u123 123),Z519⟩,⟨(R (R (R Z1410 u75 75) u89 89) u123 123),Z5681,(R (R (R Z1410 u75 75) u89 89) u123 123),(R (R (R Z1410 u75 75) u89 89) u123 123)⟩,⟨(R u121 (R u105 Z2115 105) 121),(R Z6398 u125 125),(R u121 (R u105 Z2115 105) 121),(R u121 (R u105 Z2115 105) 121)⟩,⟨(R Z3208 u125 125),(R Z7240 u89 89),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z739,Z5213,Z739,Z739⟩,⟨(R u32 Z1578 32),Z5810,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2350 48),Z6608,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3489,(R (R Z7341 u75 75) u123 123),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z261,Z3816,(R Z7480 u122 122),Z261⟩,⟨Z1070,Z5413,Z1070,Z1070⟩,⟨Z1847,Z6048,Z1847,Z1847⟩,⟨Z2646,(R (R Z6929 u75 75) u122 122),Z2646,Z2646⟩⟩,⟨⟨Z366,Z4829,Z7656,Z366⟩,⟨(R u32 Z1209 32),Z5538,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1991,(R Z6262 u75 75),Z1991,Z1991⟩,⟨Z2958,Z7141,Z2958,Z2958⟩⟩,⟨⟨Z617,Z5058,(R Z7838 u123 123),Z617⟩,⟨(R u96 Z1446 96),Z5712,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2180,(R Z6448 u125 125),Z2180,Z2180⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7279,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5254,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1633 32),Z5846,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2389 112),(R Z6692 u122 122),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3533,(R (R Z7360 u75 75) u123 123),Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3564,(R Z7366 u75 75),(R u65 Z20 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5267,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1642 32),Z5857,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2404 48),(R (R Z6712 u123 123) u125 125),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3828,(R (R Z7486 u122 122) u123 123),(R (R Z269 u2 2) u5 5)⟩,⟨(R (R Z1091 u81 81) u117 117),Z5418,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1856,Z6063,Z1856,Z1856⟩,⟨Z2673,Z6936,Z2673,Z2673⟩⟩,⟨⟨Z379,Z4843,(R Z7688 u89 89),Z379⟩,⟨(R u32 Z1218 32),Z5547,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1997,(R Z6276 u75 75),Z1997,Z1997⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7168 u123 123),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u9 Z624 9),Z5064,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1457 96),Z5721,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2208,Z6464,Z2208,Z2208⟩,⟨Z3322,(R Z7285 u123 123),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R (R Z7389 u75 75) u122 122),(R u65 Z118 65)⟩,⟨(R u51 Z954 51),Z5307,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u96 Z1658 96),Z5879,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2436 112),(R (R Z6777 u75 75) u123 123),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z291,Z3866,Z7534,Z291⟩,⟨Z1128,Z5441,Z1128,Z1128⟩,⟨(R (R Z1918 u97 97) u117 117),Z6118,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2774,(R Z6982 u89 89),Z2774,Z2774⟩⟩,⟨⟨(R u9 Z460 9),Z4888,(R Z7708 u89 89),(R u9 Z460 9)⟩,⟨Z1307,Z5582,Z1307,Z1307⟩,⟨Z2026,Z6315,Z2026,Z2026⟩,⟨Z3077,(R Z7191 u89 89),Z3077,Z3077⟩⟩,⟨⟨(R Z666 u73 73),Z5128,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R (R Z1514 u89 89) u125 125),Z5752,(R (R Z1514 u89 89) u125 125),(R (R Z1514 u89 89) u125 125)⟩,⟨(R u48 Z2260 48),(R Z6512 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3380,(R (R Z7305 u75 75) u123 123),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z175,Z3668,Z7425,Z175⟩,⟨Z1012,Z5357,Z1012,Z1012⟩,⟨Z1765,Z5972,Z1765,Z1765⟩,⟨(R u112 Z2476 112),(R (R Z6836 u89 89) u122 122),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4733,Z7588,(R (R Z323 u3 3) u5 5)⟩,⟨Z1151,Z5477,Z1151,Z1151⟩,⟨Z1951,(R Z6170 u75 75),Z1951,Z1951⟩,⟨(R u51 Z2806 51),(R (R Z7036 u123 123) u125 125),(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨Z504,Z4942,Z7737,Z504⟩,⟨(R Z1359 u122 122),Z5651,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R u112 Z2061 112),Z6356,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3166,Z7221,Z3166,Z3166⟩⟩,⟨⟨Z714,Z5189,Z714,Z714⟩,⟨(R u96 Z1556 96),Z5785,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2317 u41 41),Z6570,(R Z2317 u41 41),(R Z2317 u41 41)⟩,⟨Z3454,(R (R Z7329 u75 75) u122 122),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3741,(R Z7450 u122 122),(R u65 Z221 65)⟩,⟨Z1037,Z5381,Z1037,Z1037⟩,⟨Z1821,(R Z6024 u123 123),Z1821,Z1821⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z6914 u122 122),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z347,Z4802,(R Z7635 u89 89),Z347⟩,⟨Z1191,Z5508,Z1191,Z1191⟩,⟨Z1972,(R Z6238 u75 75),Z1972,Z1972⟩,⟨Z2865,(R Z7084 u89 89),Z2865,Z2865⟩⟩,⟨⟨Z531,Z5011,Z7787,Z531⟩,⟨(R u32 Z1420 32),Z5692,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2154,(R Z6408 u89 89),Z2154,Z2154⟩,⟨Z3234,(R (R Z7246 u89 89) u123 123),Z3234,Z3234⟩⟩,⟨⟨Z747,Z5227,Z747,Z747⟩,⟨(R u96 Z1600 96),Z5815,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2362 48),(R Z6628 u125 125),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3512,(R (R Z7348 u75 75) u89 89),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3586,(R Z7371 u75 75),(R u65 Z63 65)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5276,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1646 96),Z5862,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2408 48),Z6751,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z276,Z3832,Z7492,Z276⟩,⟨Z1101,Z5429,Z1101,Z1101⟩,⟨Z1865,Z6084,Z1865,Z1865⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z6943 u122 122),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z400,Z4854,(R Z7693 u89 89),Z400⟩,⟨(R u96 Z1232 96),Z5553,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2010,(R (R Z6284 u75 75) u122 122),Z2010,Z2010⟩,⟨Z3006,(R Z7176 u75 75),Z3006,Z3006⟩⟩,⟨⟨(R u9 Z631 9),Z5072,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1479,Z5728,Z1479,Z1479⟩,⟨(R u105 Z2217 105),Z6480,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3333,(R (R Z7290 u122 122) u123 123),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3641,(R (R Z7393 u75 75) u123 123),(R Z139 u75 75)⟩,⟨Z979,Z5313,Z979,Z979⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5930,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2459 48),Z6796,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z295,Z3873,(R Z7567 u89 89),Z295⟩,⟨Z1134,Z5455,Z1134,Z1134⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6128 u89 89),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z6987 u89 89),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨(R u9 Z469 9),Z4904,(R Z7718 u89 89),(R u9 Z469 9)⟩,⟨Z1322,Z5592,Z1322,Z1322⟩,⟨Z2030,Z6320,Z2030,Z2030⟩,⟨(R (R Z3101 u122 122) u123 123),Z7196,(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨Z671,Z5143,Z671,Z671⟩,⟨(R (R Z1518 u89 89) u125 125),Z5759,(R (R Z1518 u89 89) u125 125),(R (R Z1518 u89 89) u125 125)⟩,⟨(R u112 Z2274 112),(R (R Z6522 u89 89) u122 122),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3394,(R Z7311 u75 75),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z180,Z3677,(R Z7432 u123 123),Z180⟩,⟨Z1017,Z5363,Z1017,Z1017⟩,⟨(R (R Z1787 u3 3) u33 33),Z5984,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2480 112),(R Z6854 u123 123),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z331,Z4744,Z7599,Z331⟩,⟨Z1164,Z5483,Z1164,Z1164⟩,⟨Z1956,Z6184,Z1956,Z1956⟩,⟨Z2823,(R Z7053 u75 75),Z2823,Z2823⟩⟩,⟨⟨(R Z508 u73 73),Z4963,(R Z7762 u125 125),(R Z508 u73 73)⟩,⟨Z1375,Z5661,Z1375,Z1375⟩,⟨(R u112 Z2070 112),Z6370,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3181,Z7229,Z3181,Z3181⟩⟩,⟨⟨Z721,Z5196,Z721,Z721⟩,⟨(R u96 Z1560 96),Z5792,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u105 Z2328 105),Z6584,(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3460,(R Z7333 u75 75),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3760,(R Z7459 u123 123),(R u65 Z231 65)⟩,⟨Z1041,Z5393,Z1041,Z1041⟩,⟨Z1834,Z6035,Z1834,Z1834⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R Z6921 u75 75) u89 89),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z351,Z4808,(R (R Z7640 u89 89) u122 122),Z351⟩,⟨Z1196,Z5526,Z1196,Z1196⟩,⟨Z1976,(R Z6246 u75 75),Z1976,Z1976⟩,⟨Z2870,(R Z7118 u89 89),Z2870,Z2870⟩⟩,⟨⟨Z590,Z5027,(R (R Z7794 u122 122) u123 123),Z590⟩,⟨(R u32 Z1430 32),Z5697,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2162,Z6428,Z2162,Z2162⟩,⟨(R (R Z3260 u123 123) u125 125),(R Z7256 u125 125),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨Z765,Z5236,Z765,Z765⟩,⟨(R u96 Z1604 96),Z5832,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2376 112),(R Z6666 u123 123),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3519,(R (R (R Z7352 u75 75) u89 89) u125 125),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3614,(R (R Z7375 u75 75) u123 123),(R u65 Z67 65)⟩,⟨Z921,Z5289,Z921,Z921⟩,⟨(R u96 Z1650 96),Z5866,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2428 112),(R Z6764 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z283,Z3854,(R Z7513 u89 89),Z283⟩,⟨Z1116,Z5433,Z1116,Z1116⟩,⟨Z1871,(R Z6098 u125 125),Z1871,Z1871⟩,⟨Z2748,Z6950,Z2748,Z2748⟩⟩,⟨⟨Z405,Z4861,(R Z7699 u89 89),Z405⟩,⟨(R u96 Z1241 96),Z5562,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2017,Z6296,Z2017,Z2017⟩,⟨(R u51 Z3017 51),(R Z7180 u75 75),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z647,Z5101,Z647,Z647⟩,⟨Z1483,Z5744,Z1483,Z1483⟩,⟨(R u48 Z2243 48),(R Z6492 u125 125),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3341,(R (R Z7296 u75 75) u89 89),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z160,Z3654,(R (R (R Z7397 u75 75) u123 123) u125 125),Z160⟩,⟨(R (R Z986 u81 81) u115 115),Z5330,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1751,Z5956,Z1751,Z1751⟩,⟨(R u48 Z2465 48),(R Z6816 u123 123),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z299,Z3877,(R Z7579 u89 89),Z299⟩,⟨Z1141,Z5462,Z1141,Z1141⟩,⟨Z1931,Z6140,Z1931,Z1931⟩,⟨(R Z2786 u114 114),(R Z6998 u122 122),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z478,Z4916,(R Z7723 u89 89),Z478⟩,⟨Z1333,Z5607,Z1333,Z1333⟩,⟨(R u48 Z2039 48),Z6334,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3109,(R Z7200 u123 123),Z3109,Z3109⟩⟩,⟨⟨Z690,Z5158,Z690,Z690⟩,⟨(R u32 Z1532 32),Z5767,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2281 112),(R (R Z6532 u89 89) u125 125),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3432,(R Z7320 u75 75),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z186,Z3712,(R Z7436 u89 89),Z186⟩,⟨Z1023,Z5371,Z1023,Z1023⟩,⟨Z1809,Z5994,Z1809,Z1809⟩,⟨(R u112 Z2484 112),Z6902,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z335,Z4761,Z7619,Z335⟩,⟨Z1178,Z5491,Z1178,Z1178⟩,⟨Z1960,Z6200,Z1960,Z1960⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7058 u75 75),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨(R u9 Z513 9),Z4984,Z7771,(R u9 Z513 9)⟩,⟨(R (R Z1407 u75 75) u89 89),Z5671,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u112 Z2076 112),Z6388,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3205 u122 122) u125 125),(R Z7237 u125 125),(R (R Z3205 u122 122) u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨Z736,Z5208,Z736,Z736⟩,⟨(R u32 Z1575 32),Z5807,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u105 Z2339 105),(R Z6596 u123 123),(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3465,(R Z7338 u75 75),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3764,(R Z7477 u123 123),(R u65 Z238 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5409,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1844,Z6042,Z1844,Z1844⟩,⟨(R u51 Z2636 51),(R Z6926 u75 75),(R u51 Z2636 51),(R u51 Z2636 51)⟩⟩,⟨⟨Z356,Z4814,(R Z7651 u125 125),Z356⟩,⟨Z1200,Z5531,Z1200,Z1200⟩,⟨Z1988,(R Z6254 u75 75),Z1988,Z1988⟩,⟨Z2890,(R (R Z7125 u89 89) u122 122),Z2890,Z2890⟩⟩,⟨⟨(R Z612 u75 75),Z5054,(R Z7813 u123 123),(R Z612 u75 75)⟩,⟨(R u96 Z1440 96),Z5706,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u105 Z2169 105),(R Z6440 u122 122),(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7262 u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z774,Z5249,Z774,Z774⟩,⟨(R u96 Z1608 96),Z5836,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2386 112),(R Z6680 u122 122),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3525,(R Z7357 u75 75),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3618,(R (R Z7385 u75 75) u122 122),(R u65 Z71 65)⟩,⟨(R (R Z933 u81 81) u114 114),Z5303,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1654 96),Z5870,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2432 112),(R Z6770 u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z287,Z3861,(R (R Z7520 u89 89) u123 123),Z287⟩,⟨Z1124,Z5437,Z1124,Z1124⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6108 u75 75),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2755 u50 50) u53 53),Z6962,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4874,(R (R Z7703 u89 89) u123 123),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1247 96),Z5573,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2022,(R Z6306 u89 89),Z2022,Z2022⟩,⟨Z3054,(R (R Z7185 u75 75) u122 122),Z3054,Z3054⟩⟩,⟨⟨Z654,Z5117,Z654,Z654⟩,⟨Z1489,Z5748,Z1489,Z1489⟩,⟨(R u48 Z2253 48),(R Z6499 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3373,(R Z7301 u75 75),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3661,Z7414,(R (R Z165 u2 2) u3 3)⟩,⟨Z993,Z5337,Z993,Z993⟩,⟨(R Z1760 u97 97),Z5964,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2472 112),(R Z6831 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z310,Z3881,(R Z7584 u89 89),Z310⟩,⟨Z1145,Z5469,Z1145,Z1145⟩,⟨Z1943,Z6156,Z1943,Z1943⟩,⟨Z2795,Z7005,Z2795,Z2795⟩⟩,⟨⟨Z499,Z4932,(R (R Z7729 u89 89) u125 125),Z499⟩,⟨(R (R Z1355 u89 89) u122 122),Z5624,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R u48 Z2047 48),(R Z6344 u123 123),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7209,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z697,Z5184,Z697,Z697⟩,⟨(R u96 Z1546 96),Z5779,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2295,Z6556,Z2295,Z2295⟩,⟨Z3437,(R Z7324 u75 75),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z190,Z3719,(R (R Z7441 u89 89) u122 122),Z190⟩,⟨Z1030,Z5377,Z1030,Z1030⟩,⟨(R (R Z1817 u97 97) u115 115),Z6008,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u51 (R u49 Z2577 49) 51),Z6907,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨Z343,Z4779,(R Z7628 u123 123),Z343⟩,⟨Z1186,Z5503,Z1186,Z1186⟩,⟨Z1967,(R Z6224 u122 122),Z1967,Z1967⟩,⟨Z2841,(R (R Z7065 u75 75) u122 122),Z2841,Z2841⟩⟩,⟨⟨Z522,Z4998,(R Z7775 u125 125),Z522⟩,⟨(R (R Z1411 u75 75) u123 123),Z5683,(R (R Z1411 u75 75) u123 123),(R (R Z1411 u75 75) u123 123)⟩,⟨(R u121 (R u105 Z2121 105) 121),(R Z6400 u125 125),(R u121 (R u105 Z2121 105) 121),(R u121 (R u105 Z2121 105) 121)⟩,⟨Z3211,(R Z7242 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z740,Z5214,Z740,Z740⟩,⟨(R u32 Z1580 32),Z5811,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),Z6614,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3491,(R (R Z7343 u75 75) u89 89),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z262,Z3817,(R Z7481 u123 123),Z262⟩,⟨Z1071,Z5414,Z1071,Z1071⟩,⟨Z1848,Z6052,Z1848,Z1848⟩,⟨Z2647,(R (R Z6930 u75 75) u123 123),Z2647,Z2647⟩⟩,⟨⟨Z374,Z4831,(R Z7658 u123 123),Z374⟩,⟨(R u32 Z1210 32),Z5539,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1992,(R Z6264 u75 75),Z1992,Z1992⟩,⟨Z2959,(R Z7143 u123 123),Z2959,Z2959⟩⟩,⟨⟨Z618,Z5060,(R (R Z7840 u122 122) u123 123),Z618⟩,⟨(R u96 Z1450 96),Z5713,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2188 u122 122),(R Z6452 u89 89),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7280 u122 122),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5255,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1634 32),Z5847,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2399,(R Z6696 u123 123),Z2399,Z2399⟩,⟨Z3536,(R (R Z7361 u75 75) u125 125),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R (R Z7367 u75 75) u122 122),(R u65 Z24 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5269,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1643 96),Z5859,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2405 48),(R Z6715 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3829,(R (R Z7488 u123 123) u125 125),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R Z1093 u81 81) u117 117),Z5422,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1858,Z6064,Z1858,Z1858⟩,⟨(R (R Z2675 u114 114) u115 115),Z6940,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z380,Z4846,(R Z7689 u89 89),Z380⟩,⟨(R u32 Z1219 32),Z5548,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2004,(R Z6278 u75 75),Z2004,Z2004⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7173 u75 75),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u9 Z625 9),Z5066,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1458 96),Z5723,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2209,Z6472,Z2209,Z2209⟩,⟨Z3326,(R Z7286 u125 125),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R (R Z7390 u75 75) u123 123),(R u65 Z126 65)⟩,⟨Z967,Z5309,Z967,Z967⟩,⟨Z1712,Z5882,Z1712,Z1712⟩,⟨(R u112 Z2437 112),(R (R Z6778 u75 75) u125 125),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z292,Z3868,Z7535,Z292⟩,⟨Z1130,Z5442,Z1130,Z1130⟩,⟨(R Z1919 u97 97),Z6120,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2775,(R Z6983 u89 89),Z2775,Z2775⟩⟩,⟨⟨(R u9 Z463 9),Z4900,(R (R Z7709 u89 89) u122 122),(R u9 Z463 9)⟩,⟨Z1315,Z5583,Z1315,Z1315⟩,⟨Z2027,Z6316,Z2027,Z2027⟩,⟨Z3078,Z7192,Z3078,Z3078⟩⟩,⟨⟨(R Z667 u73 73),Z5132,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R Z1515 u89 89) u125 125),Z5753,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨(R u48 Z2261 48),(R Z6516 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3382,(R (R Z7306 u75 75) u125 125),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z176,Z3670,Z7429,Z176⟩,⟨Z1014,Z5359,Z1014,Z1014⟩,⟨Z1770,Z5974,Z1770,Z1770⟩,⟨(R u112 Z2477 112),(R (R Z6837 u89 89) u123 123),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z328,Z4734,Z7592,Z328⟩,⟨Z1160,Z5478,Z1160,Z1160⟩,⟨Z1953,(R Z6172 u75 75),Z1953,Z1953⟩,⟨Z2807,(R Z7037 u75 75),Z2807,Z2807⟩⟩,⟨⟨Z505,Z4946,(R Z7739 u123 123),Z505⟩,⟨Z1360,Z5652,Z1360,Z1360⟩,⟨(R u112 Z2064 112),(R Z6360 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3167,(R Z7225 u123 123),Z3167,Z3167⟩⟩,⟨⟨Z715,Z5191,Z715,Z715⟩,⟨(R u96 Z1557 96),Z5786,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2318 u41 41),Z6572,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3455,(R (R Z7330 u75 75) u123 123),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3756,(R Z7452 u125 125),(R u65 Z225 65)⟩,⟨Z1038,Z5387,Z1038,Z1038⟩,⟨Z1822,(R Z6028 u125 125),Z1822,Z1822⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z6916 u125 125),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨Z348,Z4803,(R Z7637 u89 89),Z348⟩,⟨Z1192,Z5521,Z1192,Z1192⟩,⟨Z1973,(R Z6240 u75 75),Z1973,Z1973⟩,⟨Z2866,(R Z7096 u89 89),Z2866,Z2866⟩⟩,⟨⟨Z565,Z5020,(R Z7789 u123 123),Z565⟩,⟨(R u32 Z1424 32),Z5694,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2156,Z6412,Z2156,Z2156⟩,⟨Z3235,Z7253,Z3235,Z3235⟩⟩,⟨⟨Z748,Z5230,Z748,Z748⟩,⟨(R u96 Z1601 96),Z5816,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2363 48),Z6656,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3514,(R (R Z7349 u75 75) u89 89),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3589,(R Z7372 u75 75),(R u65 Z64 65)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5280,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1647 96),Z5863,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2409 48),(R Z6753 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z277,Z3842,(R Z7499 u123 123),Z277⟩,⟨Z1102,Z5430,Z1102,Z1102⟩,⟨Z1866,Z6088,Z1866,Z1866⟩,⟨(R Z2679 u115 115),(R Z6945 u125 125),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z401,Z4857,(R (R Z7695 u89 89) u123 123),Z401⟩,⟨(R u96 Z1235 96),Z5554,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2014,(R (R Z6288 u75 75) u123 123),Z2014,Z2014⟩,⟨(R u51 Z3008 51),(R (R Z7177 u75 75) u89 89),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z634,Z5075,Z634,Z634⟩,⟨Z1480,Z5730,Z1480,Z1480⟩,⟨(R u105 Z2226 105),(R Z6484 u122 122),(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3335,(R Z7293 u75 75),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z141,Z3644,(R (R Z7394 u75 75) u125 125),Z141⟩,⟨(R Z983 u81 81),Z5314,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5934,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2461 48),(R Z6803 u122 122),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z296,Z3874,Z7569,Z296⟩,⟨Z1138,Z5459,Z1138,Z1138⟩,⟨Z1924,Z6132,Z1924,Z1924⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z6988 u89 89),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z471,Z4909,(R Z7719 u89 89),Z471⟩,⟨Z1325,Z5596,Z1325,Z1325⟩,⟨(R u48 Z2032 48),Z6326,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3103 u123 123),Z7197,(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z676,Z5146,Z676,Z676⟩,⟨Z1519,Z5760,Z1519,Z1519⟩,⟨(R u112 Z2275 112),(R (R Z6524 u89 89) u122 122),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3395,(R Z7314 u75 75),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z183,Z3679,(R Z7433 u125 125),Z183⟩,⟨Z1018,Z5368,Z1018,Z1018⟩,⟨Z1796,(R Z5988 u89 89),Z1796,Z1796⟩,⟨(R u112 Z2481 112),(R Z6879 u123 123),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z332,Z4755,Z7601,Z332⟩,⟨Z1167,Z5484,Z1167,Z1167⟩,⟨Z1957,(R Z6190 u89 89),Z1957,Z1957⟩,⟨Z2833,(R Z7055 u75 75),Z2833,Z2833⟩⟩,⟨⟨(R Z509 u73 73),Z4971,(R Z7763 u122 122),(R Z509 u73 73)⟩,⟨Z1376,Z5662,Z1376,Z1376⟩,⟨(R u112 Z2071 112),Z6372,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3182,Z7232,Z3182,Z3182⟩⟩,⟨⟨Z723,Z5198,Z723,Z723⟩,⟨(R u96 Z1561 96),Z5794,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u105 Z2332 105),Z6586,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3462,(R Z7334 u75 75),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3761,(R Z7460 u125 125),(R u65 Z232 65)⟩,⟨Z1042,Z5394,Z1042,Z1042⟩,⟨Z1839,Z6036,Z1839,Z1839⟩,⟨Z2628,(R Z6922 u75 75),Z2628,Z2628⟩⟩,⟨⟨Z352,Z4809,(R (R Z7641 u89 89) u123 123),Z352⟩,⟨Z1197,Z5527,Z1197,Z1197⟩,⟨Z1977,(R Z6248 u75 75),Z1977,Z1977⟩,⟨Z2872,(R Z7119 u89 89),Z2872,Z2872⟩⟩,⟨⟨Z591,Z5028,Z7804,Z591⟩,⟨(R u32 Z1431 32),Z5701,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u105 Z2164 105),Z6432,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R Z3261 u125 125),Z7259,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R Z771 u75 75),Z5241,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1605 96),Z5833,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2377 112),(R Z6668 u123 123),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3521,(R Z7353 u75 75),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3615,(R (R Z7376 u75 75) u125 125),(R u65 Z68 65)⟩,⟨Z923,Z5291,Z923,Z923⟩,⟨(R u96 Z1651 96),Z5867,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2429 112),(R Z6766 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z284,Z3858,(R Z7516 u89 89),Z284⟩,⟨Z1119,Z5434,Z1119,Z1119⟩,⟨Z1873,(R Z6100 u125 125),Z1873,Z1873⟩,⟨Z2749,Z6953,Z2749,Z2749⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4865,(R Z7700 u89 89),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u96 Z1242 96),Z5563,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2019,Z6298,Z2019,Z2019⟩,⟨Z3018,(R Z7182 u75 75),Z3018,Z3018⟩⟩,⟨⟨Z648,Z5105,Z648,Z648⟩,⟨Z1484,Z5745,Z1484,Z1484⟩,⟨(R u48 Z2247 48),(R Z6494 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3352,(R Z7297 u75 75),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z161,Z3656,(R Z7400 u89 89),Z161⟩,⟨(R (R Z988 u81 81) u115 115),Z5332,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1753,Z5958,Z1753,Z1753⟩,⟨(R u48 Z2466 48),(R Z6818 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z300,Z3878,(R Z7580 u89 89),Z300⟩,⟨Z1142,Z5463,Z1142,Z1142⟩,⟨Z1934,Z6146,Z1934,Z1934⟩,⟨Z2787,(R Z7000 u125 125),Z2787,Z2787⟩⟩,⟨⟨Z496,Z4921,(R (R Z7724 u89 89) u122 122),Z496⟩,⟨Z1347,Z5616,Z1347,Z1347⟩,⟨(R u48 Z2041 48),(R Z6338 u122 122),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3115,(R Z7201 u125 125),Z3115,Z3115⟩⟩,⟨⟨Z692,Z5160,Z692,Z692⟩,⟨(R u32 Z1533 32),Z5773,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2285 112),Z6536,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3433,(R (R Z7321 u75 75) u89 89),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z187,Z3713,(R Z7438 u89 89),Z187⟩,⟨Z1024,Z5372,Z1024,Z1024⟩,⟨(R (R Z1812 u97 97) u115 115),Z5996,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2485 112),Z6903,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z336,Z4762,(R Z7621 u123 123),Z336⟩,⟨Z1180,Z5492,Z1180,Z1180⟩,⟨Z1962,Z6212,Z1962,Z1962⟩,⟨(R Z2838 u115 115),(R Z7059 u75 75),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R u9 Z515 9),Z4985,Z7772,(R u9 Z515 9)⟩,⟨(R (R Z1408 u89 89) u123 123),Z5678,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R u105 Z2110 105),(R Z6392 u122 122),(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R (R Z3206 u122 122) u125 125),(R Z7238 u89 89),(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨Z737,Z5209,Z737,Z737⟩,⟨(R u32 Z1576 32),Z5808,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2345 u125 125),(R Z6600 u125 125),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3467,(R Z7339 u75 75),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3810,(R Z7478 u125 125),(R u65 Z239 65)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5410,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1845,Z6044,Z1845,Z1845⟩,⟨(R u51 Z2638 51),(R Z6927 u75 75),(R u51 Z2638 51),(R u51 Z2638 51)⟩⟩,⟨⟨Z357,Z4816,Z7652,Z357⟩,⟨(R u32 Z1203 32),Z5534,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1989,(R Z6258 u75 75),Z1989,Z1989⟩,⟨Z2891,(R (R Z7126 u89 89) u123 123),Z2891,Z2891⟩⟩,⟨⟨(R Z614 u75 75),Z5055,(R (R Z7815 u122 122) u123 123),(R Z614 u75 75)⟩,⟨(R u96 Z1444 96),Z5707,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u105 Z2171 105),(R Z6442 u123 123),(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7263 u123 123),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z775 u75 75),Z5252,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1628 32),Z5837,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2387 112),(R Z6684 u123 123),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3528,(R Z7358 u75 75),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨Z87,Z3619,(R (R Z7386 u75 75) u123 123),Z87⟩,⟨(R (R Z934 u81 81) u114 114),Z5304,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1655 96),Z5871,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2433 112),(R Z6773 u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z288,Z3862,Z7525,Z288⟩,⟨Z1125,Z5438,Z1125,Z1125⟩,⟨Z1899,Z6110,Z1899,Z1899⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6969 u123 123),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z4875,(R (R Z7704 u89 89) u125 125),(R u9 (R u1 Z420 1) 9)⟩,⟨(R u9 Z1257 9),Z5574,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2023,(R Z6308 u89 89),Z2023,Z2023⟩,⟨Z3066,(R (R Z7186 u75 75) u123 123),Z3066,Z3066⟩⟩,⟨⟨Z659,Z5120,Z659,Z659⟩,⟨Z1500,Z5749,Z1500,Z1500⟩,⟨(R u48 Z2254 48),(R Z6500 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3375,(R Z7302 u75 75),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z172,Z3663,(R Z7421 u123 123),Z172⟩,⟨Z999,Z5339,Z999,Z999⟩,⟨(R (R Z1761 u97 97) u114 114),(R Z5966 u75 75),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u112 Z2473 112),(R Z6833 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z320,Z3882,(R (R Z7585 u89 89) u122 122),Z320⟩,⟨Z1146,Z5470,Z1146,Z1146⟩,⟨Z1946,(R Z6160 u122 122),Z1946,Z1946⟩,⟨Z2796,(R Z7007 u123 123),Z2796,Z2796⟩⟩,⟨⟨Z500,Z4937,(R (R (R Z7730 u89 89) u122 122) u123 123),Z500⟩,⟨(R (R Z1356 u89 89) u122 122),Z5636,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨(R u48 Z2048 48),(R Z6346 u125 125),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3158,Z7210,Z3158,Z3158⟩⟩,⟨⟨Z702,Z5185,Z702,Z702⟩,⟨(R u96 Z1547 96),Z5780,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2303,(R Z6560 u122 122),Z2303,Z2303⟩,⟨Z3439,(R Z7326 u75 75),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z191,Z3733,(R (R Z7442 u89 89) u123 123),Z191⟩,⟨Z1031,Z5378,Z1031,Z1031⟩,⟨Z1818,Z6012,Z1818,Z1818⟩,⟨(R u51 (R u49 Z2578 49) 51),Z6909,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩⟩,⟨⟨Z344,Z4784,(R Z7629 u125 125),Z344⟩,⟨Z1187,Z5505,Z1187,Z1187⟩,⟨Z1969,(R Z6228 u123 123),Z1969,Z1969⟩,⟨Z2861,(R (R Z7066 u75 75) u123 123),Z2861,Z2861⟩⟩,⟨⟨(R u9 Z524 9),Z5001,Z7783,(R u9 Z524 9)⟩,⟨(R (R (R Z1412 u75 75) u89 89) u123 123),Z5684,(R (R (R Z1412 u75 75) u89 89) u123 123),(R (R (R Z1412 u75 75) u89 89) u123 123)⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),Z6402,(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,⟨Z3222,(R Z7243 u89 89),Z3222,Z3222⟩⟩,⟨⟨Z741,Z5217,Z741,Z741⟩,⟨(R u32 Z1581 32),Z5812,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2352 48),Z6616,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3495,(R (R Z7344 u75 75) u89 89),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z263,Z3823,(R Z7483 u122 122),Z263⟩,⟨Z1076,Z5415,Z1076,Z1076⟩,⟨Z1850,Z6056,Z1850,Z1850⟩,⟨Z2648,(R (R Z6931 u75 75) u125 125),Z2648,Z2648⟩⟩,⟨⟨Z375,Z4837,(R Z7659 u125 125),Z375⟩,⟨(R u32 Z1212 32),Z5540,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1993,(R Z6270 u75 75),Z1993,Z1993⟩,⟨Z2962,(R Z7150 u123 123),Z2962,Z2962⟩⟩,⟨⟨(R u9 Z619 9),Z5061,(R Z7844 u123 123),(R u9 Z619 9)⟩,⟨(R u96 Z1451 96),Z5715,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2189,Z6456,Z2189,Z2189⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7281 u123 123),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5257,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1636 32),Z5849,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2401,(R Z6700 u125 125),Z2401,Z2401⟩,⟨Z3553,(R Z7362 u75 75),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3572,(R (R Z7368 u75 75) u123 123),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5272,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1644 96),Z5860,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2406 48),(R Z6720 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3830,(R Z7490 u89 89),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R Z1094 u81 81) u117 117),Z5423,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1860,Z6068,Z1860,Z1860⟩,⟨(R (R Z2676 u114 114) u115 115),Z6941,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z383,Z4848,(R Z7691 u89 89),Z383⟩,⟨(R u32 Z1221 32),Z5550,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2006,(R Z6280 u75 75),Z2006,Z2006⟩,⟨(R u51 Z3004 51),(R Z7174 u75 75),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z628,Z5067,Z628,Z628⟩,⟨Z1466,Z5724,Z1466,Z1466⟩,⟨(R Z2211 u41 41),Z6476,(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨Z3328,(R Z7288 u123 123),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,(R (R Z7391 u75 75) u125 125),(R u65 Z127 65)⟩,⟨Z968,Z5311,Z968,Z968⟩,⟨Z1723,(R Z5891 u75 75),Z1723,Z1723⟩,⟨(R u48 Z2456 48),Z6793,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z293,Z3870,(R Z7537 u123 123),Z293⟩,⟨Z1131,Z5453,Z1131,Z1131⟩,⟨(R (R Z1920 u97 97) u117 117),Z6124,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2776,(R Z6984 u89 89),Z2776,Z2776⟩⟩,⟨⟨(R u9 Z465 9),Z4902,(R (R Z7710 u89 89) u123 123),(R u9 Z465 9)⟩,⟨Z1316,Z5585,Z1316,Z1316⟩,⟨Z2028,Z6318,Z2028,Z2028⟩,⟨(R (R Z3099 u122 122) u123 123),Z7193,(R (R Z3099 u122 122) u123 123),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨(R Z669 u73 73),Z5137,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R Z1516 u125 125),Z5757,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u112 Z2269 112),(R Z6518 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3384,(R Z7307 u75 75),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z177,Z3672,Z7430,Z177⟩,⟨Z1015,Z5360,Z1015,Z1015⟩,⟨(R u51 Z1771 51),Z5976,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2478 112),(R (R Z6838 u89 89) u125 125),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z329,Z4741,(R Z7595 u123 123),Z329⟩,⟨Z1161,Z5479,Z1161,Z1161⟩,⟨Z1954,Z6174,Z1954,Z1954⟩,⟨Z2821,(R Z7042 u89 89),Z2821,Z2821⟩⟩,⟨⟨(R Z506 u73 73),Z4953,(R Z7745 u122 122),(R Z506 u73 73)⟩,⟨Z1371,Z5658,Z1371,Z1371⟩,⟨(R u112 Z2065 112),Z6364,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3176,(R Z7227 u89 89),Z3176,Z3176⟩⟩,⟨⟨Z719,Z5192,Z719,Z719⟩,⟨(R u96 Z1558 96),Z5787,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2319,Z6578,Z2319,Z2319⟩,⟨Z3456,(R (R Z7331 u75 75) u125 125),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3758,Z7455,(R u65 Z226 65)⟩,⟨Z1039,Z5388,Z1039,Z1039⟩,⟨Z1828,Z6032,Z1828,Z1828⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z6917 u75 75),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z349,Z4804,(R Z7638 u89 89),Z349⟩,⟨Z1193,Z5524,Z1193,Z1193⟩,⟨Z1974,(R Z6242 u75 75),Z1974,Z1974⟩,⟨Z2867,Z7108,Z2867,Z2867⟩⟩,⟨⟨Z567,Z5022,(R Z7791 u122 122),Z567⟩,⟨(R u32 Z1425 32),Z5695,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2158 u41 41),Z6416,(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨Z3236,(R Z7254 u122 122),Z3236,Z3236⟩⟩,⟨⟨Z749,Z5231,Z749,Z749⟩,⟨(R u96 Z1602 96),Z5825,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2364 48),Z6660,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3515,(R (R (R Z7350 u75 75) u89 89) u122 122),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3596,(R Z7373 u75 75),(R u65 Z65 65)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5284,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1648 96),Z5864,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2410 48),Z6758,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z281,Z3847,Z7503,Z281⟩,⟨Z1105,Z5431,Z1105,Z1105⟩,⟨Z1869,(R Z6092 u122 122),Z1869,Z1869⟩,⟨(R Z2680 u114 114),Z6946,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z403,Z4858,(R (R Z7696 u89 89) u125 125),Z403⟩,⟨(R u96 Z1236 96),Z5557,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2015,(R (R Z6290 u75 75) u125 125),Z2015,Z2015⟩,⟨Z3009,(R Z7178 u75 75),Z3009,Z3009⟩⟩,⟨⟨(R u9 Z637 9),Z5078,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1481,Z5731,Z1481,Z1481⟩,⟨(R (R Z2240 u75 75) u123 123),(R Z6488 u123 123),(R (R Z2240 u75 75) u123 123),(R (R Z2240 u75 75) u123 123)⟩,⟨Z3337,(R Z7294 u75 75),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z158,Z3651,(R (R (R Z7395 u75 75) u122 122) u123 123),Z158⟩,⟨(R (R Z984 u81 81) u115 115),Z5323,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z5942 u122 122),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2462 48),(R Z6807 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z297,Z3875,Z7574,Z297⟩,⟨Z1139,Z5460,Z1139,Z1139⟩,⟨Z1927,Z6136,Z1927,Z1927⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z6989 u89 89) u122 122),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z472,Z4911,(R (R Z7720 u89 89) u122 122),Z472⟩,⟨Z1327,Z5597,Z1327,Z1327⟩,⟨(R u48 Z2035 48),Z6328,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3104 u122 122),Z7198,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z678,Z5147,Z678,Z678⟩,⟨(R u32 Z1522 32),Z5764,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2279 112),(R (R Z6528 u89 89) u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3397,(R Z7316 u75 75),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z184,Z3708,(R Z7434 u89 89),Z184⟩,⟨Z1019,Z5369,Z1019,Z1019⟩,⟨Z1798,Z5990,Z1798,Z1798⟩,⟨(R u112 Z2482 112),(R Z6885 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z333,Z4758,(R Z7603 u123 123),Z333⟩,⟨Z1173,Z5486,Z1173,Z1173⟩,⟨Z1958,Z6194,Z1958,Z1958⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7056 u75 75),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨(R Z510 u73 73),Z4979,(R Z7764 u123 123),(R Z510 u73 73)⟩,⟨Z1380,Z5668,Z1380,Z1380⟩,⟨(R u112 Z2073 112),Z6380,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3184,Z7233,Z3184,Z3184⟩⟩,⟨⟨Z724,Z5202,Z724,Z724⟩,⟨(R u32 Z1573 32),Z5801,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u105 Z2334 105),Z6588,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3463,(R Z7335 u75 75),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3762,Z7475,(R u65 Z233 65)⟩,⟨Z1044,Z5404,Z1044,Z1044⟩,⟨Z1840,(R Z6038 u75 75),Z1840,Z1840⟩,⟨(R u51 Z2633 51),(R Z6923 u75 75),(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨Z353,Z4810,(R (R Z7642 u89 89) u125 125),Z353⟩,⟨Z1198,Z5529,Z1198,Z1198⟩,⟨Z1978,(R (R Z6250 u75 75) u89 89),Z1978,Z1978⟩,⟨Z2873,(R Z7122 u89 89),Z2873,Z2873⟩⟩,⟨⟨Z605,Z5051,(R Z7806 u123 123),Z605⟩,⟨(R u32 Z1432 32),Z5702,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u105 Z2166 105),Z6434,(R u105 Z2166 105),(R u105 Z2166 105)⟩,⟨Z3264,Z7260,Z3264,Z3264⟩⟩,⟨⟨(R Z772 u75 75),Z5242,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1606 96),Z5834,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2378 112),(R Z6672 u125 125),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3522,(R Z7354 u75 75),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3616,(R Z7383 u75 75),(R u65 Z69 65)⟩,⟨(R (R Z931 u81 81) u114 114),Z5293,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1652 96),Z5868,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2430 112),(R (R Z6768 u75 75) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z285,Z3859,(R Z7517 u89 89),Z285⟩,⟨Z1121,Z5435,Z1121,Z1121⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6104,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2750,(R Z6956 u122 122),Z2750,Z2750⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4867,(R Z7701 u89 89),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1244 96),Z5564,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2020,Z6302,Z2020,Z2020⟩,⟨(R u51 Z3019 51),(R Z7183 u75 75),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z652,Z5108,Z652,Z652⟩,⟨Z1485,Z5746,Z1485,Z1485⟩,⟨(R u48 Z2248 48),(R Z6496 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3359,(R Z7298 u75 75),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3658,(R Z7408 u122 122),(R (R Z162 u2 2) u3 3)⟩,⟨Z989,Z5334,Z989,Z989⟩,⟨Z1756,Z5960,Z1756,Z1756⟩,⟨(R u48 Z2469 48),(R Z6829 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z308,Z3879,(R Z7582 u89 89),Z308⟩,⟨Z1143,Z5467,Z1143,Z1143⟩,⟨Z1937,Z6148,Z1937,Z1937⟩,⟨(R u51 Z2792 51),Z7003,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z497,Z4924,(R (R Z7725 u89 89) u123 123),Z497⟩,⟨Z1350,Z5618,Z1350,Z1350⟩,⟨(R u48 Z2044 48),(R Z6340 u122 122),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3121,Z7202,Z3121,Z3121⟩⟩,⟨⟨Z694,Z5164,Z694,Z694⟩,⟨(R u32 Z1534 32),Z5775,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2286 112),Z6548,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3434,(R Z7322 u75 75),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z188,Z3715,(R Z7439 u89 89),Z188⟩,⟨Z1025,Z5374,Z1025,Z1025⟩,⟨(R (R Z1814 u97 97) u115 115),Z5998,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u112 Z2487 112),Z6905,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z341,Z4767,(R Z7625 u123 123),Z341⟩,⟨Z1181,Z5499,Z1181,Z1181⟩,⟨Z1963,Z6216,Z1963,Z1963⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7062 u75 75),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z518,Z4989,(R Z7773 u122 122),Z518⟩,⟨(R (R (R Z1409 u75 75) u89 89) u123 123),Z5679,(R (R (R Z1409 u75 75) u89 89) u123 123),(R (R (R Z1409 u75 75) u89 89) u123 123)⟩,⟨(R u121 (R u105 Z2112 105) 121),(R Z6396 u123 123),(R u121 (R u105 Z2112 105) 121),(R u121 (R u105 Z2112 105) 121)⟩,⟨(R (R Z3207 u122 122) u125 125),(R Z7239 u89 89),(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨Z738,Z5211,Z738,Z738⟩,⟨(R u32 Z1577 32),Z5809,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2348,Z6606,Z2348,Z2348⟩,⟨Z3488,(R (R Z7340 u75 75) u122 122),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z247,Z3813,Z7479,Z247⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5411,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1846,Z6046,Z1846,Z1846⟩,⟨Z2645,(R Z6928 u75 75),Z2645,Z2645⟩⟩,⟨⟨Z365,Z4822,Z7655,Z365⟩,⟨(R u32 Z1206 32),Z5537,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1990,(R Z6260 u75 75),Z1990,Z1990⟩,⟨Z2892,Z7139,Z2892,Z2892⟩⟩,⟨⟨(R Z616 u75 75),Z5056,(R (R Z7817 u123 123) u125 125),(R Z616 u75 75)⟩,⟨(R u96 Z1445 96),Z5708,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2177,(R Z6444 u123 123),Z2177,Z2177⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7264 u125 125),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z777,Z5253,Z777,Z777⟩,⟨(R u32 Z1629 32),Z5842,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2388 112),(R Z6688 u125 125),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3531,(R (R Z7359 u75 75) u122 122),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3620,(R (R Z7387 u75 75) u125 125),(R u65 Z115 65)⟩,⟨Z936,Z5305,Z936,Z936⟩,⟨(R u96 Z1656 96),Z5872,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2434 112),(R Z6774 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z289,Z3863,Z7531,Z289⟩,⟨Z1126,Z5439,Z1126,Z1126⟩,⟨Z1901,Z6112,Z1901,Z1901⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6971 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4880,(R Z7706 u89 89),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u9 Z1266 9),Z5576,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨Z2024,Z6310,Z2024,Z2024⟩,⟨Z3067,(R (R Z7187 u75 75) u125 125),Z3067,Z3067⟩⟩,⟨⟨Z660,Z5122,Z660,Z660⟩,⟨Z1506,Z5750,Z1506,Z1506⟩,⟨(R u48 Z2255 48),(R Z6502 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3376,(R Z7303 u75 75),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z173,Z3665,(R Z7423 u89 89),Z173⟩,⟨Z1003,Z5345,Z1003,Z1003⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z5968 u75 75),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u112 Z2474 112),(R Z6834 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3885,(R (R Z7586 u89 89) u123 123),(R (R Z321 u3 3) u5 5)⟩,⟨Z1147,Z5473,Z1147,Z1147⟩,⟨Z1948,(R Z6164 u123 123),Z1948,Z1948⟩,⟨Z2797,(R Z7008 u125 125),Z2797,Z2797⟩⟩,⟨⟨Z501,Z4939,(R (R (R Z7732 u89 89) u123 123) u125 125),Z501⟩,⟨(R (R Z1357 u89 89) u122 122),Z5637,(R (R Z1357 u89 89) u122 122),(R (R Z1357 u89 89) u122 122)⟩,⟨(R u48 Z2050 48),(R Z6348 u125 125),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3163,(R Z7213 u123 123),Z3163,Z3163⟩⟩,⟨⟨Z704,Z5186,Z704,Z704⟩,⟨(R u96 Z1548 96),Z5783,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2309,(R Z6564 u123 123),Z2309,Z2309⟩,⟨Z3451,(R Z7327 u75 75),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z192,Z3735,(R (R Z7443 u89 89) u125 125),Z192⟩,⟨Z1035,Z5379,Z1035,Z1035⟩,⟨Z1819,Z6016,Z1819,Z1819⟩,⟨(R u51 (R u49 Z2579 49) 51),Z6911,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩⟩,⟨⟨Z345,Z4789,(R Z7633 u89 89),Z345⟩,⟨Z1189,Z5506,Z1189,Z1189⟩,⟨Z1970,(R Z6232 u125 125),Z1970,Z1970⟩,⟨Z2862,(R (R Z7067 u75 75) u125 125),Z2862,Z2862⟩⟩,⟨⟨(R u9 Z525 9),Z5007,(R Z7784 u122 122),(R u9 Z525 9)⟩,⟨(R u32 Z1418 32),Z5686,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2136,Z6404,Z2136,Z2136⟩,⟨Z3223,(R Z7244 u89 89),Z3223,Z3223⟩⟩,⟨⟨Z742,Z5223,Z742,Z742⟩,⟨(R u32 Z1582 32),Z5813,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2360 48),(R Z6620 u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3496,(R (R Z7345 u75 75) u89 89),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z267,Z3826,(R Z7484 u123 123),Z267⟩,⟨(R Z1089 u81 81),Z5416,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1852,(R Z6058 u89 89),Z1852,Z1852⟩,⟨Z2671,Z6934,Z2671,Z2671⟩⟩,⟨⟨Z377,Z4838,(R Z7665 u123 123),Z377⟩,⟨(R u32 Z1215 32),Z5541,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1994,(R Z6272 u75 75),Z1994,Z1994⟩,⟨Z2965,(R Z7161 u123 123),Z2965,Z2965⟩⟩,⟨⟨Z621,Z5062,(R (R Z7849 u122 122) u123 123),Z621⟩,⟨(R u96 Z1452 96),Z5716,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2199,Z6460,Z2199,Z2199⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7282 u125 125),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5263,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1638 32),Z5851,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2402 48),(R (R Z6704 u122 122) u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3557,(R Z7364 u75 75),Z3557,Z3557⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37594 ok37594)
