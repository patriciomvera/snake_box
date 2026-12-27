import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s32829 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 3342661) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879686313) (lf 9371846803936382615596) (lf 11879686313) (lf 11879686313)) (node (lf 5436465229) (lf 1157555957527330858) (lf 5436465229) (lf 5436465229)) (node (lf 9298240007368016167116) (lf 8707908128071660404772) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117110136348821) (lf 3473789) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639513) (lf 9372062982216054931510) (lf 8120639513) (lf 8120639513)) (node (lf 14564384979) (lf 1157562559026380908) (lf 14564384979) (lf 14564384979)) (node (lf 139104933028021) (lf 8707773023381373927466) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1302559) (lf 9372062961325334003728) (lf 1302559) (lf 1302559)) (node (lf 4228341815) (lf 141303619682337) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 9002956940865608237068) (lf 8389369933) (lf 8389369933)) (node (lf 138005018534075) (lf 129757942218856) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 128654538801323) (lf 8043537107742221467678) (lf 128654538801323) (lf 128654538801323)) (node (lf 118761216090308) (lf 88521021112346) (lf 118761216090308) (lf 118761216090308)) (node (lf 15906676901) (lf 8707773011286746021908) (lf 15906676901) (lf 15906676901)) (lf 3293453))) (node (node (node (lf 95118293082253) (lf 3424597) (lf 95118293082253) (lf 95118293082253)) (node (lf 133053122248883) (lf 7379517380278345973806) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027432081) (lf 17248583748) (lf 14027432081) (lf 14027432081)) (node (lf 140203907735759) (lf 13153894438) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117659959279768) (lf 6862891436130552741904) (lf 117659959279768) (lf 117659959279768)) (node (lf 34638576050203) (lf 8855355999663247949896) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384981) (lf 882795691481792520) (lf 14564384981) (lf 14564384981)) (node (lf 69827109511223) (lf 8560172053591711318066) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1319071) (lf 9371846792941266337816) (lf 1319071) (lf 1319071)) (node (lf 17114325151) (lf 141303082745864) (lf 17114325151) (lf 17114325151)) (node (lf 6376054863) (lf 801734195516096526) (lf 6376054863) (lf 6376054863)) (node (lf 114852675792889672121417788) (lf 9076743951245441122378) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103915460059301) (lf 8855274911780210950174) (lf 103915460059301) (lf 103915460059301)) (node (lf 128656686547147) (lf 1157562553523453978) (lf 128656686547147) (lf 128656686547147)) (node (lf 66528037642313) (lf 7453286331179692605466) (lf 66528037642313) (lf 66528037642313)) (lf 3440925))) (node (node (node (lf 1187857) (lf 3342701) (lf 1187857) (lf 1187857)) (node (lf 134702859460787) (lf 9150548926545760272430) (lf 134702859460787) (lf 134702859460787)) (node (lf 1744981) (lf 15973228654) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 1062964968028782630) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 50031738724379) (lf 8043537100045640073232) (lf 50031738724379) (lf 50031738724379)) (node (lf 138001528610995) (lf 9298140910026889052236) (lf 138001528610995) (lf 138001528610995)) (node (lf 50033349713947) (lf 16375513096) (lf 50033349713947) (lf 50033349713947)) (node (lf 2039929) (lf 8707908135768241799218) (lf 2039929) (lf 2039929))) (node (node (lf 1026919682631073957) (lf 7822176177757792567324) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1548465) (lf 1157562552583929868) (lf 1548465) (lf 1548465)) (node (lf 778333) (lf 1098989367538040846) (lf 778333) (lf 778333)) (node (lf 115457138711704186097745982) (lf 9076897090125446414440) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 8707709976289488486540) (lf 9371927861033094037534) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323595) (lf 141299189956646) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846266603) (lf 8560235090792355086362) (lf 16846266603) (lf 16846266603)) (lf 3457321))) (node (node (node (lf 936845490254913676) (lf 3408249) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 11437512784544570728498) (lf 9372026952319524274228) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 134704470319301) (lf 1157552661676752978) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846315731) (lf 9076599818465178959914) (lf 16846315731) (lf 16846315731))) (node (node (lf 33537051025429) (lf 8043618164838932889616) (lf 33537051025429) (lf 33537051025429)) (node (lf 8389107771) (lf 9371909876321398472788) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356763) (lf 9076563773175485513740) (lf 138003676356763) (lf 138003676356763)) (node (lf 9445854496202495295672) (lf 8707908145663846449220) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 128105521160357) (lf 9371846795140289593372) (lf 128105521160357) (lf 128105521160357)) (node (lf 125907840344261) (lf 141302814277646) (lf 125907840344261) (lf 125907840344261)) (node (lf 1777873) (lf 1098959680723795988) (lf 1777873) (lf 1777873)) (lf 2105597)) (node (node (lf 1071961176731410602) (lf 9371846801737359360040) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 8117504253868195217548) (lf 141303619682342) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1639378441600868396) (lf 107763145932836) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3424565)))) (node (node (node (node (lf 1188972293469110281) (lf 3539273) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 16174686377) (lf 9150503889449974857772) (lf 16174686377) (lf 16174686377)) (node (lf 5436448841) (lf 1157562554597195818) (lf 5436448841) (lf 5436448841)) (node (lf 9298226494919463764140) (lf 945849385739436070) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 116560313385109) (lf 3383707) (lf 116560313385109) (lf 116560313385109)) (node (lf 16711622839) (lf 9371864826031473524794) (lf 16711622839) (lf 16711622839)) (node (lf 16577650899) (lf 1157562559563251828) (lf 16577650899) (lf 16577650899)) (node (lf 139104664461493) (lf 8560235099588448108586) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551960982613844549658) (lf 8043483061248158040088) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 4228309023) (lf 10804641800) (lf 4228309023) (lf 4228309023)) (node (lf 14832853197) (lf 9224479999337111142412) (lf 14832853197) (lf 14832853197)) (node (lf 9372081034554964132026) (lf 137454523727976) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 24741897609229) (lf 8043555122140730982430) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044953874766045380) (lf 1157522971104264218) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 9003074085041038983332) (lf 9003074038853966594068) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3293455))) (node (node (node (lf 94568470151309) (lf 3318163) (lf 94568470151309) (lf 94568470151309)) (node (lf 33538661834789) (lf 9150404811357684154414) (lf 33538661834789) (lf 33538661834789)) (node (lf 1728595) (lf 1157559257807093828) (lf 1728595) (lf 1728595)) (node (lf 1144046262788374734) (lf 1098986069003108390) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10330573028833030774804) (lf 8043483056850111528976) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 67623924949035) (lf 9150512912042392404040) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564368585) (lf 115454224154632) (lf 14564368585) (lf 14564368585)) (node (lf 69826975031351) (lf 129754318340146) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351717) (lf 9372026936926361485336) (lf 1351717) (lf 1351717)) (node (lf 516145) (lf 141303753916424) (lf 516145) (lf 516145)) (node (lf 6375989279) (lf 909824986230177806) (lf 6375989279) (lf 6375989279)) (node (lf 139105067180253) (lf 9076897073632771997770) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 130304812884139) (lf 7600959365160463040542) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928820162635) (lf 11007172644) (lf 59928820162635) (lf 59928820162635)) (node (lf 128108474212521) (lf 9076599809669085937690) (lf 128108474212521) (lf 128108474212521)) (lf 3359007))) (node (node (node (lf 26939175854089) (lf 3441009) (lf 26939175854089) (lf 26939175854089)) (node (lf 101716973625493) (lf 9298239972726016966702) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610181) (lf 16509747233) (lf 64327403610181) (lf 64327403610181)) (node (lf 132506789224625) (lf 1126015363751493670) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6107389979) (lf 7822194185559232315408) (lf 6107389979) (lf 6107389979)) (node (lf 102816351084699) (lf 9372026965513663807564) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357961242) (lf 9395355660) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445950943288) (lf 9076861031641613434930) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3154452519) (lf 6715398554930970476572) (lf 3154452519) (lf 3154452519)) (node (lf 1515681) (lf 10804838414) (lf 1515681) (lf 1515681)) (node (lf 761937) (lf 1126015363751493646) (lf 761937) (lf 761937)) (lf 140204310388959)) (node (node (lf 26941189349391) (lf 8043555127638289121320) (lf 26941189349391) (lf 26941189349391)) (node (lf 112713566560397) (lf 1318950) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 8707908122574102265882) (lf 16040943819) (lf 16040943819)) (lf 3244331))) (node (node (node (lf 417819) (lf 3506553) (lf 417819) (lf 417819)) (node (lf 12819292339) (lf 9297996782744185028662) (lf 12819292339) (lf 12819292339)) (node (lf 134704738771093) (lf 1157560358258262098) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 7748515309948968140842) (lf 2007157) (lf 2007157))) (node (node (lf 85837127663781805736280084) (lf 8043681215233716191248) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107757) (lf 9372062998708729348180) (lf 8389107757) (lf 8389107757)) (node (lf 138003407790235) (lf 8560172032700990390284) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727731871803) (lf 127556905664586) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 127555698237604) (lf 8043708243428550230044) (lf 127555698237604) (lf 127555698237604)) (node (lf 125358017413317) (lf 141303216979982) (lf 125358017413317) (lf 125358017413317)) (node (lf 1712289) (lf 97866467393556) (lf 1712289) (lf 1712289)) (lf 3252619)) (node (node (lf 130854635823274) (lf 9150566937645734903848) (lf 130854635823274) (lf 130854635823274)) (node (lf 8707854109071898083468) (lf 1157522972178006058) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639757) (lf 115459727441956) (lf 139104127639757) (lf 139104127639757)) (lf 3375425)))) (node (node (node (node (lf 24740957921293) (lf 3260747) (lf 24740957921293) (lf 24740957921293)) (node (lf 3959857203) (lf 9371873825534146887724) (lf 3959857203) (lf 3959857203)) (node (lf 5436416017) (lf 1157552659529269298) (lf 5436416017) (lf 5436416017)) (node (lf 7584211023) (lf 1125993373518610470) (lf 7584211023) (lf 7584211023))) (node (node (lf 14429708441) (lf 6198790635077291409424) (lf 14429708441) (lf 14429708441)) (node (lf 12416524441) (lf 8043735281518988918842) (lf 12416524441) (lf 12416524441)) (node (lf 8120901719) (lf 9395339272) (lf 8120901719) (lf 8120901719)) (node (lf 9298276040563618513076) (lf 9224416965435002257450) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14966579355) (lf 7895918115857467949080) (lf 14966579355) (lf 14966579355)) (node (lf 12819325103) (lf 10804838408) (lf 12819325103) (lf 12819325103)) (node (lf 16980353237) (lf 11006148622) (lf 16980353237) (lf 16980353237)) (node (lf 68727732084845) (lf 137454792163436) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 59926672416781) (lf 8043591150937750011934) (lf 59926672416781) (lf 59926672416781)) (node (lf 181425459003467) (lf 10335821850) (lf 181425459003467) (lf 181425459003467)) (node (lf 974959) (lf 10335076378) (lf 974959) (lf 974959)) (lf 3490065))) (node (node (node (lf 918828892453732493) (lf 3473761) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 64325524299813) (lf 8855274920576303972398) (lf 64325524299813) (lf 64325524299813)) (node (lf 120410953392339) (lf 14093533217) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144045712696787118) (lf 15570108454) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 14563877013) (lf 7379409277394614468624) (lf 14563877013) (lf 14563877013)) (node (lf 103916399648939) (lf 9298276015816687157320) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564270233) (lf 11945787400) (lf 14564270233) (lf 14564270233)) (node (lf 136905775308983) (lf 137450899849266) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 160531650773029) (lf 6715326497336932417564) (lf 160531650773029) (lf 160531650773029)) (node (lf 401441) (lf 141296639721484) (lf 401441) (lf 401441)) (node (lf 17114587355) (lf 13556596750) (lf 17114587355) (lf 17114587355)) (node (lf 9445872513900345131196) (lf 9224416987425234813010) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 130304007577741) (lf 9371864810638310735902) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551710733) (lf 1044925284308811812) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835670185) (lf 111061009776666) (lf 136904835670185) (lf 136904835670185)) (lf 3178789))) (node (node (node (lf 82209907429036952849072140) (lf 3539313) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 6936804533563976614036) (lf 9371765743541136310324) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632852) (lf 16778535034) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445818463007429755056) (lf 1126035154961088550) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 120409073901723) (lf 7527055287578597376016) (lf 120409073901723) (lf 120409073901723)) (node (lf 7010609527555859234970) (lf 9150548944137946316878) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003542139083) (lf 738667307253137420) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775554793) (lf 127556503011396) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 31338833174565) (lf 7895990175650529263644) (lf 31338833174565) (lf 31338833174565)) (node (lf 2105505) (lf 107762944606222) (lf 2105505) (lf 2105505)) (node (lf 1827033) (lf 8781343814799604269076) (lf 1827033) (lf 1827033)) (lf 9445881521099197104318)) (node (node (lf 61027123585067) (lf 9371765736944066543656) (lf 61027123585067) (lf 61027123585067)) (node (lf 130306155323589) (lf 115459526115366) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772246187) (lf 882795691481808932) (lf 15772246187) (lf 15772246187)) (lf 3391789))) (node (node (node (lf 1946361877) (lf 3219847) (lf 1946361877) (lf 1946361877)) (node (lf 1107989974287311026) (lf 9371864823832450269238) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 9003002018649834406084) (lf 1157559260223012968) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1675407239156768852) (lf 127554758180906) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 103914386186389) (lf 7896125277042280857616) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107357) (lf 9372026973210245202010) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029609626) (lf 129751768203276) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1702429936633724986) (lf 135253487173706) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1342104577880981547) (lf 9150566931048665137180) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 44535120437257) (lf 88520618459156) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990891) (lf 127553281785876) (lf 1990891) (lf 1990891)) (lf 3482023)) (node (node (lf 3288702993) (lf 7527055302971760164908) (lf 3288702993) (lf 3288702993)) (node (lf 61028197556239) (lf 909820594022334506) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057823949) (lf 134151425392676) (lf 132507057823949) (lf 132507057823949)) (lf 3506497)))) (node (node (node (node (lf 1206988891270283277) (lf 3457357) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 133603213615283) (lf 9298239971626505338924) (lf 133603213615283) (lf 133603213615283)) (node (lf 16174948559) (lf 1157560356110778418) (lf 16174948559) (lf 16174948559)) (node (lf 62129856700463) (lf 1062947375842476070) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1499295) (lf 5829873768000938803216) (lf 1499295) (lf 1499295)) (node (lf 1531963) (lf 9298140900131284402234) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 9932275720) (lf 5973385241) (lf 5973385241)) (node (lf 9298276040562678857908) (lf 9076897056040585953322) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 270367) (lf 6715398552731947221016) (lf 270367) (lf 270367)) (node (lf 12819292319) (lf 1318920) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 111055640772622) (lf 16980353181) (lf 16980353181)) (node (lf 68727329366109) (lf 135256305746036) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 90673421238059478307602444) (lf 9150404802561591132190) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 129207314784459) (lf 1157552657918656538) (lf 129207314784459) (lf 129207314784459)) (node (lf 1908841) (lf 7748398207562563272730) (lf 1908841) (lf 1908841)) (lf 3490073))) (node (node (node (lf 43433863667727) (lf 3424615) (lf 43433863667727) (lf 43433863667727)) (node (lf 101716973740197) (lf 9371864819434403758126) (lf 101716973740197) (lf 101716973740197)) (node (lf 119861130461395) (lf 15570575464) (lf 119861130461395) (lf 119861130461395)) (node (lf 111225898279995991730552880) (lf 16509747238) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 32437673631771) (lf 6346436645261274316816) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001394393259) (lf 9298086866831360507980) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626206978075) (lf 14093533192) (lf 67626206978075) (lf 67626206978075)) (node (lf 1144050661371822262) (lf 8560235103986494619698) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 125905692598437) (lf 9297870667660967264284) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564849) (lf 1157554856002420748) (lf 1564849) (lf 1564849)) (node (lf 14967038111) (lf 15972810766) (lf 14967038111) (lf 14967038111)) (node (lf 2089087) (lf 9076870056433054236754) (lf 2089087) (lf 2089087))) (node (node (lf 130304812884109) (lf 8043744273325080887326) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344237589254090412032012) (lf 1125990077601628196) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117020815994978472) (lf 130852219371546) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3309861))) (node (node (node (lf 96767761850508) (lf 3309941) (lf 96767761850508) (lf 96767761850508)) (node (lf 1499191) (lf 9371864822732938641460) (lf 1499191) (lf 1499191)) (node (lf 119311307530389) (lf 1157552661139882058) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443662515) (lf 8560090984400371990570) (lf 16443662515) (lf 16443662515))) (node (node (lf 119859250954395) (lf 7379517363785671557136) (lf 119859250954395) (lf 119859250954395)) (node (lf 9224218816401005428890) (lf 9298239990318203011150) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138003676356819) (lf 9395552268) (lf 138003676356819) (lf 138003676356819)) (node (lf 136905641238713) (lf 135253084520516) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 57727112224777) (lf 8855274910680699322396) (lf 57727112224777) (lf 57727112224777)) (node (lf 178125984563269) (lf 2105358) (lf 178125984563269) (lf 178125984563269)) (node (lf 1810649) (lf 882786895388786708) (lf 1810649) (lf 1810649)) (lf 1056893)) (node (node (lf 91277957943850287122137102) (lf 8043681228427855724584) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121509793800333) (lf 129753177489446) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930605) (lf 7453250307880231714852) (lf 68727060930605) (lf 68727060930605)) (lf 3277107))) (node (node (node (lf 46731190542357) (lf 3375485) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639449) (lf 9371900852629469298742) (lf 3825639449) (lf 3825639449)) (node (lf 9003002017000365523092) (lf 1157555961956515948) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028083) (lf 135251339690026) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8117288054694580748428) (lf 9371873810140984098832) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16980091061) (lf 9372081032898448162936) (lf 16980091061) (lf 16980091061)) (node (lf 8389369947) (lf 137448349712396) (lf 8389369947) (lf 8389369947)) (node (lf 139105067032763) (lf 130855977467986) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 163831125229611) (lf 9372062967922403770396) (lf 163831125229611) (lf 163831125229611)) (node (lf 99135754527527676485861384) (lf 1157552657516003348) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241477) (lf 135249863294996) (lf 15638241477) (lf 15638241477)) (lf 3211529)) (node (node (lf 7583703057) (lf 9371729710346070769708) (lf 7583703057) (lf 7583703057)) (node (lf 1071978771065200842) (lf 1157552658992398378) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 132507057627309) (lf 8707773020082839044132) (lf 132507057627309) (lf 132507057627309)) (lf 3195205))))) (node (node (node (node (node (lf 40133852274697) (lf 3424585) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879686289) (lf 7600977387255553949740) (lf 11879686289) (lf 11879686289)) (node (lf 5436465225) (lf 1157559256062263338) (lf 5436465225) (lf 5436465225)) (node (lf 9298240007368016167084) (lf 801734195516096550) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 98966516727957) (lf 3506557) (lf 98966516727957) (lf 98966516727957)) (node (lf 12416639157) (lf 9372080996614564446262) (lf 12416639157) (lf 12416639157)) (node (lf 16577667287) (lf 1157559260625666158) (lf 16577667287) (lf 16577667287)) (node (lf 136905641205941) (lf 9002920928561263624234) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 34636696870927) (lf 9372080975723843518480) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341807) (lf 137449759055994) (lf 4228341807) (lf 4228341807)) (node (lf 6241755165) (lf 9076743917160580661260) (lf 6241755165) (lf 6241755165)) (node (lf 9372081034555501134042) (lf 130857453863016) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 128655344107691) (lf 6420241643651337650206) (lf 128655344107691) (lf 128655344107691)) (node (lf 127557309112516) (lf 141297579245594) (lf 127557309112516) (lf 127557309112516)) (node (lf 16443547845) (lf 8560235087493820203028) (lf 16443547845) (lf 16443547845)) (lf 3326221))) (node (node (node (lf 112710479126669) (lf 3539285) (lf 112710479126669) (lf 112710479126669)) (node (lf 133053390684339) (lf 7527091332868290822190) (lf 133053390684339) (lf 133053390684339)) (node (lf 16174948553) (lf 1157552660737228868) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735727) (lf 945863679390810150) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1253401) (lf 7600761199080276983824) (lf 1253401) (lf 1253401)) (node (lf 67624193450027) (lf 9298077857433082495048) (lf 67624193450027) (lf 67624193450027)) (node (lf 14564384969) (lf 11006148616) (lf 14564384969) (lf 14564384969)) (node (lf 8121147479) (lf 111062620389426) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319069) (lf 9371864807339775852568) (lf 1319069) (lf 1319069)) (node (lf 9371806279240076607646) (lf 130852689133576) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523604055) (lf 11408850958) (lf 8523604055) (lf 8523604055)) (node (lf 114852675792886373586534460) (lf 8707908148962381332554) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 95119232770189) (lf 9150422816960100646942) (lf 95119232770189) (lf 95119232770189)) (node (lf 128657491853515) (lf 90170758316068) (lf 128657491853515) (lf 128657491853515)) (node (lf 66528037642281) (lf 7748434236359582302234) (lf 66528037642281) (lf 66528037642281)) (lf 3473693))) (node (node (node (lf 9346855575561) (lf 3285391) (lf 9346855575561) (lf 9346855575561)) (node (lf 99517816152213) (lf 9371909855430677545006) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135158341) (lf 17248927854) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192074449) (lf 1071972167417741350) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3959676955) (lf 6420241635954756255760) (lf 3959676955) (lf 3959676955)) (node (lf 105015911211163) (lf 9371927886321861476428) (lf 105015911211163) (lf 105015911211163)) (node (lf 67626072694811) (lf 16509747208) (lf 67626072694811) (lf 67626072694811)) (node (lf 66528440393833) (lf 8781695112063214223410) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 125355869667493) (lf 8043537106642709839900) (lf 125355869667493) (lf 125355869667493)) (node (lf 1548449) (lf 88520618311694) (lf 1548449) (lf 1548449)) (node (lf 778329) (lf 1062964968028782606) (lf 778329) (lf 778329)) (node (lf 115457138711701987074490430) (lf 9224480049914646020200) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8707709974640019669132) (lf 9372026940224896368670) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082829) (lf 107762944606246) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726091) (lf 8707809043382299934746) (lf 15906726091) (lf 15906726091)) (lf 3522857))) (node (node (node (lf 221205) (lf 3424633) (lf 221205) (lf 221205)) (node (lf 12416639155) (lf 9372062981116543303732) (lf 12416639155) (lf 12416639155)) (node (lf 117112149942421) (lf 1157554860700041298) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315699) (lf 9224173771055123808298) (lf 16846315699) (lf 16846315699))) (node (node (lf 51129237069845) (lf 9297996761853464100880) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094074909) (lf 9371927890719907987540) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855819) (lf 97865930522636) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056315) (lf 9003056050843736145988) (lf 2056315) (lf 2056315))) (node (node (lf 101166882300068) (lf 7822338307344378200092) (lf 101166882300068) (lf 101166882300068)) (node (lf 125908377247941) (lf 129753177489422) (lf 125908377247941) (lf 125908377247941)) (node (lf 2105561) (lf 7231889370199221420052) (lf 2105561) (lf 2105561)) (lf 2105593)) (node (node (lf 130853696299178) (lf 9371864816135868874792) (lf 130853696299178) (lf 130853696299178)) (node (lf 8707800064226900869260) (lf 135250735710246) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1639371844329504812) (lf 8560172045895129923620) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3359031)))) (node (node (node (node (lf 1188989886728896521) (lf 3162443) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16174686353) (lf 9371864818334892130348) (lf 16174686353) (lf 16174686353)) (node (lf 7583965261) (lf 11946696754) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007367613317292) (lf 1044928579017981990) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 116560313417877) (lf 3506559) (lf 116560313417877) (lf 116560313417877)) (node (lf 12416622761) (lf 8043708259921224646714) (lf 12416622761) (lf 12416622761)) (node (lf 16577716439) (lf 1126035157578367094) (lf 16577716439) (lf 16577716439)) (node (lf 139104664330421) (lf 9076743933653255077930) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 86441664369572614550798350) (lf 6198817661073102192664) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228243487) (lf 88520618311688) (lf 4228243487) (lf 4228243487)) (node (lf 16980353243) (lf 9932275726) (lf 16980353243) (lf 16980353243)) (node (lf 9298289549712696230074) (lf 130857722298476) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 59926403964965) (lf 6715398556030482104350) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 1157532866709061658) (lf 1663051) (lf 1663051)) (node (lf 909417) (lf 9076870022348193775636) (lf 909417) (lf 909417)) (lf 3408145))) (node (node (node (lf 112160656195725) (lf 3375457) (lf 112160656195725) (lf 112160656195725)) (node (lf 29140480991253) (lf 9371765740242601426990) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033618231379) (lf 1157560357318737988) (lf 50033618231379) (lf 50033618231379)) (node (lf 1144046262788374702) (lf 1126007667169984550) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10330573028833030774792) (lf 6198817656675055681552) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 67623924949019) (lf 9371900862525073948744) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885013) (lf 11408850952) (lf 16711885013) (lf 16711885013)) (node (lf 136905775538359) (lf 130853829984306) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 29140078370853) (lf 9372062965723380514840) (lf 29140078370853) (lf 29140078370853)) (node (lf 1056831) (lf 137449758998536) (lf 1056831) (lf 1056831)) (node (lf 8523603999) (lf 945853783786012686) (lf 8523603999) (lf 8523603999)) (node (lf 139105067180221) (lf 9224480033421971603530) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 130303739125901) (lf 8043681222930297585694) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551710789) (lf 17248321572) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905372803273) (lf 107762474844186) (lf 136905372803273) (lf 136905372803273)) (lf 3408159))) (node (node (node (lf 44531361898505) (lf 3457393) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025301) (lf 9372026949020989390894) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327672045637) (lf 16510099574) (lf 64327672045637) (lf 64327672045637)) (node (lf 9445818464107210014896) (lf 1071984262045827110) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 102815008792731) (lf 7895981161854204739600) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001260109995) (lf 9298276018015710412876) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733439179) (lf 81373255860236) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445950812216) (lf 9224480020227832070194) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3691323431) (lf 6862972507520915324956) (lf 3691323431) (lf 3691323431)) (node (lf 2105529) (lf 17247289358) (lf 2105529) (lf 2105529)) (node (lf 729169) (lf 1099008059235991566) (lf 729169) (lf 729169)) (lf 140204310388927)) (node (node (lf 34637770743847) (lf 6715398561528040243240) (lf 34637770743847) (lf 34637770743847)) (node (lf 130306960629963) (lf 1056806) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040943787) (lf 8781695098869074690074) (lf 16040943787) (lf 16040943787)) (lf 3260715))) (node (node (node (lf 679963) (lf 3539321) (lf 679963) (lf 679963)) (node (lf 135802505322675) (lf 9371783759039157452854) (lf 135802505322675) (lf 135802505322675)) (node (lf 121510330671253) (lf 1157562557281550418) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727597867093) (lf 8560172049193664806954) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85837127663781805736280076) (lf 9371846788543219826704) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107741) (lf 9372026971011221946454) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675210) (lf 111060070252556) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 69827243499579) (lf 129755928952906) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 127555698294953) (lf 9371900838335818137628) (lf 127555698294953) (lf 127555698294953)) (node (lf 125358554284229) (lf 141303619682318) (lf 125358554284229) (lf 125358554284229)) (node (lf 9445732885817342951584) (lf 107762072190996) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3350935)) (node (node (lf 3288719405) (lf 9372026945722454507560) (lf 3288719405) (lf 3288719405)) (node (lf 1695823) (lf 882798996258062378) (lf 1695823) (lf 1695823)) (node (lf 139104127639725) (lf 127554355527716) (lf 139104127639725) (lf 139104127639725)) (lf 3408193)))) (node (node (node (node (lf 42333143965709) (lf 3293515) (lf 42333143965709) (lf 42333143965709)) (node (lf 1378133375436881971) (lf 8855419034664868462636) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 7583965201) (lf 1157554858552557618) (lf 7583965201) (lf 7583965201)) (node (lf 7584210991) (lf 882803388063301670) (lf 7584210991) (lf 7584210991))) (node (node (lf 1499289) (lf 6420151563962208682000) (lf 1499289) (lf 1499289)) (node (lf 16711622825) (lf 9371900854828492554298) (lf 16711622825) (lf 16711622825)) (node (lf 5973401625) (lf 114696) (lf 5973401625) (lf 5973401625)) (node (lf 9298276040563618382004) (lf 9076861027243566923818) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14966841503) (lf 8043492068447412797464) (lf 14966841503) (lf 14966841503)) (node (lf 12819325087) (lf 93469293232136) (lf 12819325087) (lf 12819325087)) (node (lf 14832803997) (lf 93461307244558) (lf 14832803997) (lf 14832803997)) (node (lf 68727732084829) (lf 134156391448686) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 59926403915789) (lf 7379517371482252951582) (lf 59926403915789) (lf 59926403915789)) (node (lf 181425459019851) (lf 17248239642) (lf 181425459019851) (lf 181425459019851)) (node (lf 909351) (lf 1044919782924927002) (lf 909351) (lf 909351)) (lf 3522833))) (node (node (node (lf 25840603766799) (lf 3490145) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987297813) (lf 9297996778346138517550) (lf 64324987297813) (lf 64324987297813)) (node (lf 133605092925651) (lf 14094180434) (lf 133605092925651) (lf 133605092925651)) (node (lf 1974385) (lf 15838576678) (lf 1974385) (lf 1974385))) (node (node (lf 972878685320454292) (lf 7526983229984559317008) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 103916399648923) (lf 9372062992111659581512) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711884953) (lf 13153894408) (lf 16711884953) (lf 16711884953)) (node (lf 135805995245751) (lf 7748542335944778924082) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 160532187643941) (lf 6862900449926877265948) (lf 160532187643941) (lf 160532187643941)) (node (lf 96718788214909369626001440) (lf 765700456734605324) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070879) (lf 14093533198) (lf 14967070879) (lf 14967070879)) (node (lf 9445872513900345000124) (lf 8781713144053909782610) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103915460010125) (lf 8043708244528061857822) (lf 103915460010125) (lf 103915460010125)) (node (lf 59929625468997) (lf 1157552658589745188) (lf 59929625468997) (lf 59929625468997)) (node (lf 1117024664621449416) (lf 115459056353306) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3195173))) (node (node (node (lf 82209907429036952849072136) (lf 3178869) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9002857885867424759972) (lf 8043618184630142189620) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400518164) (lf 17249026170) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577896691) (lf 97867943788586) (lf 16577896691) (lf 16577896691))) (node (node (lf 102265185861787) (lf 7600842263873569800208) (lf 102265185861787) (lf 102265185861787)) (node (lf 9224227824150620029098) (lf 9371909873022863589454) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733373595) (lf 90169349013516) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775456473) (lf 129755526299716) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 22542605918217) (lf 9371765730346996776988) (lf 22542605918217) (lf 22542605918217)) (node (lf 9445588753034933305504) (lf 270350) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827025) (lf 6567779561946705330196) (lf 1827025) (lf 1827025)) (lf 9445881518900173848766)) (node (node (lf 61026049810447) (lf 8043618178033072422952) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912724033677) (lf 141301337702438) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 11006165028) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457325))) (node (node (node (lf 5704491029) (lf 3244411) (lf 5704491029) (lf 5704491029)) (node (lf 3825655833) (lf 7896134305132256542774) (lf 3825655833) (lf 3825655833)) (node (lf 8117540287063797563540) (lf 1108013062487457896) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1675407239156768820) (lf 129753781469226) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 121506572230797) (lf 9298077826646756917264) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091067) (lf 9372063002007264231514) (lf 16980091067) (lf 16980091067)) (node (lf 9224362949183415074970) (lf 130851279847436) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140204713140467) (lf 137452510462026) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1342104577880981547) (lf 9298140883638609985564) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 48933166948361) (lf 141297176592404) (lf 48933166948361) (lf 48933166948361)) (node (lf 16242262244) (lf 129752305074196) (lf 16242262244) (lf 16242262244)) (lf 3514795)) (node (node (lf 7583703085) (lf 7600842279266732589100) (lf 7583703085) (lf 7583703085)) (node (lf 61029271330831) (lf 1157536166317735978) (lf 61029271330831) (lf 61029271330831)) (node (lf 132507057823917) (lf 135250937036836) (lf 132507057823917) (lf 132507057823917)) (lf 3522881)))) (node (node (node (node (lf 1207006483456327693) (lf 3490125) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 133603213631667) (lf 9372026947921477763116) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027448465) (lf 1125997774183022642) (lf 14027448465) (lf 14027448465)) (node (lf 8523735119) (lf 1071954575231434790) (lf 8523735119) (lf 8523735119))) (node (node (lf 1761439) (lf 6198808649475800924176) (lf 1761439) (lf 1761439)) (node (lf 67624059232299) (lf 9371927876426256826426) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120901705) (lf 909808493555515400) (lf 8120901705) (lf 8120901705)) (node (lf 2023543) (lf 9224480015829785559082) (lf 2023543) (lf 2023543))) (node (node (lf 270365) (lf 7527091320773662916632) (lf 270365) (lf 270365)) (node (lf 17114325175) (lf 2105352) (lf 17114325175) (lf 17114325175)) (node (lf 6376087639) (lf 129749620146190) (lf 6376087639) (lf 6376087639)) (node (lf 68727329366077) (lf 137455329034356) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 97318390292645) (lf 9371765731446508404766) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314800843) (lf 1157555956453589018) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121098345) (lf 8560054946807259938842) (lf 8121098345) (lf 8121098345)) (lf 3522841))) (node (node (node (lf 1215997190170869775) (lf 3178861) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 101716973740181) (lf 8855364992568851546158) (lf 101716973740181) (lf 101716973740181)) (node (lf 133055269994707) (lf 17248878696) (lf 133055269994707) (lf 133055269994707)) (node (lf 111225898279994892218925104) (lf 16778215462) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 50029859676187) (lf 6420223621556246741008) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001394393243) (lf 9371873843126332932172) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626341195859) (lf 15570108424) (lf 67626341195859) (lf 67626341195859)) (node (lf 1117028513516011702) (lf 8707809056576439468082) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 125906229469349) (lf 9371657643955939688476) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564833) (lf 1071945231396356108) (lf 1564833) (lf 1564833)) (node (lf 17114587343) (lf 16375513102) (lf 17114587343) (lf 17114587343)) (node (lf 69827243729007) (lf 9224444009022999085138) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 6936768500368374268044) (lf 8855419026968287068190) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947084) (lf 1157562554194542628) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117024664621220008) (lf 134150754304026) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3326245))) (node (node (node (lf 114359947894924) (lf 3342709) (lf 114359947894924) (lf 114359947894924)) (node (lf 31339772796967) (lf 9371873829932193398836) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330785989) (lf 1157554860163170378) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846348531) (lf 8707664936990316838954) (lf 16846348531) (lf 16846348531))) (node (node (lf 119859250970779) (lf 7527091316375616405520) (lf 119859250970779) (lf 119859250970779)) (node (lf 9224227823600260169882) (lf 9372026966613175435342) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245066907) (lf 945832893064986636) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445854497302812360920) (lf 137452107808836) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 89464347826477860678582280) (lf 9150422815860589019164) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 178126521434181) (lf 111061479538702) (lf 178126521434181) (lf 178126521434181)) (node (lf 1810641) (lf 9932423188) (lf 1810641) (lf 1810641)) (lf 1056889)) (node (node (lf 131403519221931) (lf 8855337967672552390696) (lf 131403519221931) (lf 131403519221931)) (node (lf 130305886822541) (lf 141303082745894) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722466349) (lf 9224137738959569895460) (lf 62129722466349) (lf 62129722466349)) (lf 3309875))) (node (node (node (lf 99516339658901) (lf 3391869) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120639541) (lf 9371909859828724056118) (lf 8120639541) (lf 8120639541)) (node (lf 9003002018649834291348) (lf 1099008062255956076) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905641320629) (lf 137450362978346) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 8117414157133615939732) (lf 9371900831738748370960) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12684992669) (lf 88520082333708) (lf 12684992669) (lf 12684992669)) (node (lf 6241869853) (lf 8560199054298754662412) (lf 6241869853) (lf 6241869853)) (node (lf 140204578857147) (lf 134154512400466) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 102816082665643) (lf 6346436652957855711262) (lf 102816082665643) (lf 102816082665643)) (node (lf 128107132035269) (lf 1157559254585868308) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241445) (lf 137448886583316) (lf 15638241445) (lf 15638241445)) (lf 3293449)) (node (node (lf 11879702701) (lf 9371765739143089799212) (lf 11879702701) (lf 11879702701)) (node (lf 122059751022794) (lf 1062942981353209898) (lf 122059751022794) (lf 122059751022794)) (node (lf 139104127590573) (lf 9002920925262728740900) (lf 139104127590573) (lf 139104127590573)) (lf 3227973))))) (node (node (node (node (node (lf 40134926016521) (lf 3457353) (lf 40134926016521) (lf 40134926016521)) (node (lf 16174686381) (lf 7822338316140471222316) (lf 16174686381) (lf 16174686381)) (node (lf 7583965263) (lf 1157560355573907498) (lf 7583965263) (lf 7583965263)) (node (lf 8855504637150434525356) (lf 882798990016725030) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 116558702772373) (lf 3539325) (lf 116558702772373) (lf 116558702772373)) (node (lf 12416639145) (lf 8043681238323460374586) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068499) (lf 1157560360137310318) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905641074869) (lf 9076707904856236048426) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 52228882915343) (lf 6198808653873847435288) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341791) (lf 88520081375240) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 9076861010750892507148) (lf 8389369885) (lf 8389369885)) (node (lf 9372081034555501134010) (lf 134155988795496) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 128655344124075) (lf 6715389548831227346974) (lf 128655344124075) (lf 128655344124075)) (node (lf 127557845983428) (lf 1157518573057687578) (lf 127557845983428) (lf 127557845983428)) (node (lf 16443547813) (lf 8707908119275567382548) (lf 16443547813) (lf 16443547813)) (lf 3162383))) (node (node (node (lf 112711552868493) (lf 3359067) (lf 112711552868493) (lf 112711552868493)) (node (lf 133053390700723) (lf 7600878309163263246382) (lf 133053390700723) (lf 133053390700723)) (node (lf 14027399313) (lf 1157554859760517188) (lf 14027399313) (lf 14027399313)) (node (lf 132507191861423) (lf 1044942872669356070) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 31337759285257) (lf 7822122127965194256400) (lf 31337759285257) (lf 31337759285257)) (node (lf 67624193450011) (lf 9371864833728054919240) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711885015) (lf 107756703236104) (lf 16711885015) (lf 16711885015)) (node (lf 8121147447) (lf 115460666966066) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319065) (lf 7896134288639582126104) (lf 1319065) (lf 1319065)) (node (lf 516157) (lf 141303619682312) (lf 516157) (lf 516157)) (node (lf 6376054815) (lf 1098971775351734286) (lf 6376054815) (lf 6376054815)) (node (lf 139105067245805) (lf 9003056054142271029322) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 130303739125925) (lf 9297996769550045495326) (lf 130303739125925) (lf 130303739125925)) (node (lf 128657491869899) (lf 141298250334244) (lf 128657491869899) (lf 128657491869899)) (node (lf 62129453998121) (lf 8560090975604278968346) (lf 62129453998121) (lf 62129453998121)) (lf 3490077))) (node (node (node (lf 26939175854093) (lf 3375473) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322573477) (lf 9298140893534214635566) (lf 134702322573477) (lf 134702322573477)) (node (lf 46734814781461) (lf 16375881844) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192074417) (lf 1098993765584617510) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6107160603) (lf 6715389541134645952528) (lf 6107160603) (lf 6107160603)) (node (lf 138001528610987) (lf 9150666036628746534988) (lf 138001528610987) (lf 138001528610987)) (node (lf 67626072629275) (lf 16778215432) (lf 67626072629275) (lf 67626072629275)) (node (lf 66528440393785) (lf 9003056040948131495986) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 125356406538405) (lf 6420241642551826022428) (lf 125356406538405) (lf 125356406538405)) (node (lf 2105533) (lf 88521021014030) (lf 2105533) (lf 2105533)) (node (lf 778321) (lf 1071972167417741326) (lf 778321) (lf 778321)) (node (lf 140204578889967) (lf 9076870070726705397868) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 8707709976289488437388) (lf 9372062969021915398174) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793849541) (lf 141300398063654) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906726059) (lf 8781596019677272358938) (lf 15906726059) (lf 15906726059)) (lf 3162411))) (node (node (node (lf 417813) (lf 3449251) (lf 417813) (lf 417813)) (node (lf 135802102669491) (lf 7527109351664846848054) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470319253) (lf 1157555960211685458) (lf 134704470319253) (lf 134704470319253)) (node (lf 16309182643) (lf 107763548586026) (lf 16309182643) (lf 16309182643))) (node (node (lf 33537051025421) (lf 9371783738148436525072) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107765) (lf 9298239993616737894484) (lf 8389107765) (lf 8389107765)) (node (lf 120410684874907) (lf 107761535320076) (lf 120410684874907) (lf 120410684874907)) (node (lf 69827377979483) (lf 9224416979728653418564) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1044936280432255140) (lf 8043699236229295472668) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1026937276964864197) (lf 141303082745870) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1777825) (lf 93468420816916) (lf 1777825) (lf 1777825)) (lf 2105585)) (node (node (lf 1071961176731410602) (lf 8855364989270316662824) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 8707854109071898132620) (lf 141303753916454) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1639378441399271468) (lf 8707745998485074772004) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3359035)))) (node (node (node (node (lf 1188989886728962057) (lf 3195211) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1466419) (lf 8855364991469339918380) (lf 1466419) (lf 1466419)) (node (lf 5436448785) (lf 17248436274) (lf 5436448785) (lf 5436448785)) (node (lf 1957999) (lf 1062942977795899430) (lf 1957999) (lf 1957999))) (node (node (lf 1302681) (lf 3539327) (lf 1302681) (lf 1302681)) (node (lf 12416622745) (lf 8855364999165921312826) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568621101266) (lf 1157562559697469558) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 134705544077493) (lf 9224317886243199926314) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10551960982613844549646) (lf 6715326495137909162008) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 8523341855) (lf 141297176444936) (lf 8523341855) (lf 8523341855)) (node (lf 14832853149) (lf 10334978062) (lf 14832853149) (lf 14832853149)) (node (lf 9372076526007534436538) (lf 134156257230956) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 33538124898317) (lf 7379481342685233922078) (lf 33538124898317) (lf 33538124898317)) (node (lf 50033081294923) (lf 10335035418) (lf 50033081294923) (lf 50033081294923)) (node (lf 974953) (lf 90170288537626) (lf 974953) (lf 974953)) (lf 3440913))) (node (node (node (lf 112161729937549) (lf 3408225) (lf 112161729937549) (lf 112161729937549)) (node (lf 64324987412517) (lf 7600896323561772761134) (lf 64324987412517) (lf 64324987412517)) (node (lf 6107603027) (lf 13557309514) (lf 6107603027) (lf 6107603027)) (node (lf 1080995317913600174) (lf 13556596774) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 84628054252200188107194376) (lf 6346391609265000529936) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 67623924883483) (lf 9371927884122838220872) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564368537) (lf 909820588183601160) (lf 14564368537) (lf 14564368537)) (node (lf 140204444672215) (lf 134152364916786) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1315079681447624741) (lf 6346391615862070296604) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 499769) (lf 88520081391628) (lf 499769) (lf 499769)) (node (lf 14967070935) (lf 1062947375842476046) (lf 14967070935) (lf 14967070935)) (node (lf 139104664527069) (lf 9003056058540317540434) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 97318390243469) (lf 7600977379558972555294) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 909817295487451172) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803241) (lf 7748515301152875118618) (lf 136905372803241) (lf 136905372803241)) (lf 3440927))) (node (node (node (lf 26939175837705) (lf 3482023) (lf 26939175837705) (lf 26939175837705)) (node (lf 103915996881045) (lf 9372062977818008420398) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135043605) (lf 16509837430) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464107209818288) (lf 1108013059601661990) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 120407194837147) (lf 6715398548333900709904) (lf 120407194837147) (lf 120407194837147)) (node (lf 138001260109979) (lf 9372062994310682837068) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003542139091) (lf 84671790792716) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445145505848) (lf 111063828348996) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1324087980348211239) (lf 7527055294175667142684) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1450145) (lf 93469293232142) (lf 1450145) (lf 1450145)) (node (lf 106390194915959185433296928) (lf 84672327663636) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 9445881521099734106334)) (node (node (lf 25841409253391) (lf 7379481348182792060968) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793849485) (lf 2105382) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846250187) (lf 9076870025646728658970) (lf 16846250187) (lf 16846250187)) (lf 3309867))) (node (node (node (lf 679987) (lf 3162491) (lf 679987) (lf 679987)) (node (lf 16577388723) (lf 9371846809433940754486) (lf 16577388723) (lf 16577388723)) (node (lf 134705007206549) (lf 1157554862176436328) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727597867061) (lf 111062083518506) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 85837127663781805736230924) (lf 7600977371862391160848) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107381) (lf 9372062999808240975958) (lf 12685107381) (lf 12685107381)) (node (lf 8191345281055680184474) (lf 115458116829196) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1702429936701104218) (lf 130855440597066) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 1044936280432255140) (lf 8043744272225569259548) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 125358554316997) (lf 137449758998542) (lf 125358554316997) (lf 125358554316997)) (node (lf 1925349) (lf 111060607123476) (lf 1925349) (lf 1925349)) (lf 3416479)) (node (node (lf 3288719401) (lf 9372062974519473537064) (lf 3288719401) (lf 3288719401)) (node (lf 44535523139599) (lf 11409825834) (lf 44535523139599) (lf 44535523139599)) (node (lf 130307900154029) (lf 129753378816036) (lf 130307900154029) (lf 130307900154029)) (lf 3440961)))) (node (node (node (node (lf 42334217707533) (lf 3342667) (lf 42334217707533) (lf 42334217707533)) (node (lf 102816619602099) (lf 9298140892434703007788) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448525) (lf 1157555958064201778) (lf 14027448525) (lf 14027448525)) (node (lf 69826572574799) (lf 11945787430) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1761433) (lf 6715299469142098378768) (lf 1761433) (lf 1761433)) (node (lf 16711622809) (lf 8855419042361449857082) (lf 16711622809) (lf 16711622809)) (node (lf 5973385289) (lf 81366410756104) (lf 5973385289) (lf 5973385289)) (node (lf 9150688575524852891828) (lf 9224434979833511772202) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 999903581619609754) (lf 6346436649659320827928) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 17114325179) (lf 97867339808776) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 97859890626574) (lf 16980353229) (lf 16980353229)) (node (lf 68727732084797) (lf 135255903092846) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 59927477723149) (lf 7527091324072197799966) (lf 59927477723149) (lf 59927477723149)) (node (lf 120410416455883) (lf 1157536165243994138) (lf 120410416455883) (lf 120410416455883)) (node (lf 974887) (lf 1071941381091803162) (lf 974887) (lf 974887)) (lf 3408153))) (node (node (node (lf 43432789811215) (lf 3514795) (lf 43432789811215) (lf 43432789811215)) (node (lf 93091568025198314593337380) (lf 9371783754641110941742) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 133605361361107) (lf 14093918290) (lf 133605361361107) (lf 133605361361107)) (node (lf 62129856946281) (lf 15972810790) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269787) (lf 7895918111459421437968) (lf 1269787) (lf 1269787)) (node (lf 138001394393267) (lf 9372081006510169096264) (lf 138001394393267) (lf 138001394393267)) (node (lf 9150562459341049888920) (lf 1044942872669356040) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 140204310192311) (lf 8560199075189475590194) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 160532187676709) (lf 7600770212876601507868) (lf 160532187676709) (lf 160532187676709)) (node (lf 1564861) (lf 10805673996) (lf 1564861) (lf 1564861)) (node (lf 14967038159) (lf 15570108430) (lf 14967038159) (lf 14967038159)) (node (lf 9445872513899808129212) (lf 9076861049233799479378) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 130304812884133) (lf 8043735266125826129950) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 1071946882073083940) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117024664621449384) (lf 127553684439066) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3227941))) (node (node (node (lf 82209907429036952849055752) (lf 3228021) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9002857885867424759956) (lf 9371846808334429126708) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311307530437) (lf 1157540566511796298) (lf 119311307530437) (lf 119311307530437)) (node (lf 16846332147) (lf 7453286339975785627690) (lf 16846332147) (lf 16846332147))) (node (node (lf 119857371906203) (lf 7895990169053459496976) (lf 119857371906203) (lf 119857371906203)) (node (lf 9224227824150620029082) (lf 9371927887421373104206) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003542139035) (lf 801717702841647116) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905775325369) (lf 130855037943876) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 57727112241189) (lf 7600896313666168111132) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 1318926) (lf 1613893) (lf 1613893)) (node (lf 2105567) (lf 90169885884436) (lf 2105567) (lf 2105567)) (lf 2105473)) (node (node (lf 34637770711055) (lf 7600959370658021179432) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323533) (lf 127554154201126) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 945846087204519972) (lf 1941613) (lf 1941613)) (lf 3506477))) (node (node (node (lf 5704687637) (lf 3277179) (lf 5704687637) (lf 5704687637)) (node (lf 8120639543) (lf 9150512902146787754038) (lf 8120639543) (lf 8120639543)) (node (lf 9003002018649834406036) (lf 1157560359734657128) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1675405039931916340) (lf 130853293113386) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 103914386137229) (lf 9371864802941729341456) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058221) (lf 9372063014101892137072) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956382669815962) (lf 134149814779916) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140204713140459) (lf 127557442535506) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 163830319906859) (lf 9371927859933582409756) (lf 163830319906859) (lf 163830319906859)) (node (lf 57729259970569) (lf 801729254290505748) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 130851816718356) (lf 15906709733) (lf 15906709733)) (lf 3547567)) (node (node (lf 3288670225) (lf 7895990184446622285868) (lf 3288670225) (lf 3288670225)) (node (lf 131405666967755) (lf 1157540564364312618) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091597) (lf 137449960325156) (lf 139104396091597) (lf 139104396091597)) (lf 3547567)))) (node (node (node (node (lf 1207006484530069517) (lf 3277139) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 102266796671155) (lf 9372062976718496792620) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027432137) (lf 1157562555134066738) (lf 14027432137) (lf 14027432137)) (node (lf 8523735087) (lf 1107983372787269670) (lf 8523735087) (lf 8523735087))) (node (node (lf 14429905055) (lf 6420169578360718196752) (lf 14429905055) (lf 14429905055)) (node (lf 67624059232283) (lf 9298239979323086733370) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973286937) (lf 1044916484389896200) (lf 5973286937) (lf 5973286937)) (node (lf 8523817079) (lf 107764085456946) (lf 8523817079) (lf 8523817079))) (node (node (lf 270361) (lf 9371765728147973521432) (lf 270361) (lf 270361)) (node (lf 12819226783) (lf 111061479538696) (lf 12819226783) (lf 12819226783)) (node (lf 6376087631) (lf 134148203528206) (lf 6376087631) (lf 6376087631)) (node (lf 114852675792889672658419772) (lf 137455463252086) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 97318390292621) (lf 7600896314765679738910) (lf 97318390292621) (lf 97318390292621)) (node (lf 1053962173398221003) (lf 1157559254988521498) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7584161865) (lf 7231925402294775332890) (lf 7584161865) (lf 7584161865)) (lf 3375389))) (node (node (node (lf 1216014783430656015) (lf 3244397) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 103915996995749) (lf 9298086850338686091310) (lf 103915996995749) (lf 103915996995749)) (node (lf 133055538430163) (lf 15839010924) (lf 133055538430163) (lf 133055538430163)) (node (lf 132507192107241) (lf 945866977925742630) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3959660571) (lf 6715371526736136437776) (lf 3959660571) (lf 3959660571)) (node (lf 105015911276715) (lf 9371900864724097204300) (lf 105015911276715) (lf 105015911276715)) (node (lf 67626341195803) (lf 15838576648) (lf 67626341195803) (lf 67626341195803)) (node (lf 1144050661371592886) (lf 8781596032871411892274) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 125906229502117) (lf 6346436651858344083484) (lf 125906229502117) (lf 125906229502117)) (node (lf 2105535) (lf 1157559254048997388) (lf 2105535) (lf 2105535)) (node (lf 14966972575) (lf 16509747214) (lf 14966972575) (lf 14966972575)) (node (lf 69826975227999) (lf 8781713156148537688168) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 8707709976289488486564) (lf 9150566932148176764958) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114897932) (lf 93469293232166) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052578913616040) (lf 135250265948186) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3211559))) (node (node (node (lf 936845490254913676) (lf 3252619) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 34638307680295) (lf 9371900851529957670964) (lf 34638307680295) (lf 34638307680295)) (node (lf 134705007206611) (lf 1157555959674814538) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880275) (lf 8781451913285289263146) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286173) (lf 9150404794865009737744) (lf 1286173) (lf 1286173)) (node (lf 4094124085) (lf 9372062995410194464846) (lf 4094124085) (lf 4094124085)) (node (lf 138003676356811) (lf 1107962482066243596) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445854497302812229816) (lf 8560199085085080240196) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 89464347826477860678565896) (lf 9297996768450533867548) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 178126521466949) (lf 115459526115342) (lf 178126521466949) (lf 178126521466949)) (node (lf 2105565) (lf 945837291111497748) (lf 2105565) (lf 2105565)) (lf 1056881)) (node (node (lf 131404458746027) (lf 9150485872852442087464) (lf 131404458746027) (lf 131404458746027)) (node (lf 130306960629901) (lf 130852689133606) (lf 130306960629901) (lf 130306960629901)) (node (lf 68726792233005) (lf 97867541135396) (lf 68726792233005) (lf 68726792233005)) (lf 3326259))) (node (node (node (lf 117108525703317) (lf 3416479) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825541145) (lf 9371927874227233570870) (lf 3825541145) (lf 3825541145)) (node (lf 1761367) (lf 1157559260491448428) (lf 1761367) (lf 1761367)) (node (lf 139104664576213) (lf 7748542331546732412970) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8117414157133615939724) (lf 9298140877041540218896) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980091053) (lf 93469293944874) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 8560235083095773691916) (lf 8389369941) (lf 8389369941)) (node (lf 140204578791611) (lf 135254024044626) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 129205167038635) (lf 6715371534432717832222) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107668906181) (lf 1157560354097512468) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443613413) (lf 7748542319452104507412) (lf 16443613413) (lf 16443613413)) (lf 3178765)) (node (node (lf 11879702697) (lf 8043618180232095678508) (lf 11879702697) (lf 11879702697)) (node (lf 1071978771065200842) (lf 1157554858015686698) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 130307497500845) (lf 8560235096289913225252) (lf 130307497500845) (lf 130307497500845)) (lf 3260741))))) (node (node (node (node (node (lf 40134926082057) (lf 3490121) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879653521) (lf 8043699245025388494892) (lf 11879653521) (lf 11879653521)) (node (lf 5436465169) (lf 1125993376136511530) (lf 5436465169) (lf 5436465169)) (node (lf 9298240007368015970476) (lf 11408850982) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 954862087519273109) (lf 3359103) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12416639129) (lf 8043699252721969889338) (lf 12416639129) (lf 12416639129)) (node (lf 14967038163) (lf 1157560360539963508) (lf 14967038163) (lf 14967038163)) (node (lf 139104664461525) (lf 9224281857446180896810) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 52231030431771) (lf 6862891440528599253016) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341883) (lf 141296639508488) (lf 8523341883) (lf 8523341883)) (node (lf 14832853205) (lf 9076897039547911536652) (lf 14832853205) (lf 14832853205)) (node (lf 9372081034555501002938) (lf 135255500439656) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1417261) (lf 6862963501421172195358) (lf 1417261) (lf 1417261)) (node (lf 127557846040777) (lf 801729254693158938) (lf 127557846040777) (lf 127557846040777)) (node (lf 15369543845) (lf 9003056024455457079316) (lf 15369543845) (lf 15369543845)) (lf 3211535))) (node (node (node (lf 112711552966797) (lf 3539291) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 7896026214343152943150) (lf 1482805) (lf 1482805)) (node (lf 16174948497) (lf 1157555959272161348) (lf 16174948497) (lf 16174948497)) (node (lf 140203773255855) (lf 1062957271447273510) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10330428900450345582600) (lf 7895909104260166680592) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 32439015923739) (lf 8855365006862502707272) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384921) (lf 311304) (lf 14564384921) (lf 14564384921)) (node (lf 66528440148023) (lf 127555295051826) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1319057) (lf 9371900836136794882072) (lf 1319057) (lf 1319057)) (node (lf 516153) (lf 135250735710216) (lf 516153) (lf 516153)) (node (lf 8523604047) (lf 11945787406) (lf 8523604047) (lf 8523604047)) (node (lf 139105067245757) (lf 9224416983027188301898) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103915460059277) (lf 9371783745845017919518) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679437) (lf 765702107411333156) (lf 1679437) (lf 1679437)) (node (lf 66527500509225) (lf 8707664928194223816730) (lf 66527500509225) (lf 66527500509225)) (lf 3522845))) (node (node (node (lf 44531361898509) (lf 3408241) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322573461) (lf 9371927869829187059758) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135158293) (lf 17248977012) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507191877809) (lf 1108000964973576230) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 50031738740763) (lf 7600833256674315042832) (lf 50031738740763) (lf 50031738740763)) (node (lf 138001528610971) (lf 9298239989218691383372) (lf 138001528610971) (lf 138001528610971)) (node (lf 104575551798932480008470554) (lf 1044950569250865160) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 66528305946681) (lf 9224416969833048768562) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 125356406571173) (lf 7822194192156302082076) (lf 125356406571173) (lf 125356406571173)) (node (lf 1515697) (lf 90170758299662) (lf 1515697) (lf 1515697)) (node (lf 761945) (lf 1108000964973576206) (lf 761945) (lf 761945)) (node (lf 140204578889919) (lf 9224480052113669275756) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1433647) (lf 6420241649148895789096) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 311329) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 9076743924857162055706) (lf 16846282987) (lf 16846282987)) (lf 3195179))) (node (node (node (lf 679957) (lf 3473785) (lf 679957) (lf 679957)) (node (lf 16577405111) (lf 8043618185729653817398) (lf 16577405111) (lf 16577405111)) (node (lf 119311307415701) (lf 1157559258746617938) (lf 119311307415701) (lf 119311307415701)) (node (lf 9224480056519836713138) (lf 7453367404769078444074) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 51129237069837) (lf 7600959357463881646096) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094009373) (lf 9372026969911710318676) (lf 4094009373) (lf 4094009373)) (node (lf 138003407855771) (lf 7748515293456293724172) (lf 138003407855771) (lf 138003407855771)) (node (lf 69827377979451) (lf 115462277578826) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 127555161366692) (lf 9371864809538799108124) (lf 127555161366692) (lf 127555161366692)) (node (lf 116561924391109) (lf 130852689133582) (lf 116561924391109) (lf 116561924391109)) (node (lf 2105553) (lf 7453250299084138692628) (lf 2105553) (lf 2105553)) (lf 3187075)) (node (node (lf 130854635831471) (lf 9150512894450206359592) (lf 130854635831471) (lf 130854635831471)) (node (lf 8707854107422429315212) (lf 801734202965245994) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873069) (lf 111061680865316) (lf 132507057873069) (lf 132507057873069)) (lf 3350935)))) (node (node (node (node (lf 1155085) (lf 3244363) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 9298086849239174463532) (lf 3691421747) (lf 3691421747)) (node (lf 7583965257) (lf 1157540564901183538) (lf 7583965257) (lf 7583965257)) (node (lf 8523751535) (lf 1107978974740693030) (lf 8523751535) (lf 8523751535))) (node (node (lf 12282224793) (lf 5756068777307456864272) (lf 12282224793) (lf 12282224793)) (node (lf 16711622837) (lf 9371873833230728282170) (lf 16711622837) (lf 16711622837)) (node (lf 5973401685) (lf 882782497342062600) (lf 5973401685) (lf 5973401685)) (node (lf 9298276040563618513108) (lf 9003056036550084984874) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12819095707) (lf 6862900447727854010392) (lf 12819095707) (lf 12819095707)) (node (lf 12819325111) (lf 90170758299656) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 945840589646282766) (lf 14832804045) (lf 14832804045)) (node (lf 2072701) (lf 135255768875116) (lf 2072701) (lf 2072701))) (node (node (lf 59926403964941) (lf 8043564129339985739806) (lf 59926403964941) (lf 59926403964941)) (node (lf 181424653697099) (lf 10805788698) (lf 181424653697099) (lf 181424653697099)) (node (lf 860199) (lf 765696601867206682) (lf 860199) (lf 860199)) (lf 3457297))) (node (node (node (lf 112161730035853) (lf 3440993) (lf 112161730035853) (lf 112161730035853)) (node (lf 64324987412501) (lf 8043618181331607306286) (lf 64324987412501) (lf 64324987412501)) (node (lf 1522266157846528083) (lf 17248632906) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1144046262788145326) (lf 14093533222) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 12416393365) (lf 6862900443329807499280) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550665754) (lf 9372026963314640552008) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885001) (lf 1044928579017981960) (lf 16711885001) (lf 16711885001)) (node (lf 140204444672183) (lf 135251876560946) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1315079681447624741) (lf 6420178592157042720796) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 466993) (lf 88520081588236) (lf 466993) (lf 466993)) (node (lf 14967070927) (lf 13153894414) (lf 14967070927) (lf 14967070927)) (node (lf 9445872513900345131228) (lf 9076843034835289964626) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 130304007577765) (lf 8043699237328807100446) (lf 130304007577765) (lf 130304007577765)) (node (lf 59929625469003) (lf 1157536165915082788) (lf 59929625469003) (lf 59929625469003)) (node (lf 132506789159081) (lf 8560172040397571784730) (lf 132506789159081) (lf 132506789159081)) (lf 3490079))) (node (node (node (lf 44533509398537) (lf 3506545) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702322458773) (lf 9372080992216517935150) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762089264516544363790356) (lf 17248993398) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818464106941382832) (lf 1108016358136594470) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 120409073885339) (lf 7379481334988652527632) (lf 120409073885339) (lf 120409073885339)) (node (lf 138001260044443) (lf 9372081008709192351820) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510733439131) (lf 9076491715581447454732) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955257345633878072) (lf 115461874925636) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1384489) (lf 7600842270470639566876) (lf 1384489) (lf 1384489)) (node (lf 2105521) (lf 97867339808782) (lf 2105521) (lf 2105521)) (node (lf 1827037) (lf 8559982885914686996500) (lf 1827037) (lf 1827037)) (lf 9445881521099733975230)) (node (node (lf 61026049810471) (lf 7600842277067709333544) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871693) (lf 111061479538726) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846250155) (lf 9224480007033692536858) (lf 16846250155) (lf 16846250155)) (lf 3326251))) (node (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 16577454263) (lf 9298077847537477845046) (lf 16577454263) (lf 16577454263)) (node (lf 134704470204565) (lf 1157555961688080488) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329169461) (lf 115460130095146) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86322065875085) (lf 7822338300747308433424) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107373) (lf 9298239996915272777818) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675162) (lf 127552744914956) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1702428837122097210) (lf 134153975529546) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1400875) (lf 8855419025868775440412) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 725164212334313492) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 115458653700116) (lf 1990885) (lf 1990885)) (lf 3449251)) (node (node (lf 3288719377) (lf 6715398563727063498796) (lf 3288719377) (lf 3288719377)) (node (lf 52232104534031) (lf 17248370730) (lf 52232104534031) (lf 52232104534031)) (node (lf 139104396091621) (lf 130852890460196) (lf 139104396091621) (lf 139104396091621)) (lf 3473729)))) (node (node (node (node (lf 42334217805837) (lf 3391821) (lf 42334217805837) (lf 42334217805837)) (node (lf 133602945179827) (lf 9371927868729675431980) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027448521) (lf 1157559256599134258) (lf 14027448521) (lf 14027448521)) (node (lf 69826572574767) (lf 1044932977064558630) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14429905049) (lf 7895891089861657165840) (lf 14429905049) (lf 14429905049)) (node (lf 9150418326558640242840) (lf 9150566947541339553850) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901717) (lf 882786895388639240) (lf 8120901717) (lf 8120901717)) (node (lf 9298262528114529304756) (lf 9076870034442821681194) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1318945) (lf 7379454317788934766616) (lf 1318945) (lf 1318945)) (node (lf 12819292335) (lf 107762944606216) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 311310) (lf 14832738461) (lf 14832738461)) (node (lf 68727732019293) (lf 137454926381166) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 90673421238059478307651596) (lf 8043600158137004769310) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 129206509478091) (lf 1157540563290570778) (lf 129206509478091) (lf 129206509478091)) (node (lf 1612353545167503398) (lf 93468823470106) (lf 1612353545167503398) (lf 1612353545167503398)) (lf 3424537))) (node (node (node (lf 43433863553039) (lf 3539297) (lf 43433863553039) (lf 43433863553039)) (node (lf 93091568025198314593222676) (lf 7600959373956556062766) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 133605361377491) (lf 17248698450) (lf 133605361377491) (lf 133605361377491)) (node (lf 111225898279995991998988336) (lf 16375513126) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 2080612379) (lf 8043492064049366286352) (lf 2080612379) (lf 2080612379)) (node (lf 103916399583387) (lf 8855365009061525962828) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794139) (lf 13556596744) (lf 1794139) (lf 1794139)) (node (lf 1144050661371822294) (lf 9076707909254282559538) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 99517413531813) (lf 8043492070646436053020) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564857) (lf 17248124940) (lf 1564857) (lf 1564857)) (node (lf 17114587351) (lf 15838576654) (lf 17114587351) (lf 17114587351)) (node (lf 9445872510601273245884) (lf 9003083080138081812562) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 130303739076749) (lf 9371900839435329765406) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 1157559255659610148) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992018976014504) (lf 129752707727386) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3260709))) (node (node (node (lf 114910844559501) (lf 3277173) (lf 114910844559501) (lf 114910844559501)) (node (lf 9002857885867424645268) (lf 8855355988668131672116) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771155) (lf 1044946175029739594) (lf 134704738771155) (lf 134704738771155)) (node (lf 16443662547) (lf 7748434245155675324458) (lf 16443662547) (lf 16443662547))) (node (node (lf 981886983952629915) (lf 9371756716550672252944) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9224227824150619963546) (lf 9150666037728258162766) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245066955) (lf 882782497342275596) (lf 122610245066955) (lf 122610245066955)) (node (lf 136905641238745) (lf 134153572876356) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 57727112241161) (lf 8043618171436002656284) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734412161093) (lf 1056782) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826977) (lf 7748371182666264117268) (lf 1826977) (lf 1826977)) (lf 1056895)) (node (node (lf 61026049777679) (lf 7896107275837910876200) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 141302814277670) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 93469494558756) (lf 68727060930637) (lf 68727060930637)) (lf 3359023))) (node (node (node (lf 29139004497941) (lf 3309947) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639465) (lf 9371873831031705026614) (lf 3825639465) (lf 3825639465)) (node (lf 9002984002601856041108) (lf 1157562558757945448) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1675407238955171892) (lf 134151828045866) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 121506572181645) (lf 7896134284241535614992) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058205) (lf 9372081028500401651824) (lf 12685058205) (lf 12685058205)) (node (lf 6241869909) (lf 135249326424076) (lf 6241869909) (lf 6241869909)) (node (lf 139105067163867) (lf 129756465823826) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 163831125213227) (lf 9372026939125384740892) (lf 163831125213227) (lf 163831125213227)) (node (lf 12101532535098593320968) (lf 10805739540) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16443580645) (lf 134150351650836) (lf 16443580645) (lf 16443580645)) (lf 3383707)) (node (node (lf 7583703081) (lf 8855220876281263800364) (lf 7583703081) (lf 7583703081)) (node (lf 131406606491851) (lf 1044928582843695146) (lf 131406606491851) (lf 131406606491851)) (node (lf 139104396091565) (lf 8560199067492894195748) (lf 139104396091565) (lf 139104396091565)) (lf 3178821)))) (node (node (node (node (lf 1207006484530167821) (lf 3391829) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1089973376620331187) (lf 9372080991117006307372) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16174948557) (lf 13154656324) (lf 16174948557) (lf 16174948557)) (node (lf 69826438094895) (lf 1125997771565187110) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1761463) (lf 6715317483540607893520) (lf 1761463) (lf 1761463)) (node (lf 67624193450035) (lf 9372062984415078187066) (lf 67624193450035) (lf 67624193450035)) (node (lf 8120901657) (lf 10334978056) (lf 8120901657) (lf 8120901657)) (node (lf 69827109511255) (lf 7748515314347014651954) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 270353) (lf 8043618169236979400728) (lf 270353) (lf 270353)) (node (lf 17114325167) (lf 141302814277640) (lf 17114325167) (lf 17114325167)) (node (lf 6376087583) (lf 137447141064718) (lf 6376087583) (lf 6376087583)) (node (lf 114852675792889672658288700) (lf 8560235117180634153034) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 130304007577771) (lf 8043618172535514284062) (lf 130304007577771) (lf 130304007577771)) (node (lf 119860593524939) (lf 1157560354500165658) (lf 119860593524939) (lf 119860593524939)) (node (lf 7047028777) (lf 97866870046746) (lf 7047028777) (lf 7047028777)) (lf 3391773))) (node (node (node (lf 1216014783430770703) (lf 3309933) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 103915996995733) (lf 9371873826633658515502) (lf 103915996995733) (lf 103915996995733)) (node (lf 133055538446547) (lf 17248911468) (lf 133055538446547) (lf 133055538446547)) (node (lf 132507192107217) (lf 1044950569250865190) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6107144219) (lf 7379454313390888255504) (lf 6107144219) (lf 6107144219)) (node (lf 105015911276699) (lf 8855419052257054507084) (lf 105015911276699) (lf 105015911276699)) (node (lf 67626072694859) (lf 15972810760) (lf 67626072694859) (lf 67626072694859)) (node (lf 1144050111280234678) (lf 9076743938051301589042) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 98967590600869) (lf 7379454319987958022172) (lf 98967590600869) (lf 98967590600869)) (node (lf 1548473) (lf 1125988426924900364) (lf 1548473) (lf 1548473)) (node (lf 17114587295) (lf 16778215438) (lf 17114587295) (lf 17114587295)) (node (lf 115457138711704186634616894) (lf 9076870068527682142312) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8707655931444491223180) (lf 9298140884738121613342) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082885) (lf 141298653020198) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960235) (lf 137449289236506) (lf 16040960235) (lf 16040960235)) (lf 3424553))) (node (node (node (lf 114361021759633) (lf 3375481) (lf 114361021759633) (lf 114361021759633)) (node (lf 65424633258023) (lf 9371927873127721943092) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510330785941) (lf 1044950573076250706) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880243) (lf 9002812842170206535722) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944730714125) (lf 9371765723749927010320) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124061) (lf 9372081009808703979598) (lf 4094124061) (lf 4094124061)) (node (lf 122610245001371) (lf 93467883945996) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445854497302006923448) (lf 8560235113882099269700) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 128104984289445) (lf 9371783744745506291740) (lf 128104984289445) (lf 128104984289445)) (node (lf 117111747322053) (lf 127554154201102) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810593) (lf 1044916484390043668) (lf 1810593) (lf 1810593)) (lf 2105599)) (node (node (lf 104465417232554) (lf 9298059825442386935848) (lf 104465417232554) (lf 104465417232554)) (node (lf 8707854109071898132676) (lf 141303216980006) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1639378441600868428) (lf 7748434241857140441124) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3391797))) (node (node (node (lf 117110136316053) (lf 3441021) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639529) (lf 9372026953419035902006) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415315) (lf 1157560360003092588) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104933028053) (lf 8560199070791429079082) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8117414157133615890572) (lf 9372026932528314974224) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16980091037) (lf 141302814277665) (lf 16980091037) (lf 16980091037)) (node (lf 6241820701) (lf 8781596011980690964492) (lf 6241820701) (lf 6241820701)) (node (lf 140204578660539) (lf 137453047332946) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 102266259734699) (lf 7379454321087469649950) (lf 102266259734699) (lf 102266259734699)) (node (lf 1044953874766045380) (lf 738678859909857306) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 15906676933) (lf 8560199058696801173524) (lf 15906676933) (lf 15906676933)) (lf 3244301)) (node (node (lf 11879702673) (lf 7527172396562072010796) (lf 11879702673) (lf 11879702673)) (node (lf 130856783577295) (lf 1071950180607967274) (lf 130856783577295) (lf 130856783577295)) (node (lf 139104127393965) (lf 8781596025174830497828) (lf 139104127393965) (lf 139104127393965)) (lf 3293509))))))
set_option maxRecDepth 524288 in
private def p32829 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x170c2e287610ebe2a0c2ae8555068a0cf403f8081123a254c81182d709e229ac53e80c10dd22e82817c06f0b8217142b8856d0ebe1d8c54087611506159c1a8834f06960d1419e866b0cda29e4528807f0102094c112891d12a60b5c08e8281093e141417580b501d21e7c3b68795015a408c53b806102da237c00089d0a0471d7c3b18a81093e0a04037811d0ec22a0c4a9850505d602d4074879f0eda1e54056856706a20d3c81185ed205b017c01550238b8a15b43b287610ebe159c2b1834f0696182c81183db204f0e240b68a6d000e27423d1d02700de17042e2856d001e17543af876315021d9453f876115060d1419e8129036e27ec0a381f305d2066412187d305a61dc453587a3191219ac53c807f010224744a9811d205714140764c899912300c1548c16a04f15c42b6800f0baa1d7c3b18a810eca29fc3b08a830eaa158c2ae8b7b025206dc4fd860b03e60ba40cc83db0fa611ec3b88a79110219ac27e872296f71d7c3b18a810ec22a0c1a5834504ae29443368bb716f608ac1108c16a00f1d7c3b28a7f08161d845418501001e1d8c54087550aba0d441a583450d22401c128902712a6008407d88df023e07e411280cf0196407453e899b123a147c24f854d10621dc44259029945618da813c5010eaa0d1419e811b05d61c8c44187730f4a03ac05a82d70449401e3b187610d221a3c3af8a8115061d542b1855d0aaa01bc7b7807f010213ac48e895314fa047424f82eb200e123453d502394ee003c2cc806f0ebe1d8c540876115061d943aa89fb0c060ba42b885bf0d72408c812868f0d2201fc040891d12a60474140849f0a0a1b3c0768f9d10c1409664385911905408e3af876315021d84541856706a20d3c335866d14f22944040805f005129de3af876315021d8454187650ace15741a783450376180c30585710b8616cc1f0835f0d1e29e4335901a94571d7c3b28a7f0ace15541a7833d0c1a07941fe8a2b0c3229da810cb7b0ebe0d142ae835101fe254c80e80711239407e3328224a03b158c1a8834b0165406e6018b3d0ebe0d3c1a28bb7037606244fd501996d61d7c2b38351069e2c9402f804311bd405e33182cd044940562b782249ed7161432c8f6aa0271d943b085bf0c01404616680d29ecf0eb47b3500f869e0cf40ef500d846604d2805c5cb0c5140263b287610b8a1802803c4fb0a364002802c201026e058a801c75b0922146c2a64ff1883a3fc2800cfd901d93f862aa875f1fc13ffe19e855502293ff62bc836c9ff715347fd873e8e8715343a18ffb910e20aa7f7c1230a1a3fba7fcc7df046d3fde2bd81449feb19542b94ff383f607027f8c35f07013fbe297856a9fdb105c2978fe7135215ac1ca8feb89520db27f4c35f0a1e0f82328c7650ca13f9e283850906d93f961ca83fa946f1fac19949a9882e0fea4c6c9a9006e00d44c649a9935200cc51b4fe3826e05b27f0c3fb07fe17243154fdf8cbe088a7eec775106d3f6e3b788629fb315343cf887d105910ae27b842a9faf21f43e8442b8a3610aa7eac1230a2e009c07e442b891e10ac2a6844f105a3f4e43e881e90671dcc419854c9fa315441fd4fcf8a0217740cc83bd0faa206e41a881a910f22244434fcd8af20daa7e5c5b10dc13e867d087d29f9317043024bbb84020bd409b81ba97732ee45dd83529f8f03b411b87a110ca1f827e2c65b0ae53f0e2e785729f8304dc7dfc2f504a53ef62ba85729f7716042c383de96e717042b94b7196e22dcc1a94be797d22f9c1a94fb9977a2efc1a94fb7861e0b427dac24301053ece1c78f6502ed3ec633185728f0f1e1c438880c9f5f20a443b4fad85d63e7a7d5c5cb0ae53ea62e883a49f4f1d1435f4fa58b9e3e923f2c8890fc93e9616581849f47171c2b94fa1909a1e8a3a1c7570e853e7e3ac8505066603b43f58f9d90fa1e7a7cdc75d0c723e66199884b109a1fba7cbc463087921ce42e88729f2b068c0144f938b0a15ca7c8c65f0ae53e3e3e2883b90de20ea7c6cf6507213d8612781469eaf1d943b0875f15be185c56c4b978cba3d5a3e4c7650ec21d7c1a7833d1ec2171c5cb86630e0a0b2c0ef862a8ed31da43e447cf839a05e23b5c76b0f9d3e263e783591f0b1dac4004f7787263d367b28178972f3d3432d8f57172d3d367b085c70eca1d843af855d0aaa3e142b786290e063d345c48f771f1213b27c5c8710f0d3d367a68f898ace155427183fa9f0b3e147b085c70ec21d7c7c487030cc23d327c4cf851f12138c7a64f899ec2171c2ae855509da3e1e3308572972701a45c94f858b2a30627bbc4e300d6303a407c85d101d2e5e7bb8b9700d2303a7bbc06d1eed3e0e3b587ba9eeb1d943b08f749f030f241b64f7f83163df609a8f7b9ee61f127bcc44306b93dde0358b88903b210c40e4f75878e18027a6c06d1e993d5e3b1875f1ead3dce43787b097372e6c0348c148efb21bc3be4f7188c6022a7b7c7630ec2119434747d990861f62526c6a914993db63538adc9ed71d8c3b082450d213da67b183929ecf0e447ac83589ecb1f347b1c82910253d862c98c429ebf0eac7aec3911eb70d747acc80b0fef21bc3fb4f5789121ada7aac0df003d3d4e1d5835c8f931f240bb4f5190ba1f227a7c5db0bba2bba3dec8710f793d360348b969e97103c0fb85a50c713d261a7834b02c9) (ReplayFast.packedGroup 6 0x2a0c17585050eca29fc20981f9023e1d8c540875506a2266a81ac7610ebe2a0c17585050eca29fc20981f9023e1d8c540875506a219ac24b899b8d9e2184431876d0ede1e7c3c6882f01d601442a680b5020a3ffc4cd50278ebe1d9453f8761150617644fd90270ec62a043aa85630aba0d441a5834506aa0d7c53c866b092e13f481e85990d9e21843b6881f08a601bc059891d00f240d281ec5670ac60e1a3ddc32f0ebe1d8c540876514fe1d8454185670ac60d3c1a587bb0b32168c4e88b21071205b42ec85d70b0e27ec538813706be294434c866d164931563c6876f14571e5c05547bb9456409c62a87bb1fd1409e3af876514fe1d8454185d913f61d8c540834b204309fc13d89d1200a294262ac75f0ec62a0453c84970ec22a0c335876514fe28ac2eb8a710bb227ec1978755069e0d1436788630ede1e3458f901b164a237c2bb81f90d3215240e281370b691526007802511be047c2a44a2b865e2c823ddc32f0ebe1d9453f876115060d7c53885d7164115262098054865f28ac1978575163e1d7c3b08a830ec62a041978575145615f4638866b14f219b4528857f0ac6157423d807f123a16042b3834f0696409a197ca2b0a9217543af876315021d9453f876115061d542b1855d0c0618043dd832f0a8e152c24b849b093e29e4536891d06be11c4239866900fa254c175872310f61db480d884711be29f60fc863a865f1eec3b287610a9218042ea875f0ec62a0454187550ac615742aa902100de0cbc334866b0cda29e4528847100fe02041e3891d12a6047428282eb207a1db43cf887b01d21c8405a84ed14fa130c2628c54a07b1d7c3b18a8105020474819c79501510cbe810806f145617543af876315021d9453f876115061d542b38351069e40cc4a9811b0a0a0bac53d8723065e21ec441876d0ee6211c3d2863b01da104c007903b80c2237a819d0210eca1d842a486010c0628ac2ea875f0ec62a0453f875520661b3c431876f1092406c46f903983f2104c31d503785ca1c8a819c28104f6247403d8a50a0431eec3b287610a921804301875f0aba0d441a29021206640d64a9802701fd40ce51585d50ebe1d8c540876115061d542b18351069629ec811c2811fa540863af876315021d8454185630aba19a4335847514f129ee17585050d9e1c8c4308a7790fa21ea3ddc7bb14f601bc3af8a7713a21d8c540827f14561d542b1835106964084367849f1fa702cc48e47bb94f601bc2a487610ebe1d8c5408a8306960d14334866d14a21eec12a4a7b8ebe1d8c5408a7713a209fc21487650ec21524300860314562a0c3aa856306a20d2c7e98a79204229ec367866d14a2408c80d88df00022474817c07f0165406e2b38351069e406a811c7650ec616d458f4a7b8eaa1d843af8a830ec62a04515842914ee274413f8fd314f215242488a7b086615ca810c75f0eca29fc0fb87610a9218043018a2b0baa1d542b38351069e218c3b788490c76104c46f901b804a01827e9c66b092e13f436784511fa6218280cd01906b91ec63b187650b691d9e3b387b10269406640090079f0604d27c2c7b916f720a43ff47bb8cca15ca097cbb3184604bc3dd8f8506b929de3b287610a92180c3af876315022a0c1a58345067a29dc2b986650cc23f04528866d16f632248114b7b8a921d943b086030356406459e4a778cae15ca535c86510fd1e6e3ba879a94571d7c3b18a810eca166c53f45498ebe1d8c540876514fe0d3c1a58549145616642d1816d13a128ae53b854914d615b43b185710ec217142e08b7b0d1e19a43af86b90b8616fc2ea87650ac6157451585b3203611cc1ed860b200e29c280dc4611fd3159c2b1838094ef15b43b185710ec217142e08a6b0a922dec34785c30ebe2a043b28a7f0ace15742aa834f068a06ec53b860b07c23fa42308a6d09d6168453e87a398ee316425f8c608a931d7c3b185c30b7e171454087611506406c2a486690cd61e8c53c9029204228ae5158c6ea0431d7c3b08a830ec62a042a4866b14f219a43d1901b0b8615b43b28a7f0ace168c2d089d1204229b2814c5c30ada1d943b187610ace16d42d99021826e3fa43054549a04204a42e185c50baa1d7c3b28a7f0ec22a0c3aa800f036e27ec0f982e903321f443e9876d0ee2211c44087230a9240a2810d01b14d617042e185c50ae215b42ea875f0ec62a043b28a7f0ec22a0c3aa85670aba0d441a280ff12a61414175872310f61db442390211ed61a3c8198fe90c1629c409b840b13a207dc2d1863aa03729ac2b8856d0ebe1d8c540876115062944348866d0f464082535c56d0baa1d7c3b18a810ec22a0c3aa806f203604a45358a51028e19b4172827b0bda08dc53887e10a021dbc43f872294d7406c81787a30b82170c2e2856d0ebe1d8c540876514fe1d845418567068a0cf412182d314d632243358a7920663fa4305813713a216d42d19030a0671d7c19e834505a629ac3b18a810eca29fc53685b30b4240c66088bf9055231da817c5710ada1d8c3b0824f0d21408e1698a6aa0371d7c3b18a810ec22a0c80d902314a219b42b685710d221ae42df9024a037170c2e285710ada1d943b187610ace15741a783450376182c1f0901b08de1a3a80dc5c5205e406a811c5c30b7e17142b8856d0ec61d84811868f205e28ac64150238b82)) (q (ReplayFast.packedGroup 6 0x40bc49147c38fa200843b087650b7a1d7c3b18acd15921f0c09b813d100b278c2d185b518e11f4601087610eca16f43af8763159a2b3c5648a590d2619b43e181a50b02404c6418c030ebe0d3c19e81e117c2073c51c47c38ec21d942de8187069e0d140dd8bb7201215d42bf8c71185216842d187c186b21eee7c281308d271d943b187610afa1a442b886008c0f1e7c43e879480431d8c3af8acd0ec22b3c010866d0c0e2962010c7610eca16f40db87630ebe2b34564834f069600840b689e30b4631c42be86010ae21a4c34840218ec21d942de81ab001e17543af8ac90eaa159c2aa834f067a16642ba8601202617042e187bb12ce008447a811f03f2104c31d884f0ee61e4402881e507fa28e401b8aba8f771d7c3b08acf0eaa15742aa8345067a046c28282eb0e46220c3b987a501d602d416b84f11512030456146938ec21d942de85d50ec61d7c5668acf15921d5413f81f70b461a4c01089670a0a0bac53d87230a96220431d86998ee2212a349c7630ebe2b343b28ac90b4607dc13f85d50eaa158c1a8834b11ea00ac209863b10921dbc43186cf092e127c55e8923010202ca303c7610eca16f40db800f0ebe1d8c5668acf0ace0d441a7834b068a19a43358257157a01bc040807f12ce248c08d850505d603b424f82810f3e1db43ca80ad0c0e278c000860b80be23d2303c76106961d9480285bd8c1615b4303454981ba061c2ec801100622ce21bcc867109a2012197c6990ade1a4a097c7650ec61d843af87550ac615745418a7f15021eec536840f0936168453c812f0f82247408e82810a9227ec0f985d90c7621243b7879710060cbc05687c306f10cbe197800f0ebe1f0448e87bb14da159c1a8834f000640ea197c75f0eca29fc3dd8a6d081e1d8c54085a10ec22a0c2a489fb0bb21d540f9863b10921dbc3cb88470eda1f44097832f18fa19b452882e90f822474140811d09360d2c1a281990252095c03780a88a931d7c0978a790eca29fc3b18a810f7629b42d0832f0ec22a0c2b38351069e0d2c1a2899b0cda29442a48a710bae31b42de8257038a020481645bd8eca1d8c09e81370b791f0e1aa806f08f515263af876315021f0448e8281023a1eec536849b0eca29fc4a987c3004a237c0fc8c550a911f0e4a9875f0ec62a043b08a83133619b452887c1123a0a043b28a7f0f7629b42d0849b081e0cbc2b3855d069e0d141f481c506aa04a409b837913a220240fb815d0eea1f0a4cdc75f0ec62a043e0891d050204bc3b28a7f0f7629b42d0849b081e0cbc3b08a830eaa159c2ae8c7d0d9e175c4338a710ee220144a9837913360d541f449538ebe1f0448e87bb14da000c80d88de8f8329e43af876514fe1d8c54087bb14da168424d832f0ec22a0c3aa834f068a30947e9901d00de01fc03e8a5112a60b9413d86cf0f8221840e2876d02523fe27e9ca790ebe1d8c5408761150619b4528807f203930960978a790ebe1d9453f876315020cbc3b08a830ac60d441a589fb0bb231f4336902f14a104be3b287630f7640fc097499b801e1d7c3b28a7f0ec62a043dd8a6d0b42126c207875505021b3c431876f0f8204743c689530042237c0fc80548f83003c3af876514fe1d8c54087bb14da168424d876115061d5453d899b0bae237c0128a70825f19a453c84410ebe1d9453f876315021eec53685a109360cbc3b08a830ace157463685d90bae27ec53887c107d2003c012802711be254c4cd827f04f627445288137025d1f063af876514fe1d84541832f0ec62a043dd8a6d0b4231b42eb8a710bb227ec3348a790936158c1a8834b08de1f040078025004e237c4a9902313351f063af876514fe1d8c54087bb14da16845bc876115060cbc63685d913f6158c2ae8351069e0d2c1a281c501fe254c7e981290ebe1d9453f876315021eec53685a109361d5414080770d9e294443381370ee227443e081f7000e057253cc75f0eca29fc3b18a810f7629b42d08761150629e43358c2520430dac7e6858318e130963b0875f15061d8c5408a790cd61d9453f87bb14da168419785670aba0d2c6128a7107d2003c823904318fa17644fd8025004e237c4a990212069411e2ae8567065e1d7c3b08a830eca29fc3dd8a6d184a29c41f4800f0ec62a042d0834f069631b42ec89fb004a009c46f8953206a09fc13d89d11fc62942821c7650ec640fe2bb85b2984b175c1ab8c248f770cbc3af876315021d9453f87611506159c2b187bb14e2175c81f8a790cd631f482283890aee410a822c58306d940fe3af876514fe1eec538840b0ec22a0c2eb8501065e1d8c54087550ace158c2ae8351068a3fa41aa83870b32409c46f81f90c76211c3b68817077a003c009895301fe02042378a510cda31f2813c56706a20d3c02f47bb8ac63fc43af876514fe1d8c540902713a2168c13f87bb0ec22a0c3aa85670ac60d441a58a790cd6125c27e86cf10c21db440f903f0bb227ec80d88df00022474059806f08a60d541c0503f8ec21d7c5418763150229e4335876514fe409c4e885a3065e31b463e85772089409e2b38563204e40f62cc8386a04f409c197903d18fa31b42d4903f208b0cbc3b1876120871a3c32b865918c641060368c12a07f158c7f8503d8ebe1d8c54087611506158c3358ff114f1409e2b38563204e0e024cdc7610ebe) (ReplayFast.packedGroup 6 0x13f403787630ebe1d542ae8555105620b441787770eda1dbc3d4879f103e21ec3cb8453089e1c8433784290dc6298c2758af30dd2130c25f84bb153e03a45ca8979019601ec4e2892b02120c9c05442e18ec61d7c27e8755068a0c9417582e105d225e454f8a1d1faa02d406780cb15e6271428f84050a9a20ac3bb87a9021110163af87630eca2bd42b38555080a1e8e1fd8adc86ff11042bf836b06aa13f403787550ace158c335849708a6207c410876d0ede218443f8723065a40f436743578882266c52c869303a21d7c2b38563069e0d2c40285810aea0dfc3d1866b185231c41ab85a302ca27823d1c5670ac60dfc3b1875f0f462acc2ce8c22900b1a4c0e88c470cd620143d18c2094b31a4c0e884410eca1d8c3af85670ac62bd4335899b18520d5c1c08aae933715fc1b647a38ec61d7c2b3856306aa0d5c1bf8ab28c0f02b430380ec8d2708d40e887650ec61d843af85670ac615742aa834f06960e0451c8c2114a22abc559899b0afa1a4c30085c10b86093c2b8816d1ede278427585a30f462ab24cdc5630ace0e044cd4a5196360dd461d499b933630fa51cc5630ace0e04821499b8eca1d843af8ab50bae2aba46fc7650ec21d7c46f899b15ed287e3b187610cb2091c3484a0b9f0a0d6a48ecc1318fe0d2c19e891c93f7169c4f549e38b0a05124e8c5a313c1248e3b1876100fa01ec19749218ace158c1c487650ec61d7c494892b124624824d8c005163d266e2ed8a1e92cf1d943b0834f068a16f42be90090375237e3b2875f11bd248e2d08c3a91eb1d943b185bb0ebe2bd449489eb155e169c0038b1e91bf175c2ee8a1a900b1d943b185670ac61f861c085b2846b11bc82241d183a20d3c1a5816304691f7e1a7834b02c51f46049812e846b1d8c11a87650b7616d42bc8fe88f871e4c1ac47b186ba1e4e7c281328f17074401087650ebe2b243b08acf068a0d3c0e28a0b0bb2152447a8b391642010c5b2460b8eea1e4a11ac7630ebe2b343b28ac9046a278c2d181d117662f5c0a98b1e84bb000458f42359e920746010875f0ec62b343b08acf0eca2b2411a89e30b46074450581430bb215ec63641d18c1608d43b18765027a16d430581d1049e3dac3b1875f159a1d94564823513c6168c3e88c1083a3182c09e825d03461d8c3af8acd0eca2b2411a89e30b4600843b08acf0f1619ac55e87b117f231b4388871b18ee074451c81f70b8e237c2b941f7869e0cf40f041d18ec61d7c5668765159208d44f185a303a2171c63781d316c107460e387630ebe2b343b28ac9046a278c2d18aff0c1607dc13f825d001e1d84567834b068a15cc315866318de09540e8806f01023e7c4b347b18ec6182c09e8765046a16d23c5c60b027a1d8c3af8acd0eca2b2411a88048c171d8c3af8acd0eca2b2411a89e30b461d845678a59028a19b42c2857b18e108d612e875f0ec62b343b08acf0ace0d441a782350cda296409b805f005908d63af856706a20d3c11a860a846f046c7e3423584ba010411a8137005908d63b2875f1592104c0fc811f04ba003c0948763159a1d8456787550ac60d441a58a5905ca09ec11a8923016601bc11b87df0fc21db43b7878b0fd61e8402883330f6240ac4b347b18ec61d843af835101de01f47ff832f1362040c5ce42358ec61d7c566827b0ec22b3c1728765159207e408f804104ba04a43aa855d06a20d1424f87c300de01dc4b380fb005a068c4cd876d0fbe21ec11a89d106661fb43b788630f6127463af8761159e1d544e889b1019603345448ac3053e13e438f49d18ebe0c2c8078a3893371d8c3af8acd04f61d5443087b18f621b3a3e1c7630ebe2b3424f827b0ec22b3c172811f025208dc3ef876d206509763b1875f159a1d94564834f069609742cc85a302d6278a3d8c599069e0d2c0b545498ace0d441a7806084bb00843b1875f159a1d845678765159215741a8834504ba29644cd87b1026e152450589670bb203fc63e80810cd62af23d8c7c30af61ec24cdc7c30ebe097452c857b0ec61d942ae8351068a093c07f89670b6a15263af825d14b200843b08acf0eca2b242b38351069e04dc50580610a9223d248ec95317b509763b1875f159a09ec3b08acf05ca089c3e1857b0eca2b242b38351069e0d2c19e891d1ed61a44329806104e223d4097811f03f2104c3528c1917ca164c12e8f9a923b1d7c3b08acf0ec62b34336891c92a709c412f812e923b2cf43af856706a20d3c0308b2511ea20260218b6a8f8700843b1875f159a1d845678765159231b42ec8a0b0f86161409e8c710cda29623e1c34500420d3c3af876515921d845678c6d0bb2282c0e087c318e21c4463b880911bf1984331887d98c201b460848098b9e1d843af870505960b3c608806917311f0e3b087631ed630443e18691049e1f460328b788f873dac608865700da3182010c7630ebe2b343b28ac90ec20d3c1a2833d0b7a00843e887c30afa180480485c103762eec2da8f6b13c60b4c2d1903115111f0e3e8822700421d843b285bd030e1d7c3b18acd159e2b242b38563069e0d143e1866b101206ec80485750afe21f42d0837f154921f65d99019184520263af8763159a1d84567866b157a00843e887650ec216f409e860120521d8c3af8acd159204dc4f185a30ace158c1a8834f0696018458f88f50002))) (q (q (ReplayFast.packedGroup 6 0x158c1a8834f069615fc010838706d20f6c030807b15ea2acc480833102d627b2198c5a513610cb62df862880f700841a7834b02d6159c2b18387098d00862bf87650ec616cc2bf80230eca1d8c3b0875f0ace158c2ae855500422ba47f8846303a2180480985c10b860fe42758add15e60e3461740218b32008c3b2875f0eaa159c2b18351069e0cc41ab802107b63fc40308ae715c223ec08f841303f218ec423884910961db43b7877110f61e5c43187ef076e2974196840b00f60a0413a8927012e04ba03dc06f0ebe1d54054807a88171d7c3aa849f0d8e01ee493807b0122025c4b589b7025e0bac1848332865b1d7c3aa83b714ba13e4391832d05d61b3c4b5849f081513e63af87550a8e1414367896b0502102e03d8926876f19b413d84050a8e1b3a1abc5990afe0d5406587650ec61d842b3855d0aaa0d441a783a70b7a3ff430090132012118c2e085c307f216d4275840b076e1db4423835700c22eec27c85018cda311a27cc7650ebe1d5446b8a7d14c10d5e3b08765074e0d5c2de437f85d603b2198c02301960dfc2cc857f06aa1d943b187610ace158c2ae855506a20d3c27c8ff108c607442de86012026402428085c10b860fe42da84eb08160edc3b6882d108e0cc40308357836e1f7a198c4910eca1d7c3aa83570a42153408f83310c7623fa1abcad511f2047c1ab43b7881614043af8755102e21ec2028545077a0edc007838d1776296a205c7650ebe102c2008ada8a8b1d943af8af114be102c5dd800f077913e623e806f0eca1d843af87550ace15742aa8351069e2b9c4cd83c707b6018447d811f082607e431d884710961db43b8879f10620d5c571843b09d613b42e08705016a033c4b5850505d603a21bfc5990afe1d943b187610ebe1d542b1834b0ae216d430086031eea3fc480d8ae711f6047c20981f90c76211c424884b0eda1dbc3b8887b10c620c427c8ae106ae0dfc57186e30cc61c047e08a9314ba0b74336871c89f31d7c3aa85630aaa0d2c27c848d0d36197c3598fc1025e297413a866d0d9113e63af8755069610dc3328ae31f8213e452e84058cda40da1bfc75f0eaa15742aa834b09220d5c57184eb0cca3f0452e866d04f61b3a1abc4f92005032e01187650ec61d843af87550ace158c2ae855506a20d3c349857d019611bc1e383db06d62b9c574868f00c20e1c32986550cae23ec2cc848d09d6047c20981f90c762b84571884b09f21dc4418900281971d8c3af85670ac60e0451c82e901962aca174ca511841032e51c857d00460d3c1a5816b0ebe158c2b383811556119451c8a1f080a21f2011c0230cd6032c22085670ac60d3c1a5838106ae0ba41bf8c710a3705ac202437f8eca1d8c3b0857d0d1e15c430143578ace0d3c06585630702008c1ab834b0bfa0dfc0b584c7987610163b2875f080a16844fd44058eca1d7c4e88aae86ff1d943b185b2860b0d3c1a58fe284bb168c12e42e98eca1d8c085c5750b65008e065835709fa11043b287630ebe2bd4174837f1256126404284050216003c1e78027004603bc50e890103e61d8c3af87550ace15541a88fff07f6271456e8529006a153402884bb1061042e20287630ebe1d542b3855d06a20d3c1a283e101fa170c05a84c700ba0e9456e8901019a033c4e28a9f0a5200d4182854d02160b8441544c78ebe1d8c3b28af50eaa159c2aa839515e6152448081f907fe183431b884b0ee220c42a6851b0a3e2bb404d89c4880b1d7c3b1876515ea159c1a8834f0826101448083cf00b9113e3cb8865105d10ae220808486ff0ba43b1875f01960d5c27e806f06fe25e4175844f085512ee3b8878e889f1d8c3af89790eca2bd43aa85670ac602344e283811566025424a840f15da1494800800f0976159c2ae83e10ec61d7c080844f01aa0e5456e44bb8ace15741f0838b0ec61d7c04689c5089e2b741ca8af30176147c5c580e908861e9c2638775104d113e3b1875f0ace0d441a78061120200d45ac442b8ec61d7c1bf897905d60ba427e844100de1d843aa855d0aaa0d1419e872311061dcc3d280e9016a311c2be8a1f0d1e195432b82d509de2a7c0608af286ff1d8c3af892300f6298c3378c4685d31d8c3af811b023a25e4495892300f62c043378a6281970d5c3b1875f0ace0d441a783db06fe032c08f80611201032e3b1875f06fe11042bf836b06ae0f6c06585430a96123c24c8aed125610ac05a875f0ec61d9457a87550ace158c1a8834f012e02440308387025e2714480859906120ba2215c75f06fe1d8c065848f15da1264495854b0a861d9457a84410afe0dac1ab83db078e13f43aa85670ac615742aa8351069e0d1407e897905d610ac27886e30e4221ec3b6884700c20e1c480859914f910ae3b1875f15e61d7c3b1876515ea1d542b3856306a20d3c04b809100c20e1c09789c51202166418480bb05d307e431d8109108a0b8644487a881970dfc1ab83c706aa13f43aa82e101960ba4202854c85d30d5c1aa83c706fe0b8422083db0aba0d441a28545085603f4174442b8ec61d7c2b3855508562bcc22789c50a521e8a227c0cd011a0212215c7630ebe159c2aa851d0f450ba627e806f0ec61d7c3aa855d0aaa0ba457984ed09e210a4371844f0e420c96535882085d3110403787630ebe1d54215851f15da271404880848197) (ReplayFast.packedGroup 6 0x159c1a78351009e018447f804910122c92025c75f0eca159c1a78351009e018447f80490aba0d14022897701fe1a4c5928809167901261a2804f0aba0d443af8765008a25dc07f876115ee1d8c57a866b0cda0c12010c5d50041011e2be83e8808b1d843af876515ee0bac282876315ea1d541a58345008a1db443d804700921754202872314c219a40108256809308dc022876d0f3e013c3b2875f0ace15741f4804900960244573835f155d01263af8765009e0d141a78047038a286c2b383510022012211bc047009e1d943af834f068a074411b81c51436237c00b8b38846f074402380450eda21ec3cf87610ebe1d9457b85050236013c3b18af50eaa159c1a8834f06960d142ea8967080a298412b806f06fe004c024410d8b0e0daa023c0450eda1e7c3b0875f0eca2bdc282811b009e1d8c57a856706a20d3c03088ff00962b9c11b86690cda298412e837f0022286c09b8047155e23d403f810c808f1d7c3b280450eda012c0238ae684bb1d943af804b15ce159c1a78351009e018447f88170f3e1d8457b85050ac615741a5806f04ba02cc23d892906aa0d7c0e88013081a09d41de42378eca1d7c022876d00962b9c43d879f0ec22bdc17585050eaa1c7c39185d5046e011c12e427591be2c1c09b800113d509763af876506a20d2c2b1806f016624a403b8a610ace0d3c027806111fe2abc47a8091026e004450d42378dc61d7c3b28567069e0d44027806111fe1d8457b82eb0a0a046c2ae855506fe03a400980b50f160fa41af8aaf021a11bc23184ef18ce130c578410d8ebe1d942b3834f06a2013c03088ff0ac60d2c0598b0d000624a2025c75f0eca159c1a78351009e018447f887b103e1e7c3b08af705d6141408d876315ea1d542ae866b092e1c8c2ea804b06fe114c009835507d21e2a025c7650ebe158c1a8834b00de01e402540918ebe1d942b3834f06a2013c03088ff0ec22bdc17585050236158c1a580ed160e01bc001804b816624a2023c75f0eca159c1a78351009e018447f80450eda205c3cf876115ee0bac282811b0aba15547f4835506be0744009840d01d62cc41dc80b50f920e2c5a084f105d101163b0875f0eca2bdc175811b009e1d8c57a87550ace158c2ae8351069e1e54430804514c2011c494849f050202ac054806f00f2018457388ff0002000c4f58aaf012204a409b8a1b002204341c4804b08f504360f8835506be07442068fce81231d541a7834b068a095c0b6804b8cd216643674047809e1d7c3b2856706a20d3c023804980c223fa023c75f0ec61d9457a809515d6124441687ab0ec22bdc282811b009e1d54024832704ea04bc04789c30a4a1534086804b008e2c1a024c8610ebe1d943b18af5012a2bac2488755203a097436586a70fa101163f587ab0f2a1d843af876515ee0bac08d804f0ec62bd43aa856706a20d3c13d8521125208dc2a1849115d6024404b89c3025e0c24199805d11fe01243b2875f065201140868091138501263af87650ec62bd411b849115d6150c3ca8521125209ec3f587ab0ec22bdc175811b009e1d540488097138604bc1848333021a012458342378ebe1d943b18af50f2a1484494856306a20d2c11b806f016508de3af87630eca2bd413d876115ee19b43aa88610d9e1e5429089290ac60d441a580b3046e16643af87630eca2bd411380dd009e159c1a8834f0696018447f80130f16146c2b3856307120d7c04542378b321d7c3b1876515ea09ec3b08af70cda0bac282804f069e0d2c11b8129160e05b40ac89ea8a4309ec08d849f00ee02a2280c11d0a0a01dc1bf44f9823a181a263c7610ebe1d9457b850509fa25dc0408ae6881721943cb43b78fda0cca027d027009d01ee3b2875f0ace3f84317404f809e0d3c1a5807b02d60e363b28763069e0d2c2d9857b02c501ee3b2804f0ac6159c1c08555069e0d2c19e807b07f63f841e481df005a068c0b1407b8ebe1d9447f8adb00f6292c01b8b5880f71d943af834f067a077c80581e6809f1d7c3b288ff009e24a408e800f13d600040fa838d0ede1e3403d8054871b00043af87630eca2bd4140849f023a28aa1abc11d015a0154198c79710ca1e32182cae701022982174c4c515e101ee3af87650ace0d3c1a8805f11fe158c2aa84070822103456d8aaf03a20fec1e48380809f003c3b0875f0eca2bdc3b18af50eaa159c1a8834f203a0234049809500f601bc4e1812f0d7a2bac02f8977023209d418484910a4a1a9c47f850505d63eb4800804f165109763b0875f0eca2bdc3b18af50cd619b4573807f14c1042e0e98bde819722243f1407b8ec21d7c3b28af70ec62bd480e807d12462b9c335875f0ec61d9457a8093012a04bc35e8aeb0d4e321a011c8350f3100863b287630ace158c01083810216158c2b380210702032c01187650ec61d7c1a8834f05d22abc5598aab066231c43368a5500fe248403d89e104ba017c475407b80420ba42b1856707021d7c3b18ab301960cc4638866d14aa1d943b0834f069605b4182858100f6180a198c0210ac61d7c2b3838105d21d8c559834f0696146a03dc75f0046158c2b3802107022aac3b18ab30196170c03d850114a901ee094875f0eca2abc03787610ace1574040813712c216f4500811b0a0a0bac1f081f3001e06647d0837e80431d943b1875f0ace)) (q (ReplayFast.packedGroup 6 0xdb2432c18f0762179242ec663059a088a42bc6551f25214e07780d8909b0ec41c748438cc6089241ec663044520d62c68e30905f089c111482981de022a403c699105d1a1e20886868a9304742a4478d89321e3238ec7590e391fd63b18fca8d9b1d6c36640eb823603aa074c11b01d11cfe3ab873e8e831d5c3a046cb8eb61b2a02ac11f00a9014608f80508c771d7431d40ad823a02b2054c11d0151029e08e80a68e3f1d6438f47218eb21c8231bc75d0c6d1e9e3fa87a68fcf20d440347af906a1eba3eec7e70fb91e0e3f387828f0320a43c0477b90521dea40cc84d10311f4e42687d28b2f21942cb482190ca2082401c8651005209644488249073210c42b483790ba20f23bfc85d0efd1de64388778906321bc42945979072165a2a6c8370a9920be418854c905b20bc2a647f1905a1532199c7f106651fbe3f78332821304640844053823e014a43ec5cd10f91dce29787728eef1d7c3bb476f8ec21dba3c5c1270f151d5617787548923047c24846b389f61aca490c75d207124062548ff091ff0a2c80248fb85163f0247cc6191ead016e093805a80b3049c02c405f824e017a07dc12301f50176093805c81f3048c07c40fd824603f2327c7650c9d19363b2864c8c971d9432548f58eba3d2a059c125016523b632b8f6e91d7170c7ba47378ec21cda370c7630dc11d4e3af87528dbf1d8c36f46dd8ec61b7236dc7630db5045609081148ea31d7c3a8474f8ebe1d3a3a6c75f0e991cd63b087348e671d8439947318ec21cc2397c7610e5d0e1609383848fe70bec7ea47ed8b4a2fba0adc15b06661fb43dfc8650f7d1fa631983eb0c591f96199854d1fba1fca157c333055e1f943f448178fd20cca3f5c3330fea1fca0f4c1d703a6381a0f1c1e3067207a22d2c7eb172e1692353c5750aee205c61f412f825e186435347d18fa22f7a473c8450faf22243eb47eb8b4a1a7c3f545a58b4a310c46fc591189d235e04f86b88f571a7c3d546a18b1630ea097c12f0ec61d7c35048139f5e204a45ac5c50356060a2a2c7610ebe151234fc7630ebe1a7a459c71118e11f4660a825f190916963e88b970b4921f63b0875f09d2196c38145a58fd61f442d2887b85921ffe32f826d04491f8e221835a8fa32f342ca8c4e8b4b1f443af87630b4a19942d387e28f1320a43c447e38b4a19942e585730fc615e42bd87650ec6159c2b1834f0696058c1c085ba8fc71dd45f2858f18e91dd62ca8bcc8d5320a43ff835c8b4b1d8c3af85a50d3f197c2d3c26d0d71169662785950fc504be3b1875f0b4a3db409745a58d3e1aa453a45a38eca1dd42d285a70b462a9a2d2c7650ec62b5c2d28aa890eb13941d248638ec21d7c271870290c3210c43a46a18d422b4a425c037007222d23bac7650ec61dd2424c4e90e0520ae4f485a113b1042e08581cd03ae3002085c10b177d209e0c58176903f1c441c648178e22311a404c17b0c05201626283928fd730340368c368fc72f4c0358b828fa32e4c60646a194e61a8456847c980da30523ddc6190eca1d7c5468617151d1eae60e806d18d51ea6602834f067a0d2c1a28fb912a62f9a3bac9e513ce16844ea46a78ec61d7c3ba86a70d421a7c51346a78ebe1d8c3ba812f0d4e290a3d2c6eb0dd20e323d1c9f70c2a27ca30fcf8d02ed186630f861900411e7e46888ed007222ca3ccc035006e263a3cbc24301151e565608abf0bb2281a3c8c1d10eca1d8455b86151406176455c478f931a239a3c6c11b00f209f40564687800607c400883568cfb19f434385728f17080c02e47778a621d4a3baca29149a29021c2c4270416017a1c1c3830ac20e123b9c4151fc91dc620e85090ad518e63ae86388edf1a2c28887328edb1d8414786810db903fe09180fe8eab05ec7f947238cbe10fa38ec2eb0e411c062bf83688d9f153c2a983e48d93128c29a84170ad51b1e2df86308d67046c16f80c101d11a4e2ff899a81db047c009850301d919ae08d82e7002203b2303c22d046635a22a5c65708ca10f22a4c281093e113e2a6844f0151151632d87048a431eec1ad44c7879200aa1c6c0210ec21d7c3b18af9098e2ad42d08c3b098e1d943b1838d0b75131e3b287610ebe159c2aa90271206131c1fd8fe1204e1d943b185670ac60d3c1a5833d070e0e042bc85b502c6077c5ac85211636010c59b452183460f2401644c78ebe1d8481389030eca0d3c19e8adf098e14840f3900b201d14863b0875f15be1d94527862f006e2da228dc8350f21131e3b0875f00420d3c19e860d0c32079c527449183f2104c02840ab823a02aa229c653080b15dc2b943b98ba215ca1bfc5670aaa0fea1a8c18b17650c162c28f6085d3220c13ac8350f4909763298572846f19642b9404b809625d44af80c71275012e02589a701762a6a023c583008d0246048823705560ab45f4423798120a9c60e4091970a2e841548b8880c315f4301404f9f3218ea025c0c101722702024c2ad02ed01163b2875f0c510086024804f0042018459e40218096013c3af8765008a25dc1a2855d06a203fc3b08af70ec6159c048832f08de00841f440918eca1d7c1a2804f0aba0d44022897701fe020457384c70ec62bd449189290502127c025804900de1d8457b87550ace158c01083e906aa160c229836b103e0e1c3b6859910c21b3a030c75f0eca) (q (ReplayFast.packedGroup 6 0xba459caa113fd1eae0bd81bc808b15b4022875f0eca169434f40458f5601142d28c008f5705bc022856d0eca1d7c621869fa01e18aa1a8c7e106a231b2022ca2d0b1601122b1c18307460a6425b86ee808b1eac45989a70d3e15dc2bd80450e222edc0c585a5180501162ae869f0aee158c022857908e21d943b0838d0b26183c5728c4708862f12424c38d0eca1d845908a3c8d3f1eac4d38b950cd2212439d8c7500da1a7c6084b959166269c63885851766062c2d28bf8916722cc516c0450b262f4a459c8b30b2628b2578c8370bc528b62b7806d0b4e2f02459c7ab134e011437188b3164a2c1c39d860d0eca1d842b1855d145a321c3888af10af230ac23884430c1e2b92592c0210bae0e32459c5910c1a31a44598c87145b15dc59248b38e22179441f8b7b15e215e47bc8c2a909300841c6863511651eae3d58a2d109216446464a2d8f5601145168b938b2231a2516c59100d62e7a3d5c0450f5615bc2b685a70b4a15124d3c7e1008a318c82087e10ade169c431c59118fd169e3b1875f0b4d21262b7856d0ec21d7c42447898f121ee240fc4e50745079637289a681233024580881f180501162b68863069e0d1419e8b95008a21d42d282d7172602440f28b9b0f771eec5164b93972a16945c94b9787920e825cac7650ace16948078fe0972715b4431833d068a21d416b90150ade088c3f085670ac615741a7809f0742017c21d83630d1a0fa423d808104862a8e0de802895431d943b08aa10bb22a8a5b8c06716e12da60d181428217042c5b44b8b8fc20d3c1a58345067a32045dc818b18112e165c2879c97131cec6414b8585c204225c1c2a902f12dae7a6838e95db06ac1f047e18b4a2bb41a7833d03c22dac3f0837e96f3194c5b24b6b8eca1d7c1964b658afa15ca5b0c2cf11692d662df857294ab29541c74b019602300243ec5c5167115161a2833d0a8a21f416847e18fc230ec2c78bcc96530f3c0dd48638cc2218a592cb25165231d25a5c59317c12d0643087ca967b0a643824a3f8b8a06ac0c04a3b947e183c51d4b398b0215ca495c92b02ed2cde53b87f096633da43e64b298b2231ba592c58d0b163212578c58b15e12c8630a8a488c3b18743098020963f01b460b4b1b8b22321a586c2cf030928c61ca84ea945b28b43b2875f146228d2583cc690e7631aa580cc090e76301257bc2c9030928c630a8a3095db2bdc5768c4295ff0fc45ac4af983a6073c5a54af78b262f323d1c7650ebe1e8a57ac38706d127e62e088568f4728443d189f8942318643b2875f141a185c50848eb8b860f3c1d047e191d61d943b185670ac615d43f04af38d42310a475c57f11d52bc62c88c7495db1d943af85bf0c552bae2e183a095d3189c3a94ae785121b7a07cc0f901fa0bdc0444ae38a0e13c256ecadd03092b863318ad695bf0bec0e04add863a04521b8c66106e12b6e2d8869495af090c1114ad38af615ca568c4e714e92b3e0328d5a959b08040e048078756201a564c2f503f60d4a561cd6f157f01947524a298e1a1c142858a28957b063c0ba4abb8caa1a2c3854ab7888619da55ac06d1567019c6b44aaf88863582556c317044927ae331823d13d52aae0368d26955301b47534aa780ce342a552c28b02d52a7e12282209527019c6ad478b88421e2a547c18f00392a360c789b094ab295440a415b8b22056a544c4411ea52a0e385870506361dda540c70d0e060bcc39b4a2985f21cda50ec2890db91da63b487b482b716540ad48f580ca35520adc15b1ba5201e1c887e9896e10f4207c44106b90dc6273843c85bb117c21e415b831628a41d585950b1a293c5e58bc70b8e1fa450e87b50ff604d4098835d092a056c3e687c51ec620ec1c783910bc6100c28e84f7100e23d20adc49504ee0eac0c5817702ea0b74181840f03da202c0ad838f07220dc428e84f70fc928a62ca8a29143619845278e210b8e287a514ca2914f929fe330843c94fb165471744d9899a13642b54a7b8b2a163471f4a7988c210ea53ac661087d29ce216835c94db1e0400f4a6b859a214a531c06b1b19298606a812301e615aa52fc655080929760358a5b80da367a52cc359003a1e0c400440f86063dcc3fb883b026a04c41ac85e305ba09dc0f6840f1f3528a62ca8a2894ab1dac0ba470985021f92383c7090ae21c1a528c153026128a65148a4e91cf239c0ec4a4f8b2238d2514c595143628a46e947af8f5e0cca526c663143d28a6514818b0b8e38841d587e90f6a04d403582271b2221745134a298b8e28a2525c5791f9a0da4250850f0ad5290e0368cd494833dec0ba4a3980da384a514ca29143d28ae11681349453198c513c06d1c29287e2bc8572943b0eac1ac87e90ff5286e2ca883492bf062c4af4a0387560d742168390940307340ba49fb80ce35424fbc06b1b5527ce361867493db01b474e49eb856a088a4f2c2bb13c927a62c3814693cf108402f49e5858e0d4a4f0c24d028d274614c8176938b19bc2f249c387b20db24dbc3b11363010c00e49798316259a4bbc24710b925d60338d5292d701b46ee496782b204c24b0c06b1b69257e0bb882f826a0a6441749538f021f323f4cf51101e20dc0ba838f0bc6071c3f4493b82ea24ae7bd813092531fec493c8370bc9248e17781c0911301ac6c848718e1e18cc2ef486f8b0e) (ReplayFast.packedGroup 6 0x1d8e17e85ff0e691d8652f87368ebf03d404146c9831e2a3c4a981748d4f138c53f46a187b60da234fc1810622060a30ec63d0c2e186618f86288c2f18f431645a58a12143c21e456b805e00ac101805e8acf18f430245558b920f341d045458b823ef2010c021159113660108a4a871b00845304353804213621a7c02113c90d2e0108770868b0084364433d80423fb216dc0211fdd0b66010856a833f00841a9407b85b20cd416d4045833e0602010c77500f600842e685a5008a1514627404580f600842e680451f61008601085710b4a1d943af869f00420d2c19e86590f92008419e865311bd0cf62aa838d18a61f842d28021068a0cf430b834f05a6197c2b3871110c5159e19e85a5068a0d3c01082d30cbe314c2aa838d1636185a1a7cc530aaa0e3430b85a500420d3c2b38c890cbe2c6a2b3cc530aaa0e3430b834f0fc21694010871117fa0aa42b346178fc21d8c63c434f8aaa16943af834f067a185c60181e117c2073c51a46178aaa0e341a58c530fc20084388806d0acf304c32f88de8aab1f842aa80210c2e197c30e8c128aab0d2c01086170cbe194c62985550e222c7a2aac5a50d420cf42b38555069e07841ff86188d43008430b865f182a1876036834a8c2f310c629873b189d0d2e0108c530fc21e4430e86570cba185c1a58c790e7631fa30bcb89190d0d2e3c885a50042187432e8b0118a6199430b82a90e220d2a30bc6a718290d2e1a2833d0b4a008430e866505a619743c887650ec20d3c1a58a9d03c209c45198a690c2e1f4230ec79118a61f842d28021068a0cf45fa8c6318ca1874329865f18ce0b4c60782a90d411e460108c530fc20e343c886530cba319c3888c628f231e445c98c648f2300843f08665123a008432b838d18a61c4481247638e22320a2b1c5e10bbe061c1d385628d4f1cec60c461d960e31922d3c13b137d0e5e05d895c804301ec02283b9004107462e485728043008451e41738ed204d2010c02100f601142b985c9188504be1ae809196f62162010c0450ae6314c04887a5025e1c4437280210bb201ec0e883970c1a1f841a78345067a07843d187bb037a0b4c7b58b4a825f0e3430687650ec20d3c19e861d03c2183c52440918c1a01ec02287650ec20d3c19e812f0ae6169c0f080911ed605cc30c839b148a185c577461991f221220b9cc530e222d2a048c60d069e0cf40f080450ae602443f08345037a05cc3d1818b0b262e922d3c60d00f61d7c1a7833d03a20e5c1cc8ad50c3207845234091808a01ec09785730c1a1f843af834f068a169c0488b011ed600841c681d1037a17643c845a78b4e04be1a7834b068a0cf409785931f7104be629812f068a0cf416986a105523032350c711071a1d943b0860f153904be1a2833d05a6314c02287630ebe1a8435b8b1b0d4e04bc60c82a90f2601b458388ed00ca2df23c9c07b008a1d7c0e88a9b073215ca097c75f0ec61adc306807b008a0d3c1a5833d0e76074413881e1025e0e5c2b946a78c1a1a9a3c8c399142d1a8635088de8d4f2c043d446a18ec61d7c46b417380f60e5c1cd81728cdb1e4c1ad46158cca10fa2eec52b061a3fea2ebc6611f8516a632d8fc28b4725944d780b9150d168627380d48abb24b44c480c1130d0dfe01a803314a90d862e782cf0305074659281d082e71d943b08173140e28542eb8a1282e7061c3b287611e9e05ca085c665044501ee3f68c2f02de1d943af85670aaa0d3c19e81df07f601ec0858c4315fe28ea085c16f15f2042a1a8c5cf161904ee54c80b912e501162b687650ebe04ec314804506fd05ce3b287610f2905b641d880a827704ec0b985a915e504ee2d28045027631740b6857b145905b6022813b17e61f84022813b18b62ebc0c58c5d02e6053c09887b51ea218740ba413b82e604ec2bd87de827705cc1a7834b027616140b6413b82e601143f085670aba0d442c38fbb02760d846378c6d18e2308c1d581d10c1e168a1b0c17306a204ec2b380450aba3eec09c85870fc20d842c58c79184e0eac2d185dd0b4222ca2eec7630ec22b2c2ec8a088b471d943b18761158e2b143368a5686c3162c64143519e9205ca0fbcfdb105905ce51e89ff008a310c2b7856d0ec21d7c0fb87030e0a12dc14c83510c322eac3f6818b02e61f347b18c2f0722186c592435193fe0d141a787e10b4a06f402285670aaa0fe451e8c430eca1d842ae8361141e2b6431a85db15720f7c2bc835086c327fc1a2834f0fc216940de80450ace15541fc8a3d1886157430a85dd0f220f7c1b085790b460d461a88bf88c2b27fc1a2834f0fc216940de80450ace15541fc8a3d18861d942ae8a0d0c6a175c3c883df0af230ea0fbc9ff068a0d3c3f085a5037a01142b3855507f228f46218615175e2fcc0c581f70f4518564ff8345069e1f842d281bd147a310c3b287611422314c3f68bab03161a841c6861514311a8662186a70d4128464ff8345069e1f842d281bd008a159c2aa83f9147a310c2ae8aa1142223e45c585dd0e221e441ef836106c6168c8104aa193fe0d141a787e10b4a06f402285670aaa0fe451e87650ec22a845c58c09141e28342eb8a54954301142b3855507f228f44ff8c43068a0d3c3f085a5037a2eac3b086a10fda1a9c0c58a0e947b1f8461f4a2d8b1631624ffcc430b1615ec61d49a781de))))) (q (q (q (ReplayFast.packedGroup 6 0x304374893883ef1b8c2ab833b0e9e1a6c3a8812702461c5c14e81f7065602ec4508413080e2564310895483ef0ca424f82810abe0d0c3718735072e1d6425e84b9024e045c0918569069a07dc419859910d2194436587150fca149405d88a103f22562292c127024222bc0fc89a0853b157c1a186e30e6a0e5c194855706761d44306874f0d36149414e47178242048c4d180bb12b50e5e0908123072d14960938123065602ec18588a11296104c31189588657049c09088af0826101c4d0862113390ca60908123024a241c05d890e853b0ca4193832b097a12e40908117024615a41a6849f03ee20cc2cc8869109e194436587110c6e268405d895881971b8c2ab833b134a1d44306874f0d36157c1a18735024e048408b8569069a049406586510e2e0a744cf88e11532247c54b8a950eb20bac140849f03f2104c292860b0f361fac08187138922037c054429d824e048408b829d054a244c05c89bd137e22dc38989ba8e2f049c08b8123024a255c4b98971115224244b7829d054a1c4e3ac8281093e07e420987eb0a4b21ac42886cb0e2218da065c6e30aae0cec4d2874f0d361d442af83430e6a04840918599184e0aac14e82a50e26032c130c971017226f2065c9130d36049c08b81230eb60a0424f86cd10be219c43580cb0d321fac38b81f717f602e42948525115225a44b6826103de189c35a894897f718340938121116e0cc40f789bb0c46263a38bc60d024e048438b80b9116e0cc420389bb0c4226ca38bc60d024e048c4548331080e25bc31089688e270ab42af83430dc61cd40908123185225cc389871718f62fec2e58452985302e428289be922704840918125122602e448441f78eb60a0424f81f70d99309e30681270242045c0918125133e238454c8957123e2a5c3ac85050502127c366886710d21a641988a950c422a2c2948407106530962b4834d0b5a19424d2c1210246012c2af83430dc61cd461189a50242267c09180b712ad308e09081230dd61b9c2d349a58242048c3728397872e2692551c34d0686048c0938aa2984307ec0e24c1d8a1a03ea3d2c50d0f4930661598222982f0ac41114c15831204c2609c5930b1e3c0a08dc11b023e0062059c28d00fe12b405940cd819a304628680fc981f1d3c3c98752981b17441d04c09804e2842602c28f0d0a1b82601c4ad08e130061e383a297fb0bf45fcc1fb03752fd632d85c10e192fce1d1841507492fbe1e0881e97d3170432a87250e152f9e28483e497cb10643274849836e160457f83db0c0a21243044be38cae2ce25f0c58708c60db2476c2c90486087411185710ade2bdc0c1814503f60c5c0d088ec97bf11040454bdb859224425ebc53f0e9d2f4e12286590d2d2f3643a84e5178b15c421f4bc184460a0c1124bbf87920e7a5dcc29903052ede2e2858114292ece2e68a80923b0c3c0a3891d13c51f8620a86610b4a198453a87e108792ebe22a8fcc975711642408438974b17241d24ba1858209ac1124b9f8eca14bc1d14b9d97c6163c6394b9b8ad2157c1ef8b949733064c0984b95824e048c0154b938e8a18a25c5c24513c52e2624680a0970b15a42af8a1f0ae615d41f44b6596ca30ca5bec711089a08cc33b4b6589ca2e3a5a5c1530f812cde3688690964b19742b94b21970a03a258fc40b076d2c6e175871e961b061c09a4b078cb20882582c001160901de03c80770cd92c061ba8b1895ff06dc0a34af984863fda579c0d30a1a03fa33dc5b50b6e12bc147867b0dba197c12a41c384420bb411241bf837e0d040e14a59875a2962198c1f9082618e2029c281093e02ac198805295df0a140fe816a95d71994575822515d30c4c08a848715d12bae3328319013a0454574c533087d2b9628684ee835f06d40d7819e95b306b40d9819e95ab0c6c29b86b50ea51dbe17c876e95971c9438246938d260cba564c41b158f14bc1ff4ac5879e06dc0164ab98b0e0512550c1a303052a762858734950f068c5434a9b8af616a2543c18103061a7c5094a7f834606941f44a698a621bfc3a74a618ba2297e18f83150309295e2e88317061e0612525c5870ba228340a3814303060bb450b4a4985e6060a523c53b06361d3a522c5d1147b0e842c3886f07460da4254852f0a0e105c16c434b8a5a0d2a51dc3ad06b1284e0d18b69140e284c0a34a358e2219da519cb370e3d28560c181810286051c50682ed1429284e1768a12945b172c0c04a19859e036250bc5d11222060450ac311142707f40cf4a118a2e03fa507c51301fd28360a3828b028528261ba8358940f068c5b4828b028d27fe211864e87cf143c16c43e387ce156c1f149e58d721afc25286e0931314ec3a849878a762ba24b2c4e314e925760c282ef03010d2e251834a924b17142b946ab85122b9c37086ab16c90ae615c8182923b0a1447c49118ba2060a47cc20105de067a476c285033d237e09081230592034a46bc123024a3ed2459c123024a021244bc127024204944928897006a2442431c6650875212617c85f50ede21ba3fac6030c0a0be43f6c5150e651f8625087df8a6a0b623e8c7450d6d1f2627183a28f770eac1c747a98cc608823d2c2fb01f51e8e3588a1c8f2b129436f47938b8e297a3c8c4890cba10ea3bac2930fe91dc62828a771f3a3f5c39080eb055a065a3b2c3c715d5) (ReplayFast.packedGroup 6 0x17dc4d7803100262bea029c127024212e42ee80b9116e008c2ab8123067607c40f781f90aba263c2d685e70bee014c31187510ea6196c3854053824e048425c85dd017222dc0fc85ad0046048c0f8855d0bf226bc00985f71852169c2f985e705be244c2ea834906861c1c029871d167e220c45a81b704ea301c0768501054e15cc03789911836196412b4077824212e42ee80b905be244c08b81230686157c03b85430a8e124c24c849f093a26e44da826113561ab4365804b0fd60e5c3718c230cfe1cca03bc1210972177405c891300461754091807704e60a0413c899704c22644292804b01ce169c614870718461c744418879110e066429189b90d6216ac35785ac8333049c09084b90bba02e445b81171066104c39f85ad0d3616aa073c0230aca0d0c2af876d0d022fd43994077824e048425c85dd017222dc16f8913004617542b28117024615a43f787eb146e0ccc3e988190d3222147ce80ad1356103419480e700ee1f94614850309fe168c4da85f506be16b41c48599009d01de25c85dd017204844c089ab024e22dc16f80230baa15a41a6854107e618dc2d685af0c9e01dc2d3872100a618843118799136501de09381210972177405c88b705be244c01185d5024617dc2fa855d135e00440cc866b00ee0ef21f9c1210972177405c85570ad218341f983ff1365039e08b85dd05be28dc20687eb110a1fbc34c84bb024e048425c80b9116e008c2ea855702460cec07380510a820044009855d0b4617fc2fc85a70b5a1c840fb86e300a618343a8440d824e048425c85dd017222dc16f80230baa048c20684130b4616b42fa85f90b4e1574008877081cf1fbc3f284bb01ce01422eec4b9024202dc4cf404f83f2104c02745ad8242048c4b780b9137516ae09081230972155c19d874f009615941a486df1226008c093863d0b5a16ac30585dd0002001c474460b8242048c4a180b9130117765958b270e762c8a2ecc5bf16f1098625c8261152d169e25c81210246169a130c121024609822a6c70b0e0e196c4c345498de6287a25cc1210246035c5c744918cba0d5e244843e861316fc31e862a853b197c7de427d8b7e3ef20fbc1f90c6d07d624f870883cb170c1e783a282bb01945b7413b85c62c82083c6570879041608286e90dca2392082c8e30dd6240a081c127024600a2072c5770da216ca071c5770da216d2011c1210246035c0118b8e81c3073452a40c187e2074c52a405380a61ba437389c080a707944cf402380a603240114053804604840918053017e24ca029c0c50047048409181f7133e008c54a8053061a0c2c02584b9145d014e09181f712ae04844cf8569069a008c54a864d0ca2014c09d82eb0a0a1834092891f02ba2a5c24f828103ea049c47080c1022e0384025852b0e82222c44688330fd6101c0f78a8b0c4a28ba070c569069a193409388e10242267c08b84b90c4228bc54581ef0a52101c3f240538686157c39a87930e6d008e09281f7123e057454b849f050207d40918957024e2384090899f022e0d0c2af834d03f2104c083813b0e6a1cdc32a805300460b8c17380e101ca294c4fe83570d1200044e981371f8606f2029c125123e049c4708121133e048c186810306160c240258053145e299c14e800115de274a011c105082607e43f2833301c6008c054410583f20412083c1f9093e0a04175827d020b041c08283330a36008c389427d85d6141420981f9093e0a043f2854d0206182c24880df0a9105760fa81f7024a247c0918957024e2384090899f018215941a481170686157c35a815d04fa09cc13c89d314ce294c6128525152a012c209852b0bb21cdc36e877502761a6c5428505093a17722ecc125123e048c4ab8121133e045c33486850d022a4409d84ff093228ca0fac1f70242267c0608123068615a42af834d0eba1d5c3ac8b03152a012c09d86f50ec219420aec1f70e461ad40fa8125123e048c4ab812711c204844cf80c10aca0d2408b83430abe0d341998a37076e146c01180ad14ee1efc542871713a600043c68a910e2a1cdc370813b0b3216ac282871d02ba2a5409484130bb201544fe800f03891c5e0fb87230d6a07d406087168e4704844cf8123061a0c24025852514cd1ad609181f712ae04844cf83430abe0b8c1758a530d6a04ea38bc125123e048c4ab812711c204844cf8565022e0ccc51b802314ee02b454287750e2a2a4424c8079015102b6011851b093a02b238ac6690cfe04ec282871e83eb049c47081f503f2274c6128a948d971594090827d04f226044c886850ee90e5e2b2834902422234442873f0d361b74334867f072d1ab62b2855706920cec35686df181e1b72195c12102460c0418389970a4a012a194c27d03ea000419983290a360caa35ac6810e6d1abe0908123017214940258127116e104c16f85650692045c3b686df143a30a44df87070b3219a4645871f1102220c34c88330e7a0cc2292c5650aae0d2419d86af0dbe303c50e44bd8b9e1c2a25cc569069a188c32643978e3e26fa056c003082202b4195c0df00a907de05e81f6865300040fa8b1f01590a762ab833b0dea114c60741f78242048c065c0c3126d031e32f82250d6a1c8a060c55702420cec09286e3134a1d3c06086af0d5a0282060c9a50abe0d0c37187350242048c06581f7018e)) (q (ReplayFast.packedGroup 6 0x216c0c590068e7b1cf406780230ec234441138d171a6e34c41d587b102a6324a3b1c26d202d1d8639f80231a2234cc03582270ada345c686859301de34e4649866b02a615ac3adc3a70f611d0618b80208e7f2a9c69940f787ba03dc01740f581ea069c014473d9a76110c699473b8ac21cbe1ef856a8e4700bc21080288e430c3c0cf46218786188238ec3a517e61f7a38bc54f0aa211ea38ac55b0ac211ea381c7450e051c4e2b7843c8bdf15bc2b686290bde1c0a384c56f08751b9621d86e5087d1bce22f80f701151bae092812301051b9e0ff805e8dcb141c23d46cb840600aa35ac643083a16ea357c50b0e5d1ab624486ba8d5706e40d8819e8d4313041c840538e8a014a011c0230d0e345a34cc29902151a1e2c98d388d0b141c28783a28047008c340cd170cff165469e466b87ea0f0c1d0463b890210ea311c43b0c3b025404446178596042a305c4e309e61f841d24023819e008a2edc6ab0aab12ac21d40cf8aea00c668b858f1a69008e01880231a22033c2aa84411a62176c2268d3a8bb734dc1d5856f0ada34cc6918d0b031610ec04580f7087a121407a80ef096e1cdc278861f0e8a2cf22aac60b0aaa34c469b84799ea61fec4008f511f06176c69140cf819e11e4305cd1d1a82352c6928f530ff620047a88f830bb511e62aa84790c16032c0368d2c8c173d4c3fd88011ea23e0c2ed80cb00da34822edc18b02ea0524098402386aa16240188d110046033c22087911a65033e2218d3a804734c469d80cf0046176c69b85f78ada0eac7a988011f061f74693822d0f6204d40a581871772084a2edc5db1a35008e2b681f50ade008c2fd860b0c2e350c5b185f68c2f15b41d58f530e221fec41b88730bca061c0c182990dde131468645fb8592088a011c56d03ea065c011447980da032c694447788f2156423b45559a36344c0c58d1907563d4c2aa87fb0e8a20dc68f85f58e2217922edc56d03ea0eac2b78f530ff620043fe88370fba20e42ed8d1f0e8a065c0118d15045a19dc33a870f0d821c1435c829904b2084a2edcb490ade15b438885e50cee061c11681830d3e17ec68a45558ada344c68c8d1b03163d4c3fd8f51101e05d431187ba843f20e43db40238e8a15bc2b682cb043e008c382421f9f4a0b2c0ee85f5043d0b6e25f8f5e806315bc06580cf1a4e00c416d87450bb6185c02942db85b6079469984e500d2343216dcd111a7608b469f8d371a46021e15486248063033c2b780310bb634ca018c0cf1a76344406580311a4e08b42b1856f0ada1104226808705b63ea41d08555078634cc26b861c85b70fd46998d0b087610f4045847f05b5158e2b68d3f0ac634da31bc2a902ed18960c58f7d104d187616c847f0875021e0928123010e2d0a30bc4e900d2343a2edc7450c39158e388867710b2215442d8b7b106e21cc7c1835d0ac6176c09a40cf81962aaa018c56d03ea00c2029c1e50ade15b430b83a280630f3c45a8a3f03ca06ac02980310622033c16a4197834e065a311c3eb038e18c2310c3cd05b1014e1a082ef05e200c62b683a100a600c230ec4e309e6079430bc3cd1765182e6a48b6d0bed17ee158819f04ca08822fbc10b04420af415885f584ca067a0fac19d03b6060208fc11d03e9013e08f804e84e7160413945f38b0a24722f3c311142517762e88adc8b5b127434340ed882a03b22d5c65714f1012e306804a8b530f1c5cf45a78b8e3f122d1c505163515762e18c008a8f16145e941698b0611bc1b5416782d20d1c0b345438b8e2e4a2a0c37d175d14960d28bb68a47170c5f7451b8cba2e82280c5bf0c2d13d62df861c89e717343e444bb8cb63e9a25cc65b0fa1127e16480da8927199456b44758b2a293a206c5050e390fce2e883a280ef160403b4051862a01421dec2fb18110eee2558c04872f160457f433386422f5a195c4af0ee90ca625287a2864f15fc3504301862a29a216fc5150ec50ae62e88184854b161c1b442a18cb22a7a139c1a5028d09861ba835a83ef0bf40f8c5110e69066631e85b4832f173c15c40ed8ab6158420b836906ce160c23a40e789ea153c27940cb8cbe09b411040b98cb21a52056c50b0e6502ae0fd81de80ef06dc0a1405583fa0c5c0ef40538836017a028c6ff0a621d42011c3430abe1cdc2a28732800312e400080c9000212e405f84b900460002025c12102460d3419d81d703ce24ba011c121024603144994001824600044ab84b90242032a000c4b90046175409085dd122602e402980e700ee0c9c152832b04c2127c02585a718521c7443f840b015612e42ee80b90242049c45b891300a6039c03b832700461754152804b1852169c38e8883015a26ac44086990606263c18089970002260457785990b5e24842d6404b8972177448980b900a6039c03b832b04c2127c0908123060e012c181898f0602265c1508127116e0b7c01185d50aae045c2b480ed0b5a104c02a855d0bfe17ec4d780130a06065c427851b103620cc02883bb07de0e2c4d9862707f9065e0938121116e104c2ab834d067607dc30687510ea616a40f04055882600440cb87d51fae146c42380550c7600042cc8aef130103b60908127116e155c091833b0bea17bc31185f7135e00c43a88753002616a459940e7824e048425c85dd017222dc01181230eba1d642d689bf0bea) (ReplayFast.packedGroup 6 0x2c245a481cf1482294262bc187163a2eb41a4834d02c62f3c5a5836f06ea16dc62b4c79816211a40424c7788ce11ac16c49f384c202444f94c758cbe0882639c29318e308040b54c6f862a0b5a636c5790b7131962bd8c64817309142c280b898d70eb47ae4c098cca0c4c60448198af6057c40c4c69895a0282632cc651fed319e55c8c6591f2051a3cac4ab0db91dde2578a1c899b1cc439b84cd0a2230da2aac6df0f2a155222ec731153a117439a47538ea61ddc29b861498c7129c256843a8f3312943cc4139826e04e434b4c618942144416c4c5d8d761d3a41ec41507c20f8c28a8602856b0ad441e4a2f98b636c45178ee698b7316477f84c51b65316626084bf1b7d31560ff862e98a716040a14c4f8b0e050a28cc5190e6d0176213805c988f068c0bf4adf84022b7a40cc20302851dee10a8615186e020406bc09d01ad117622e81068e430a0c39046418b7e19043fa4741850621443a08fa48a2715b43e4881886b7099411d822081471dec5bd800d06b6028c220808881fb020c044851301f9310e32c8222987f301c0858145028e098c13488f89877199421d82430112025c6034af183ba2bc23bac775186f199421e4bd38d0a2f4a617c5d1030130ae11c8265180d05061228585028130a63c8848904da032c613c0b30141308e61180e6914322840694c25955e388c71484471ab12abe6128aaf1ab9309622684451c89306e085883d1836308e27785091819306e085883d01cd303e0698c0986320892602c1a1047a30140c14c078cca088207dc51301f530162b882229803197c7d5405d841601722f9c659048a08842f9822297f7195c21d858316f12fd6015841b0ad52a662ba8a9897df15d431e8bd78c0a180417e85110e652f4e250871c8e07171c3814b7996f20daa5b6cb6d1c052ee61d68390976f03bc0154bb3897e1bb25d7c28305121a425cfc2d3062603525c9c34b078a0d141d24b7986da0d2c21e43e786d60da425083e68d531aa441f4b6d80da38225b1c26f0d712cfe0368e02967b064c09a4b1b83f62c6a11bc577046d2cde12c814c93c7093c4f149b98afa26e2595c5850af63a3a58fc0ef0f7d013e3ae804e8cf715bc33d460b8b9a182a54fc577153d299e2bb8a6690a3173c42841998aea06622d4c5c30b5119ae2e4866a9637036c18e81e6960704040694aff81de034a57dc28d04a52bc60ed819e95bb0fa41cf4ad78afa3fd2553c3a707d60e7254fc653166d2a6631e85b29373173432a89b89273173449c48878b9a221a54bc6790c052a562e285bf1cb92a4625086ba951712fc1d5861e8c9b16e4104864c950b172412e4a798b86114a534c8610f6d299e32986d10d1d294e23a8e39146f164c2ca8f1494673bb42c98e2c945f130c7794a138b8a06a415b818293fb081c02f49e78c7a16da4dcc72513712786190875293731a5c34886851371274e285860093830e8c00083cb05b126fe1d681890c3d26f61e584d307e526ee3fa8146937312ac239486990d204c24dac5370ea126ce2c985951d2d26be2e38f86935708b40434885844e22124d2c1a113c1268e25f82a90c3d267e329899e934317347e2499f8da21a52079c0f30ad526760d18146932f1b4435b49918cc63e8a4c7c4c50721262636881470d2a07de0fb8690930f17347d848578b9e215a4c0c5cb150d25ce28a83e892e317347c3496f9ce615d4738496d9dd615d477449699dea15d477b46cd9bd215ec77a422f845e37c2313c31f0c4e26221bcc6cd06f20dda1eec3d507b9256e0c5817492b33ab42bb8ea68f4f1e9c411495792ae15f42ba8f0492af3c042bb8f0c92ab3bec2bb8ef4929713a40f24943867206f249cc4e907451a263448704926f24dc2c7858b1b2924de6e585931b2524ce499858f0b16386a499cec30b26385a490cdef0b26374a419c83306b9247e17e8704923b162c2c78e3492270aac73d488d85121b82162c2c5030921e643c857b1119240e481857b0b0a3c92484c9130b022422489cf230af637e2487c90f0afa15d46c3490f9b1215dc6c249098aea37da483c7810f71240e6fd85771bed23a60c7817691cb064c80348e399fa15e467348e19a0215dc67e48b7876a064c00f48af8e8a1c32454c1932019228617d8182911b21e42c085871dc1222e0b5813e90ff1b4c43f488789d20e92442c70f0ac5220e115808691031c4455b487f890612e243cc8790af215fc70048799bc615d46f2486b86ea05643e04869819e178a433c4430a41217e222822b0f612146165818290672bc43fd4827888611146bb481b894211ca40cc56f182d1fbe014802d0a2e03ea3f5c19d03051f96220866c87bb0f7416c47df81de02123eac35d012219d23e9c55b0a1e15aa3e8c56f0ada0af4112831703091f2615882f503051efe01489e7005d1eee17a81bc8f47094c17b80848f330a3c370478d82b219b2391c2f705ea1c8c1a082f705ea017c0144775894211ea3b8c3a10a5e13ba39ec2f505da2442011c73d0046110468b85950f2234f230cc6190c591db614680848ec310841ef45f78e221bba2b1c13508f31794067c8370f69008e011873d044e344468b8d3b0ac6033c6988d111a7615b469b8f5310021ff47c1883908f204d433b85f7030e1c440c182cb1a7d158e5aa82270ada182c0678d3f1a6e1c442b186771a46))) (q (q (ReplayFast.packedGroup 6 0x1974616843f096e1bac3ed8f630b1e164c61c8c4104fa30f41c883a7076200ac59a46eb97921e3c090812300ca01a45bb8b8f0dd6034c113829904251bee02581210246049405088990862021437d48998242048c06a8069171d20ae0258429041a0d2419d809f04e2197421f806916c91e3e0258121024a096412f878f01411e4e21880a083af0f1c380404b80da30ca01acbc91882155c09381230ad20d3419d8b5507fe079c0eb804b113a00d44a7478f8912312a215c127024210ac3c78793002e22b401c88c28f27049c0908123113a00e444c478f8242048c00a8035002624b2215c75d002610aa3aec1270246231c00b88a28e07263460f46fb80ca2dda372c59517390fe65b88bd084370e9c30f40c196ee018c5c740bd985a2fb42ab856907f60cec05580c1043615941a1834d017a0fe41d38b9503822cb42c08501075a2bd45a843f98436030419d80ab0aae15a41fd8bed017a061c37284b70c3e0a6437d8b45054e0fe45a746fb8242048c06946e58242048c06a800104360d0c19d82d1168a0fe646b81e180c62d0a05ec187024e048c05e8bc9140207343e68f6307f2227437281e107211b962b283430ad20d341d38b9503822cd42c08501075a2bd460f43f994021f347b181cd0242048c01a892f03c21b941c841e1896e048409180bf01aa2e3a05ec1870242048c1fc842b0df63ecc52a8299039a02f40f046fb88561b961d38b950df510ae0908123129e00cc49a43f9824e234c0e68bc883c3034c5c040c197da086c37281b70aae15a41fc8187185a3104060834d06760784093812308561c0c5a48b2d039e253c00988d28e070d3419d81e1024e048c0e9894f11a61bee0098b348dcb0d340c3812702460d0c0e0802b074e2fb461680c196aa0304620467b8f8e1ef40a645298aae0d0c2af833b0a5117b62df8b388a8f28944668035131514a616b84f1000111ce2e08b3883a70d241a1834d0676074c0eb8fb888570fc45aa4413966205d210dc21b069a0d0c5ca81ba84370d341a181bb037a013c1ed8c1e82fb0d0c1a68b290379047e4bf80b7127d013e0be811f072a013c1aa85690abe29fc1d3821a8713089c180c4410f61086e5e4821b06022e3a10dc21b17520e2411386eb07fb018c5bb4389824604940a987b100c611040428b76843702d40c38123024a2c3c0348b150436089c09a87b900c62dec585842b06b9086e2ab8c1b019605ec593821b0b222c8a180c8df16ca01b4605421b8ba2155c090834306760ae431886ff0602308c61482d482fb013c1aa85690abe2bb41ef411f809e00040be83550ad2157c53f8187023e06ac58c83a70242048c06a8fa90aae15a41ff821b17910c2e32d87028437000410d830b171e0e24165806918150e2661e8ba9188a3144528871108f10c2e1a1833b0f2608dc16a411f809e00040be817b06aa15a42af8a7f06860d340e285fd0bf2047a10dc34d0692058c2b483550aca0e040908123131a086c0ae87c112fe24fc4ec80bb16fd086e5d88b4b17a905760ac81571745047e0008121024603547d4811f0aae15a4492815d0df618ac1ff415d8aca155c09083430676049416a866504362e2208fc343067626847c882d4809f11cc070855f0ad20d541f08343069a07042fe812102460cec027811f06160e5400080d502b90c2e1aa85650ad20e2419d80ab03f22d245af8157161107e609381210f1d047e239898c809f0d0c1a680e1038217f41a4847302d6157c2b4835507c217b42ff85f907fa159437083890baa0cec055898d024e0484091812513b6245c4bf893f13be277445f89cd0eba07e4140850505d6104c185811f009e147c294882b072a2752239c0e10abe15a41aa83e106860d340e085ed0bfa17fc2fc83fd037615941c083550abe15a41f0856506922ce42d986dd0cbe197432d86e487fb0d341a181bb03820d541fe8473028a093c33d8b3888e715942af81370dd62f8c23989b90a8e1b921fec34d068606ec0e083fd171627e45f186e58aca155c0908123068615a42af833b05a6270406984ee87fb0d241a6816a82bb0b444c382d681c303841aa85650242048c1a1855f0676273c458815d00020ff433085a105a230dc30a847b048a027c11043fd800215942ab8121068615a419d83fc82bb0d540db8b9b0aca0d0c19d84e509c60b5c0ae86650216407c122809f0dc905761aa8b9b09ca2904034815c94832dd40318b86916303840db8355173622c44e78123024a235c3758085148204f421a8572939f0d544e78c3300ce2dda4e7c5650246157c09286eb010a093c238498d960230e2458c5650aae04841a1856906760e642e689ce8f1f26343c788cf007222c23c7c12702421e3a070c0e1074e0d0c1a681bd079e17f42fc8c56948315942ab8121068615a419d8001071a0b424e7c00107fb0e3416b40e18abe15a41aa838b07c20f7c2fc85fd0bda06ac0db8187074e0cec1fe80ab0c5a0fac4e78ba3174e03845a349cf830e0d241a1834d0676058c4e78fb916262d2c1ba836f0b6e2fda4e7ca55071e202c7b987f702620d641b785b70b3e05245ea43fd830e0d241a689cf02c60ff24e7cba7176a03045a343fd8aae15a41c583fd069a0cec0f08349068629045ff8b131f722d341f881d702a6273a520ca4101822c8c5ee8a5116cf3dec5004a4196ce) (ReplayFast.packedGroup 6 0x450b41eb800223e20f0c0011429075600085e683a7000452541cb800229120ddc001147900860008020833f000426c417d80020d4a0aec001069d04f600083448277000419e412d80020b62093c001033d04962218f5c8247241c4d841218cba3eaa08fc57f06d5045e1e385c30c01040e25f839081c317247c840df8cca11941238696818306243b48c14817b089c05bc767101502967be8a0080e311047ae404f8afa2d62025c71111e500e63888562806b06243b44007834a314a002c66305960892001c2cb203d000658c8bc9007200d4000804b024e048c092804f00060014003888f17523e5446b80de8007012c1a683490006058c46b83fc8007000c01a404f806a054c1a683490252058c001c121024604940278003120a02dc485404f824e0484091804e806b012c00088df0692049c0908123069a049458c803511ae058c038808500562e3c5e48ba91202054c08f4071869a012c1a48b19006a235c0b181270242048c5aa8039166a2f245d4804302a6013e44d80b7115500e6025800111be2e3a01ac04b0002237c06040338b96287a009c153026500060008033017a040c59a4001806600d405e813d00020a641a4812102460d3419d812500262c245a38b4d0312077c0b18b4902ee054c3e289c912f624f448a89c71ee6147c06284fb039601c409d812c802700d401980bd027a0d240938121022e048c1a1834d067604940ef816300262bf47dc8b13174e054c02188c11136224445588bb117213ec17380bb0a3e07ac0ea8b21021202943d74013869a00d419d81df009e00cc05e813d00020a645d481270242048c0c481770f9a1e0401c8b11039a230c4c1894500260dfa01cc1890aae049c09085690086074c4d888ad00720fec3ae404f806a00cc05e8127069a0cec5f88b5b175a077c5e781cd03a62c7201ac033006a02f409e80010aae048409183430ad2157c1a6833b01aa0b4446b810303be0fec1f08b350f3e013a01ac033017a04f409081230b0e09fc46b80d5020614a44c88035171e037e5bb80df1669013e0f08b44806704f400085570692049c0908123068615a41a6833b04fe035416b86630b9a0e8c1d283ff07f205ac0ae88d7171600cc263855d0b0e07040a140338aca15a41c38349069a05ac090812301aa0cec0ef855f0e0611ec019843d02fa013c5e18157162d013e2b4855f01c2013c62983e882fb1bec62f415d8aca15a413f813d00020cec1a181210246035416b86630b9a0e8c1d2855707fe0fe41c38349069a05ac0ef817d0aba1c0c58c8033073605745ea40338242048c4bf893f13b200cc05d8b448067049c09089cd12fe00cc45f417d869a15a413f813d00020cec1a181210246035416b86630b9a0e8c1d2855707fe0fe4328817d0206077c315874503750fe6569827d15462e120ddc1bb1692163c5af41bb869a0d0c0dd834902c6049c3728bbd17b22c445d18bd5165e062c0ae804311710e6e0a98157176109fe09e80010242048c1a1833b01aa0b4209ec04b0f1e012c09e8125024211f4050826d0fb507e64a380131191074e0218189118504f65e48b19009613b409285650aae04840e982591712032c1a6833b03be04f45aa865f024e0d0c2b48bed166a073402181f9119e0e041c3882b143e23442e1839b038210aa0fcc127069a0cec0ef8125112604f432f834906de07e4003884b02d622ea0e9c04b09da0fe413680cb16aa0d3419d81df027a197c2b283430ad209fc1c08387143e20ac2e485c30736070424e879f03a62cea13fc34d0676077c09e865f0692225c0fc884b02d609fc44c449d824e04842a3427f912e15941a4812306860d34092857f0b06161c0e086e104ae01bc0428363093a09fc4a489191396288c4f78017160912760938123024a231446d889f112a237445e801705ce140c003849d050213e213fc12102460494019893112fa2614486899904fe16b244ccf9107320da2425c57910560da20fcc13d0cbe07e4381839b109615ca44bc1270242236451080331325212e2b283490686157c229857b08e222cc12b41f986860d340fc8703166a20ac1d0879f0b860702415c399170904f609185690ad6040c0be8399027a3e421fcc34d0676077c27685650aae049c09081230ad204945c483f9098e00ac0708395013e2fac5e18b51162e0e0444b81cd03f2000c46a43f9869a0cec02581df068620ac0dd88d707f22d740338b4287f30d0c1a681bb0096235c1fc46fb80ce01ac5b743f9824a15942ab81211712027c1fc81270df62fb21fcc34906860d3419d83f8905704942b2855702422e241a6833b03be13b4093812310562d24597884b072a027c5888043114e232c00b88f09097049c090809f16222264021884b11ed20ae09285650aae04844158b888f3f049c090812308561e7c44e89f10022253244ec033006e26b2415c34d0676077c27681270242048c04f882b169a2ccc58988990086212c45388cb11ee005c1ca88f0905720ac5aa4899824e048c4a888d5002227d2415c127024607344a888d513ea004459a44ed8096155c09081230abe20ac276901109d520ae025878f97920484614878e8fb72f243c7c59518951bee59a8b19039a010c46a46eb8afe1822025c04b1815038608180e11729012e025820d0692049c091833b17921bec04f82711056)) (q (ReplayFast.packedGroup 6 0x118c3c8848e853f01944708579053e35c42c78d5a853f23842bc875d0c361edc41c87b510e61ee47b18401053e0ebe0368ef50753163c717429f8af2002c2b78f9708c6188c25b84db099e139c21d8791044e0e441c98481074e0ec41d783a907de0fc40968367084a0a7c5db8cf4853f23b438885f70cee1bb4339829f0eae125c34e8c490e8523b6784858d1e391006005856f11da3e5c3118b571a762d4c25b84e7044e100469f48ed80da34ca470c75d0016186c3db883900da3b3c7108ed7045a165476c84890f222b442208a351db51d76470857b0eba238e768858f1c4123866f0875d8af2161c3ae88e108c61e446f5858d1be523862c3806d1bd11d762c388f48c37002c30d822d1dae08b40058065044e1d742bc8d8711bb163c6b0475d8af2002c03686231e5a002c036858f1c89188e2b784630c45186e2ea838b0016019410681350266061c0c9861b0af21d7464b81531ab11d762bc812911ba03bc4d380290f7e10841a0834707be094c3ae48dd8af2323c0a98cd68c3704a42ea800b0ade0194036820d0b12237447088e30c363e5a471c8e302aa336a46ec8dd02aa056464a461b825217542c4861b02aa056464a88e11921186e09488dd11c233f426d84cf0c35238607789a70f7e0d8c1a0834704a6022a46ecc9d02a6357a30dc56f08c610ec240812d19de149e1e989a688031c443dc87b50f6e3d8c439883907260e442fb86ed0cee19cc2008527075e0a7c30d84970d3a1d0a46cc4cf05b923562d2876090d7118c1b8479b8b1a36f2290c58d01471224778400b8a42028c3cd800a904711941b8479b8b1a163c2448e388d1b3d8c40340f981f20212290c0a3001615dc2448a1b1e0d123e2c68f0e876715bc2b684e508fa10f2051c57d00da3bdc032806d014635ba0b3c4a70109028e034806d1b66002c0b380a3050301b4676416782ce16142c1806d1d9e37a41da819310d632e20b3c57700da3bd2051c0ef012a1a32006c9070741002e2bb85830cd215b403688d511b2002c47888f9120a003476f8cc711ba028c1d383b50742241c47040a38aee16146fe85831dbe2d2c71f400d80da23542c28de911aa160c476806d11aa236447888f90aee16142c180650706059c006858f19510036334815906ea259c435852113ae1ecc3dc83b3091e1de40518451001a1a0c41189dd0f360a04054490781de2fd2482c8d500d201b46d948f980d201b446a8db300da23542c28de9030e01b446a88f10326002c03688d511b233b407789a718f20d1426f88f782220352005c8d50afa01b40058ef691e315f477b400b91aa15dc2c1806d00163b7c476c06d0b1e388a005c8d50aee01b400583ab1e3e163c71e400b91b22354036806911ba0d643fc88010ef23e0c2bb85851bd236cc77a8cb902b2002c4b38041030e064c67688df81de00a246ec5771dea236e1ba8cb88d1b0214346808291b3235446bc06500da35ba46ac8b10afa01940348d730ade10fc458858311aa13946b5856f0876110421f84b711623d7c6b648d591623532344c56f0ada085434448d38a5e1dcc1b3836d082e15bc1fd843b099604f2468c61508fa30da467c6e115d630a2466c22317820082465c663202e0fe42fd420984120a14093444f8e8a171c315411d884a017a03cc11d09fe01e422748c98522058a282c2c10e1a0c6c11240eb8a0a0bac07548c785aa01ec1888180918b1cc417e8a48863f0c7c3a748c39ad2097c6bc471388b61c4c1b648c18c022ff430248bf8b2a3aba45ec0631ab51c4e22d871291770c3c0f548b98526049a0dfcc2106a206fa459c07b05aa0c4451f48b18cae119421d48af841216bc4ff48ad8416315236fc37d1f9912ce287841d02590a5625982950db90cae36f832b1ce6064c66f46df9bda334c0c78dd68657062c0c48cf0808f10742d8832b0dbe194c023869691571974242843e914f0bb418881269147197c5ac48a180da01ac6d0489f8c7a0cb244ec455025915362e8888706a213a4167854c8dd3063c43286e902ed226e1d0813b074522662e483c90375225e22a84b118c615bc1b543fd88c20ff244ac341066a060c0bf85cb03cd224e2ba89e68f570cfc1a387aa912312bc20b812c911f10c434b484b9ade01b46b4482b9472388a3f0c4bf1b8d1f6e058812c8f5f01b4730479f941604d23c7cea30ef701b4773476d92ea377a3b4c06901d11d76287808a8e8302bc093472182ee1f147b98a2a8e3b1db4129425186820d1c128470386820d1c12a46fb88c613e2372c4e7202e1dec42e46e1985212243ff80d10c291aae0c48a2a8ca3112428e8fd88c4312fc4df460b831204d22f9c0d505e20b4a2f3c5330a7218522d6c5cf0b961d422b4c2c90449159615b88a08abf196c2e388ae8aaf10542a3c37b06d114a63308544833f15e41b483d3033d149619f828b01f9147e0368e5489f313e421d44d18cd613440964001800230fa281c0010be513e60008b7889db000457843e780020f9a26cc00118ed12760008c6088fb00045e9442b80021c721fec00117f50fe6000874087bb0004390439b8002319a1bfc00117250d4e0008c64869f00041ee434d800226021a5c001150d0d26000860a868b0004310434380021aaa19ec00111d90cee0008ad8835f00040d742e78002149216cc00106950b4600087e084ff) (q (ReplayFast.packedGroup 6 0x62431b40718752084c2448481014e01c41d9829f00163bbc65b80a304c23bcc1b88119088233ac0a589f3076a3ba41ae857b1002379c7c182e284c30ecc65b8eef06aa15bc2b686e304c2110421e84b70602379c59c857b1dd61abc77483830db61c441ba86c315610c06180858d12d90c0638882e30f6a1edc43988390dda1a7433942e38266054c7164261829627cc3888ee90cee15ec42c885b1bce2dec7c1813506ba061c0c983a7134e33aa109c0a700e20ea41d9829f001615bc568843b08823bbc65b8ef302961c4433b88390f6e1ff41ae8261074e0ed47748ceb0af6269c5868de682973bac4b6858106ea1e346f3411995a203bc084c09b0b41029e03883a9053e029c109814b0212163c2ca8cef19ee15d408c8cf08213163c1d6859505c6042478785751e0d04262b7848902121e42171c11905c237cc3dc8b3c8427029c038829f0ade15b410982e306022ce4719430199b238c46e983ad0c36329a171c5751c65084e053800b075201c414f806500d2046410942e18ade09e65bd868c84270eac66c8e3717962f1c71c8a1b0af6101c6e940a787520a7c2b7856d014e2ce42bd82131c66046412fca1b1c71084e14f83a9014e052e2b7856d167215ec32881190257286c2c78f06814f0834032800b053e0ea403880a7042609e409583ab0232097c0a583011185097e12f8e38823315bc24481190f21097e3528d5b0e3a11043ea412b80e20a7c0058065041a0b8412c807107520a7c0058065041a097c09581330f721edc5bd883905c611043c8871d1af10b8e33a86c105c63c3c661857504c23c1a171c56f0d5909e61d4829f00160194106827884270ea414f800b00ca083410982799aaa1c746e984410f8615bc7af8595096e0d5c6f94213853e0ea403882790426202c1718f730fee16540998f5302a611043c88cc284270a7c1d58071075215bc2b68065100e0e4440084b71f061f7409a8213030e062c14c818310a63592171c56d101620447b987d9026a084c0c3818b0532060c703427980e20a7c0058065041a09e4170cd5b1c66329c2ba8e310e3a0dd40ac87e484f315b409581330f661edc3de87d9029a084c2c781c7053206144b781cd004504ae0aa8153197615d465e40a79be235dc6608e370e3a054c22087b10cda0eac1ba895680e30ea414f800b0ade01941138071014e04ac13c82e1045a35dc07788290106110471b8095087e12dc7af858f12ad0b862b7856d1aaa1bcc07788290106110422c8dd3012a02bc21f84b709b6164c7ae812d1ebe37bc1d38ded120e269c31f8619068509e6669822d19e904ae2bd812b19de06462c78cd88257089c2bd856f0ada2ce450d81910b1e356c719812b1c7106462bd8a1b0ade15b459c8f010ade35c4783812b9052122408cc3ab0213110421f80a9896e3d72053c3a90766002c053810880e301c41d483b3001602a4084ceef045a379a054c07107520ecc053c57b1dd2163c716407184220ea414f800b0ade15b4032806d00d201c405480a70212063c38d800f065604642ba8dea8233163c6e941099bae15ec738858f1c0d029e1d680a7075a0424220835d1eba1fec3bf880f106e007c1c782e309f61474074879d104a13246eb856f0ada2ce473985f51ced04261d6856f0ada10f41b884b71eba0e4440588110efa1fdc41d8861003e0d6417184ff092a03a43d0882108a219bc2f286ef1bb62ce474a40a78ade029c30f40a980e20a7c10883a9001608b473b8189075a15bc4df80a782ee12dc3e6843d16f6103a038c29f075a083c108822707520ecc005856f0ada019403480a70e8608b4038809501520224041844101ba0d743fc87fb0f7a1dfc00f8187025606040e3814d1c6d02a646e890e814f236c1d6800f06aa17541f188c5014e01c621f843b096e01c2053c3ad090e122404a809f013629944ca8a6f12360b0c08c875905ca09e43a78a710a560c3408487ad05c2102c40b80a7015201340c8837314b1236e56884e7059e026c06d47438e861f0e3ae879f8aea37b23aecdd30eaf163c6f547438ade15b438dcb390af638cc328c58f1e010ebe1a0834704a50ea61d7806d1dce0ea4094829f00160194036820d0ca235bc20088db1972186c1d383ad19da04a44d381870e3a11043cf4651853e01b432883ab12d1194603686510baa25a2328c06d1dee1c641d48129053e002c032806d00d208346b78c351862100477d8651025232e40a9830186021c7238cc06d1c5d19466768407832604d42b187b90e361c643c08b7b1ec6007c00e8f53109a0e4407484070ca10ea603683a90d990ebe03683af0af637a414f800b0ada0194036820d0eae35bc3a18cec8eaf01b43ab85931c5d1d5e1d7857b07520a7c005806d08023bec4b48a7d1df20ed40c98efd0ac61c3c3888eff09d20c2a3a1c12906aa03bc38e84410d0a11c42b080b10ad6020c1d382270e460d741298801068e3e0c58687be8e3b20a4311c0ef0e461c7230dc37502b21f0a290c4e914310ea603683a8892f3cdc1168dfe880337a41168efa853f0a7c0368ecf0af20a7c0368ef50b1e01b4717829f853e0ecc2008ecd0af23ba2200c3b3053e3b341d9856f00ca35b4231852108750ece2b784e5076610fa14fc29f08023b4c2ba88e2891f01b47674401853e01b42bf8ef70afe15e40328f011ae6) (ReplayFast.packedGroup 6 0xad626682f90569137612384dc8c7f08fc60c45ef876603820bec3290e8a150c23f85ef0c7e05f22aac56f0ada1f4446642898cca10ec603832f05121ac42aa44998ade032c1368498929b200440344a7894e2532145c28b114d1e2e0d38894804b00943c545ff85fa17fc61049b9850a0a2c603405b8842016a4dbc3b50326048c5cc45678b7e15d42b349b58ade0a1c1468220843700a4015818704351e7e4da879f1bd526d62c0857b1e0126b623184650b11267e15e835b024d26662b7856d1501265e237808889331d1425d85a709321ae24cac663044a1c2c11182f90506049a3d4c8c3024e08ec13187a893272fcc1d183cb025919361fb812c8a330f641b342ff85fe14622d9c64d0b65231e4638182931b132c096498b8d221a5c2558ae6930b19142da498383f607fc3f7498184461a3463a48bb8af6090c3c68af918ea22ec0a344238da215dc07185b908460e02341c4631f991266341879880f3126403c471f86721c7a118c231180d1a9632e86ba8b43068435244fb8b7e2fba157c2af13d109be2a9826e817713ec05d45058cc6141226ec46f0b41134626e84d092ff0afc60746098b0e1822482c9050d5d25f6272837e92f7194c4cb45578af2155a08bc57f022d25d61588c0492df15dc4cf48bb850a22ea1f3c2f307cd1abe28486ae896712a425949678a7e27820fac5cb03e91dbe36886530aee1a3c17c899e8a6f1aec29b86b88c130c9c1ed81b700ee0e5c4578fc9055f313c2c3899b054a1dbc2de86090b7e22ba13bc1270676057c627423190c62bac61341ed83161ee43e68131026a05dc0ba827703da08b41188303055d257e2e88b968d93064c528469f83c607fc34f81e682cf12840b34629876a1b22303c5350a6e18a2246c4190c610f561ea802c84df1584137848c845f163c7a0422b84563ab43038ddc845708bc115822d1aed08be1178d5484e314cc18980d10229085e10b8a83061e09c24a8c3110041253e2ac856107c1193e102864e929b1424296812c89fb170456b432589fa0c924a4c157196a0554652487194ce21c4072494788c6199427c494589b604b249fc665102a1dac4058f7312bd24f613687ff0912014449ac6650d7d24be3a28c6e8f93172c14182150f9213b40c2400380060fe430b48cd85922bdc46681828ea7133c22f84388d1703c415980d2818f139c1b8885d059a405c3458abb0e0e0c6c2e380c70ea5025e04b824708ca022237ac3c70afe3fac0eb45a98afe0f1c3b285a9125d152637a85489263197421f492f86da0da420b84d883ab160445a81d5147d24b61d681249237093c0454919909a0ec4021880b0efa2a3a48bc65f0592103a48ac2c9043901863928060921f19745ac490d8efa1fdc00f835d01ba2f7a485c193136d24162a885591461055e6508de302ae374218cc319024d1be60a98155195d17a628a85e90e690f9e37c8a9c85b30b6429683d307cd129625184a5153123e609e836891eb0efc09648f195c2090c34687a8865312e42ec8b59065212ea476c07d0141238e26b85530a9e234430a85c30a6a2b7234ac24f060a278c63986948bb70a8457380b8865315d42b7856d0652176a470c6bb0d720c544da48dd8af21bea461c23f0569223e2bd868c90b303bc0414825876a064c494835c9043116c09648178b0e090c34682208f4b00ac3d2802c901f195c37c888e8907194c36886bb0906122c09647f98ade1aec34182208fcb198437d47dd885610fa3ecc24300011f562b683a08f5b1c241b5439b8b0e0c4c1cd47a388361b9a3d0c24701951e761238b068cf7073433d87ce8f1b090c7ef47598486032a3a6c52d09e11d0e187831901a51c7e453831d01a51c6e2df8581079e06dc56283850c091bce0af81428ddb08e401046db8ac23f4230dc6630c351b0e131823b043902ee05d80e8864b1c7c1928450808b171402246c1862207aa1eec2ed07b91abe297841502591ab63a685310a6e10e2352c19b14be049a34ec4af0db91a361878147028a0a140f5466d89562a42328c3350682077a31bc3b5031e179230dc2cb081f088c20782248c33197421e843b099611fc096437f88c63e5c2b8856f07460dfc1b545f588b218ea29cc5390a7a2f32178c0db01aa0bc4508437f86be10f421c857106fd168632c808901260882076c1e511d614bc1e781d70afe03b44cd84a91fce04b2295c1fd02c60cdc0ef416b83fa077c19b816a899306240ba440f85060ae44888a570041102e1418271066a094a10bc215042e2a0a203c269057a08721d4c9a5028a051c100812687070a440b5430d941a13b451642e380860ec4364407181120a0c14f400b85c6002c2bd830c801701c4032800b06eb01a46a6400b801601b4038826180d236ca005c07100d20984005420f841e04ca1abc3731b21002e005848900e201a41ab83738b2a36f21abc071060301a46c8400b861a15d403880691b1a01c40348d910ade10ec22c8071001601a4180822d1b750c062b7843b088210fc283830100e201a46db8c9f0296054c6d887b10b26135c1da8db9025a19ac666430d80d201c46da430180e201a417183010af236d2180c07100d236aa171c07100d2098214fc7a3011109862c78d9084271c441da81930ac5052e2b7843f0876029e25b84411ebd01c61d483b300ca029c0388d6c8147)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16644b4818b12b60e763e28f7314a232e216ec58f0b9a3c0c77a84e30cc225c44b286a709420b742ea89ad00c635c216ecf0100c635c416e839d078217c430342f3875a1f0206fc0df0a960ba439682f315391cb606f854b11621cb43a64a1d8dba28741478220948318f430145458cc6151251cc76b12990a261238465051128d60bb8a31968217da048cf53012219da002c0051b21220e2c1825c86fb0f6c4cd4005800a07b2120c4630f2100161208a5b000a15e41ab837d18021a221bec357000a09046d888831b1a15e43448d9718b236fc4518db70316019c6a680cb0ffe0df411382991b7604d4470ca690bed220e2bc85a70d1117a62298a8108de1dbc2f48a668dfb12fc2fb4241800a0d5c3448db30af2169c32e8949121e36346df80331a9a36dc6cb88830c6a367a002c1ed1b561bf4002835714b636c41208a31146a15dc368865f1f562382518c2410cbe292a120cdb11462090451acdbf097e36ec2218f5f1b6d090632f86d1125e032c3ff826d048128c632f827d0d1124be32f88e08483090449786b88dfb36ac5188a45146236c437e8357150e28d2518ca311b6511e60c984790261144e0fa85130fa2049a518c6fd000a0d5c51886350cba367c47c8688946336c46c686351b7e36dc6cb8d9f031626ac3588dba91c31ffc13688e090d3197452546fd83da0d5c2ba8689121e36ca344c5931b7100166d5800503db163c6da400586ae00146c68db102aa07b41fc8a5a83db1b8c5c88b8d1b6e365c0c586b11b76110c7a98b7b03d90ca60c586b082ab196c2a240059522291454883570cb636c46c68155000a18d451840059b620d5c32d8a911b1a05541948589126e1d1437e8005150e2902002c6170d12001237ec58f1b3637242068a388653196c49b8489065105f632d817c8c6b122437e41558bae26bc2b985c102aa163c6d74155946a0eac6da81551b2e062c43486351b712a466d983570a5236dc6d58db1150f0eac0544885839a2a1a358c3ab110a110435890190e1e089c54f43f987f20012543c95b1ef6294237bc5771f8a11942a586f714cd2a0e2438438950311bc7fe4a7f8cca118c7cb88630902121c278855b0b4a0e1c1b34a718afe2492537c57f16b129962bf8b72948f1404523830894bf15f432c892494b3196402748f98b9623e2525c575124929262be8924948b163c6e0440d83160eac2064699844e1a621fcc66307f129060058da687f30b2c1fc8222881b24fc2068391088212dc61b4a3d85320ba251cc00b1b4928d62c78dc89463002c6ce48498b0e06bc3fa89e88c1318242df88488d27093c182846f0d2527360c385668eef224c3bb81988b5f0a643ff4007939a001c0d285af0fe916b63a483088a93161c329824f08de25bc34a448b8cbe205c3c6437d82d211bc229837d06f63ff4533876f0a2a17a40968549091625ea29bc5370b590ea61218407075128ae4b781f1153d0f8628a83e091f3002c2b946fd8c2a218c49e826d185212ec47c45ad8d720c5437e85ad18dd223638b8ae289731d1425c84ab111925ce1d18bf312e5206e218881a944b01b472145f38be6036a511c33906820b4a510c2ed05a527be2c98eaa92f3197421e847d126123e62f38ae2911b1adc44686be8fab256c7bd89788dd7170c37547a38f46303230cc65d0c32135c21e464d978a207a1cec5c9073a16ae1fa864c83e30bcc0f8436588321d9209ec58308c216ac09e83648abb1c24231813d06cd02b62bf85c3022e157405686048f4b116c47c8463144227bc3d2842508361f541b44a2188aa116c30a842b177e04f450cc56d06d123e627283b30c2a23e45df4a178b862f5a50ac6050c0202b617e80ac8e13118c384836c8c972f943b2864a8e27132c3894a0b981a04ec1f949ff8b920e841d183f5079527e62b8862c93eb161c5b447ad88c61eb24f9c5090a1e10e244ec61510c6136c44e49f18cca103a373c4210dcd27be22a83ca93cf0b7c39a82f913d1244e6b98d7b0e2235da153c2a71ca6244c6cb42a793ce0a9c1568eb093cf367c1548dbe93c31c0c17a81c093bf3bf40708ef893bb118c21c49db887e10e432b871685e30f244be82f0854f0aac1538e7a9043128441049238402248a0f5c66503d6103a13fc12d0d0a18620f5c9b905620af40f5827e93873c9c79187111e49146609689c30a3215e41c3451988b614624e1c45b1385276609384ed0c8e18b247ac3c511e927360d289e881531e442448441015224c24a6c8151299252632e86fa82b3054c4db41579292055c4e681591c49275e2ca8e8a93ab0ed44ea498d80d2370a2dcc56f0b710f2e26b898c87830f2c1e0812c93ab3e2455e49d180163ae24e7c58f1d1127360a981569397163c76f49638de6049a477c5931e7522e61d389b0910b25bc4428a66914b0eac2f2440d86ba40643fd82271ea2274408542e9848e310a075c40d05d203aa393c4a118d1005e32a87270d21005610088b880230044452801512c50046008801711dd272615e8126863715b433182c1203e042c18d8689145113be2aa861b09dd1c1e3838cee938f33644e0c59519ed26fe0c5892a925301ac66747078b1a163c66e43e78102283a022c045024d06460c88cf10aea33ba144c56f087a15f42bb822307ce0a22358cf53075624a2266c663044a1c2c38385c715a9) (ReplayFast.packedGroup 6 0xa040ba87cd0f8a1e045bd8f631ee616540748ecf15a2122476c4281856a002c0368053050226bc2c98eec8503014c7734229856a014c00180050452337c46d828084530ad40298003000a01b4005822906b2014c0018005099a3b3c0298003000a13341b081871972054c09143599cde26bc56a42299cda002c266877a82470eb4091813081d306241d68bb9026a007c1ae835909ee08b411480e9092a1e9c22844cd89ce26bc266480f8b263b5215ac58f101e0ad4753480f856a014c0018005059a1ffc095439d8b1e3ba215ac053000600141ce82b5101e2bb45018361059e3aa445f81870b8e196c50f850b0d623a72285c5c70cb61d1448f850a94070ad46938aed101e0ad41ce8a030b8e3aa47298ea5135a19844d787cd143e0b8474e4a0395da171c40782b5073a3aa47298aa3135a196c50f87cd1d3a2dec7b18a0295672acc7524aed856a27ba551cea91ca6056c757480f856a27bc2ba880f0cb62d624d9cf5b071d203e15a88be899b0b3c1a88b1b06c10ad615a8053000600143b1867e856b014c001800510ba089c15a82cd119613344078e6f039a1ddc77b480f8cc6000c029800510ba0b34266880f0b8e089c4d981cd0eee2a8c514874515af16547874aa385d2019c6b949b38cc6171c0298003000a0b3442e88cb136628a43a288cb149b165473c49b385d2252e0338d64901f014c00282cd0ffe014c002885d044e203c0e685930eee16547a2480f919626ca3bbcf7f12b513362ba89910ffe28da15acad109ce031c42e9017059a1b94266828304ae1cac15a405580aa1dda1cec0530006001475182cd0ffe1cda001c003073a014c05a80691a4e18d433f47f38a9622c414482e9048e203a382c0651a150c6e2bf86fa8007000c1ce805300d20c6c064831b016a1fca18dc069016a1c144a585930636293252dc227053204cc7bd8178863726bc330827d11ba0c6c74e8ea90f530eac05488be8637054c18d86350f52165476c8f0f081a26dc73c81f5138d2936755863514a5252e03480b51d4618d439bc5951de11c1603480b5196218d4061c5951985000e00180630fa9000e034839d000615e44d787368007014c1ce87050cc2000c03180c280070e740318002891b171c3a2848d089d24e62c78d7e8fe718d409547d58b1e35c23cdc0631ad11cde031872d8b2635d2001c0031ad1030e6b58d651ad210346b9827d1aea0fc4061470580c635b22a2c7f301090b1627682c5024d142e3a2865b0b8e157c382850b0e6d03262c78ea6818b196c13e40c3839a03247c5803f018603147bb40c98f8e203406487ce873b01ac699806b0a8a1cb41fc839c819303241c9439d9dee39bc4d6818b07391516035866f00d2151475246c98b263cca337c58f1de917fe51482228b9b165478c454d80d63b3a250c5951a050056449801515310d5e2c78f1e864b01ac172c0631add014e1a4805285bb16546f940758b2637ba029c07500a637a2168c5931df101d61a4805305ba0b4403a85cd00161b2203ac0751a1e2b64695407580ea0b9449c8ad907923a7a172c5cd1b5a04ec0f6407586ae07343718db31272252c56c83a71d76062c4ad87cd0f8a2dec7b9883b06ba0d6409a85e500ea1254172866f06490d5e2a68ad90a42395a168c05306ae17fc49c84e9110e0b44250800b00a61734364cfc512c9186e0c981230d911286274888712720b4456c85cd1d3e12842bc8fc50b2a3afa2ffc34900a60b741ab85ff0b9a002c7e28a7d1b8d17fe2e683491b4636b42c78a4d1b8115366d1861b1b310d5e029835709d2221c49c82d106aa163c77a85ff12c90e262c98ebc86af0b741c485cd00163f141ab438985ba014c6cf8db3119e0dca029c06d0f362b646ee854d0f360e240298ad912961f5243fc58f15511f5642f806d1a4e3aa475381cd0fa90e262908ad912720f241d384e9071112d61ac835d06de110425a405395b216542c9806d1d56014c757485f80da32c21c4ce651956394c0a9885f1aca03bc06a808d10b20e243ef45219272148401383608f372bb443f8ad714b634340e6879b1b6e062c4ad87c51ee6294464f479b8b26198c6dc827d15461e6c6da4ad780da2b5a2a6caf115b215344b54af18a9a2bb643f8d8c95cf164c571c06d1d552b762c98cbe95ab164c73a497380da394a3c4c58f1a9d17fe49c8887082a13a42e68fc50aea0fa44b9854f06160ffa2a6c06d0bfe221c1f58ad90a9a1e2472945ff8bfe21fc2e68d9f0cc6163c50f8db48bff01b443f85ff1b562b6474e45ff90fe17fc56a888715b20fac3c4ccb11a4e338c0a98043039a30543c4803c95ab367c3318ccd1a1a327c2c781531b6a164c4db8ad48bff21fc56b8ad91ca615362748939059e0d441b080db0bfe043c2a64ad989d2405c166809901b52b5e6cb861b1b3d2b566db827d1b7121fe214887e80a7169c2e6845300a52aee1f5803c95630e9c1d14aa38932169a43fc2dd00d637a2268c6631741014e029887f09a12a460c58170950306240b84a69839a05c606587ff044e0a6409a8f7b02e1299e2208c3685bb01ac16e469f8d3e0602522c5950b26163c79f49ad839a256a09dc3c9172e0e8c2bc813b06d11c9639282568943163c75c42dd8b260b741a484a11a6525962ca8efc89431284737861b0e59128625089870e5b01a475244a1839a)) (q (ReplayFast.packedGroup 6 0xc2c28889988dbb1b7454c4945928a2772410c57910412dbe2208afa96cb05ec06d4b618cd624f649e897896bf0f1c50c4a8d8ada15c437d495391d2254c5464b5d9ca6160c2318ead06fa3aa40c586231ca63ac46cf82a7098a28d257dc7df15f620a25adc5c902752d2e2c68e70907b18f42df85670fea3dc41f0883d0aa60c7a572c0a303123df2311c0ef07fa188a083c6571696041a3cdcbf50a5e2b92258c4b1070d165e3cd8d9e876f165c1db4b57905212b442c4b5583163c2a472c0671ad91c96472894c803300ec392801896a7236c1a48004968f0eb448644058cae101228cc5410a311bae0c585e48c9f1bac327811696770f6c5a34b0980da398a581cd6500ca394a10fc21f201916d62da85b6958701b47574ab5956a2b0a43ac711104903ee07d8c368e4b037458142f985f21c92291c5d110ea148c1784a118cca0b242b4809915fd1ade25586b68bf70b242fd8bc11611188e23186231ee121d617884e503c9148e2e28a1310ea139440f85231422035429c83fe93b7174417849318ba2276a410c65d09f211540cf893109b614642a3c3d30a8d067e2428821033d276e272897891a7118c389837f11a6135c4af8b3a85e3139443a881f17e60ffc2a785390a6a0bc406a83e901de276a133c267024d2d46136856905692d3e57b8c2117b52d3632c88cc8c77174419a834103ce257204bc79d012e22c222bc65708ae18ea5a5c47d087d193627280ef1756035429c809b068a19322d9c3810b650a762e1829c90430dec4104b49896e1242279c3c709e503b62d480ec8b07160c32b86fa968f11bc4cd476d8eda01940368d56968b1a0c2a0837b0e2604b41e5848713b92866231899a898f0f240778907098e15ac5cb8425143104f61e3871302792d0e0338d5496831b0c276404589da011259ec3c113fd1fe6244826d0ff12cee60680f9112e23d249ec3cb0fe7116430c413d827a1d9206fc7f301bd0f663328489127a10fa079c3d901e50f8631e83e10acd2cde0d58566966b0adc0bf47878f0e00f2599c18902ed2c9e707858d1c1529ee53d8f2f0b1e391a505ca0b164d2cc62268c6a8093062c0244a0b8b22282c725431f8a020c7c44f48c191821fb43014b2f83461a7c7ca43e787ce2b7a1f0c3e10c052cb61248126965301a46d84b279c9a162c7274b2389ca2342590c58f1dc9087e10f8b7c963b1ef459b4213845a084a2dac69d0b6905ae7f9816b189d035e06b8224911b18544468862963716542c78f429633195c2328694962f0514638814695bf051456f8146962b09247fb4b1388ca20a2579c1b1023908be2ca822e914b1c44452449f85920cf424f897515e529262e588cc9417162c2c68e4e909b089c0004037909a0ec455e8037151d276632b8a488973197425c843a8bbf1c441d885de814f18540538862931318f42df857b0ace18040da87328a6f15c429b449b8b9627621bcc49b06f10a26329898881bf0a2406f44b98cb612e24f3ca0b06d102b61e380ac933f0ac44cf49958a0a26524c1c3411305260632f89808e3f0cdc38f45258522149228ac51513cd0bc627282f09327170c4c9481b8a0e206a31ac6e10c691936272864c8dd70f1c3754713878a1c4a588c5d111a101862e0806087cf0bdc1f3428b83fa0a2a1adc65f06b5000e0948002808f0a4c02342178506085a4c4c57b13111a562c28694961f1134585c71101212c2612b82f5112923362b488cd062e2bda583c92b031606240c8472185520624390472f8aa61cba2ffc6630bfd05f60be890e960b018c0024b0180c62bf62ca8d7895e3018c6c14aed859e0012551c58f1cd52a262c78edc94070a540cc49c180da25924d9c189075a406249cc0651ad9247e1d389b2904701b475147a7921a1f1215ac06b000904267a889ac81d30dec2b5400381d20ad40298003000a04242ca806d00160194140865b0ef62b4437d83588ef701b433742819dfa1f946bc410980da15e42ca80650212196c2d385931df223746ba41979dee23746b941099dfa35e433088dc81d303a4697819700a6000c00282b501d204240328d0b023234ca084c1970502014c0018005056a03a4698877b199234cc0c483ad06e2208c22081091a751dee15a80e90e090a060748053000600140cb8d2311b634ca0cbc06d05690426116901881d303a408480530006001415a8197050201b40328d6b02323b3a140c2b50b2a01940298003000a0a04568811906b312246bc428180ca01b40e68d6f050226b43bb87cd044e2dec5448828850316540368ef71dfa002c2e08fc4832f065c03680651dce046449c419780da01940cb89ad03161f147b98a510502326a0cbc065032e0a0608c8ee6832f36042948d7c8213014c0018005056a065c08488db091d04260298003000a0ad40748197021201946b1410981de01b40848e68832f03a415a80530006001414083590b9e0b3c1a8836116c2065c3f588db030e01b4032877b14a2236c65c477b8f722dec6b78aff063a049c0578ef715121f7a1acc06d00ca0d62266c15d08a3043c57f43599aca03bc0848e6e8503014c001800501d20ad403680650502236c77342819ace046473e410982122b42074c2b500ca03a2114c58f19f503a615a80e900da014c001800519da2b4424489c081d308a40e682b500a6000c002818900da) (ReplayFast.packedGroup 6 0x1b476341b5836a1c043f0478f96523a8a380c1b5091604aa349c3d106f61c020dac1b50b0e39bc0358d9712e60b7e25782430f86051c10e8269035d06d602381b50b0e170c1e3889b03ad011e30483d708de0c140b489e3046a093c34982df008d06d60da84af07ae1e3c16883d7095e2b9c3c7c5870b7e09f431e89891092199c1d3833509ea1d2c39983eb0612180c0e3818714aa1e3a0dac4af0b0e122c1218147036a06bc134821d06221f0c6378309146d21be1df82a510de0dec26c49539dee254c4cbc06d1d51254e2458ad69247163c2c98f3c902f090c40b467f80da3b02073c0e70cfe01d2402c587067a090c4028ab8902f205c1114921855223a2402c525162d19fe6998aab091619fa3e1c243057e0d4a073c80501ce04aa1c1c30513c61f0c1008382900b039c40280749143163c784480589161f8228ac9731cdd06ee2c78e9081cf01d42ea851501ce06ea0e9c5c9143d06ee0dd81cb0cce00cc51b41cb8b0e12bc1d441bb83762932073c0750376039c0e9880500da0b442c389a5095e072c44c8b28900b06ec07381d30e6301b473741d38916074c2c98eab03963acc2c389a5091612bc0e588991141074e2458e5281032da44ce81a302be02043df40e7900a175428a848b095e06ec2c3838b0b26074c0368e6f1df632e477c89a50e220d343988ced0762010c44c80e7145e23f402d8ac0913313b42e5830d030a16c60cd85498586049a117c08115bd074e2c38e5319623a9475589a5097e0d3467183b100860e44405877d061a061c00e41cb895e161c4d284ed0b96072c0e983bf0b420fdc31841bb8a9204ac11785d5113214540dd89208a2b11bc0b489e3046a093c197c5b10a2a0cba490c549123d22662a4822f039a05bc2c385d50486140c57c8147029e061c2ca81750f8e1ef40a68259044208742b8829912460d4c09d82bf1e563ca47908db1098628c22a4c48b0a9208bc40281bb8376073415481790f8e3e2c2c9806d1df63b9c77c8a311132172425b8cb919da010c4a98aa7007906ee0e68ea31d5a1c442c98eab11321724671818f157a1f1441d85e5074e06ea402c48b0df90e6e0a1815f163d08be1cd822f0fc321fc337439b873625941cd822f0f9701b445f439b895e15243f087cb045e07340b78efb1d4a1c440348b83055236cc3e28a31107612dc4328ced01de214c06a810f14420e6a3f0c54900da1f2c25f822f039a29747568a31053232c41c582e319c603cc5cc47cb845e1bf677f86c180da3ac2117c1cd0b0e122c1218503028e2ae40c3814f02ea164c3e387cd0f9616543de8f6310c2053412c8221043a15c414c891f0d8208bc37e8a7a8d830a6412184af06a61b0415f83150fc20fac3188dcd00d63ce23f0cf77100a1f8248fc5951e390eee1dd8c0681e7156c07947a587921e92470c65f133d0d4e25783529187291450547c3849e265a257c1611629011e25780468f3f01d42ff8e7b195639bc397c153097e032c3ff8e77044e0a6447081328bff0734548407580ea34422a1c4431ebd01d603a87c31bd10f6e2a7872e80eb01d46e943d78afe0f5a03acb4307b601d44b582e9059a298a03ac07512d619642a18dd71492298a2a1c79d04b20ba414c82470cf6163c2ca814f1bd637cc368896f153e06640f844d1839a0b8a1edc3db0f3e01b46ee88cb14c50f6e268896a864f0c9c1ed80ef00562bcc4d344d192422d0c6f8879f0cc6171c0298de71186163c2ca8deb1be6287c268835b0e8a378409384430c8a01ac22785431b1a02ac1f585ff123e159a2ffc2cd0bfd1e7e3cf858f0b2a37c46fa89211bd637cc25f8b9b1bc2110c6358cd3088601ac03680671ebe04946c68ddd1aaa37b41d380ef0cbe0d6c2b38ba192fe0d0a5cdc79f1bea12fc2ca8df30b1e37ac4908df10af201b46ee87ff1802228c14c8dd71bda28c651887ce971f2e3c6004b9990a62d2c57f4b6f9f1e21921ebc3d708d60db23c5c78b16dd1e7e0368b9b173216542c78df11bea379c6eb8de1124237746f980e10f3e1c443ff80cb0532089c3e78ab710621f125cecabd1f1e18da5cdc06d0b2a379c4908ddd0eba37cc2bc80e0973316546f38ddd1be6245c5314aed839a2e0a54bca9703311e2e15b878a898312dc2608aed0abd2e5e32f88cc93a7197c50f489187ee18f42ba85c90332224c25788910782274c4c943c58a62227a1dfc3bf078a1b7e26c86df025918662e4865d0ae62e5c30c8561077e27fa5cbc45506c627fa469c97d11a515064f38541077e23d41e58b9587ee3ea25c9c63d01592e263308a64858b173c16247c3970e2e246ee89210f86375c5c8c65d11f12e3e1ad8512971b154c20b831e9717140418483f714c21d3a3e1c921170e1f0c2d38b89001637723e1c7c31bda374c5c38df50b1e37ac5c48ddd05521f3c3e584890922218425b86f10bee1ce44bd8df08d4f169c2e384e30d4e144433e830a9713233c5c347c3970e19742ea87c316b12e1e16e8dd2970b172459143bb90c60eec3524b8199e206445ac4b7f831635ca5bcc8cf1db12dde420863692b73d444ad4b75844e0a643124b4b8a6613aa327cb4b1cf1015602a8a46822f045c1b2864e8a231d14330851108792dce1ed84fb13351e1e72b84431cbd1dbe3c383928d1f1b4432b868f0ede11725b8c3b303a12666486880a8a23))) (q (q (ReplayFast.packedGroup 6 0x3360d7896280f70cd412683528063198c40b402189da18c2003c0210062161c4a4812b004200c45f080070b0e2a341a58463021a10741d387d91292146424389dd096e136c153807b072220543b58595149a1f3c69e407b804200c45f080070792161c3ec878e800f00840188587129204ac0108463006204345f0841d023e001c06684af08c604345f0841d0b0e1f644a48583151a0f5c07386df0d5a078c09d825d00f603e40498113064504ee2c38849035e22bc0a140078042118c018810d17c2107408f8583151a001c066c0cd07ca145c04a8084800f161c003411f88c61c4c4be80f9168a06d2018c0310042251c2bc81dc819b1eb4384841d048100c6010858308c600c450c837d07a2047c09d81b5070e0a7c03880851756128c19f80cd014104ee01080310636197409d425d89b62a0a120c70917ce2772018c02100620776120812a836b118c25887ad06d60d9c2b784a71f2d00c603a80310042160c23186830af23ff41bd8949074e2b5c0ee84870a321b7c19581b50a2e022c11385630e2217320eec0210b0600c403a8b4508c615e44a48ad703ba3ff4341837b13e60f945ae8595149a3c644d58f1c83bb1f847364031804200c44a385550af2234c53f4031806204ac12080208397002c7534031804215e44a48031027728dc073c68306f60f5c36f84631ffa2a3431e860713ba1dcc1e240318042234c03a84631ffa0e9c2bc894915ae165469e8cc31d5e186c4e380690c460012010c0210252039c01882e71dee072c010812901ce248c01081cb0062161c1a688050275072e018802105ce07740108031039604a407386c91d7612bc2c389a5113226320eec03100420b9c0188021039604ee09480e7132d04c60cd86f280430084098866e804304c401080310b5201d42e885790276279c1d38cb91dee34cc30d8cec826304c4010803100ea07742d4887f0af2279c1d3806d19623aa4671861b1a4d07762e883c912be0e8c263879a8263008401885a90262077431d849704ba01ac49b44978ba20f244af83a313ce2fd4297850d09dd04c60ee803100421744098425d8ba22d3a0eec03100ea00840ee825c871301ac0f6425d825601ac48b81ec83bb16a42e8857913a62d6c4f383a70c1a07742ca8ad7138e186c4b941dd8c1a16543cf41b5998a3c4469f861b19f1008601082d1036a008457341b5836a008460941b580620084098857116a228da098c9d3146d0086010866f0262008443f4131806204c4010812a8263172c5cb82b4804304c401085e912c904c60108031006619642f487ca810f02bc04440218042021c77340ed8a0214ec18440e98d261b7a043c021006215e42e580751dfe34cc65c8153010e3a94200813300d21ee43db80050f0220e40748ef707ae18f45b98a130e66180c3008ced030e22e2074cea508023bec6998711121619dc3c58cec810f30044b240218062021c0108822810f00c401980210cce15e42e5808707ae1a4c31e86df0e9216b4035889f000a14bc29e8a1301b61ccc404408780ea00c401086fd10be054c0358005010e01b46938ea919c60ec430d4087897e15e40fa80ef163e061c09887b91ec60e441d380e906d100862e5806b000a2bdc16481dd03b6060c3618021024e245404c8564806300c40da80870b5e1452043c0310afe021c1e386f503ae266c11a8a1706ca0e1c0438031078e08d42d780ed00ea2e4c57388ef092e0e22043c08704ba19ba24bc59319fe125c572425d84ba021c168425d8b5e14ac01840878cf216bc0188087110615fc2df825d0255220e0368932810f16bc33c8075010e22842c78f051d4e1c846774087810e00c233cc5af00622b9c295c69307ae1b7c2bf85bf04fa18f44418b3b118214ec18486510a56066433c8bf90c05230631e85bf09ea1404055852b152d220e31e827d0b7e15fc5b986670b5a19445fc88c08b5f16bc60980310b5e15fc451812a8b5f00c426e85af053a2e4c51b45af8b5e2b5401885af0afe228c52645af8b5e00c42bf872f8b263be445189648b5f00c403a80870b5e2b740a9859319e6062460a8b671a7116be2bf88a30186054c2ca89c71a7a06245b38c14810f0c9c15a4031806204a40738952806300c428a8031110a00c42d785790b2629340708e74806316bc03a858f0b2600c456b8f011e223c2c2f4857916b603847868cf10e423aa2018c58f0b5e01d401880870256304c4508ea70b9226ac4418f04810f01d42d780310b2a1cbc77e8eff1d4a17a420080868e5f01d42d780310b2a1cbc2f48ac28e5f01d42d7872f0063062c2c7898900621ed45288cba80633d444d68030931315e42c985950f3e062c52887b51ea226b44b9cd3d01c234e23cfccc301c232fa2d7c5af0f3e22162c78e708f3f16bc03a858f02563c0477a8cbb0316054c495806d05321ffc75345af8b5e14542d780750b2a1e7c754806d1ded1e7e0c5872f046a17a41d38f1d1d5e3bc44d18efc8e5f062c3978a510f6a3d44500879e8fc33a8c77989ab1ddd1e7e69d8d27135634fa397ccc1196226ac66245af89ba16bc03a8a4d1ce639ec7378e6d0e5e32aa2d7c59500ea16bc65e8f0f1a6e054c0e687ff14b6032a2d7c075031616bc6988885196d16be03a85950f3e324c69e81530b5e26fa3cfc075031616544d687c51ee629443cf8cc28e03) (ReplayFast.packedGroup 6 0xaa4034861f08e63702224c007002e02ec12783570b2a3b3c1b3830501ee06dc2c2834d030e0a2477f8f211e6a0aa403483ab1b8e11cc30f43679cde0d5e05d830501ee06dc2c2834d030e093c00b80070b1e16541b3844900da3ad47638ea11d820eac54584a305320d5c6d24449817603dc2c7859506ce005c18281b70b0a0d340c3824f000e0a240368ecb1d923a7475b83ab1516128c14c83571b510d9e1b38e7083ef2c5c34a829303ed0d9e00b8305036e093c14487ae86af20a41f28aff08da2d2a07bc0bb01ee0d5c7378ea5060a061c1278017000e3b3c77f82a902ee1f145a38cec86af03dc05d8305030e093c0038449097e01b474e8ce317720eb44cc40f78176208c1ab8305049e005c2ca8f21153e25bc14485eb0cf902ee00b80bb01ee15bc2bd836704860884111830f08960b5c1a0833f091b06cc445444b848615bc209c221012621621b3c0f70af60d9c2c789d086cf005c07b85810af60d9c209858f0e02112c0058ec4889712fc2a1867e882703dc2bd80070b1e3b421b3c0f70af60e72114c82910b212b423885070a1e0f940d989a681ef02ec11480f7058a2594162848d0b9a090c1cb82c506ce12fc2a18ad686cf16541218397002e2c6c7a3854300d612dc6e787c310a503de2478efb091e3a9411484130942123c22580bb069a005c2c984b9036e0e5c03b8a0d06ce03bc1f289a711be03dc25b83a7120a081c2758391024e14c440a871f0ed61b1c5768d4486cf02ec11484130896123c25084b9072e06dc2c78593002e01a46e283671b8112e6154834d002e01a46d983e5096e3bdc258c3ab0bee204c1c844a19dce123e22580bb0452208c247806d1d59125e7b18102891f12fc24781b714ba269c1d38124891f01b425f85431d51112e22480171dfd112600b86c0882708a422482c50896275c05d8243072e104c25f85951d26150c74c444b889611267378449045202ec00b851f091e06dc1cb858f0b2601b472c8e5d152a0d4a247c4bf00da1e1c7af8e5a88e712dc1f24449802e3a3400b8b0887cb03bc5cf8852869b09340d9814684531654003834d058a3b620ddc00713d905b60db8367072d02ee00b8007017606ec0b68229050215ec09483e50b1e1b321f2c3e5097e04942c78f0487cb005c45042298af608a42bd83570af6160400b81290b1e240c48489c308860ed4354863682db001c00b80bb037615ec1f289cb0af6001c0b6858f19d105b62bd80170252001c590858f1dc621e41d88711020605b443243e58af6001c54441bb8af62a8c4e7857b07ca0a042bd81bb097e04942c78b2a87cb163c73f40bb81760b141f2844908e6123c2508243028e061c16283ad092d128e15684c50c3d125e48687c5140216546a3447388e6123c1f280bb058a005c24b84a30b2a341a251c4bf058a150c2ca87071a0a0b7c49444978b2a3422239c48f07ca02ec1218147030e0eb423982c5002e247a247c0bb091b0b1439b444981760b144eb844907ca02ec162848d0b2a3382246c243028e061c1d6844b08e712fc4cc8bb888970b1400b85951d35112605d82c50827165474243e58176001c16283c58b2a3b6205dc0bb1d5a02ec1a68ea51d46338c221801718d612fc758418d897e31aa05dc0bb00da3bea05dc06d19da0d34398806d1dce005c0378eff05520eb461a8c311a6619bc0e68aed0b322dac3e387cd07de0fb47c5878116f63d8c1ae8a3b1772112c22487f1105a3e744018377008626c401d801b031a02ea1becf8b15750d9e2df83538c7a1fd21a6c0071d3a001c247432b876a063c3d388e8861318d476c42cb875a02a200bc0170596138c2a584e30cc225c4239857b1826144409542cb8596005c3ec857b0a06304c195812a85970b2c2bd830901910cae24484b88613002c165c0170cc2001c2c989af08e628cc76a8f0b0756164c2ca80a91e29097651c8abc8483119448d41e3875a1fa45dc407b80d2365a00bc07b11e215ec00b875914f501ee00b807b1d49005e0f1801705962b82062c57b1d4d005e2c985950b1e01ec0038ea71d5e3aac062801683c701ec003858f0b2a164c19181e3048623c442e857b12c1078e7538eaf1d5615ec32d89a10e8a171c75180170612227c0e381dd07d609743864017895e15ec00b81e303ba01ac22782411b3d0c8e2c78e53149a22ec738431b91261a740cc42c584862602140c3ab075a0642137c71b11d62b1456481e482271c9c238407b8ef615ec03d89a5095e04c454d82c5146d01ee03d84fd000e01ec4e0801793c6057c1278655095e15ec3688113002e1d145b18126822719544b786d108d2005c093874712f61ae413785b280f715ec03d89a1138101ee089820d00da34cc7378ee7039a165477e874500f6227c18483eb03ba157c12ec4b70ee62734209415d8af606bc37981de80f7171c257857b0e8a078c03d81dd089e1234318864507f6057429a8fb709750906322815c83c71d1432d85c71452142c0a341dd895e15ec1888353051625440a1411f895e15ec19d839a800f001c001811f0fca161c33088dd0ead047e003800300ea047c0038587006216542c981b59d56169c757411f823e161c003806f0b2a01b4140413b80d21a2208fc0070b0e169c089c06d05a104360d684cd0675039e32a80e708de1a52073c58708de05a44f1824f15b5)) (q (ReplayFast.packedGroup 6 0x1b8452640fb801209ac2c38001047a03ec18481a313ea3e5410387be861309ac18483ba84d700241f7826b027e27c40d18c2f0e7a08e415e84ed1306079a135c19f07de00241358a4c87df0fbc1dd81a310a10fbe281866500122234243848107de0eec09f81a3047a1fbc07d88d5005d0fbe1cb81b7069e08f407d802e877718d40cf8a4c861319942c387a509f109ae1a4850318560fbc13587ff05ae08f40e5426b8cca0cd4135830901f6301c11283bb08fe1e641a2853717ea0e821f7c57b002e0f621acc26b06b103ee60e80fa8753206c35b847a874b1dd430a43538ba615ca184c26b090a0eea0f6c26b0e9627920cfc1ed0612067c0008239047a26bc6098a370a3609da0cfc1ed0612199427c87a506a600242ca858f03da000411e82390612199427c85730f4a05bc30485d3033e09dc33280630c6a36f41cdc26906b1067e6bc8d7104ee067c135874b12690c260f686650ae60c242e4838686b30afc112430983da0c244d783868613002428181ed0002089c2ca8665070e17b41ac8308870f0f6451b435986b20d9631a8ad686b316541b28d6d06b2029a1b2c5950c6a1cdc78e8b0f1e3107b62c780090af604ac6098d7106a617bc03181ec86a718d4095432380122aca0efcaa5189d057628084f502ba0d1c0ef431b80ce3a920ebc3c70dea2e4c0eb836d070e0d9450b425b80ca332a120c00911ad02ee2e183a509be0c7a004c0bb0012090c3ec857b019604aa0e5c34105de222a09dc36701de0ea4597413996de2482040c4a11cd9005e2e48b24801300242bd858f0395002605d80090b2a164c137804b095e005a025ceaf02423aaa00bc009002e02ec12d81390636090413781310102012c09d431b817609bc00b81a50b8a21a40a38353146d04ee2ca80bb1a7a04ec08f426f82560484609404b8482002412d80bb002e269422e81390b2a001c09880590096203c76c85cb023d012e00383e30b2a02ec00b813b023e1cdc4e38ad71e3a3c6466183ad0086012a09dc5cb02750906004825b134a02ec00b85d10772231c32e819b0b4228dc120812684b7269405d800705ce112444c880f13b611ca040c1a3069602043df8571087a10ec286874c8483295c2e884ed0ae6008415c83f507ee0c4c1148437086602542a283f28453028405889ff13e604b20ddc48702220282004c0bb002e001c0048595101e39946978edb1d3a3b64154822f121e3b5c769807b84521242004c0bb002e002403d83230b2a164c2c78eaf1d560a9c6938ea70cba047c48785c90f9e3aa451c8ea28273119418289e30a9622c4120865702720bec2968c110a1a2a7413784f080f7002400b82a700f601a40f6407b8b26165403d8069017636f46868db90cba047c5ac87cf0b9236dc3b5894d1b61047e32e8ad28013002406480bb002e002408f835707ca139425b8b190b1e0e74450812b18263c1473882a90962243c780411f8176002400b81bb0b1e0e7409582cb19dd002605d8017045e00241cd811f069a0f940db84b7021e2bfc14c8315061e165412d8e791a7a3c6478e8a3115ad096e32e84890d7d002605d822f002e06ec2468009064616542478eaf1a4e338c487865d039a09747544009895e02ec00b848f0942165412d83ad0152330c0048d3c84b7271c48780a900f30eac6784009839a16541d6804305c602a456b8f1d189a0c6c1548aed029e2dac3e387cd0cf60fbc1f687790f022dec12d8009003601e41ae44a1949a0b2c66f448f8e6e39b465b8d3119d6243c0e680430c523baa246c017017606ec239c593146628dc1658cf2845f1194127861d116106ee2728bab045e264c0dd8ba513fe16ac236c75305e3145c144c09b01a908be27284870a7210e42f980db01aa0c3c47641bb89ca0bc42b8843f087a026c11780d48177163c1448595037602ec19e837d0af60e22144c46d0b1e04a414486cc88db0a2405d89a50b1e164c7528ef91dea12bc44c8260810f0924043437d848604fc1be44498346269c46f8b1f040e1b9c0a1856d03010ea627680f682ff066c0a181fd02fd04fe4ce81a30ada15bc2bd813f03022bbc110437d867a0ea4124852502890d9e0d082b711290a262c782890af62aa2144c0bb14ba26942c78ae7113212bc55440f7830a16c40c040bb817603dc2c7859503773bd445d8efc81ef02ec10683230b2a090c3ac812b1a7a15ec57c81cd00d6051c0a78dbd030e1f0c500821d163a1f1a05dc00701ee3b3c07b80bb1d4a164c2ca858f1cde04a43668ef51dfa3be45428efb002e3bfc15484af1a6607343e787c71f1632e40348db3037633b4137834d07ca3bdc114c4b7146106ee69980430c5200f477b83eb0a0213d40ae40f7837616542c780bb002e03dc127806d1d4e0d9c75740f78b2616542c780bb002e001c0368e5301ee3a9c757857b069a3aac2e4806b1b3e08a400680ef07ca047c38f89050e9618c207bc01719623a9c6718d271d5615ec2578043039a18a475480f7028e061c0d78a0109ea0df43e340f78c7a17242bd87f5026e03dc0d741f7849e278c18285850ca60a240fb436794f20a221abc341067e093424640f7912213d205dc0bb0a0602ec1278305002e03dc0db83570b1e16541b38eb905123afa1b3c007002e02ec1ab858f1d9e0d9c18280f7036e16141a6818708923bdc78f8f310756) (q (ReplayFast.packedGroup 6 0x6d603287d4834b01e400489391d4505860b0808100f200240da8afd034a1f520dac0810b2a163c032807900123abc75381a59042057a0b6c09d0123163c2c9859500f202447578ea71d563a742bd816d150e3aa209cc5c10cc22ce2040c0810b2a164c09c8581001201943968afd121e235a09cc58100f200247578d691d56243c18d408182c2020409c819780121cb457e87d50b8e047a09cc0810b26163c03c859500ca024207dc0650e59024606281b48103058404880fb0102399207dc079001203ec0cb893904b601944898d7b027235ca0cbc0791d46338c1658e9c8123024421481618012235c04ec07906450246048807900122c0a048c07901223bfc77d8ef719da3a9405c8ee6812301e407d8009013a02420afc59700ca0dd207dc5951d5e3c7456b89c70e6e3c6405cc71102710276004865d013a019438281971ada32642688cca813b01e47518cb119c63aa42688d268123024438189e103bd02462c389e915722c5c19f8acc80f3140c0488079017203ea048c09100f203ec18b841f0a06027205cc9eb04ee02e204ec07913d603ec13b809d0173057c05c812682bf15ec0af8143040a16d20a0c57b02be2614322869d0b6d0276048809d00120c946d940fb813a002413540b9858209a442140918ec601e603c82450cb2024407d83ef017206940a08c17188605844e440b980f203ec04883ef048a161432c82a118860af41588127175e1b640f880b881f701e4048824504e6310c15880cb048a310c15085850cb2262c0f887350ab2176a03cc091013a00240e08079034a17140ea839f04ba0dec07d8289089103ee04881c100f209741bd8009051203ea1bdc5810b8a069431e89ba84bb02440e080790b8a06941cf809d0b1e0e2477a41c18122174404e812903820972135c58f04d63bd207dc58f0b2a027421b82d080f31654048809d00120d641bd83d1086603ec2bd8449145e209c03c8f911de111265178ced1df63b9c5988d6e81f703ec2c78af11b8110ce048837b08650f4604e80910b2a163c1bd83d1086e172c0e044378b960eee1dd8ef487a30f44168437b80120d642c98595013a127c1b3837b0b9621ec79c80671b150dee1bd839e8867164c04e85cb1df2107e0358593001227ea1e8c06b0d110eee77e89d31d9d0e9625f892c873f0b240c1437b95ee066c18e81270dda098c48a4359834625d41ac856d0aaa1f440c0813f13060eea1acc97503460d2c5038b690ae20c243f78207024e0af45568c4686330b242b48bc106310d4e16480d88383002403381c115f90abe2bd87d48383197c56987d4812302440e080090513019c3964091838202442bd800904d7019c3ea4091812200240708afd00ce070212ec58f0d9a067a0e0c091013a07042bd866e838302740cfc5950b26277a048c09100123594033826b0123140c04840cd898636c2048c091038200240cf825d001203340338d771af612fc2a18d730b02164c2c78d7502da35c20cfc091038200240cf825d9ada019c048419f801203340338d771af6110c25f8c6b1995033600480671ad5024604e81c1019a3b9c04e80091ade027477d809d025216542c9858f0cde3bf477c86cd1dfe3b3c226816d1dee1c440cf8090819b0274773809d1dfe002404e8d6f0382097404e8efb04ee15ec04e85951dfa3b3c676865f089a0eb47ae835d145e1fec21b8f51106e1ffc37482bf019a3bda13bc57b047205840a241c184ee0704004894a84ef0704135c09d1cdd0706281827704d6070213bc1c10012019c6bd8d77193212fc13b8ccb0c1235cc6858a31053216543ff8d7884ef161c0048d0b039a010c2c982e30ede35d46b983eb11460574095426b801223920e0c503013a09ac304859504ba3bfc77b8ee71df634cc77e87ff03820a6462d8a3084d7027413585870e5d09ae04e8ee7013a32e404e8ef719da1344699425d813a19ba0e0c5870cbe260421b823906b209da0cfc227130103ee033806b0f11035e5dd87f481673f9c275409d8012199407d81c1086e02cc04e8a490dc228da059c665059a0dc42738ad1141e035a04ec665038210dc07d8009016602740cf86650bda0e1a03ccf5d18d601e20cfc1c104d602cc0e080fb0dc219942ca8737138e2b5c5bc8d3d039a0972059c665038210dc07d80090b0e13e450780b309ca05ae14486148167070405985870002199415740b38cca161c27c84550a06112450e8001038210dc07d8009141e02cc0b58587000208e433284f908b610dc1bd416b8b0e19941a986650b0e13e422a845b000210dc1cf819f025a0ce4323874f02d618bc20a89a906d10abe21b80fb001213e450780b30b0e000411c866509f2116c1d2889d07a20abc21981ae874b161c00082390cca13e422a845b0862121c06b812d057e0f440d782ae86f70e9444e837b06d2107c2dd815f024e10ce604826901410e962c380010472199427c845508b610dc218848701ae04b415f837b0866049a1cfc5530d9e2bd204ec4e5186e238c50780d509ca30dc30a8b230b92199404e82a1074a1c542d283ff073d112637081c0886f08f460c44338c92057c2dd43ef8336057c0a043bb8472049a18bc57b132107064678373119e0024580419f83822a940a140fb8cca03ec0cf83098aaa0b244ba8a070ad2311c0bf8317024d067e0cf80fb04d7) (ReplayFast.packedGroup 6 0x4c6098a53053a2d540b840138006019c03d80c300d6008c0e6811b0b2a17240098f191b7a110c00683a7079e0d7456b81090ff5004e03380c3004607342c7859501c2032c3ff8171044e0a640c5817912ae1f343e2844316f63dcc41887e306ba004c0998675081205441bc411b95fa046c5bf81708047000c03d85930b2a002469c8d3d0046038203dc659029207c403d86d1125d030e12c81cd0456271c12e8153018508ae2c9865f150208aa12cc5930b2a1a1c12c856f12e509662e485731926054c58382990ffe34f2039c01503be01cc0524149825601ec51b40738292163c2ca8073033e3bf44b4818b14d234ca039c665119e28dc03985c90cd6018c4688afd048b17d41e541498b1e052433482450cb20e1c2e4807b0ae61fe409541498b1e000c12c8efb1dfe067c6768969076a1c445ce814908f109662ca80030cca233c4e3812b146e247c78c80730312069413e82ad0f022b5c51a80bf116d09164aa819e80e7165451b8b711b79005605281df002a01cc39b82451dce019c3d08d6c80e702940ef80150cb2000c004807304b601ac033800504b21e7412382e901de18fc187882910b20a642208287024e09ac0958a37123e12fc16d821b15ae07fc523426b8f4209663ea872d15fa2964194825884b7005432c800300ce096c12382e90532032c4e38621123d096e6658d7b034a0eb424b42598f4235ca0f8c58f0f4235c2039c0a503be00542ca81f105a219bc77e832914b23bda00ac00303e200542c780731dce1cdc519865f00d6019c6d88d6d01961ffc1ad863f044e0a6415f8625024e3bac4b681b10c8101ce2c785930b2a00540f88003001201cc0358067000a096c25f82591e323c4c6bb865f01961ffc1ad80ef0c7e25fc1138299024e189410d8f0d12ae080c320425b8b26000c450891f1e2e35ec32f80cb0ffe0d6c077863f12fe089c14c81270c4a3c442ba83430c8109662218067000605bc00484bf05b604941d3825904b62bf40958a37134e13ec0d887df1192280a12dc65f02360d6c0778ba1134d046e2c78d711a161cb40658575023509660048ad71ae6032c07789a70d961eea08dc63d0b7e046a039c58f0b2a0b443378efd1972197c77d80031dfe054c0398ef712d216fc31e8d330236088c63a829904b219ea08dc00304b501ce0c58a51019e229200ac1f10006005432f8595138e1cdc48f8efd074a3c6200ac1f10006163c13581a50f022dec7b180731dde3b9c39b8a33073a110c03580670fc60d746d88d6d06de0e9c1da87ff0c7e3bac15f80150acd01ce0c4811b14762ee41d6835d071e007c539849509ee100c28e8073186a1fc44168f9d10061acc1bb8153125509ae2c7859319ea33b467c8ceb088612fc7af8cf319de09f4678425d831224ea115c9c7152209020f8c6350cca165439b812b146e103413e8f0e83bf002403a41cb97723d9426441a58f9a1ee40c4882f1665037e1238b1301bd02960d28e9d000e069455981a503be3aa4052858f1d4e195c0e541df814a0694004807503be163c7538007039a1ddc45f822712de118455940a5834a002403a81df0b1e3a9c00381cd000608ac3bb80a51d5206246718b7313dd077e69381a5801201d40ef81a51a5e163c76883c5053a3b4c0c589ad0f8a3dcc5288cb2834b077c0d2858f000e07c42bc819f00ce2bf4070872c83e33bd40338d70834b001c2c783870cca17240e98b23034a35c20efc1df001201d40018d2f03e23b3c2c78ed1078a203c0338d6b0bfe3b4c2ba85bf0c7a032c3d0825b844e1fd40c380a483e316545bc41df83be002403a825b000e07c457e872d0faa197c50f85bf1ae6062c4d687c51ee6294464c41f184b6002403a825d0b1e16540e68007064a019c00282d10cde0eec77e80f30b7e15e42a3826d1dee120c0f8425d800e09ac665825d15f909ae2ca806719da3bf412ec18914d1096e003873e83bf001c0ef825b119e2bf212dc00900ea0ff42ca81cd03e219941c38a6f06c90916467873684832e0467941f18eee089c11980cb1e31077e2ca88cf1a7906d64da8126834b018c6da40cd897e03320b6c00905b901ee2bb81d080f317245b04009801201e457e800900f205b403d8585150a1cb203cc065034a01e44f741a582da01ec2c28079150a22fa0b6c1b502da0694004872d0faa2bf42df811f11ad05b60d280091ada06940048d73036a002446b816d034a00246b583ab01522bf20e0c279107d05b60da800902da235a0dac079001235a40d2c079036a019403c8009156601e403d8657034a070475481cb84fa27ba0e0c07900f60ff43d48e9c836b019475141a580f203220cbc6550b0a3eaa0b6c3fd00f504862e8834b0af6068c0b68910813b1cb40908afc80f7027400482af00f610a4004809d00f2212a03dc009013a1cb4004809d1ade01ec2e58009013a2c9457e416d867e1cf40e541618af61502062c4d717290276033809d00f22afa04ec07b00f216542c9858f00ca031402540918ae215bc1a5407b80f60904048407b812201ec004800b00ca1cb400b8afc812301e403d85950b26163c753857b013a020675580171d5d01ee03d8009010201946b2408180f601e4729407b834a0584040807b048205b203dc09100f601940cb407b801206d42bd80650e5a2bf46bb8d0b1af6243c154807b1ae5))))) (q (q (q (ReplayFast.packedGroup 6 0x23c25b839e811f0e74414835f01de023c014821b040231b4593408f873a20a41af8859095a03bc0ff8207041631b404680c301aa1abc4fc407f8826015e1c580ef047608fc03f808f12fe049c02b839c811f198c10c838880af015c0588057078e0e9c1c5807f00ae12dc357808f0a620e2c03f831901be089c0a280ef00ea0e44406880b1f163dcc0b58b0d005105ae68b838b008222b41bc81e90079023e28484eb011e405a03fc05700fe05aa02bc23f047603bc3ef81e50cca11644bf8127073a015c1a785e709b6035202bc23f047603bc0f2866512fe049c1ce83a70fbe117c231844101be089c1c5814507be015c014818706850d8e80c8e27007238aa1a1c07505b3406471041e58fbe0e2c0f28319047e08ec0a280ef08d6143c19289a7073a25fc1a181bc83cb0e2c18c87df048e08fc0a280ef03ca11c419382d906af00bc1ce81bc85b31f7c077836307a604b40888aff01aa085416c80a083cb037c1c587df01de1584233856b074e0f7c2ea8e210fbe037c220800f1eba079471740df8716051410680ef0026001c06f831906ae0c9431f897f071a089c11d8247024e0e741d383bb0fbe110428784710ac212ac25483df0686237c103820b00ea16ec37c87b08777037c106801307160c641c680ef000e0c9431f897f0476049c1dd82a111be082c1ce86e7078e142448284eb0a6218bc56a43c781de0e7a1ddc007064a18fc077897f0476049c1ce81b1011e405c1dd83c18a120e7a1ddc0ef000e0f7c2a984eb073f023406a408f842a023c57f439d81de00ac10189a6871b03bc0038319064a0e3406a88290a0e21642568471041a004c3d08a4c871b08840478858864b198c32c8389043220a442c84ad08e2153c2ad850706490e264298aff0a6613ac2838353811a1f7a18cc0ef11960b241a98aff0a6613ac28385090fbe20a44d3828d047e067418c81270ae21c7c57b4357800e08340098e6481bf001c10680131422399406f87df02d7025443140df81de110422c816b01de19944bf863f11b20e2c06f84b709b63d7409683a70056015c4678127143a08ec13189b9015e0a5a184c30907ca15ec1ab40ad89e602b21c3c8810e22249c42a437b8b9628b40c182b709d90d666c8833b80d23852148c093043900d632f818918ea08941138299006a04d213fc58704862b7c3cb41e5896e33647198a6b03ca38ec25f8e2c83af15ec16f404d888601b4026417f84863852026c35d0ff61dfc0268ca71c0e374c0c489b11a2d01360268e150eb238e2026c5910b1a286c6538e071c2a01342bd82df1c6505d62c382c9093e05fc18c413f822e0d6209ec9f105620af42e888d11646199433581f50796049c5758c6304fd045e121813e815b1c4c1e385c30afe04f4056859902ea045c399834105fa192c3024175827a15fc0eb40ad82ea170c09e80ac82eb170c1e3881f027a2d7c5c98d5f00c6364a0b4cdd30d3619a47178a1b14a638ec5c985c9143e09dc71986650e2238541168563074e207c18040e78af6039c0b44147916202543ef404d831e20cc1ae87fb0efe3d4454789b102ea23a402683310606239a0a2c0ef0486112c0a28859028e0a4419d82bf0e860872065c0cb16ea1ffa0f4c1e91c690de671683f11c690dd60328afc86cb27b476740b7816e0e3a197ca7d1c8d033e2f080cf026905a64f1824f08de0db41978168865320a442c84ad08e2153c2ad84d3064b02341c64323853a15dc1748247130e28aa0a4c8cf0d0102b61e38765015a10640a44309869a0f9212ac5870122281c4ce86fb0612095218dc4fd18490b760e08e0685b715d412d42cb88b202c407c42c180ca3852145c3c1051500663d987b91f161e0400c42af944a386a150c009000601d2085c2b1047e042a0e5c1cb035109f6332827c8353060c0c281a909d90996334865912ae0ee2039c8d1079601cc36a82650d4900860938a6100410a2e2d58c0c851315d448882b104b509fe2408263014109e650e86b484ef38cc0c98cd880a7002402941f98cc207e438a843c83f3198421e8a750e2e1272008c01103f22812139c7191c2909ae1d3812e84b729043f6856684b30fdc26f8ba484571d54627828b13d107c60318d9083bf38ec56c8a2683970ac415e8044838300246eb80031cf505c64448e2e82a311942bb86f70d1d05261d18ac70741046e1e187f3068a0f2c45541098ee20e8a061c91d1c6102962e288b503561a7c07a88df1165020671b84fd1c7501ee23a8e3880e711fc13f40238cbe038420782b10fa2172c1ad893d07ea126a00ac5bf07c1004e05281df0026005401184290b1e27bc45f8ea70b92114c75684431a4e07340358d9f156632c40a9825d19c619ac077856b074e0f3c1ae8ea912b61fea011c01503be000c0098eb102de3a942ca85930b1e27bc45f8ea70102197413e895907663aa4153818b169228d200ac1df0006004c05280091d4600544f788bf0192008c03983290bb23aa2039ceb1097e3ab40928543074e3aa42b384fb0372019c0358d6915f6367a011c1df0006004c7588ea3002a12fc0528ce303960734693401580263a8c0ef80a51d4a005432b89ef117e032402783291d5100560098ea51d46077c0018eb1014a3ab44f788bf0192197413e8ea903160704452401383be029400a80730b26019c0618023039a) (ReplayFast.packedGroup 6 0x15c4d3839d036e06cc1f2805f070a156c2a98425083613ac1d0866b0ada024c0fb807a812700ec04881e5026e16dc09d40418082158400480570126043446f89fd028602660058e14808301040778093021a269c0a2812d0a1e14241cf87de812702bc1248858808303bc049403b81de00ec07980410127138447b404181de010426c812d00a302c43ef404187a600ac21282a48077131c02b8587069a0034048838905a60ce407783e50166154c02f8299096e0024716821b16d9003604880ef001a0294028846b00762bfc06a82cf09d6154c0a380a500a211bc02b809100762bfc16780ef01aa12dc14c8441064e001c00680751c5a38dc02083a70722202c408883110c2024c116806d0cee39043888e48812738642fb8e1e808303bc01d80d5001a0294028846b01222bfc16784eb0aa615aa01dc0a500a2001c0778101011a044468b885909b2089c29383d3030e068c01580750082024c1a881c700761d9c3c2409380ae0294028846f0122023442c811109b2149c0d18fbf051e026404d83d301de00ac0ce811d06d215bc2b6800700ea109c0c3800d1c5a345c068838918ba05ec31582af06f2024a0a3cf9513fa27d2049c227051e04d435e87b91ec616441c98e47097e3942028c7df011a1f7c414828d014a03bc57f80d5056e0b0c093839d033a07d41e984a711be01443738093030215c435f8a528277304c06140a5814a0344006809101de1f7c42c813b033a069c0d5812704961f4c39d847082771f7c00688df134e051428783df0dce28fa052c0d1001a015c07780af02320b3c15b8127073a06740fa8145014a0f041ef4119811a2bfa068c2c308a10036048805701de1744006885301aa0fcc7d48bf3056e0e9c1e483cd0a7a04b463c80b103ca1f7c1ff8227088207d43df810f030e01d480c8364801b14842e884df0232026406888b5122206143f58aa1030e069c18e812700ea06c43ef8859001a131c22084b3044e092c47f828f074e0d1480c813b06c638da09dc58f078a3b442dc866c8233137c26985d10122015c0778565001a131c1a28c7902ce02c40f280a1050604ec12940918c9a0464048845908be118c02b80ef028e0f6c0968145030e05cc0048e2d035a068c0d98309096e381c0878aff05320b4c188831500fd043e046810f165a216203fc07f1a2d05ce048845908be118c077814707b604b40a2811908ca015c0d88859075e3efc14183370372026c147817311f6075435a8643005604742dd41d58ea21af45294173828e116422f812d028a04640d888590e46119402b83af037a118c2c4817304de38820b9c465028e118c2c4845908be04b40a28057023206c442c8fbf01de0a0c0dc809b0e460ebc0de822700ea061c2209019074e00ac48381d5070a10d40b9885283ab09bc7d580c282e71eac138843f04de05ca0dcc79301a906c602b80af011a2bfc17781b1033a15220d8c2ef12860b4a0a3c11908ca116402b80ef028e06ac0db81b903620f9426d843508620d3c0158907070a04740ea8337021e1d0c0b18aff01420c5435f832d052a16ec46141d5836206e40d5805705a6049c57f80af0132216447d828f18ba16ec35d832d1185051e08c805711be269c58f86e7069e0ce451f84db022217ca0a2c8df0842269a048c0570122051c38e4091828a20a407781a31f2a0c14126809103aa269c12a88d90ec105163ef80ef028a237c4d3808d0842035426d84cf0fb505161b8805710520bd41f284cf09b612dc0c387df051a03bc046809501622bfc458812d05320b4c4a8831515f600247168d171c0e01fe10d8177070a106c3e6862f1ec60de41c94057841a015c03f8a11028a05ae71680131cd90516326807f80fe0b2418c8aff17b60ae40ce81a7063a1b0c093407f80ae051410680ef00fe023c0b58227047608fc12382011c5a0c94009897f1bb2399c73e8e83024e32b4221839d02a61d6a100c1ff00fd05ae03f816b03ff170c1e7800c82d7015c1c68e2c811f001c2d48e2c80ff023c03f823f0d1602343af408f80ae051410680ef011e38b419280130c7e25fc6ec8e811cce39f4001838d1d0e089c11d8247024e3a0c1ce8881088609aa047c08f0cb207fa047c329041a023c009814500ea05ac57f8099044a197c526416b847e08ec113820d011e004c15f8127073a0e9c73b8e6f1cca110c3d881531955023e077816b15fe1a2c06a82bf09be023c0ff832904760854093839d068a059c05880a083ff091c20941e59052300c42c416b82d60ca432c841282d705ac58f816b11be02343ef8247134e0f342388551013212a425580ef02ce051403a83a7088238dc1138ad9067207fc103820b0b760d8c0f288530432317435e864f031638ca0f2c0d1120a05cc112416b811a1f7c22082471c6e08fc1138ad9028a061c0de816b073a080410284d30a660e9c23884b3095616ec1b1875c82e727e4061416b90a60acc0a281bd073a0e9c0c3807f053203bc06a8a6b00ea037c11382471c6e05cc7048e111c1a0e1c70240df811a2162047c65904320ca203fc057028a03bc0038e2d07920d5a02bc05710b20e2c047885d07120acc03f82bf0e81023e03f805710b203bc3328c070c7e25fc143812680ff015c42c807f0126301a03fc38b00ae217403f838905320c9406f865910b2197c14a831901de)) (q (ReplayFast.packedGroup 6 0x15c41c884b7071e0fac330865d0cca195c71d8e3914a6263c50d8d9100b2227c2808a1306662d9412d40599c6e385471d856f0ae238b41d6800f06aa38cc1f188c504261c446e98131001e345c6538059008623ca049ce2d075a003c05580931c5e02942b985cb0152294a052ce33001e0eb40498e2f100e1ff441c87fb106e0e4425b843d088215b405281931ba616142bd8e371c62030c50d8e390a2238ec38885df0b3619c2055ce2d075a0e4443e89251496030c50d8e39015638bc08184c11c7502ae1d6838f07d617140be8e3b131e364400588cd1c2902961d68573072212dc1c7800f1c66024c717843d129a11043c18833003e184471a800b017e38545248d9081270e4425b86a10206364471d8361059e12f406c82fd05fe215c0df4091872e01a40bf408d801a222203fce2f00ef01ac6c8800d152501860358e2e80bf0f645294051827e374c332838b0252017c03080511b2218d471c85911c6a07d43e48225057a049c11d88bc80c300342fd405f8cca088c1588221061e0e2c31a82631c72049c2c881f51c6901761ac805d1c29015e4a48d5b0dc20b0201ac26d006900ae15080118022385438c802b0272374a015c02b1c4201b4717834906e2236c71684411c0e015c4d98cd900bb00345674057845a13f471b402f82760554529402b8056004470a802b17121c62015c02b000e000c0088b890ed900ae5c480091c5e289c008c66314ca232c106805d1c4200440068ad91c5a00ac14080768057004437282cd15c200344bb8e3711962b64716885d044e17040178dd11c0a335c305818900561ee425b8781003e037406c402f91962b64716885d044e198c166802b096e1c2c02f870f01ba00bc6ea805719b5017637180130381015e0178e09031229b40d2402f888604bc55b402b8722202c7b9802b005e182c66d812519ad00be6ea81251ba100ae70481251c09004642e90170506089c56c85c10dc602d42ea805700ee15f42c0857508ee095c17c834105ee0bd40308165096e0044007802b0b7a0e9c1508e2d063638dc03f8f5d01d6055c4a0402b8be200ba008c85d202e0a0c03b85810b8215f412b82f505ee015c23b85d5032200ac2f882a100ba0c6c008402b8b8201dc2c0806110ba405c141857d04ae0be417a88cb15b2198c16685bd129e1abc3ff82170ca200aa03fc3911eba388c405883100ce2adc6ac40778b823ec2030c5c110ba405c1418663059a2fa4386870b0a0a2654394872b04ae06bc02f80ff00ee036c10481fd040e0f543ff853f15b2259c1fd802a80bf0b3406c40578cc60b3406384e703f21c2a012c1df001a336402b8e33031e009202bc58100da38541628e3905be20d2012c00d19b200941da8057044e093c1c38e3680af003466c85d502de0cac56f829901a6023404140258b0a15ec71b805719b200945494057888638c41da818f06ba163409d88330ff638e4319859d106e27542f281c70e22113c71d405185ea0bb444a404195fa356a01dc65f03d900a60098e14801b015c006802911be051401d804101be2bfc511805e8083014401d8029028a269c46f800d00ae0104284812d0a662bfc510833900bd0146014802500ae2d5c02887df08d20ebc58f4051823200ec0148b57001a015c5108339163d010601d800d00ae214c17683e4807700a40a289a700761424270812d0082136402840418052269c1d38091004a00ec27482a11c5a12dc1c8880b0fee0514284805707be13f438e844106ba20aa01dc0ef01aa037c01d83530052051408884d8807703bc06a835310a60b1c15d80ef01aa00a40a289a711be009402b850f0076049c129820b08d2018409683df0a7a221a01dc029068e2c7a014c00d00ae00a419a803b10a60b1c1f2403b80ae02440068025030e01fc25b80410a662bfc14c8093074e00a4188852f007614c419a8339037a17e43178a330c3e2b5201dc03b1c59024e020855301250106020855b0a12024e077856a808301fc012800d00520cd419c81bd00820b1c2e08aff06420c9c04986551595024e19b8335004a024402b825303c901fe012800d00520cd419c81ff037900ee30f8b6c805300ec014872301bd00a601d8111004a01d40c38091001a03bc03f822701260d1c057824b037a1f7c19384410fa611c42b0856b074e0f3c01480408127009403f822700760034055818700ae03bc129812718f20e741028111068a03bc049812d0fa60d4a049c3a7004a01d42ad841500820a840158e2d1a2e0de405b4041801a024402b804080ff037c01d404189d60f9201dc00d012202ac0c3805701de2bfc06a829905de0b4c25b84e90dfe135427082a11c5a00ec5ab812d00fe2db201dc0ef01aa015c57f82ef001a0b4c26a8025012200ec1a380af0506092c0de87df064e044a01dc05715fe0bbc00682d3054203bc06a84e91c5a1b8c25b8299024e080c10d82dc8057171c316402980060b62012c00d0122015c0778041004a00a401581b307ca00ec2848553078613aa01dc0ef004a00ac0068057008200a40d983e50a1206b40db803b07be137c1a281670162043c42c8aff07ba0282012c0250126010402b800d06121424210803b07be27f403b40258126003402b8041004a0c1401d8091065209341f28399120a108402f86e7070a2064316813a81270104004800d0122) (ReplayFast.packedGroup 6 0xdc66c80211c5a345c2a584b71772202c3be822f1ba62764719890b194d00de02e80211c5a025c028402d919a07c2013c3ab114a1c4441f856316f63d8c11688070cca3852011c10b03ea144c048823b1372098c14b40218042020c6ad80271c4200b401184b716220b02016c02101060d2471d85d1053227c44888e1505563644272881f077a0362013c02701060d2401f83fd0c3238dc12f8e3916b605840b440238042020c6ad85d1004638dc08384e503e1008e01080831ab6011471983491c7617442fb844d10ee21b45bd883106ba2df40738dd306960ecc0554021810600b426584e5004e00842e8803703d6199404b802304be035c047827913fd00de041802d09ca0d62016c0830042037c1a48e3b008a1744588810712f238dc01689c7006e38846e98e3304263852016c5d10746020c01080df008a2fcc1f482f113e5009e041805f010617445298099164900860068083005a06740d38021181a2fd4013865d09121e4403e80850142295c133408587e6135c57485dc804f020c01083f309ae0d24054800d14a604f44ff866b0bea116424080b10cae022414f840b066e045411440218106046c0168027079a0f0c0d3819d069202a400685d1011e195c042866505720b541898a53066e295c062802104a608a41ca847d01150216041811b005a009c0d38a53018a13b41a280af08b20212047c5f507961f72016c00d069217440c0808f01ea00b446383c316221994122408f8dce1e8a041c03f1c5d011601f8e2f13b20112039c5d1142a0fca022c083069238ec05685d1011e15bc2ba83b30276097c0628b3d12f211fc2ac85610fe6318c25b843b0cda12ac1d48a570e7202dc60686270572257416a8073008902de2e883a70bfa12d40c187fb053221cc378408f869217441dc865d04be294c31e80c5167a00bc18f84a508720e5450a4083815a388201fca27007e0b24444403f944e2224041840f0cb238dc221865f07f238ec48882b903f6061c0758075007e04d41138407043a079c1318127018e069c7198875138d00fe207865f1a2e196471b80670106110c15c81c70ba21ecc3dc8f8b16f60d741d38c0d07d600fc08085651ab62d045294083944e38840758429152601ac04182c91b21020e1c5808f07f217442078911057215bc0fd8083038a003405b408385ea0bec148808281d7289c54983f9067a00da073ccd9076a38ca06fc71306fe2a34231897d09ae03e444b88f50aba0e8206bc559059500862e580208153003405440b3816603da069c3791a2d03462e581ca818f172c0d44047808e039a061c347028100ee19b803a808f13f402340c1801238b205fc20d002502ee487883c802b15d400a40b79f020f243428108816b37a40048e2e8167068459a40ab801205c41a480091b2222f401bcd911c7602a401b819b03420cec12180fd06fa02463e881b4806f1b8c6c880911c6600dc71680a90ba2244461781dd1c62162c71a81db01560c3446384ed048626d407e40ab922230bc0ee833f0e7a222a054c5d10242068c08b88c6812316046c8833b0fb2018202ac3a7006e38cc02a8e21075a024466c40559432018201bc0371c6e08bc0304037898a00dc2fb88771ec60e441d383ab1c422f840304037806e0ab41558e0706fa385201bc4c50b0e15ec2c28e211c6e0eac388898f1436204471c88610dde0a64155878d1c2900be27d89011532224c1498794803f38bc01b8e07003e029471685c3005e15d471780371c0e007c0528e2d0b8615cc00787191c2a198c14e8a530c7a02a46e9806b1b2202ec4488055029e030414c80d7043902a6033806b1ab600946c840379c5e00dc51340a5831a004201bc0a50b8a38bc1fc8e3b006e0634716829d14a6072c1448b8b02f6019c3618d5a814b38bc2218e3714be09ca01bce2f1c7616642ea818d1c5a0994513402f846e289a00fc443088a38dc0408d5b003e374c0c4802f0f6a3d440bb80a305320ba470a402f8882110c71b801f1ba613f41aa860b182a089c0a7896f14a6224c0cc86d7171a0e0200fc503144d00761d6880b0fee38c45048ca680230eb471d801d0022202c7b987f714760d7404084431c5e14a409c8e311ba6167c0998c15044e08b470386171c2900460088d91071e1a841f58e2f0a5200bc50d817d1c71007671d838b1c6600740498e07003e20fc42087810ed600dc68b401f8716024c703818f075a0e3c1c884b707d621942f1870f0c66184471a85c70c5a0c2c0e38e39157a056c50d87cd0af62dec4d7835d085a38ba00ece331c760eb440588150efa1fdc41d876b14760d7424a801d1c0e063c4748abd151e178c0e383030c2607bc20886330b3a18e471a8845109e171c31687d70fce0fac0ec891906ed00761d6880b0fee0d7451d883b0efa38cc71d85cf003a196c00f8e310b3a178c0c3836107f20d6200fc3ad0fee0d742208a3b06de20ec719800f10e238dc2218e2f023e374c13b89c50e4900761d68e390b1a286c2c88a531c76173c1fc8e15003a061c0c981810306374c0ee857b032e175c557401d803e00742f285e309fe0cc4175884f108e09d453b85a3089a1da2049ce2d075a003c1c884b70126029471786a10206364471d806706a200441b082cf0cb6356c0fd80db01b238e418e80f11436049c2578c20814b38b41d680930ade))) (q (q (ReplayFast.packedGroup 6 0x3427280230ae2170c21e843f013e025404d83e70371011e0208009060101060058069008200146c885931b72005c1b9404180ca013c0208065009e014424884e71a16356c0e68046809f01d4005804f1292197400680510f2212442208465096e1394273804700ae339476b87211db5015e02b8cd919f233d467581cf045a2c2c120405798d63bbc3908ef2809f0034028806500ae016402d8cd91c42012c43588151002013a02dc007078901666e980071bc1015e5c3800d138e0034028806500962054400805706e2013c02c8595123e1c8478c40598cae152c0f184e50e6d013e71d80a30f8a3dcc02740579002002c220846506ba0e9c1da8a53135e015c07384fb04bd015e56b84fb0255014603280231aca003466f80511cca381c52680230f22124422084b709ca31ac73640518046001c703404b9f061dac30582111665011e02581790f8a3dcc3e68f6316f61f1c3de800b00ca08340288ca7194632642c7800d1976164c6488595197e1aac661890f008e3302028c065009e01d40a9820f0299013e6e98d5b001a33643558e3707fa195c2a58e2103c61394716404b855238ec1548065041a00240118cc5054e35ec6fa800d02a6097467c40478aee115c32b83fd09121b4421181510d760a140b1834104a211743484045801208bc0228d5b00120b02022c503008a0ff40118e65017e3882022c023041a195c0b58045017e374c206804f1c65011601186351cf216547034039804600ce0148e528047008c01981491a4d00ce019801b00ca01a40058039000e0114529868910d2011c4988a32808b008c00d85950b962c9469e4039813a006a019c0510035008e00d802300a2011432e80230072006c434803311f2011e2c9880f150e3c2a019c0450cba008c00d8007006603ea022c023003601141e2800706e9011600d800900ea008c2ca858f1e0e28dc2e584051e320a8448f8039071601940348afd000a003467b8cc30426054c0918ad7030e284c16d402380720e2c00d82a1001201d42c78595008a28dc48f8f071d5e172c13e86650ae623342028a1f15ae001478c83c5014e0b840318481107e2bf450e88a50046064c67b40458072006c2c985950912233c02580c90af215d474e814b1d5100e600d804700720324467812a8073011c02285d100360a8401c865d164a24c44348a1f00ae002403a858f0f22233c22089ef12b23aa474e815f0e2201e44128ce28073011c022801b001201d42ca8a371d5e04f4332827d19ee00e456b8cc302b20f1202bc8cf1d61011e00d82a10b26011c48f8b911e2d011e00d804700a3002c1374047808a174400d800900ea1654202806500d2002c5928a371e322bf46de80c511a6003427283c519ee2eac109899315ad011600d8a330e6e19744678fab00163a8a01cc5d10036001c50f80390c3204aa01cc0390036011c0228db9122e28da023cab50a46057a022c0630e5a006a01cc593003500de1ee868c804f0334377401d808e0e0a00dc01b1c5e00745494021811a336200ec039008a00dc710800d19b2008471683ad004e19a400d8e2f00ae374c028890d04ee0204081801f00390146010805080af011401b8e21004238b40068cd9075a009c1828187121a01464058092808b009c00d8e2f048e289a01bc01b1c5e009c26e8a26804f006c71780211c5a009c66c8037076238cc2e28039152601b470a82c9172e1b0c063807a8073006c0b84037803638bc444801b1c5e00dc0108e2d003638bc71b802719b200e42238d5b1c76040c405877d00da385419e82c90ffe1b0c6e98d17194e294c48580c71c6500e60108e2d004e336400d8e2f1c6e2f2c5e3806b1b2200e471d806d00ce38546ad803f059238cc3ff86c301a2294a01fc4bf0206204440e842f10c2202c418883b0e22177c2f286710cee1bbc5d981f3032a09ec2cd86a3060e183c1db4039803638bc0358d91006f232c513402d88860292013c07f00370084716801b07fa009c66c805100b9009e007801b004e19940168587102e00046ad823d02ea07c2016c0270cca0084716800f0036374c01b8e3304ee0ec40168d5b0df63e5c0858555096e30441c880bd1ee100b60108e2d006e38cc1d8800f1ba609dc00d83fd1c6e08cc454802d0f7238ec3c08f5516a500de00d80270cca29c2013c00f00360ff471b8e15001601a40328d911ab6236c02b84631c7638e4653836d06d6345c02183a7083a009c6e9822d005a38cc1eb8037112e02544a2403787ae0ff42318071037603a441a402d832600e2013c01b08c60db41b5841d00b6236c71d8a8d07fa38dc010836705ce021c0f0845d1c662f9c05985a10e2223f411581048037006c6ad82c1004218d471c86650036356c01685cb149d006e71080210036025c71b8665006e336471686350bea38e450e803f0b1a11047188c37187612dc6e98f6706de00445298a991c6609dc013401b9c2a0c0402c84b71c4200dc66c803f088210f42b7801b194d00fe0108e2d075a0d747ac80928037016425b84911c42008401b8cd9087a024c01b8cd91a2e010c46d803f1c42008471683ad10161df44d8801b14a6097c0c380dd0089016646d8e15007e388401b8cd9004238b41d68d17177231ac40584410efa1e44529825f194e010c4d8801b030e002c06e8fab008b02ec02c403f9c42) (ReplayFast.packedGroup 6 0x1532012c00100d63b9a011c0010b960d6c32f8bb91022218413687ff03860a6447084ed0c8a18ac39c86f11dfe24b478d40218002163c3378ed11dd224b4782401f8f42004200bc00100de001c00c80bf0016164c0048011002e0b44679800d0569002e732800b1cd9005e00080090b962e3c5cb82b519d900460008019000e00f4529802b0022165405f816d0e6e3bf452680030b963c7425f8017138e007c78c81250a860e9c59b8ad6803f172c11b401780023bf425f892d031a2ee478c84411022196412382e90aee2d3434b886105321c3c01340118002001c015803d0032008c00b8e2d0042374c01b8cd9003e062401680111c6638dc51e8a8a8043140c71b802d004100660038025003200ae1e28e20803300040128a530b9200ac2ca80bf02da3bf46618a4d1a7a01ac6de8bdb001a0b2457b8187138e071c5288043003100ae012803d14a6172411b8e37004600f4000801b00ee01ac66c8d91003e039c0264025805600946e9802f053a38cc00d804e805f00ac0128dd30036381c32f813b01c200d413687ff0f42126466c81c30076003416b4025800e00ac710801b1c0e00bc0128888805f0104015c0010b26163c05f8053006200ac77f80b51972067c4b48955005e054c38883b508f100ae01880bf001200e444281c11bae0a741918e731cee01ac38884431b2e209401540398062163c2c98009122e01ac6da8db9193e363414e8b8f02a636dc68689b7199900c600080bf000e3b3c732891713ed00be0008e6f19da2e3c77c402b922e003466f401d80ee3362003c01d005e0114003802a803b00bc02280070036007403a848b00a2381a00ec02f000e374c022801d000e294c02d886e803b001c0178045003a00ae00b8051007a122c03a401d800e00bc02b8047003a38ec01480311ba500760038e2d00ae00bc6e98029048627a40c3801d1b220154251401d800e00bc6e9848b14a6007471b8bcb178e01140248039003600ac0eb827f1c66110401f405780da0112024c039000e33444e3848b148500be01c800719b2001c00d8e0700ae01242bc8045000e00bc7168a5300b23f341b4846711ea016e12c888880b3001c0248a530b9215e4022806b1b2209641df889a805f001c653838b031201242bc8129008a001c02c8d1700d611d4002802b13621df4036880b0052040c02d402b800e0e9c1d88ffd046a38cc015802e80b7264471d4059800e38e2024c03d0072001c66c8045000e006c0248b3f00af0124022805180da00a2024c035008f001c00b40458002001c7174041800238ba01cc00d000e3644000800700c100de00688890047000419740178036381a005c0231c0e005c005858f1aca00344bb82471ce2337c73d8a4d12de11040c640239c0e005c0058d65001a399473b8cdf088606340e04017800239ba005c0011cde01ac6c7800900090006011800b00020144526400b8082000602d800b008a000401b8e2d002e103401c4037808a000402c8057008e1a9c71d80370b92101471b805b1356233c01c404780b6005c024803700b217242028e37008e0d2471d4047800201140c58711135600e40238b77138d01260228001031600dc02c85c9080a38dc1a48e3b0e2201746ad800d1b22012415687c5146a20ec25b8ab10dd5005e00b8e2080bb0114000818b002e087c71040178046381c02c80370af226bc71d83fd1c6e0004094842900ba074c00b8b5b0cca016c0b489ab1c39017602e8059006e15e44d78e3b07fa38dc00080571c6626ac70a405d9c5a345c1fe8e3700b200dc2bc89af1c7600042cc860d00ae017c1198e33178e0174388818b0c4a1ddc0318e39019e011c14d82a303920fb47cd885b0d8a19ca031c0010e22062c49f80470726216c25b8a670ced017e01b8579128e356a02ec0010046013e0658e06808f00047c1876b026a1a640bb4037807a008c70380571c66000400580cb0051000603a8009008e233c02780750012356c0008e2100ae38cc02f8059006e38dc226806500520174716803d0af60c5c71d884d1615017603a805f009e00246ad8065005201645c281f0806f00dc03a400180c60004467803c800301d42c380630cca13e422a845b000208e411e83fd00b2008c18b8069119e030c0938269203e08c44538c6f090e04b42ab805c80d301d40318587000208e411e83fd0cca016446780c30736049a031c0750012011a027c075009e01441218c070926223c01e405f80460024703405d8c8618ba02dc0571c6501160118e06806f016432b80370089016652983d9009d015e0288a53009e09f401e4051919e013e0058038808f002c70a40418016004a01ec12b04bd00de2c281d0801700f40238041009e08bc00680370012002c01180c11c62336471b8e0700a238cc2c580b91c6a26bc71d40518082002401e8e310016162c71a890f04bd00f60238041009e08bc00680370012002c01184af1c5a336468b8e371c0e00f40e381e9135e38ec05c8e330a0203b448786db07f6105c36e403d80820024023804f001a33646538d170086008c70380371c5a0b8c719802b1c762e0c3e38f8b007a0fac0ae80d2809f01040048ace806f010403280370012356a01bc04700820834005834909ca008c5d5804f103e2fcc028842b025a10e429c80db01aa288c01b807d03750146272846c809f)) (q (ReplayFast.packedGroup 4 0xdec671833f03260b6c75440198016003c2c9800515c50056005800f0b260014571800f000a005400bc06d00650056005800f0b2a001456185cb0016163c002801108a63a9a003c00f000a001c4f6800b0006003c2c78593000a004445f80291d563a9c7588e530b96005475184531a4e3ab40358d9f001a09646718cb102a626dc4338ea906de26f454c86d30515005625f80151d5a24b4092854319c60e9c59b8ea8802b1ac43688ea9153206641b7814f1ece1f0467183a7166d0046036800f8002002c2c785950b2600140038ea5016a3be477e800f19da0034130400f8002000c7678ef5001e00447378017030e064c4b48ef70c7a159c00c8a8501ca107400a40198002172c16d8a1304c1005e00080031dfe3bd4004801712d23bdc31e8019080234cc00e83a7075a01cc773401d800204d43dc8781136232e200cc001150a03940718ee706de053c179401780023bd41098efb12aa2a143588ee6802300040018eff001206241548ae5009624ac11384011082053c54f86d103321c3c31b8ef68017000400d8e07000a1c640144005803e001c00c80051c6e00047168e211c5e00b400e40058002004400c80070b26005c00f82a1000a3b541688a331e260e9478b4005800201bc00380bf0016002432f8a49000a009451780210046) (q (ReplayFast.packedGroup 2 0x2e00080031569002600080071d4a0024000801b12ca000477389171b66000400182e48013000400d8009000e3a941c580030b2a0b446b78efd0b962e5c58240078002000c46b40059526000e002800b0012003c4b5800f000a005c00c8015000e061c0058003001e163c00285cb00223a9c0358d9f001a) (ReplayFast.packedGroup 1 0x40028003000e004a002c0051c5d000e00080091cde000c4a540098012000c00d800b00ce01ac57e887b1a99)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32829 : (runProg 6 (evenMask 217) (s32829,get4 s32829 0) p32829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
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
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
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
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h9 h35 h50 h51 h67 h75
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u68 := (R u75 (R u67 (R u65 Z116 65) 67) 75)
  have u71 := (R u75 (R u67 (R u65 Z125 65) 67) 75)
  have u83 := (R u75 (R u67 (R u65 Z128 65) 67) 75)
  have u99 := (R u75 (R u67 (R u65 Z129 65) 67) 75)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u51 Z2575 51)
  have good : Claims4 f s32829 := ⟨⟨⟨⟨⟨⟨Z158,Z3641,Z158,Z158⟩,⟨(R u96 Z1238 96),Z5472,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2032 48),Z6480,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2781,Z7552,Z2781,Z2781⟩⟩,⟨⟨Z504,Z3877,Z504,Z504⟩,⟨(R u32 Z1432 32),Z5706,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2219 75),Z6688,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z2985,Z7662,Z2985,Z2985⟩⟩,⟨⟨Z724,Z4902,Z724,Z724⟩,⟨(R u32 Z1573 32),Z5942,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2362 48),Z7019,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3150,(R (R Z7782 u35 35) u99 99),Z3150,Z3150⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5203,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R Z1866 u68 68) u99 99),(R Z6298 u83 83),(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨(R u113 Z2555 113),Z7267,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3378⟩⟩,⟨⟨⟨Z287,Z3710,Z287,Z287⟩,⟨(R (R Z1304 u73 73) u81 81),Z5522,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2071 112),(R (R Z6536 u35 35) u99 99),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2821,(R (R (R Z7588 u35 35) u83 83) u99 99),Z2821,Z2821⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4757,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨Z1480,Z5757,Z1480,Z1480⟩,⟨(R u112 Z2269 112),(R Z6796 u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3006,Z7691,Z3006,Z3006⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5020,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1608 96),(R Z6012 u68 68),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2406 48),(R Z7107 u71 71),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3182,Z7801,Z3182,Z3182⟩⟩,⟨⟨Z1126,Z5264,Z1126,Z1126⟩,⟨(R (R Z1920 u69 69) u97 97),Z6348,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2645,Z7436,Z2645,Z2645⟩,Z3454⟩⟩,⟨⟨⟨Z353,Z3817,Z353,Z353⟩,⟨Z1340,Z5574,Z1340,Z1340⟩,⟨Z2136,(R (R Z6586 u35 35) u99 99),Z2136,Z2136⟩,⟨Z2870,(R Z7613 u83 83),Z2870,Z2870⟩⟩,⟨⟨Z628,Z4794,Z628,Z628⟩,⟨Z1505,Z5809,Z1505,Z1505⟩,⟨Z2313,(R (R (R Z6853 u35 35) u68 68) u99 99),Z2313,Z2313⟩,⟨Z3052,Z7718,Z3052,Z3052⟩⟩,⟨⟨(R Z931 u81 81),Z5081,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1649 96),Z6100,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2456 48),(R Z7149 u71 71),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3235,Z7840,Z3235,Z3235⟩⟩,⟨⟨Z1145,Z5306,Z1145,Z1145⟩,⟨Z1953,(R Z6408 u83 83),Z1953,Z1953⟩,⟨(R u113 Z2712 113),Z7468,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3512⟩⟩,⟨⟨⟨(R Z405 u68 68),Z3859,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R Z1383 u11 11),Z5649,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2170,Z6632,Z2170,Z2170⟩,⟨(R u113 Z2936 113),Z7641,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z677,Z4854,Z677,Z677⟩,⟨(R u32 Z1523 32),Z5842,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2337,Z6980,Z2337,Z2337⟩,⟨Z3104,Z7754,Z3104,Z3104⟩⟩,⟨⟨Z1030,Z5156,Z1030,Z1030⟩,⟨Z1750,(R Z6148 u71 71),Z1750,Z1750⟩,⟨(R u112 Z2481 112),(R Z7224 u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z1196 u83 83),Z5381,(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨Z1972,(R Z6440 u83 83),Z1972,Z1972⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z7522 u35 35) u99 99),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3660,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1245 96),Z5478,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2041 48),Z6492,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2785,(R Z7571 u83 83),Z2785,Z2785⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3881,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1446 96),Z5724,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u75 Z2231 75),Z6708,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z2990,Z7667,Z2990,Z2990⟩⟩,⟨⟨(R Z747 u11 11),Z4916,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1578 32),(R (R Z5958 u68 68) u71 71),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2376 112),Z7036,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3155,(R (R Z7786 u35 35) u99 99),Z3155,Z3155⟩⟩,⟨⟨Z1101,Z5217,Z1101,Z1101⟩,⟨(R Z1870 u68 68),Z6308,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2574,Z7284,Z2574,Z2574⟩,Z3388⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3756,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1312,Z5529,Z1312,Z1312⟩,⟨Z2083,Z6560,Z2083,Z2083⟩,⟨(R Z2834 u115 115),(R Z7594 u83 83),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R Z588 u11 11),Z4763,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1484,Z5765,Z1484,Z1484⟩,⟨(R u112 Z2279 112),(R (R Z6811 u68 68) u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3018,(R (R Z7700 u35 35) u99 99),Z3018,Z3018⟩⟩,⟨⟨Z883,Z5053,Z883,Z883⟩,⟨(R u32 Z1629 32),(R Z6024 u68 68),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2410 48),(R Z7120 u71 71),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3192,Z7815,Z3192,Z3192⟩⟩,⟨⟨Z1130,Z5269,Z1130,Z1130⟩,⟨Z1927,(R (R Z6366 u35 35) u99 99),Z1927,Z1927⟩,⟨Z2670,Z7442,Z2670,Z2670⟩,Z3460⟩⟩,⟨⟨⟨Z359,Z3828,Z359,Z359⟩,⟨Z1347,Z5582,Z1347,Z1347⟩,⟨Z2150,(R (R Z6593 u35 35) u99 99),Z2150,Z2150⟩,⟨Z2885,(R Z7617 u83 83),Z2885,Z2885⟩⟩,⟨⟨(R u9 Z637 9),Z4806,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1509,Z5813,Z1509,Z1509⟩,⟨Z2318,(R (R (R Z6892 u35 35) u71 71) u99 99),Z2318,Z2318⟩,⟨Z3074,Z7725,Z3074,Z3074⟩⟩,⟨⟨(R u51 Z943 51),Z5103,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u96 Z1653 96),(R (R Z6118 u71 71) u83 83),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2462 48),(R Z7157 u71 71),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3254⟩,⟨⟨Z1151,Z5322,Z1151,Z1151⟩,⟨Z1957,(R (R (R Z6414 u35 35) u83 83) u99 99),Z1957,Z1957⟩,⟨(R u113 Z2719 113),Z7474,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),Z3863,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u75 Z1398 75),Z5661,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2178,Z6648,Z2178,Z2178⟩,⟨Z2946,Z7645,Z2946,Z2946⟩⟩,⟨⟨Z694,Z4863,Z694,Z694⟩,⟨(R u32 Z1534 32),Z5851,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2341,Z6995,Z2341,Z2341⟩,⟨Z3115,(R (R Z7770 u35 35) u99 99),Z3115,Z3115⟩⟩,⟨⟨(R (R Z1039 u68 68) u83 83),Z5167,(R (R Z1039 u68 68) u83 83),(R (R Z1039 u68 68) u83 83)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6156 u71 71),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2485 112),(R (R Z7239 u35 35) u99 99),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3322⟩,⟨⟨(R (R Z1200 u71 71) u83 83),Z5409,(R (R Z1200 u71 71) u83 83),(R (R Z1200 u71 71) u83 83)⟩,⟨Z1976,Z6452,Z1976,Z1976⟩,⟨Z2768,(R (R Z7532 u35 35) u99 99),Z2768,Z2768⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨Z261,Z3666,Z261,Z261⟩,⟨(R u9 Z1260 9),Z5487,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u48 Z2048 48),Z6512,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u51 Z2793 51),(R Z7577 u83 83),(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨(R u75 Z545 75),Z4735,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1456 96),Z5733,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2248 48),(R (R (R Z6722 u35 35) u68 68) u99 99),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z2994,Z7677,Z2994,Z2994⟩⟩,⟨⟨(R u75 Z763 75),Z4931,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1600 96),(R (R Z5978 u68 68) u83 83),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2386 112),(R (R (R Z7086 u35 35) u71 71) u99 99),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3163,(R (R Z7790 u35 35) u99 99),Z3163,Z3163⟩⟩,⟨⟨Z1111,Z5242,Z1111,Z1111⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z6315 u35 35) u99 99),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R (R (R Z7414 u35 35) u83 83) u99 99),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3397⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3761,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1325,Z5538,Z1325,Z1325⟩,⟨Z2110,(R (R Z6573 u35 35) u99 99),Z2110,Z2110⟩,⟨(R Z2839 u115 115),(R (R (R Z7599 u35 35) u83 83) u99 99),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R u75 Z595 75),Z4774,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨Z1497,Z5786,Z1497,Z1497⟩,⟨(R u112 Z2286 112),(R (R (R Z6830 u35 35) u68 68) u99 99),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3035,(R (R Z7704 u35 35) u99 99),Z3035,Z3035⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5061,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1639 32),(R Z6052 u83 83),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2430 112),(R (R (R Z7137 u35 35) u71 71) u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3206,Z7822,Z3206,Z3206⟩⟩,⟨⟨Z1137,Z5284,Z1137,Z1137⟩,⟨Z1934,Z6378,Z1934,Z1934⟩,⟨Z2674,(R (R Z7453 u35 35) u99 99),Z2674,Z2674⟩,Z3488⟩⟩,⟨⟨⟨Z377,Z3832,Z377,Z377⟩,⟨Z1354,Z5597,Z1354,Z1354⟩,⟨Z2159,(R (R Z6598 u35 35) u99 99),Z2159,Z2159⟩,⟨Z2892,(R Z7632 u83 83),Z2892,Z2892⟩⟩,⟨⟨Z660,Z4817,Z660,Z660⟩,⟨Z1513,Z5825,Z1513,Z1513⟩,⟨Z2329,(R Z6946 u83 83),Z2329,Z2329⟩,⟨Z3080,(R (R Z7735 u35 35) u99 99),Z3080,Z3080⟩⟩,⟨⟨Z991,Z5109,Z991,Z991⟩,⟨(R u96 Z1657 96),(R Z6130 u71 71),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2473 112),Z7198,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3261⟩,⟨⟨Z1163,Z5362,Z1163,Z1163⟩,⟨Z1962,(R Z6422 u83 83),Z1962,Z1962⟩,⟨(R u113 Z2726 113),(R Z7491 u83 83),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u9 Z460 9),Z3868,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R Z1408 u83 83),Z5679,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨Z2183,Z6664,Z2183,Z2183⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7654 u35 35) u99 99),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z703,Z4870,Z703,Z703⟩,⟨(R u96 Z1548 96),Z5865,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2345,(R (R Z7004 u35 35) u99 99),Z2345,Z2345⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7774 u35 35) u99 99),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5184,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1831,(R Z6182 u83 83),Z1831,Z1831⟩,⟨(R u113 Z2515 113),(R (R Z7259 u35 35) u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3335⟩,⟨⟨(R u32 Z1215 32),Z5422,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1993,Z6462,Z1993,Z1993⟩,⟨Z2772,(R (R Z7536 u35 35) u99 99),Z2772,Z2772⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3675,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1287,Z5504,Z1287,Z1287⟩,⟨(R u112 Z2064 112),Z6528,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2797,(R Z7583 u83 83),Z2797,Z2797⟩⟩,⟨⟨(R u75 (R u67 Z555 67) 75),Z4751,(R u75 (R u67 Z555 67) 75),(R u75 (R u67 Z555 67) 75)⟩,⟨Z1466,Z5745,Z1466,Z1466⟩,⟨(R u48 Z2255 48),(R (R (R Z6755 u35 35) u68 68) u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z2998,Z7685,Z2998,Z2998⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4967,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1604 96),(R (R (R Z5994 u35 35) u68 68) u99 99),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2390 112),(R (R Z7099 u71 71) u83 83),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3175,(R (R Z7794 u35 35) u99 99),Z3175,Z3175⟩⟩,⟨⟨Z1121,Z5255,Z1121,Z1121⟩,⟨Z1905,Z6328,Z1905,Z1905⟩,⟨Z2628,Z7427,Z2628,Z2628⟩,Z3437⟩⟩,⟨⟨⟨Z320,Z3787,Z320,Z320⟩,⟨Z1335,Z5558,Z1335,Z1335⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z6578 u35 35) u99 99),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2865,(R (R (R Z7603 u35 35) u83 83) u99 99),Z2865,Z2865⟩⟩,⟨⟨Z621,Z4784,Z621,Z621⟩,⟨Z1501,Z5794,Z1501,Z1501⟩,⟨Z2305,(R (R (R Z6849 u35 35) u68 68) u99 99),Z2305,Z2305⟩,⟨(R Z3047 u115 115),Z7712,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z922,Z5071,Z922,Z922⟩,⟨(R u96 Z1645 96),Z6084,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z7141 u35 35) u71 71) u99 99),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3211,Z7828,Z3211,Z3211⟩⟩,⟨⟨Z1141,Z5298,Z1141,Z1141⟩,⟨Z1946,Z6398,Z1946,Z1946⟩,⟨(R Z2678 u115 115),(R (R Z7457 u35 35) u99 99),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3495⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),Z3848,(R (R Z400 u68 68) u71 71),(R (R Z400 u68 68) u71 71)⟩,⟨Z1360,Z5624,Z1360,Z1360⟩,⟨Z2166,Z6608,Z2166,Z2166⟩,⟨(R u113 Z2928 113),Z7637,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4839,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1517,Z5833,Z1517,Z1517⟩,⟨Z2333,(R (R (R Z6962 u35 35) u83 83) u99 99),Z2333,Z2333⟩,⟨Z3093,(R (R Z7739 u35 35) u99 99),Z3093,Z3093⟩⟩,⟨⟨Z1005,Z5144,Z1005,Z1005⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z6136 u35 35) u71 71) u99 99),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2477 112),(R Z7217 u83 83),(R u112 Z2477 112),(R u112 Z2477 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z1173,Z5377,Z1173,Z1173⟩,⟨Z1968,(R Z6430 u83 83),Z1968,Z1968⟩,⟨Z2749,Z7504,Z2749,Z2749⟩,Z3559⟩⟩,⟨⟨⟨Z472,Z3873,Z472,Z472⟩,⟨(R u32 Z1425 32),Z5692,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2187,Z6676,Z2187,Z2187⟩,⟨Z2973,(R (R Z7658 u35 35) u99 99),Z2973,Z2973⟩⟩,⟨⟨Z719,Z4882,Z719,Z719⟩,⟨(R u96 Z1558 96),Z5872,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2351 48),(R (R Z7008 u35 35) u99 99),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3141,(R (R Z7778 u35 35) u99 99),Z3141,Z3141⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5191,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1844,Z6212,Z1844,Z1844⟩,⟨(R u113 Z2551 113),(R (R Z7263 u35 35) u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3352⟩,⟨⟨(R u32 Z1221 32),Z5430,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2024 u99 99),Z6472,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2776,Z7541,Z2776,Z2776⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3654,Z159,Z159⟩,⟨(R u96 Z1241 96),Z5473,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2035 48),Z6484,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2782,(R Z7567 u83 83),Z2782,Z2782⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3878,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1440 96),Z5707,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u75 Z2225 75),Z6692,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z2987,Z7664,Z2987,Z2987⟩⟩,⟨⟨Z738,Z4903,Z738,Z738⟩,⟨(R u32 Z1574 32),Z5951,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2363 48),Z7020,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3152,(R (R Z7783 u35 35) u99 99),Z3152,Z3152⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5208,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R (R Z1867 u68 68) u99 99),(R Z6300 u83 83),(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨(R u113 Z2556 113),Z7272,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3380⟩⟩,⟨⟨⟨Z288,Z3715,Z288,Z288⟩,⟨(R (R Z1305 u73 73) u81 81),Z5523,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2073 112),Z6548,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2822,(R Z7590 u83 83),Z2822,Z2822⟩⟩,⟨⟨Z565,Z4760,Z565,Z565⟩,⟨Z1481,Z5759,Z1481,Z1481⟩,⟨(R u112 Z2273 112),(R (R (R Z6797 u35 35) u68 68) u99 99),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u51 Z3007 51),(R (R Z7697 u35 35) u99 99),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5028,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1624,(R Z6014 u68 68),Z1624,Z1624⟩,⟨(R u48 Z2407 48),(R (R (R Z7109 u35 35) u71 71) u99 99),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3184,Z7803,Z3184,Z3184⟩⟩,⟨⟨Z1127,Z5265,Z1127,Z1127⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6350 u83 83),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2646,Z7437,Z2646,Z2646⟩,Z3455⟩⟩,⟨⟨⟨Z354,Z3823,Z354,Z354⟩,⟨Z1341,Z5576,Z1341,Z1341⟩,⟨Z2144,(R (R Z6588 u35 35) u99 99),Z2144,Z2144⟩,⟨Z2872,(R Z7614 u83 83),Z2872,Z2872⟩⟩,⟨⟨(R u9 Z630 9),Z4799,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1506,Z5810,Z1506,Z1506⟩,⟨Z2314,(R (R (R Z6854 u35 35) u68 68) u99 99),Z2314,Z2314⟩,⟨Z3054,Z7719,Z3054,Z3054⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5083,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1650 96),(R Z6102 u71 71),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2457 48),(R Z7153 u71 71),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3236,Z7842,Z3236,Z3236⟩⟩,⟨⟨Z1146,Z5309,Z1146,Z1146⟩,⟨Z1954,(R Z6410 u83 83),Z1954,Z1954⟩,⟨(R u113 Z2713 113),Z7469,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3515⟩⟩,⟨⟨⟨(R u9 (R u1 Z411 1) 9),Z3860,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u75 Z1389 75),Z5651,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2171,Z6636,Z2171,Z2171⟩,⟨(R u113 Z2937 113),Z7642,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z678,Z4857,Z678,Z678⟩,⟨(R u32 Z1531 32),Z5846,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2338,(R (R Z6983 u35 35) u99 99),Z2338,Z2338⟩,⟨Z3105,Z7756,Z3105,Z3105⟩⟩,⟨⟨(R (R Z1036 u68 68) u83 83),Z5158,(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨Z1755,(R Z6150 u71 71),Z1755,Z1755⟩,⟨(R u112 Z2482 112),Z7228,(R u112 Z2482 112),(R u112 Z2482 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z1197 u71 71) u83 83),Z5389,(R (R Z1197 u71 71) u83 83),(R (R Z1197 u71 71) u83 83)⟩,⟨Z1973,(R Z6442 u83 83),Z1973,Z1973⟩,⟨(R (R Z2757 u50 50) u53 53),Z7525,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3661,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1247 96),Z5480,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2044 48),(R (R Z6498 u35 35) u99 99),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2786,(R Z7572 u83 83),Z2786,Z2786⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3885,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1450 96),Z5727,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u75 Z2234 75),Z6710,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z2991,Z7671,Z2991,Z2991⟩⟩,⟨⟨Z748,Z4921,Z748,Z748⟩,⟨(R u32 Z1580 32),(R Z5962 u68 68),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2377 112),(R (R (R Z7044 u35 35) u71 71) u99 99),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3156,(R (R Z7787 u35 35) u99 99),Z3156,Z3156⟩⟩,⟨⟨Z1102,Z5223,Z1102,Z1102⟩,⟨Z1871,Z6312,Z1871,Z1871⟩,⟨(R u51 (R u49 Z2576 49) 51),Z7288,(R u51 (R u49 Z2576 49) 51),(R u51 (R u49 Z2576 49) 51)⟩,Z3393⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3758,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1315,Z5531,Z1315,Z1315⟩,⟨Z2084,Z6564,Z2084,Z2084⟩,⟨(R Z2835 u115 115),(R Z7596 u83 83),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R Z590 u11 11),Z4768,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1485,Z5773,Z1485,Z1485⟩,⟨(R u112 Z2280 112),(R (R (R Z6820 u35 35) u68 68) u99 99),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3029,(R (R Z7701 u35 35) u99 99),Z3029,Z3029⟩⟩,⟨⟨Z894,Z5055,Z894,Z894⟩,⟨(R u32 Z1631 32),(R Z6026 u68 68),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2411 48),(R Z7121 u71 71),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3193,Z7817,Z3193,Z3193⟩⟩,⟨⟨Z1131,Z5272,Z1131,Z1131⟩,⟨Z1930,(R (R Z6368 u35 35) u99 99),Z1930,Z1930⟩,⟨Z2671,(R (R Z7444 u35 35) u99 99),Z2671,Z2671⟩,Z3462⟩⟩,⟨⟨⟨Z360,Z3829,Z360,Z360⟩,⟨Z1349,Z5583,Z1349,Z1349⟩,⟨Z2153,(R (R Z6594 u35 35) u99 99),Z2153,Z2153⟩,⟨Z2888,(R Z7619 u83 83),Z2888,Z2888⟩⟩,⟨⟨Z647,Z4807,Z647,Z647⟩,⟨Z1510,Z5814,Z1510,Z1510⟩,⟨Z2326,(R (R Z6908 u35 35) u99 99),Z2326,Z2326⟩,⟨Z3075,Z7732,Z3075,Z3075⟩⟩,⟨⟨(R u51 Z945 51),Z5104,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u96 Z1654 96),(R (R Z6120 u71 71) u83 83),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2465 48),(R Z7164 u71 71),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3255⟩,⟨⟨Z1159,Z5328,Z1159,Z1159⟩,⟨Z1958,(R (R (R Z6415 u35 35) u83 83) u99 99),Z1958,Z1958⟩,⟨(R u113 Z2720 113),Z7475,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3522⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),Z3864,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1399,Z5662,Z1399,Z1399⟩,⟨Z2180,Z6652,Z2180,Z2180⟩,⟨Z2958,Z7646,Z2958,Z2958⟩⟩,⟨⟨Z695,Z4867,Z695,Z695⟩,⟨(R u32 Z1535 32),Z5859,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2342,(R (R Z7001 u35 35) u99 99),Z2342,Z2342⟩,⟨Z3121,(R (R Z7771 u35 35) u99 99),Z3121,Z3121⟩⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z5177,(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6160 u71 71),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2487 112),(R (R Z7248 u35 35) u99 99),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3328⟩,⟨⟨(R u32 Z1203 32),Z5414,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1977,Z6454,Z1977,Z1977⟩,⟨Z2769,(R (R Z7533 u35 35) u99 99),Z2769,Z2769⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨Z262,Z3668,Z262,Z262⟩,⟨(R (R Z1276 u17 17) u57 57),Z5499,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u48 Z2050 48),Z6516,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u51 Z2794 51),(R Z7578 u83 83),(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨(R u75 (R u67 Z546 67) 75),Z4737,(R u75 (R u67 Z546 67) 75),(R u75 (R u67 Z546 67) 75)⟩,⟨(R u96 Z1457 96),Z5737,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2249 48),(R (R (R (R Z6739 u35 35) u68 68) u71 71) u99 99),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z2995,Z7680,Z2995,Z2995⟩⟩,⟨⟨(R u75 Z769 75),Z4932,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u96 Z1601 96),(R Z5982 u68 68),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2387 112),(R (R Z7095 u71 71) u83 83),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3164,(R (R Z7791 u35 35) u99 99),Z3164,Z3164⟩⟩,⟨⟨Z1114,Z5248,Z1114,Z1114⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z6316 u35 35) u99 99),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z7417 u83 83),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3399⟩⟩,⟨⟨⟨Z308,Z3762,Z308,Z308⟩,⟨Z1327,Z5540,Z1327,Z1327⟩,⟨Z2112,(R (R Z6574 u35 35) u99 99),Z2112,Z2112⟩,⟨Z2840,(R (R (R Z7600 u35 35) u83 83) u99 99),Z2840,Z2840⟩⟩,⟨⟨(R Z617 u68 68),Z4775,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨Z1498,Z5787,Z1498,Z1498⟩,⟨(R u112 Z2287 112),(R (R (R Z6839 u35 35) u68 68) u99 99),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3041,Z7705,Z3041,Z3041⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5062,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1642 32),Z6054,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2431 112),(R (R (R Z7138 u35 35) u71 71) u99 99),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3207,Z7823,Z3207,Z3207⟩⟩,⟨⟨Z1138,Z5287,Z1138,Z1138⟩,⟨Z1941,Z6380,Z1941,Z1941⟩,⟨(R Z2675 u115 115),(R (R Z7454 u35 35) u99 99),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3489⟩⟩,⟨⟨⟨Z378,Z3842,Z378,Z378⟩,⟨Z1355,Z5603,Z1355,Z1355⟩,⟨Z2162,(R (R Z6600 u35 35) u99 99),Z2162,Z2162⟩,⟨(R u113 Z2921 113),(R (R Z7634 u35 35) u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4818,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1514,Z5827,Z1514,Z1514⟩,⟨Z2330,(R (R Z6950 u35 35) u99 99),Z2330,Z2330⟩,⟨Z3086,(R (R Z7736 u35 35) u99 99),Z3086,Z3086⟩⟩,⟨⟨Z992,Z5137,Z992,Z992⟩,⟨(R u96 Z1658 96),(R (R (R Z6133 u35 35) u71 71) u99 99),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2474 112),Z7204,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3262⟩,⟨⟨Z1164,Z5368,Z1164,Z1164⟩,⟨Z1963,(R Z6424 u83 83),Z1963,Z1963⟩,⟨Z2731,(R (R (R Z7492 u35 35) u83 83) u99 99),Z2731,Z2731⟩,Z3531⟩⟩,⟨⟨⟨(R u9 Z466 9),Z3869,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u32 Z1419 32),Z5681,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2184,Z6666,Z2184,Z2184⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7655 u35 35) u99 99),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z706,Z4874,Z706,Z706⟩,⟨(R u96 Z1549 96),Z5867,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2346,(R (R Z7005 u35 35) u99 99),Z2346,Z2346⟩,⟨Z3132,(R (R Z7775 u35 35) u99 99),Z3132,Z3132⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5185,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1833,(R Z6184 u83 83),Z1833,Z1833⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R Z7260 u35 35) u99 99),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3337⟩,⟨⟨(R u32 Z1216 32),Z5423,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1997,Z6464,Z1997,Z1997⟩,⟨Z2773,(R (R Z7537 u35 35) u99 99),Z2773,Z2773⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3677,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1293,Z5505,Z1293,Z1293⟩,⟨(R u112 Z2065 112),Z6530,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u51 Z2804 51),(R Z7584 u83 83),(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨(R u75 (R u67 Z556 67) 75),Z4752,(R u75 (R u67 Z556 67) 75),(R u75 (R u67 Z556 67) 75)⟩,⟨Z1475,Z5746,Z1475,Z1475⟩,⟨(R u48 Z2259 48),(R Z6756 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z2999,Z7687,Z2999,Z2999⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4993,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1605 96),(R (R (R Z5996 u35 35) u68 68) u99 99),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2402 48),(R (R Z7102 u71 71) u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3176,(R (R Z7795 u35 35) u99 99),Z3176,Z3176⟩⟩,⟨⟨Z1122,Z5257,Z1122,Z1122⟩,⟨Z1911,Z6336,Z1911,Z1911⟩,⟨(R u51 Z2633 51),Z7428,(R u51 Z2633 51),(R u51 Z2633 51)⟩,Z3439⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3810,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1336,Z5562,Z1336,Z1336⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z6580 u35 35) u99 99),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2866,(R (R (R Z7604 u35 35) u83 83) u99 99),Z2866,Z2866⟩⟩,⟨⟨Z622,Z4785,Z622,Z622⟩,⟨Z1502,Z5795,Z1502,Z1502⟩,⟨Z2307,(R (R (R Z6850 u35 35) u68 68) u99 99),Z2307,Z2307⟩,⟨(R Z3049 u115 115),Z7713,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z924,Z5072,Z924,Z924⟩,⟨(R u96 Z1646 96),Z6086,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2435 112),(R (R (R Z7142 u35 35) u71 71) u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3222,Z7829,Z3222,Z3222⟩⟩,⟨⟨Z1142,Z5303,Z1142,Z1142⟩,⟨Z1948,Z6400,Z1948,Z1948⟩,⟨(R Z2679 u115 115),(R (R Z7458 u35 35) u99 99),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3496⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u71 71),Z3849,(R (R Z401 u68 68) u71 71),(R (R Z401 u68 68) u71 71)⟩,⟨Z1362,Z5631,Z1362,Z1362⟩,⟨Z2167,Z6612,Z2167,Z2167⟩,⟨(R u113 Z2930 113),Z7638,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4840,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1518,Z5834,Z1518,Z1518⟩,⟨Z2334,(R Z6964 u83 83),Z2334,Z2334⟩,⟨Z3099,(R (R Z7740 u35 35) u99 99),Z3099,Z3099⟩⟩,⟨⟨Z1014,Z5145,Z1014,Z1014⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6138 u71 71),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2478 112),(R (R (R Z7218 u35 35) u83 83) u99 99),(R u112 Z2478 112),(R u112 Z2478 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z1178,Z5378,Z1178,Z1178⟩,⟨Z1969,(R Z6432 u83 83),Z1969,Z1969⟩,⟨Z2750,Z7511,Z2750,Z2750⟩,Z3560⟩⟩,⟨⟨⟨Z497,Z3874,Z497,Z497⟩,⟨(R u32 Z1426 32),Z5697,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2188,Z6678,Z2188,Z2188⟩,⟨Z2976,(R (R Z7659 u35 35) u99 99),Z2976,Z2976⟩⟩,⟨⟨Z720,Z4888,Z720,Z720⟩,⟨(R u96 Z1559 96),Z5879,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2352 48),Z7010,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3144,(R (R Z7779 u35 35) u99 99),Z3144,Z3144⟩⟩,⟨⟨Z1070,Z5193,Z1070,Z1070⟩,⟨Z1856,Z6224,Z1856,Z1856⟩,⟨(R u113 Z2552 113),(R (R Z7264 u35 35) u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3357⟩,⟨⟨(R u96 Z1229 96),Z5453,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2025 u71 71) u99 99),Z6474,(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,⟨Z2778,Z7543,Z2778,Z2778⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z3656,Z160,Z160⟩,⟨(R u96 Z1242 96),Z5474,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2038 48),Z6488,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2783,(R Z7568 u83 83),Z2783,Z2783⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3879,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1444 96),Z5712,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2227,Z6696,Z2227,Z2227⟩,⟨Z2988,Z7665,Z2988,Z2988⟩⟩,⟨⟨Z739,Z4905,Z739,Z739⟩,⟨(R u32 Z1575 32),(R Z5954 u68 68),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),Z7029,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3153,(R (R Z7784 u35 35) u99 99),Z3153,Z3153⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5210,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R Z1868 u68 68) u99 99),Z6304,(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,⟨(R u113 Z2557 113),Z7278,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3382⟩⟩,⟨⟨⟨Z289,Z3733,Z289,Z289⟩,⟨(R (R Z1306 u73 73) u81 81),Z5524,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2074 112),Z6552,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2823,(R Z7591 u83 83),Z2823,Z2823⟩⟩,⟨⟨Z579,Z4761,Z579,Z579⟩,⟨Z1482,Z5760,Z1482,Z1482⟩,⟨(R u112 Z2274 112),(R (R Z6808 u68 68) u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u51 Z3008 51),(R (R Z7698 u35 35) u99 99),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5030,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1627 32),(R Z6020 u68 68),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2408 48),(R Z7115 u71 71),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3189,Z7805,Z3189,Z3189⟩⟩,⟨⟨Z1128,Z5266,Z1128,Z1128⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6352 u83 83),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2647,Z7438,Z2647,Z2647⟩,Z3456⟩⟩,⟨⟨⟨Z356,Z3826,Z356,Z356⟩,⟨Z1342,Z5579,Z1342,Z1342⟩,⟨Z2145,(R (R Z6590 u35 35) u99 99),Z2145,Z2145⟩,⟨Z2873,(R Z7615 u83 83),Z2873,Z2873⟩⟩,⟨⟨(R u9 Z631 9),Z4801,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨Z1507,Z5811,Z1507,Z1507⟩,⟨Z2315,(R (R (R Z6855 u35 35) u68 68) u99 99),Z2315,Z2315⟩,⟨Z3056,Z7720,Z3056,Z3056⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5088,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1651 96),(R Z6110 u71 71),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2458 48),(R Z7154 u71 71),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3248,Z7844,Z3248,Z3248⟩⟩,⟨⟨Z1147,Z5311,Z1147,Z1147⟩,⟨Z1955,(R Z6412 u83 83),Z1955,Z1955⟩,⟨(R u113 Z2714 113),Z7470,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u9 (R u1 Z414 1) 9),Z3861,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨Z1390,Z5654,Z1390,Z1390⟩,⟨Z2172,Z6640,Z2172,Z2172⟩,⟨(R u113 Z2939 113),(R (R Z7643 u35 35) u99 99),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z679,Z4858,Z679,Z679⟩,⟨(R u32 Z1532 32),Z5848,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2339,(R (R Z6992 u35 35) u99 99),Z2339,Z2339⟩,⟨Z3108,Z7758,Z3108,Z3108⟩⟩,⟨⟨(R Z1037 u83 83),Z5160,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R Z1759 u97 97),(R Z6152 u71 71),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2483 112),(R (R Z7229 u35 35) u99 99),(R u112 Z2483 112),(R u112 Z2483 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z1198 u71 71),Z5393,(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨Z1974,(R Z6444 u83 83),Z1974,Z1974⟩,⟨(R (R Z2759 u50 50) u53 53),Z7526,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3663,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1254,Z5484,Z1254,Z1254⟩,⟨(R u48 Z2045 48),(R (R Z6500 u35 35) u99 99),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2787,(R Z7573 u83 83),Z2787,Z2787⟩⟩,⟨⟨(R u75 (R u67 Z543 67) 75),Z3886,(R u75 (R u67 Z543 67) 75),(R u75 (R u67 Z543 67) 75)⟩,⟨(R u96 Z1451 96),Z5728,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2236 u99 99),Z6712,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2992,Z7672,Z2992,Z2992⟩⟩,⟨⟨(R Z749 u11 11),Z4925,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1582 32),(R Z5964 u68 68),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2378 112),(R (R (R Z7073 u35 35) u71 71) u99 99),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3157,(R (R Z7788 u35 35) u99 99),Z3157,Z3157⟩⟩,⟨⟨Z1103,Z5225,Z1103,Z1103⟩,⟨Z1873,(R (R Z6313 u35 35) u99 99),Z1873,Z1873⟩,⟨(R u51 (R u49 Z2577 49) 51),(R (R Z7402 u35 35) u99 99),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,Z3394⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3759,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1316,Z5534,Z1316,Z1316⟩,⟨(R u9 Z2090 9),(R (R Z6570 u35 35) u99 99),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R Z2836 u115 115),(R (R (R Z7597 u35 35) u83 83) u99 99),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z591,Z4769,Z591,Z591⟩,⟨Z1486,Z5782,Z1486,Z1486⟩,⟨(R u112 Z2281 112),(R Z6821 u68 68),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3031,(R (R Z7702 u35 35) u99 99),Z3031,Z3031⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5058,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u32 Z1632 32),(R Z6030 u71 71),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2428 112),(R Z7123 u71 71),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3201,Z7820,Z3201,Z3201⟩⟩,⟨⟨Z1133,Z5277,Z1133,Z1133⟩,⟨Z1931,Z6370,Z1931,Z1931⟩,⟨Z2672,Z7446,Z2672,Z2672⟩,Z3463⟩⟩,⟨⟨⟨Z365,Z3830,Z365,Z365⟩,⟨Z1350,Z5585,Z1350,Z1350⟩,⟨Z2156,(R (R Z6595 u35 35) u99 99),Z2156,Z2156⟩,⟨Z2890,(R Z7621 u83 83),Z2890,Z2890⟩⟩,⟨⟨Z648,Z4814,Z648,Z648⟩,⟨Z1511,Z5815,Z1511,Z1511⟩,⟨Z2327,(R (R Z6937 u35 35) u99 99),Z2327,Z2327⟩,⟨Z3077,(R (R Z7733 u35 35) u99 99),Z3077,Z3077⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5106,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1655 96),(R Z6122 u71 71),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2471 48),(R (R Z7193 u35 35) u99 99),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3258⟩,⟨⟨Z1160,Z5330,Z1160,Z1160⟩,⟨Z1959,(R (R (R Z6416 u35 35) u83 83) u99 99),Z1959,Z1959⟩,⟨(R u113 Z2724 113),Z7484,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),Z3865,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u75 Z1402 75),Z5671,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2181,Z6656,Z2181,Z2181⟩,⟨Z2959,(R (R Z7652 u35 35) u99 99),Z2959,Z2959⟩⟩,⟨⟨Z697,Z4868,Z697,Z697⟩,⟨(R u96 Z1546 96),Z5861,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2343,(R (R Z7002 u35 35) u99 99),Z2343,Z2343⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7772 u35 35) u99 99),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R Z1041 u68 68),Z5178,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6166 u71 71),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u113 Z2507 113),(R (R Z7257 u35 35) u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3331⟩,⟨⟨(R u32 Z1206 32),Z5416,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1981,(R (R Z6458 u35 35) u99 99),Z1981,Z1981⟩,⟨Z2770,(R (R Z7534 u35 35) u99 99),Z2770,Z2770⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨Z263,Z3670,Z263,Z263⟩,⟨Z1281,Z5501,Z1281,Z1281⟩,⟨(R u112 Z2058 112),Z6520,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2795,(R (R (R Z7579 u35 35) u83 83) u99 99),Z2795,Z2795⟩⟩,⟨⟨(R u75 (R u67 Z547 67) 75),Z4739,(R u75 (R u67 Z547 67) 75),(R u75 (R u67 Z547 67) 75)⟩,⟨(R u96 Z1458 96),Z5743,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2253 48),(R (R Z6751 u68 68) u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z2996,Z7681,Z2996,Z2996⟩⟩,⟨⟨(R Z774 u71 71),Z4937,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u96 Z1602 96),(R Z5986 u68 68),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2388 112),(R (R Z7096 u71 71) u83 83),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3165,(R (R Z7792 u35 35) u99 99),Z3165,Z3165⟩⟩,⟨⟨Z1115,Z5249,Z1115,Z1115⟩,⟨Z1899,Z6320,Z1899,Z1899⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7419 u83 83),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3433⟩⟩,⟨⟨⟨Z309,Z3763,Z309,Z309⟩,⟨Z1329,Z5541,Z1329,Z1329⟩,⟨Z2115,(R (R Z6575 u35 35) u99 99),Z2115,Z2115⟩,⟨Z2841,(R (R (R Z7601 u35 35) u83 83) u99 99),Z2841,Z2841⟩⟩,⟨⟨Z618,Z4778,Z618,Z618⟩,⟨Z1499,Z5788,Z1499,Z1499⟩,⟨Z2292,(R Z6842 u68 68),Z2292,Z2292⟩,⟨Z3044,Z7706,Z3044,Z3044⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5065,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1643 96),(R (R Z6066 u35 35) u99 99),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z7139 u35 35) u71 71) u99 99),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3208,Z7825,Z3208,Z3208⟩⟩,⟨⟨Z1139,Z5293,Z1139,Z1139⟩,⟨Z1943,Z6386,Z1943,Z1943⟩,⟨(R Z2676 u115 115),(R (R Z7455 u35 35) u99 99),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3491⟩⟩,⟨⟨⟨Z379,Z3845,Z379,Z379⟩,⟨Z1356,Z5616,Z1356,Z1356⟩,⟨Z2164,Z6604,Z2164,Z2164⟩,⟨(R u113 Z2924 113),Z7635,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4820,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1515,Z5831,Z1515,Z1515⟩,⟨Z2331,(R Z6960 u83 83),Z2331,Z2331⟩,⟨Z3088,(R (R Z7737 u35 35) u99 99),Z3088,Z3088⟩⟩,⟨⟨Z993,Z5140,Z993,Z993⟩,⟨Z1712,(R (R (R Z6134 u35 35) u71 71) u99 99),Z1712,Z1712⟩,⟨(R u112 Z2475 112),(R (R Z7206 u35 35) u99 99),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3264⟩,⟨⟨Z1165,Z5374,Z1165,Z1165⟩,⟨Z1966,(R Z6426 u83 83),Z1966,Z1966⟩,⟨Z2734,(R Z7494 u83 83),Z2734,Z2734⟩,Z3533⟩⟩,⟨⟨⟨(R u9 Z469 9),Z3870,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1420 32),Z5684,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2185,Z6668,Z2185,Z2185⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7656 u35 35) u99 99),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z714,Z4875,Z714,Z714⟩,⟨(R u96 Z1556 96),Z5870,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2347,(R (R Z7006 u35 35) u99 99),Z2347,Z2347⟩,⟨Z3133,(R (R Z7776 u35 35) u99 99),Z3133,Z3133⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5186,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1834,Z6190,Z1834,Z1834⟩,⟨(R u113 Z2549 113),(R (R Z7261 u35 35) u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3339⟩,⟨⟨(R u32 Z1218 32),Z5425,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2006,Z6468,Z2006,Z2006⟩,⟨Z2774,(R (R Z7538 u35 35) u99 99),Z2774,Z2774⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3703,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5507,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2067 112),Z6532,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u51 Z2805 51),(R Z7586 u83 83),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨(R u75 Z557 75),Z4754,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1476,Z5748,Z1476,Z1476⟩,⟨(R u48 Z2260 48),(R Z6758 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u51 Z3004 51),(R (R Z7688 u35 35) u99 99),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5001,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1606 96),(R Z5998 u68 68),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2403 48),(R (R Z7104 u71 71) u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3180,(R (R Z7796 u35 35) u99 99),Z3180,Z3180⟩⟩,⟨⟨Z1124,Z5260,Z1124,Z1124⟩,⟨(R Z1918 u97 97),Z6340,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u51 Z2634 51),Z7434,(R u51 Z2634 51),(R u51 Z2634 51)⟩,Z3451⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3813,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1338,Z5564,Z1338,Z1338⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z6582 u35 35) u99 99),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2867,(R Z7605 u83 83),Z2867,Z2867⟩⟩,⟨⟨(R u9 Z624 9),Z4787,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1503,Z5801,Z1503,Z1503⟩,⟨Z2311,(R (R (R Z6851 u35 35) u68 68) u99 99),Z2311,Z2311⟩,⟨(R Z3050 u115 115),Z7714,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z927,Z5073,Z927,Z927⟩,⟨(R u96 Z1647 96),Z6092,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2436 112),(R (R (R Z7143 u35 35) u71 71) u99 99),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3228,Z7833,Z3228,Z3228⟩⟩,⟨⟨Z1143,Z5304,Z1143,Z1143⟩,⟨Z1950,(R Z6402 u83 83),Z1950,Z1950⟩,⟨Z2680,(R (R Z7459 u35 35) u99 99),Z2680,Z2680⟩,Z3500⟩⟩,⟨⟨⟨(R Z403 u71 71),Z3854,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨Z1371,Z5637,Z1371,Z1371⟩,⟨Z2168,Z6616,Z2168,Z2168⟩,⟨(R u113 Z2933 113),Z7639,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z671,Z4846,Z671,Z671⟩,⟨(R u32 Z1520 32),Z5836,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2335,(R Z6969 u83 83),Z2335,Z2335⟩,⟨Z3101,Z7742,Z3101,Z3101⟩⟩,⟨⟨Z1015,Z5146,Z1015,Z1015⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6142 u71 71),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2479 112),(R Z7220 u83 83),(R u112 Z2479 112),(R u112 Z2479 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z1189,Z5379,Z1189,Z1189⟩,⟨Z1970,(R Z6434 u83 83),Z1970,Z1970⟩,⟨Z2754,(R (R Z7513 u35 35) u99 99),Z2754,Z2754⟩,Z3561⟩⟩,⟨⟨⟨Z498,Z3875,Z498,Z498⟩,⟨(R u32 Z1430 32),Z5701,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2189,Z6680,Z2189,Z2189⟩,⟨Z2978,Z7660,Z2978,Z2978⟩⟩,⟨⟨Z721,Z4896,Z721,Z721⟩,⟨(R u96 Z1560 96),Z5907,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2360 48),Z7016,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3146,(R (R Z7780 u35 35) u99 99),Z3146,Z3146⟩⟩,⟨⟨Z1077,Z5196,Z1077,Z1077⟩,⟨Z1858,Z6228,Z1858,Z1858⟩,⟨(R u113 Z2553 113),Z7265,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3372⟩,⟨⟨(R u96 Z1232 96),Z5459,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2027 u71 71),Z6476,(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨Z2779,Z7546,Z2779,Z2779⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z3658,Z161,Z161⟩,⟨(R u96 Z1244 96),Z5476,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2039 48),Z6490,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2784,(R (R (R Z7569 u35 35) u83 83) u99 99),Z2784,Z2784⟩⟩,⟨⟨(R Z508 u73 73),Z3880,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1445 96),Z5720,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u75 Z2228 75),Z6704,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z2989,Z7666,Z2989,Z2989⟩⟩,⟨⟨Z740,Z4910,Z740,Z740⟩,⟨(R u32 Z1576 32),(R Z5956 u68 68),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2375 112),Z7034,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3154,(R (R Z7785 u35 35) u99 99),Z3154,Z3154⟩⟩,⟨⟨Z1095,Z5211,Z1095,Z1095⟩,⟨(R (R Z1869 u68 68) u99 99),Z6306,(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R u113 Z2558 113),Z7280,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3384⟩⟩,⟨⟨⟨Z293,Z3741,Z293,Z293⟩,⟨Z1307,Z5526,Z1307,Z1307⟩,⟨(R u112 Z2076 112),Z6556,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2833,(R Z7592 u83 83),Z2833,Z2833⟩⟩,⟨⟨(R Z586 u11 11),Z4762,(R Z586 u11 11),(R Z586 u11 11)⟩,⟨Z1483,Z5764,Z1483,Z1483⟩,⟨(R u112 Z2275 112),(R (R (R (R Z6809 u35 35) u68 68) u83 83) u99 99),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3009,(R (R Z7699 u35 35) u99 99),Z3009,Z3009⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5041,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1628 32),(R Z6022 u68 68),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2409 48),(R (R (R Z7119 u35 35) u71 71) u99 99),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3191,Z7807,Z3191,Z3191⟩⟩,⟨⟨Z1129,Z5267,Z1129,Z1129⟩,⟨Z1924,Z6354,Z1924,Z1924⟩,⟨Z2648,Z7439,Z2648,Z2648⟩,Z3458⟩⟩,⟨⟨⟨Z357,Z3827,Z357,Z357⟩,⟨Z1343,Z5580,Z1343,Z1343⟩,⟨Z2146,(R (R Z6592 u35 35) u99 99),Z2146,Z2146⟩,⟨Z2876,(R Z7616 u83 83),Z2876,Z2876⟩⟩,⟨⟨Z634,Z4805,Z634,Z634⟩,⟨Z1508,Z5812,Z1508,Z1508⟩,⟨Z2317,(R Z6863 u68 68),Z2317,Z2317⟩,⟨Z3068,Z7722,Z3068,Z3068⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5095,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1652 96),(R Z6114 u71 71),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2461 48),(R Z7156 u71 71),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3250,Z7848,Z3250,Z3250⟩⟩,⟨⟨Z1148,Z5313,Z1148,Z1148⟩,⟨Z1956,(R (R (R Z6413 u35 35) u83 83) u99 99),Z1956,Z1956⟩,⟨(R u113 Z2718 113),Z7472,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u9 (R u1 Z415 1) 9),Z3862,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u75 Z1396 75),Z5658,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2177,Z6644,Z2177,Z2177⟩,⟨Z2942,Z7644,Z2942,Z2942⟩⟩,⟨⟨Z680,Z4860,Z680,Z680⟩,⟨(R u32 Z1533 32),Z5849,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2340,Z6994,Z2340,Z2340⟩,⟨Z3109,(R (R Z7769 u35 35) u99 99),Z3109,Z3109⟩⟩,⟨⟨(R (R Z1038 u68 68) u83 83),Z5164,(R (R Z1038 u68 68) u83 83),(R (R Z1038 u68 68) u83 83)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6154 u71 71),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2484 112),Z7230,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3318⟩,⟨⟨(R (R Z1199 u71 71) u83 83),Z5394,(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,⟨Z1975,Z6450,Z1975,Z1975⟩,⟨Z2764,(R (R Z7531 u35 35) u99 99),Z2764,Z2764⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨Z247,Z3665,Z247,Z247⟩,⟨(R u9 Z1257 9),Z5486,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u48 Z2047 48),Z6508,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u51 Z2792 51),(R Z7576 u83 83),(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨(R u75 Z544 75),Z4733,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1452 96),Z5731,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2243 48),(R Z6721 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z2993,Z7675,Z2993,Z2993⟩⟩,⟨⟨(R u75 Z762 75),Z4926,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1599 96),(R Z5974 u68 68),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2385 112),(R Z7075 u71 71),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3158,(R (R Z7789 u35 35) u99 99),Z3158,Z3158⟩⟩,⟨⟨Z1105,Z5230,Z1105,Z1105⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z6314 u35 35) u99 99),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2579 49) 51),(R Z7411 u83 83),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,Z3395⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3760,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1317,Z5537,Z1317,Z1317⟩,⟨(R (R Z2104 u33 33) u57 57),(R (R Z6572 u35 35) u99 99),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z2838 u115 115),(R (R (R Z7598 u35 35) u83 83) u99 99),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R u75 Z594 75),Z4773,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨Z1489,Z5785,Z1489,Z1489⟩,⟨(R u112 Z2285 112),(R Z6823 u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3032,(R (R Z7703 u35 35) u99 99),Z3032,Z3032⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5059,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1636 32),(R Z6050 u83 83),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2429 112),(R (R (R Z7128 u35 35) u71 71) u99 99),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3205,Z7821,Z3205,Z3205⟩⟩,⟨⟨Z1134,Z5280,Z1134,Z1134⟩,⟨Z1932,Z6372,Z1932,Z1932⟩,⟨Z2673,Z7447,Z2673,Z2673⟩,Z3465⟩⟩,⟨⟨⟨Z372,Z3831,Z372,Z372⟩,⟨Z1353,Z5586,Z1353,Z1353⟩,⟨Z2158,(R (R Z6596 u35 35) u99 99),Z2158,Z2158⟩,⟨Z2891,(R Z7628 u83 83),Z2891,Z2891⟩⟩,⟨⟨Z654,Z4816,Z654,Z654⟩,⟨Z1512,Z5816,Z1512,Z1512⟩,⟨Z2328,Z6944,Z2328,Z2328⟩,⟨Z3078,(R (R Z7734 u35 35) u99 99),Z3078,Z3078⟩⟩,⟨⟨Z989,Z5107,Z989,Z989⟩,⟨(R u96 Z1656 96),(R Z6126 u71 71),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2472 112),Z7196,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3260⟩,⟨⟨Z1161,Z5332,Z1161,Z1161⟩,⟨Z1960,(R Z6418 u83 83),Z1960,Z1960⟩,⟨(R u113 Z2725 113),Z7488,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3525⟩⟩,⟨⟨⟨Z459,Z3866,Z459,Z459⟩,⟨(R u75 Z1405 75),Z5678,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2182,Z6660,Z2182,Z2182⟩,⟨Z2965,(R (R Z7653 u35 35) u99 99),Z2965,Z2965⟩⟩,⟨⟨Z702,Z4869,Z702,Z702⟩,⟨(R u96 Z1547 96),Z5864,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2344,(R (R Z7003 u35 35) u99 99),Z2344,Z2344⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7773 u35 35) u99 99),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z1042,Z5183,Z1042,Z1042⟩,⟨Z1818,Z6174,Z1818,Z1818⟩,⟨(R u113 Z2508 113),(R (R Z7258 u35 35) u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3333⟩,⟨⟨(R u32 Z1209 32),Z5419,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1992,(R (R Z6460 u35 35) u99 99),Z1992,Z1992⟩,⟨Z2771,(R (R Z7535 u35 35) u99 99),Z2771,Z2771⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨Z267,Z3672,Z267,Z267⟩,⟨Z1284,Z5502,Z1284,Z1284⟩,⟨(R u112 Z2061 112),Z6524,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2796,(R Z7582 u83 83),Z2796,Z2796⟩⟩,⟨⟨(R u75 Z548 75),Z4745,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1463,Z5744,Z1463,Z1463⟩,⟨(R u48 Z2254 48),(R Z6754 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z2997,Z7683,Z2997,Z2997⟩⟩,⟨⟨Z777,Z4942,Z777,Z777⟩,⟨(R u96 Z1603 96),(R Z5990 u68 68),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),(R (R (R (R Z7098 u35 35) u71 71) u83 83) u99 99),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3166,(R (R Z7793 u35 35) u99 99),Z3166,Z3166⟩⟩,⟨⟨Z1119,Z5253,Z1119,Z1119⟩,⟨Z1900,Z6324,Z1900,Z1900⟩,⟨(R u51 (R Z2600 u35 35) 51),(R (R Z7425 u35 35) u99 99),(R u51 (R Z2600 u35 35) 51),(R u51 (R Z2600 u35 35) 51)⟩,Z3434⟩⟩,⟨⟨⟨Z310,Z3764,Z310,Z310⟩,⟨Z1333,Z5543,Z1333,Z1333⟩,⟨Z2121,(R (R Z6576 u35 35) u99 99),Z2121,Z2121⟩,⟨Z2864,(R (R (R Z7602 u35 35) u83 83) u99 99),Z2864,Z2864⟩⟩,⟨⟨(R u9 Z619 9),Z4779,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨Z1500,Z5792,Z1500,Z1500⟩,⟨Z2295,(R (R (R Z6848 u35 35) u68 68) u99 99),Z2295,Z2295⟩,⟨(R Z3046 u115 115),Z7710,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z920,Z5068,Z920,Z920⟩,⟨(R u96 Z1644 96),(R (R Z6068 u35 35) u99 99),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z7140 u35 35) u71 71) u99 99),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3210,Z7827,Z3210,Z3210⟩⟩,⟨⟨Z1140,Z5297,Z1140,Z1140⟩,⟨Z1945,Z6392,Z1945,Z1945⟩,⟨(R Z2677 u115 115),(R (R Z7456 u35 35) u99 99),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3493⟩⟩,⟨⟨⟨Z395,Z3847,Z395,Z395⟩,⟨Z1359,Z5621,Z1359,Z1359⟩,⟨Z2165,Z6606,Z2165,Z2165⟩,⟨(R u113 Z2927 113),Z7636,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z667 u73 73),Z4837,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1516,Z5832,Z1516,Z1516⟩,⟨Z2332,(R Z6961 u83 83),Z2332,Z2332⟩,⟨Z3092,(R (R Z7738 u35 35) u99 99),Z3092,Z3092⟩⟩,⟨⟨Z999,Z5143,Z999,Z999⟩,⟨Z1723,(R (R (R Z6135 u35 35) u71 71) u99 99),Z1723,Z1723⟩,⟨(R u112 Z2476 112),Z7208,(R u112 Z2476 112),(R u112 Z2476 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z1167,Z5376,Z1167,Z1167⟩,⟨Z1967,(R Z6428 u83 83),Z1967,Z1967⟩,⟨Z2748,(R (R Z7503 u35 35) u99 99),Z2748,Z2748⟩,Z3536⟩⟩,⟨⟨⟨Z471,Z3871,Z471,Z471⟩,⟨(R u32 Z1424 32),Z5686,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2186,Z6672,Z2186,Z2186⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7657 u35 35) u99 99),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z715,Z4877,Z715,Z715⟩,⟨(R u96 Z1557 96),Z5871,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2349 48),(R (R Z7007 u35 35) u99 99),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3139,(R (R Z7777 u35 35) u99 99),Z3139,Z3139⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5189,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z1843 u35 35),(R (R Z6198 u35 35) u99 99),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u113 Z2550 113),(R (R Z7262 u35 35) u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3341⟩,⟨⟨(R u32 Z1219 32),Z5427,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2017,Z6470,Z2017,Z2017⟩,⟨Z2775,Z7540,Z2775,Z2775⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3708,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1302 u81 81),Z5508,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2070 112),(R (R Z6534 u35 35) u99 99),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2807,(R Z7587 u83 83),Z2807,Z2807⟩⟩,⟨⟨(R u75 (R u67 Z558 67) 75),Z4756,(R u75 (R u67 Z558 67) 75),(R u75 (R u67 Z558 67) 75)⟩,⟨Z1479,Z5751,Z1479,Z1479⟩,⟨(R u48 Z2261 48),(R (R (R Z6784 u35 35) u68 68) u99 99),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3005,Z7690,Z3005,Z3005⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5007,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1607 96),(R Z6008 u68 68),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2405 48),(R (R Z7106 u71 71) u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3181,Z7797,Z3181,Z3181⟩⟩,⟨⟨Z1125,Z5263,Z1125,Z1125⟩,⟨(R (R Z1919 u69 69) u97 97),Z6344,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u51 Z2638 51),(R (R Z7435 u35 35) u99 99),(R u51 Z2638 51),(R u51 Z2638 51)⟩,Z3452⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3816,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1339,Z5565,Z1339,Z1339⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z6584 u35 35) u99 99),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2869,(R Z7612 u83 83),Z2869,Z2869⟩⟩,⟨⟨(R u9 Z625 9),Z4789,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1504,Z5807,Z1504,Z1504⟩,⟨Z2312,(R (R (R Z6852 u35 35) u68 68) u99 99),Z2312,Z2312⟩,⟨(R Z3051 u115 115),Z7716,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5078,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1648 96),Z6098,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2437 112),(R (R (R Z7144 u35 35) u71 71) u99 99),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3234,Z7838,Z3234,Z3234⟩⟩,⟨⟨Z1144,Z5305,Z1144,Z1144⟩,⟨Z1951,(R Z6404 u83 83),Z1951,Z1951⟩,⟨(R u113 Z2708 113),(R (R Z7460 u35 35) u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3510⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z3858,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨Z1375,Z5646,Z1375,Z1375⟩,⟨Z2169,Z6630,Z2169,Z2169⟩,⟨(R u113 Z2934 113),Z7640,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z676,Z4848,Z676,Z676⟩,⟨(R u32 Z1522 32),Z5837,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2336,(R (R Z6973 u35 35) u99 99),Z2336,Z2336⟩,⟨Z3103,Z7748,Z3103,Z3103⟩⟩,⟨⟨Z1028,Z5147,Z1028,Z1028⟩,⟨Z1749,(R Z6146 u71 71),Z1749,Z1749⟩,⟨(R u112 Z2480 112),(R Z7221 u83 83),(R u112 Z2480 112),(R u112 Z2480 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z1195 u71 71) u83 83),Z5380,(R (R Z1195 u71 71) u83 83),(R (R Z1195 u71 71) u83 83)⟩,⟨Z1971,(R Z6436 u83 83),Z1971,Z1971⟩,⟨(R (R Z2755 u50 50) u53 53),Z7515,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3564⟩⟩,⟨⟨⟨Z501,Z3876,Z501,Z501⟩,⟨(R u32 Z1431 32),Z5704,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2218,Z6684,Z2218,Z2218⟩,⟨Z2984,Z7661,Z2984,Z2984⟩⟩,⟨⟨Z723,Z4900,Z723,Z723⟩,⟨(R u96 Z1561 96),Z5930,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2361 48),Z7018,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3147,(R (R Z7781 u35 35) u99 99),Z3147,Z3147⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5198,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R Z1865 u99 99),Z6294,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u113 Z2554 113),Z7266,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3375⟩,⟨⟨(R u96 Z1235 96),Z5464,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2028 u71 71) u99 99),Z6478,(R (R Z2028 u71 71) u99 99),(R (R Z2028 u71 71) u99 99)⟩,⟨Z2780,Z7548,Z2780,Z2780⟩,Z3639⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32829 ok32829)
