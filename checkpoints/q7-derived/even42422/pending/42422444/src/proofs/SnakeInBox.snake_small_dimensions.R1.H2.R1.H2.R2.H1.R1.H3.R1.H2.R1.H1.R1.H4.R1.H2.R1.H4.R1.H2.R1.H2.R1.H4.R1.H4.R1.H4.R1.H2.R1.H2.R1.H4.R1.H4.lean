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
private def s21869 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 7527172396562072010796) (lf 22541666230281) (lf 22541666230281)) (node (lf 16577454263) (lf 16376512628) (lf 16577454263) (lf 16577454263)) (lf 67626072694811) (lf 2105593)) (node (node (lf 1499295) (lf 11946696754) (lf 1499295) (lf 1499295)) (lf 16980091053) (lf 1810593) (lf 3408193)) (node (node (lf 1319057) (lf 137448349712396) (lf 1319057) (lf 1319057)) (lf 120410416455883) (lf 9298240007367613317292) (lf 3277179)) (node (node (lf 130853696299178) (lf 107763145932836) (lf 130853696299178) (lf 130853696299178)) (lf 133605361377491) (lf 1693423836756377656) (lf 9371657643955939688476))) (node (node (node (lf 112711552966797) (lf 8043735281518988918842) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416524441) (lf 135255500865578) (lf 12416524441) (lf 12416524441)) (lf 138003407790235) (lf 3326221)) (node (node (lf 50029859676187) (lf 945853789087875122) (lf 50029859676187) (lf 50029859676187)) (lf 17114325151) (lf 15906676901) (lf 3244363)) (node (node (lf 101166882300068) (lf 1949710) (lf 101166882300068) (lf 101166882300068)) (lf 121509793849541) (lf 132507192107185) (lf 6715317483540607893520)) (node (node (lf 11879653521) (lf 107763548586026) (lf 11879653521) (lf 11879653521)) (lf 121510330785989) (lf 1702429936633724986) (lf 8043699236229295472668))) (node (node (node (lf 82209907429036952849072140) (lf 765700456734605324) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 138001394393259) (lf 14832804045) (lf 3490077)) (node (node (lf 15944730714125) (lf 765702099425329160) (lf 15944730714125) (lf 15944730714125)) (lf 2105521) (lf 15906726091) (lf 3408225)) (node (node (lf 59926403964941) (lf 129752305074196) (lf 59926403964941) (lf 59926403964941)) (lf 8707854109071898132620) (lf 16309182643) (lf 6715389541134645952528)) (node (node (lf 1482805) (lf 16510238770) (lf 1482805) (lf 1482805)) (lf 1761367) (lf 2072701) (lf 7379517371482252951582))) (node (node (node (lf 5704491029) (lf 17248190484) (lf 5704491029) (lf 5704491029)) (lf 9224218816401005428890) (lf 14967038159) (lf 3260715)) (node (node (lf 1302559) (lf 135251876003848) (lf 1302559) (lf 1302559)) (lf 712783) (lf 132507057873069) (lf 3539313)) (node (node (lf 130304007577741) (lf 111061009776666) (lf 130304007577741) (lf 130304007577741)) (lf 14027448525) (lf 9298276040563618382004) (lf 7896134284241535614992)) (node (node (lf 134702591025301) (lf 137452510462026) (lf 134702591025301) (lf 134702591025301)) (lf 14564384981) (lf 14093889002893577273406) (lf 8043708244528061857822)))) (node (node (node (node (lf 1188989885655154697) (lf 7527091332868290822190) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 3825639449) (lf 137455329034356) (lf 3825639449) (lf 3825639449)) (lf 138003542139091) (lf 3350935)) (node (node (lf 117659959279768) (lf 14094180434) (lf 117659959279768) (lf 117659959279768)) (lf 4228309023) (lf 1712289) (lf 3522881)) (node (node (lf 160532187676709) (lf 9932275726) (lf 160532187676709) (lf 160532187676709)) (lf 128657491853515) (lf 132507191861423) (lf 3416479)) (node (node (lf 3288719377) (lf 129753378816036) (lf 3288719377) (lf 3288719377)) (lf 133055538446547) (lf 136905775325369) (lf 6715398554930970476572))) (node (node (node (lf 112161730035853) (lf 9371927876426256826426) (lf 112161730035853) (lf 112161730035853)) (node (lf 1531963) (lf 135255903518762) (lf 1531963) (lf 1531963)) (lf 9224371956933029609626) (lf 3440913)) (node (node (lf 3959676955) (lf 127556503478340) (lf 3959676955) (lf 3959676955)) (lf 1564857) (lf 9003074085041038983332) (lf 3457357)) (node (node (lf 163831125213227) (lf 127557442355214) (lf 163831125213227) (lf 163831125213227)) (lf 121509793849485) (lf 9445818464107209818288) (lf 7822122127965194256400)) (node (node (lf 3691421747) (lf 129753781469226) (lf 3691421747) (lf 3691421747)) (lf 117112149942421) (lf 139105067163867) (lf 9150566931048665137180))) (node (node (node (lf 936845490254913676) (lf 127554154496012) (lf 936845490254913676) (lf 936845490254913676)) (lf 138001528610995) (lf 14832738461) (lf 3490079)) (node (node (lf 85837127663781805736280084) (lf 13556596744) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 178125984563269) (lf 16040943787) (lf 3539297)) (node (node (lf 90673421238059478307602444) (lf 137448886583316) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 5302214671) (lf 1675405039931916340) (lf 7895981161854204739600)) (node (node (lf 64325524299813) (lf 15570862148) (lf 64325524299813) (lf 64325524299813)) (lf 135804653068499) (lf 68727329366077) (lf 7379535385880762466334))) (node (node (node (lf 117108525703317) (lf 10335035418) (lf 117108525703317) (lf 117108525703317)) (lf 4094074909) (lf 14966972575) (lf 3457325)) (node (node (lf 10551960982613844549658) (lf 84671790792716) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 5973286981) (lf 132507057823949) (lf 3309941)) (node (node (lf 130304812884109) (lf 15973171226) (lf 130304812884109) (lf 130304812884109)) (lf 14027432137) (lf 140204444672215) (lf 6862900447727854010392)) (node (node (lf 9002857885867424759972) (lf 134154512400466) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14564368585) (lf 140204578889919) (lf 8855419026968287068190)))) (node (node (node (node (lf 24740957921293) (lf 7527109351664846848054) (lf 24740957921293) (lf 24740957921293)) (node (lf 94300641405253634983526424) (lf 1107983376276930602) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 122610245066955) (lf 3547567)) (node (node (lf 10330573028833030774792) (lf 2105582) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 12819325103) (lf 1990891) (lf 3227973)) (node (node (lf 125355869667493) (lf 765702099425329166) (lf 125355869667493) (lf 125355869667493)) (lf 42336231399437) (lf 1080995317913600174) (lf 3539325)) (node (node (lf 7583703057) (lf 137449960325156) (lf 7583703057) (lf 7583703057)) (lf 64327135158293) (lf 2056315) (lf 7379535384781250838556))) (node (node (node (lf 43433863553039) (lf 137449759055994) (lf 43433863553039) (lf 43433863553039)) (node (lf 32439015923739) (lf 135255501127754) (lf 32439015923739) (lf 32439015923739)) (lf 8389369941) (lf 3408153)) (node (node (lf 120409073885339) (lf 135256306098292) (lf 120409073885339) (lf 120409073885339)) (lf 1548473) (lf 136904835670185) (lf 3293523)) (node (node (lf 129205167055019) (lf 90169885884436) (lf 129205167055019) (lf 129205167055019)) (lf 130306155323533) (lf 16846332147) (lf 6862900443329807499280)) (node (node (lf 133602945179827) (lf 137450362978346) (lf 133602945179827) (lf 133602945179827)) (lf 121510330671253) (lf 138005018534075) (lf 8043537107742221467678))) (node (node (node (lf 679957) (lf 88521021014030) (lf 679957) (lf 679957)) (lf 102816351084699) (lf 8523604055) (lf 3260709)) (node (node (lf 103914386186389) (lf 1949704) (lf 103914386186389) (lf 103914386186389)) (lf 125908377247941) (lf 9224444023324234301610) (lf 3342701)) (node (node (lf 103915460059301) (lf 1062977065341255700) (lf 103915460059301) (lf 103915460059301)) (lf 122059751022794) (lf 139104933028053) (lf 7379517363785671557136)) (node (node (lf 134702591025331) (lf 16510386244) (lf 134702591025331) (lf 134702591025331)) (lf 1108007568621101266) (lf 139105067180253) (lf 9150422816960100646942))) (node (node (node (lf 116558702772373) (lf 882794047985975322) (lf 116558702772373) (lf 116558702772373)) (lf 12685107381) (lf 106390194915959185433296928) (lf 3359031)) (node (node (lf 1318945) (lf 107761535320076) (lf 1318945) (lf 1318945)) (lf 128107668906181) (lf 132507057627309) (lf 3424633)) (node (node (lf 8707709976289488486540) (lf 1044928582373425178) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14027399313) (lf 1144050661371822294) (lf 7527091320773662916632)) (node (node (lf 1396149973103861810) (lf 1949928) (lf 1396149973103861810) (lf 1396149973103861810)) (lf 14564270233) (lf 9445881521099197104318) (lf 6715398561528040243240)))) (node (node (node (node (lf 1206988891270283277) (lf 9371873831031705026614) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 16711622839) (lf 1107996570416660522) (lf 16711622839) (lf 16711622839)) (lf 138003676356763) (lf 3195149)) (node (node (lf 972878685320454292) (lf 1062942981353209898) (lf 972878685320454292) (lf 972878685320454292)) (lf 12819292319) (lf 15638241477) (lf 3211591)) (node (node (lf 1333091880732491784) (lf 13556596750) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 100344827939109294114897932) (lf 13577380161132188794928) (lf 3539327)) (node (node (lf 16174686383) (lf 9224137738959569895460) (lf 16174686383) (lf 16174686383)) (lf 102762974726248130400632852) (lf 69827243499579) (lf 9150422815860589019164))) (node (node (node (lf 1216014783430656015) (lf 97867339808776) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 94905178124558541550665754) (lf 135255904059500) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14832853205) (lf 3375389)) (node (node (lf 981886983952629915) (lf 9932275720) (lf 981886983952629915) (lf 981886983952629915)) (lf 1515697) (lf 1117020815994978472) (lf 3539285)) (node (node (lf 128655344124075) (lf 107762072190996) (lf 128655344124075) (lf 128655344124075)) (lf 130306960629901) (lf 16577880275) (lf 7895918111459421437968)) (node (node (lf 1089973376620331187) (lf 15570714674) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 9003002018649834406036) (lf 9372081034555501002938) (lf 8043555122140730982430))) (node (node (node (lf 1220629) (lf 115459526115342) (lf 1220629) (lf 1220629)) (lf 7010609527555859234970) (lf 14967070935) (lf 3522857)) (node (node (lf 8117288054694580748428) (lf 1098971775351734280) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 125358554284229) (lf 1639378441600868428) (lf 3441009)) (node (node (lf 130304812884139) (lf 90170288537626) (lf 130304812884139) (lf 130304812884139)) (lf 5436465169) (lf 139104664461493) (lf 7600959357463881646096)) (node (node (lf 99517816152213) (lf 129755928952906) (lf 99517816152213) (lf 99517816152213)) (lf 5973385241) (lf 9445872513900345000124) (lf 8043681222930297585694))) (node (node (node (lf 12282224793) (lf 11007172644) (lf 12282224793) (lf 12282224793)) (lf 12685058221) (lf 2105567) (lf 3359035)) (node (node (lf 270353) (lf 129751768203276) (lf 270353) (lf 270353)) (lf 1663051) (lf 9298240007368016167084) (lf 3539321)) (node (node (lf 1360121175547961358) (lf 1044950572606308378) (lf 1360121175547961358) (lf 1360121175547961358)) (lf 6107619411) (lf 1144050111280234678) (lf 6862900449926877265948)) (node (node (lf 16577405111) (lf 15973843052) (lf 16577405111) (lf 16577405111)) (lf 67626206978075) (lf 1056889) (lf 7895990184446622285868))))) (node (node (node (node (node (lf 40133852274697) (lf 7822338316140471222316) (lf 40133852274697) (lf 40133852274697)) (node (lf 1107989974287311026) (lf 2015470) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 67626072629275) (lf 2105585)) (node (node (lf 1761439) (lf 17248436274) (lf 1761439) (lf 1761439)) (lf 4228341815) (lf 1777873) (lf 3440961)) (node (node (lf 1351717) (lf 7748515293456293724172) (lf 1351717) (lf 1351717)) (lf 129207314784459) (lf 140203907735787) (lf 3309947)) (node (node (lf 130854635831471) (lf 111061680865316) (lf 130854635831471) (lf 130854635831471)) (lf 119861130461395) (lf 13872528070710125068344) (lf 7379472334386467536924))) (node (node (node (lf 94568470151309) (lf 8855419042361449857082) (lf 94568470151309) (lf 94568470151309)) (node (lf 16711622825) (lf 9003074050948594499626) (lf 16711622825) (lf 16711622825)) (lf 9224371956933029675210) (lf 3162383)) (node (node (lf 3959660571) (lf 1062947379399721010) (lf 3959660571) (lf 3959660571)) (lf 516153) (lf 16443547845) (lf 3260747)) (node (node (lf 127555698294953) (lf 16375513102) (lf 127555698294953) (lf 127555698294953)) (lf 130305886871749) (lf 132507192074449) (lf 6862891436130552741904)) (node (node (lf 16174686377) (lf 111062083518506) (lf 16174686377) (lf 16174686377)) (lf 134705007206611) (lf 140204713140467) (lf 8043708243428550230044))) (node (node (node (lf 82209907429036952849072136) (lf 801729253753634828) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 138001394393243) (lf 16980353237) (lf 3522845)) (node (node (lf 33537051025429) (lf 11408850952) (lf 33537051025429) (lf 33537051025429)) (lf 9445588753034933305504) (lf 15906726059) (lf 3440993)) (node (node (lf 59926672416781) (lf 15973122068) (lf 59926672416781) (lf 59926672416781)) (lf 8707854107422429315212) (lf 2007157) (lf 7379472327789397770256)) (node (node (lf 29140480991253) (lf 137450899849266) (lf 29140480991253) (lf 29140480991253)) (lf 135804250415315) (lf 68727732084845) (lf 7527091324072197799966))) (node (node (node (lf 5704687637) (lf 801729254290505748) (lf 5704687637) (lf 5704687637)) (lf 9224227823600260169882) (lf 17114587351) (lf 3309867)) (node (node (lf 34636696870927) (lf 16510681096) (lf 34636696870927) (lf 34636696870927)) (lf 179226167328840) (lf 139104127639757) (lf 3178869)) (node (node (lf 103915460010125) (lf 115459056353306) (lf 103915460010125) (lf 103915460010125)) (lf 14027448521) (lf 9150688575524852891828) (lf 6862891440528599253016)) (node (node (lf 103915996881045) (lf 15570976850) (lf 103915996881045) (lf 103915996881045)) (lf 14564384969) (lf 14093889002893577273406) (lf 9298086841542593069086)))) (node (node (node (node (lf 1188989886728896521) (lf 8043618181331607306286) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 3825541145) (lf 16779231354) (lf 3825541145) (lf 3825541145)) (lf 121510733439131) (lf 3449251)) (node (node (lf 1253401) (lf 17248698450) (lf 1253401) (lf 1253401)) (lf 4228243487) (lf 9445732885817342951584) (lf 3547567)) (node (node (lf 99517413531813) (lf 127553281097742) (lf 99517413531813) (lf 99517413531813)) (lf 128657491869899) (lf 140203773255855) (lf 3441021)) (node (node (lf 7583703087) (lf 15973253156) (lf 7583703087) (lf 7583703087)) (lf 1744981) (lf 9445854497302812229816) (lf 7527055294175667142684))) (node (node (node (lf 918828892453732493) (lf 8855355999663247949896) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 67624059232283) (lf 1108019660161187882) (lf 67624059232283) (lf 67624059232283)) (lf 9224362949183415074970) (lf 3457297)) (node (node (lf 6107160603) (lf 135254024396882) (lf 6107160603) (lf 6107160603)) (lf 1564849) (lf 136905372803273) (lf 3490125)) (node (node (lf 163831125229611) (lf 16510681102) (lf 163831125229611) (lf 163831125229611)) (lf 130305886871693) (lf 9445818464106941382832) (lf 7895909104260166680592)) (node (node (lf 3959857203) (lf 15973302314) (lf 3959857203) (lf 3959857203)) (lf 134704470319253) (lf 139105067032763) (lf 9298140883638609985564))) (node (node (node (lf 114361021759633) (lf 130852689379340) (lf 114361021759633) (lf 114361021759633)) (lf 105015911211163) (lf 16980353181) (lf 3178789)) (node (node (lf 85837127663781805736280076) (lf 14093533192) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 178126521434181) (lf 16846250187) (lf 3178861)) (node (node (lf 97318390292645) (lf 7453250299084138692628) (lf 97318390292645) (lf 97318390292645)) (lf 52232104534031) (lf 1675407238955171892) (lf 7379481334988652527632)) (node (node (lf 64324987297813) (lf 129755526299716) (lf 64324987297813) (lf 64324987297813)) (lf 14967038163) (lf 114852675792889672658288700) (lf 7600896314765679738910))) (node (node (node (lf 117110136316053) (lf 10805788698) (lf 117110136316053) (lf 117110136316053)) (lf 8389107765) (lf 17114587295) (lf 3359023)) (node (node (lf 12819095707) (lf 90169349013516) (lf 12819095707) (lf 12819095707)) (lf 4899512329) (lf 132507057823917) (lf 3342709)) (node (node (lf 6936768500368374268044) (lf 134150754304026) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 16174948557) (lf 140204444672183) (lf 8043492068447412797464)) (node (node (lf 9002857885867424759956) (lf 16510500946) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 16711885013) (lf 140204310388927) (lf 9150566932148176764958)))) (node (node (node (node (lf 42333143965709) (lf 8043618185729653817398) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639157) (lf 1044946175633473578) (lf 12416639157) (lf 12416639157)) (lf 138003676356819) (lf 3211529)) (node (node (lf 84628054252200188107194376) (lf 2015393) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12819325087) (lf 16242262244) (lf 3260741)) (node (node (lf 125356406538405) (lf 11408850958) (lf 125356406538405) (lf 125356406538405)) (lf 59928551710733) (lf 1144046262788145326) (lf 3359103)) (node (node (lf 11879702701) (lf 7453250307880231714852) (lf 11879702701) (lf 11879702701)) (lf 64327403610181) (lf 69827377979483) (lf 7600896313666168111132))) (node (node (node (lf 43433863667727) (lf 88520081375240) (lf 43433863667727) (lf 43433863667727)) (node (lf 67623924949035) (lf 1062977069502005330) (lf 67623924949035) (lf 67623924949035)) (lf 6241820701) (lf 3424537)) (node (node (lf 120409073901723) (lf 137455463571578) (lf 120409073901723) (lf 120409073901723)) (lf 1548465) (lf 1117024664621449416) (lf 3424597)) (node (node (lf 102266259734699) (lf 1044925283435839508) (lf 102266259734699) (lf 102266259734699)) (lf 130306960629957) (lf 16443662547) (lf 7379409277394614468624)) (node (node (lf 133603213615283) (lf 107764085456946) (lf 133603213615283) (lf 133603213615283)) (lf 134704470204565) (lf 138004481663163) (lf 6715389548831227346974))) (node (node (node (lf 417819) (lf 1318926) (lf 417819) (lf 417819)) (lf 138001260109995) (lf 6376054815) (lf 3309861)) (node (node (lf 121506572230797) (lf 16375513096) (lf 121506572230797) (lf 121506572230797)) (lf 1026937276964864197) (lf 1941613) (lf 3285391)) (node (node (lf 95119232770189) (lf 1099005862360285204) (lf 95119232770189) (lf 95119232770189)) (lf 1071978771065200842) (lf 139104933028021) (lf 7527091316375616405520)) (node (node (lf 103915996995749) (lf 137452107808836) (lf 103915996995749) (lf 103915996995749)) (lf 8120901719) (lf 139105067180221) (lf 9297996769550045495326))) (node (node (node (lf 116560313385109) (lf 909815645750247450) (lf 116560313385109) (lf 116560313385109)) (lf 12685107373) (lf 1827037) (lf 3424567)) (node (node (lf 270367) (lf 111060070252556) (lf 270367) (lf 270367)) (lf 118761216090308) (lf 130307497500845) (lf 3449251)) (node (node (lf 8707709974640019669132) (lf 1071950180137648154) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 16174948497) (lf 1144050661371822262) (lf 8043618169236979400728)) (node (node (lf 170428463505458) (lf 16376463476) (lf 170428463505458) (lf 170428463505458)) (lf 16711884953) (lf 9445881518900173848766) (lf 8043618178033072422952)))) (node (node (node (node (lf 1207006484530069517) (lf 8043681238323460374586) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12416622761) (lf 1062977066817650730) (lf 12416622761) (lf 12416622761)) (lf 138003407855819) (lf 3244301)) (node (node (lf 1269787) (lf 1125993376136511530) (lf 1269787) (lf 1269787)) (lf 17114325175) (lf 15638241445) (lf 3260743)) (node (node (lf 10920724719606218129416) (lf 14093533198) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 114912724082885) (lf 1657395039200477232) (lf 6715299469142098378768)) (node (node (lf 11879686313) (lf 1044950573277397028) (lf 11879686313) (lf 11879686313)) (lf 119311307530437) (lf 1702429936701104218) (lf 9297996768450533867548))) (node (node (node (lf 1187857) (lf 15570575368) (lf 1187857) (lf 1187857)) (lf 103916399648939) (lf 14832853197) (lf 3391773)) (node (node (lf 119859250954395) (lf 10334978056) (lf 119859250954395) (lf 119859250954395)) (lf 1515681) (lf 1117024664621220008) (lf 3359067)) (node (node (lf 1417261) (lf 111060607123476) (lf 1417261) (lf 1417261)) (lf 8707854109071898132676) (lf 16577880243) (lf 8043492064049366286352)) (node (node (lf 133053122248883) (lf 129754318340146) (lf 133053122248883) (lf 133053122248883)) (lf 9002984002601856041108) (lf 9372081034554964132026) (lf 7379481342685233922078))) (node (node (node (lf 1946361877) (lf 129753177489422) (lf 1946361877) (lf 1946361877)) (lf 9224227824150620029098) (lf 14967070927) (lf 3162411)) (node (node (lf 8117414157133615939732) (lf 135251339067400) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 125358554316997) (lf 1639378441600868396) (lf 3457393)) (node (node (lf 130303739125901) (lf 93468823470106) (lf 130303739125901) (lf 130303739125901)) (lf 5436448785) (lf 139104664330421) (lf 7600977371862391160848)) (node (node (lf 134702322573477) (lf 15973564490) (lf 134702322573477) (lf 134702322573477)) (lf 8120901705) (lf 9445872513899808129212) (lf 7600977379558972555294))) (node (node (node (lf 1499289) (lf 801730904430362660) (lf 1499289) (lf 1499289)) (lf 12685058205) (lf 1826977) (lf 3473723)) (node (node (lf 1319071) (lf 15973056524) (lf 1319071) (lf 1319071)) (lf 181424653697099) (lf 8855504637150434525356) (lf 3187075)) (node (node (lf 131403519221931) (lf 135255500734490) (lf 131403519221931) (lf 131403519221931)) (lf 1522266157846528083) (lf 2039929) (lf 7600770212876601507868)) (node (node (lf 12819292339) (lf 134156257230956) (lf 12819292339) (lf 12819292339)) (lf 67626341195803) (lf 1056881) (lf 7527091331768779194412))))) (node (node (node (node (node (lf 40134926016521) (lf 9150503889449974857772) (lf 40134926016521) (lf 40134926016521)) (node (lf 3825655833) (lf 16779165818) (lf 3825655833) (lf 3825655833)) (lf 104576584825608357357961242) (lf 3187075)) (node (node (lf 14429905055) (lf 13154656324) (lf 14429905055) (lf 14429905055)) (lf 4228341807) (lf 1777825) (lf 3473729)) (node (node (lf 160531650773029) (lf 1044950571666784268) (lf 160531650773029) (lf 160531650773029)) (lf 129207314800843) (lf 140203907735759) (lf 3375485)) (node (node (lf 130854635823274) (lf 115459727441956) (lf 130854635823274) (lf 130854635823274)) (lf 133055269994707) (lf 136905775554793) (lf 7527046286976412385308))) (node (node (node (lf 112160656195725) (lf 9150566947541339553850) (lf 112160656195725) (lf 112160656195725)) (node (lf 16711622809) (lf 9224434979833511772202) (lf 16711622809) (lf 16711622809)) (lf 8191345281055680184474) (lf 3211535)) (node (node (lf 6107144219) (lf 135251876913202) (lf 6107144219) (lf 6107144219)) (lf 96718788214909369626001440) (lf 16443547813) (lf 3293515)) (node (node (lf 1400875) (lf 2015246) (lf 1400875) (lf 1400875)) (lf 112713566560397) (lf 132507192074417) (lf 7379400270195359711248)) (node (node (lf 16174686353) (lf 115460130095146) (lf 16174686353) (lf 16174686353)) (lf 121510330785941) (lf 140204713140459) (lf 8043744272225569259548))) (node (node (node (lf 82209907429036952849055752) (lf 882794047046451212) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 105015911276715) (lf 14832803997) (lf 3359007)) (node (node (lf 51129237069845) (lf 11945787400) (lf 51129237069845) (lf 51129237069845)) (lf 1613893) (lf 16846282987) (lf 3490145)) (node (node (lf 59926403915789) (lf 134150351650836) (lf 59926403915789) (lf 59926403915789)) (lf 8707854109071898083468) (lf 68727329169461) (lf 7600833256674315042832)) (node (node (lf 64324987412517) (lf 111063828348996) (lf 64324987412517) (lf 64324987412517)) (lf 14564384979) (lf 68727732084829) (lf 8043600158137004769310))) (node (node (node (lf 29139004497941) (lf 909815645347594260) (lf 29139004497941) (lf 29139004497941)) (lf 4094124061) (lf 14967038111) (lf 3326251)) (node (node (lf 52228882915343) (lf 9395355660) (lf 52228882915343) (lf 52228882915343)) (lf 1646665) (lf 130307900154029) (lf 3228021)) (node (node (lf 130304812884133) (lf 15570518042) (lf 130304812884133) (lf 130304812884133)) (lf 16174948559) (lf 9298262528114529304756) (lf 8043483061248158040088)) (node (node (lf 134702322458773) (lf 129756465823826) (lf 134702322458773) (lf 134702322458773)) (lf 16711885015) (lf 1720445434923302974) (lf 8043735266125826129950)))) (node (node (node (node (lf 1188989886728962057) (lf 7600959373956556062766) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 8120639529) (lf 7453286339975785627690) (lf 8120639529) (lf 8120639529)) (lf 121510733373595) (lf 3482023)) (node (node (lf 10330428900450345582600) (lf 1900705) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 8523341855) (lf 1925349) (lf 3178821)) (node (node (lf 125906229502117) (lf 10334978062) (lf 125906229502117) (lf 125906229502117)) (lf 1679437) (lf 1144046262788374734) (lf 3473789)) (node (node (lf 3288702993) (lf 134151425392676) (lf 3288702993) (lf 3288702993)) (lf 64327135158341) (lf 9445854497302006923448) (lf 7600842270470639566876))) (node (node (node (lf 25840603766799) (lf 9298077857433082495048) (lf 25840603766799) (lf 25840603766799)) (node (lf 34638576050203) (lf 135255501078596) (lf 34638576050203) (lf 34638576050203)) (lf 9224371956382669815962) (lf 3490065)) (node (node (lf 50031738740763) (lf 1099008062255956076) (lf 50031738740763) (lf 50031738740763)) (lf 1564833) (lf 136905372803241) (lf 3162451)) (node (node (lf 102816082665643) (lf 84672327663636) (lf 102816082665643) (lf 102816082665643)) (lf 130306155323589) (lf 9445818463007429755056) (lf 8043483056850111528976)) (node (node (lf 1378133375436881971) (lf 134151828045866) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 119311307415701) (lf 140204578857147) (lf 9371927859933582409756))) (node (node (node (lf 221205) (lf 1125988426924900364) (lf 221205) (lf 221205)) (lf 138001528610987) (lf 1826911) (lf 3195173)) (node (node (lf 85837127663781805736230924) (lf 1900552) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 178126521466949) (lf 16846250155) (lf 3244397)) (node (node (lf 97318390292621) (lf 1044942875622146068) (lf 97318390292621) (lf 97318390292621)) (lf 131405666967755) (lf 136905641320629) (lf 7527055287578597376016)) (node (node (lf 101716973740197) (lf 15973515332) (lf 101716973740197) (lf 101716973740197)) (lf 16577650899) (lf 114852675792889672121417788) (lf 8043618172535514284062))) (node (node (node (lf 117110136348821) (lf 10335821850) (lf 117110136348821) (lf 117110136348821)) (lf 4094009373) (lf 778333) (lf 3277107)) (node (node (lf 14966579355) (lf 93467883945996) (lf 14966579355) (lf 14966579355)) (lf 48933166948361) (lf 139104396091597) (lf 3252619)) (node (node (lf 8707709976289488486564) (lf 16510042138) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14027432081) (lf 136905775308983) (lf 7527046284777389129752)) (node (node (lf 9002857885867424645268) (lf 137453047332946) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 14564368537) (lf 140204310257855) (lf 9298140884738121613342)))) (node (node (node (node (lf 42334217707533) (lf 9298077847537477845046) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416639145) (lf 1071967773397696554) (lf 12416639145) (lf 12416639145)) (lf 122610245066907) (lf 3293449)) (node (node (lf 12416393365) (lf 2105590) (lf 12416393365) (lf 12416393365)) (lf 17114325179) (lf 15906709733) (lf 3293509)) (node (node (lf 125356406571173) (lf 11945787406) (lf 125356406571173) (lf 125356406571173)) (lf 59928551661581) (lf 1144045712696787118) (lf 3383707)) (node (node (lf 11879702697) (lf 1044928583044513828) (lf 11879702697) (lf 11879702697)) (lf 64327672045637) (lf 69827377979451) (lf 8043618171436002656284))) (node (node (node (lf 1215997190170869775) (lf 88521021014024) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 67623924949019) (lf 1099005866521034834) (lf 67623924949019) (lf 67623924949019)) (lf 6241755165) (lf 3490073)) (node (node (lf 102265185861787) (lf 9395339272) (lf 102265185861787) (lf 102265185861787)) (lf 1548449) (lf 1117024664621449384) (lf 3473749)) (node (node (lf 128654538801323) (lf 93468420816916) (lf 128654538801323) (lf 128654538801323)) (lf 121509793800333) (lf 16443662515) (lf 7526983229984559317008)) (node (node (lf 133603213631667) (lf 111062620389426) (lf 133603213631667) (lf 133603213631667)) (lf 9003002018649834406084) (lf 9372081034555501134042) (lf 6862963501421172195358))) (node (node (node (lf 679963) (lf 97867339808782) (lf 679963) (lf 679963)) (lf 138001260109979) (lf 6375989279) (lf 3326245)) (node (node (lf 103914386137229) (lf 2015240) (lf 103914386137229) (lf 103914386137229)) (lf 116561924391109) (lf 68727060930605) (lf 3375473)) (node (node (lf 130303739125925) (lf 135255500685332) (lf 130303739125925) (lf 130303739125925)) (lf 130856783577295) (lf 136905641074869) (lf 9150404794865009737744)) (node (node (lf 103915996995733) (lf 115462277578826) (lf 103915996995733) (lf 103915996995733)) (lf 5973401625) (lf 9445872513900345131228) (lf 9371783745845017919518))) (node (node (node (lf 116560313417877) (lf 1157540563290570778) (lf 116560313417877) (lf 116560313417877)) (lf 12685107357) (lf 1827033) (lf 3277113)) (node (node (lf 270365) (lf 115458116829196) (lf 270365) (lf 270365)) (lf 127557846040777) (lf 139104127393965) (lf 3473785)) (node (node (lf 8707709976289488437388) (lf 9002776804577094483994) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1728595) (lf 1117028513516011702) (lf 6346391615862070296604)) (node (node (lf 12416639155) (lf 2015464) (lf 12416639155) (lf 12416639155)) (lf 9150562459341049888920) (lf 1056895) (lf 6715398563727063498796)))) (node (node (node (node (lf 1207006484530167821) (lf 8043699252721969889338) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12416622745) (lf 130857454354474) (lf 12416622745) (lf 12416622745)) (lf 120410684874907) (lf 3260685)) (node (node (lf 2080612379) (lf 882803394304573490) (lf 2080612379) (lf 2080612379)) (lf 12819226783) (lf 16443613413) (lf 3162443)) (node (node (lf 128104984289445) (lf 1900558) (lf 128104984289445) (lf 128104984289445)) (lf 130306155323595) (lf 13577380161132188794928) (lf 5829873768000938803216)) (node (node (lf 11879686289) (lf 135255500816420) (lf 11879686289) (lf 11879686289)) (lf 134704738771155) (lf 1702429936701104186) (lf 9371783744745506291740))) (node (node (node (lf 9346855575561) (lf 88520081391628) (lf 9346855575561) (lf 9346855575561)) (lf 103916399648923) (lf 16980353243) (lf 3440925)) (node (node (lf 119859250970779) (lf 801725399422943240) (lf 119859250970779) (lf 119859250970779)) (lf 2105529) (lf 16040960235) (lf 3318163)) (node (node (lf 24741897609229) (lf 115458653700116) (lf 24741897609229) (lf 24741897609229)) (lf 8117504253868195217548) (lf 16846315731) (lf 6715371526736136437776)) (node (node (lf 133053390684339) (lf 15973367858) (lf 133053390684339) (lf 133053390684339)) (lf 9003002017000365523092) (lf 9298289549712696230074) (lf 8043564129339985739806))) (node (node (node (lf 5704458261) (lf 725164212334313492) (lf 5704458261) (lf 5704458261)) (lf 9224227824150620029082) (lf 17114587355) (lf 3195179)) (node (node (lf 8117414157133615939724) (lf 909824986230177800) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 647241) (lf 1639371844329504812) (lf 3482023)) (node (node (lf 97318390243469) (lf 97866870046746) (lf 97318390243469) (lf 97318390243469)) (lf 5436416017) (lf 9298276040563618513108) (lf 7822338300747308433424)) (node (node (lf 134702322573461) (lf 134153975529546) (lf 134702322573461) (lf 134702322573461)) (lf 5973286937) (lf 9445872510601273245884) (lf 8043699237328807100446))) (node (node (node (lf 1761433) (lf 11409825834) (lf 1761433) (lf 1761433)) (lf 16980091061) (lf 1810649) (lf 3350935)) (node (node (lf 1319069) (lf 134149814779916) (lf 1319069) (lf 1319069)) (lf 181425459003467) (lf 9298240007368015970476) (lf 3219847)) (node (node (lf 131404458746027) (lf 93469494558756) (lf 131404458746027) (lf 131404458746027)) (lf 120410953392339) (lf 1693423836756607064) (lf 8043492070646436053020)) (node (node (lf 135802505322675) (lf 16510713964) (lf 135802505322675) (lf 135802505322675)) (lf 67626072694859) (lf 2105599) (lf 7527109346167288709164))))) (node (node (node (node (node (lf 40134926082057) (lf 7379517380278345973806) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825639465) (lf 16510779508) (lf 3825639465) (lf 3825639465)) (lf 121510733439179) (lf 3252619)) (node (node (lf 1761463) (lf 13557309514) (lf 1761463) (lf 1761463)) (lf 8523341883) (lf 2105553) (lf 3506497)) (node (node (lf 160532187643941) (lf 135255500619788) (lf 160532187643941) (lf 160532187643941)) (lf 128656686547147) (lf 140203907735727) (lf 3391869)) (node (node (lf 3288719401) (lf 15570599972) (lf 3288719401) (lf 3288719401)) (lf 133055538430163) (lf 136905775456441) (lf 7822194192156302082076))) (node (node (node (lf 112161729937549) (lf 9298140900131284402234) (lf 112161729937549) (lf 112161729937549)) (node (lf 9150418326558640242840) (lf 1099009162371563562) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 9224371956933029675162) (lf 3293455)) (node (node (lf 50031738724379) (lf 1125997774183022642) (lf 50031738724379) (lf 50031738724379)) (lf 1564861) (lf 15369543845) (lf 3342667)) (node (node (lf 163830319906859) (lf 16778215438) (lf 163830319906859) (lf 163830319906859)) (lf 130306960629963) (lf 132507191877809) (lf 7600761199080276983824)) (node (node (lf 1466419) (lf 15570649130) (lf 1466419) (lf 1466419)) (lf 134704470319301) (lf 139105067229403) (lf 8855419025868775440412))) (node (node (node (lf 114910844559501) (lf 1157532865769537548) (lf 114910844559501) (lf 114910844559501)) (lf 105015911276699) (lf 16980353229) (lf 3440927)) (node (node (lf 33537051025421) (lf 13153894408) (lf 33537051025421) (lf 33537051025421)) (lf 1459212463857270853) (lf 16040943819) (lf 3514795)) (node (node (lf 90673421238059478307651596) (lf 16509992980) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1695823) (lf 1675407239156768852) (lf 7822194185559232315408)) (node (node (lf 64324987412501) (lf 115461874925636) (lf 64324987412501) (lf 64324987412501)) (lf 16577667287) (lf 68727732019293) (lf 9150404802561591132190))) (node (node (node (lf 46731190542357) (lf 135250735955988) (lf 46731190542357) (lf 46731190542357)) (lf 8389107771) (lf 17114587343) (lf 3391789)) (node (node (lf 52231030431771) (lf 81373255860236) (lf 52231030431771) (lf 52231030431771)) (lf 5436416069) (lf 139104396091621) (lf 3277173)) (node (node (lf 130303739076749) (lf 129752707727386) (lf 130303739076749) (lf 130303739076749)) (lf 14027448465) (lf 9298276040562678857908) (lf 6715326495137909162008)) (node (node (lf 6936804533563976614036) (lf 15973630034) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14564384921) (lf 140204578889967) (lf 8043744273325080887326)))) (node (node (node (node (lf 1155085) (lf 8043618184630142189620) (lf 1155085) (lf 1155085)) (node (lf 8120639513) (lf 1071954579257966634) (lf 8120639513) (lf 8120639513)) (lf 138003542139035) (lf 3514795)) (node (node (lf 10330573028833030774804) (lf 1949857) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 12819325111) (lf 1990885) (lf 3195205)) (node (node (lf 98967590600869) (lf 11006148622) (lf 98967590600869) (lf 98967590600869)) (lf 59928551710789) (lf 1144046262788374702) (lf 3506557)) (node (node (lf 3288670225) (lf 16510124068) (lf 3288670225) (lf 3288670225)) (lf 46734814781461) (lf 9445854496202495295672) (lf 7895990175650529263644))) (node (node (node (lf 43432789811215) (lf 88520082333708) (lf 43432789811215) (lf 43432789811215)) (node (lf 67624193450011) (lf 135255903731780) (lf 67624193450011) (lf 67624193450011)) (lf 6241869853) (lf 3522833)) (node (node (lf 6107389979) (lf 135255769227372) (lf 6107389979) (lf 6107389979)) (lf 2105535) (lf 132506789159081) (lf 3277139)) (node (node (lf 129205167038635) (lf 1044919785877618708) (lf 129205167038635) (lf 129205167038635)) (lf 114912724033677) (lf 16577896691) (lf 6346391609265000529936)) (node (node (lf 102816619602099) (lf 16510173226) (lf 102816619602099) (lf 102816619602099)) (lf 134704738771093) (lf 140204578660539) (lf 6715371534432717832222))) (node (node (node (lf 417813) (lf 88520618311694) (lf 417813) (lf 417813)) (lf 138001528610971) (lf 6376087631) (lf 3227941)) (node (node (lf 86322065875085) (lf 15838576648) (lf 86322065875085) (lf 86322065875085)) (lf 117111747322053) (lf 15772246187) (lf 3309933)) (node (node (lf 130304007577771) (lf 1044946174157078548) (lf 130304007577771) (lf 130304007577771)) (lf 131406606491851) (lf 139104664576213) (lf 7895990169053459496976)) (node (node (lf 101716973740181) (lf 134153572876356) (lf 101716973740181) (lf 101716973740181)) (lf 16577716439) (lf 139105067245805) (lf 8855274911780210950174))) (node (node (node (lf 98966516727957) (lf 801729254693158938) (lf 98966516727957) (lf 98966516727957)) (lf 8389107741) (lf 778329) (lf 3326259)) (node (node (lf 999903581619609754) (lf 97865930522636) (lf 999903581619609754) (lf 999903581619609754)) (lf 128107132035269) (lf 139104396091565) (lf 3375481)) (node (node (lf 8707655931444491223180) (lf 137449289236506) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 16174948553) (lf 140204310192311) (lf 6715398552731947221016)) (node (node (lf 1499191) (lf 15839592556) (lf 1499191) (lf 1499191)) (lf 16711885001) (lf 9445881521099733975230) (lf 9371927861033094037534)))) (node (node (node (node (lf 42334217805837) (lf 9371864823832450269238) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639129) (lf 9002920928561263624234) (lf 12416639129) (lf 12416639129)) (lf 122610245001371) (lf 3178765)) (node (node (lf 14563877013) (lf 801734202965245994) (lf 14563877013) (lf 14563877013)) (lf 12819292335) (lf 16443580645) (lf 3342661)) (node (node (lf 1384489) (lf 13153894414) (lf 1384489) (lf 1384489)) (lf 100344827939109294114947084) (lf 1974385) (lf 3506559)) (node (node (lf 11879702673) (lf 9002776810074652622884) (lf 11879702673) (lf 11879702673)) (lf 64327135043605) (lf 68727731871803) (lf 8855274910680699322396))) (node (node (node (lf 1216014782356914191) (lf 1318920) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 67623924883483) (lf 135255769809004) (lf 67623924883483) (lf 67623924883483)) (lf 8389369885) (lf 3522841)) (node (node (lf 119857371906203) (lf 114696) (lf 119857371906203) (lf 119857371906203)) (lf 2105533) (lf 1080992018976014504) (lf 3490133)) (node (node (lf 128655344107691) (lf 97866467393556) (lf 128655344107691) (lf 128655344107691)) (lf 130305886822541) (lf 16846348531) (lf 7600770206279531741200)) (node (node (lf 102266796671155) (lf 115460666966066) (lf 102266796671155) (lf 102266796671155)) (lf 8117540287063797563540) (lf 9372081034555501134010) (lf 7527046288075924013086))) (node (node (node (lf 679987) (lf 107762944606222) (lf 679987) (lf 679987)) (lf 138001260044443) (lf 8523603999) (lf 3424553)) (node (node (lf 121506572181645) (lf 16778215432) (lf 121506572181645) (lf 121506572181645)) (lf 125358017413317) (lf 62129722466349) (lf 3408241)) (node (node (lf 103915460059277) (lf 9003074038853966594068) (lf 103915460059277) (lf 103915460059277)) (lf 5436465225) (lf 139104664461525) (lf 8043618164838932889616)) (node (node (lf 134702859460787) (lf 15570911306) (lf 134702859460787) (lf 134702859460787)) (lf 5973385289) (lf 9445872513900345131196) (lf 7600959365160463040542))) (node (node (node (lf 1302681) (lf 135250736005146) (lf 1302681) (lf 1302681)) (lf 16980091067) (lf 1827025) (lf 3309881)) (node (node (lf 270361) (lf 15570403340) (lf 270361) (lf 270361)) (lf 1044953874766045380) (lf 9298240007368016167116) (lf 3506553)) (node (node (lf 1433647) (lf 1107978977156612122) (lf 1433647) (lf 1433647)) (lf 6107603027) (lf 1144050661371592886) (lf 6715326497336932417564)) (node (node (lf 135802102669491) (lf 16779116666) (lf 135802102669491) (lf 135802102669491)) (lf 1794139) (lf 1056893) (lf 7527055302971760164908)))) (node (node (node (node (lf 112711552868493) (lf 8043708259921224646714) (lf 112711552868493) (lf 112711552868493)) (node (lf 16711622837) (lf 1099005863836680234) (lf 16711622837) (lf 16711622837)) (lf 138003407855771) (lf 3293453)) (node (node (lf 32437673631771) (lf 909824992068845618) (lf 32437673631771) (lf 32437673631771)) (lf 17114325167) (lf 15906676933) (lf 3195211)) (node (node (lf 128105521160357) (lf 15838576654) (lf 128105521160357) (lf 128105521160357)) (lf 114912724082829) (lf 132507192107241) (lf 6420169578360718196752)) (node (node (lf 16174686381) (lf 97867943788586) (lf 16174686381) (lf 16174686381)) (lf 119311307530389) (lf 1702428837122097210) (lf 7822338307344378200092))) (node (node (node (lf 26939175837705) (lf 10805673996) (lf 26939175837705) (lf 26939175837705)) (lf 103916399583387) (lf 14832853149) (lf 3473693)) (node (node (lf 1286173) (lf 11006148616) (lf 1286173) (lf 1286173)) (lf 1450145) (lf 16846266603) (lf 3375457)) (node (node (lf 59926403964965) (lf 15570468884) (lf 59926403964965) (lf 59926403964965)) (lf 8707800064226900869260) (lf 16846315699) (lf 6420241635954756255760)) (node (node (lf 133053390700723) (lf 134152364916786) (lf 133053390700723) (lf 133053390700723)) (lf 9003002018649834291348) (lf 9372076526007534436538) (lf 8043591150937750011934))) (node (node (node (lf 3557007381) (lf 10805739540) (lf 3557007381) (lf 3557007381)) (lf 9224227824150619963546) (lf 14967070879) (lf 3244331)) (node (node (lf 8117414157133615890572) (lf 130853829492744) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 712777) (lf 1639378441399271468) (lf 3506545)) (node (node (lf 130304007577765) (lf 107762474844186) (lf 130304007577765) (lf 130304007577765)) (lf 7583965201) (lf 9298276040563618513076) (lf 7896125277042280857616)) (node (node (lf 101716973625493) (lf 16510435402) (lf 101716973625493) (lf 101716973625493)) (lf 8120901657) (lf 2089087) (lf 9298077834343338311710))) (node (node (node (lf 14429905049) (lf 17248370730) (lf 14429905049) (lf 14429905049)) (lf 12684992669) (lf 1810641) (lf 3375425)) (node (node (lf 1319065) (lf 16509927436) (lf 1319065) (lf 1319065)) (lf 181425459019851) (lf 9298226494919463764140) (lf 3244411)) (node (node (lf 104465417232554) (lf 97867541135396) (lf 104465417232554) (lf 104465417232554)) (lf 133605361361107) (lf 13872528070710125068344) (lf 9297870667660967264284)) (node (node (lf 16577388723) (lf 137454792163436) (lf 16577388723) (lf 16577388723)) (lf 50033349713947) (lf 2105597) (lf 8043618180232095678508))))))
set_option maxRecDepth 524288 in
private def p21869 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14c453546dd819e02ea369c31305f51b3602a89648d8f14541fb875a8d7b07040de462b819e01d22abc35d0aad03de07b862a8d170f6457745838bf2160a33ec5f715bd18063008a968b0317e42c0457d8bf215f2065c0f50195032607a80c88bc717d42f1457f8bf215fa022c0f90089010607c8040812703dc049408f81ee023a046c0f70119172e2fb85ca8b9b17dc2e645198bf61462321c68b0c85192636386488cdf19f433746218cfa188230fc6bd0c3d185635e86148d531b7435446698dba19a2359c6f30d6519ce379867284231b4c10846c98da61b9a361c6ed0d99186e376861a8c271bf430946c18df61b8a238c6c908e11a1e36184708d0b1b0423842a58d0e0a9233ac6850549084633a82108cef19dc10840e981e603a2021c0f90085203622d880c8bfb17f457545ff8bfe2b92553c10115d92a8607c8ace951f17ec55f4a8387d22a8244ac21b154d180e10d8a8e8097040402540db81fa036a024c1010091036607e80d881bb03f406e452b8c0614aa294c6030a51026607f80988bbb17fc2ee458f8c02163a2f9c5fd0be51636300858c8b1718042c540ef81f603ba2f8c5fd0be117be2fe85ee8bb717fc2ed45d98bfe17622ebc5ff0bad17562ff85d48de3040457446578de6195a344c2a508e21bc4344467f854a08e433c867e911719fc1524185854a1a2c344418183020aac0c247158daa19ae38a866a91070bfc2d086a595061a92416c4c302b604da32fc8950cbe222c4418895105a2bde1288af58a7607fc0df4af3871a0b2a416caf3112a197c41646278d7a189a579c6010bfa225429d81ff0ae52bc620e830a8e031b4c3804739806200cc39c488380ae220a532c13f025121d618684f6905b21d4441475b868e0bfa3a6ca6502511cd63a6875b00661cd2415c02f00621ef2400c82d1002135441547598f761d62577c0f500ce082c049455780060634008863a8a9f153c2ab849295db06740244aeb88ba17ca574c373034a012a406c36110192b9e1b4843b0915146e2fd851a95cb156c22185d895c717fc10f85530b15037e07e80de95c314ec1c44adf84de173256ec49f05ad2b6e1f1846106c6122a56cc4f51585033607c8013086a033256bc0f504da00440664ad58a660eac1c3462b841e0f7c238862b011d18c631882ca95a70c940124ad18dbe18b6363862c959f06441af8040812303dc0484acd8a5e2b2624b84929053133c2494665894a19922c1c0f7041e0f7c0478ac90b05190636386408f5b14bc249479d8a6a124a3c0c8290f5a1e74056878090532b343ea80a110512b162518ac494e7127427c451d94e61472566c0a7013e1fba565c23702512b1624e83448d0703dc21b80651589159e07b85668c671bcc31944878d060a9223cc6030bfa121c23c85128c7703dc04980450c5318cc37986288c1f03dc37b860f0c751ade30786b68ce31c543384ac98dee18d63638634958f12f42864ac584de0332315c6330de61b0a306c60d0c55191638a86449587127c16d45678126159c0664ac195720b2a384c4a502251b6e1d98ac08c7718d4047462f9572041a308c6110c5d18c655c81048acf18ec38486308a03183436d44fd8a02123427e45618ace123c2b046598c221962560c4a305b52afe0c8835f0a391c1e38487068c972af416646058c0a192c08442c7858e2af634b8abb94b6042255cc6530d2b1af434a4a618a82124a32ac65514c20b3255bc533092518de3088636956b15040df4ab38a7e09540df4ab184aa02d2528c31114a12abe0e58108955b17f4233848a954f066c085812095430da4553447988f217f455046bf89320b6a2f0c4710bc21c4c35f4aab8936044a554c53109252a9e16782f2954b0d8c22d8aa30fae122c180884787d20b6a422c845108e0b0a296c6030a592a8e21c843b05b5203618083508d031a0415247d786c60d423ddc7d7006200bc3dd47d78fae00b44064aa186a20d54263850e953f14ec0de4a9d89860d02378c6110d91182e30586f08ccf1c2433346c58c1e1b142384a9b88ea0d42355c6c70d551c4e38a87129533126416c4a978962163a54ac4bf09f52a4e29b8492952313342494a8f82162a3613c81e8951712542494a898942129c19d487f897e124a430c85f10c20b0a43ec87d10fe0b0a543c1d900dd293617d8a4d02512a1629f84928c4b189437e869e95071af43814a818992124a53fc4cf061529f62f3857894f7133453d46798e2a19e253dc253027129e626284928bcb17d42f24a778e1218ea53ac5fb0a3629ce15286db0dba1a12538c5f70bf6136a521ca430d3929be1d483868dff1bb437f46bb88e21aec38a86be94db054c0114a6b894a124a534c53b0925299e32d86cb8df61b2a532ca4d05f9298e32d8a438c0a1b2c26f466583ca045232fc5391485181e303865e8c1318243324a618c121a5a52fc6fd0c49297629e84928d431bb43504a5b8c12195252cc32505b5295e0848a550cb51ab634686ac8d631af435846af8da61aba43ac05710e9290e30085fd1485295637d864a8c2f1bec30b466d8da619b2529ca4b05fd294617e8a4f948a0b22526c66314971af43524a49861e291e17e82cd148b1a74346c6fb0d19290e1e685709483030400e4a3f861e0b3251ec13f02111a6637e86988cbf197c0944a3b8dda197a43ac05310e9) (ReplayFast.packedGroup 6 0xd8429e8bb50a7a2c845e8838698b70e6c54c4c59873e0f141c14c57898e0c2a62ac78308b60c22629c48909020cec628c10101fa0092627c5e70a1931360ed87088d5b0e343568b8687a30f440444c4b891212045848493092a0d1242cc859083a2142624c5c3072e072c2a5483585d620d2623c2bb056a0afc156887c988b16142af4c438a72124a620c633090d30fe13785ca987b04ec0844c3b8a6a06ea61cc0011065019603380650c5d30de0b38114986b076455542c188721164160443f816a10fc06f454d896a12dc1f7821f0a9a162c29d81ea82e706ec13881be82df05bc1598172962f0c4458b4c3383220d7c28d4629841e0f7c0488629008530c610a8195024530be2a08c2f037e30b614980ef079630b2617c541053202140778c2d88be0e220afc16502be098a615c15d02c6098a356c6ad059517fe13e85fe9853173c2db4ad995b21582613c45b06a9309625381129847054c09b4c21887a176a60fc153026a04dc5dd8c08983b054c0aa83449837133c14f8295027130662678297051e04e260bc277026d304e6098306982b14340ccc515033214b2609c4a70dfa0c2416b83e908b610e41b182c295b7116456d4c11894213fa604c153172a300460481148d0b1a142e54c0b826e04d40888115180609c46054c0984e23022607c257017530362678be9026a302e1488c09832a098a603c44901bd301622280de9807045410d81109803054c5ca821b02292ffe01e800a97fb0dbc2954bfb88820b0a1a1c1e3177d0cfe1a1847f067d2fe623385f097ef0bac1644bf588ce2dd25f9c41b16412fc609c827302692b6e1f18ada97df130c2494241848204da5f6c21517cd2fae09c8be702692fa6267813697cf066c139826297cb08541314be3872e0b2a5f0c86b0182217a5efc0fb01fa094405a4a8781fa03fc5434bdd84b602d25edc0fd01fe01c25ecc54107092f5e13e84ed0bfe1bf25eac4f909f609f45e9c4470bb12f461f08bcf88c20b0a5e6c5e70ae12f2e20d830897930c3c17d4bc78a7e06ea5e2c56d16652f0e2628b1896ef0f3429c83848c03088c30040cb886e1c1c53b86670b9a032c11b81468f070c8c5bb4743850213d42ed47258e4a004c00b87428e4b1e0c00a872497832c642ee4bbf81aa01ba572c141167a2b940934b2788362c9a5dec33705ad2eee09a8291026d2ee628f8bb7053e14325dbc51f0a212ed621d8441070d2ece0148025033a012a5adc51f09f52c6e25f8a8a855f0abc5ad4b11855e2c42580c2af16352b9e1578b0095b70abc5734aa5855e2b6a245c2af15490b0e157848a84c70abc161426184c20a9c131414f829e04d226dc4db09b204ec1868b9e97632eac3f6479b81421e6a5d7c4c709252eb6303810891230b3440ec6950dd118be31782ca8ffb15041c445e188ae0a342f047b98a7a2a423dbc53715211e863d087dd013e20723dac41f016d1e163fe8785013e1eda32fc141149911e63ba87b9014e1ed2160c37d08490af62668257026d0ade2a081bc855f0b0415e82b7055e11e432f887c88f3049416082af02fe11e44484b7f899a2dfa5d5c827013e1eaa5d4c6cb0d392e9e17d8a4b0ca51a1e3058686974b1a541654ba3819e00a25d0c12d02d92e7e09b830904520fdc2cf4b9d8d8613725cdc41d06111f562c987d497330c941834b9782da008a5cac153022116ee18685ba9727056c19e4b918a5e12742494b8f897a124a2ddc5bb05f52e36195816a97172af416446618e0219825c4c30d05912e1e1c6837a970b130c0ad81349707128424946858e0e1a125c0c5010c7d294e529866296ff095c09c4b7d8602108a5bdc25102712de617a82d68dc712fc3714b7789820c1a5bac50b0be5036606c80dd04f601ca5b9c43908512db65b6813896e314fc5b34b6f84fe05c25b6c29d01dd2cae29e8b2a96d718843534b698962158a5b3c1d903792d9624d849296c7107c5904b6193662d7e029895e96bb066c0b84b2f861e2cba5adc27903260b0a5acc5bf0b6e10f459a4b578282049a5aac5310ab616f25a9c38d0a952d461b5852c969f0e344a24b4d86260c3c47846bb852e06fa202c6bb08092d2e1a482fa9693086c0914b4783b606ea553c36d154d2d1602b89be96870e5c51f4b4180ae2cfe0288936967b050400d4b3b82822bb22ddc5bb0d4d2ce62de85b7053617f259bc5bf0b6a09dc2ee4b3584fa1772599c2190b15181e303864e965f0bf41fb8b2e9663013c4984b2f870e2cb61c582cc9657107c1c34b29874a0e1a593c53d070d2c96111858a96470e9c1c24b218a7a0e221bbc37705992c7e30f801c963b095436e4b1b816e03f4069848a963314c456446278c4e198a58bc2c900362c5631086968b77182409345b98b7612442dc47158e2a05e2589c05713792c4624c8a9905ae0f84220848a961f015c4774b0d80ae26ca585c1c502112c2624c849295d304fc5744b0787ee0bf2580c24316012c16253811496070db40254b01849e0b0a57fc3f300e52bf60f1811495f708a40944af9866a0b6a577c31315db00f400d4aeb83ba1bb2574c1290d7b042411486bc95cb187c3314adf85021772567c30f149f293c17d4abf8d222a5e36184de94d709cc0b8475b8b82145c26c46fd894e0b6a37dc1410626137a379c05512b11bb629f825503791b9e35682cc8dc7)) (q (ReplayFast.packedGroup 6 0x32a255c1f101f602743e6448783220d7c28e447181f603f43d3809f0fd1115625e8b9086b307c41ac882488a707c407d80fd17610d6607d80fd08a50a262de85b90a6e2fd2105c5a3161107c607d80fd017221aa0c7c539079a0e2208dc4bd0a3e143a07bc53b1515039e25e8a8a81cb064428c40e389820cac18440c7809e2172062c3a7018714cc1c340c1820203f401140ad892e161425940a1892e161425a404581f603f405c804510d5024e5c080c880cf019c2cb85950fdd019e3ea87cc808b019c057804480cf011407d80fd00ce02943bc40678156011607d80fd015a1f340608823008a0a3414587810126202a022c0fd015a1e5407d87cd09120afc06088230a5214b40618bab04de10dc07f8773008a20941ef820f00ce04043ab80a101e203143c084570bc61c5c38c86c5030a0d640c4881f0a12202a062c489057e14a4080875701f61f3407880930a0a202c40f818908aa0d6434440c3856a12042ed8bc30bb9030607f80ad0ee6011441283df041e019c07e879502021d5c07d87cd01e20ad424082bf03220d7c0608bab0bb6177429880e3018a09a413680c3018e203c3ff863b0ab200043f9810b152205b2071c0ff0ee604043ab80fb0f9a03f414680e305160a243c086291016204c0f8800118621fca062c0e506be064434482a5018a18d404740e583220392060c19107be083c13780c101cb039c07282a50c5a18d42e240c184de10dc1af819107be083c344847101c6184455080c101ed011603380ad01fe1dcc07e879502021d5c07d87cd0142121407882b5090215bc022820b040a08243f98813101e12b41fd88230f020d7c22b811b0bba18045d5881b086e0f742f0411b81fe1dcc07e879501f61f3407885430aaa154c4108bab08660f643424067815a03ec3e680a101fa0ad42448481057e17ec2fa85f71062208c3c08bab0b4a2f042964045815a18dc2b7818f01fe1dcc07e879502021d5c07d87cd0142121415d80f1056a120415f82a50d02121c316863500061c1c32b881b00ce1fcc000868b1042171c2ee858f175612ac21b867d0236208c081835f09aa01143ff800f02e9019e05686370ade063c05080668c6f03ec3e680fd051a0a243c083fb102515be07e80ad0f2a03ec3e682b5090209a4137880f0ade2eaa033c0ff0ee603f43ca81010eae03ec3e6848501e20a9434086350e0e000c40d86010b8e20841ec8067011d000e31a862d07ba000a2e3c5430aa22eac21b85ca831f04043ab818f03221fcc25688228b27121407d820b04121ec43df85550c0115fe38c85e28ad3121423d82bb055a15a42c68c7f0b150fe607d80fd05060a1c3e283fb0f0108ae105818f00020a94115862d07f115be2a985dc8ad70fec2428ae30b7222ca1fdc48508f60aec156856b0b1a31fc599409389120afc28385288007000c1ae809307f3030402240ad814602b2115c001031e310404941f188f60ab42d28acd18fd02b607d80fd015302a43be40a78a7606fc2b78ae0814311ec07d82ad01fe16442c985ef014215ac2b480888143164c24082b50b22176c07d80fd03e2028405680a70b2e1dfa050c59108f60ab42f8810101fa15fc11583fb01421c8c1af83590f2e14143c9422b84560fe22bfc0fb01fa1f44050879887f7040407d873106be0d643e785050f950fe607d80fd01fe1d8c050876884570fec1fc80f10d0d07c62c88481056a176c08080fb01e2122415f80ff03e214b42e3822b0f9a1d5c4138773104a208c2fb826f041e0f7c0c8835f0afe184431b818501c6171655080c1011d08ae08080fb01e208ac117876b013e1fac3f6873b0b8a1fa22e3c10101e203f407f87950f561ea439687650f4e08ac11785c58bee083c1ef819106be06142bfc6f90dc215fc2e1851883e3164423d82ad0b2617bc2f88481056a176c07d80fd0dee08d4115822f0b8a07c4229c7a9013e1faa0f8c76b020203c407e85f9041e0f7c2c086ef0dea1be43388501030a171c34387d3013e1154229872d0f461e940f881890a1615bc3c447d3820203ec39d8c3303121fa428387bc8b8f040407d85c7013e1cec61983590fd214143f045c7820203f43968c3306b21e9c28287a28b8b08dc24082b50b22176c07d80fd0f361eac2e285c7115a22642648acc8f37027c21b87ec8ed703ec07e80ff0ed6027c3b246878bf2083c1ef86870b011bde08080fb01e203f407f87cd0eae209c3ca8773104a17dc21b820f07be160437a86f70a0230cc4118505103e11541ac86c4895b122415f84ad0a59164e07d80fd0f02120415a85910bb616642c980fb0f9a03f404e87948b3303ec07e85990b2a2ec22c9c0fb01fa164c3cd87d2972f0afc15a80fd02022e5a644c19302e9321e11e81bc990b08ec0de4c83827a0412640c0f501f2006204cc21d00d60fb404c4c7f8bde2f0c2f94c7d899e0c1a63dc3ed076931e6191830898ef297c01c4c758a6e12fc2df4c7386120d841854c71897e14c42e785bc868310ec1a04c6f82820c4c3a64bd782ce128461b833709f62f5c27f4c6d8a662e0a635c4a707520b6a5f2c25103b206dc0de8491091e2dec09b811303260a5c0a88be498d30e2c03a4c6784a22fa2632c1db0a6a1592578caf1083a318e248838898c306f410981be98bf130c2508c0a98bb132c59b4bed851e04545f6870897a3) (q (ReplayFast.packedGroup 6 0x18b60ff8ab2858f1844015890f1236015c02a89150382123c246891f124a243449081ff019e155445b81bf17660bac128830d058e04fc4894629852e0aba308c91b0c1b014448440d781ae00a206ac0d502ae008a300c2dd05f517ee24185f586762eca2f1c02906da008a2f0c28f04c513b618f84ec8bab0c2c6398bce8b9b11cc23a83be8b8f11fc24183be8b6b179c2da45c5891e0e1a2d1c48f0709164e1c285930711166607f80fd00dd16560cb804a8b2710e41df45818a460da425d457f887a17522b7c16902c2098a2b6c2eb174a1ba2015c02b124115ae11482b68ad30bac16545598872110418445578596291417f402b805624922aac34d063e0c1a2a8c3c5070914ae1c2851d80fa01ca277c2530379135620d834b17a20c2a1dec25103790eee1de847d077500ae28c802a808b06b4349402b92460b14254802b09aa011448741ad891e123433686c90359011648d804509ae138648f8913027e24641878a3f09de1a442f386c3124e03362e184de808b247c48c84d7091a12b4187848f147e1a4434b86930d8619bc36484e1124e179c0668045122a07140d6c54b0a9217042bd85b70ae608a40f781ac89c3214c247848d0b86137c2a5813b038a04dc5dd84e11229135626a85190a3a179c491838d121e13be24689131232247c09f8a3f0d2228ec350812709de2f2226ac51d019a1234256848f09a906e63648650808b179c247848d04a606e402285b689ab214c28281b994f6094c0be84d50371147649185090a33125448e4509871a2464493891f09cf0ff452440918466136a015c091015e00ac2734507846604a2273c48f091a244c4878923122a246c0e280b1124e08cc26d891f06562e6c029890c89b704fc52b8a6480570244057848f121e248c48d80b10056135e1c58b768163179c273402b922a0714246802b124e247c2e1854b0dd21b9437586950d861bfc52d82cd09b6135c084402b891a12b40154091815e1412015c32b105a2e14071815b012200ac14880b104b9141602b8914819b055c06644ef868e05dc28a44ed86520b0a275c42700010246159827304ea00ae2468307012200aa273c41b0696038c1948c5c89c308ec13181f7037513560fb8262895b05340bd81348957133c5cf4487894a2fb223cc291181111c62678b6c88df0f742ab446d8a662c8a229c32318a911462628a9280070f7c001442d886e30fa215c4c118f10fee2528c6487f3128c1d982d887b3131462743d585e2316a1adc15518bd0d6625e8bb686a712f45dc434b89962f2a18cc53714f90c5e29b8bcc8547094405e42878a822d9a141c29f16e909062678308814b12840524067852a019a117c4a1186d08b61f7860084570f945e24205893e2ef20f8c4470e8506362678138830b129c16b41498a6a2d1a0a3c28101e3110c2ed40e58a3e12d2066c4cd0481032e2168473085502be29d81ff037502ae21e85d88153064c0bf40a582ce0442048c3670095019e2d7806588ba17c2022c2b5090201062ee8b1b0bb1000e1078580800307c400080af000207c405281f1000203ec07e80ab0ef1000607e80010f2a07c407d80a8800307c402284d301f612ac3b5809f00ce032c03282a3045e0fe41ac83df0082114c3cd867d0e1618cc04881f10956027c07d81010e761dac03380cb00ca0a8c02284d3045e01043cd84530cfa1c3c00187d90e1a140414287bd05061f1400087b1186212bc5478470808307c4255876b013e019c065806507f20d641ef80fb01fa0a1c3c082850f7a08b4080873b04ca0114269847b01e21224066847106be039423c84f50fba004c21a81470dbe18b435586c500820c5c1a582f90fc2142c1a94147820203ec547873a81cb0d7c00881470cce1b5c28c40cd81f6040439d847b01fa0ab427684e70a0e13bc3ee802b0be217cc00987b71081032e08080fb03e212ac04f873b008a03f42fd85f708e21fb427684ef0fba00ac009882e80cf040407d81f10956027c39d804508f603f4156818d0312064423c87bd08e2138427780670a0e17c42f985370b79019e08080fb03e212ac04f873b032211c402280fd031a11e427887dd002613bc3cd845309d61384132876b09a60aec15a85b900ce19f4426870f105a059c320889b019a1a0c118849300b21efc453853503d9019607d81f10956027c132876b01e203f415a848100ca11bc1ea83d907be0f743f387e506b21f642b485930f0206142bf85910b3215442ec406581f607c4255809f0ed6011426980fd00ca081410782090f8a0d643df83fb0f02032c229879b0b3219f438287130bc611443f3856d0ad5032e0228485056a1204571855318ea1762032c10101f607c4255809f0e7609943b5804509a603c407e8675030a1a0415286690d5214043888a770006032c11580e500ca1a243cd84350f4213b4243847080cb07c4255809f01f61ec43ec81010e76099402284d309120afc236851908e212bc295806508a6173403385050a0e20ac3f04065820203ec0f884ab013e1cec132876b008a134c07e84ef09da11e43ee801102922b5c032831881cb03c425582650d02032c33a85010c1a040407d81f1013e1cec02284d301fa0104008801308f21e8427880e508e1032e08080fb03e212ac04f873b04ca011426980fd06b60d7c3d0847109da13c422984790022) (ReplayFast.packedGroup 6 0x76c04381ba97830004242847b01f60ad424482ad17812f16162816718a6121415a82ad083a106c12f8bc50a820adc55a81db010e164a5e2c2c518a61074431c863018f014c063486390c60134437474b977a059c1628c530e961eec07e80ff150e16640388bcb021a0dfc24947bb858a1eec41dc88900a20aec15a82bf055a21823ddc48501fa120407f859900e207941da475985d620ea3a5c48508f603ec15a8489055a0c0c2658bc48e671eec3ac874b00661cca3acc10101f61d625decbbd056a0afc0b6832b110d16c623d80fb01fa120421284230b6202d25e5c48508f603ec15a8489055a00045808258978b00045e0cb0104bd2ef62408489058a0be419e833b09e213cc272815b02ce0c34156888f015214441a382bb057e048417d869d0d1a0b2417284b711192ee604b83af00e12ede1d683b105852ec629d81ba9757088c5d2c19b02452e7e14a825e973b126425c4b7589362dd25c4c311148d29ee24d811d14f52e061f6808896eb2aac5f381148bfb0fac2c543a38bae30841d185da8be717cc2fe84630ff92dbe1f383ed07092db61f0844305852d9e2ba85ee969f065c2894b478a661592591c4a7022101261b980489607054c0994aff83362dba53dc19d022102e60d787fd15c601b404280b88d0b09ec06f467d84f630121d1c3a30185178610985e08a4312f42908bd48c53084c342862914f518ee246863b0cf918560fb81cf0375022e30a8695001a0b2c045838b00e503760378073088a037257ec5350379100655d82b7022604540fa81fb17cd05ee0be817a87ff0ffc4f68963080627521ffc3ff08020ff44b043ff87fe25ba571c541070d29e62ac8a7895c32ddc1e681ff015e026604c80888cf7140433d470b8e1602d21c8cad7138e273c1c8893895af2b5c5a7893c95af0e5c1c789e8957b02d414c81be957305440e98ab9026d2aee2a081ba957312440de4aa98a762a02024c1a500912a8629a81db0376121c0de4a8f8a660e142518996951700941b38bb29037125440d4a7d892a147c18bc4fb09ee0a0422185d884330c5c2288319043212642c74a7987c217522dac4c50b6929de166814515792996026895a932f265c16c495792ae267a51ecaff0ac5288e18882fc943f096c14980b694372b6c1908aa50615265e16d8adb070d265616c82d707c22fea4abc0571349240e02b899e909b064c426479d892e1e72384c1e50e111f2e24e87ca915b31cc22483449137129424d8a1e9133033c31b485f822e2aaa2a6c48f0a99135626584d4903f125c40f47f3892e1fca342c4cd0d09039624a80e488a713042294555898e155242ec0ff01fa01c442f484d817a0a740c1484181c202d2418c0cf016920be10e81e882f705ec131482b83360a040b84825893a2aa2411c989093a2632410c1c100e9207e2978c449037147c25947cb899614c43e5477989961de2362c4cb0d89204e1f08574901f268c26489da90170c544fe47ff898e1eb23f9c52f0b0a15723f7c52f15011fb626084c70a511fae29d88288fd3130c0ac823f026d1f9e0d0804a8fcb147c25b47cb8b9e1f2a3f0c2a10be51f762988a908f9715942af85590f951f6618888f88fab130c5c847d3887a13da3e8c30900020c9c16147cf862204f43a644eb855a120415a825d09d50ffe1ff89e08f9b2f5408a47cb87d60eda3e2c31505911efe23185f08f7b131452e47b1838a0242355c1c10d551eae0a88afc8f4f14bc3d347a989962a4a3d3c5850ac5034e0698bb28f4b054c08a47a38b0a15c23d0c53f14f11e6e20182fc8f33161408a8563028f051c2af479789962a123cac4c9183d1e4e18a82cc8f030b945c4477f89962972285c29f0a162fe23abc27103d50ce619883388d731d5c24e8495143d190e32186b88efb0aac0b6477988420c223b9c68305991dae14085b68ed315ec2ef85708ecb08642c747638ec6127424a89f28ec727bc24b89fa8eaf286c24b8a228e871d0c24e849512a51d0e4ab849712a11cee4ca8497132d1cc630f86528e5b05040944723962a007238cc14515751c4e482849912051c4618a814500391c3e2f385be8e1b0504520470b84fe04da37cc8f7092a23e237bc9a9028a23b237acab917ed1bbe09f89e48dd3048c08746c588420c2a355c5c103591aa60e18a3c8d17170c5a94689846204a2343c2eb17c51a1612981368d072e743484199891a179c0cc83d88d030f841db467d891e321206dc023004e112406d466f829a04da336c1170c5d0ce619c82c28cd3033c038466788fe11045d946578a0a246a328c48f091a09140df8297027118ee11d8279026d18de0118b030051178e0f4827b00e1146613d82790bc60acc13d82790096008a163c30708b6109a022c27904e22fa2015c045058e00aa284c21d00e113861b6833a8957170c2cf42c787162ddc49241ad8212137c361864e81631bac09f8aba805700ac058890f0a320704491848d123e24644908a3f0d2e1a4c4928a5b0d921384084854b0276170c09b892704a6179c0d689148163011428c802b0382243c48f8923091e248449280b1124e170c2a586e90dca1bac34a86ff14b60b34084830d027604fc2558912808b011448d838d1245011628c802b058e246c49181c10c6e247c2848919122a248449285e7008a28fa31bc92300aa142431ac90d124a)))) (q (q (ReplayFast.packedGroup 6 0x225c23d848103b6027404f84290a7a04bc44f884301f603f42448481113a0cf41888785027a050443d85ad11450276020886f090a03ec07e84890836229c11b812f113a20e417982eb0f9202743c841db825e010444e81318182076c628412f8506218a063c37d01110106446871d01f603fc0208089079a224a020c0410e3a1224063848505e604c40d3847b05760ab4043820316ee14e40978593159a161405685710a0617c2097c5390912121417981a70576040407e82b509020afc15683ab0b3217640f4849b092604bc20e84cf060613043f6830502fe00940b885b2825f069c39b80cc80831c7424480c7090a0bcc09881a708f60aec08080fb01fa0ad424082bf055a03fc29e841b083e0e0403883ab0b320df409781e90112027c2d6849b00820cec011820302fe0d4429485b38e4a014c41a887087031c742d98131818e1c740d382b5055a0004098825904ba14f41c3888d025f133424282bb056a12045488b19093607a42cc83be818f1c7414180c7090a122417a8499025e0e041bf871f0e6f2a04447471f834e1cda1c0c1a70e3a0a0c431813181f603f405b412f8e3a069c07d80fd056a0ab40978001070e14f405b825c825f1c740d382b5055a1e3409782591656096a097c78d034e1c745bb84850912031c17a8499057603ec15a82ad01fe080c16d8089070204bc548825c825f10745848131025e1c7a3c6c71d16ee121424480c705ea12643c6871d034e11ec15d80fb01fa120415680ff040602241c080b5152220a4214478d834e1c7414187378caa218a2d9c1a7083e218a160c2b5055a16cc12d428381fa03fc1d48070818f1c740d380fb056a0ab407f8737018e1e3404482c10002097429e8283070d0b061608a9911191e3639b871d034e0aec156820316ee0a0e1d48862818f1cdc38e828316ee0ea4063477b86462b72141c7370e3a069c15d80fb056a0ab407f820301121dec000828304b20974253853d10511dee07e80ff06fa01c4431428381fa0404569847b056a120415f82ad000210ac12c825d02ea29fc266853d026a0a0c1c383a718b91dd61d384a305b11cde39b849911191cde15f81a70e3a195407d80fd016e107405a82ad05b20b5c1bf8a8103061c7c0978b0911191c7e08080fd091212040118a9d026914a629b8489057e2c6c22885288e3b015c44444eb89d603ec07e82b5055a2f72275c47b09d500be08080fb0e6e00bc38e80170e5e00cc39f471d820203ec07e871f00661c72017c0fb01fa005401780130ee91cde3a280130e6d1d1608080fd0e8a005c393475985760ad415f82ad10660bac4224725884e040407e883d10b61c9440045b5861a1d32118c759115103362da86550dc5027e4438c4708f612241a882ad0152223c0668485056a0afc04f8231061a31440b8883d09420d641888b7910ad08c6066888f055a02a423d848906a2311c04f813b0f1a0fdc3a682290f762144118877b10a91eee07d80fd01691e3607d80fd016e000406682b5055a0964428877b950e028e026884e813f0d2409d80fb01fa027c39b877b149a08a405187ba8ef71cdc15a82bf061a31440b883590026212239bc0fb01fa1e34016877a813f04ec08080fb01fa0ad415f87370e4e027c1868c5102e20d64446409f81f603f45268229013e1eee05a886a8e97219402688728b6b11ec15a8481055a16d2399c4bd17051b8e23d82b509020ab412d8423000116c623d80fb01fa120405b84230b6216b232ac0fb01fa0ad415687b517b916d612f8429000116b625f8b828a9b294c09344e590d6015444440cd819a0afc15a8c5102d5033615f82b502d605b4066833711090ede15a82bf171a05b217bcaaf072e19520dac055114103360da80cd06020bdc162848909023074186883709120b1424282f301f603f41db809b016a2f7c09682eb084e216402b8854876f21ac09d8bf70d2e296c43c82bb056a0afc156804d10c204240e08598836b0bdc162848909022e4c19d40cd85ee000409782c50912120460e813b036a056c41b830d01f603f405b8a7f000211ec2448355019a0edc44640cd891211ec1aa834700020b1424282bb01fa0ad424082ad01fe1774272825d019a0bac164868f0d320b8c1e087fd076a01c40f680ae819b0bac16486910d8622cc45880cd115d1396000825307f621dc02988a487f714dc2da43b7856a0ab45e1879d04b906d617b8001025e04b416284890902307415a82bf02ea13cc278800101f603f405b8a7f076e11ec2448bef036a16b42878354836b121423d80fb056a0ab407f825d0a8206d41e843b7856a0ab43d48a6904b90bde1db81db09021224162833d056a0afc0b884f301f603f415683fb05ee0c0400080b70e950bde162848509120bdc15680a910a6109e08080fb0e650fee3ac83b783b6120424482c5067a0ad415f817109ca13cc27a84f1076e05ac24282f3058a1204244833d090a0aec5c184b30b1614ec29c8537084d0ede15f82b502d605c416286e3076e044c0f2854d17050ede24284810216166463683b70f960fec21346e3857e0ad40b581710f7631343718c6d084f121423d80fb01fa0ad42448481055a096c3e880b5084d1eee15d82bf02451d2e12c879704bd076e5de82c5090a03ec07e82b509020ab43dd874b178a00045e0853d0f6a096457187fd077e) (q (ReplayFast.packedGroup 6 0x17122cbc1410212194c3278a4b14761b0c2cb82fc8e570f8c0974727851e098a021cc3315a2010a392c26104ba0a445c2458d8a660eac1c244af834612bc5fe4565834a2d3a1f9c2f115310da62208369025d08961f982250b15010e1af8042845b0da4258822d0b1a14bc56285648e4314e41e483888e3f09c4148810c8e3b14ec5c7471b8a3e2b1a144c4cf0d8a2dfc21082570511165e0a086fb0b2e04a2387c30702d60c22385c4c7064a08c21f8c39b07e22dbc24782d887730e9c1dc46e385660a9c09b81330992060a34dc4950fc9195615882b9174118a61f78363025d181e46981c5117d178658689c68bab025c09745b3958204222d8c13d11f116b622080748b4f025408645998252196c52a8b0a8b272d144f442a5854a190406445098a1207a20f3c2b30572079a021c1910085163e15982b903d515be1d484348aaf107c55980b90dd9140e57083cd15ea02cc3fe437785d60d242ab42ad8a06279402b8051137625041bb82ad0a6a27ea2b3c13d1615140e188891f0a060e2c166852d8d221a845a5450396ee27f2156c05700aa26ec4b3837713f607740dd8afd0dda08a415689ff13120ff43e7437780aa259c02b89bb062204041bb83fd0d2e27fc52d86ed04aa2dc40e085028a53250402789ba8a072624276c13d021113ae05b827504b5139622f84650ff9135612881be891708fc38544898a6e1314387448786c2121617782d6890304f4576447b8a7a2c6a0f7c49905ae0cbc0f744798562086c06e4435886a0e12200c36306de0f62000c001080111be0008aa0886b00044cb417b800205ea217c0011329109e0008bb6884b00045b643dd800229e21e8c0010ba90ee60008a8e876f00043144381800217821bdc00114350d6e0008b748673000419c434180021e52185c001183d0c1600084d48587000427642c1800215ba15fc00117c90aee0008c2a82bf00040af42b580020d6a157c00115b50ab60008486850700045f5426d80023032131c00117cd097e0008c0a84b3000423c42318002304a106c001055d07be0008b1083b7000457341b580022a920b5c001091504c60008aac825f0004161410d8002098a080c38d148d03fe1a4891081fb0c8c26084f681f70ff417e40cd898e29a2060c6050d39028e1c58a46813f12745c7409d8b8606b2020c13d0c0d00ce29f8253037d00be219842f06f5001e2648b088003224c07d800715c2001c0008bdf09c9001e020888080030004066809f018220fa000c85305760ad415f82ad10fa0afc04e82ad02fe033404f8007000208a443c813d0252198c30f8837027a11ec08080fb091200f40178aed0e5e00cc1a88744813b027454380fb000e03f405b80a301fe20da051c0a310a103fe066809f01f6001c04e80c101fa02dc23d8489150e0d443a5810101fa0d2441f8be1007a1c9a066c489013a001c00082ad056a03ec07e80b704be14fc2658309061611ec1aa888d16ca039c5cb8c4a813b001c00080fb01fa0ad415680b704b1001e04e800701f60332003c0ff01f6027400383c1011207fc45580ff01f60f0404481ff01fa043405a81af0b320144433410d81fe03ec1e0808903fe06d2009c78700261d1a017c03d027a1cfa003c09d025e0fdc242847b01f603fc00381ef07a202bc444802f0d361abc028885d07160dea017c2bf055a05fc08688530a76223c017834705c62234172823103b5001e04e812f026207fc057800710a500be29d8489057e131c53483070a22312c274852c800f0afc156817f021a14ec24282b50912001c17982f5161205ac26384c1060a05c4017884a800f0afc156817f021a14ec15d82c103b608c409182830582121415d80fd056a0afc07f849f0946129c0b8858f03da016403882d1000e08343c4876f0fe220243fa80171871001e08080fd01fe1d043a987210e361d5439e801704da10d400383dd041e159a106c0fb01fa03fc01687770f5e1ecc3b387c7041a11ba141ca6906060b5a118c49902d60b5a0edc10d0a76076c11883050506124a160c10101f61d44403802d0f810a0e24282bb056a1204566849b076a2f6c0f641db856a0afc21382310eb205ac183802f098205c20b5c3031895043607e8489176603041db8303021a29a2098c12f020203f40b58ad3026222120b5c1db056a0afc0b5809d150e20ea0edc0ff090a11ec07d83d1057e0ab40bf812f020203f4429883f03b60c040438837007a1cac3a480170ebd076e08080fb010e20dc0ed803d0e721d82017c10101f603f4017873505061fdc008878a850700b401887da83b7040407e878f0e9e00443fc41b580aa21da097c09d08f603ec07e8481025e10945588422825f03ec04e80cd95c2224a04ec09d0caa010404e812f019a227444f809f112e040407e84890dc6076c0118843058206d42d88340836b129c14188a3028206d2160c4a7061a0c4c4518283897e13fc2d38b8283b7027409786e30082033444e889f013e225c020887b090a0aec08080fd056a12040118843027a076c18683131146127c25f8ac309fe173c0f485990771076e02081b587ee0bf434e861710aa2bb441c412f883a108427540cd80820274240848902620b1419e889f013e210c44b83f701f603f405a80cd045216ac16087cf18de21ec60888a2813b010443781b5056a0ab412c804110de) (ReplayFast.packedGroup 6 0x126c135416f879a2fca046c08d009e05bc029892c82df023402b805312c605bc1e6808d04d3014c4b6416f84d61254046805312b2123c1c2839f071210e4134808d0e86014c4b58967117607140b782eb12c21d5420888e912d21554097426b811a014c4b24269811a013c02b805304d212644bc892f07522ddc4bd4269811a2d7a115c5e300e508262e181a9862a05140d6416f891e0e241c283f707162922047c13d0a0d023637a808d079a023c2d689de811b1d0c37a808f16c6123c1c2838b011a14ac2d689dd02de232417582cb0d261b242a585c313c105be2d689d7092a276207fcb63019e020c3da408f811a1bd42958743091a013c0d380ff061e023c4a389f51406126c4c787770276051409f88ff135e033c3b040ff891e12343c3816f0df20c4407f89f5092a27f20b7c1a9092a27d407f8987127e05bc46641a993fa03fc4a08989119e05be18682eb0f0903fe24783cd02de2dda047c48f079a06a45bb408d811e023437a852b009e03fc24d88f70936123c2468b83038224fc4fa89ef0c560f340d4c30f02df0e2c1c4814387ee291a07fc08f011a070437a852b0e86013c0a181c502de23f407f894482df0bac4694143811e02340e086f50a561d0c027814305d6181a0a1c8eb126203fe24780cf0c5601bc1c5802b00fa0b2c1a483890d220fdc051c6a105fd023e37a87430146071404740a38b5a2772047c5ad13ae126c4c1408d811a1bd42d6808f13061d0c37a85ad011a07144ee408f8936023437a85ad13ad02360d586f50a56123c246804f00ae014c046808f014603fc0a0814317060ab20a1c0ff02820ab424a898681ff25f424d89a681470c440518311091e050c1c582cd148e1a441fb86a107120bec1e680ff09360d2449541438622123c246838716560fdc52382fd0d3a1a8c30b868d0d961c0400e82c904d210cc1eb80c90c7a1acc1cc854509be167c4cc8b831449028e24781430e99023e046852b062206a40d586f50b5a0b143a1848f009e071404780a30d7204f4188848f0f9e050e09483f70cc60e1c34a8b2c8147040c00784d3028a05bc19f87fb045601fc40285830ed9023e188808e811b14ac0d481ab0dea16b43a1848f091a013c029808d0f1207143b1408d8f160c4400782c509a60cfc39a808d011f0e241c283f70145023618883cb079a01f4043808310221f0c40a8771049603cc2fb826b041217bc40b8457051a03a432386450c66222c046808f007e050c1768b168f172d8c20f8257010602f23c4c789130e12544c44789891e12343c3cb83093627ba3b7c2b3057207a237ac76f00ae1bd44ea478582062e8c09d8509071616ca37ac52b00ae1bd4187878500ae279237ac0570dea1e1624a89e28deb015c4f2804f00ae24f43c2874300ae1bd40e289e88deb1e1429580570eee051437a88f48c031a54525860105911dde5c5810905ba2e9a37ac0cf11961bd43bb478580ae261424d89e28edf1dbc24a852b0e8612340278057034e1e1c49e89e513d21e140e288cb11ea0bac3aac3150ea91e1e24d89848f0b040c16280cf0a120e2c2ac83b50906025c5d9806f061a070428c82cd03d21a5c15c8a5b187a18da3bbc48d021204ec09f89e7134a1d8625686368a1318ac06785190a111d560a28b8a8e271084607452b8a56015c4e384990ede14ae29585ad138a16b40278499129e0ea45bb8a308b5b123c20e8755071114ae027852b0b5a1c4c24f849912a20ea45bb8a368e2716b424f84990a56015c51945ad8a56272c24a89c88a571c4c24c80570a5624a4027849912160ea45bb892a8a571c4c24c85ad0a56194c525848f009e0d2417f83f70eee29bc3b083888eef1c4c24c876f80ae278a389c5ad0a56194c5258057122e0d2417f83f7138e123c1c483cd13a116b6389849b0b5a2722389c9810b5b129c24c8057133616b4253849907522ddc4ce45ad894e126402789328a571d0c2d681c5139e07143a1804f038214ac24c89528a5712643a18057146a123c1d4852a8b5b134c17c8743009e069c084813b028a1c4c24c89390932040c3b780cf1746008c31b836d05660ae419d81e90b591dbe24c88f08e27040c2698743091e013c02b81a7095224fc3bb871314de040c26984a9020624fc3bb8905082a102c3b74777819e2e8c31b82d105660ae40f480748edf123c1d4838516ee0f1409789070ecf0cbc5d1475f88162ca23acc3a916551d461d58b2a8e871d443a1849709461d641e68a2c8eb31d443a1849700a61d641e6897a81b3036403847598ea21d0c24b87550eb20f3451847598ea21d0c24b804f0eb20eac3b047598eb21d443a184970ebd1d861e689548ebf0c3c247838707ee0bf434e868d079a2fdc47147598ea21d0c24b849d079a28da3aac48f091a10741ee838687cf0f9c038475180ae1d423a9c74f060d1d0e02b87430ea3125c4f1474f819e2a2a3a5c0ed016d1d2606780228e8716342a1804f00a61d0c24783890b1a125c2518749083a2534247838507160e241fb858d092e29244a747498b1a125c49747478ffa0f7457147458a0630bc5704741837a3184106473f8a7e2acc1db83bc8347068c10a810c8e7b179c262850e8e730dc40254249849216fc14d81be8e6f0974130829102691cd62eb8281182d0a7e14f85ee8b8b0e842e282da8e5f013449b45c58742))) (q (ReplayFast.packedGroup 6 0x2f6403381ff15c20c643ca4199893e0662440c62d12b6094c57a468186fa1a02395c05713cd116622c872a89d713ac05e487d85560acc12d487b84e2096a43cc05713d521de4db805512b921ce29c838707ba204a3cac4e516e51d960b388488b4715c43b2857888571e5463e437b8a720dec208838684ef318c5cd40f184ee03c2169c3650f0506d625183a708da06d416940fd8b460ea40da82d48157127c26080fd085602ac27d4871891a0b5a098c36302610c5e2608316850313ec27b80ab850202aa2d1c3a90b460b6a2e2c4070b8921be63e816b048121ae263830706120d3414d486789221442432c4a71729218e21d84410705176e2a083d88b2b0db42ca458f83e2176c13e8b0482e3163c13c817090c30ea41c14757960a300c3ab4583864a20542c147c787c21f1a42ec19b14d5098e2a0826307b109b6097855906f5098e425823b048a098c136483b825e217441d849905e920ee1d0883a90bb0e8457c4527821a05ec29385108fe30c843f846438c8603220a1cb77079a0e2c0a1881290a31a9c428485b8a7215ba42cc05312c51a0e18a868305911a26332893c864f0504344429b88220a6a18ec327063a04ba391c72305911ece04689b68dcf0e343738b86800b04f4188800508ad1aae3d386ab0fe51e7e18784de8ebb0b343258691038228ec57d82b68e53077457e40058cc6196c30f869514aa006c16480050209005e084864b0ca60e2c52587b2802b0f845c0401180221ca400a879e8023004400b875c80db01b4602414f829e043242bc1ff0ae919f651f830f157d15160ee85448bf3075464340b995c62ad415b80bb017219f22fbc5f70bf2151a42ac967092a2592429c48f091a19440eb48518d2e2cba10dc21b0e3d213e0ab86e2803f007c55344f5850213d4644484b842a086c55d4849897a12545ad4847891e085c10e81ba8b6b008c012813b0b692116247848d166d066625184990332120c10c4843876601ca386c3130e1920fe29f81bf0b7a06f413e8213021920f66398309064e04ba313c627007120ee19a82d48e6f1cdc09b429b880e04ba032c5850f4615d414d80649073149425a446188c20d42393c193032e036a25cc1bd0d722ec21b7c49b03b21e3461a8bb10e4e0452179c585092e028425c836f05e520de1d48a988f0b0aac3c24835875e28f204cc099157520ce29c8574904b12f453e42498a7e09222a2c3b30a89205e1238abc8e77226c39d422f894e08ba271c4e30e85205620e82d88f4714bc3d146f5892e1bd2243c499090d03f624f80fc8fc308ec55c47a7892e1e9a393c2150e4d0f9613b83e48e8710ec3a1436987d20da22ffc46b0fc112b626484ac895f161429784970aba09f43d344638aea118c2b9422f840a0cdc0b380a5045e12bc54a85fe8eb70dc43f345ff9646129c56181850bfe13f427f84bd095d19fe08682bb023a2c8a04ccbd9185e0262307c13f0ca6198c08281090252049c1038187038a0724142867e830306040cb8bbb03050f9e1f083e686631184231850c851f0cc4013420f80ae246a001c20f0005080e22f8293016603ba0d8c1b116720a3c101420d8522083219ec47d09060cf21efc4bf1049000e00183df0c1d1d063f9875b015917ce1d48541086916e62a086a70c121a7452a8ae880cf07fc57a83cd00ce15042bc455b8bce2e7a0ebc25116f61d0409b40d188160e941c140b581a208f405a41d183a2075c08640a7883e2cac37682551566156c5aa85b90536131405385f280ff01fc0ee83ab00e51696191849f108e1dea229c49f06461e0c22988108417169410548138a720e22408c2db05ae0d8c2134259894220b412c8b8490130c4408046b18b66042416f86530d622e1a403c6d3062600f434e86171679201629d825107b1200612881b689df14fc27747fb8b9e29ca3fcc539171d1fde30b868d003a0b3405f8c688b57051457744e388ea11f45be429985320432217c44709c6176a1f2c5ab18410abe1578459065e10ba1f1c3e307ca206a3fac53d07091fc618d812e8fdb0f1c1e847e596e2076435c8bc68ac7079433287091756158a3dfc5750ae60a543df47db893215ba3e8c49b0d711f2e067806e8f930c540a28abf05991f1e1d0812e8f87129c0ec86b903751f0629e856e8f770f441c447b583b200023d9cb0715c51ebe20a87208f2b0d9c2ca479183ba02ba3c7c1dd18751e360ec8a9e8f1307640574787851e0a6405a47858e3e0a7405a4777823a04423b8c1cd04191db62418a9a8c6714fc319476183ea073c0db414f8986053a1c0c27107011d0e22d8361025d1cd61f7858a8507065415c82ab099a0a0a37ac5850a5e1e9c221855e8d730a3c08a8113042a098a359c3eb1025191615382b302fd18f618a814109bd18ce12983d9837a0f640df437b8a720e1c1c28407078604ba16cc3a914de1244247830906f60b62303c39f0aa1178e20e832506360c841d4839b025e160c232c46508d22bc22c1c0bd016e09d4603437b859e0e1c1c1849106f5151629a807300f606ea295c31517ed141e0ca8121055205fa22bc13d024d0f66109818d17d2306410643d78426080c15381e8836306bc0d88b38867f07ec12281b685db1eac089811503360432156c5e7098a0f6460a852716a1048e1108122851b00f41898ae484d70c44527408d811a) (q (ReplayFast.packedGroup 6 0x9441de8c610d8d1216267855083df14e421a839b03de204c20a883b07930cbc24241ef87921f1c0f74551883a21ca0fcc1f902190a2627a828880ff1e3c03f858c873b14cc1ce855092530f741c44911883a033c62c80b708ca020c1618276921713045c840f7898203da3e3c2ef0f8d241e1fb818e86970c8c1a549058a720e1a471c057130920de41b83d505de1714097829b07962182466c3a915851efe2c287be90e30c94067874f15a62ecc5cc837110e106d619185c50369053e0bd814e91670c7443548b1853622be1cf837a836b06d43c148ab80aa258219ac0511261019e2a083cd00ce0e22069c33501a5115622a89e68c4b189401c48a180a224ea44fc04f1279223e02b8962911704f409448239046129425089fa9103014c450486f809e24e23eccb4d0fb121b60268948903b04fc565401786220e2c00b8ae303820fdc15b82290f9d0a7e1ac829f0e351fee3fd81c3103921a60a9818114d901b603687d490ab077c086484d809e24ea41fc04d128d20f620e8746837306e46244209838a0822410c735096920760e3898c8ff724c40e289448fef129c3e047dd82262e9408a47d582262bfc08a47b783be2aaa3cfc1610e7110fe2e1879e8547094415f82a30fc210fa3d6c4c903ad13de299888e82cb147c25e849b109213dc0b285d88a4f13242934757894e1d5a3b5c52f0ed51e661fc889e8f0b21bc16b40ab864602aa3bac249107d1c9e1598726897314ec25c45978626165a2c7c2a90f0911e61108478888f111c2c74583883a160a3b6c4c110791a0621c86808633140c18c4277883a09da2e2c3210b891ac6267874688c312fc3fd436386c61182036c27b00d9086e0ca821a8c2b14ec30a422d844608b20d8c21303610a961c686b081eb03d4152476b89361e622b1c4a50ac51c4e2e187748d8f07b413c86e283af13540eb829716f51666119813d0b3117d623b85f489f314fc27c46bf809a031233dc13d0622192a330c7f70cb5173e02a80c483b7076c2dbc0eb1061122626285e70d8e12222c5c4c50a6e179c3b5858a8803095c5bf884d05790b5633d8238855b100416a880d0559086624f856e81af14f406b4199898a114425182190eda06622c5c5e70a6e1314244843d8b6e10f42ee44fb8a6e039a27ccb5903790fd616482cd05ca0e2c1fa44f58ef21c4c01082bc851310843bc825716fe0af405e84f501d60a22273c4211566095404080bc88f70c34184445987162b8a0c0c181026905ae1928b99061212640b582d68897173c0f64409827a0c443ae43a78b162ccc10f81ba871f147c27c4357867213ea06bc409165103164b0896d06ae035c062896512b20e3c1d34429845212aa1d3c96f074e12641fe8969111625ac4b789671552256c09f833f076f04a433084aa874f12644b4871d11150e3e21788a2818b035c1ab895912da258c1c7845912b225b41ab80d7018a0e3e29c896f074e25ac1c78967076e256c0038968876f1ec418c895c871f14e444e896881af25644af896106ae25bc4b6896501ae0ff41c7896b071a0404273830d0622259c42a88e912d2147c25e88251092014427b813b02d224b42ec844b10421ac21c7c95912be25bc4b2842908f6259c27383b707160e3c09d8145095e1e9c496896911d207842648bbb095a043223dc95912be25943ea84298a5e256c2028967013e25a206bc96512b2257c4b0835712de25b44b1853908f622a44b3830f0d7e25ac2e1831912ba07140d681a9027623a43ba838b072e24b41c28387079210a45da80d68eeb28fc40e854a8d7f14e424b8a8112d111ee4b6853912ca25644af835712de256c23d896b0eea25743d886be8eeb258429c888d0d7f259c073896888f725b44ac835712be25844ad8539080a259c07388aa889f0514474435792da25941ab895f093211444b4435792ca25b44ac8357089e222c0928880889f1644436886912c2256c23d896b071a113c1c9896688f7256c4b0840507be259a1abc95912ca1644436886912da25844b1847b0d7e1dd44b3895d12d60d5c4ad808d0f6d1dd623d8967092e1f74202895a8947128c3d645a3868e2932236c3371585116629c8b77079a0e841cd83890b4610a2062c775018a116423646bf863225b22d1c45d0b4511661e483c305ea11fc214442f959a1afc1d984af085e1fca1d3c539074e1dd43f982ef08da0e1c21e84588c7712b431d8651021922ae29c83cd00ca0e22454c539112d229e1d58b768d57070461e8bd48c1f0704057444f947e1a543074405827e0eda1c9c53716350c661e6831886af0c3c3078695149628fc1648bc905fa0e4c1ca8357089e101233ec30f02850ede18786ab071619f432585c10382207a019c3b70065229624b8a9307562b542d487f29147014449648a1809e24b235fc3b30d7d227e54c881b0d360eb4592489d893e2e3a43fc49f10fd1e56264879491371bfc37247818d361e044244897892a2fba449c30f1695223e24e8bee911b04fc187888c8ad707042b543b78a7e094c1db81bc911b16e43ae82fd07160fdc571488b80ae2572444c22f097a2f5a443c1e50cca0ecc56c48858276212219fc22915e90bc629d87c30f19082e1fc83b3159a0bc417786bf0fe612bc223842f025e082c1e787a285db076419f82ec8ffb1e9c078881e8f2b023424943198ffa) (ReplayFast.packedGroup 6 0x1d9611d8245029d1d6e02a896c8e4b2cfc4db472190ee014c44746bd8756125c45284ae805700ac48b437b86f622bc1d286bd025d1bd61848c27060d1ba618f88af05861af614d8720858f0b1c1844181898620b40ad818101aa1d24392426d878609b2293c53b019a0f6411d865109921854458834d0a4d190e303829a86b3190c1cc41318cc6194c09e86bd111502b628f835902361bd409880ac8bcf211c08644f9898a179c27c430b892e2eba158c4c7129d080610085788507052c1418110808b133c185849b02a62fa415880450dd10c5e44883168e6b104451245e3883a178c1c14377894e1e94600837703d50cde248848f061508160528167066e1d6c10243358b860cd208ec49b023a20e42928735096d1d5e25084c302aa147c3e646218c421c9e12881368d771f8426782a318ce18865bd814b053a04343b881f51001036e0a987e101b612344298651026a043c393862081b71f840a9830b18022e54248813301b6068408682450d762c0a14cc25109aa318414c468184a202ea25cc4a70a7612e434081cd0ae219fa386caa308451a060e98c868c4307340864403880629422d2c8510c421c3214bc49b0f4104ce42982510fc2300426a8b0302660a5c086457183fa16921dfc6810ae20efa342c1fb0b4b091c0df4317872e152a0b8c5c5083a1e7c0b886850eae02ea17ac35906a61d9415c817e85a70c8c2d28a1b0ef60b6c17a82d3062d1ba615982730dd121a62b080cf037621a219ac33507dd1f762638c428ed7022404b886b10c604ba371c3cb01da022228ec9070955129629c8b6488f30eac0f2851d0b19034606884498892020c05b42ed83b2043c17641bb82f61292099c14b02220654099410f8f4a054c246848f0936043c09a8c3103750bb615f82ed03be11e4089456182a208fc37144a58272158409a414783ca1c2433284a50a5e1dac0a3456385660ac40f18886828f1f742b18223028d221e0b186e8909f07642478843837601ec3e546a5861e12ac35282fc8fdb033c50f86dc8eef078c0b181148cc30ff45c445e98a422f5428f8b488a6f0c540a086610e5913360ec84b8887b0c3c18886f8849b14dc266824d0bd210f200ac015076910f621e85be8ecb126c0af877702fd08be3b2822e83b705740ed82ba8fb314c43ec83b30ac51f6625383b307f21c240f28b688ecb0cdc3b247d58a7e06f228ac17b0a291f0e2e28929064a03f45cc446786b2119c08d46db87e60cb619682ef15b90d6e08f81d906b604540db81fb02bd08b625384c106461c3c3bd41f191120ccc1d9866507f21c2436d81e5110e07c411647b78636061437e82ef084d06f60ec87c303791e7e08a8c250faa217405d43ef84661cb21adc1d9048e0d6a091c6650e120fbc0cd81228edb131c5844561829612c6125810c888f12c422385608beb0b143ec40658a5e0192069c47f01a50d6e08f835a87df0794421411f823e1eda116c3ef045910a635885db07ee10a2190c321121d167e1c68a488b3b11cc2fa4333893e0cca129c2530e5113fe1028337019e00943cf8ba289f3095427c444593322aa219aca670df50cce19983b105b509d626182748643265c4c2832100ae25fc4c7879106690dde11f884e8643265c4c28321131e015c4bf80550c5a2562190c321132e238a19fcb1515d909d624f8337105a056c16d802909fe111413a85d88643265c4c78321067e26141bb898712fe262c26380f712fa26044c8898d13120e342e1853b03fe02bc57a81c10452152c3728a3b0dfe1cb4255859d11d60fdc2ef83090af20ca43f64377930226344c88983071a0ff41bb88be867f262c4c78a31067e131c3b6433f92fe28cc4c68991130626241fe83490b860bfc3518701067e167a519c98b113a14ec4bf4a31932e26123e9c53b03ad1db64c3897f0c5314ec5844321932e263c4c2898b12fe14ec3d686f2863b0d3c28f8495098e039434d83ef0c520c743e9876c86370c6c19083f3884e0fcc0974a2d898e14e42498a2d06f6120c18d886a945b0e6c168886a944b0d3c53f4a1b8a3e02aa4cdc99d131d265e4cb899b131e14e44c387db1661267629c8794932f265c4c5499b931e1d144bf49998c2a18ea2a7c451098a106c59384430a9e0fea4cbc98f0a72265c4c184c709262664046897e932f265c4c48981061e224c34e868d17ee22fa4ccc745131d265e4c7853901ce261a204c4c71079005e204813d002d2656368863c92f7070411484da8b7705dc2dd44438bce14f422183868cbf0c4c32f49798692201a4aac58501c9254e19b8825158518960bb8c768abb189417f44af8b0a14cc2ae84af074521162d68bae88870fec221884483df12640f74951846e0eda4a7c555116322c4439494d8e1e0b5a499c4c7125524be1a482eb159d233619188cc92531234248856e8b5716ac18985c30c3e1b3c420482f8cd220bc315416b898e05aa456c08f027a295a369c6d316d616aa3adc75b004d21d6299892901851de631583ed0f951c6643a8aec8997132c2108779115a02ea225c71910a1006601a844b00311e2e3c58305018919b633682f2925714cc5644841827e137a41dc3110c012086175826a837306e45574813904212da3e3c52f0d0201923c7c5c30f91112e05f884084fb09f422546c78a82094426a8081106115c61f58570877b))))) (q (q (q (ReplayFast.packedGroup 6 0x24650389fb0bb618344df8521135a024409f81290cc6292c2b888fd062631bc07d83f7031e27a22b8c1c10a4226b409f81290cb6295435489450cc61a54081862b071628fc4e7857109a9183629089ad13f6110c50345db8a4226b4114823315ea26fa2d8c9bf0a42110c4d64219883e08622cfc5b905fd16366218a068ae307043fd83a90c55148629089e9064626fc503899d140114865a28323864625ac1288af5140d0c8e02a832313d11416029896a848b176c11d8245099e1d1c41e85410aaa12b414d810d185e2dbc4cc410f83b2043a242c9e9099e12144df8a070fa601544b54485940e121426ac05713d11216242896b0646111e02989be86471d1450341b5836a25ac20e818f140d06d60268945106e27ca055c323098206d4055432389820c8c5cd81b5119a286c49f8413809a259215dc6f7027e16c2045c2bb13aa022c22389c48163126c3ec80b08577221c15d808b13890d962e1882681170d944ea808b0b3e24ea045c36513aa104c26a838b06ca275426b89b500a6258431586690a3201f42c689dd105e040c04544d586ca275426b84d5136a014c04689610a0a27741d5851d8b1a01f4334450591920d944ea84d713ae0bac04581c5059616cc31786930276045c36489db113215242bd883889ab0d9420989d486cb2324175836513be014449d805700aa26d44b0853b03fe2bd4057861511561e4411084d50bf208a40e089dd021a268c26d838d13b216cc4eb8495027614844ed44d793be23cc26b850513ba14e446482eb063226d40e289d70eaa276c07389d88a0b0c644da804f114e24ea26bc98301162774282847910990d964c188a113be1e24443408b9306022c1b2849b13ad022e4c189e113be275c04584a513b612f44ec43658f7a276a15dc9df13ae18a424c89db101e1c7415d89d8807f05043b982cd0d22186c51d8b3d15da049c396803f18660a1438a42bb93be111c4ea853b1002110c4c142218a7615c2089c0cf03b2213c08987cb022a088415d82470f0e06da045c9d70936277c4ed8c43101e167c49d84cd136a08cc2648591088e271426b81c1022614dc08b88f311920bac04580530e0625841b284aa89af135c11985c30a961b9437f851c8b3f277c0278505863226d2223c44713be14144b0885b1276013c28189b48a0b014c02689b50be624ea223c49913ad110e057897b15e9104e18c89de841f083c4ea43f98692276a107c30f13c9030606082fa83fb12843e6402b855a246c282820f0c22245c0158919055a246c3cb890907f2248c1c68413124e0ff4330810111ca0c34492891d06de185449083210f2a21240fe82c088270ab448d80550c69083e156891b0c1a083c48a82ad123600ac48c8611122e247c209892300aa24342cf83fd124e1cfc48986ed038209541fb838d16e21b74190867b11c9104e107891507f30ab448d80510f062422058c70903ca0ecc16d844707f100ae48e89250056247c07b865680570ab448d8413124a1e8c48b82ad1236195c37a892300560e3434a80b10f262392058c9250f46245c32b88051226247437a8923055a246c22189270f2e24243e4836f03820c84058868a8f9318ac3e583ed076a11cc23f840d0f4b01dc58047a3855a246c492891d09322484066850488870ab448d8505055a110c48d4797855a014448d46118c220ab448d8505124a0ab448d853b05e20c8457a80af0452070402a890d04a2244c26d8921113a247a308c2ad0c21083e156820e8f2b2ec40e082ad12360ff4080830d0b3e247c48e82a5110a24823c1c79112491bd6156891b0f221832015c9250056131c490402b855a246c491891d01ee247c29d838d058a29a45b2802b0642239409887c91226170c31989268caf0ab432b456f81ee125c39481dd0f2e1ff2221c4e708270154486436587ee0e4a055c3230f0602ac1b286f487271ddc3f641eb894e0cdc60087a50ade04cc0f542ad924a14e43a28915055a244c3ca8920855b1d1448a8b77055a245c1d4804f12110ab63a2891501ae249c119818f07ee2ddc1c583cd116e14e4175891d07260ab448f439385961a4437f84ab0b42248c2ef87a2855b039c49040d7855a035c4848b63009a2432156c3cd1249086626284431885035e492853d01ae0e4c48b87db075229bc10c87f508260f0c09782ad12410e4e492839302de24621c9c91d124a0e4c33e891e94a70f7c1c84a49892a222251ec04d12dd28de1cf809701b11dee02a877a9147228c4b14a3580aa271a00cc64d0ca6297c30f80189467015c4f6472b8e5626f2518c04d12cd289611d81d5056d1d963b28588943f1504073483380a227b22c4c137027205640bd426d80aa27b20fbc747053609b42c481f7106514560868c1b0a2926661e281f50111265e1d3858092b303942c385ee929f01444f3490f91720144465490780aa22ea401c9bb028a23ba2e6c05513d1171e02989c0884b01444db40138a7a004c2e38386802714f41c38b210b9a1092008c0110026200a471c9bd00ae014c3c589e685a7128416948ab8c5a22aa458c09b0e4122965328934911f014449a4889871e2f4c42445ef88ce17bc08d488780ae26d21a7c34f082e315a43bc0571385214e02a895a908f2b7c59a8b049003014402b893b037a26d23f0c051128d1e7e4b1877b809a24f23b8c04f136d) (q (ReplayFast.packedGroup 6 0x33c0a98a6d0cca078c19b8259174607ac3af84e080f719a4067807b0e922e8c03b836d016e105420585d480f72cac01c862b04f21fb4205841507ee04ec334821d019e2ddc03b8097106204bc114825b041a0a54045802b135e011e2da81290de20d9c331851314960fe417f40398072022c488804704a208844188c67031a05340ab829d0ec20432023c04700f602d6260832b0ea501ee01c808a80d7114c045404780d6011c0ea80b500ee2efa035c0390116033c03d8831016a02dc123841700d6065c3e481cf035e04341bc82c307ce025c044419783ba210a089c62b18f61f2a03dc07b0f9214d4421407b80f6226403d874900ee19a40ee8ba306520ed423a808107d20fac06783e702260c84186838b0122070427382ab032e06840d284bb013a066c36e81b316ce15dc510813f13dd066e05984e301d206fa03dc0770cd20e2c0ee809103aa07042738113027605b403d83790336067c206845f061a0ed41b483eb097602744c340e990ce27c203dc6dd047a044c0b68379061a04ec0238229019e02dc58e832100f207040ee8091175a26944d889a9040e268203cc0770f9501ae29a81b30f91011e01c8113019e022c19282d0807300e43e582f900d61bb41a5823d008e091c2d3406b808e00e43e580cf0a822aec2fc8817042e0432023c0390f96011c03d8aba808f0be401c86ed008e0d2c114835b0a6a1f2c29d82250442033c03583f7072501ae067806b0b6a26ba035c3790c560b3c3e583ed019e065c0d081a5173a01dc4f880b70e86219a023c84300730be406781cf03aa01ac0238817021a00e41bc40478a7e06cc1a54039808e025c0238439061a0be4035804707ee1d0c03c844d08be117441881af0382044c0d380cf01360c8417e869f0d3a297c52a8039187a008a01cc02b05f200ec2b283f9006e00e414580e90c8e1924339871703e6179440c40798876108c03c8ab280d7011c03581c8808f07540e780cf0cd20abc2a0839f102e04341bc80470672139420a80b6808f07540e780cf055e150440b810d06f20c3433483a507521b1c1c581c105f2044c19d8047004604ec1f0409d8c96272c04e89d287c300ac190864b1342272c2dc8b4a855f19a417c82af044207540e78113019e0ec4220835b17460de440b82c102d90abe17c82210cd207740ea8113019e0f841da84ff055e0b46014837902d90abe33480cf05a20cbc09780ed106202dc0d782af01110f8617c866903aa073c0678483075a0fac1f48bb306b60c3419d8817058204343a481a1034a12ec4e4866907d60f84015852d07e910e60678392878310ec1c9c077016d01e60d7807910610de60678025033a2e8a1adc53f0a6a0d2c0d9862b0f960fb41da847308fe10e43d2434b8dba20c422f8423087209de03b86688443033c39f82510d0220c422f8423087210ec334862b174608740ea814d05320434248858f16f5072603e8bd8836f0e4c3f6849b0ac502ae1a580aa80172694048838d134e0b340e4869712fa26bc4d58a5b036e26a402b8055133e256c57a80af04aa002a0dbc9a5135626bc16284d3036e240a103c68b0b862a5c37241c9934e26944d78057133e0dbc44741b793422694048838d135201544ad84f9015e26c446181c10ada1a2a0c3c07b036d03d629d813d176206fc0e0822900820422017c5e304ed002e25e851f092a1aaa004c09b00b20e3416680570d221a5c349861b1476296c35786c90bee00241bc800b01ea267c4bf813d1116320c0848127003a061c103802e81eb0e34166869714b61a4430d84d50442269c0e084ed130d00be0e48285005e03d2110c38d059a1a4c36486910c361a5426a81c1044214ec316835b07fa1a2c04580f700560c844d48481119d0d6e4d881311321002e1c6800906f2015c005878911aa26bc01f89f5068f27f416fc49b06b5002e166868f0d3223144dc89bd133e0bac01f82e313760d1c17a4009871a0b3434986c90d22186c347861300ae016437383c1001607042a4857b088e0764462802b05be00f40018008888f111c110853b10ad002e16686910c36002c22384d5815e088646a89af0442263a223c99f118a25fc110c13d15da00aa005c2cd0d1e184c0158221118a0b7c01e89b910be002a110c78911aa0b7c01e89f50016045c61a40918122263411089e900ae01444df89450f12281a110c4d5044225ac048898d009a111c4a244d58122263424d89f28443234c0158a010442022c2d687dd140d08860da89cf0122280449789fb10461fe450341b58a4226b411089fb0a0a06d404588d309aa23f44bc802a89ab141426a896b13e607bc503450593d202444c6805700a226fc4a282f1140d135626a808b036a173226ac5cd05f2014c4df8319140d111e3da8446844302444c684a7140208844f480570a0a26fa110c091131a280425e84a70b1902460488a0109aa26fc11089e9143e27ca110c4d5137e0244110808b13e603dc503422180a2251402a896b0ae2273c26a89bf1402024425e84d30a4226b4503853b044218b457a861513e61d8c2fc8a090452043444483fd0f9e058447e457189aa26fc0488a01093e141638e8a0689ab280404884bd00ae02342c689e8812318344df84d50c1a26fc5008091098e281c2a885048123281c4fd85b10a0a281c0458a010122282410c84f90b25) (ReplayFast.packedGroup 6 0x543a48197004600ec03c883110fa012a01dc047004600540cb8ba30e9200d401c803b087604bc22f883110f60aac0254047802a007c01c8779008e19a41d7876f1131011e0718023002a1de401a803910f60aac44c403b804600d401c86dd04e21fb2011c015032e2e8c011843b083204bc01d8427010100ee00a8ba3061a01ec00f80230842022c1fb82fd0d3a1a340cb843b00720cec1ef850907160b342f04023819e02dc03c802304ee00540cb80ed084d008e06780b704ee1b741278243019e02dc00a819717461d2400f80390882008c08681e9034a0ebc230812f067611a43624023802a0ae444c4015806a00e400a82a700461b7412787ec804700e403d80350276011c1fb803b08be20c41148077061a008c0454077807611dc03b403b807611fc21d8077819e2eca01dc047003e00d400a82a7055605b401d824f097e20c415084ff00ee14c4614407785520a9c00f807b007207a40894047803e00d400a82a7055602d40b640238e9a255a00ac0150046146403c4023803e0c8409d807b006a033c02381c1112a01dc15c8095043e07840b6866909fe0e2c33383b509060fa45d9830d09e212ec0114077803e011c0e08015006a02a409d8039019e07a40868bb906f2067c07682c3019e01dc097866704ed01de186801f064211fc1b0803b004a022c01583f9018100ee01a807b007200ea023c079002900ee21187ec802b00d403d80a9027600e40678831016e08a4139825b07ee10842d7840f0832022c00a8779025e011c4ab4015819e02dc01c883104e600d412d840f003e01ec01d82b9012a084c0f0816d0cd213fc00a403b803e00e44188273006a096c01580cf016e10840458419081e0fdc11481e9058204345dc8379033a04bc2da832f0365009626285108047192c4e4401f806a01ec01c80cf00ee007c011802502c61fb401d843b08ee0c7c211403b819e007c0128035007201dc01181630fda10ec0ae816700760cec20b82c307ce025c07587cb10620e04044401f803e027403b8039006a06dc21d836d00760cec3f380a4803f027401a803900ee007c332803b00f61f240f187ed0606138c1b6804b0b2a1bc453d851113e1027603b803500f600e45d1837902ce058c3f6804b0de211fc23b837106ce108c1838555091a02740a38a02813b00ec03d8113021612dc4f84077819e02cc2418bb308fa01dc01c8097013a2ee41a181db0e921f9c08880a51512177421086c506aa0fec04689c0816701dc067809d03b62e8c0cb812f088210ec1c98668813b02540ef87ca80ef033c04e403b819e00ec0698077013b10643a54077819e01dc213812f0103025c3344077865e00941b88184807721c401c84a70eee00d403d834b04b60aac06787ed0e1a11dc025822907ee022c2da8956806b01ec067809d01d203fc1d88035106202dc12b842308ee04e407480ff076600e403d80351062095c06780b707ee08a41c584ff013a0c8404581b500760c3417e869d0d461b043808077038a015c2a589e50b8627b203bc9bb0956270a01dc0cf006a02dc04e80e901fe0ec403d883104ae108c23b8bb2806b03a407f80cf01c201dc07686110f96109c0e08767065e04ec0a98025064200ec0408b7f02ee00d43028622810300e407480ff076601ec03b87cb01da109c3b38153151a087c0408083065e033c012814d0e720b5c247848d06e60274059834b16ce04b4287872a827329b43f3886481ff19a403b86690c56087403d8039106208fc125810d095a1caa074c0e90166027403d80cf0cd21f2c07f814d02ae056c08681e10cce17ec1da40ff8cd202743a48ba3032e110419d8595170903a6059809d0072033c04a80e304ae08fc0868379029a12b40cb818107820cea071c077106102ce12585b6813b01ec06784cf09ea02cc07186dd016e090453f8c73047e0c34192832908d204bc5dc8097022619a41aa81c1071612b431b80eb02760c8404e8520816713d4267807b01d202cc4168be9027219bc611813b02ae0a74086832102d219a43e5875310e20e2c0e081e1061a027424240e9882e1034267807b0072033c245875310e20b0c5dc83e7012e044c044821310d207a203dc91101fe01ec1cf83a5075200e406781610b3a04bc0cb813b01d2022c0ae815302c600ac0db83f7036603ac418822904b60a4414a804681d701dc07588550f9506ce4d089a9125e230a023c047005503a603d839f074a0ea406781610b3a04bc0cb813b01fe0eac01c81690f9607043b78a8d04260aa40638083043e03a430181b30b02148c0128739097506ce19085f10aee04243298a4b0056276c5178893147103a61d489c9075605841d484a9073e0e940978197007203fc0b487cb151a033c10980c7010614643b7816d03820c8409d838b0c960c34012874f03361bc41bf80e90db9066e54089f081d3195410180e90711031e06380b682d300e404a8077106209cc0b4814d096105a6139877d04b5058607f83ab073e00e4067819b02b6059c0b481610fda10541bf837d06720094378873903660aa40758787024220c404482950af2089425d89f4836705840b4815b0072096c0868831012a02043e58603043e12ec2ba89f4833703fc01c8749174622642ca833905562e1420a80ed09d5065e3a4836d174501ee01c807b0a3a142203dc07b0c56))) (q (ReplayFast.packedGroup 6 0x1c8209cc0151171042e26988ef1006231418a833f0f8903f609b823f0e4e0af407e872b057a04dc11f80fd0e4e04044e089b91376242c5244101826e08fc15e8057011a27944f189eb0fde292207ecb9b0aa2107443a8bd313ea27f409c8a0281eb24fc185894281db00cc39040e390f22702070c8f5002a24f206dc4dd13c900be06f802f0116235c07089d301b600aa06fc0df005e022c076802a81bf274c4f688d7005e022c07180de805f03d4480802f132203f44f6805500ae25bc4e18a0b100a00944d840fd82fe0602017c10113a6129c085896f01fa00bc4f6805700a2270c4a482f1141500be01780830b050406080896f00aa014c4f689c30e8a282a080c101129201440cb41018332270c08080f512020afc23781d9032a26c404889ff0a6e08a4143800913d9066602b819782fe27b20cac2b50982040407a8901107a11bc4f680090121040607a8901061a0c544ff84c10942042c4b78b9b13da015c02889f713860b7c4a440fd8462131c50240d98b8a0b6449483a9102a104406c83f10fe203f418340f58202060400a80f48303282c4b780530e8a270a0bfc41d031e282a0b6c47d146d05a62648514808b00540224167855225620b1c52f0f7d05861fc892082bb13243b2410f89921622058c10f0161051e00884f8827312541c7411d85720472099c1110d75049626481ba82270a9c1264111866e04ca087c3df03e1040608089ec821709b402989c30f6a21b2070c0e313620be4070802a81eb03d44a4410180a201544a4801512dd038e50282eb01c603fc48040e385d603ec07189ff02b6293c186884913ed038e18780e281ff09ac07dc349005503d6419804d009e25bc4e18503141503b607689491066036e5058a0513ee12643fc89ff069203d406d89b11202201c46b40f5941614e44fb8499086a0e841ea80ed12920f2409787af147903b6076892913ee282c24c8c4281db27dc076820b141503b606d89b105f203d41ff8015120227b41a480fb1322235c40380ed13fd03ee505802510ed03d61a482ff0d3a295450589f701b6082c4d8809101f6264407a89010ace00944e140fb93da0bc443b40f5869200544b7805500a627b44e183a908da2b8c4ff83f70b3d03b611682b5140a03a409d802b1362022c1a489f7065a0bd41a8847308ce16ec0b240e9897a129c58285e91645036e07480db13d903ae52c83250ab20b1a06dc0db141603ac2648a0481d71f4c4e18a3301d3282c29c80071409038e17c8bf70d221a8450582fd028627b41ff8051002a2522070c08b024a037c4f68a05011627dc07089ff01ce14e450540e1925e235a06fc05700aa01444e1896f129200544808311001202443c88a0a81bb125462140db80aa25ba069c2a30532124431040cf92d21f744b640c18242141c15585ee817f170c0a08a6307dd02ee07d85c3148502d64e689c913a2033424d898101ee272c0598443134102ce4e8880512be1d1451a40a18ca61b3c082810909ba045c0e2851701420242054c0a909361b344f140a9893625944fa89f1009a24fc29380531371029e0ec80dd05da029632885e6808b133c0228153021e1cda033c2a9057205fc2f74049904a2a0c40d869b044617f2014c067140500960ff80f48023009402b8029092a004425f8a93138100960128011005212544db87bd137900a600889b9004b023402b80250052279c27d89ea805312fc52e402593e2278c3fc89f48027015c47a40118a7e21fc008825516e2005437681c10e7e139c04580131302268447884ed0ca6193c5258a3b08ae05dc4e6848913a1004e008801509ce022c009843d0151004e008855704aa2dc400a8aeb01221cfc273808b0dda070425f80251302268447884ed027a004c32983f70c3e007405f80ba804b1cfc273808b0dda070429f825500260fdc2de80a70b8202fc012898511ea00944d2813d163e04c2012c38d11222d4a009c2fd0d3a2954009802509da23d408088f0804b261408089808027269408089a080231bb4559821309ce12fc00980a9093a128424a81ed04fa09ec13c80a507ee004401284fd061a022c5298a4713910096274802880231bb455982130152128425f849d03da09e413d80130776134c37c802509d201245298010804b12fc05484a1014a1bb45598213093a07b413e82790e7e139c29f825509fa0cf43a18af50362191401240a9897e2a12052c4bf0dda2acc109853f04aa31c42df85bd04921dd42e885d303da057c05380df014a02f40d1819503420a3c57a846b09ce17fc1a88024814f095405d40138a7e0954053841f002616f204ec745128d020629e808107521f6c5bb89f481030be44a383cd0332250a03cc9bd077206d403c89c3094e270429c8b77031e0f345c7838b07ee26ec2e1861106920bfc34e86a30d821c042a387690b3501ee28f81fc80f31fdc49b804d12ba2d8c1e689c0809711444e0401f866e012c099801e80ef022c188820f04b223d2025c963066e014c4db81bd01b5007e4db804f0e42007c49e40478276051439384c313c900d631989ed0046271c01a832313ce14d418589e2807700ec4e34035806a00ee04589eb13ce14ec22284c903ae23d44b1840300730bac465403593d6278c4f3836f01ee11144c289e511ea170c30781a8804727ac4f189e7099218a200ac039006a) (q (ReplayFast.packedGroup 6 0x251c29d83bc812b0ff41c682eb0ad21ab434882e10145022600c81030b9e022402b88c48113094457a88d480eb001c39587d3140500d600c808b061e00d447581550be900d60a9815b1311008647b801512c9001e00c808b000e008450189f1139a22a433e89f88043008401a89f5133a26e201ac03509920064045892b00ea126c25287b90eae27f4015892f11a901d60108075133625fa03ac035004200640458075011214e44548a81011a19f44dd4089938201fe029804f12da00544a34075899224ac0488035004200640458075138223fc0e2831100562d2c029869d0f162954346802f0212041c104813b022e1e044fe4075806a006404588a90bea050a01ac021000e26cc4ce89d0804300a42a08021112e001c00c808b09921eb4540892b0936024406280750632181c4e889fd131e0e9c1878089006a01fc47f4089944a12b431d80a5039e212c0fa822680ff05140e084ef005e1e6c5d4843e80eb006403a8319128d01d600c85410f5a0084540849b0d7d00d64e889fd131e112c47f402180320c644fa4007803200842a083191406001c4fa4021877202440108035140627d44a389c1099212643e083a9005e0b6c186807f131e01d402989fd12da0ccc28f86db082a0cc4430407f804200d44a389f50932280c4e087ab023e049413440758b8607140d68053028a25b4039c01511fd00d60108539004e00d4046819a806b1f6c0038942804f24dc3ed89b88043012429c804f137a001c4dc4019803200840138035145a27d44a380070a82012602789c0806b00d401080b3008900d60138021003201d420e807f0a8200d4048830b082603d201ac07f0032008401a804d013900d600c8075083a01fc2a0882901520c840108305005e01244b3892d00e600d203fc01900ea1074010806b003201d420e8021110101d60108019060a00bc02484cf0d620c2443a8873061a02444fe89c1128e170c1cb81c7062d01ce44d8c4880d71cbc4ae404590de26ca01ac019060a00bc02484cf107a10a44b3402180320114203841d004e0084267806b04c6150403f852713ea05b401a899710d501ae00c8045083a009c010807300d60c340b6886a80e70064022841d004203645b0406b8032011420e806b12ba01c604680ce80d700840138019008a10741fb802b01b20c140178049099e01ac2e3870306f6310c241834d015221ac190836b0a1a177c2d0823513762314175810a808b006426786b110e601142e3896c80d71a5402989b317ee2312022c4cf0612006401080d9009231cc1a2844910c5009e00c80290032133c5018c43011a26f2010c0150032009c0a68157004231f454580450a720f345bb806900d6022460c81f880d709042088c2d08e1011600c8021048210441828045002a280c122886b0aaa181c1cf83c5012e14cc039822b07ae0aa4077876a80430064374802700420ca418f8157029a0c140228015099e00d4299806b0a82063412e829314060aa460c873502d207a43b5830107ba01d2035c0190dd2009c010815714061cd40bd82c3012a0e7c03840358c0e0a6c3dd4027802a0c142678135006a03540138737063e1ac42a08642806b16542154019803201ac01a89b680d7006444f81a7003201ac47a80a7802a1c82035c01900922794035893d014e0c3418a8c7d0482271c22d88110f66006401ac06b006a24f2053c01900d624f40538035136d029e00c88cb003200ac0538985009227940a28aed0c3e278c05089ea814f0064035893d014e02ac08f89e2814f0064035893d001e133c05487ab04be052c053872081571584092801913cd01ae00c8771003201344b1880513d5012600c804900d6258c05589b7006a1dea055c01900922164035c019009227ac06e801900920ad44c284cf0fa626dc144890b0122071426982f9011a013c49e88cb00d6271c17589e30202147c09d80ab061a2e2a06ec01913ce012627b80488157133c140824080930374182802f0156133c024848f092a16b44f889f50e6a22cc43983c308fa120c4578b6f07ee0e1435983eb077e30642ef80fd18fa142c0c68bf104ba07dc0a740fd899e0c3427983f5026e1a4411486ff0b41012618284cf105214e44fa8a030a3e1cd44598049053e0f8c1c183010501037605584cf139203744e8401981fa00641288133064205d402a805112da24b40578791038222ec048896505d60e344b480f70b661114227896681fb0064099832102ea015c1ba84cf16821c8400a8289049608fc46282eb137a26e44e08acd005602440858af3137603f434b814f027604b452d8105022e059a00cc15902ea04cc190805706ea2d0439080150e56270446288ef031a05dc5f4813b00560bac01e89b9021600644dd8105021e147c24a81170b0e12d20acc17507b214d4048838d0a7600cc0178be9031a064c0998321140605f40ac810d0ec21f820acc15702b223fc3c789fc82eb0604059813306ea133c0ca805502ea09444b6862912c905d617c806b0066133c1ec8be9031a123c0c9806f02ea0054075406f84f209fc0c3806e832b0154028892d100a251a0c0c05713662d0402b83750e4226f41a781810f0a12644dc4181863626e2099c1950302126c3f581330eb506560c084cf13ea29a43e980a88303015c4de805706ea26e424d8051126e1eac08f817f824a) (ReplayFast.packedGroup 6 0x107c00c800500460fdc04681a700fa022c017809104661a9429487f9128d01f60388069083e0064002802307ee013c0d3808b005e024449c823300560d2417f86a30d4e1c0430484ab025214a4036c13b01d101a60278068803301c4027841d003201a60c78946803301c400281a7011a0c1420e800718b201b45cd8c7300fa0f44097838308ca02f405b887d003201a4371407d883a0342036c015083a001c24884c1070e0e24043807d010601b406340758f860362038c071011a014c0674071809e014c4b0892d000a0234029807110b625b2038c95f00e214e44b6407192d21ccc4b3830f028625b2002c00500a601c40624005800a0234027800700e901de0038076800b02341908005083a1dfc0c7802f0102013c45681c5128e2b540484005800a05dc02783210056022c1a4807f001e023c0c7809b0d4e0bec18880948137296c30484ed0356222a04ac02b01160d2446a80a313a227d44a38a030022119c14f87d70f31023e1fb841f05fe00bc3538609011d01fe015808d009e014c05480a501360224010807f012a239a03fc1ef00fd026e1a4808d009e0bac52780dd0ff2020603f88fe80930bac527830d01ba21240544005800a001c19088c3009e029445c84570cb629542b3809107722b543a888c707ee107402487cf01150016190808d009e001c0028075926a00544768075134201de42d89ae80eb001c03a808b083a063c4d74075800e0c440a189ae800b02340278075060a022c03b8081000a1ef40544081860a022c00889cb01120a3406b4077860a0204045407586420124095865b14aa198c34a804f00ee026c49c856900ea0e2c5bb807e813700bc024812b0cb629540278053034e0ee404887b10ace14a4473802112a607bc5014077811a005403a807711e2025642d88fe80ef159c04883b907562ddc4e840758ad20e2c5bb88ff13ea280c2b38005012224cc0454049846600ba022c497073a14cc1dc83cd0b0a0bcc35e8575042a048415981e70746157a011c47900660ee40228023011614cc0738479006614a418780490286251a024c30f02860122023c04f00d5008e01184790066022c1dc804513ea050c18785288077231449789ba806711bc18c83b913a200cc01cc007063226ba019c31901160c84011888d13f9008e299809e803f0514031806102121cc4388401987021ae2003c00700ae0064045802b0692008c00f80070066231401c84c91382128c4d982eb00a209ac04b4039803e2c4c00340238072007e019846f006614d4003802304a21eb4394801e8047001c00c85ce803f01444a14007800e007c0118007003e00cc00c804704a600ec0174047800e1e7c0038033003e14d43d689e6806b02c4091401f800e26dc0198019011600d400f8985119600ac1a4804f0e42038436989e508aa27aa00fc0070032022c15a89e5003e23d418988cb000e006400f88f50066022c0158b4b0d3a185c576804f02761a2201ac007006a271a01cc0070e4100d600389b70e42001c46582eb0032022c02780ff01c100ce01a80070066271c01c802b0032022c1a48059012200d40038075130a008c4f389e3136e13240e287211196038401e86d313ca0404199813b0db6042423386250c9900e601a8007127a00d40038033138e013c04d4033806a001c03a8985012200640458039127a2b5c0e589e70992011c47a804f136e00cc017871313c627940ad882d04762922023c035000e01d44c280910032022c026831112c60bdc0238770807300e41628035000e006401d8033005d00e602c8035000e00e40708720807300640458311006a001c00c808b00560d2401c8a4e80eb00d4003801900ea02544e3807713d6278c24d80b30d220b3456b87ab023e13340bf40b3806a001c04a89c7003201dc059808a812b001c01a809512c6014c04dc023136d0256003803500ea129c264825f02a2049404a89b713c6047c44f4095800e00d40114075806a001c4f3403580aa00d44b4803500ea1bcc01a809509361b3204ac095006a02441a08055000e0064045895f11d2202407683fe812b00d400384a700aa1c8400382ed114500d603a8035064201440078561012a049404d8057126e047c4dc409b8572034a04ac0190116024403a8321056a00ac1a48051012a00bc1fe82ff00ae1a8c380809b0956280c11489430f1a26f204dc941057e26ea04ac09500ea0c8415a84a716fe0a0c0c181131405025603a809b012a260204dc05100ae025449c82bf1365025600c808b006a0244003880907ee0ff4017840100220af412b873f012900d60288075012200d4044809b002a24c40888376813701d447588e7057e2c3a01ac09b0032022c06a830d006a037405488490041037618785f5002a250206ac38d0032022c166869101671a84055cb4b005502a647d80151285029609c88b48043008449f409791de005449b4075820600642e780750e7e095c15e80110206001c47180958b16038a044c939002a23c203ac019011603ec00c808b012200bc0448095020601540628019011600bc1fe805100ae0bfc34e8617012e130c3f48075014a26cc49b89b9093e09d41998a490a3e23bc2ec802b02761c62052c4c304a21f4c0ae8761128d025e02b80510206025c01580190116028c57b89bb0da623ba051c9fd0da623fa04bc015126e)))) (q (q (ReplayFast.packedGroup 6 0xe8400081cd03a60ee40148007052e01843a2811d021a07ec55a80990e3e2e7c1e5812f090e00da030c321009e129c00081cd03a60ee42a080290e8a0474342810c809f01a419084a7077200ec014806d000e1c2c0308171009d01862538029098e2982027c321094e00a43ee803b107e25b201dc3210076013c03a808a809f0c8401d84a70f6a013a01dc0610076020a031c233046e2572030c03b03b22aec14387d113e900ee036803b00c201f200bc029098e005a030c06d00760dbc4f740178562154400b403b8e8a001401d405f8112257a01dc029005601b402189b3056200ec045405d912629145a1405b8df61b4452d860900ed005e03688f91396005c4b34043803626ca01bc5230a25006e00d88ee8063001c4d7402d94622502014c029000a26f200fc06d000e26a44d0801b11d9007600289b2803700dc00d81a70282007c18a801700da010c1c58395072e2b8c5ec805b16ae1cb41148285156a007430d861f0d221b3c164863d09ba0b9c2e185c903160b5428d401d850a05042a18b3d003a062413280c90c7219ac33c8179047200b401885910b8602142bf87e3101a1f7a00dc037003e005c0218395072e016c5ab801b0e59016e0a083150cc6196c30f86cb167a007431e84dd18661724049401b806e050400f8315002e0a1402d861b0c3e1a4436782c90c7a137417385c30b92062c00d851a80b70a1400f8043072e0e5401b8141062a005c59e801d0312099406486390c7e19ac280817918662cec26e86cf000a180446f88dd11c222f42638550808700dc0a0801f062a005c16687730d22186c51d86c3167a00745ab872d0c7a30cc13782850b86006e00d86d4806f01e401b8043083a00e2021c017000e256a01bc017000e256c01b8ae3120a010a01bc31507160b3434886a1006e2d2c1564043800e00145084037800e063c50c800514521024038401f802e001c00f804312ea00dc50b85ad14561f745134037862a00dc1c582cd0d221a840218b4b1245010e18a803707160b3434886a10156010c01b83ab0a66007c00b82c5000e016c1be805d08360c2c20e87c712ed0176036800712c2107c50c80650066008c022405b808600dc1d583150716007c00b800f000e016c4a5805d0066008c5068993038629da02ec0071429016e299806d000e0c2c0028973141e0c1405c80f11452207c0d7816280870c5401b838b059a1a4435080ab0a66007c00b8007142625c44228a1c806f007c18a801700860b2434886a100b6030c1fb8a51006e0c5402182c9003e1a44350805b01860fdc52886c3002e017424b81450eaa137c0e085c1168d0176003873b12b6030c0368007165610742578a188087007c00382eb11b2010c2e082eb05ca007c18a80070186017426f81450e76017c17c806d000e2adc2d484d10046230202fc3150b82017426c85170186005c01b806d07ca12cc2a982b700f1017606183f7002e01b43678a4b144600dc24b805d095e16a4566405d8a66001c02f4043803e005c00380430d9e292c02e853301860fdc5118037092e1fcc02fc4931452131c50c405d8d9e292c02dc017000e25d402d89051455016e00383f7083a288c50b404385d6007c00388d9000e010c5bb8a208087001c17282eb062a1d0446d4037800e284c20e8970803f0c541ba81410086016c391801d05d60ba417386190c3a187c52f86630d9e2d5c396863d09ba29c413382850862062c28d86d50dbe1b8436b86d90a0219ac33886b70cb21c1c30583990b960fbc2be817905ba018c00f805d023207cc108867501e603e401b405b80860c5400b837500b618f436786d10d2a1824164872d05d2099402f405b84de050418a807f167a016c030868280ff09bc18a861b0d220b24030c2e900bf0184219835880b709bc2198c330dbe190403080c88087050418a8017059a1dcc34786910d2e1a5434c861b14761b0c52d8b3d190200745ab872d0c7a06441af826f086e0a1403f83ef186600fc53a86d50dbe1b8436c80430ce2190432c860b0062032402f805b03e613b408c86770afa0f4c1ed82e280ff09bc2168705003719e40028238802f005c00d800f005e01fc26b816f010700144e0407f803600bc29e801700fe0c440a1806d13fa27044288609064d005e03f801b00da1504017808301160c6400b89fd131e05042d28851128e182457d8b708107006c03f802f00da2c9c0b7838b13fa050418a8a030eba27d414b832080ff01b4003800500fe267c4d789ab0a9e00e203fc02f0037001c03f8745135e01fc3a2801b010301b44fe401b846e0dd400d407f86ea01e411b807f0037050418a872d0cc6196c30f86950d96006c00e8a4105920b3431e84dd06ba10cc17485c303220e6435a85010a3501fe036807d800a26ea03cc00500e3001c4cf406d80e201b203bc4ed0ad6222a036ca0300da287c4fa40718e8a01b2033c4950a3e019c060881280db00144e089bd137214e407340698116013e002807912fd00664a0885b13f90016034804f011a00140388019011600ac1a484790122001c03f806d16ee063c1c583f7083e2e2401789a1139a0cd43fc89ca80db274441088d480d3013c046800500e211e40488019011600ac1a48c6b0eb2216c017830d00fe280c03b80bf046627f40368a4c809f013c4a1804f000e24d4027807100d2) (q (ReplayFast.packedGroup 6 0x5c01187890641008e00c802d0046015402c802101ee23e400a8966805b006400388ed002a214a011c059004602944834023827e01641758055004215bc048838d003f183c2d940198002001c4d2801d01ee0dbc4f284431309005e00089c700aa017a002c0170046006400240178002007c0028023002e0c8417887b716260d3c390401f8046263c0028017140600d43db40178046001400b8019803e27d41788320802f00040458023093200b400b801901be00cc3ea87a1131500ce02589bc802f001c00b899e803300b40118005003222fc46a82f11189006604583fd00320154190803312da0bc44ae4033805600f41a4855d100e05dc01982f1068d00ce4de8037137500b602b80048033006447588ff05e22c3a011c0050032001c02c81030046126401688ed006623fc47d8055018a015c04b871d088623e2019c019000e23b424c88ff0f5223ec217802f019a024450d88ef0f6223e2016c02309320014003802d135e26ac4818007019a005c045402d805a00940198103000a008c016803911a20154062808b0416024401581610da627e4008802f0b3226f201cc005004600b4019808b00561264228842f012200bc2cc83fd004a04f446283490b5615344dd8177006f0ccc23386da806700b40118499000a1ea4217802f0122166402a8033098e03344ae834f06362532019c023093200b43d4802f085e02442cc8025137900b60118499000a00b40458a0300662a6416b83ad0fe200d61a7875a8067008c50184c70932001402a896d069e0c6c387402d91aa00ac17c8103000a00641628059007a01540628095069205dc31384568047008c4fa40278a7e037a011c01911ee006c002801f80ae26e200dc0250035001600e8001003e258c00c88f50052008c4c289e700020bc44db811f006a1264003800508a2009c18686fd030a209417789e5084e0c4c1a7808a804f00040178233012202fc4f282d301d2057c045813b0b460d4a011c0010032279c00088f5000e001424c8451085e00bc04885990045007e000801911ea001c002801f130a00a40298023804a26da00fc01f05e200a200fc0011161006600a801912ca015400ec00113c5006600a801912d2000400c805513cd00660008019003a126400a845102d600bc21783ff12a6031404880550002001c00289e512a2000400380050dde261200eca03003200540b580c500aa00a200cc001094e00740138473023e1ddc33f822f002a00d40488847004600bc01682f10bda00640758491003d00b600a875b005300044f5402787920fcc2138af88047005400087d50e41007e1e78200803b129c4fa801d08a227c200ec9f505e200d40488205094e1ddc00a802f0bae006438589f080330004003826101960ffc00c801d12b626a411a8364803b00041198057104e170c4f2401b800e269a00cc00107fe032c003899f000e098403188270b8626ea00bc059002e002c002801905e226ba00cc9a70a8a024400a88ed12fa12644d789ab028e1c7401789a905760c4c05d400b9342001400b8935002a23b4188800b15d6077401789a70cc20e2c3d389ae8017000400540178002214c4d24005934a000600d8005003e000400c8017011600dc44689c08037020400cc06d003200143a289ba8033006c0488017011619f400c401b802e00a400e8001020601b45e180330089006600b808b005600641a4801f00da000408180290a86006c0628219005e00142e189b300b600ec0e58088803700640298026802f007c00c8029003a000403684c71256024400d854f005e005c3d88023004f1d144d94023803e0004014806d0036153c017801d098e24ac04880170f6204fc00c81b900461d140214023803e000400b813f005201b400d854f005e131c2a8801d125602441588873125a0fdc4a840178052131c036801b0aa2006400b802c8037020401b8027003a00a4263892b0122006c182802e8037000400f813f0b861ec400d8023132a23fa013c01f000204fc00e8029098e24ac0488305005e170c0138947002a25b440e82370cb60edc36583f708f6210201bc01913a1009e00f8001027e00640dc89d0803f00c40148027098e006400f80070aa20ac44524027800e009a00cc029003a001c24c801900621f74013c0050072267a00cc029003a12643de802f0772024400080190eda1f742a080810f62270200cc029003a12643de802f077202440008037008e00643d889c10a72009a00cc01d093201b400c4047806e01b402c85290772024400081cb00b200dc0458029003a12643de802f0f62165c4e0806b03de23ba01bc08b006e0ee404880010396007424c802b00521ef4017806d0692011c01dc0010b8604fc2dc802305fe1bac1fb84590a9500de00e84990be60272011c00114b61824084856b02510076000806d000e27d44d389ef000a110c4dc400180520c8401d801d0a8200040458037127e00a4190801d0a82000404580370812104a000c01d0002008c3a289d0804701b401d802b0046250449788b880470c84014801d00da00ac17c802301220174023c74513f90076000801d064200a402380230122022c01d802b00da001449b805d1375011e00289c10052131c2a8803b008e001449b40478076011a01bc49b175d000602780010e8a27d2000c321094e013c2a084350736) (ReplayFast.packedGroup 5 0x279424a871c8023000401480af03822bd4114853b03fe271c4f38007134a003c24b85850ffe05242ba84630ae6022c4c283c70bd6101400482f303a2279447a88950a4a12f41ab400f800a24fc028801c80170004002890e8013010427640058002002c0028007002600244d289c7003a26dc4f589e7001e022c188883b0ca600444c2813d0ace320c0508091022e25544f2401180021b3c3318007134a014c4b180150252049c119817701be1cf4008851701b50056000849b000e269409d81410cca04544f281e3002212f4524400f8002001c4d289e713d626dc00289c7098e2b34048800f130a126c3d4802f04660054094872d027601ec4f240158002001c32e86630c261a5401588cb05d614ac5ff89e5022e0c7417a400f8002001c4d2800f027a014c0e2859912c62eb406f8229002900260058005161a015c00080130016001c4cf801712fe04f44e089bd13721c8400c808b098e2b3404888c5071a00241758631061a0c5408b8307063a26ea00cc00100161c840098007133e27044de89b9002e25fc188883b0012194c0488c830b0a101408b80e51375005e0008013001e001c0058005161a015c4dc89bd1382267c24d8721002e022c188883b0012198c04881e50e121994297881f027620d4415812702ee02b200bc0070936131c3d487ff012200241868315061226ec2068164802700040058013014e23ba009c0010026000400580a6802b0044265400b803e001c02c8019000a022c005801b002a005c0108025130100860008017002a001400c800700b2022c005801b0a760c4401089850c0204c2010c0150032022c18880170122001c02a80090189005e3c4801a802b001402c80170002001400c808b000e0164005801b002a00744f380e106de2614010844313c90086003853b03fe2bd405781730ab6046c38d857904360d8c34d40158122022c0038059000a002c29d80550042008c1b78015015217e44758147005e02bc22183fd038223e415284bd02762922011c059018a0dbc010401f8f22006e00c808b005200144e889f50036263c24d846f0fca02440178055071a25b4330807280372354000800513a2040c0188019011600a41758055018a005447f831114a218041fe802702610066002801913a200644fa80070052006c4c7805503b230d424d896d022a005416f8b5d10ba01ba00dc103003227d450184c70f3a0244014800700aa25b400a84e711fe019c405800880331e2401180190036261a00cc023005a006400380f70ade02441c6801f12fa22fc4c48315007d007e00780070576007c01288c2803f0bac00f402d800a02d2011c00500b2))) (q (ReplayFast.packedGroup 3 0x22c49e845112920ff438e89410a7607fc57a822900560d2417f88830d46177c38085730956161404840038002003c0058007000a00444a38935128624e449b81ff15ea02bc29d8173045207040018ad7092e16143ff81490aea15cc0458931078e156c00482f3005622541a48048800700144a380af038214ec005893905d607fc00780030b0a05242ba8931078e19b2001c00100160bac16586930d921a3c3098005128624f44a3800f012201542a4892d0af6000c0a3800d1292045c34580e512810046000800b000a003c028802913ce26dc4e380af0382004404883910d0e1a4c02686c912c6152c0a3802f0b86) (q (ReplayFast.packedGroup 2 0x1402b8001113d000e00080050e4a00240288001000e003c0018499005203344f340078002002400780030932001c002808b001600340158051069200a44d28af5015e1c7411481c113ca136c32f898511ea12e43cf400d80021094004400b8002253c004c003000a24dc00080051286003c24c8947019a) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21869 : (runProg 6 (evenMask 217) (s21869,get4 s21869 0) p21869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1.H4 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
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
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h9 h35 h50 h51 h67 h75
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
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
  have u52 := (R u51 (R u49 (R u35 Z2578 35) 49) 51)
  have u55 := (R u51 (R u49 (R u35 Z2587 35) 49) 51)
  have u59 := (R u51 (R u49 (R u35 Z2589 35) 49) 51)
  have u19 := (R u51 (R u49 (R u35 Z2591 35) 49) 51)
  have good : Claims4 f s21869 := ⟨⟨⟨⟨⟨⟨Z158,Z5464,Z158,Z158⟩,⟨(R u75 Z1405 75),(R (R (R Z7627 u19 19) u55 55) u83 83),(R u75 Z1405 75),(R u75 Z1405 75)⟩,Z2314,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u75 (R u67 Z555 67) 75),(R (R Z6406 u19 19) u83 83),(R u75 (R u67 Z555 67) 75),(R u75 (R u67 Z555 67) 75)⟩,(R u96 Z1560 96),(R u112 Z2480 112),Z3615⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6970 u19 19) u83 83),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1899,Z2786,Z3870⟩,⟨⟨(R (R Z1197 u71 71) u83 83),(R (R Z7491 u19 19) u83 83),(R (R Z1197 u71 71) u83 83),(R (R Z1197 u71 71) u83 83)⟩,Z2121,(R (R Z3077 u52 52) u59 59),Z5072⟩⟩,⟨⟨⟨Z293,Z5733,Z293,Z293⟩,⟨(R u96 Z1456 96),(R (R Z7676 u52 52) u59 59),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2341,Z3380⟩,⟨⟨Z622,Z6506,Z622,Z622⟩,(R u96 Z1608 96),(R u113 Z2555 113),Z3665⟩,⟨⟨(R (R Z1036 u68 68) u83 83),(R (R (R (R Z7103 u19 19) u55 55) u71 71) u83 83),(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,Z1955,Z2870,Z4756⟩,⟨⟨(R u96 Z1244 96),(R (R Z7568 u19 19) u83 83),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2167,(R (R Z3131 u53 53) u57 57),Z5160⟩⟩,⟨⟨⟨Z377,Z6054,Z377,Z377⟩,Z1501,(R u112 Z2385 112),Z3456⟩,⟨⟨Z676,(R Z6794 u68 68),Z676,Z676⟩,(R u96 Z1656 96),(R u113 Z2713 113),Z3759⟩,⟨⟨Z1105,(R (R Z7222 u19 19) u83 83),Z1105,Z1105⟩,Z1974,(R u113 Z2939 113),Z4801⟩,⟨⟨Z1307,(R (R (R Z7586 u19 19) u59 59) u83 83),Z1307,Z1307⟩,Z2189,Z3158,Z5248⟩⟩,⟨⟨⟨(R u9 Z466 9),(R (R Z6184 u19 19) u83 83),(R u9 Z466 9),(R u9 Z466 9)⟩,Z1517,(R u112 Z2432 112),Z3522⟩,⟨⟨Z724,(R (R Z6837 u59 59) u68 68),Z724,Z724⟩,(R u51 (R u35 Z1782 35) 51),Z2764,Z3832⟩,⟨⟨Z1137,(R (R Z7415 u19 19) u83 83),Z1137,Z1137⟩,(R u112 Z2058 112),Z2995,Z4877⟩,⟨⟨Z1349,(R (R Z7611 u19 19) u83 83),Z1349,Z1349⟩,(R u112 Z2269 112),(R Z3234 u59 59),Z5287⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5523,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u32 Z1425 32),(R (R Z7631 u19 19) u83 83),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2327,Z3328⟩,⟨⟨(R u75 (R Z561 u73 73) 75),(R (R Z6422 u19 19) u83 83),(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,(R u32 Z1578 32),(R u112 Z2485 112),Z3619⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z7040 u19 19) u71 71) u83 83),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R (R Z1922 u69 69) u97 97),Z2823,Z3875⟩,⟨⟨(R u32 Z1209 32),(R (R Z7496 u19 19) u83 83),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R (R Z2135 u73 73) u97 97),Z3088,Z5103⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5746,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1466,(R (R Z7683 u55 55) u59 59),Z1466,Z1466⟩,Z2345,Z3394⟩,⟨⟨(R u9 Z630 9),(R Z6546 u52 52),(R u9 Z630 9),(R u9 Z630 9)⟩,(R u96 Z1644 96),Z2574,Z3675⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R Z7152 u52 52) u71 71),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,Z1959,Z2890,Z4761⟩,⟨⟨(R u9 Z1257 9),(R (R Z7573 u19 19) u83 83),(R u9 Z1257 9),(R u9 Z1257 9)⟩,Z2171,Z3139,Z5184⟩⟩,⟨⟨⟨(R Z403 u71 71),(R Z6078 u52 52),(R Z403 u71 71),(R Z403 u71 71)⟩,Z1505,(R u112 Z2389 112),Z3465⟩,⟨⟨Z694,(R (R (R Z6810 u19 19) u68 68) u83 83),Z694,Z694⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R u113 Z2720 113),Z3764⟩,⟨⟨Z1121,(R (R Z7226 u19 19) u83 83),Z1121,Z1121⟩,(R u35 Z1990 35),(R (R Z2970 u50 50) u57 57),Z4807⟩,⟨⟨Z1325,(R (R (R Z7591 u19 19) u52 52) u83 83),Z1325,Z1325⟩,Z2227,Z3176,Z5258⟩⟩,⟨⟨⟨Z498,(R (R Z6297 u19 19) u83 83),Z498,Z498⟩,(R u32 Z1531 32),(R u112 Z2436 112),Z3531⟩,⟨⟨(R Z747 u11 11),(R (R Z6933 u19 19) u83 83),(R Z747 u11 11),(R Z747 u11 11)⟩,(R u35 Z1820 35),Z2772,Z3848⟩,⟨⟨Z1141,(R (R (R Z7419 u19 19) u55 55) u83 83),Z1141,Z1141⟩,(R u112 Z2067 112),Z3031,Z4926⟩,⟨⟨Z1355,(R (R Z7615 u19 19) u83 83),Z1355,Z1355⟩,(R u112 Z2279 112),Z3250,Z5303⟩⟩⟩,⟨⟨⟨⟨Z261,Z5654,Z261,Z261⟩,⟨Z1437,(R Z7641 u59 59),Z1437,Z1437⟩,Z2332,Z3339⟩,⟨⟨(R Z590 u11 11),(R (R (R Z6436 u19 19) u55 55) u83 83),(R Z590 u11 11),(R Z590 u11 11)⟩,(R u96 Z1600 96),(R u113 Z2515 113),Z3635⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z7083 u71 71),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,Z1931,(R Z2836 u115 115),Z3879⟩,⟨⟨(R u32 Z1221 32),(R (R Z7500 u19 19) u83 83),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2146,Z3105,Z5138⟩⟩,⟨⟨⟨Z310,Z5951,Z310,Z310⟩,⟨Z1483,(R (R Z7806 u52 52) u59 59),Z1483,Z1483⟩,(R u48 Z2360 48),Z3433⟩,⟨⟨Z654,(R Z6702 u59 59),Z654,Z654⟩,(R u96 Z1648 96),Z2674,Z3704⟩,⟨⟨Z1083,(R (R Z7202 u19 19) u83 83),Z1083,Z1083⟩,Z1966,(R u113 Z2924 113),Z4773⟩,⟨⟨Z1284,(R (R Z7577 u19 19) u83 83),Z1284,Z1284⟩,Z2180,Z3150,Z5203⟩⟩,⟨⟨⟨(R u9 (R u1 Z415 1) 9),(R Z6110 u71 71),(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,Z1509,(R u48 Z2407 48),Z3493⟩,⟨⟨Z703,(R (R (R (R Z6814 u19 19) u55 55) u68 68) u83 83),Z703,Z703⟩,Z1755,Z2731,Z3817⟩,⟨⟨Z1126,(R Z7278 u52 52),Z1126,Z1126⟩,(R (R Z2025 u71 71) u99 99),Z2984,Z4839⟩,⟨⟨Z1337,(R (R (R Z7595 u19 19) u59 59) u83 83),Z1337,Z1337⟩,(R Z2236 u99 99),Z3192,Z5265⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),Z6310,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,(R u96 Z1546 96),(R u48 Z2471 48),Z3572⟩,⟨⟨Z777,(R (R Z6961 u19 19) u83 83),Z777,Z777⟩,Z1858,Z2776,Z3860⟩,⟨⟨Z1145,(R Z7428 u52 52),Z1145,Z1145⟩,(R u112 Z2074 112),(R Z3046 u115 115),Z4993⟩,⟨⟨(R (R Z1383 u11 11) u59 59),(R (R (R (R Z7619 u19 19) u52 52) u55 55) u83 83),(R (R Z1383 u11 11) u59 59),(R (R Z1383 u11 11) u59 59)⟩,(R u112 Z2286 112),Z3261,Z5328⟩⟩⟩,⟨⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5686,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1446 96),(R Z7665 u59 59),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2337,Z3373⟩,⟨⟨(R Z617 u68 68),Z6474,(R Z617 u68 68),(R Z617 u68 68)⟩,(R u96 Z1604 96),(R u113 Z2551 113),Z3644⟩,⟨⟨(R (R Z1012 u19 19) u52 52),(R (R (R Z7099 u19 19) u71 71) u83 83),(R (R Z1012 u19 19) u52 52),(R (R Z1012 u19 19) u52 52)⟩,Z1950,(R Z2864 u55 55),Z3886⟩,⟨⟨(R u96 Z1236 96),Z7511,(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2159,Z3121,Z5145⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R Z5986 u68 68),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1489,(R (R Z7844 u55 55) u59 59),Z1489,Z1489⟩,(R u112 Z2375 112),Z3451⟩,⟨⟨(R Z667 u73 73),(R (R (R Z6751 u19 19) u68 68) u83 83),(R Z667 u73 73),(R Z667 u73 73)⟩,(R u96 Z1652 96),(R Z2678 u115 115),Z3715⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R (R Z7217 u19 19) u83 83),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,Z1970,(R u113 Z2933 113),Z4778⟩,⟨⟨(R Z1302 u81 81),(R (R (R Z7582 u19 19) u52 52) u83 83),(R Z1302 u81 81),(R Z1302 u81 81)⟩,Z2185,Z3154,Z5217⟩⟩,⟨⟨⟨Z459,(R Z6142 u71 71),Z459,Z459⟩,Z1513,(R u112 Z2428 112),Z3515⟩,⟨⟨Z719,(R Z6826 u68 68),Z719,Z719⟩,(R (R Z1762 u66 66) u97 97),(R (R Z2755 u50 50) u53 53),Z3828⟩,⟨⟨Z1130,(R (R Z7398 u19 19) u83 83),Z1130,Z1130⟩,(R u48 Z2039 48),Z2990,Z4860⟩,⟨⟨Z1341,(R (R Z7607 u19 19) u83 83),Z1341,Z1341⟩,(R u48 Z2255 48),Z3207,Z5272⟩⟩,⟨⟨⟨(R u75 Z544 75),(R (R Z6350 u19 19) u83 83),(R u75 Z544 75),(R u75 Z544 75)⟩,(R u96 Z1556 96),(R u112 Z2475 112),Z3589⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6966 u19 19) u83 83),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1871,Z2782,Z3864⟩,⟨⟨(R (R Z1173 u19 19) u55 55),(R Z7468 u52 52),(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,(R u9 Z2096 9),(R Z3051 u115 115),Z5062⟩,⟨⟨(R u75 Z1396 75),(R (R (R Z7623 u19 19) u55 55) u83 83),(R u75 Z1396 75),(R u75 Z1396 75)⟩,Z2305,(R u48 (R u32 Z3283 32) 48),Z5425⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5474,Z159,Z159⟩,⟨(R Z1408 u83 83),(R (R (R (R Z7628 u19 19) u55 55) u59 59) u83 83),(R Z1408 u83 83),(R Z1408 u83 83)⟩,Z2315,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u75 (R u67 Z556 67) 75),(R (R Z6408 u19 19) u83 83),(R u75 (R u67 Z556 67) 75),(R u75 (R u67 Z556 67) 75)⟩,(R u32 Z1573 32),(R u112 Z2481 112),Z3616⟩,⟨⟨Z883,Z6994,Z883,Z883⟩,Z1905,Z2815,Z3871⟩,⟨⟨(R (R Z1199 u71 71) u83 83),(R (R Z7493 u19 19) u83 83),(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,(R (R Z2131 u73 73) u97 97),(R Z3078 u52 52),Z5092⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5743,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1457 96),Z7679,(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2342,Z3382⟩,⟨⟨(R u9 Z624 9),Z6514,(R u9 Z624 9),(R u9 Z624 9)⟩,(R u32 Z1628 32),(R u113 Z2556 113),Z3666⟩,⟨⟨(R (R Z1040 u68 68) u83 83),(R (R (R Z7104 u19 19) u71 71) u83 83),(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,Z1956,Z2872,Z4757⟩,⟨⟨(R u96 Z1245 96),(R (R Z7570 u19 19) u83 83),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2168,Z3132,Z5167⟩⟩,⟨⟨⟨Z378,Z6058,Z378,Z378⟩,Z1502,(R u112 Z2386 112),Z3458⟩,⟨⟨Z677,(R (R (R Z6806 u19 19) u68 68) u83 83),Z677,Z677⟩,(R u96 Z1658 96),(R u113 Z2714 113),Z3760⟩,⟨⟨Z1111,(R (R (R Z7223 u19 19) u55 55) u83 83),Z1111,Z1111⟩,Z1975,Z2946,Z4803⟩,⟨⟨Z1315,(R (R Z7587 u19 19) u83 83),Z1315,Z1315⟩,Z2218,Z3163,Z5249⟩⟩,⟨⟨⟨(R u9 Z469 9),Z6190,(R u9 Z469 9),(R u9 Z469 9)⟩,Z1518,(R u112 Z2433 112),Z3524⟩,⟨⟨Z738,(R (R (R Z6872 u52 52) u59 59) u68 68),Z738,Z738⟩,(R u35 (R (R Z1787 u3 3) u33 33) 35),Z2768,Z3842⟩,⟨⟨Z1138,(R (R Z7416 u19 19) u83 83),Z1138,Z1138⟩,(R u112 Z2061 112),Z2996,Z4910⟩,⟨⟨Z1350,(R (R (R Z7612 u19 19) u52 52) u83 83),Z1350,Z1350⟩,(R u112 Z2273 112),(R Z3235 u55 55),Z5290⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5537,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1430 32),(R (R (R Z7632 u19 19) u59 59) u83 83),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2328,Z3333⟩,⟨⟨Z565,(R (R Z6424 u19 19) u83 83),Z565,Z565⟩,(R u32 Z1580 32),(R u112 Z2487 112),Z3620⟩,⟨⟨Z920,(R (R Z7047 u52 52) u71 71),Z920,Z920⟩,(R (R Z1923 u69 69) u97 97),Z2833,Z3876⟩,⟨⟨(R u32 Z1210 32),(R (R (R Z7497 u19 19) u55 55) u83 83),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2136,Z3101,Z5106⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5757,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1476,(R Z7685 u59 59),Z1476,Z1476⟩,Z2346,Z3395⟩,⟨⟨(R u9 Z631 9),(R Z6646 u59 59),(R u9 Z631 9),(R u9 Z631 9)⟩,(R u96 Z1645 96),Z2671,Z3677⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z7161 u52 52) u59 59) u71 71),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,Z1960,Z2891,Z4762⟩,⟨⟨(R u9 Z1260 9),(R (R (R Z7574 u19 19) u55 55) u83 83),(R u9 Z1260 9),(R u9 Z1260 9)⟩,Z2172,Z3141,Z5185⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),(R Z6086 u55 55),(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,Z1506,(R u112 Z2390 112),Z3488⟩,⟨⟨Z695,(R (R (R Z6811 u19 19) u68 68) u83 83),Z695,Z695⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R u113 Z2724 113),Z3810⟩,⟨⟨Z1122,Z7230,Z1122,Z1122⟩,Z1992,(R (R Z2971 u50 50) u57 57),Z4816⟩,⟨⟨Z1327,(R (R Z7592 u19 19) u83 83),Z1327,Z1327⟩,(R u75 Z2228 75),Z3181,Z5260⟩⟩,⟨⟨⟨Z501,(R (R Z6298 u19 19) u83 83),Z501,Z501⟩,(R u32 Z1532 32),(R u112 Z2437 112),Z3536⟩,⟨⟨(R u75 Z762 75),(R (R Z6946 u19 19) u83 83),(R u75 Z762 75),(R u75 Z762 75)⟩,(R u35 Z1822 35),Z2773,Z3849⟩,⟨⟨Z1142,(R (R Z7420 u19 19) u83 83),Z1142,Z1142⟩,(R u112 Z2070 112),Z3032,Z4932⟩,⟨⟨Z1356,(R (R (R Z7616 u19 19) u59 59) u83 83),Z1356,Z1356⟩,(R u112 Z2280 112),Z3255,Z5304⟩⟩⟩,⟨⟨⟨⟨Z262,Z5658,Z262,Z262⟩,⟨(R u96 Z1440 96),(R Z7661 u52 52),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2333,Z3352⟩,⟨⟨Z591,(R (R (R Z6442 u19 19) u59 59) u83 83),Z591,Z591⟩,(R u96 Z1601 96),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z3637⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R (R (R Z7095 u19 19) u71 71) u83 83),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,Z1934,(R Z2838 u115 115),Z3880⟩,⟨⟨(R u96 Z1229 96),Z7504,(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2150,Z3108,Z5140⟩⟩,⟨⟨⟨Z320,(R Z5954 u68 68),Z320,Z320⟩,⟨Z1484,(R Z7818 u52 52),Z1484,Z1484⟩,(R u48 Z2361 48),Z3434⟩,⟨⟨Z660,(R Z6710 u59 59),Z660,Z660⟩,(R u96 Z1649 96),(R Z2675 u115 115),Z3710⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R Z7209 u52 52),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,Z1967,(R u113 Z2927 113),Z4774⟩,⟨⟨Z1287,(R (R Z7578 u19 19) u83 83),Z1287,Z1287⟩,Z2182,Z3151,Z5210⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),(R (R (R Z6118 u19 19) u71 71) u83 83),(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,Z1510,(R u48 Z2408 48),Z3495⟩,⟨⟨Z706,(R (R (R Z6815 u19 19) u68 68) u83 83),Z706,Z706⟩,(R Z1759 u97 97),Z2734,Z3823⟩,⟨⟨Z1127,(R Z7280 u52 52),Z1127,Z1127⟩,(R Z2027 u71 71),Z2985,Z4840⟩,⟨⟨Z1338,(R (R Z7596 u19 19) u83 83),Z1338,Z1338⟩,(R u48 Z2248 48),Z3193,Z5266⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),Z6318,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u96 Z1547 96),(R u112 Z2472 112),Z3575⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6963 u19 19) u83 83),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R (R Z1866 u68 68) u99 99),Z2779,Z3861⟩,⟨⟨Z1146,(R Z7430 u55 55),Z1146,Z1146⟩,(R u112 Z2076 112),(R Z3047 u115 115),Z5007⟩,⟨⟨(R (R (R Z1386 u11 11) u19 19) u59 59),(R (R (R Z7620 u19 19) u52 52) u83 83),(R (R (R Z1386 u11 11) u19 19) u59 59),(R (R (R Z1386 u11 11) u19 19) u59 59)⟩,(R u112 Z2287 112),Z3262,Z5368⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5712,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1450 96),(R Z7673 u52 52),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2338,Z3375⟩,⟨⟨Z618,Z6490,Z618,Z618⟩,(R u96 Z1605 96),(R u113 Z2552 113),Z3647⟩,⟨⟨(R Z1015 u52 52),(R (R (R Z7100 u19 19) u71 71) u83 83),(R Z1015 u52 52),(R Z1015 u52 52)⟩,Z1951,(R (R Z2865 u52 52) u55 55),Z4739⟩,⟨⟨(R u96 Z1238 96),(R Z7546 u52 52),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2164,(R (R Z3126 u53 53) u57 57),Z5146⟩⟩,⟨⟨⟨Z353,(R (R Z6006 u52 52) u68 68),Z353,Z353⟩,Z1497,(R u112 Z2376 112),Z3452⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R (R Z6780 u19 19) u68 68) u83 83),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,(R u96 Z1653 96),(R Z2679 u115 115),Z3733⟩,⟨⟨Z1095,(R (R Z7219 u19 19) u83 83),Z1095,Z1095⟩,Z1971,(R u113 Z2934 113),Z4779⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R (R Z7583 u19 19) u83 83),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,Z2186,Z3155,Z5225⟩⟩,⟨⟨⟨(R u9 Z460 9),(R Z6150 u71 71),(R u9 Z460 9),(R u9 Z460 9)⟩,Z1514,(R u112 Z2429 112),Z3517⟩,⟨⟨Z720,(R (R Z6827 u59 59) u68 68),Z720,Z720⟩,(R (R Z1763 u66 66) u97 97),(R (R Z2756 u50 50) u53 53),Z3829⟩,⟨⟨Z1131,(R (R Z7411 u19 19) u83 83),Z1131,Z1131⟩,(R u48 Z2045 48),Z2991,Z4868⟩,⟨⟨Z1342,(R (R (R Z7608 u19 19) u55 55) u83 83),Z1342,Z1342⟩,(R u48 Z2259 48),Z3208,Z5277⟩⟩,⟨⟨⟨(R u75 (R u67 Z546 67) 75),Z6358,(R u75 (R u67 Z546 67) 75),(R u75 (R u67 Z546 67) 75)⟩,(R u96 Z1557 96),(R u112 Z2476 112),Z3594⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R (R Z6967 u19 19) u55 55) u83 83),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z2783,Z3866⟩,⟨⟨Z1178,(R (R Z7477 u52 52) u59 59),Z1178,Z1178⟩,(R (R Z2104 u33 33) u57 57),Z3052,Z5065⟩,⟨⟨(R u75 Z1398 75),(R (R Z7624 u19 19) u83 83),(R u75 Z1398 75),(R u75 Z1398 75)⟩,Z2311,(R u48 (R u32 Z3284 32) 48),Z5445⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5478,Z160,Z160⟩,⟨(R u32 Z1419 32),(R (R (R Z7629 u19 19) u55 55) u83 83),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2318,Z3318⟩,⟨⟨(R u75 Z557 75),(R (R Z6410 u19 19) u83 83),(R u75 Z557 75),(R u75 Z557 75)⟩,(R u32 Z1574 32),(R u112 Z2483 112),Z3617⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7016 u52 52),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z1911,Z2821,Z3873⟩,⟨⟨(R (R Z1200 u71 71) u83 83),(R (R Z7494 u19 19) u83 83),(R (R Z1200 u71 71) u83 83),(R (R Z1200 u71 71) u83 83)⟩,(R (R Z2133 u73 73) u97 97),Z3080,Z5093⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5744,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1458 96),Z7681,(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2343,Z3384⟩,⟨⟨(R u9 Z625 9),(R Z6526 u59 59),(R u9 Z625 9),(R u9 Z625 9)⟩,(R u32 Z1642 32),(R u113 Z2557 113),Z3668⟩,⟨⟨Z1042,(R (R (R (R Z7105 u19 19) u59 59) u71 71) u83 83),Z1042,Z1042⟩,Z1957,Z2873,Z4758⟩,⟨⟨(R u96 Z1247 96),(R (R Z7571 u19 19) u83 83),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2169,Z3133,Z5178⟩⟩,⟨⟨⟨Z379,Z6062,Z379,Z379⟩,Z1503,(R u112 Z2387 112),Z3460⟩,⟨⟨Z678,(R (R (R Z6807 u19 19) u68 68) u83 83),Z678,Z678⟩,Z1712,(R u113 Z2718 113),Z3762⟩,⟨⟨Z1114,(R (R Z7224 u19 19) u83 83),Z1114,Z1114⟩,Z1976,Z2965,Z4805⟩,⟨⟨Z1316,(R (R Z7589 u19 19) u83 83),Z1316,Z1316⟩,(R u75 Z2219 75),Z3164,Z5253⟩⟩,⟨⟨⟨Z471,Z6202,Z471,Z471⟩,(R u32 Z1522 32),(R u112 Z2434 112),Z3525⟩,⟨⟨Z739,(R (R (R Z6888 u19 19) u71 71) u83 83),Z739,Z739⟩,Z1818,Z2770,Z3845⟩,⟨⟨Z1139,(R (R (R Z7417 u19 19) u52 52) u83 83),Z1139,Z1139⟩,(R u112 Z2064 112),Z2997,Z4916⟩,⟨⟨Z1353,(R (R Z7613 u19 19) u83 83),Z1353,Z1353⟩,(R u112 Z2274 112),(R (R Z3236 u55 55) u59 59),Z5293⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5543,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1431 32),Z7635,(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2330,Z3335⟩,⟨⟨(R Z586 u11 11),(R (R (R Z6426 u19 19) u52 52) u83 83),(R Z586 u11 11),(R Z586 u11 11)⟩,(R u32 Z1582 32),(R u113 Z2507 113),Z3632⟩,⟨⟨Z927,(R (R (R Z7069 u19 19) u71 71) u83 83),Z927,Z927⟩,Z1924,(R Z2834 u115 115),Z3877⟩,⟨⟨(R u32 Z1215 32),(R (R Z7498 u19 19) u83 83),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2144,Z3103,Z5107⟩⟩,⟨⟨⟨Z308,Z5759,Z308,Z308⟩,⟨Z1480,(R (R Z7757 u52 52) u59 59),Z1480,Z1480⟩,Z2347,Z3397⟩,⟨⟨Z634,Z6678,Z634,Z634⟩,(R u96 Z1646 96),Z2672,Z3697⟩,⟨⟨Z1070,(R (R Z7189 u19 19) u83 83),Z1070,Z1070⟩,Z1962,Z2892,Z4763⟩,⟨⟨(R (R Z1276 u17 17) u57 57),(R (R Z7575 u19 19) u83 83),(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,Z2177,Z3144,Z5186⟩⟩,⟨⟨⟨(R u9 (R u1 Z411 1) 9),Z6098,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,Z1507,Z2401,Z3489⟩,⟨⟨Z697,(R (R (R (R Z6812 u19 19) u52 52) u68 68) u83 83),Z697,Z697⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R u113 Z2725 113),Z3813⟩,⟨⟨Z1124,(R Z7251 u52 52),Z1124,Z1124⟩,Z2006,Z2976,Z4817⟩,⟨⟨Z1335,(R (R (R Z7593 u19 19) u55 55) u83 83),Z1335,Z1335⟩,(R u75 Z2231 75),Z3182,Z5263⟩⟩,⟨⟨⟨Z504,(R (R Z6299 u19 19) u83 83),Z504,Z504⟩,(R u32 Z1533 32),(R u48 Z2456 48),Z3559⟩,⟨⟨(R u75 Z763 75),(R (R Z6959 u19 19) u83 83),(R u75 Z763 75),(R u75 Z763 75)⟩,Z1833,Z2774,Z3854⟩,⟨⟨Z1143,(R (R (R Z7421 u19 19) u59 59) u83 83),Z1143,Z1143⟩,(R u112 Z2071 112),Z3035,Z4957⟩,⟨⟨Z1359,(R (R Z7617 u19 19) u83 83),Z1359,Z1359⟩,(R u112 Z2281 112),Z3256,Z5305⟩⟩⟩,⟨⟨⟨⟨Z263,Z5678,Z263,Z263⟩,⟨(R u96 Z1444 96),(R Z7663 u55 55),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2334,Z3357⟩,⟨⟨(R u75 Z594 75),(R (R (R Z6444 u19 19) u59 59) u83 83),(R u75 Z594 75),(R u75 Z594 75)⟩,(R u96 Z1602 96),(R u113 Z2549 113),Z3639⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R (R (R Z7096 u19 19) u71 71) u83 83),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,Z1943,(R Z2839 u115 115),Z3881⟩,⟨⟨(R u96 Z1232 96),(R Z7506 u52 52),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2153,Z3109,Z5143⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R Z5970 u68 68),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1485,(R Z7820 u52 52),Z1485,Z1485⟩,(R u48 Z2363 48),Z3437⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R (R Z6718 u19 19) u68 68) u83 83),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R u96 Z1650 96),(R Z2676 u115 115),Z3712⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R (R Z7215 u19 19) u83 83),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,Z1968,(R u113 Z2928 113),Z4775⟩,⟨⟨Z1293,(R (R Z7580 u19 19) u83 83),Z1293,Z1293⟩,Z2183,Z3152,Z5211⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),(R Z6126 u71 71),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,Z1511,(R u48 Z2410 48),Z3496⟩,⟨⟨Z714,(R (R (R (R Z6816 u19 19) u59 59) u68 68) u83 83),Z714,Z714⟩,(R (R Z1760 u66 66) u97 97),Z2749,Z3826⟩,⟨⟨Z1128,(R (R Z7281 u52 52) u59 59),Z1128,Z1128⟩,(R (R Z2028 u71 71) u99 99),Z2988,Z4846⟩,⟨⟨Z1339,(R (R Z7605 u19 19) u83 83),Z1339,Z1339⟩,(R u48 Z2249 48),Z3205,Z5267⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),Z6324,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R u96 Z1548 96),(R u112 Z2473 112),Z3585⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6964 u19 19) u83 83),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R (R Z1869 u68 68) u99 99),Z2780,Z3862⟩,⟨⟨Z1147,Z7431,Z1147,Z1147⟩,Z2083,(R Z3049 u115 115),Z5058⟩,⟨⟨(R u75 Z1389 75),(R (R (R (R Z7621 u19 19) u52 52) u59 59) u83 83),(R u75 Z1389 75),(R u75 Z1389 75)⟩,Z2292,(R u48 (R u32 Z3274 32) 48),Z5419⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5720,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1451 96),(R (R Z7674 u52 52) u55 55),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2339,Z3376⟩,⟨⟨(R u9 Z619 9),Z6494,(R u9 Z619 9),(R u9 Z619 9)⟩,(R u96 Z1606 96),(R u113 Z2553 113),Z3661⟩,⟨⟨Z1028,(R (R (R (R Z7101 u19 19) u52 52) u71 71) u83 83),Z1028,Z1028⟩,Z1953,(R Z2866 u52 52),Z4751⟩,⟨⟨(R u96 Z1241 96),(R (R Z7555 u52 52) u59 59),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2165,(R (R Z3127 u53 53) u57 57),Z5147⟩⟩,⟨⟨⟨Z354,(R Z6030 u71 71),Z354,Z354⟩,Z1498,(R u112 Z2377 112),Z3454⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z6782 u68 68),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,(R u96 Z1654 96),(R u113 Z2708 113),Z3756⟩,⟨⟨Z1101,(R (R Z7220 u19 19) u83 83),Z1101,Z1101⟩,Z1972,(R u113 Z2936 113),Z4787⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R (R (R Z7584 u19 19) u55 55) u83 83),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,Z2187,Z3156,Z5230⟩⟩,⟨⟨⟨(R u9 Z463 9),Z6174,(R u9 Z463 9),(R u9 Z463 9)⟩,Z1515,(R u112 Z2430 112),Z3519⟩,⟨⟨Z721,(R Z6831 u68 68),Z721,Z721⟩,(R u51 (R u35 Z1771 35) 51),(R (R Z2757 u50 50) u53 53),Z3830⟩,⟨⟨Z1133,(R (R Z7412 u19 19) u83 83),Z1133,Z1133⟩,(R u48 Z2048 48),Z2993,Z4869⟩,⟨⟨Z1343,(R (R Z7609 u19 19) u83 83),Z1343,Z1343⟩,(R u48 Z2260 48),Z3210,Z5280⟩⟩,⟨⟨⟨(R u75 (R u67 Z547 67) 75),(R (R Z6402 u19 19) u83 83),(R u75 (R u67 Z547 67) 75),(R u75 (R u67 Z547 67) 75)⟩,(R u96 Z1558 96),(R u112 Z2477 112),Z3613⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6968 u19 19) u83 83),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z2784,Z3868⟩,⟨⟨Z1189,(R (R Z7489 u19 19) u83 83),Z1189,Z1189⟩,Z2110,(R (R Z3073 u52 52) u59 59),Z5068⟩,⟨⟨Z1399,(R (R (R Z7625 u19 19) u59 59) u83 83),Z1399,Z1399⟩,Z2312,(R u112 (R u96 Z3300 96) 112),Z5455⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z5522,Z161,Z161⟩,⟨(R u32 Z1424 32),(R (R (R Z7630 u19 19) u59 59) u83 83),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2326,Z3322⟩,⟨⟨(R u75 (R u67 Z558 67) 75),(R (R Z6418 u19 19) u83 83),(R u75 (R u67 Z558 67) 75),(R u75 (R u67 Z558 67) 75)⟩,(R u32 Z1576 32),(R u112 Z2484 112),Z3618⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z7025 u52 52) u59 59),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R (R Z1920 u69 69) u97 97),Z2822,Z3874⟩,⟨⟨(R u32 Z1206 32),(R (R (R Z7495 u19 19) u52 52) u83 83),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R (R Z2134 u73 73) u97 97),Z3087,Z5095⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5745,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1463,(R Z7682 u55 55),Z1463,Z1463⟩,Z2344,Z3388⟩,⟨⟨Z628,Z6530,Z628,Z628⟩,(R u96 Z1643 96),(R u113 Z2558 113),Z3670⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z7106 u19 19) u71 71) u83 83),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,Z1958,Z2876,Z4760⟩,⟨⟨Z1254,(R (R (R Z7572 u19 19) u52 52) u83 83),Z1254,Z1254⟩,Z2170,Z3137,Z5183⟩⟩,⟨⟨⟨Z395,Z6064,Z395,Z395⟩,Z1504,(R u112 Z2388 112),Z3463⟩,⟨⟨Z679,(R (R (R Z6808 u19 19) u68 68) u83 83),Z679,Z679⟩,(R (R Z1733 u33 33) u50 50),(R u113 Z2719 113),Z3763⟩,⟨⟨Z1119,(R (R (R Z7225 u19 19) u59 59) u83 83),Z1119,Z1119⟩,Z1977,(R (R Z2967 u50 50) u57 57),Z4806⟩,⟨⟨Z1317,(R (R Z7590 u19 19) u83 83),Z1317,Z1317⟩,(R u75 Z2225 75),Z3166,Z5255⟩⟩,⟨⟨⟨Z472,(R Z6226 u59 59),Z472,Z472⟩,(R u32 Z1523 32),(R u112 Z2435 112),Z3528⟩,⟨⟨Z740,(R (R Z6904 u19 19) u83 83),Z740,Z740⟩,(R u35 Z1819 35),Z2771,Z3847⟩,⟨⟨Z1140,(R (R Z7418 u19 19) u83 83),Z1140,Z1140⟩,(R u112 Z2065 112),Z2998,Z4925⟩,⟨⟨Z1354,(R (R (R Z7614 u19 19) u55 55) u83 83),Z1354,Z1354⟩,(R u112 Z2275 112),Z3248,Z5298⟩⟩⟩,⟨⟨⟨⟨Z247,Z5603,Z247,Z247⟩,⟨(R u32 Z1432 32),(R Z7639 u55 55),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2331,Z3337⟩,⟨⟨(R Z588 u11 11),(R (R (R Z6434 u19 19) u55 55) u83 83),(R Z588 u11 11),(R Z588 u11 11)⟩,(R u96 Z1599 96),(R u113 Z2508 113),Z3633⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R (R Z7082 u19 19) u71 71) u83 83),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,Z1930,(R Z2835 u115 115),Z3878⟩,⟨⟨(R u32 Z1218 32),(R (R (R Z7499 u19 19) u59 59) u83 83),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2145,Z3104,Z5109⟩⟩,⟨⟨⟨Z309,Z5879,Z309,Z309⟩,⟨Z1482,(R (R Z7764 u55 55) u59 59),Z1482,Z1482⟩,(R u48 Z2352 48),Z3399⟩,⟨⟨(R u9 Z637 9),(R Z6682 u59 59),(R u9 Z637 9),(R u9 Z637 9)⟩,(R u96 Z1647 96),Z2673,Z3703⟩,⟨⟨Z1077,(R Z7196 u52 52),Z1077,Z1077⟩,Z1963,(R u113 Z2921 113),Z4769⟩,⟨⟨Z1281,(R (R (R Z7576 u19 19) u59 59) u83 83),Z1281,Z1281⟩,Z2178,Z3147,Z5196⟩⟩,⟨⟨⟨(R u9 (R u1 Z414 1) 9),(R Z6102 u71 71),(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,Z1508,(R u48 Z2403 48),Z3491⟩,⟨⟨Z702,(R (R (R Z6813 u19 19) u68 68) u83 83),Z702,Z702⟩,Z1749,(R u113 Z2726 113),Z3816⟩,⟨⟨Z1125,(R Z7266 u52 52),Z1125,Z1125⟩,Z2017,Z2978,Z4820⟩,⟨⟨Z1336,(R (R Z7594 u19 19) u83 83),Z1336,Z1336⟩,(R u75 Z2234 75),Z3189,Z5264⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),Z6306,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,(R u32 Z1535 32),(R u48 Z2457 48),Z3561⟩,⟨⟨(R Z774 u71 71),(R (R Z6960 u19 19) u83 83),(R Z774 u71 71),(R Z774 u71 71)⟩,Z1856,Z2775,Z3858⟩,⟨⟨Z1144,(R (R Z7422 u19 19) u83 83),Z1144,Z1144⟩,(R u112 Z2073 112),Z3044,Z4967⟩,⟨⟨Z1360,(R (R (R Z7618 u19 19) u52 52) u83 83),Z1360,Z1360⟩,(R u112 Z2285 112),Z3260,Z5306⟩⟩⟩,⟨⟨⟨⟨Z267,Z5679,Z267,Z267⟩,⟨(R u96 Z1445 96),Z7664,(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2336,Z3372⟩,⟨⟨(R u75 Z595 75),Z6450,(R u75 Z595 75),(R u75 Z595 75)⟩,(R u96 Z1603 96),(R u113 Z2550 113),Z3641⟩,⟨⟨Z989,(R (R (R Z7097 u19 19) u71 71) u83 83),Z989,Z989⟩,Z1948,Z2840,Z3885⟩,⟨⟨(R u96 Z1235 96),Z7509,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2156,Z3115,Z5144⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),(R (R (R Z5978 u19 19) u68 68) u83 83),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1486,(R (R Z7835 u52 52) u59 59),Z1486,Z1486⟩,(R u48 Z2364 48),Z3439⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R (R (R Z6735 u19 19) u68 68) u71 71) u83 83),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R u96 Z1651 96),(R Z2677 u115 115),Z3713⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R (R Z7216 u19 19) u83 83),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,Z1969,(R u113 Z2930 113),Z4776⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R (R Z7581 u19 19) u83 83),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,Z2184,Z3153,Z5213⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),(R Z6130 u71 71),(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,Z1512,(R u48 Z2411 48),Z3510⟩,⟨⟨Z715,(R (R (R Z6817 u19 19) u68 68) u83 83),Z715,Z715⟩,(R (R Z1761 u66 66) u97 97),Z2750,Z3827⟩,⟨⟨Z1129,Z7284,Z1129,Z1129⟩,(R u48 Z2035 48),Z2989,Z4854⟩,⟨⟨Z1340,(R (R (R Z7606 u19 19) u52 52) u83 83),Z1340,Z1340⟩,(R u48 Z2253 48),Z3206,Z5269⟩⟩,⟨⟨⟨(R u75 (R u67 Z543 67) 75),(R Z6342 u59 59),(R u75 (R u67 Z543 67) 75),(R u75 (R u67 Z543 67) 75)⟩,(R u96 Z1549 96),(R u112 Z2474 112),Z3586⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z6965 u19 19) u52 52) u83 83),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R Z1870 u68 68),Z2781,Z3863⟩,⟨⟨Z1148,(R Z7432 u59 59),Z1148,Z1148⟩,(R u9 Z2090 9),(R Z3050 u115 115),Z5061⟩,⟨⟨Z1390,(R (R (R Z7622 u19 19) u52 52) u83 83),Z1390,Z1390⟩,Z2295,(R u48 (R u32 Z3280 32) 48),Z5422⟩⟩⟩,⟨⟨⟨⟨Z289,Z5727,Z289,Z289⟩,⟨(R u96 Z1452 96),(R Z7675 u52 52),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2340,Z3378⟩,⟨⟨Z621,Z6502,Z621,Z621⟩,(R u96 Z1607 96),(R u113 Z2554 113),Z3663⟩,⟨⟨Z1030,(R (R (R Z7102 u19 19) u71 71) u83 83),Z1030,Z1030⟩,Z1954,Z2867,Z4754⟩,⟨⟨(R u96 Z1242 96),(R (R Z7567 u19 19) u83 83),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2166,(R (R Z3130 u53 53) u57 57),Z5158⟩⟩,⟨⟨⟨Z365,(R (R Z6050 u19 19) u83 83),Z365,Z365⟩,Z1500,(R u112 Z2378 112),Z3455⟩,⟨⟨Z671,(R (R (R Z6793 u19 19) u68 68) u83 83),Z671,Z671⟩,(R u96 Z1655 96),(R u113 Z2712 113),Z3758⟩,⟨⟨Z1102,(R (R (R Z7221 u19 19) u52 52) u83 83),Z1102,Z1102⟩,Z1973,(R u113 Z2937 113),Z4799⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R (R Z7585 u19 19) u83 83),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,Z2188,Z3157,Z5242⟩⟩,⟨⟨⟨(R u9 Z465 9),(R (R Z6182 u19 19) u83 83),(R u9 Z465 9),(R u9 Z465 9)⟩,Z1516,(R u112 Z2431 112),Z3521⟩,⟨⟨Z723,(R (R Z6835 u55 55) u68 68),Z723,Z723⟩,(R u51 (R u35 Z1773 35) 51),(R (R Z2759 u50 50) u53 53),Z3831⟩,⟨⟨Z1134,(R (R Z7413 u19 19) u83 83),Z1134,Z1134⟩,(R u48 Z2050 48),Z2994,Z4870⟩,⟨⟨Z1347,(R (R (R Z7610 u19 19) u59 59) u83 83),Z1347,Z1347⟩,(R u48 Z2261 48),Z3211,Z5283⟩⟩,⟨⟨⟨(R u75 Z548 75),(R (R Z6404 u19 19) u83 83),(R u75 Z548 75),(R u75 Z548 75)⟩,(R u96 Z1559 96),(R u112 Z2478 112),Z3614⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z6969 u19 19) u59 59) u83 83),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z2785,Z3869⟩,⟨⟨(R (R Z1195 u71 71) u83 83),(R (R Z7490 u19 19) u83 83),(R (R Z1195 u71 71) u83 83),(R (R Z1195 u71 71) u83 83)⟩,Z2115,(R Z3075 u59 59),Z5071⟩,⟨⟨(R u75 Z1402 75),(R (R Z7626 u19 19) u83 83),(R u75 Z1402 75),(R u75 Z1402 75)⟩,Z2313,(R u112 (R u96 Z3306 96) 112),Z5459⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21869 ok21869)
