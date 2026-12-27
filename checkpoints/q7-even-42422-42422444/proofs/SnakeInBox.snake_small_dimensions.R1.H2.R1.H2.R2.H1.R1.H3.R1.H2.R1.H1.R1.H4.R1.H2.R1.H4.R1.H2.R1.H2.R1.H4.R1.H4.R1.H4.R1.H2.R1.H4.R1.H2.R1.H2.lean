import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s30473 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 7895891089861657165840) (lf 882798990151155754) (lf 1106053)) (node (lf 32438747504683) (lf 9371900844932887904296) (lf 32438747504683) (lf 32438747504683)) (node (lf 42336231399437) (lf 945844442500841494) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554371571884) (lf 7231889366900686536718) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 112709673787525) (lf 7895909108658213191704) (lf 1062964968028782662) (lf 112709673787525)) (node (lf 7583703085) (lf 8043618184630142189620) (lf 7583703085) (lf 7583703085)) (node (lf 1728595) (lf 141298653642794) (lf 1728595) (lf 1728595)) (node (lf 114852675792889672658288700) (lf 93461307244564) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 46731190542357) (lf 8043555121041219354652) (lf 46731190542357) (lf 46731190542357)) (node (lf 67623924949035) (lf 9372081008709192351820) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626206978075) (lf 74770146295816) (lf 67626206978075) (lf 67626206978075)) (node (lf 3408159) (lf 137447141720084) (lf 3408159) (lf 3408159))) (node (node (lf 85837127663781805736280084) (lf 9371729702649489375262) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564849) (lf 1157554856002420748) (lf 1564849) (lf 1564849)) (node (lf 14967038111) (lf 738667309400621068) (lf 14967038111) (lf 14967038111)) (node (lf 3424597) (lf 1062939679260983332) (lf 3424597) (lf 3424597)))) (node (node (node (lf 22541666230281) (lf 7379409277394614468624) (lf 107756837699634) (lf 22541666230281)) (node (lf 33538124898317) (lf 9297996777246626889772) (lf 33538124898317) (lf 33538124898317)) (node (lf 130306155323589) (lf 1157536165243994138) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389599349) (lf 78073244991502) (lf 8389599349) (lf 8389599349))) (node (node (lf 43432789811215) (lf 8855220865286147522584) (lf 43432789811215) (lf 43432789811215)) (node (lf 29140480991253) (lf 9371873831031705026614) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632852) (lf 8657944626) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 115457138711704186634616894) (lf 1062942977795899412) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 118209782210711) (lf 9371765730346996776988) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124085) (lf 9372081014206750490710) (lf 4094124085) (lf 4094124085)) (node (lf 122610245066907) (lf 74771488620552) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244331) (lf 882787994900512790) (lf 3244331) (lf 3244331))) (node (node (lf 86441664369572614550765582) (lf 9371783745845017919518) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 5167980613) (lf 141296774037518) (lf 5167980613) (lf 5167980613)) (node (lf 1827033) (lf 1125976880844259340) (lf 1827033) (lf 1827033)) (node (lf 3244399) (lf 7748515306650433257508) (lf 3244399) (lf 3244399)))) (node (node (node (lf 110512261243017) (lf 8043564121643404345360) (lf 1062960569982206002) (lf 110512261243017)) (node (lf 130304007577741) (lf 9150404811357684154414) (lf 130304007577741) (lf 130304007577741)) (node (lf 61028197556239) (lf 90170758905892) (lf 61028197556239) (lf 61028197556239)) (node (lf 69827109511255) (lf 909809593067159572) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7600842263877932630150) (lf 9371873814539030609944) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34638307680295) (lf 9298077849736501100602) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426781003847) (lf 137449758998598) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105585) (lf 945863679390810132) (lf 2105585) (lf 2105585))) (node (node (lf 972878685320454280) (lf 7822347314543632957468) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12684992669) (lf 88519813152776) (lf 12684992669) (lf 12684992669)) (node (lf 6241820749) (lf 1062924286098456584) (lf 6241820749) (lf 6241820749)) (node (lf 3375425) (lf 8707809041183276679190) (lf 3375425) (lf 3375425))) (node (node (lf 1319069) (lf 9298140884738121613342) (lf 1319069) (lf 1319069)) (node (lf 179226167279687) (lf 141297310679060) (lf 179226167279687) (lf 179226167279687)) (node (lf 892965) (lf 1062927584632930318) (lf 892965) (lf 892965)) (node (lf 3424633) (lf 1125990074984349732) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13624500363) (lf 7822347307946563190800) (lf 134148338384946) (lf 13624500363)) (node (lf 61026049777679) (lf 8855364992568851546158) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965261) (lf 17247944742) (lf 7583965261) (lf 7583965261)) (node (lf 68727731871803) (lf 84669777526804) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 7674638256168252850316) (lf 8043492070646436053020) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639529) (lf 9371864833728054919240) (lf 8120639529) (lf 8120639529)) (node (lf 5973385289) (lf 141303619682414) (lf 5973385289) (lf 5973385289)) (node (lf 3244303) (lf 1098989367538040852) (lf 3244303) (lf 3244303))) (node (node (lf 102815008776331) (lf 6862945487022662680606) (lf 102815008776331) (lf 102815008776331)) (node (lf 17114325179) (lf 88520081440780) (lf 17114325179) (lf 17114325179)) (node (lf 1826911) (lf 76969169551372) (lf 1826911) (lf 1826911)) (node (lf 3457353) (lf 1062934181702942746) (lf 3457353) (lf 3457353))) (node (node (lf 30239724216359) (lf 9297978760649094119464) (lf 30239724216359) (lf 30239724216359)) (node (lf 181424653697099) (lf 141303082745876) (lf 181424653697099) (lf 181424653697099)) (node (lf 1941613) (lf 738668406764765198) (lf 1941613) (lf 1941613)) (node (lf 3539325) (lf 111055641034790) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 9463472261) (lf 6198808649475800924176) (lf 882798993372381226) (lf 9463472261)) (node (lf 163831125229611) (lf 9298239969427482083368) (lf 163831125229611) (lf 163831125229611)) (node (lf 100344237589254090412032012) (lf 1098966829831716886) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856700463) (lf 909805195020877838) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 95118293049477) (lf 6198817661073102192664) (lf 1126029657402867782) (lf 95118293049477)) (node (lf 11879702701) (lf 7600896327959819272246) (lf 11879702701) (lf 11879702701)) (node (lf 119861130461395) (lf 107760797122610) (lf 119861130461395) (lf 119861130461395)) (node (lf 139105067245789) (lf 111055640772628) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 2080579607) (lf 7822203199355556839452) (lf 2080579607) (lf 2080579607)) (node (lf 103916399583387) (lf 9298140911126400680014) (lf 103916399583387) (lf 103916399583387)) (node (lf 67626072694859) (lf 945830694041583624) (lf 67626072694859) (lf 67626072694859)) (node (lf 3162407) (lf 7231862349700968775702) (lf 3162407) (lf 3162407))) (node (node (lf 846764701413228684) (lf 7600878300367170224158) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1548465) (lf 1125988426924900364) (lf 1548465) (lf 1548465)) (node (lf 9371950412022486253726) (lf 76970511876108) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3473755) (lf 7231889378995314442276) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1188989886728896521) (lf 7379454313390888255504) (lf 107759522054194) (lf 1188989886728896521)) (node (lf 90673421238059478307602444) (lf 9371864818334892130348) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886822541) (lf 1098966830100152346) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121131061) (lf 8707809036785230168078) (lf 8121131061) (lf 8121131061))) (node (node (lf 1216014783430770703) (lf 7600878297068635340824) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 93091568025198314593337364) (lf 8043744286519220420662) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330785989) (lf 17247944754) (lf 121510330785989) (lf 121510330785989)) (node (lf 140754603163870) (lf 1125993373518610452) (lf 140754603163870) (lf 140754603163870))) (node (node (lf 963870386017198214) (lf 8855274910680699322396) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4094074909) (lf 9372081028500401651824) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855819) (lf 7231889363602151653384) (lf 138003407855819) (lf 138003407855819)) (node (lf 3375405) (lf 1062931982679687190) (lf 3375405) (lf 3375405))) (node (node (lf 122608365592731) (lf 8855337962174994251806) (lf 122608365592731) (lf 122608365592731)) (node (lf 117111747322053) (lf 909815644944941070) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810649) (lf 8707809035685718540300) (lf 1810649) (lf 1810649)) (node (lf 3342703) (lf 945846087204782116) (lf 3342703) (lf 3342703)))) (node (node (node (lf 7379454317793297612932) (lf 7379517363785671557136) (lf 1126010965704917042) (lf 7379454317793297612932)) (node (lf 130304812884109) (lf 8043618181331607306286) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858300559) (lf 10804936742) (lf 114912858300559) (lf 114912858300559)) (node (lf 1684415537923154006) (lf 1098960780235292692) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1187857) (lf 9298239960631389061144) (lf 1187857) (lf 1187857)) (node (lf 65425170161703) (lf 9298086856935755857978) (lf 65425170161703) (lf 65425170161703)) (node (lf 65427317907479) (lf 141300801060938) (lf 65427317907479) (lf 65427317907479)) (node (lf 3416479) (lf 107760058925076) (lf 3416479) (lf 3416479))) (node (node (lf 50029859676187) (lf 8855392004271011168284) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341815) (lf 1157532865501102088) (lf 4228341815) (lf 4228341815)) (node (lf 6241755165) (lf 1062924286769856520) (lf 6241755165) (lf 6241755165)) (node (lf 3506497) (lf 7748371185964799000602) (lf 3506497) (lf 3506497))) (node (node (lf 3020234789) (lf 9372080983420424912926) (lf 3020234789) (lf 3020234789)) (node (lf 12101460473106039095304) (lf 141298250317844) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1603345246266621988) (lf 675618011981463566) (lf 1603345246266621988) (lf 1603345246266621988)) (node (lf 3539321) (lf 945849385739436070) (lf 3539321) (lf 3539321)))) (node (node (node (lf 42333143965709) (lf 7896161305839299887120) (lf 1098986069003124804) (lf 42333143965709)) (node (lf 855780697969082510) (lf 8855392014166615818286) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 7583965201) (lf 141298653085738) (lf 7583965201) (lf 7583965201)) (node (lf 1702429936633724986) (lf 90162503909396) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 221205) (lf 9371657643955939688476) (lf 221205) (lf 221205)) (node (lf 16711622839) (lf 9298113886230101524552) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 137449758998646) (lf 5973286937) (lf 5973286937)) (node (lf 3457297) (lf 115456103563284) (lf 3457297) (lf 3457297))) (node (node (lf 837756402579759242) (lf 7895963155152276619294) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 17114325167) (lf 738678858970333196) (lf 17114325167) (lf 17114325167)) (node (lf 6376054863) (lf 945832893064839180) (lf 6376054863) (lf 6376054863)) (node (lf 3195211) (lf 1125984577425653786) (lf 3195211) (lf 3195211))) (node (node (lf 161631833538599) (lf 7896107275837910876200) (lf 161631833538599) (lf 161631833538599)) (node (lf 113813212455051) (lf 738678859641421846) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727060930637) (lf 7453223274187839537166) (lf 68727060930637) (lf 68727060930637)) (node (lf 3441023) (lf 111058056986662) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 13221601413) (lf 7822122127965194256400) (lf 1098971775351963690) (lf 13221601413)) (node (lf 102266259734699) (lf 7527055302971760164908) (lf 102266259734699) (lf 102266259734699)) (node (lf 130306155323595) (lf 1157562553255018518) (lf 130306155323595) (lf 130306155323595)) (node (lf 1648386740299874350) (lf 1098956382189010958) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 6346382602072256233604) (lf 7600770210677578252312) (lf 9002956974950468698186) (lf 6346382602072256233604)) (node (lf 11879686313) (lf 9297996782744185028662) (lf 11879686313) (lf 11879686313)) (node (lf 14631485651) (lf 111055640870945) (lf 14631485651) (lf 14631485651)) (node (lf 139104664527037) (lf 134148203528212) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5838725143) (lf 6862999529118679597084) (lf 5838725143) (lf 5838725143)) (node (lf 138001528610971) (lf 9372062995410194464846) (lf 138001528610971) (lf 138001528610971)) (node (lf 104576584825608357357961242) (lf 74774709698568) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3309863) (lf 82466727837718) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 7379535385880762466334) (lf 1302559) (lf 1302559)) (node (lf 1515681) (lf 1157507577135939598) (lf 1515681) (lf 1515681)) (node (lf 761945) (lf 882782497342373900) (lf 761945) (lf 761945)) (node (lf 3408225) (lf 909817289648783396) (lf 3408225) (lf 3408225)))) (node (node (node (lf 84122371432581) (lf 8855193839290336739344) (lf 111055641034802) (lf 84122371432581)) (node (lf 103915460059301) (lf 9372026947921477763116) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898132620) (lf 90170758316068) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104933028021) (lf 78073245319182) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 113811198713999) (lf 8043618169236979400728) (lf 113811198713999) (lf 113811198713999)) (node (lf 103366442524836) (lf 9371927874227233570870) (lf 103366442524836) (lf 103366442524836)) (node (lf 134705007206597) (lf 1157554859760517188) (lf 134705007206597) (lf 134705007206597)) (node (lf 2105473) (lf 115454224252948) (lf 2105473) (lf 2105473))) (node (node (lf 31337759285257) (lf 7600959364060951412764) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107741) (lf 141303082745889) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675210) (lf 74771488718856) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195187) (lf 1125982378402398230) (lf 3195187) (lf 3195187))) (node (node (lf 8191210140627843104910) (lf 7896134291938117009438) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 116561924391109) (lf 88520216395790) (lf 116561924391109) (lf 116561924391109)) (node (lf 1777873) (lf 738668406630416398) (lf 1777873) (lf 1777873)) (node (lf 3457393) (lf 9224281854147646013476) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10403029131) (lf 9371783738148436525072) (lf 115456640434226) (lf 10403029131)) (node (lf 8707709976289488437388) (lf 9371783754641110941742) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114363102478478) (lf 17247551526) (lf 114363102478478) (lf 114363102478478)) (node (lf 13872528070710259286072) (lf 84664945688596) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 44531361882121) (lf 6346391615862070296604) (lf 44531361882121) (lf 44531361882121)) (node (lf 12752191671) (lf 8855419042361449857082) (lf 12752191671) (lf 12752191671)) (node (lf 122060287959250) (lf 1062964971585765458) (lf 122060287959250) (lf 122060287959250)) (node (lf 3547567) (lf 129749620408340) (lf 3547567) (lf 3547567))) (node (node (lf 6107160603) (lf 9150566931048665137180) (lf 6107160603) (lf 6107160603)) (node (lf 4228309023) (lf 1157554855733985288) (lf 4228309023) (lf 4228309023)) (node (lf 16980353243) (lf 639588117598289932) (lf 16980353243) (lf 16980353243)) (node (lf 3293509) (lf 882790193923670042) (lf 3293509) (lf 3293509))) (node (node (lf 99517413531813) (lf 7822203205952626606120) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270277) (lf 17247387668) (lf 14564270277) (lf 14564270277)) (node (lf 2040009) (lf 7453160223793056235534) (lf 2040009) (lf 2040009)) (node (lf 3309947) (lf 111055640870950) (lf 3309947) (lf 3309947)))) (node (node (node (lf 1207006484530167821) (lf 9298239956233342550032) (lf 9002956971651933814852) (lf 1207006484530167821)) (node (lf 104465417232526) (lf 9371909855430677545006) (lf 104465417232526) (lf 104465417232526)) (node (lf 14027448465) (lf 141298653249578) (lf 14027448465) (lf 14027448465)) (node (lf 139654890217658) (lf 90164651393044) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 417815) (lf 7600815248872875294748) (lf 417815) (lf 417815)) (node (lf 12416524441) (lf 9372081006510169096264) (lf 12416524441) (lf 12416524441)) (node (lf 16711885015) (lf 639585915219591176) (lf 16711885015) (lf 16711885015)) (node (lf 3424537) (lf 129749754937364) (lf 3424537) (lf 3424537))) (node (node (lf 981886983952621706) (lf 6420241643651337650206) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 499761) (lf 765700456734605324) (lf 499761) (lf 499761)) (node (lf 6375989279) (lf 76973732954124) (lf 6375989279) (lf 6375989279)) (node (lf 3342667) (lf 945840592062660634) (lf 3342667) (lf 3342667))) (node (node (lf 10920724719606218129416) (lf 7822347321140702724136) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 981897982156300426) (lf 1157518572789252118) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 68726792233005) (lf 738668412133474318) (lf 68726792233005) (lf 68726792233005)) (node (lf 5756068777307456864272) (lf 93463186391082) (lf 5756068777307456864272) (lf 5756068777307456864272))))) (node (node (node (node (lf 10134560903) (lf 9371648630159615164432) (lf 945849387618811946) (lf 10134560903)) (node (lf 1417261) (lf 9371765739143089799212) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 88521021210650) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577380161132188794928) (lf 882783599672721422) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 7527046286980775231620) (lf 7895963151853741735960) (lf 111058594152522) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 7896134305132256542774) (lf 3691421747) (lf 3691421747)) (node (lf 64327135158293) (lf 141301337702450) (lf 64327135158293) (lf 64327135158293)) (node (lf 2089087) (lf 882798990016725012) (lf 2089087) (lf 2089087))) (node (node (lf 118208171548823) (lf 7822239228152575868956) (lf 118208171548823) (lf 118208171548823)) (node (lf 1126004373065261210) (lf 9372081013107238862932) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003542139083) (lf 693629112761401352) (lf 138003542139083) (lf 138003542139083)) (node (lf 3457321) (lf 82471291240470) (lf 3457321) (lf 3457321))) (node (node (lf 52231030431771) (lf 8043618172535514284062) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105505) (lf 141296773939214) (lf 2105505) (lf 2105505)) (node (lf 1056849) (lf 1062926485121548300) (lf 1056849) (lf 1056849)) (node (lf 3514795) (lf 1098968476816916516) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110511187370117) (lf 7600833256674315042832) (lf 134148203790386) (lf 110511187370117)) (node (lf 130304812884139) (lf 6863008546213539004462) (lf 130304812884139) (lf 130304812884139)) (node (lf 44535523139655) (lf 90170758578212) (lf 44535523139655) (lf 44535523139655)) (node (lf 138555110105268) (lf 765694402843820052) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 113811198697607) (lf 9298059816646293913624) (lf 113811198697607) (lf 113811198697607)) (node (lf 134153036538020) (lf 9372062982216054931510) (lf 134153036538020) (lf 134153036538020)) (node (lf 1761367) (lf 10805428294) (lf 1761367) (lf 1761367)) (node (lf 1056881) (lf 7919255572) (lf 1056881) (lf 1056881))) (node (node (lf 101715094462601) (lf 8855337961075482624028) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091067) (lf 141296371138568) (lf 16980091067) (lf 16980091067)) (node (lf 6241869909) (lf 74774173073416) (lf 6241869909) (lf 6241869909)) (node (lf 3522871) (lf 9002893895968383074326) (lf 3522871) (lf 3522871))) (node (node (lf 270365) (lf 8043735266125826129950) (lf 270365) (lf 270365)) (node (lf 116561924366468) (lf 141296774594574) (lf 116561924366468) (lf 116561924366468)) (node (lf 1712289) (lf 882783596853755918) (lf 1712289) (lf 1712289)) (node (lf 3211639) (lf 945846089620799524) (lf 3211639) (lf 3211639)))) (node (node (node (lf 11476787339) (lf 8043681215233716191248) (lf 129750291808306) (lf 11476787339)) (node (lf 25841409253391) (lf 7600977388355065577518) (lf 25841409253391) (lf 25841409253391)) (node (lf 1712209) (lf 141303082745894) (lf 1712209) (lf 1712209)) (node (lf 1153058410180837560) (lf 84667093172244) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 82209907429036952849055752) (lf 7526983236581629083676) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639543) (lf 9372026955618059157562) (lf 8120639543) (lf 8120639543)) (node (lf 5973401685) (lf 1157559260491448428) (lf 5973401685) (lf 5973401685)) (node (lf 3178765) (lf 137447141326868) (lf 3178765) (lf 3178765))) (node (node (lf 120407194837147) (lf 9372026939125384740892) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341855) (lf 88519813808136) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 693631310173995020) (lf 14832803997) (lf 14832803997)) (node (lf 3260743) (lf 882790193923768346) (lf 3260743) (lf 3260743))) (node (node (lf 98967590600869) (lf 7379517376979811090472) (lf 98967590600869) (lf 98967590600869)) (node (lf 972891882211803272) (lf 17247551508) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16712081577) (lf 693632412638461966) (lf 16712081577) (lf 16712081577)) (node (lf 3416479) (lf 134148203626534) (lf 3416479) (lf 3416479)))) (node (node (node (lf 112710479093899) (lf 6715317487938654404632) (lf 1098986069003452484) (lf 112710479093899)) (node (lf 3288719401) (lf 9372026949020989390894) (lf 3288719401) (lf 3288719401)) (node (lf 16174948553) (lf 1157554858015686698) (lf 16174948553) (lf 16174948553)) (node (lf 2072701) (lf 90167335747604) (lf 2072701) (lf 2072701))) (node (node (lf 679987) (lf 9297915703657241051164) (lf 679987) (lf 679987)) (node (lf 67624059232283) (lf 9371900864724097204300) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564368537) (lf 693629111150739464) (lf 14564368537) (lf 14564368537)) (node (lf 3391773) (lf 7919747092) (lf 3391773) (lf 3391773))) (node (node (lf 51129237069845) (lf 7379481342685233922078) (lf 51129237069845) (lf 51129237069845)) (node (lf 1056817) (lf 1157532865769537548) (lf 1056817) (lf 1056817)) (node (lf 17114587355) (lf 7748326142271943819276) (lf 17114587355) (lf 17114587355)) (node (lf 3359055) (lf 882795691481808932) (lf 3359055) (lf 3359055))) (node (node (lf 12416524453) (lf 9371873823335123632168) (lf 12416524453) (lf 12416524453)) (node (lf 1679437) (lf 88520752939030) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 78070023503886) (lf 139104127393965) (lf 139104127393965)) (node (lf 6715299469142098378768) (lf 93465870745642) (lf 6715299469142098378768) (lf 6715299469142098378768)))))) (node (node (node (node (node (lf 1138821) (lf 8855121781696298680336) (lf 7748515309948968140842) (lf 1138821)) (node (lf 1342104577880981547) (lf 8855401018067335692328) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 59929625469003) (lf 1157540563022135318) (lf 59929625469003) (lf 59929625469003)) (node (lf 1135039063399170220) (lf 8707628892800135020558) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 95118293082253) (lf 8043483061248158040088) (lf 1098993765584617542) (lf 95118293082253)) (node (lf 3288670225) (lf 9371864822732938641460) (lf 3288670225) (lf 3288670225)) (node (lf 50033618231379) (lf 1157562554597195818) (lf 50033618231379) (lf 50033618231379)) (node (lf 114852675792889672121417788) (lf 3355754516) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 46732801155093) (lf 9297933718055750565916) (lf 46732801155093) (lf 46732801155093)) (node (lf 67623924949019) (lf 8855392031758801862734) (lf 67623924949019) (lf 67623924949019)) (node (lf 52232909905995) (lf 882780298318872584) (lf 52232909905995) (lf 52232909905995)) (node (lf 3490079) (lf 693636809342795798) (lf 3490079) (lf 3490079))) (node (node (lf 85837127663781805736280076) (lf 6862999530218191224862) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564833) (lf 88520082178060) (lf 1564833) (lf 1564833)) (node (lf 17114587343) (lf 7748371178268217606156) (lf 17114587343) (lf 17114587343)) (node (lf 3473749) (lf 1098968476816818212) (lf 3473749) (lf 3473749)))) (node (node (node (lf 40133852274697) (lf 8043492064049366286352) (lf 909834881834975282) (lf 40133852274697)) (node (lf 59926403964941) (lf 9371783753541599313964) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724033677) (lf 1157540563290570778) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727597867093) (lf 8707773007988211138574) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 43433863553039) (lf 9297942723055982067736) (lf 43433863553039) (lf 43433863553039)) (node (lf 64324987412501) (lf 8855392018564662329398) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400518164) (lf 17247879218) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 115457138711704186097745982) (lf 93465870680084) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 819742003801809030) (lf 7527109337371195686940) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 4094124077) (lf 9372026973210245202010) (lf 4094124077) (lf 4094124077)) (node (lf 138003676356811) (lf 74774172975112) (lf 138003676356811) (lf 138003676356811)) (node (lf 3260715) (lf 82468070113302) (lf 3260715) (lf 3260715))) (node (node (lf 87421577519247) (lf 7527172388865490616350) (lf 87421577519247) (lf 87421577519247)) (node (lf 5704851525) (lf 882794047180668942) (lf 5704851525) (lf 5704851525)) (node (lf 1827025) (lf 7748515293456293724172) (lf 1827025) (lf 1827025)) (node (lf 3260783) (lf 882795694300626980) (lf 3260783) (lf 3260783)))) (node (node (node (lf 6198790635083801870468) (lf 8855220860888101011472) (lf 111058056986674) (lf 6198790635083801870468)) (node (lf 103915460010125) (lf 9371765740242601426990) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028197523471) (lf 1157559255659610148) (lf 61028197523471) (lf 61028197523471)) (node (lf 69827109511223) (lf 945838390622994452) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7600842271574581174410) (lf 8855401009271242670104) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 30239992635415) (lf 9371864826031473524794) (lf 30239992635415) (lf 30239992635415)) (node (lf 47834326425623) (lf 141304022384710) (lf 47834326425623) (lf 47834326425623)) (node (lf 3219847) (lf 1062957271447273492) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 8855364982673246896156) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 765700456466169864) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 9224281838754483224584) (lf 8389369941) (lf 8389369941)) (node (lf 3408193) (lf 945838393039405078) (lf 3408193) (lf 3408193))) (node (node (lf 1319065) (lf 9371927861033094037534) (lf 1319065) (lf 1319065)) (node (lf 179226167328839) (lf 88521021014036) (lf 179226167328839) (lf 179226167328839)) (node (lf 958533) (lf 78072707710990) (lf 958533) (lf 958533)) (node (lf 3449251) (lf 93461844148262) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7453250302387237781643) (lf 9150512881256066826256) (lf 1126034055449444402) (lf 7453250302387237781643)) (node (lf 61027123585039) (lf 9150512897748741242926) (lf 61027123585039) (lf 61027123585039)) (node (lf 5436448785) (lf 137449758998566) (lf 5436448785) (lf 5436448785)) (node (lf 69827243499579) (lf 1098962979258581012) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 7674638256168252850312) (lf 8855148809891132719132) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639513) (lf 8855365006862502707272) (lf 8120639513) (lf 8120639513)) (node (lf 8120901717) (lf 17247944814) (lf 8120901717) (lf 8120901717)) (node (lf 3293455) (lf 111058593857556) (lf 3293455) (lf 3293455))) (node (node (lf 120407194820747) (lf 7379454321087469649950) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819292335) (lf 141296639574028) (lf 12819292335) (lf 12819292335)) (node (lf 6376087639) (lf 882782497342128140) (lf 6376087639) (lf 6376087639)) (node (lf 3490121) (lf 84669777723418) (lf 3490121) (lf 3490121))) (node (node (lf 1324087980348211239) (lf 9371765736944066543656) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 181425459003467) (lf 17247879188) (lf 181425459003467) (lf 181425459003467)) (node (lf 8389533805) (lf 738668407570071566) (lf 8389533805) (lf 8389533805)) (node (lf 3359103) (lf 129749620408358) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 11074084997) (lf 6862891436130552741904) (lf 9224254835848416624682) (lf 11074084997)) (node (lf 102816082665643) (lf 9372026945722454507560) (lf 102816082665643) (lf 102816082665643)) (node (lf 100344827939109294114947084) (lf 1157559254720086038) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438094895) (lf 945833992576712718) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 112710479093893) (lf 6420178589958019465240) (lf 134148204118086) (lf 112710479093893)) (node (lf 11879702697) (lf 7896044233139708969014) (lf 11879702697) (lf 11879702697)) (node (lf 119861130461395) (lf 141300398063666) (lf 119861130461395) (lf 119861130461395)) (node (lf 139105067180253) (lf 115454224154644) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 30238650343447) (lf 8855220867485170778140) (lf 30238650343447) (lf 30238650343447)) (node (lf 138001394393243) (lf 9371927887421373104206) (lf 138001394393243) (lf 138001394393243)) (node (lf 50033349713947) (lf 1062924286098046984) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211559) (lf 738672806958759958) (lf 3211559) (lf 3211559))) (node (node (lf 990895282853224602) (lf 7896026205547059920926) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1548449) (lf 1157562552583929868) (lf 1548449) (lf 1548449)) (node (lf 778333) (lf 1062926485121449996) (lf 778333) (lf 778333)) (node (lf 3539291) (lf 7748398213060121411620) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1188989886728962057) (lf 7600815242275805528080) (lf 1098986069003108402) (lf 1188989886728962057)) (node (lf 97318390292645) (lf 8855364991469339918380) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 1157559254988521498) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66528305913909) (lf 1062927584767868942) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 87420906365063) (lf 8855256894083166552088) (lf 87420906365063) (lf 87420906365063)) (node (lf 93091568025198314593222676) (lf 8855401025763917086774) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134705007206611) (lf 141304022384690) (lf 134705007206611) (lf 134705007206611)) (node (lf 140754603163838) (lf 107756703334420) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 963870386419851398) (lf 9150422815860589019164) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8389107765) (lf 9372081032898448162936) (lf 8389107765) (lf 8389107765)) (node (lf 120410684874907) (lf 9002776794681489833992) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391789) (lf 82470754467862) (lf 3391789) (lf 3391789))) (node (node (lf 122608365592719) (lf 9298059819944828796958) (lf 122608365592719) (lf 122608365592719)) (node (lf 112713432342661) (lf 1157536164438687758) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810641) (lf 1098955282677874700) (lf 1810641) (lf 1810641)) (node (lf 3375473) (lf 1098968476817080356) (lf 3375473) (lf 3375473)))) (node (node (node (lf 7379454317793767399558) (lf 9297978747454954586128) (lf 1062964968028782642) (lf 7379454317793767399558)) (node (lf 6936768500368374268044) (lf 8855274920576303972398) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122609439694991) (lf 17247387686) (lf 122609439694991) (lf 122609439694991)) (node (lf 1684415537923153974) (lf 82471291109396) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 9346855575561) (lf 9372026936926361485336) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633159703) (lf 9371873833230728282170) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 1157559258209747018) (lf 65426780905495) (lf 65426780905495)) (node (lf 3449251) (lf 1126007667169984532) (lf 3449251) (lf 3449251))) (node (node (lf 6107144219) (lf 9371900838335818137628) (lf 6107144219) (lf 6107144219)) (node (lf 4228341791) (lf 141296371548168) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 1125974681821495304) (lf 8389369885) (lf 8389369885)) (node (lf 3522881) (lf 738675008666370074) (lf 3522881) (lf 3522881))) (node (node (lf 3557105701) (lf 6715398561528040243240) (lf 3557105701) (lf 3557105701)) (node (lf 12101460473106039078920) (lf 93469293232148) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2040049) (lf 6272568603073497448462) (lf 2040049) (lf 2040049)) (node (lf 3187075) (lf 1062942977795899430) (lf 3187075) (lf 3187075)))) (node (node (node (lf 42334217707533) (lf 8855391997673941401616) (lf 8707773037675025088580) (lf 42334217707533)) (node (lf 104465417232554) (lf 9298113871936450363438) (lf 104465417232554) (lf 104465417232554)) (node (lf 14027448525) (lf 882798996258062378) (lf 14027448525) (lf 14027448525)) (node (lf 139105067032763) (lf 765702099425329172) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 417813) (lf 6715371533333206204444) (lf 417813) (lf 417813)) (node (lf 12416622761) (lf 8855401035659521736776) (lf 12416622761) (lf 12416622761)) (node (lf 8120901657) (lf 141304022384758) (lf 8120901657) (lf 8120901657)) (node (lf 3490065) (lf 1098993765584617492) (lf 3490065) (lf 3490065))) (node (node (lf 981871590655615114) (lf 8043537107742221467678) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 17114325151) (lf 1157515273583230988) (lf 17114325151) (lf 17114325151)) (node (lf 8523604055) (lf 1062926485121302540) (lf 8523604055) (lf 8523604055)) (node (lf 3244363) (lf 882790194058133530) (lf 3244363) (lf 3244363))) (node (node (lf 1384489) (lf 8855337967672552390696) (lf 1384489) (lf 1384489)) (node (lf 120410282221707) (lf 1157515274254319638) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727060930605) (lf 7748371179367729233934) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473791) (lf 115456103563302) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 13221798021) (lf 8043483056850111528976) (lf 8707773023381373927466) (lf 13221798021)) (node (lf 95669055742090) (lf 7600842279266732589100) (lf 95669055742090) (lf 95669055742090)) (node (lf 114912724082829) (lf 738678859909857306) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 78073244827662) (lf 1974385) (lf 1974385))) (node (node (lf 7526974222789667537028) (lf 8043492068447412797464) (lf 9003074068540780544074) (lf 7526974222789667537028)) (node (lf 11879686289) (lf 9371846809433940754486) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 111061479538738) (lf 1744981) (lf 1744981)) (node (lf 9445872513900345000124) (lf 7919157268) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5838921751) (lf 8043591149838238384156) (lf 5838921751) (lf 5838921751)) (node (lf 138001260044443) (lf 9372081009808703979598) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510733439179) (lf 1125974681820758024) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326247) (lf 882787994900414486) (lf 3326247) (lf 3326247))) (node (node (lf 17044242358287) (lf 7527109338470707314718) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105529) (lf 1157509776159227918) (lf 2105529) (lf 2105529)) (node (lf 761937) (lf 76970511974412) (lf 761937) (lf 761937)) (node (lf 3440993) (lf 945846087204618276) (lf 3440993) (lf 3440993)))) (node (node (node (lf 92918464454789) (lf 9297915697060171284496) (lf 115454224416818) (lf 92918464454789)) (node (lf 95119232770189) (lf 9372080991117006307372) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 765702107411333156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905641074869) (lf 693636807732150292) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 96217938911371) (lf 7822320290746845429784) (lf 96217938911371) (lf 96217938911371)) (node (lf 1098981675520925860) (lf 9150666024534118629430) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 990910679573217476) (lf 141300398407748) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1056895) (lf 129749620244500) (lf 1056895) (lf 1056895))) (node (node (lf 84628054252200188107210772) (lf 7822320292945868685340) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107381) (lf 725156514947497992) (lf 12685107381) (lf 12685107381)) (node (lf 8191345281055680184474) (lf 909801896485994504) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3277107) (lf 7453367393773962166294) (lf 3277107) (lf 3277107))) (node (node (lf 8191210140627843072142) (lf 8855364983772758523934) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 954875284611965060) (lf 141296774529038) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 2105561) (lf 78067875872782) (lf 2105561) (lf 2105561)) (node (lf 3482023) (lf 8707809048879858073636) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11476770955) (lf 7600959357463881646096) (lf 1126015363751493682) (lf 11476770955)) (node (lf 1433647) (lf 7600959373956556062766) (lf 1433647) (lf 1433647)) (node (lf 999913480378728590) (lf 111061479538726) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 13872528070710125068344) (lf 765696601867108372) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 82208726765350394861289480) (lf 6641539521041959993372) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 104465954168982) (lf 9150566947541339553850) (lf 104465954168982) (lf 104465954168982)) (node (lf 999917878962176150) (lf 141301337931858) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3383707) (lf 7382548500) (lf 3383707) (lf 3383707))) (node (node (lf 50031738740763) (lf 9298140883638609985564) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341879) (lf 88519813742600) (lf 8523341879) (lf 8523341879)) (node (lf 14832853149) (lf 7453124193896525578252) (lf 14832853149) (lf 14832853149)) (node (lf 3162439) (lf 765696602404110362) (lf 3162439) (lf 3162439))) (node (node (lf 95119098552453) (lf 9297942731852075089960) (lf 95119098552453) (lf 95119098552453)) (node (lf 119310502109321) (lf 107762944606228) (lf 119310502109321) (lf 119310502109321)) (node (lf 2039977) (lf 675618016813301774) (lf 2039977) (lf 2039977)) (node (lf 3342715) (lf 115454224252966) (lf 3342715) (lf 3342715)))) (node (node (node (lf 95117487743115) (lf 9372026932528314974224) (lf 1062957271581818948) (lf 95117487743115)) (node (lf 104465350082702) (lf 8855419035764380090414) (lf 104465350082702) (lf 104465350082702)) (node (lf 14027432137) (lf 909820594022334506) (lf 14027432137) (lf 14027432137)) (node (lf 1144052860663316666) (lf 909817289648668692) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 679959) (lf 7822176177757792567324) (lf 679959) (lf 679959)) (node (lf 16711622809) (lf 8855365009061525962828) (lf 16711622809) (lf 16711622809)) (node (lf 14564384921) (lf 639585916427550728) (lf 14564384921) (lf 14564384921)) (node (lf 3490073) (lf 1099008059235991572) (lf 3490073) (lf 3490073))) (node (node (lf 1286173) (lf 6862963501421172195358) (lf 1286173) (lf 1286173)) (node (lf 466993) (lf 1157518572118163468) (lf 466993) (lf 466993)) (node (lf 8523603999) (lf 1125976880844013580) (lf 8523603999) (lf 8523603999)) (node (lf 3391821) (lf 9224434971037418749978) (lf 3391821) (lf 3391821))) (node (node (lf 97318121808009) (lf 7896134297435675148328) (lf 97318121808009) (lf 97318121808009)) (node (lf 113263389532298) (lf 88520752775190) (lf 113263389532298) (lf 113263389532298)) (node (lf 139104396091597) (lf 9224110705267177717774) (lf 139104396091597) (lf 139104396091597)) (node (lf 5829855753602429288464) (lf 909820588183666730) (lf 5829855753602429288464) (lf 5829855753602429288464))))) (node (node (node (node (lf 10134610055) (lf 6198817656675055681552) (lf 1062942977930657834) (lf 10134610055)) (node (lf 33538124898341) (lf 7527109346167288709164) (lf 33538124898341) (lf 33538124898341)) (node (lf 130306960629963) (lf 141297579343898) (lf 130306960629963) (lf 130306960629963)) (node (lf 16175177937) (lf 9002893891570336563214) (lf 16175177937) (lf 16175177937))) (node (node (lf 7527046286980976582788) (lf 8855193843688383250456) (lf 1098989367672602698) (lf 7527046286980976582788)) (node (lf 3959873587) (lf 8855364996966898057270) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 129753177489458) (lf 48933972254741) (lf 48933972254741)) (node (lf 69827243729007) (lf 93463186325524) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 118207768879239) (lf 7896026204447548293148) (lf 118207768879239) (lf 118207768879239)) (node (lf 9224227824150619963546) (lf 9371927891819419615318) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733373595) (lf 738665108229881864) (lf 121510733373595) (lf 121510733373595)) (node (lf 3506473) (lf 765694403380854806) (lf 3506473) (lf 3506473))) (node (node (lf 34636696838159) (lf 8855274911780210950174) (lf 34636696838159) (lf 34636696838159)) (node (lf 9445588753034933305504) (lf 765700456868823054) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 663585) (lf 76973196328972) (lf 663585) (lf 663585)) (node (lf 3539297) (lf 90167872733220) (lf 3539297) (lf 3539297)))) (node (node (node (lf 92919001391241) (lf 9371720687753653223440) (lf 7919419442) (lf 92919001391241)) (node (lf 130303739125901) (lf 7379517380278345973806) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232104534087) (lf 141298250596388) (lf 52232104534087) (lf 52232104534087)) (node (lf 136355885252788) (lf 82466727706644) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 113811198828687) (lf 9371864807339775852568) (lf 113811198828687) (lf 113811198828687)) (node (lf 1098981675520925860) (lf 9372080996614564446262) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 48934106587207) (lf 17247879238) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105599) (lf 137447141163028) (lf 2105599) (lf 2105599))) (node (node (lf 828750302635278472) (lf 9298059818845317169180) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685058221) (lf 725162012505718792) (lf 12685058221) (lf 12685058221)) (node (lf 6241869901) (lf 1098953083654127624) (lf 6241869901) (lf 6241869901)) (node (lf 3391803) (lf 1098960780235685910) (lf 3391803) (lf 3391803))) (node (node (lf 270361) (lf 8855392005370522796062) (lf 270361) (lf 270361)) (node (lf 47834058006599) (lf 1125988427059118094) (lf 47834058006599) (lf 47834058006599)) (node (lf 9445732885817342951584) (lf 78070023356430) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3252619) (lf 1062939679932645412) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13624270987) (lf 8855337954478412857360) (lf 1126029657402867762) (lf 13624270987)) (node (lf 61026049810471) (lf 9371864819434403758126) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436465225) (lf 10805428262) (lf 5436465225) (lf 5436465225)) (node (lf 2056315) (lf 909811792090447892) (lf 2056315) (lf 2056315))) (node (node (lf 79724190736521) (lf 7600770212876601507868) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825639449) (lf 9372062984415078187066) (lf 3825639449) (lf 3825639449)) (node (lf 5973401673) (lf 141303082827884) (lf 5973401673) (lf 5973401673)) (node (lf 3293453) (lf 945866977925742612) (lf 3293453) (lf 3293453))) (node (node (lf 102814874558603) (lf 9372080982320913285148) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819325111) (lf 1125988426656464904) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 738667307118788620) (lf 16980353229) (lf 16980353229)) (node (lf 3293511) (lf 84667093368858) (lf 3293511) (lf 3293511))) (node (node (lf 94569275629700) (lf 7822239234749645635624) (lf 94569275629700) (lf 94569275629700)) (node (lf 1663051) (lf 111061479538708) (lf 1663051) (lf 1663051)) (node (lf 16174882985) (lf 7453178238191565750286) (lf 16174882985) (lf 16174882985)) (node (lf 3441021) (lf 7919255590) (lf 3441021) (lf 3441021)))) (node (node (node (lf 112711552835723) (lf 6862891440528599253016) (lf 1098986069137719364) (lf 112711552835723)) (node (lf 3288719377) (lf 9372062977818008420398) (lf 3288719377) (lf 3288719377)) (node (lf 14027399313) (lf 93469293789226) (lf 14027399313) (lf 14027399313)) (node (lf 68727732084845) (lf 1098968476816801812) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1946361877) (lf 9371702679952213475356) (lf 1946361877) (lf 1946361877)) (node (lf 67624193450035) (lf 9371927886321861476428) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564270233) (lf 738665108095533064) (lf 14564270233) (lf 14564270233)) (node (lf 3440925) (lf 137447141654548) (lf 3440925) (lf 3440925))) (node (node (lf 33537051025421) (lf 7600842271570151194654) (lf 33537051025421) (lf 33537051025421)) (node (lf 96718788214909369626001440) (lf 88520081850380) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070879) (lf 9224065668171392303116) (lf 14967070879) (lf 14967070879)) (node (lf 3293523) (lf 90164651409444) (lf 3293523) (lf 3293523))) (node (node (lf 11342749833) (lf 7896161319033439420456) (lf 11342749833) (lf 11342749833)) (node (lf 44535388921869) (lf 141297311072278) (lf 44535388921869) (lf 44535388921869)) (node (lf 138554573168844) (lf 909805195020779534) (lf 138554573168844) (lf 138554573168844)) (node (lf 7379382255796850196496) (lf 1098971775351799850) (lf 7379382255796850196496) (lf 7379382255796850196496)))))) (node (node (node (node (node (lf 1138823) (lf 9297843639466133225488) (lf 8707746001783609655338) (lf 1138823)) (node (lf 163830319906859) (lf 9298122875837170237480) (lf 163830319906859) (lf 163830319906859)) (node (lf 51132458688525) (lf 1157554856673509398) (lf 51132458688525) (lf 51132458688525)) (node (lf 69826572574799) (lf 882783596854001678) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112710479126669) (lf 8855139800492854706200) (lf 129749754937414) (lf 112710479126669)) (node (lf 7583703081) (lf 9372026952319524274228) (lf 7583703081) (lf 7583703081)) (node (lf 1522266157846528083) (lf 107756703334433) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 114852675792886373586534460) (lf 107756703236116) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 46732801187861) (lf 9371720694350722990108) (lf 46732801187861) (lf 46732801187861)) (node (lf 67623924883483) (lf 8855401038958056620110) (lf 67623924883483) (lf 67623924883483)) (node (lf 52232909840411) (lf 74771488473096) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522847) (lf 7231817313704694988822) (lf 3522847) (lf 3522847))) (node (node (lf 85837127663781805736230924) (lf 8043591150937750011934) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105535) (lf 141296640311308) (lf 2105535) (lf 2105535)) (node (lf 14966972575) (lf 765688905285812236) (lf 14966972575) (lf 14966972575)) (node (lf 3490133) (lf 1125990074983694372) (lf 3490133) (lf 3490133)))) (node (node (node (lf 40134926016521) (lf 6346436645261274316816) (lf 945863679390810162) (lf 40134926016521)) (node (lf 59926403915789) (lf 7600977387255553949740) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 88521021702170) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727597867061) (lf 9002920913168100835342) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 43433863667727) (lf 7379508360984463310872) (lf 43433863667727) (lf 43433863667727)) (node (lf 64324987297813) (lf 9298113876334496874550) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530437) (lf 134151224066098) (lf 119311307530437) (lf 119311307530437)) (node (lf 115457138711701987074490430) (lf 1098971775351734292) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 963857191877664902) (lf 7822257242551085383708) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4094124061) (lf 9372081016405773746266) (lf 4094124061) (lf 4094124061)) (node (lf 122610245001371) (lf 74774709846024) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309867) (lf 909809593067388950) (lf 3309867) (lf 3309867))) (node (node (lf 122606218076311) (lf 7600959365160463040542) (lf 122606218076311) (lf 122606218076311)) (node (lf 5704884293) (lf 88520216068110) (lf 5704884293) (lf 5704884293)) (node (lf 2105567) (lf 882782500161093644) (lf 2105567) (lf 2105567)) (node (lf 3285391) (lf 882795694837497892) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7379382255801213173892) (lf 9297942718657935556624) (lf 1098989367538040882) (lf 7379382255801213173892)) (node (lf 130304812884133) (lf 7527109347266800336942) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929465358) (lf 93469293232166) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528440148023) (lf 1062931982679457812) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7600842271574581174406) (lf 9298122867041077215256) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 65424633258023) (lf 8043708259921224646714) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003799) (lf 1157554860163170378) (lf 65426781003799) (lf 65426781003799)) (node (lf 3252619) (lf 107759522054164) (lf 3252619) (lf 3252619))) (node (node (lf 2080612379) (lf 7896161312436369653788) (lf 2080612379) (lf 2080612379)) (node (lf 16980091037) (lf 88519813251080) (lf 16980091037) (lf 16980091037)) (node (lf 6241820701) (lf 8707809033486695284744) (lf 6241820701) (lf 6241820701)) (node (lf 3440961) (lf 738675004639838234) (lf 3440961) (lf 3440961))) (node (node (lf 1319057) (lf 9298239963929923944478) (lf 1319057) (lf 1319057)) (node (lf 1646665) (lf 141297579147284) (lf 1646665) (lf 1646665)) (node (lf 958501) (lf 1098956382188765198) (lf 958501) (lf 958501)) (node (lf 3473785) (lf 882798990016725030) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1155085) (lf 9298086833846011674640) (lf 137447141720114) (lf 1155085)) (node (lf 97318524510351) (lf 9298086850338686091310) (lf 97318524510351) (lf 97318524510351)) (node (lf 7583965257) (lf 141304022384678) (lf 7583965257) (lf 7583965257)) (node (lf 1702429936701104218) (lf 84670314397716) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 7674638256168252833928) (lf 9150296715071022415900) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639145) (lf 9298086864632337252424) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 141304022384750) (lf 5973385241) (lf 5973385241)) (node (lf 3408145) (lf 1126010965704917012) (lf 3408145) (lf 3408145))) (node (node (lf 120409073901723) (lf 7600815249972386922526) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325175) (lf 725162012774154252) (lf 17114325175) (lf 17114325175)) (node (lf 8523604059) (lf 76970511728652) (lf 8523604059) (lf 8523604059)) (node (lf 3539273) (lf 1098962979258777626) (lf 3539273) (lf 3539273))) (node (node (lf 161631296618535) (lf 8043618178033072422952) (lf 161631296618535) (lf 161631296618535)) (node (lf 181425459019851) (lf 141303619682324) (lf 181425459019851) (lf 181425459019851)) (node (lf 7584194637) (lf 7231862345302922264590) (lf 7584194637) (lf 7584194637)) (node (lf 3383707) (lf 7382548518) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 13221568645) (lf 7379400270195359711248) (lf 945849385739665450) (lf 13221568645)) (node (lf 96218878664843) (lf 9372080988917983051816) (lf 96218878664843) (lf 96218878664843)) (node (lf 100344827939109294114897932) (lf 141297311465494) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1648386740367253550) (lf 1062927584633176078) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 112711552835717) (lf 6862900447727854010392) (lf 7919747142) (lf 112711552835717)) (node (lf 11879702673) (lf 8043618185729653817398) (lf 11879702673) (lf 11879702673)) (node (lf 14363033811) (lf 10805100594) (lf 14363033811) (lf 14363033811)) (node (lf 139105067180221) (lf 129749620146196) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 47830836387863) (lf 9297942725255005323292) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015911211163) (lf 9298239990318203011150) (lf 105015911211163) (lf 105015911211163)) (node (lf 67626072694811) (lf 74774172827656) (lf 67626072694811) (lf 67626072694811)) (node (lf 3227943) (lf 7748371183765775745046) (lf 3227943) (lf 3227943))) (node (node (lf 8117414157133615939724) (lf 8043600158137004769310) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105533) (lf 88520215658510) (lf 2105533) (lf 2105533)) (node (lf 778329) (lf 765688905822715916) (lf 778329) (lf 778329)) (node (lf 3318163) (lf 882795691481907236) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92918464454791) (lf 7895963147455695224848) (lf 107760058925106) (lf 92918464454791)) (node (lf 97318390292621) (lf 9371873825534146887724) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 141297579900954) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389566517) (lf 9224434964440348983310) (lf 8389566517) (lf 8389566517))) (node (node (lf 96216999387271) (lf 9297978751853001097240) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702591025317) (lf 9150548930943806783542) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319301) (lf 107762944622660) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153061709118423230) (lf 4698030100) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1253401) (lf 9297996768450533867548) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 141296371245064) (lf 4094009373) (lf 4094009373)) (node (lf 138003407855771) (lf 9224137723566407106568) (lf 138003407855771) (lf 138003407855771)) (node (lf 3457325) (lf 1098960780235522070) (lf 3457325) (lf 3457325))) (node (node (lf 7010483411371519295630) (lf 8043699237328807100446) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 117111478853765) (lf 1157540562485264398) (lf 117111478853765) (lf 117111478853765)) (node (lf 2105565) (lf 675618010907705358) (lf 2105565) (lf 2105565)) (node (lf 3408241) (lf 9002920925262728740900) (lf 3408241) (lf 3408241)))) (node (node (node (lf 7379454317793767399556) (lf 9371765723749927010320) (lf 115456103563314) (lf 7379454317793767399556)) (node (lf 8707709976289488486564) (lf 9150422825756193669166) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122059751022794) (lf 141300398063654) (lf 122059751022794) (lf 122059751022794)) (node (lf 1684415537855774774) (lf 1125982378402168852) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 26939175854093) (lf 9372080980121890029592) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730989123407757334) (lf 8043735281518988918842) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 141300801126474) (lf 119311441748119) (lf 119311441748119)) (node (lf 3482023) (lf 111055641034772) (lf 3482023) (lf 3482023))) (node (node (lf 50031738724379) (lf 8855401011470265925660) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341883) (lf 909815644542287880) (lf 8523341883) (lf 8523341883)) (node (lf 14832853205) (lf 639588114242846732) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 738675009203240986) (lf 3547567) (lf 3547567))) (node (node (lf 3557138469) (lf 7379481348182792060968) (lf 3557138469) (lf 3557138469)) (node (lf 14027399365) (lf 141298653020180) (lf 14027399365) (lf 14027399365)) (node (lf 1974473) (lf 675618012786769934) (lf 1974473) (lf 1974473)) (node (lf 3219847) (lf 107756703334438) (lf 3219847) (lf 3219847)))) (node (node (node (lf 42334217805837) (lf 9298113855443775946768) (lf 9002920942854914785348) (lf 42334217805837)) (node (lf 96768768688270) (lf 9150548926545760272430) (lf 96768768688270) (lf 96768768688270)) (node (lf 14027448521) (lf 1157532867782803498) (lf 14027448521) (lf 14027448521)) (node (lf 140204578660539) (lf 90163309215764) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 679957) (lf 6862945485923151052828) (lf 679957) (lf 679957)) (node (lf 12416622745) (lf 9298239987019668127816) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 630578715964833800) (lf 14564384981) (lf 14564384981)) (node (lf 3522833) (lf 115456640434196) (lf 3522833) (lf 3522833))) (node (node (lf 981886983952629915) (lf 8855193846986918133790) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 516145) (lf 88520081588236) (lf 516145) (lf 516145)) (node (lf 6376054815) (lf 76973196083212) (lf 6376054815) (lf 6376054815)) (node (lf 3260747) (lf 7748515301152875118618) (lf 3260747) (lf 3260747))) (node (node (lf 22542605918217) (lf 9298059825442386935848) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416439435) (lf 141297310810134) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129722466349) (lf 8707601871202370748430) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506559) (lf 137447141654566) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 882795696314450053) (lf 8855139796094808195088) (lf 9002920928561263624234) (lf 882795696314450053)) (node (lf 102266125508746) (lf 8855220876281263800364) (lf 102266125508746) (lf 102266125508746)) (node (lf 121509793849541) (lf 141297579245594) (lf 121509793849541) (lf 121509793849541)) (node (lf 111225898279995991998988336) (lf 7453367389375915655182) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7527046280383705464964) (lf 9297870665461944008728) (lf 1062960570653573194) (lf 7527046280383705464964)) (node (lf 16174686381) (lf 7896125297933001785398) (lf 16174686381) (lf 16174686381)) (node (lf 64327135158341) (lf 141300800766002) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445872513899808129212) (lf 137447141064724) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 47832447049751) (lf 9371756723147742019612) (lf 47832447049751) (lf 47832447049751)) (node (lf 855787295844155546) (lf 9298239993616737894484) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 138003542139091) (lf 675614714251886600) (lf 138003542139091) (lf 138003542139091)) (node (lf 3408169) (lf 82468070014998) (lf 3408169) (lf 3408169))) (node (node (lf 52228882915351) (lf 7600896314765679738910) (lf 52228882915351) (lf 52228882915351)) (node (lf 1450145) (lf 738678859104550926) (lf 1450145) (lf 1450145)) (node (lf 729169) (lf 909804095509250060) (lf 729169) (lf 729169)) (node (lf 3473761) (lf 1062939679261081636) (lf 3473761) (lf 3473761)))) (node (node (node (lf 110510650499205) (lf 6420241635954756255760) (lf 129749620408370) (lf 110510650499205)) (node (lf 130303739125925) (lf 6862999539014284247086) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898083468) (lf 1157518573728776228) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104664330421) (lf 738672804676943892) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 113811198697611) (lf 8043681219631762702360) (lf 113811198697611) (lf 113811198697611)) (node (lf 134153036562613) (lf 9298239977124063477814) (lf 134153036562613) (lf 134153036562613)) (node (lf 1098999269854716114) (lf 111061479538758) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1056893) (lf 7382384660) (lf 1056893) (lf 1056893))) (node (node (lf 84628054252200188107210760) (lf 7896107269240841109532) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107373) (lf 1157502079175065608) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029675162) (lf 945830694041829384) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3391797) (lf 7748515298953851863062) (lf 3391797) (lf 3391797))) (node (node (lf 1318945) (lf 9150512888952648220702) (lf 1318945) (lf 1318945)) (node (lf 112163609419908) (lf 1098966829294845966) (lf 112163609419908) (lf 112163609419908)) (node (lf 1777825) (lf 765690004797292558) (lf 1777825) (lf 1777825)) (node (lf 3506545) (lf 945846089083928612) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13624254603) (lf 7822320286348798918672) (lf 129749754937394) (lf 13624254603)) (node (lf 26941189349415) (lf 8855337970971087274030) (lf 26941189349415) (lf 26941189349415)) (node (lf 122059751022734) (lf 141300800765990) (lf 122059751022734) (lf 122059751022734)) (node (lf 16712114393) (lf 84665750994964) (lf 16712114393) (lf 16712114393))) (node (node (lf 82209907429036952849072140) (lf 6715326497336932417564) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655849) (lf 9298140900131284402234) (lf 3825655849) (lf 3825655849)) (node (lf 999917878962176150) (lf 141301337997394) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3178761) (lf 134148203790356) (lf 3178761) (lf 3178761))) (node (node (lf 6107389979) (lf 9371927859933582409756) (lf 6107389979) (lf 6107389979)) (node (lf 4228243487) (lf 141296371875848) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 639588120282644492) (lf 14832804045) (lf 14832804045)) (node (lf 3211591) (lf 7231889373497756303386) (lf 3211591) (lf 3211591))) (node (node (lf 99517145063557) (lf 9371729708147047514152) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490495625) (lf 141300398063636) (lf 13490495625) (lf 13490495625)) (node (lf 1646761) (lf 6051225688587089690638) (lf 1646761) (lf 1646761)) (node (lf 3375485) (lf 129749620244518) (lf 3375485) (lf 3375485)))) (node (node (node (lf 112709673787531) (lf 9372080975723843518480) (lf 9003074065242245660740) (lf 112709673787531)) (node (lf 1450033) (lf 9371927869829187059758) (lf 1450033) (lf 1450033)) (node (lf 16174948557) (lf 1157536166317735978) (lf 16174948557) (lf 16174948557)) (node (lf 138555311210682) (lf 945846087204503572) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 417819) (lf 7895963154052764991516) (lf 417819) (lf 417819)) (node (lf 1531963) (lf 9298086866831360507980) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 639585917232857096) (lf 14564368585) (lf 14564368585)) (node (lf 3522841) (lf 129750291808276) (lf 3522841) (lf 3522841))) (node (node (lf 15944730714125) (lf 8043555122140730982430) (lf 15944730714125) (lf 15944730714125)) (node (lf 1056825) (lf 88520081686540) (lf 1056825) (lf 1056825)) (node (lf 14967070935) (lf 693631310979350540) (lf 14967070935) (lf 14967070935)) (node (lf 3457357) (lf 1098962979259269146) (lf 3457357) (lf 3457357))) (node (node (lf 11879653541) (lf 8855364989270316662824) (lf 11879653541) (lf 11879653541)) (node (lf 119860459298954) (lf 141297310908438) (lf 119860459298954) (lf 119860459298954)) (node (lf 139104396091565) (lf 78068681326606) (lf 139104396091565) (lf 139104396091565)) (node (lf 6198790635077291409424) (lf 945849385739501610) (lf 6198790635077291409424) (lf 6198790635077291409424))))) (node (node (node (node (lf 82472902656135) (lf 6346391609265000529936) (lf 1062942978467528746) (lf 82472902656135)) (node (lf 24741897609229) (lf 7600896322462261133356) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849485) (lf 882794047985975322) (lf 121509793849485) (lf 121509793849485)) (node (lf 1153054011597390000) (lf 1062927584633339918) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1171471) (lf 9297915701458217795608) (lf 129750291824748) (lf 1171471)) (node (lf 1378133375436881971) (lf 9150512902146787754038) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 51132995510293) (lf 141303082745906) (lf 51132995510293) (lf 51132995510293)) (node (lf 69827243728991) (lf 909820588183601172) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 118209782161559) (lf 8855256896282189807644) (lf 118209782161559) (lf 118209782161559)) (node (lf 1126003273486385306) (lf 9298239994716249522262) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 122610245066955) (lf 738665109035188232) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522857) (lf 7231889371298733047830) (lf 3522857) (lf 3522857))) (node (node (lf 86441664234464075638292494) (lf 9150422816960100646942) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1613893) (lf 1157518572252381198) (lf 1613893) (lf 1613893)) (node (lf 106390194915959185433296928) (lf 1098955282677383180) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3506533) (lf 1125990074983792676) (lf 3506533) (lf 3506533)))) (node (node (node (lf 110511187435657) (lf 7379481334988652527632) (lf 137447141326898) (lf 110511187435657)) (node (lf 97318390243469) (lf 7600878309163263246382) (lf 97318390243469) (lf 97318390243469)) (node (lf 61028197556295) (lf 909817295487451172) (lf 61028197556295) (lf 61028197556295)) (node (lf 138554908508340) (lf 882787994900283412) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 6420178585566483398790) (lf 8855364980474223640600) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1499191) (lf 8043681238323460374586) (lf 1499191) (lf 1499191)) (node (lf 65426915254343) (lf 141303619682374) (lf 65426915254343) (lf 65426915254343)) (node (lf 2105597) (lf 107756837699604) (lf 2105597) (lf 2105597))) (node (node (lf 972878685320454294) (lf 8043699236229295472668) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685058205) (lf 1157507576733286408) (lf 12685058205) (lf 12685058205)) (node (lf 8389369947) (lf 74774709944328) (lf 8389369947) (lf 8389369947)) (node (lf 3473723) (lf 8707773012386257649686) (lf 3473723) (lf 3473723))) (node (node (lf 270353) (lf 8855419026968287068190) (lf 270353) (lf 270353)) (node (lf 1468220762757857351) (lf 1157562552718147598) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 958573) (lf 909805195020632078) (lf 958573) (lf 958573)) (node (lf 3277175) (lf 9224434976534976888868) (lf 3277175) (lf 3277175)))) (node (node (node (lf 11476885643) (lf 9298059812248247402512) (lf 134148204118066) (lf 11476885643)) (node (lf 61026049810447) (lf 7896134300734210031662) (lf 61026049810447) (lf 61026049810447)) (node (lf 7583965263) (lf 17247879206) (lf 7583965263) (lf 7583965263)) (node (lf 69827377979483) (lf 945840589646282772) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 6493974569610265067656) (lf 7822131141761518780444) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8120639541) (lf 9372080998813587701818) (lf 8120639541) (lf 8120639541)) (node (lf 8120901719) (lf 1126029660020228204) (lf 8120901719) (lf 8120901719)) (node (lf 3326221) (lf 1062960569982205972) (lf 3326221) (lf 3326221))) (node (node (lf 120407060603019) (lf 6420223629252828135454) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819325103) (lf 725157614727577612) (lf 12819325103) (lf 12819325103)) (node (lf 14832738461) (lf 76968364245004) (lf 14832738461) (lf 14832738461)) (node (lf 3342663) (lf 909811792090644506) (lf 3342663) (lf 3342663))) (node (node (lf 98967322140804) (lf 7896026211044618059816) (lf 98967322140804) (lf 98967322140804)) (node (lf 50033081294923) (lf 115459526115348) (lf 50033081294923) (lf 50033081294923)) (node (lf 16711753897) (lf 7748326143371455447054) (lf 16711753897) (lf 16711753897)) (node (lf 3473789) (lf 137447141163046) (lf 3473789) (lf 3473789)))) (node (node (node (lf 86321394720901) (lf 7379400274593406222360) (lf 9224471022924181962820) (lf 86321394720901)) (node (lf 7583703087) (lf 9372080992216517935150) (lf 7583703087) (lf 7583703087)) (node (lf 16174948497) (lf 141298653577258) (lf 16174948497) (lf 16174948497)) (node (lf 114852675792889672658419804) (lf 90167872618516) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3556974613) (lf 6420241642551826022428) (lf 3556974613) (lf 3556974613)) (node (lf 34638576050203) (lf 9372026965513663807564) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711884953) (lf 74769340989448) (lf 16711884953) (lf 16711884953)) (node (lf 3490077) (lf 134148338384916) (lf 3490077) (lf 3490077))) (node (node (lf 51129237069837) (lf 8855220868584682405918) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564861) (lf 1157536164304470028) (lf 1564861) (lf 1564861)) (node (lf 14967038159) (lf 738667307253137420) (lf 14967038159) (lf 14967038159)) (node (lf 3375445) (lf 909817289648685092) (lf 3375445) (lf 3375445))) (node (node (lf 828759099802157192) (lf 8855392010868080934952) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 51132458688581) (lf 909815645481811990) (lf 51132458688581) (lf 51132458688581)) (node (lf 138554573168812) (lf 78072707858446) (lf 138554573168812) (lf 138554573168812)) (node (lf 7600743184681767469072) (lf 93466407616554) (lf 7600743184681767469072) (lf 7600743184681767469072)))))) (node (node (node (node (node (lf 9262121092) (lf 5829873768000938803216) (lf 882798992835510314) (lf 9262121092)) (node (lf 163831125213227) (lf 9371909852132142661672) (lf 163831125213227) (lf 163831125213227)) (node (lf 59928551710733) (lf 141297311399958) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826572574767) (lf 78070023602190) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112711552868493) (lf 9297861658262689251352) (lf 129750291808326) (lf 112711552868493)) (node (lf 7583703057) (lf 9372080995515052818484) (lf 7583703057) (lf 7583703057)) (node (lf 120410953392339) (lf 107762944606258) (lf 120410953392339) (lf 120410953392339)) (node (lf 139105067245805) (lf 4697931796) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1237015) (lf 7600842270470639566876) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 9371909873022863589454) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626341195803) (lf 909801896485748744) (lf 67626341195803) (lf 67626341195803)) (node (lf 3178789) (lf 738672805616582678) (lf 3178789) (lf 3178789))) (node (node (lf 121506572230797) (lf 7379517371482252951582) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548473) (lf 1157559254048997388) (lf 1548473) (lf 1548473)) (node (lf 17114587295) (lf 76969169698828) (lf 17114587295) (lf 17114587295)) (node (lf 3539285) (lf 765702099962249252) (lf 3539285) (lf 3539285)))) (node (node (node (lf 40134926082057) (lf 6420223621556246741008) (lf 1062957271447273522) (lf 40134926082057)) (node (lf 90673421238059478307651596) (lf 8855355984270085161004) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793800333) (lf 141297579835418) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121131093) (lf 909805197973864462) (lf 8121131093) (lf 8121131093))) (node (node (lf 1216014783430656015) (lf 7379517368183718068248) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 93091568025198314593337380) (lf 9371900852629469298742) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771155) (lf 141303619682354) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204578693311) (lf 93466407550996) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 963870386419859607) (lf 8043618171436002656284) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107771) (lf 9372063014101892137072) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356763) (lf 765686706799460360) (lf 138003676356763) (lf 138003676356763)) (node (lf 3326251) (lf 945838390623223830) (lf 3326251) (lf 3326251))) (node (node (lf 122606218076303) (lf 8043681222930297585694) (lf 122606218076303) (lf 122606218076303)) (node (lf 1459212463857270853) (lf 141296774201358) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1826977) (lf 1062926485121712140) (lf 1826977) (lf 1826977)) (node (lf 3309935) (lf 9224254832549881741348) (lf 3309935) (lf 3309935)))) (node (node (node (lf 7379454313395251101828) (lf 9371729694952907980816) (lf 111058593857586) (lf 7379454313395251101828)) (node (lf 130303739076749) (lf 7600896323561772761134) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929432590) (lf 141298653020198) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826975031351) (lf 82470754238484) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7600842271574514024582) (lf 9298140881439586730008) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 65424633258007) (lf 8855364999165921312826) (lf 65424633258007) (lf 65424633258007)) (node (lf 65427317907527) (lf 111061479833674) (lf 65427317907527) (lf 65427317907527)) (node (lf 3350935) (lf 1098986069003108372) (lf 3350935) (lf 3350935))) (node (node (lf 32437673631771) (lf 8043735265026314502172) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 141296371384328) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 1062924286232985608) (lf 8389369933) (lf 8389369933)) (node (lf 3473729) (lf 738675005982015514) (lf 3473729) (lf 3473729))) (node (node (lf 1351717) (lf 9372026940224896368670) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 90170758299668) (lf 40136939708425) (lf 40136939708425)) (node (lf 565285) (lf 78073244581902) (lf 565285) (lf 565285)) (node (lf 3506553) (lf 93463186325542) (lf 3506553) (lf 3506553)))) (node (node (node (lf 24740957921293) (lf 9371873810140984098832) (lf 1062957271447289924) (lf 24740957921293)) (node (lf 105015105904783) (lf 9371873826633658515502) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436416017) (lf 93469293297706) (lf 5436416017) (lf 5436416017)) (node (lf 1702429936701104186) (lf 1125984577425457172) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 188437) (lf 9297870667660967264284) (lf 188437) (lf 188437)) (node (lf 12416639129) (lf 8855392028460266979400) (lf 12416639129) (lf 12416639129)) (node (lf 8120901705) (lf 141303619698804) (lf 8120901705) (lf 8120901705)) (node (lf 3440913) (lf 1062964968028782612) (lf 3440913) (lf 3440913))) (node (node (lf 120409073868939) (lf 7822176178857304195102) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819226783) (lf 1157507577001721868) (lf 12819226783) (lf 12819226783)) (node (lf 6376087583) (lf 909804095509004300) (lf 6376087583) (lf 6376087583)) (node (lf 3162443) (lf 84670314594330) (lf 3162443) (lf 3162443))) (node (node (lf 161631833489447) (lf 7600959370658021179432) (lf 161631833489447) (lf 161631833489447)) (node (lf 120410416455883) (lf 137449758998548) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584194605) (lf 738668408912248846) (lf 7584194605) (lf 7584194605)) (node (lf 3408255) (lf 137447141326886) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 11074117765) (lf 7600761199080276983824) (lf 1062942977796128810) (lf 11074117765)) (node (lf 102815948431499) (lf 6862972516317008347180) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912724082885) (lf 1125988427595989014) (lf 114912724082885) (lf 114912724082885)) (node (lf 1648379043718479918) (lf 78072707956750) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 112711552966797) (lf 7379409281792660979736) (lf 8707809069770579001418) (lf 112711552966797)) (node (lf 16174686383) (lf 8855274924974350483510) (lf 16174686383) (lf 16174686383)) (node (lf 14631469267) (lf 17247551538) (lf 14631469267) (lf 14631469267)) (node (lf 139104664527069) (lf 7382286356) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 47832447000599) (lf 9371729701549977747484) (lf 47832447000599) (lf 47832447000599)) (node (lf 138001528610987) (lf 9372026966613175435342) (lf 138001528610987) (lf 138001528610987)) (node (lf 67626072629275) (lf 1098953083653881864) (lf 67626072629275) (lf 67626072629275)) (node (lf 3260711) (lf 8707601875600417259542) (lf 3260711) (lf 3260711))) (node (node (lf 990895282853224588) (lf 9371765731446508404766) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1515697) (lf 725162012908371982) (lf 1515697) (lf 1515697)) (node (lf 778273) (lf 7748398199865981878284) (lf 778273) (lf 778273)) (node (lf 3375457) (lf 90164651507748) (lf 3375457) (lf 3375457)))) (node (node (node (lf 110510650499207) (lf 8043537100045640073232) (lf 1126007667169984562) (lf 110510650499207)) (node (lf 130304007577771) (lf 9298140892434703007788) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707800064226900869260) (lf 1157562553523453978) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104933028053) (lf 1098956382189502478) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 113809185431687) (lf 9371765728147973521432) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702859460773) (lf 9298122883533751631926) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704738771141) (lf 909834887673495620) (lf 134704738771141) (lf 134704738771141)) (node (lf 140754602934462) (lf 111055640870932) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 13745439023113) (lf 9371783744745506291740) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107757) (lf 93469293944874) (lf 8389107757) (lf 8389107757)) (node (lf 138003407790235) (lf 882780298319118344) (lf 138003407790235) (lf 138003407790235)) (node (lf 3506477) (lf 82471291338774) (lf 3506477) (lf 3506477))) (node (node (lf 8191210140627843104918) (lf 9371864810638310735902) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289221) (lf 1157554856136638478) (lf 117111747289221) (lf 117111747289221)) (node (lf 1810593) (lf 693632409685622798) (lf 1810593) (lf 1810593)) (node (lf 3441009) (lf 909817292601770020) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9597722763) (lf 8043618164838932889616) (lf 1098993765584617522) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 9297996778346138517550) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 999913480378728590) (lf 10805100582) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 113643749955258445950812216) (lf 738675003700232212) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 26939175854089) (lf 6198817663272125448220) (lf 26939175854089) (lf 26939175854089)) (node (lf 104465954168982) (lf 9371900854828492554298) (lf 104465954168982) (lf 104465954168982)) (node (lf 122609976631447) (lf 1157562556744679498) (lf 122609976631447) (lf 122609976631447)) (node (lf 3514795) (lf 115454224416788) (lf 3514795) (lf 3514795))) (node (node (lf 3959676955) (lf 8855419025868775440412) (lf 3959676955) (lf 3959676955)) (node (lf 4228309039) (lf 1157540562082611208) (lf 4228309039) (lf 4228309039)) (node (lf 14832853197) (lf 6272532573176966791180) (lf 14832853197) (lf 14832853197)) (node (lf 3178821) (lf 84665751093274) (lf 3178821) (lf 3178821))) (node (node (lf 1315079681447624741) (lf 7600842277067709333544) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 114912455598217) (lf 10804936724) (lf 114912455598217) (lf 114912455598217)) (node (lf 1974441) (lf 675618014128947214) (lf 1974441) (lf 1974441)) (node (lf 3277179) (lf 4698030118) (lf 3277179) (lf 3277179)))) (node (node (node (lf 1207006484530069517) (lf 9298122862643030704144) (lf 8707809066472044118084) (lf 1207006484530069517)) (node (lf 855780697969082510) (lf 9298122879135705120814) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 16174948559) (lf 93469293461546) (lf 16174948559) (lf 16174948559)) (node (lf 139654890217690) (lf 882795691481792532) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 221207) (lf 7379454319987958022172) (lf 221207) (lf 221207)) (node (lf 16711622837) (lf 9372026963314640552008) (lf 16711622837) (lf 16711622837)) (node (lf 14564384969) (lf 630578717978099720) (lf 14564384969) (lf 14564384969)) (node (lf 3408153) (lf 1126015363751493652) (lf 3408153) (lf 3408153))) (node (node (lf 981886983818403978) (lf 9297915704756752678942) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 516129) (lf 141296639721484) (lf 516129) (lf 516129)) (node (lf 8523604047) (lf 1098955282677137420) (lf 8523604047) (lf 8523604047)) (node (lf 3293515) (lf 882790196742488090) (lf 3293515) (lf 3293515))) (node (node (lf 10920724719606218145800) (lf 9371864816135868874792) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 119860593524939) (lf 765700457405693974) (lf 119860593524939) (lf 119860593524939)) (node (lf 7315497005) (lf 9002749776382260445198) (lf 7315497005) (lf 7315497005)) (node (lf 3539327) (lf 882798990016790570) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 9597689991) (lf 9297861653864642740240) (lf 8707809052178392956970) (lf 9597689991)) (node (lf 102266259726474) (lf 9297942734051098345516) (lf 102266259726474) (lf 102266259726474)) (node (lf 130305886871749) (lf 1157518573057687578) (lf 130305886871749) (lf 130305886871749)) (node (lf 13577380161132323012656) (lf 7748515294555805351950) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 7527046286980976582794) (lf 6715371531134182948888) (lf 9224434997425697816650) (lf 7527046286980976582794)) (node (lf 16174686353) (lf 9371864823832450269238) (lf 16174686353) (lf 16174686353)) (node (lf 46734814781461) (lf 115459526115378) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445872510601273245884) (lf 93461844148244) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 100615985504407) (lf 7600878299267658596380) (lf 100615985504407) (lf 100615985504407)) (node (lf 1126004373065261226) (lf 9372026969911710318676) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 121510733439131) (lf 693629111956094984) (lf 121510733439131) (lf 121510733439131)) (node (lf 3424553) (lf 945838390623125526) (lf 3424553) (lf 3424553))) (node (node (lf 52228882915343) (lf 7822257243650597011486) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105521) (lf 88520215805966) (lf 2105521) (lf 2105521)) (node (lf 1056857) (lf 945832893065084940) (lf 1056857) (lf 1056857)) (node (lf 3490145) (lf 90167335862308) (lf 3490145) (lf 3490145)))) (node (node (node (lf 92919001325701) (lf 6862963493724590800912) (lf 7382548530) (lf 92919001325701)) (node (lf 103915460059277) (lf 7600869301964008489006) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 90170758414372) (lf 1695823) (lf 1695823)) (node (lf 138555110105300) (lf 82465922400276) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 96217938911367) (lf 8855337958876459368472) (lf 96217938911367) (lf 96217938911367)) (node (lf 134152768102564) (lf 9372026953419035902006) (lf 134152768102564) (lf 134152768102564)) (node (lf 1098999269854716100) (lf 141300800766022) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1056889) (lf 134148203626516) (lf 1056889) (lf 1056889))) (node (node (lf 84628054252200188107194376) (lf 8043681221830785957916) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107357) (lf 1157503178686709768) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029609626) (lf 1062924286098292744) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3424565) (lf 8707745990788493377558) (lf 3424565) (lf 3424565))) (node (node (lf 270367) (lf 9371873817837565493278) (lf 270367) (lf 270367)) (node (lf 116561655931012) (lf 1157559254183215118) (lf 116561655931012) (lf 116561655931012)) (node (lf 2105553) (lf 78068681179150) (lf 2105553) (lf 2105553)) (node (lf 3539313) (lf 9002956954059747770404) (lf 3539313) (lf 3539313)))) (node (node (node (lf 10403045515) (lf 7896107262643771342864) (lf 1099008059235991602) (lf 10403045515)) (node (lf 61026184060967) (lf 9298059828740921819182) (lf 61026184060967) (lf 61026184060967)) (node (lf 122059683872910) (lf 141301337702438) (lf 122059683872910) (lf 122059683872910)) (node (lf 16712114361) (lf 882790193923571732) (lf 16712114361) (lf 16712114361))) (node (node (lf 82209907429036952849072136) (lf 6862900449926877265948) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825655833) (lf 9371927876426256826426) (lf 3825655833) (lf 3825655833)) (node (lf 122060287959190) (lf 141303082762348) (lf 122060287959190) (lf 122060287959190)) (node (lf 3326217) (lf 7919419412) (lf 3326217) (lf 3326217))) (node (node (lf 102815008792731) (lf 9298239962830412316700) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341871) (lf 1157559253780561928) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 675616911396077580) (lf 16980353237) (lf 16980353237)) (node (lf 3227975) (lf 8707628899397204787226) (lf 3227975) (lf 3227975))) (node (node (lf 99517413499013) (lf 7379508369780556333096) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027399305) (lf 10805100564) (lf 14027399305) (lf 14027399305)) (node (lf 16712081609) (lf 693632411296284686) (lf 16712081609) (lf 16712081609)) (node (lf 3391869) (lf 7382384678) (lf 3391869) (lf 3391869)))) (node (node (node (lf 95118293049483) (lf 5829873772398985314328) (lf 1062957272118689860) (lf 95118293049483)) (node (lf 3288719405) (lf 9298239972726016966702) (lf 3288719405) (lf 3288719405)) (node (lf 14027432081) (lf 1157540564364312618) (lf 14027432081) (lf 14027432081)) (node (lf 139654822838458) (lf 1062939679260966932) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 679963) (lf 8043537106642709839900) (lf 679963) (lf 679963)) (node (lf 67624059232299) (lf 9371873843126332932172) (lf 67624059232299) (lf 67624059232299)) (node (lf 16711885013) (lf 675614712372822024) (lf 16711885013) (lf 16711885013)) (node (lf 3375389) (lf 134148204118036) (lf 3375389) (lf 3375389))) (node (node (lf 33537051025429) (lf 6862972508620426952734) (lf 33537051025429) (lf 33537051025429)) (node (lf 401441) (lf 882794047046451212) (lf 401441) (lf 401441)) (node (lf 14967070927) (lf 693631311784656908) (lf 14967070927) (lf 14967070927)) (node (lf 3490125) (lf 90163309232164) (lf 3490125) (lf 3490125))) (node (node (lf 101716168319113) (lf 9298086847040151207976) (lf 101716168319113) (lf 101716168319113)) (node (lf 119860593516682) (lf 882794047717539862) (lf 119860593516682) (lf 119860593516682)) (node (lf 132507057627309) (lf 882783596853903374) (lf 132507057627309) (lf 132507057627309)) (node (lf 6420151563962208682000) (lf 1062942977795964970) (lf 6420151563962208682000) (lf 6420151563962208682000))))) (node (node (node (node (lf 1122313) (lf 6862900443329807499280) (lf 9224434979833511772202) (lf 1122313)) (node (lf 59926403964965) (lf 8043618180232095678508) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871693) (lf 141297579507738) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007157) (lf 1098956382189174798) (lf 2007157) (lf 2007157))) (node (node (lf 25840603766799) (lf 7600842268271616311320) (lf 1126029657402884204) (lf 25840603766799)) (node (lf 1482805) (lf 9298086854736732602422) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 10805428274) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975227999) (lf 945849385739436052) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 118208171532423) (lf 9297978754052024352796) (lf 118208171532423) (lf 118208171532423)) (node (lf 1126004372998013082) (lf 9372026971011221946454) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 138003676356819) (lf 74770146443272) (lf 138003676356819) (lf 138003676356819)) (node (lf 3195179) (lf 9002776802378071228438) (lf 3195179) (lf 3195179))) (node (node (lf 86441664369572614550798358) (lf 9297996769550045495326) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 46734412161093) (lf 88520215904270) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827037) (lf 76973733199884) (lf 1827037) (lf 1827037)) (node (lf 3211631) (lf 882795691616272420) (lf 3211631) (lf 3211631)))) (node (node (node (lf 110512261177481) (lf 7600842263873569800208) (lf 945866977925742642) (lf 110512261177481)) (node (lf 130304007577765) (lf 7896026214343152943150) (lf 130304007577765) (lf 130304007577765)) (node (lf 43435743043599) (lf 1157554857613033508) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135043461982617780) (lf 82468069883924) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 7600770206283894702214) (lf 9298086838244058185752) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 31339772796967) (lf 8043699252721969889338) (lf 31339772796967) (lf 31339772796967)) (node (lf 52232641470535) (lf 17247944774) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105593) (lf 909834881834975252) (lf 2105593) (lf 2105593))) (node (node (lf 7969822190145161576584) (lf 9371864809538799108124) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16980091061) (lf 738678858701897736) (lf 16980091061) (lf 16980091061)) (node (lf 6241869853) (lf 1125974681821003784) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 9002920917566147346454) (lf 3350935) (lf 3350935))) (node (node (lf 1319071) (lf 9150566932148176764958) (lf 1319071) (lf 1319071)) (node (lf 179225630408775) (lf 88520752545812) (lf 179225630408775) (lf 179225630408775)) (node (lf 892997) (lf 945833992576466958) (lf 892997) (lf 892997)) (node (lf 3408249) (lf 1098968476817408036) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13624369291) (lf 9371864802941729341456) (lf 7919747122) (lf 13624369291)) (node (lf 34637770711055) (lf 8043708253324154880046) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436465169) (lf 141303619682342) (lf 5436465169) (lf 5436465169)) (node (lf 69827377979451) (lf 1062934181702746132) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7674566190327676371080) (lf 7895918118056491204636) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825541145) (lf 7822338331533634011208) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 1157562559026380908) (lf 5973401625) (lf 5973401625)) (node (lf 3211535) (lf 111058056986644) (lf 3211535) (lf 3211535))) (node (node (lf 120409073885339) (lf 6715371534432717832222) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325087) (lf 1157503178955145228) (lf 12819325087) (lf 12819325087)) (node (lf 16980353181) (lf 765688905285664780) (lf 16980353181) (lf 16980353181)) (node (lf 3424585) (lf 945840589646479386) (lf 3424585) (lf 3424585))) (node (node (lf 98967590576260) (lf 8855256902879259574312) (lf 98967590576260) (lf 98967590576260)) (node (lf 1486237360290627659) (lf 129753177489428) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 136355549610152) (lf 693632415322816526) (lf 136355549610152) (lf 136355549610152)) (node (lf 3506557) (lf 107759522054182) (lf 3506557) (lf 3506557)))) (node (node (node (lf 95117487743109) (lf 7822122132363240767512) (lf 111058593857606) (lf 95117487743109)) (node (lf 3288702993) (lf 9371765743541136310324) (lf 3288702993) (lf 3288702993)) (node (lf 8855378520966094717072) (lf 1157559256062263338) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 114852675792889672658419772) (lf 1125990074983677972) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 29139004497941) (lf 6862963500321660567580) (lf 29139004497941) (lf 29139004497941)) (node (lf 32439015923739) (lf 9372062994310682837068) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 765686706262409224) (lf 1794139) (lf 1794139)) (node (lf 3359007) (lf 1126034055449444372) (lf 3359007) (lf 3359007))) (node (node (lf 51131384569883) (lf 9297942726354516951070) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564857) (lf 1157540562351046668) (lf 1564857) (lf 1564857)) (node (lf 17114587351) (lf 738667308058443788) (lf 17114587351) (lf 17114587351)) (node (lf 3391829) (lf 945846087204519972) (lf 3391829) (lf 3391829))) (node (node (lf 1400875) (lf 9298113868637915480104) (lf 1400875) (lf 1400875)) (node (lf 59928551710789) (lf 1157536164975558678) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957301805228) (lf 765690005334343694) (lf 131957301805228) (lf 131957301805228)) (node (lf 7822104113566684741648) (lf 1125993373518676010) (lf 7822104113566684741648) (lf 7822104113566684741648)))))))
set_option maxRecDepth 524288 in
private def p30473 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x463e2d98399072605028c6c2570d761b0455b86bd15760ea454b85e907aa2d428c5c14304ae1aec35f8ab90d822adc35e8abb0d6216dc2d985ad07320e3425b818b0c3e24843298ce102ea1f042f585e90d96286454b86e7086a021c4269189850e461e23480d8a30b0a1c2348618a2f30cac3424ce18662152c32986850f7e164e3ec87d684af1b0435e85fb0bfa178435d86bf15722adc55d86b10b5a0e641c6825713c60b84142918119c2194c3df87c10d921b2c3eb87af0c32164c2348685109a0cc4043917899c333840e386c10d7a17ec35d86bf157216cc2d684e309ce2a9c54983a92307437425b4ce1a3021aec3608ab704ae278c14286bf15720b842f086b10b660e641c98ce10ca616542758619115e1ebc0a086cb003e1c5c0f851818d7a1aec35f8ab90c422aea8bfca43109a00848bac141115d290e2db8399072e290a670c6bb0d822adc14286bf15720b8435e85fb0bfa178435885b707320e5c3e087c50d961b343d787190c3207c4234801f109a290e04380e484af1b0435e85fd0d7e0e4c1c682570c72074415847518f1a1d4212bc6bb0baa1b0435e85fd0726095c1598a7e84af1aec35f8ab91526139c3608ab708ca1af42fd85fd0bc22aec3588397070a189419582dd0ca61efc3e08c5f19c21b2436587d70f5e1a1430c854b04ae0a1c4908a43109a023c1358271015a45d28bec7c30fb545ce36886f4a1c30a1430c4cbd829a19846174c2b98f22e0410e8c3e976f1aec1c685ad0732063c49085b70b4a2e1c5f28175185645f48b990e122fe001c65e805700be2edc2278ccb087e2a828bfcbe50d760e342d68399031e24848bb80fb115d45f635d838d0b5a0e640c7892117ca0e4c8ba9177115e03fc15a8a7ea2ef16cc1cc8393027a00640a051758d7616b41cc8393071a45dc02e800717ca063c8ba8920a2f716b41cc838d031d45e60c78920a2ef30ac5c386bb0b5a0e341cc818d124205d45f25175a1c2310c15d8a7f0542329a870c6bb0b660e641c990e100162a9c0a08101115d45ce63f8b870d760e5c1c68c430496087450c517198f2335c12d8c58a2df330c21e8ce4a2db015c0b847cb834605aa384c051000d00a601486d58e121f2c36a516b800616b41cc838d02d601f40c751698d7a1aec337852d178943de38990f70781459e1cb8385003609a28b2c057000d2f8e5f180ed19a5458e5f180eb1945458636086bd0bf5457e35d85830b7545762a9815d031905861af81610361456e14881d103f9240e8ad83270646240a8adc8ff065e24b28acc6b709ba158c2ce514f88e6453a8abc3850b4a06c20adc15b000d45560288094a2a707040c55151891a14ca445c0a30142222a8a7c3a907b1444e12c911294a711b42bb914914a616ec1f3914d89ea0ee25bccb7716f20e6a8a5c3a90aaa10b28a4c54d0a9e0ee25e4cbc9178e0e6a8a3c891013e227a8a2c74306f5294e236844e934b0f9c2184979934a028c0508978934b269404f8a528e831d041bd479b8da21e6a8a1c6cb0f81272e4f18357139545060e0855d011e06323cbc7d90efd1dde36787970b391cbe2a385f10452103439787990eed1d063a087e38fca1f8a89fc7d90e692da65b58b69073544f6148833b03a2092a39bc1c3225e16cc1cd46fb830a0aac37d87c30e6d0ace0e8833b056504ee0e1813aa2773fdc2de8ffaa27331a4633839aa26f3114623839aa26b3a842de8ea4a2672f2c5e6839aa2630f8486a8206a25f070c09f41ad837e0d7c0d646df8dbe1f343b447d18f1a1f42896c5bd1b3144ae05491298dc21d5a893d0ab0ed14496054870d0dc31eec37046a58d6615ac35246c58dc21b1438681e4a2471acc352512186f61ec43d98746a23f1f643d6511d80a608cc048511b8f561de63f28778a23343541f151178e3e081288ad0bf0409444e85f9102a2231b0435e86bb1626181c586510f84b609845ce510d8d821af435d8a7d14f217a452d510b8b6e16b400c8007001a44260048434a20f0e5c1c6801300220942882c78d0eb5440e12c82088e0f1c1c3845101809e2f42363c6c70e4d43fe1f290fda1aa0822865d0cb077d43ee3638712a1f31c4c1e190f78d8e1d7287ac7cd0dbd43ce00c8046a1e31d6c3c68710a1df0efc361c7550d861da41f2476b8f761daa645c5c3191543b60088419077143ae36086bd21d52a6e305860715351dee3c6877aa1d708d42fe4ab38d821afc35d8ab91566181454e50e984b60812851c0f92145439e13081e8a1cb338c21e8cbe97a300440034bc5978a306c0748bd0a1c71b0435f85b70b660f642ef50e18b6616b400984b68e6342ac39850df85863032383c7cb0e0d437635f86bd07260e341588638a1b7309c07a8ca28db31f2c36c47338f4a1cca86cc64714f5435e3228b10a187434c1f24a178d821af48618a16a1ab1c94869c78d0edd434621e90cf87ca43361e190cba1661da23a7c7cb0e9d432610c8204a18f07ac0f250c580720502861c6c10d7a17b42f88a76942f285c2f48a14a183096c85290bf8e3e1b0c38581e4a17b006c00350bb844a101c0ba8070a173013c85bc017000d42d60278006a1671f343aa47218f761c82858c25b214a42be0f490ad8e3e42ae3e6870aa15310f41e150a7980e096c5f850a584b60822851c0f518454286669825b18ad2f1607580f51789) (ReplayFast.packedGroup 6 0x2ae635d8393070a0d2c1aa83511586296c12b815b22ce0b3a55bc6bf0d762bfc16e8a938d620aae3df865283371afc35d8aff09d60b7435e8b0106561b0457e8469050e06f41318065038e1ac42d28399070a0aac39a86c90dca1bbc3a180d502660dec04e8107033606cc4d742638d7616b41cc838d04c62a4c0c7893e84c71aec35f8aff0d7a2c0431082628cf71af435d8c9d0cf632ac38cc67106262f12131c6c10d7e1aec57f89ef05c2177c0e386bb0d7a2c041c685ad0732063c49f83310a9606e42d983930e32217c131801f1563008438ac1411175098e36086bb15fa11a414286bd16021ac41cb838503e21c5438b86c90d961f5c37387450f5e1a1406b837b0c2e0274131827122191c6636086bb15fa0a1435f8aff0d6216dc1cc839701ca007c01e81f111761c6427586cd0f8a194a549c6bb15262a0c8b086bd16021b0457e85b707320e5c0e881d503f628a4072839f10bd2a4e8b086bf0d762bfc35e8b01053e1894549863919b12a9e5218c5895271aec35e8b010d82178c57e4a7f87260e1462f8ce714870b4450cc2c504ad263e35f86bd0c71248635f86bb15fe1af45808393071a187c31282bb150522be37c87d90ddd1ec636687b0909b0e4c1c687618c3e0aea039c397071a01cc0eb875f80120942039c5b707320e5c1c680070ebe0744023807301c20164127475f872e0e34128805304990e7e0b982190bd6019c04d8b8086e3194c1e587c50f661d8212bc6c10d7e1af435d86b10b6616b455d8ab715720dc4549846509ce0e7c490898f14320a042f586190f5e1b2c3af825714860f2a12bc25700ca1aec55388af06e22a4c2db8399072e007c01180e51099095e35d86c1156e0dc454984650d7e2ae435e8abb131e28642f586b1050218643d686c90e56248412b8cd90c4a29fc1978393071a08a40e382ba931f1aec49086bf15720dc435e8abb07260e344c7862514fe0aec54bc6c10d7e07442ef4a43873a12da38ec6d10e39263e35d86bf15722a9c45782e312421b0455b83711526139c23282570d7a2aec35885b70b5a336432985e90f8a2a5c366876114860f2c4c7839d0869290e35d8aa7115e0dc4549801f0046290c4264aa78d761b0455b86bd1576248412b918119b217a454b8aa7073e16cc2d684b722ee441c003807b176d2a9e490839f0d761b0455b86bf1572095c35e8abb0b6616b41cc8393071a28642f58cd90c4a29fc25b82bb02820034550c1fb03b5248635d86c1156e1afc55c83711526139c23282570d7a2aec35885b30b5a0e641c9838d0c3e2a8450c82810bd60cbc30c87ad0f5e1b2436587d70f821a14329854b0a7a151c171892115622a5c457818b028204f40ae910a95431afc35e86c106e218e42ef861f04ae1aec1cb8393071a456c0e8801f049a09440298009131e278c457498f80ca1aec3608ab70d7e2ae41b88a9309ce119435882e30ca61f04365898f03761b9c4908083109a0a1c06c498f80ca1aec3608ab70d7e2ae41b88a9309ce1af455d86b119c2263c2f4884d010e2a5a4f1d177000d0e7e35d86bf15720dc435e8abb154e188c1cf83b7002246445db439f8d7a1aec55d86bf15722a9c31186c1156e0dc454982570b6e16b41c9838d073e2a5c21a8065232233642f58a19010e023c426892123160b8416e919d13c50e7e2f4839f19611dd635f86bd07260e3431f83b900260ac21b8d19b073a1aec3608ab722fe2a5c23086bd157617a42a386bf15721ac41c9838d1542019420687730eea1b2436687ad0fba18641b88281050a1a1450c89e30c3e18948ceca7f230f074415d4aa18d7645fc54b8aa1003e16dc1cc839701ca461c426519b9542007c8cbc5b30b6e0f628bfcaa1003e17548bf83a921c545fe35d86c1156e17544f18aa1003e1af455d85b307320e4c8cb85eb22fe28628cbc6bd0d762aec35f8ab9154e188c12b8cd923231afc35e8636a31b0ea425b498f8d7a1aec55d83310a961b0455b8469050e06f435f8ab90d620e644c7518b8d7a1aec55d83310a961b0455b8469050e06f435f8ab90d620e6431184e3131f194c3df87c10d921b2c37c86e70f26060c06a859d0286065c04e9157131d461e35d86c1156e1af455d85e904ae2e04034917b124145d602f80069543095c35d86bf15721b0455b86bd157616dc2d985ad07320e4c55085eb0bd2286454b917523224634215843500aa0194043808f109a24840de82870a960cc48c386e50d921be40c18185231613ac457918f221604f28bac6bb0d7e2ae42d9839907260b8c8cb9174a32b01ec00351918d761afc55c8aa70d7a2aec31191910c6e2d5a8c8c6bb0d7e2ae455384e30d7a2aec31186b10ca61f0436586e70d822adc55085e9152e17ac50c82570b6e16b48c8918707aa10d28c3c065010e21340de91869543095c35d86bf15721b0455b86bd15761ac45a883d523222a843d786cb0f82465c8ca8aa70c46138c32951958d761afc55c825716a2465c1ea86c1156e464455087af0d961c5c658919509d622bc02089e30b8e07c28ccc74f0ea5465e17082e313c60104457519584ae2d441ea86bb0d822adc8c88aa10f5e1b2c3e086bf15721ac42d985ad2327194c30f84b69543095c35d86c1156e1ac42db85ad0b4a1864230845d08d22a5c550884d086a036c22a5191850a0a1c4f1803f1099)) (q (ReplayFast.packedGroup 6 0x1b0435d85b307260db414180cd1416068402089c7023244ba067c6bb0d821afc5938a9309ce2bbc26e8b1f0b1a1bbc57f88cb05ba1d0c38086bd16520cc40dc80ab0d622d9c08c811d138e095c1a8837b03420a0c0678a0b00822cd2549c6bb0d821afc59382dd0d7a2ca43128a92965b1ac43294aff85ba06e427580ff0265217e0dd885e95fb1afc35e84ad0c6d1d163e186f08be31d141bd42fb8732013c2f840ab81560bec069800685571b24155478587260e3415d42fb8b6e16cc1cb8393001e002400881fd07b20a9a069c051178902ae35d86c1000a034c016801b015a02bc53c8b0f01562fec5f68c07214e10f45ff8213010e0fca055c6bb0d82034c17d88cb005a02ac4e3801b07260e1439cc10b0e7100b635f86c10b6e0e641cb80e3005e00b42ef40d38d761b041cb838510e6034c00b80190f0a09c453c47858d761b042d28385073206cc4e382fb1196027c3c28b9081a71aec360887305f6232c0698aef00462bf459b8b4b0d821aec2db85a508aa2d542218b0e95fb006c3c28b3c8e730b4c12b40d38baa1aec360887305f6232c0dd8065141600841418afd15fe1b2c37380d901a6027439c4aff80421aec35f86c1164e0b8c27581bb0de204d4083878495fb1aec360887314160a0c17d88cb00421afc59382e309d606ec032801700322bf406c86e70d961bc43c2813495fb1aec36085b70b4a117c22a8b0e95f706ec09b80d915871bc43e186e68f0b1b0435d85b30b4a0e4c1c284d705a62c7c08782568d9f1b3c3c247398d761b042db83970732038c43985b30b4a117c2338463161e2bbc0ab844f08320f6217dd17705f51b4e368873885f72ae455b810700ca1b0435d8399071a0e140038053009e014402a82fb22ae25644e38ac315fa095c08e8b1f0ada2bec36946ff84ba3172369c6bd0d761b0459483310a9606e4358838d070a060c37b86fd0da61b3c37f87df033e1a041a5865b06362b6257ec6bd0d761b0459483310a9606e435885ad0b4a0d4457e81830dee1bf436986cf0dfe1f7c0cf86810ace196c29b8b2295fb1aec360838d070a2bee0a3831515b12b0e35d86c10d7a2ca435f8b2707260e3430f8625056a2a1255cc5b307320e4c004814085f716b41cc838d05f52ade1cc83930b6604f2558c4c3163d2a9e3e38a838f321bca52dc27d0c3128a66288c7104b632ea4f7cc6d1966096c6264185866206124d7c62522f1098e6538c5f07260e1460582cf04c524fe36086bd0bf91e3e3f2878e8dd31bc43e187928d9b1b34374478b8da21e2a490c7ab0fcb1f9437f48bba2fa1e02313c6bd0d76336435f8b2b0c4e2c6242fc137115e06123dcc7cd0f7117c6028915685031b0435e86bb050217c4594473580c2093a395cc9d19b60e4c1c28aa68e53039443947158d7e1af435d8b2b0c8a2c8237dc59d0ca6450c3c945f18bda28ca197ca7d0c122c4a140c6c10d760a02195cca921be3182153c6c10d7e177a140c5e90be228c20abc6c10d762bf435e8b010bc6458464e8157187e1aec1408a8305422f82140c393071a0ac2114c3d5076901fe03f815722c21b0435d8afd0d7a2c041c6839704a228a4114885f073e45ec49f42638586095a114c15722c21b0435d8afd0d7a2c041c6839704a228a42f58c2b00fe16dc1cc80e501c2066e02c90b680ff055c8b086bb0d7a2c043608afd0d7e16b41cc8397071a066c03f8251145217ac5c08b51031e24fc033885f006600d42ef407f8336055c8b086bf0d762bfc35e8b010d822bf435885b307320e4c032800912422d4459681410bd622ec51484eb05c601fc329885f0f920a1c23480d9033b1b44376419b803e0e4c1cb81570d76066c0fe89ee8337007c35d85b70b660e641cb839303360394558885e833707ac00f801121c5055e131800f02ae076c35d826322c21af458086c115fa0e5c1c2823304d6296c2f1917082af098c03281c70d761afc57f86bd16021b0457e86b102ae2b842738465033628a40e88a830c4a0cac16e86530f7e1b2439a82a7131e29fa0cdc2810bd60cbc1148619223e1caa0abc26300ca071c35d86bd16021b0457e819b003e00fc42f81bd050e11a406c86e50d921cac0ab8a8303a228a42f5832f0451055e35d819b008222ec01f885f0d7e2bfc35e8b010c4a055a0cdc263001e458435d86bf15fe1af458086c115fa16dc2d985ad07320e5c1c9838d0336189454181d1145217ac5a8819d0282062c5f088bb00a204bc04a8007180a006c071419d8b6e0e641cb809b0132013c071419b84c6003c03281c70d7e1aec57f86bd160216dc2d98399072e0e4c0cd885f01c6013c0ce893f0132152c19881d115060b7437d80ff0e291bee0dc86fa833b16dc1cb839901c602741318065038e458435d86bd16021b0457e86b10b6616b41c9838d010628a414085eb065e2cc45a882290e521cb436986cd0dfe1f740a08be103161a1445d812f0286162c602819d034626ba0cdc263001e16b41cc838d0192066c0e8809b012a0bee028818a83371aec2d9839907262a0c38a81578d7e1aec57f82dd0d7a2c0419586c115fa0a1c0de80c904c6003c0e386b10b5a0e641c684eb033603fc49f818b00a202541198ab70d921cd43eb82a702ae05661bd87450d961f0432941578d761af458086b1157226bc0ab815915862bec17d853d0d01) (ReplayFast.packedGroup 6 0x12cc08386c10d7616cc2d2839907260e140068007002e06cc26989c7163e043408e40cd8d821aec06682dd162d033635d86bf0d822c9c1cb8385071a0e4c01781070e6e232c17184eb0d7a2ca435886230556033216ec6bb0d820e5c1c2838d072600bc0838737119616dc1cc80ab01ca21cc08b8173164614ac16e83490042175450543498d761b042db8397073202ac07288730b662cd4034914f00fd0b7635d86c1072e0e141c68393020e1cdc46585b7073202ac07288730b6616945778023169e134c5588b4a82e71b0435d81730ac62c7c01781070b66169426b417389fe045c02f817302de13fc1a482dc881b092c2fe42dd822e017c0a1838d070a0c5c1fa840d005e041c05586c10d7616cc1cc8393027a2d8c16e88ca881b00bc08380ab0d821aec2db85b30b5a16941cc8393071a04f446580ff02022a1458b82b1056a43ac21a84ad06da095c08784d3163d0db61c98385059d0d2627f86bd0d7619ba16ec6bb0d7e1b0459382e309d61af459483310a9606e405586b10b6e0e641cb81810df21b243778791026e167400f80d10e5109ee0178107156d033e067811d827a232a067c6bb0d820e142d2802f020e0e640d789c70b66033a08bc6bb0d820e142d2802f020e0e640d789c70b660e4c09e87391195033e0868b1f090e135205ac487096502ce1c6839704961b0435e81570c060a04615402f8d7a1aec3608b290662152c35f8b270d620e4c1c680b30d921f5c01780b50bc226bc3428761150902d605a802f01661b2405586c10d7616dc2d6839707260e341c28251086a10c45188117023a2d9c5b4821f16e6018488580cd019e2c5c1d48aee823b045c35d86c101560e341cb802f04a228c42d685b7016a10c41cc8067044608944398c3517d60394030910a822f1aec360802f01661b243eb86bd16520cc42a586bf164e1ac44d78685109a2a1205ac02f01561b0435d8397071a055c8b0825114620a040368b80805f1af4360802f0bf61b0435d86bd16521afc593833101661b243eb854b0d6200bc2f086850c462c5c30f81170b6616b48c6402f822e02d400580b30d921dfc35e86bb0d822ca42a580ab0d7e2c9c2db85b30b5a0e641cb8393071a00bc21a8431073a0ea458b862309c6128c08088cb027a0104885873503b500be08b80b50016055c017811d016a055c00580ab072e0e4c1c6838516ce2de45c0801907fe0a045be824f030b0184003402f81561b0435d85b707320e5c1c6806900da00ba08ec0b507aa045a017c87314620384017824f00b2001a08bc0b503f60a9a05ac0b30d921be435e86bb0d822ca42a581b901561afc59385b707320e5c0728873022e187c3128a85023a06140338a3103a20a9c35d86c101661b2406680b5162d047636086bb019a2c5c2db8397073202ac07288730ee61af4594854b0b6616b41c9811d028212dc465839d0752055c034846304f6103208bc6c10d7602cc36480cd162e1f5c37c86bd16520cc42a586b10d0a178408b80b5023909ee1408b3503a20084505411d8d761b041cc83930b66050446580ff150a16dc1cb80ab01ca21cc57782a7019e07440338a30822f1aec36085b7072e0e6405580e510e61af4594854b037216b40c2806900fe10d41d48aef0d761b042db8397073202ac07288730b660e4c0a08b390046232a066c6bb0d8216dc1cb83990156039443987d70efe1be435e8b290662152c0dc86bf164e1ac42d6862309c61a142f080cd030a128c034839d086a01fa066c6c10d7616cc1cc839302020332067c6bb0d8216dc1cb83990156039443985b307262cd401180cd8282232a05ac6bb0d8216dc1cb83990156039443980b30d921be435e8b290662152c0dc91970752055c034818302862f12059c6bd0d761b045948331037202ac35f8b270d6216dc2d985ad07320e5c37787bf019a2a1405988cb09d60b8c09a8133003e04040728b1710e600840118a0b15de02d40e381d11462019c8c9827f073a0ea40ab84630e5d02d63588393071a02d2059c5b307320e4c09e80ab0d761afc36085b707320e5c059887301ca00ec01e85de81671aec35f86c1164e033c58f80cd150a047405982e104f6282a059c6bb0d82033454280cf163e1d0c0dc86bd0d761b0459483310d621efc35f8b2709ba04741bd87910b660e641c9838d028202cc00580b58576187c32940b3a2ee001c35d86bf0d822c9c26e86bd1652152c0dc80ab0d6216dc2d280b3138e15b41aa859d14f2118c22f807f161e02d41f4844e81671b0435d85a50732045c12b8349069e2b6453c80b302c109ee1cc83930b66050400f91770d761afc3608b2709ba1e4437286bd1652152c0dc86b1008200dc57784670b3a456406b856d164602744e3915702c6001a08ec0ab0d821aec2d9839907260a0c13f827b141628c453c913d041a050401b89e2819f1aec36087430d7a2ca419881b90d7e2c9c3588119023a046c4e3825705b20d441bd86bb0d82033454286bf0b660e641c98141019e0b74439803b0bbd0b7605586c10d760a0c13f827b141628c453c8037227a083400340cf8d821aec01e804110e60a0c50540cd8e861c0437786bd0d761b045948331037202ac35f8b270d6216dc1cc839705ba2bfc4658a930b1a13742738b1f15de2adc08c811d138e095c1a8837b034202740708873019e))) (q (q (ReplayFast.packedGroup 6 0x443c53e412d80ca01d400f861f0d7a1aec35f8b2b005e1ac40dd82e309d6194c3e087c30dce04b48c48874825b1af435d86bf165613ac1718075003e06ec30f86b10ca61f1c3cc86f3026a041c1cc85b30b4a0e1406d81b31392033e08680b389ae2c82039c03900ea187c35e86bb0d7e2cac01786c10d6216dc2d28397070a2bc42ef846509ce01cc05988cd008a0b8c06d865308aa09c43e08b1314fa1f0c304827d0f5e185a059c6bd0d7600bc2db85a5072e0e144f1803b00aa014c17d804f10ea113413489c9162629f404f8609176501ce1c680750d821afc2ef81fb0d7a00e435d802f073216dc2d685a5072e0e140c7895b00e623344f1803b10ea02cc125806100b20174107820d089a06c456e84c914fa2c4c13d8609184d02ce35e86bb0b6e16b4519893f00ce045c5c08b6b0862087c0308b7280e701d436086bf0bbe07ec35e86390d762bc401c801f0c3e2cac01786b1073216dc2d68397025a0b8c022837101c20e74003805900b644f421680b3146500e603a801f0c3e1af435d86bf165600bc36086b1073216b41c68009131e063c4ad81b900722bc42ef846509ce00dc01988cd10ea0b8c14386530f821f0c37387af01b2461403385e100e628ca01cc6bd0d760e342d683990012063c4ad81b90016007c30f86bf165600bc3588397007200d4466887505c613ac14384690ca61f043e186e70f5e03648c280670bc2094451940758b6e16cc03a83d90d7a1aec35f8b2b07320e4c2d98141119a13ac171861f0d62194c3e387990de606ec0ea8107026a01d43e087c30f261efc3ec87730b6e16b41cb838d073a2bf4140836d07522c041d5818f01ca256c43a8aff004201a45438a0d019e045a1d5c02f08c21af435d86b1073216b42d2838d00ca1c240c5895b0a92167420483db0a662c94281850518450db635e86bb00ea0a04358861f07320e4c2d98141119a1afc59581d5020e1b442d6838d16320ee4080895b031e01e4377428187560eb43ba41d580ea1af435d8399072616cc0a088cd0b6e0f6457e836c80eb1af435d86bf1656187c1cc83930b66050446682e30d6213ac32987c70f321bcc36085a5072e0e1457885df0c7207f48ad81d5127e0b443958abb05022c0403a84d70c9d01d635e86bb0d7e2cac46684eb05c606ec1cc85b7072e041c09a802310ea039403a800686e31194273837086db1af435d85b30b4a134c1b686f98c9e2aea1a4c6bd0d760e642d685a5071a0e14030805b07d6017c18a81b1031a2b74339834912b5045e36086bd022e055a377c6bf0d7a0e4c1c68007075e004c158863e8c9f1af435d87150c9e2c82372c06902ad1b460dd82e309d604cc55386528d97152c198868503021f7c3cc86fc8d9332a407c8cd48c9f043c60645638ac62554497815311d1158e13d89a102922b5a271c5c716d113761d4843485bb0b7426e8303060a31a226ecc8305fe32aa26ac153185d132635e86bb0b5a16943388536898b1b4438243498d7609ec16ecc17185e0c0460d40ab8d821af40ab8603050202aa155c2e1054f448430c427b829a051c4e141d18a1e2c2a08ec6bb023a243a0c1cc65182a311c0b9c305040d047635e86bb14fa29d465e8a50819b053461740ab8d760e5c1c68b81049e01fe03f881900da20ea03fc06900d62412017c6c10d7616b41cc838d015600bc0c78958805f02ac35d86c10b6e0e641cb8393071a0e14017810700fe039439b8873119603340ab8069166a04bc5b141178c060a045c040cf872e0e340e8916104a1033635d86bf0d822c9c1cb8385071a0e4c017810700fe1cdc46585b7073202ac0728873019a1af459480cf022e188c3128b17150a452c57782a700462cd403391871461045e2db80ab019a16b421885e10d761afc3608b27072e0e141c68393005e041c03f873711960b8c27586bd16521ac467040cf8b6e02ac06685ad085a10c42f086bb0d7e1b045938397070a0e341c9802f020e01fc39b88cb05c613ac1cc80e510e61af459483310a9606e435885b30b4a187c57e86850fae1b243c887bf0c9e135458f84c509922dfc5a780d10b3901fe06686bd0d761b0459480ab0d7e2c9c35885b70b5a09ec46584eb05c6047430f80cf00fe10c42f08ce0819f06e435e86bb0d822ca42a58331003e045c58b80cf02e6060c05585b707320e5c1c6806900da21cc51880e1002e0aac127825100b2002c00342ab87f2458208ec6bd0d761b04594854b0662007c08b8b17019e09ec46586bf164e13ac171811d01fe2a141c9838d056905ce35d86c1003e045c58b827b11961af4594854b0662033c35f8b2709d60b8c08e80ff150a0e4c1c681730c3e0ad20b9c6f90d921efc35d86c104f6232c35f8b2709d60b8c596411d83720aaa067c02f020e1b0435d85b30b4a0e641c98385028606bc4e38149019e2c8a08bc0cd005e041c35e86bb0d822ca4198854b0d7e2c9c35885b30b5a16941cc8393070a188c2718117028606bc4e38149164614dc299865b09021a043ed86cb0f021284080811c822f1aec35f86c1164e1af4594802f020e0cc42a585b307320e4c16e40cd805e041c35e86bb0d822ca4198854b0d7e2c9c2d983990726045c0a180cd003e05cc58b82dd823a138c0dc82e302020aae09b88af030105ce06681170d821aec0b98b230a56017c01785b30b5a) (ReplayFast.packedGroup 6 0x45c57880231692033c09b41178b6616dc05983d881071aec35e85b7072e0e6401f80e510ea02cc01781bd0076027435886e70f5e01d40419184810b045c01fc2630076013c85b86bd0d7600e42d980b30b5a12dc58c83990b6e0e4c0a088cd007e256c0808bd516720f645ec83c715e100fe01c86bb0d7a16cc05985ad096e2c6435f8b2b031618ac54381d500ca16dc1ec8af1152e00fc5198875010a0dc20c5c6bb0d7a0e641c985b30282233401c80b30b5a12dc58c826300760e345ab8be5020204bc4ad8c0b0316006c38442638166002400781d4822f02cc01c86bd0d760e5c1c68263022e002c12582fb1466310c5c3821d18fd045e2d685b70166045c216803b00b642dc13141178d7a1aec1cb838d160245841278a33022e01b48bd895a84c71af435d83990b6e0e5c1c680e510ea0a8c1528263049d0a9635d86bd160228cc0358116854716dc05985ad086a098e2f0802f0d761af42db83970732039443a8469050e06f4059803b013a1ac42d9838507b22bc48c287b504d61e6453e86eb13de28a41e380d6816700ec04e86bd0d7600bc36086bf0d620e642db85b30b5a0e5c1c9838d04c602cc027805700b2016c0c6895b03720a940728875050e11a416785e1230a1ed43cc86eb01ae01d40348b0105460504466802302022bc48a78b18859f16dc2d68397071a093c21880aa854b0f542ef83b503f6103421842a38076098c059804f16c600e45f286bd0d7616b402b838d073206344ad80590d7e2cac2db85b3072e0e4c0728141167221d44668021004601a40338a0d15e22c04519914f227a0a92131c0390d7a1aec35f8b2b073216dc2d985ad072e0e4c1c6800d0022004c0c780e5057605044ad8875150e233407f8be5167218ac0118b19075a2bc2059c03b00721af435d83990b660e4c1c68007002e006c09f88cd056a098c0598a8705462fd40978b4684f743dc0f340b38d761af41cc83930076006c2d98017027e233435f8b2b0b4a0e141678abb04f6043c059427b89d60b8c0dd86b102662fd45f686f3058a1e643e38650841b2c64080895a83ab00e435e86bb073216cc2d68393071a0aec0a082fb096e2a1c4668be502062c62041c0650d7a1aec2db85ad0bc245ec21a895b00d22c0201fc6bb0d7a0e641c985b30282233401c86bf165600bc011803f16ae033c59c403b8d761af42db8397073200ec106403f89d611a414381bd004603641e5803d8dda1d343b2403b8d761af40ea803b07aa0cbc00f80390d7a1aec35f8b2b073216dc1cb80e1007e00f40328a0d119a0b840dd84eb04f60db458c83711466020c4ad8101069204dc19486f3150e1e643c2871b038e07c21b8c6bb0d7a2c0401c802f0d8208642f686030c4d0db601c85b30b5a12da13dc6bd0d761afc59584eb00ca00e42d985ad010e0214519895b065a09ec1a4c1010a8a217a197c02f0d7a1aec1428287141a00fc43a40cf80721af435d85b30b5a0e7424f827a80771aec35e80cf119a1afc36085df0076075643a85b70b4a0e5c0ea40cf819e041c35e86bb0d7e2cac57884e7005e119400f86c10d6206ec17181350de61bd43cc874d0f8e1d9432983cb073a177c0fd82fb80721af435d86bf165616cc2d68393071a0aec25b82a5950e18ac58c42818a561342067c6bb0d7a2adc4668af1003e1b0435f85df03f6033c35e86bb0d7e2cac1718039005e1ac42d985ad07260e3415d8a8705020dc45f2839d020609ea067c6bb0d7a2adc46685a5070a0e640d989c9019e2faa140c6bd0d7616941c28399036627241528bc1019f1af435d85b30b4a033a13dc4b71631083607188750b4a07561c2845504e21af435d8b13005e29f430486bd0d762c4c53e80a3176504b63da80738f321baa01cc6bd0d761afc595802f0d62187c01c9177119a06ec17184eb0ca61f043e186e700e60194096802d10ea0a1c23480d90046008457885d5141904b603980650d7a1aec35f8b2b0c3e00e48bb88cd05c61ac427586530f821f0c3d786e7037600bc04e807510ea02b40578a7d162609f422e86090c2d01d6143846901a901ce35e86bb0d7e2cac30f803922ee233417186b109d6194c3e087c30dce06ec01783990b6616b41c9838d031e256c0208875050e11a40398075013a035406b806700d2008c0108a3316022bc4506915b229e18fa03ac02f0d761af401c804110ea0a1c35886bf1656187c8bb88cd05c613ac32987c10f861ebc23486170b6e16941cb838508aa09c41974073805e0a1c35886bd0d761afc595861f007245dc46682e309d6194c3e087c308d21b9c0dd83990b6e16941cb8385003e006400b80d70366115413889c91626029453e4041873216dc1cb80e5002e038201cc61f0d7a1aec35f8b2b0d620e642d985ad0b4a0e4c1c6838500ea007c096818f12b606e401c88cd05c613ac32987c70f321bcc09a810709ae0b4c37c40398d7a1aec1c685ad073204b40c7895b037201d403983d50072007c35f8b2b0b6e00f40208875141a18dc170800703aa01a45808349229507560178469050e1ac42db85ad072e0e3406c86eb0f321c6c3da81f1230a071c2f08251086a045a096c07500e600e400f86bd0d761afc595802f0d620e5c1c28065025a233401e804110ea28340de828708d20b8406c86eb000e1e64029804f0e361ed413481ef0c2e)) (q (ReplayFast.packedGroup 6 0x1af42d685a502ce14c40b18afd199601dc2048a650cbe291a03bc6bf0d7600e43108a7a80cf034c04e8461009a1b0435e85b70b4a01dc2fe807908aa16b41c6839900aa063404e83970b6e03841c2831b22ae09bc00186c10d7a02ac1f5839f04ba033408e83ed107e241c523820100ce2e2a1cfc5ad071a0e640c68c270a921ba447f89730292287a055c5ad071a0e640c6809d072e16dc07083850636455c13786c10d7a02ac1d6825d07da10245308a65107e0e7c48344098c0a210c050897c87db28543028a12875b16b41c68399031a15245c286e9143623fc034883680f31b0435e80770bfa0e34230838506360e5c069809d04de0b3c0268c210dde33246678063198a09742048305142e01e4522407781a6027423086c10d7a0e5c1c680770dde01541f4840c80ef13541c68461070a0c6c1cc80d3013a455c1cb826f009a1af42d6807700aa0634281811d0c4e03341d68a6514be0fb452346278d7a33942a486ec819b047436080cd0c0a29ca281c46101a6140c0264077871a11841c2831b072e034c04e826f059e0134664806300ee102226ac4610d821af42d685a5072e0e3429b83eb00aa10362fd824e859f034c04e8461009a1b0435e86bb072e0e141ed86f304de2f1402884d3059e1bac2fe84d50c4e1ba412e840d14ce299432e8a5e8c4f1aec3138a2c8dd72f14028846101a6013436086bd072e0e3410c824f0bf60fe437a86eb07c11bd60698441087e32ea167c0d3013a0e5c1cc85b7178a014407084d3070a11841ed826f0de6013436086bd071a45740b386f50bfa0b3c26a86270dd21034100825d148d0806100865f14c9189e2db83db0b5a10c43608a251456284c303862689ab2f1402885b707b616b436086bd0bfa10c41cb80d3013a0e14230826f009a110426a86270dd2096450846f5978a13fc028846101a6013436086bd072e0e3410c824f0bf60fe41f186eb8ede1e3439282050a07097412c8c5c89ab110462e43ed8cbe1352069c6eb01a61bcc230804d0d821af435d83990b6e16b41cb838d070a2eac02a805f07d20fb40708b5f031a2e4c2fd866f049e2ebc5de831b0156088c18285030cba2882379c5b70b4a0f6c22646f1880e088c36846ef8b6e169422940d38dd6034a204cc21199e0c142d685a50a6e102434d8ccc8ddb292432e8a4e88131aec017811d0c122b2a069c0d308c2013436086bd0d760e642db85ad072e0e341c2826f17662eac02a805f01c22d7c0c686ed0bfa2ebc11186ef0de219bc1f580ab0812289a378cb930d760e341c28bbd06360c145078a230c162872377c6c10d7601fc50b860b0c0e28aa376c05f17260e648ab85ad071a01540c684610d821af435d8397070a093c2fd83eb0cde2ef418d85630d362ee2069c0d30dd7015c5e246e9970a088c66b4627970a101c66b4503943e197c51740d38a0611840268397070a09bc5d980d30d821af42fe8baf07b616dc2d68b9908622d7c12d8223080e2842281c0d30432118402686c10d7a1aec1cb838d049e17ec1fc85030c4e19c433782f509fe1b4688c82068c4f0e5c230838504d616b402b838d08c20e1418d8399031a1b0435e8397049e17ec1fc82190d061dbc3c687250c4d1a0e1ed85ad0b4a14dc1f183e10c560336066864f8c16182401740cd8d8204743028a4b1216198c066462b984e143c672462788c2013416e82068a93309c1828ce48a072ecc28183e10a0b10f45d3450388c201343b7878d0e4a0814264d10f1731118602e8bc4881b2e2c36086bd0b6e16b42fe843119be101c23043ad8d821aec4db89b30c0e25ea026c6c10d7a16dc2d2804d01a60eb463c85fb082e31d463e84c9173a018c229844109a6320c2068c7f15fa31dc0768bcc881b1034273c6bf0d7600e43108b1089a71af435d867102ce19ba264c397071a0e4c1c28057182e03a4899440d8d3632021d6c0d3075a31f41cb838d0bc2093c5b985b70b5a169463a8431080e1034226846182ae1b0435e840915e5103663e843d18e110263028a250bd62bd21e5c97910a501366368397070a09ac63e8c7101a62dcc0268c75075b017c5e2404d8d8216dc2d685a507b610f4200844d085a2bcc0ab860714b1012e026800100950eae0dc810105be04da1d4c341031d0dc635c90e086db0a4c07043498c1e0cbe1f082fba1a61e9a170c5790d5d0aee2bf84d0854b290486c8a6c84070b1418081e9215a080a151c4730a9e16ea131c6b90c2d08a631a85570d25083635e82ef0c6219620c7c1c1031d056e149824e815b02b40ad41d58256049c00c82ed0281062e1988682827f161c1b586ae822f003411440cf8b3e168c21840b389de15f423685ba810b006c05e40838b3a1e3c0d0403f833e14443c5870480771674374813280730e341c985ad0b660e6435d86bd007200ec059808500b2020c06788cd096e00fc08b8b19031e256c0828a870576002c4f140cf819e045e01d8083002e021402c80b300722f94003800b05f5033e05980390d7a1aec1cc85b30b5a0e3425b803f022d020e05980390d7a1aec35f8b2b073216dc2d985ad072e0e3401f80e510ea06f40678107231e233417184eb01061f0c3788133096e045e0c7820c819f1aec35e85b7072e0e6401f80e510ea06f405986bf16561ac42d98393027e233417184eb01061f0c3e086f10ca6) (ReplayFast.packedGroup 6 0x306c34d8039059e0fdc64a843d03a10b3e02686bf0d7a16b42d28537090e0fcc31b8ca70cf6105c64542c7870a0e4c168825700f2033634d80cc80f332a407a8c2c80830e141c982d1009a16dc2d985a5072e0e34109821706320b3c26b812102ae1244226816502be030c0638041002e08cc04381fd00f20b1c1958cba858f16dc2d2844d04ae1b045598a9b0c820b1a195cce30996301a03cc2570d821afc35e86b1155e2a6451f8aad1556262c48d8a9513ba11741ab827d036e0cc42f482aa80ef01e403b411d8d821aec08e8a5c854b134c5de4281843a081a03cc4c10996300a033c06700f21aec35e86710cde0a040268397070a09ac36085b70b4a0e4c1c682d1062a14bc22681630242095c54d82a5058f28f48728ccc850345a45f14121873e2fb419582c7189501e60339169175a03e45d0406780ce31f46418c810d360eb203bccd509863032033c397070a09ac03c8067009a0e642db85b30b4a0e4c03b82d30242068c00d8085000e0a0426883ed02490a06295916a8243013435d85b70b6616945de8bb317322ee422a8ba704b61a6c1fb852b175a13442608a7080ef0e5c1c2826b00f2019c2d985a500ee0a0416784d709aa04840b38c0d02ae03cc66a41578a561242090c5a50b66135c35d81211452193c12d869b17da055c2658b0707ce124407990a089ab16942d984d70d7a32ec62e8ce3180e132c1658257155e1974554852b01e6334a167c04d059d0a0602685b70b6616945d98b991772115412d816705020fda03bc04d0b6616945de807719d6059c26b82cf8346006c167808489a70e141c982d117662e645dc8ba109931a6c50c4461834604aa206c3e70bf5095639386690e7e1f4a03cc397070a09ac1c6831b00ce0f6c16e80cd04aa103403c8c1501ea312a0abc02f00721b0435e85fb02ae17a48b8440d870a0e4c16886c10d7a1aec5288a4f149628e432e8a4907ce17ec52285e9015501e61c2839305a21b0435e812104b6328c162807915222a3c2f183e70bf6335a12ac38507260b4435d840d0242095462e869b0c9e2b2a206c6c10d7e1aec5238a51149a292c51c84098c8618146714255870a0e4c16886c10d62048412d825519460b1412b8a8f15121a7422e8617223611121f6cab9006203921cfc32b058a0b2c5fa40cd985e03d4655406780ce03345ce804d073d0eb66408397070a0e4c1c69137148644e21cfcc81072e0e141358393071a44dc63e8c750b6e16cc2d28c71089a10f40b18bf109ae0b4c16584cb15310b3e0268007073216cc1c9812300620502066c067019a2eac6648c5504b60e5c1c2826b009a3334152c5b70b6616941c98385089a058c26b82d302cd080634d8610830745bc6558cc30b66169426b8c1109960b1c54c41678d7e1aec100411d960e181c58240cd80ce033402686bf0d7616dc2d985a5072e0e4c1c2826b023a11340b184d705a6059c0c18201854a08043218641147d080635d86bf054a095c3228a7083070e4c1c2804d02c60b4c872832b1479059e1c98385009a0e5c135816305a616942d984d7024228a435d838d070a0c5c0b3825b0c9e1a6c62583011595059e62e8ca3180e0b1418084cb1515058e00d81a3018d05863e6879e8243338c12d8c60823b1afc35d85b70b4a33946328ceb04b61134661916f14c6299c321864101a743e40f440cd872e0e145de86ef17662ee4137869b09921aec2828a668157316466d82c5193901e635e8257151a197454840678b5a16941c68385063614dc0338079190631d460b850f18fa31d435e86bb0b6e1694638844d087a02ac585865f161101e62d685a50a6e0e341c2831b019a333c6648397070a09ac03c8ccc819b03342d685a50a6e0e341c2831b0d7616dc1cb844d01a602ac13590e51492294434d862a81a70e341c2831b072e1524182826b185a01e634d8078819b1b0435e80cd19be17ec2fe83f904320814392878d0ede45bc1f040cd871a0e1418d80cd04121c943c6876f0d821af42db85a5089a45bc5648ac70bd20f82066cc2f0b5a169429b86bf0d7616dc2d985a5072e0e14226916f04d633ac5318a6714be1904321815314ba28f44bd812109ad019e2d685a50a6e0e341c2831b00ce320c63a8c170a1e31f432780d3019a2b12069c5b70b4a1132066c64f0d76444432f8b0a80cf094c1c6838506361b0435e80cd00ce17ec2fe83f922820864341876f0f1a1c94103854904b6060a066ccc904b63152033c5ad0b4a14dc1c68385063616dc0338077019a034c327844d0155034e36086bd19ae18ac50f8ad10bd62b52055c6bd0d762b14565865d1591019e12985ad0b4a14dc1c683850636086403b80cd040e1c943c6876f01561a0c8a080668157034c1f2862b0a1e02aa069c6c10d7a1aec1ee8ad715a22b5430585e919ad03362a483050157096c60a407799ca096c63240678d7a055c560865d157d013602684d3178901361cb80d3013a0e14230826f059e013436086bd0b6e16b4033805100be2df43778cc904ba01dc2fe8431198a443411183ec80ef118402682cf00ce017c66480d304ba333c04e86ef072e0e642db805101c20e1413786c10d7a1aec2d685a5071a093c2fd842d00ee333434d8a67108e01e40508161130101e635d803914ea1984528407780be333c04e8397073216dc02880e10d82)))) (q (q (q (ReplayFast.packedGroup 6 0x1ae430c4137837604da099c1bb026504d60dd81348cc31ad434046598d6a1a12328c6b50cf9185635c86148c9f1e643b146458f321c0a321c73f0db9190639f86d68c571e3436d46278f661cb2311c7c30f0118763ec87728c2f1f6439d45c98f3a17222cec7950b3916de3c9859c8b671e442ce437b8e920dea2d6c74706f5067e0db819e81af06f406b41a1836e06821d4c46506e1022604483a885c31aec17042298d7a08a21b6c1c506d9169600983b680eb06f403a45498d724612282c2eb22b5140e007911c85670bac15940e5838a039206fc1c501bd03760e280dc81c7071407140e1838a03820c4c1c1031106360e0818c836706fc0d941af837e06ba273c6c10c3905060e18140827b070c09e44d58d7a1a5a269c6bb0d5d132635f8658836306fc0d844bf8d761ab225dc6bb0d55115e35d86a888a31af434a44098d7a1a4a033c05300cd0fb61a09140873301841fb43978f861c5a1c9c37b0b3a1e6c3a5438d8b82423a1c2c37b0e9a1d2a1abc1a3017d0b767858f4705b3068c8b6416380ae058a139c4c10a12433a136c4570b46114212bc26d070209ca08ec6c3077902ae33487d10edd019e11d8214809b0f0c27f86c28083032c0534037a24a07a2019c78d0dc500be26583c2805b0b6408e8037013a01342db85a508aa00b403382bf178900b60268037013a0e141cb8271042e084c2d285b708aa00bc08e83990b6616b41c98bc5057e0c4c0208033005a06cc0b28491091e047c00381d321ba0b72019c037013a0e141cb8271005e07ac35e86bb07da31846668ceb14ce29940f2865d0e260f9439f8770805b00dc1c2839305a202741cb8271005e07ac36086bf0d760e642db80ab04ae0f0c3ad878d0e2200b40fd80e3006500b61c2839305a200dc04e839704e202ac01781eb0d821afc35d81fd005a00ce1c683570c862a6c0f38c5c805b00bc01b809d009a00b4019800687db0fb4630438d936e027c4334357936a027c43142dd83fa003425b42578d7e1aec16e90d704ad0b763208647153900be01782d985b2047435e86bb071a0e14338866f0a5a0c5216cc037099216942db809d08aa0e5c1c28269023a013435e86bb07260e3418b82dd057e019c5338a65148e197c16c8cea85bb0e341c28317006e13242d285b7013a11541cb82690d821afc35d82dd148e292c5268a51081200dc264835703d21c2c3e6871f0976330c2218ce4897712fc1c68385063612ec2a483050886307a25fcc71088631f225dc4c9072e0e1404e82690d821aec5258a510c0a082463e402f806e02741cb838504e212ec017804d023a00dc04e86c10d7e1af435d85b70b4a45a45e28455057e019c5338a650bbe32fc6758ccd078a197487744bb805e3184017803707db098467142d985a202aa017c02f009a047401b809d0b6e16941c9838505a22f1422a80ab00ce0afe29583f6815728f435f86bb14ce190c531402f809a085c01b809d0d821afc2db85a507260e142ef8455078a0b4416c8c5118ba0d5c88883bf0eaa1f343b482bf0626319434d802f04ae139c2f18c5f015643ac86e42bf8d7a1aec1c68385063219bc15f84ff07ca315216cc03704c2458a15fc11d0d7a1aec294866e854b1e943de41678f4a1f3a08ec037013a1afc35d86b10b6e16cc2d2839707260e1426882d108aa09c408e84c902ce32fc6308ca919aa338c2218a5d147a299c53184bb097e0afc16082d90ca2196c3e086a10f861fa208ec037013a0e141cb82710b4a0e4c16885b309a20a9408e8be307da09840b386c8823b02741c2839704e216942db84550b6613440208be3088604721f6c3ed18c10d5e628844318b9019e1ab806719750b6635e80371902096453286bf14c61aec53386c114c21ac41c6838519d6197c32e8a472206297c18d815f0e3e241c3e6870b21ce188416c85e319c11326264825904c231f2264c6ff188d118612c90c887db31442608c56875b0f0c1cfd0b30e3d0d5e2208443196d0b1e21f80d280cf10fc664403780ce00dc152c6bb0d7a1c620e8c3c30c1e03343ab418386560f0a090c1d10ead03363dd87a080ef1a6c33440398a1e0f9201bc2a500ce1b042d985a507260e141688041006e134401c8be300f2048403b825715561b2434d86050c0e034c63240798036118201cc5b30b4a134402086bb0b5a14d486d82c7007203341628c6518ae01e460a40cd8b4a16b429a86bb1956306c64c80798d3613042868b1a8073428c6544037870a0e4c16885b70b66169401c803709ae04840ab8257089a01e4066869b0306333a066cca301e2301a03ccca901e2303201bc04d073216cc1c9801b0346001c0918079006e050203cc6c10d7e0e642d98393218a177a01cc041070a0e4c168804d073216cc2d690db007201e40668121003604a4003848d0282002c0069182819b033412b4041870a0e4c1688cbb198632fc62884c9191d00e62d285b309ae013400d800709720e341c283190082094c1c982d10d760e642db85ad21b60b1c03c8039086e113405d80b102462ae40c6835718ca312c60a8b6f0d360c0c2b1892f10a20f9c3724357858a0f0c655832b8eae0b3e34d81d18f761e843084039871a0e1418c804d0d7e1af435d81d118ca312c60a869b060600e456d8acb087a31541fb84870c6e2b3c3118a7e83a3013435d82c51956) (ReplayFast.packedGroup 6 0xcd410942a389de0a8a50bc44107c916062a7842c812f08ec0338097066e057c8a941b38b0206ca36fc3e50dbe02a250ac5c1186d284618b8168941f321c2e38c3693df006438449e389da27262be8386938f14a41fa49c38682454a439c0e501be0a3443949b7882e0fca4dac3430bf211424d9c4fd05e605024d7c29701c9268627e813c8d77088c28586bb0409263e294848e8dd710a4375498b80a6084c1ae82148ec7153c2aa848e8deb0264049829301c500b60168762830f00b40c345bb805a1bd2185c02d06150a8e01682a2816700b4059439b805a294a1c3c02d0b750c7e016839a863b0c041828e5485730c741be831e856f0ae41c382b69303191c308497d8cde19c4297831492eb232c4e0492d829224b23d2c7a504c5237e20c811691ab10c4008842a9103237c085888090f32354086887892e724f44d68147157d2556296816a91a323444ba814d12e524fe050809f0e2d24be1898214921f004c0ed490589960b2c13d48ff92d227cc050882c91d30f141df435780ae0d5a465cad5028e254a457c50f060a43fa445c2230e2d21d6029809490e701641094863802e459242fc05f0a560fd2428c311015121360308214908f018410b483b80aa10641f94837887e1eca40cc233001e076a3f5c00d0769192634d86488fd30b1406947d9a1fa0f823ebc31300cd1c5e38b83e084ab095410447d184c207923e7c23b00a6084a3e6c03501c91f0e2c985b28c97430c39246218c42192a3e0c05d0626085a3dec08d23291eee21e87b3a1960f82320c6410eb91ebe1cf82048f4b1ec43f547a180aa107c1f9459d837a16742db86cd0e8a035c1b981368f3f156419b818c8f3b016c003479b80260ed23ccc341049d1e56296848e8f2703d4812478f818e02fc3c6c28d01c91dfe21e83e08e73096c88a45e584b610f42f2407180e2190e32187708dc7110412e85e485bb0b7437180130b7e1e3481446e38efe1b8c16e85bf0b7a40a43c78143178a327c82e84ad0e7216923c8d12707c11e3e7b1905d0f1714b43a647858146035a3bfc5bf0f1a1b8c16e80f50b7a1dfc3c2878a8f1b03ac762478ba1163dd42969165092238bc25c86d68f0b2bf425685a5079a0f44247852d184a1bd23bfc5bd0b7e0fe4203877f0e5636943848f6e8f03124c246477f9b561c247ba477b89721dd629684908db7086436d4773886e0f0a3b7c1af018d1b8e371904d0ecb03ac774476386760a241cd4761880e0ffc6c8475b85da13e409e4755852a139a3a5c0eb1d811d060758d688e1f0a943874737a286194a39ac7410cf91c660fc8703855a07722f7c00f2169147e07c80ed1d05142e111806e85bb0b7439b85c10bde1c0c28585bf0a3e179421e8f9e8a3f096c7bc450b8b7a000428585e5087a11046f38fab0036147a285c00104b6142a28fc4ad0a3d142e7c1850b095a0fe41dc47038e06179421e8fa88e07096c7bf45ef8b8216fc39d85bd0bde170439b87030bca10f42208fab095a30ec61c874b0e321cd238bc7170ee11c0e39b85c10bde096c38185bd0a173dec7c1843d095a0f8424687690972142a381c5bd07f2101c6be87031f051d36256848e8e97379c8808d808e331dc411187168bdf170416e8f9301d639d22f2c7190bca17bc30782050d8e1ea23a4c43d0e5a42a2385c3d50e15026e04d8003012d147e247848d076e147c1e884d68e6b1ce439a43658cea19c41b282e08e8f19dc337833909a90ba617484c88e8716fc7d0473f887e1a8a39bc5c10b7e16f439b8fa31f7e12b4247852d1e9603a473c473b9f1a03ac7374739891e123427783cd0de91cde2e082dd1f691a8e35183be8e6b123c1d8872f89fe0fe41f1472d8e520f9201fc567007d1c0e25687028e5712b41dc472989fe1c6e25c84908e0b0f141da46f58a2a147c2dd46eb80220ed235fc4ad0919179e21e83e10ed2142e85990a8830f05ac0e081870b7512160768eaa87bb13242ef431180661c9216ec50b03fe1bac2e086bf04b61c6c1ee80f7090a1c7c39290ab21a60f841f18437087a11047a38de70d7a015c78582dd0346058c00d8311017e0a34135448584b608142f38349087a1bd21eec25b07f2101c2f785e5040a1c7c39281610ef6183c21e83dd1b021c14242472787aa0eda38dc4c10de91c661f083490ee2179c38bc6c704091afe2e086be8e2b11c4226471384ba0812385c00d076d1c16249870380220ee21dec43d07791af616581e88a1717042df86bc85bb13fc28582dc8dff19141bd46fd89fe0f9237cc25903d11bd607c8f8e8de742bc10246ef81da3582376c3c507811bae2e080f91eed1ba639082048dcb096410246e381f21b760768eb48db707ac0ed46d7887e43341f046c980ae068c042430b86161b22365c47701c51b26188839a8d87157c1a2818e884f109c1dc46c1819601ba35fc0f91f2d1af607c8f8c8d7718ac39246898d1219d2358c05117a11abe19a824e8d5b004c1dc46ab8026077a354c05721791a8e1f083c507f20ed2350c40707c11a7621f83c28d2f185434ac7b10b3900fe0db803e85570a1415546938d6a338209fc6bb027d1a160dc86ca8d07222c8a342bf80be0afa1d5c4e50755062e35a818a8d031ae452d46538d6e194a0c0c1b9030119fe35986a08cfb1acc351467b8d6a19fa06cc1bd01b103560de80d48c33)) (q (ReplayFast.packedGroup 6 0x19cc30f8ce90cc21f743ef87b10eee1a7c52f42b3837e07041598ab1869a2abe4ce85628bc7178c66e42b38bd2051c0e281bf104616e41ca82b3050e25ce27389bc856717a40a38937038a06fc4118325112606d42f8837b0e8a01cc4a889a7056617744df47c98cc22702159c5e9028e06fc44981c5104606d449b83250be21d141bd807312a2269c2ed89bd070a1f843e4838b0b5e0acc26a86258c3e194a159c5e9064a051c0a281bf03822aa44e0818b0cc218942f5861f130a0acc46849518046119c09b817501b124de0df86b90d6e26f42ec89be90fb0084141887d026d17a60e085e912a616bc1c58451133a19da2f4c1bf038223841a581c51026224c2dc83270bd2254449b827f050e24043aa894e926f13ac17186b503820e440da838b070a1f24329861f0c4a0ad4489475f8b720e5427345e98cf2224c4ce8673028a33740e081c5102606fc4708aaf129e17a42f5897312021d7c5ad8023004224dc2ee88f68ebf07142dc85af03862ac43af85dd07aa4424021475f838a0e2c1ca81c3009601140fd875e9563005c00c8bbb0326303a557c1c1038a204c0e185d90bae23dc025802116b526762d3838309a505162d383830cb612fc0a2492d838a06fc40f8287133524ae0df81c1133a0524495488d837e0704496487b837e07040e1887b02922232556c07502ea04ca555c951028e26fa554c1470a962702449c1bf0382070c4498147110505160df81c10ac616bc1c5865b08a2197c32e81bf133207040a289268cbf06fc0e086630cbe25d232ec1bf03821974496c92d133d114e2d385b900b201842294aa78606143c01c869b01552a7607480f71ce92a6e14482508d13153c34445538aa6270a54cc2ed152f13e40a04a9584ba183a549c08f0ab92a4614980e4951f12bc2588386951b105c1fa46df8882098436f4a8b86760ac2428c85104112a261fa846b07ed2a1e208885e950b1a1c33a43b3801a0eca53fc54f08611f2e00187ca94fb099c132831e884f00442134a7b8c6e0bbc31e43f188320fc2056c23b0f9e019c214801110ea02b404c49e388d61d8c24889e3091d29e625283b694eb002485c4a73936e15dc1fa4a718d0e19d4338836905c1290e1878a430ced29b60e281c1071616e42d783950856026c536824c8e0b1c141df4a6d838a0704007809293af07140df8395070609ac06149b1837e070c448810f136122d600d80be914f44141df488f878a011237bc3c700551b562e38c3c830331bc1e38b42820b16fc66840b58302067c3f286f6805707140df81c10386000c0008a6d0056003c082880d0ff6208436a810110aa223c05a816b10b205244538c1c911f07140df882103861fec0928857021a2fa42e38bf690fb1d142f846d58056003c5368bd307160e441ca83830da90416015800f14da0e441c58395070604145e986d58b8e2f220f1c3310cc104160158a6d03c6000c000800f0daa070c0df888f038221f4082816b116a0524453c5c71825041636a810501ce171c5f448a58b8e2cfa36ac6d5020a039c5fb41058386070443e8391037e0e2c09280b51166041415888a48dab070c0df888f038221f40b588b5029230720f1ca6d03c603ac64341e38056003c00485c7072207041ca8b3f004229c459f802107220e5407f81e303fa275a0f1c39107160ac2097c1c5038607ac010804b166502d62da85af016900ae01581c50386012c5998b6d025e078c271c39107060b420f1c1c5038627644538021109104be00081bf038604ba015cb6d000206fc0e18b61005604be15e812316ca0b0c5ba402b83d6000400181c5037e070c09787fb111e00ac129809f017a2d72015ca6d16ee0e441c58395070600ac599800b09c500ae01586d503c504be0f58a6d16ee00041c881bf07160e541c181c30b8e2da40058b33025e2d9409284b904f62dea536c391038a07041ca81c3002600340088b3314da203443e802114e307f44774a6d80222d8407d801100262d841c1839507220e2c5b481c305622dd415088a4920b003c12381de818b0f1c48240c3818600140624a6780ae068c16c8a6182d2154c0c7436d8086012423d836c94bf0a1c234826294b72b0c06b45b7813e0d540d0454188c615042db4245803204aa0d6c1ad06be06c4267857b0921090e122823f063d08f611e8243063d08a619f822894a711ec0714a5188e215dc22a4a4f801e107c12380949497029c3708757077d161e52585870882110c8184587a08610fc81b436b86d6161c0d84a4d8aa21142525ce0f1c0e10f47044a478466291a524c2350bfd291e1098215131628a24dac55b1369291611982350869290e1b48361108d29061b1835b108d28fe0098061144e077c0ed8215066628b24dac9b508a20ce410a443380c228cc2194a3d8aea0e1c27784ed0b4928e6059857d0b4a13b41c34a3380260ee41fa879b09ea15dc2a6846d070d0a8e2ba82a2946308d43004a29801e08cc40c8a231452077a517c7c30cc128ae0028001042a084c0ed81df144e0ccc5154a29866628a2516c84d042628ae1ae8a2985160c7a2aec55d031d289e0ef82eb03b5289600581f703b5288e119800f10320bac0ef4a2183b60cec0ee421184620e241be8211042a0164138443380c20fca217c4330b5610ba34cc6990ced2876097802a943714a42484a19842e) (ReplayFast.packedGroup 6 0x4045f340ff837e18cc4c180ff17cd03460df81c10332007c542817b020605242c885630aca1acc0e2881f0a7e21ec30f81b50c5e18c44cb898309ca040416d80d0820706640bd887b003e2a1430f85e1038a06fc0da81c11016235c2c885670ac61acc154862f0c622494488853909ca0b6c08180d197ce143c2868bdb0942065c3c3879716c245cc2d980d1026d0aa60e081c5101621ec0e1888d0cba14f432887dd0f62152449485d90bae178c476417b803e2a1430f81990bc207140df81c1038605340a9880710ee16442b1866302f6239c193867b0fba1ec42a488e30bb2175c2f188ce82f706fc0e181c110ee18bc31888dd11a6040c5f340d9803e137454281990bc2169c0e281bf03820e0c06c889302f605f435c84bf0ac60d342f48813050e152415487b70f5a164c2ee83270642165c4a945e98d720664449861f003e17840e281bf036a051c1928823050e15243db87ad070a164c16d89850c62139c55486588bbb187c0da81c10cf60e144a982db0b2f18c448942a9837e07040cc801f150a16442b188e10696224c30f81b505f2197c181862f0c62251c48982db0206451489f82a882f7036400f84dd150a05ea0bec1bf0382253c0a389bc82f706fc0e081990b4e0e0c25f8563112607140e185d90bae012c0bd85970042009c42c417b837e070447b814712d5036600f84dd150a06640df81c10b22158c06c85e915a103660df89990382066400f84dd150a16442b185730d661a7c0e2884f038622c449385e1036a0a1c23485490f6a1edc039817b13ca177455e802309d203640be877682f7008416f80d902f60e122f4c1c5109e070c45885d90bae27942f1c04b0042165e5ad8b590d362d4a2c8c5a7070612fa282c1990a0a2b4a273c199037e07044ba44dd833213741c885b509920e2c15a8199037e07042738591029a054c469862911c916460df81c10a0a18a44c28147122514160df81c11555139e0cc84e715a618a454044e7837e070449586291306052448844dd81ea329226ac05507e9114e86381da8727176c2ff437b8b8a30a2174c395070609a2159c2870c2906660df81c102da066460c420d850e11a434b41e38d3619320ccc1bf038205b40a2419780aa107c1fa414581d62f0a099c1fb0085007e0df81c102da007c5e180eb183102e626087e8811b110412e8716803f169c1c184d30266187c05c81c1003e02340a981c5037e0534403875f11c611a414386b9038621dc0a281b5071616bc2b18677069a1144473853d064e19843ef87e10eee0e146318cc109be13a416f82d704f504ce2d3838309a6007c0468153037e07040a685af07161354473875f11c6051433985e28173007c0e081bf03c502360e281bf0b720e54099881f011a11a4273899a811b16e41ca84e7003e21ec046892b09d606d40df81c10266235c29f80b9133a158c2b287770f6a1f1c17181c5103e266c32985bd0a91023605c81bf0266007c0e08199011a065c0f1c565155d02e60df81c10d662aba046c1bf0266070400f887b028a13942748997132226742b181e30bae24b40df899b133a06640e2881f0b4e0e2c2dc83950706070c2ee896100420b7c06c86e700e60e5c3da81f104c6071c303860512ee2654135827108a602e4226884d0cee0fd41288b5b011a010a0f1c1bf038a207c0e088d70b7216bc032806909ba264a0ccc1bf038a207c23484671336175c4c84197803e06fc0e0813311ae14fc0da87770b661f7c3cb801f037e070409988d70a7e21ec0a285b50722065c30f84c8832f06fc0e088d7071616bc0f1899f09aa18bc4cb8101094606562df8bde82f31e9433e413382a2007e10685b9072a16440e1820d11620acc56984eb05c6165c0e08927038a213c0df8999036a0a1c234869f00ea0ca4196817702f62a0450f8afb003e008428289e480eb0654234828707260dec0bc817d00e62a0c03a8193026506561438199032e06541bd807315062ab2159c597041a070c45881c1038a213c0df8999028a16d41c882e905660b7c16d89e5150217644ce8ad10ac611a42b984c9038622c40e08927037e26640da861f0c6618c456688cb0a8a13945174597841a16e41ca86b90b23139c56842b3841a1a7c17482b3038622c40e08927038a213c0df8999028a06d41c585af072a0dec8a285f100e62a0c2cb8593072e2af42f489e500420eac566859109aa232c2eb854b031607c456881c708d217ac06c8a1f00ca09422f4c20d0d3e0ba415985e88d3f06fc4cc81c106b22aba174c1c1041a249c0df8999071616bc194833115020ba446545e9838622c40e08927038a213c0da837b0b2e177455e4597950601cc27489508b23187c31788cb0a961982159c1c5109e0a0c14389e50bb22b42106c145038a06fc0da88930bd2051c1928823041a165c2c884e509d213ac4dc89a7137e0acc34f87c9070a0a0c143896b0bb626f23e4c1bf05be17744b5469f8b6a0e440df87e10992187c31787c8856706fc0e08ab0841b06fc2f48147038208344b58aaf11260b7c0e281bf028e208c1418021064a06d42dc83950d660d3443e837b02ea01cc06c846912e508360df85e9028e224c0a2893705660b5c17182db131a26fc4c285d9041a26f2174c63109a908360df81c1028e26742b181c5104611a419285b5036a08341748aa91382))) (q (q (ReplayFast.packedGroup 6 0x171479d487b846a21ce34385fc90b316fc807469f84761a7a427c5bf2069103633986870819208e34385fa901716fc40542398472207e18482149027170c2e38f989017170c82b41e38e1e078a403c57f08ad1f7e34d82548d3f107c300466b8476019c0cb841f0cd61802231c63d0c72118c34f47c98476107c2ff463f8d2218fa3e3c5ff0c26183a339c6870ce62a123e2c6870c791efe16290e68f4b16fc76e45db8bb6180a3cbc23503b51d7e2e18dee8e6f170c77546fb87ea007c20d838686070c0c80f46e984ba0822373c21d0da11b2e12d88ae8d6f170c7794329870616bc1c583190651146e20d851b02f919e633c85fc8d3f13dc259469784b61ba234ac2bd024d1a4e15281e2898b448c0d084c50fdd1a1612d82050db6079233dc50f07c519ce337865f86c2134a2adc55b0869197615781de8cb30984054465386660ad231ac2cb1d7118c610f82048c4f14bc0cb46258a5e0fd230ec4072176190c1f14615887e433a2f8c301041117ae11182068313062419b8341868208522f4d1730fc1165e1e285968bc707bc38e87b68bbb3f2c1128d848b5b14bc1fb45978192011a2c8c25d088607422b2c6e101510f4e1e383be87670f4c1d945638b3e16ac226413b8276010a27dc4c3078506be1b381ae827b13041e1413b827604f427d80468a8f13b4259422d845a0852048c0910d9602622a0c1c1038a024229ec4ed096d104e19d833310990e9620983a48a1b0f1c1e0450793860252275c4eb030d141619b91528a030fdc54489c889d716ac2d884b689cf376c6ef843d1bb1137614680e2897f03c40758dac84930924120831e89470c1485244638a9a15541fa441d899a1232205c529138e0fc64f183f6874b10741c343298a6a007a081c6b9020503fe0de80fe841b06f4106418780a2061a155c6b705550c9e0308a2c812f014c04b432586ba28a213eca3307e50566235815881ab0a1c06a409b84fa026a190c41714e502b602b80ac85f300244f742ed952221ca171c6b50d0901d61a18074856711a415942db87a229e2154c23514550a9e02a83f084ff0154527418b8a96062a131c3411525089e23e89ae83330174497417f85e62682044c559011105f603083f482ef0abc0ec415988da0ed2096c44304c2034a06ac46901aa04b4159415384c2439c308814d819a1c320a3c5510811036617682b481a3003c12381da8137182413140758bea2932035c54b0cb1007e0cc801f038a06fc0da81c10386137430f8a8501a201ac28286b701b2026c4cc88b1109e164427585630ae601d4196832902fe05dc1988a1f15022b5431a85f9159a2afc1d285410c46128a03ac06b037e026c4cc81c10332007c26e8a850b22158c1ac80d10a0a070c45882e309d6071442786b70c3e06d403a8a1f04fe056203ac06b013606d40cc81bf1332071442780d9038622c406885050d6e0b8c0e0801f09ba2a142c8856306b213ac03a8ad10ae6187c2f085f50bee139c55f854b0cb2118c3e1409b81b203440358505003e137430f81990bc2224c27582e301361a4c273409b833201ac0da801f0bc2034428280d9064a224c17181c5037e051c41181c109ba2a142c88563069a05340be86b70be617d44d688d1013601a413f8b890b5a0c143138226829b1adc07fc28708d20a9a06cc0d100d6141435b801f09ba2a1430f8199038a06fc0da81c10386249c409888311c213ac17185910ac615cc06c8323064e0c844808953122617e431a893d128e1cdc2a040d981fe06fc0e0806b11c2066400f84dd150a16442b18573124e0d2c06885050386220c17184eb038a204c35b861f0bc206d40a6827f050e0364480817d09ce17dc33d893d0b26118c2a385b2829b1adc0da815881ff06fc0e08199003e1374542806b0b22158c49388e10696034428281c311060b8c27586b70c3e06d417c865f02b203660e081c51026249c0cc801f04fe0a1c48085f502f901ae00f84dd150a06642d381bf03820e0c03580d90cc603fa06cc19900d605340df81c30382054c43b80d111ca0b8c27586b7038a201c00f84dd150a187c2d381b50706036446c84630a76194c3e387770aca03fe25f856281b306fc0e181c110ee239417184eb0c3e194c0e081c5037e201c2f087bf0f8a164c3d8817b11ce17cc2a488e280d7034400f84dd0c3e06642f081c5038221ec49584eb05c601ac40580d901fe248c32987bf0f8a164c3d88549125217cc446817b8a7a194207fc1bf0382235c2b381c5101621ec17184eb0d6e06d4231853b0df503660df81c100d6235c2b381c51016066443d80d112560b8c27586b709ba187c0da850101b2248c23186fa81b3066428081bf038201ac46b8567038a202c43d80d1125613ac35b84dd0c3e007c2f081b501b21efc3e385930eee11a449485f30bee2234481865881b3066443d80d112560b8c275862509b901ae0cc887b01a224ac17184eb0d6e007c2f081c5037e06d40a4853f103e0364446806b0a1e141c07f89930be6266c081c4690d2a152207fc46300d216cc30e840a80d706fc0e2881f003e1374542861f033217840e086530f8a1ec42a4899b0be617d404d899311a201ac5c440d9833221ec068892b05c613ac00f84dd0c3e178434940d1803e13745428199037e070406c817b10f6040c0a485910ac6034432e80ff132e) (ReplayFast.packedGroup 6 0x4ba07dc5a70b7211340e081c3196a314c6638ba908860984483889f01f62f6a084c5a70b7211344eb8395070609ac0158219038a06fc0e0838b0386093c007809307f2001c13782d3196a314c6638ba908860984372889f107e25ec38f810921662ff41df801900462d32169c975174a023465c426f872a0e0c13585a70b7211341c881c50716070c6398c7b226e31bc5cd83dd1306098441b8019113e20fc0118b42849b039c5e541d38b4e0e2c2d78383062e14c400f4193837e07041c5838312aa28420c0cb8f01ce2e3203dc4ff142d010e1c8838b072a0e0c169402b838a07041c58395049a092c03d802b00221bac049800500a2013c1f58181072a0e440fe82e90b4e16e422785cd0bf61a1c0e98043198e31ec5a98cb918b610fc12c826e8087074c2d385b9089e010c0c941d383a62e520c9c31b072206fc1c181c303260dee168812285a70974130913684df07140e1889f107e00844e741938b6a169c1c8838309ae0b4c0c98be90b8a30220c9c19304dd0c6e1bd8c1284df06fc4d8898883030f54375404388860f7465a402b872a0e2c125807b038a07040158093009e093402883eb05d2118c10c839100860c6c4ce84ff03fa09bc33885fb05ea184c2da85a70b72113c1ec818113220f2c1ee83e50ed21dc40b086c70c1e098431c43dd887a11045d2426f8d0e0f72021c1c50382024c00281c3008a17540214181996a2ea42d385b9089e16d41ca838307b22d341e3826f081900ae23183950716092c03285b50b720024452802b07b21bdc65a402b872a0e2c1258009063613fc10c8463114a019400080030b6a169c0e281bf0b720f64226802b017e0f1c0c08ba51972097422084b78c96081218dc3950716093412585a707220c6c4ce867303fa19bc1eec5f507b9118e03d83950716092c10c846300a230740748bd288c707140e0809300022f4c0df81c108c605ac0748c1c88c72f4c6578c6b038a06fc0e084ff01d230740b482f5040e1c9486983e5086e02fc656843f17450fae2d385af0a6e0c6a03dc07b072a0e2c125824d0852321c0758bd287d3185464643e7971a2f6c30a8bd683a717145da415788860f0a03dc39d0b7216bc03d8a450b8e2f1c0758c36828b07140df88b480f70e740df81c1071616e42d7838300f610b40a283e707d2007c0b58314828b055c1c5839500f6093c2fc85af0b720e74216824b028a0fac00181d7073a118c15f8194828b12dc1c5839500f6093c1ce824b03a605142fb83dd8b6a0e442dc83dc8dab009c3ff4639840e2e6a25bc1570b5e16e41ce807b085a0fae1c58383000e45d41f58972881b07140df898482af01ec2d785b9073a10b41c58395049e17e42fb840d0b5e16e41ce842d133a12dc0ab43cb989e2d041e58b9682af0e2c1c1897d02ad12de2da85af073a12dc4ca848e87bb0f641ee440d872a0e2c206824e8a6b174c31c440d8706169c2698005037e07041c5840d062e05a40ca440d8b4e0e2c1c1840d0ce216b418a4157800a16d42d381bf03820e2c2dc85af07060c5c37d81690a6905162d785b9073a01ec216838b072a092c36a8019132616d42d384d702ae05145f980ef18311b5600581c5038604ca082c25903c901ee36a807b048e06fc0e0838b070604144cb801f0636255418a431b803e16d42d381bf071616e41c1831a932f091c1ce8a6d132b14ac0cac195028b03d40a24195979e03a460c4105820a03b40ca4993932a264c5df4995932603b4600499381e6039c5ee43cb88860f1c1e549918b72169c22a839d0b6a0f640e281bf19722d4c5d883c7130b25e41e5883d014a20821e5c1c5037e0f2a36ac98507160e54126841f0da9061e2da85a7037e0e2c2dc8383003e061c18a431b830e0c6a4c2c5af0b720e741ed842d085608ec12383f9130926361e387b2930b0f6c2d381c5037e16e41ca838304d6261422680c2930b08642e38c33188202345ca4983930632e45d2808d18dd260e1c881bf07160e541c181c312ea31ec89b8b9b17de110413086d7113e04344bd497592ea2ec45cb897784b610f438b4975887e023438b825918b525ce18a801e8f3b005c3ce45058ab214124b5c05b018d163e2218610879337ec6fe843d1bf10dde18283011e890dbe1dd83c882f3166c1bb836f0b1e18140bc496180aa001a4a9c4750859254600581da929f11dc216493d8526092a0aec15d000d0a5e23e8296926f08ac0f981da8f330a443cc492f867a063a255c4ab091d24b612d81e488a70004229466984021a6c334492b80260772494c0610425249e2a785368f47091454c81268cd319a40b387a28fdf1da439ec1610401157e3d8873c868301741a08168831b157c0c646d38da61fba14bc29701c1249624680011221248e2ff85fb0686155c20443f187e20fd2488c911076d244e544915f07ed24461dc82a3091d240e20c83b491c3401c1308fc485130a24470490184b209847fc48f784c20102476c08b0ab909ee1e381ed04f5040e0de8102841b1ae410640ff8d7203fa116c0530459026e22e809a8c4b017c31245ad80be16b211cc05d0471239e00480db002e011a472c2f502e123860b8836704e1234e05484ff05ea06440b84335866a0c52468c6870cdd233e0298a46919707ec00581dc9163016410a48938d0e1802446c2c50df1220e2e28ffa90fb)) (q (ReplayFast.packedGroup 6 0x15bc22d87768f8706e42a587c30315209e1e883b6904b06dc22f80a10f9715c404144fd8f961aa2239c4730389132623b81be85e713f417984c8821720940858899022a225a085c10b021a2772412c9691112043c4af481d88d626923fac33306ba070a3f7c9b7151a08a41ee47af894a07123c7c52f062619d2398c43d04b643fa1cac4ad07291bfe07a80e91cd91bee221826106511bde23681c48d8b24840d045bb8b763e6234ac2c3058a392a325c1ed19ed18e678a8f1909823c5a2fbc21f0e2d17d61e881c48bb715d424745d581d639da2ddc5c31f1916e61808e7e8b6b39dc1118d5a8a3314641fa45af8b7e3aaa2d3c5c71fdd15060758eea8a7f08746c545038b8e3f32280c5c71d0913e68138401208113de27b8da105fe35ea27bc305060235da271c5c720d505061c4838f05690496092812b09f20502231c01b034604920c3c01b030d113e74680eb1fa90d061848340889b11043f783e484ab1a6c182825b04a910ce16281e90e620a72206c3cd0769102e256801e87e313b426843eb8b7e3eca1f3c25910a1007e00f848c87b343e40f243cb8666070a00fc01f12210e9600f89128737007c2804395803e24921c8c01f07e10e2e00f88ce870f007c2054383803e0e92124c01f04910dee00f8a8e847b007c11e4243803e090a154c01f05510cb600f8a7c8547007c1514327803e278a192c01f064d0c7e00f8a3c8617007c19242e9803e28e213ec01f147d09de00f843284df007c13e402d803e00b2134c01f0b75097e00f830a8167007c05941d5803e0752114c01f0735074e00f915e838b007c1c341c3803e0c7a0e0c00307e506fe0438a90836b004c0ed892b0f360edc2fb85df09ee18cc17784c8834f016c19041958452176a0c9c057034e1e3a0c3c1a300f20516092814185ce0502099c521092104c6440891a825f105c4db800307690426006879c81f710fc1f04039887a00e205ac4170bf501b6869877e8087002c550401f8086007a015c21d0409007e00f8bbf003e03ac5f9401f803e0fac015826f179e0654076852b192d01a687b81e88057007c137802b16ea014c0e281c1191a01a42a0823b1936140c50a406996ea00240088b450796321a015c26f00d200ac5cf406987ce13fc1378c930b4e07140df85b903860274646844f087e0f641f28127024a1da415e8019216642ac6248b4503ce032c0e983be8057007c2d385b900b211340a2401f84de064c00f818716e9007e0c9801f07160e0c0158315037e0704097402b84de2e7c07d813306f600ac0c98107072207140df81b503820e2c1ca8383038609a40fe8069165e44dc5a18c3303da032c41788090fea206c41388250a7e0cb40a4856704ee097c05a819f02621bfa034c395026603ec1c1826908c60dec0158193003e0bd40348c31021230e2034c1c5037e070410e82070e4a18ac0368b4104b220d44b888fd00d224fa036c21d0b4e07140df85b901960ba4360881d014a113c03640fb81f61032231c37b04de324a07dc00d07aa03ea206c13304de283a099c1c5038604cc0df81c1032610340b58462881b000c20644638716064c00f83830629042621f82592206042438f440d86f6064c00f826f0b4e07141c585b9072a0e0c63383151926061c6248b450d522dd42278c8d173e09a421f8259019620fa1f4c9d313ee02944b7437b8326007c0df81c107160e0c18a840d02d50ba6065821d1069074e01387fc83030604881419389fe09bc0df81c3032a074c64982e906f6064c5cf800507b204920e9c52b0a5e074a1ecc4b904de0fa21e5c5b50b720f6437b437b80ae064a07dc1c5038603ea137c391037e0e0c0e1837b003609bc1f381c3037e138c09384b9132a13fc1e543e7832a0e440df81c10706070c1f3816a881b0e2c1c1805f00c20c521f5c195037e070402e816a87cf00141bd43dd882e0ed21d7c3af091d0f2e07583e686531b1405341338032002c099431b83da0792174c5b50b4e0e440df838303861344168812684df03e40758bdc83a709bc0df81c107160e0c0e9831700be05a2137c5a7065109362038259111501b60e281c1107201b4407412f80ae05aa022c44104ba0802021c0f101ce2f3a015c02b0432001409781bf0386011409282e90972314c6228c5b189e1a7402187ae808b07140df85a70b7211341ca838304d6030c097831b049a09bc022825904ba316a022c005000607140df81c3040a227c41f897b0e3e42cc1df83c3078a008c086804516750c6e18d8cb507ba32e218dc43f0886331a174c1bf0386048c09282bd09720b4c63d812d18dd0b4e3728181a15a1be2097c1c5037e169c2dc844d072a0e0c13580c3174a2ec45cd8ba9172e0f7412d812f030109be5fc80e717ad09361268bee825f445c084c1bf038642cc85583c303d212e434a40fb80320112015c02b0432169c1c881c503820e2c2dc83950706070c226826b13ae042412380fb18e631ec89b8c6f17362dc41ee8261120e20fc0658069168609bc41b800b111d03ee0158109048e169c2dc844d13ae0e541c1826b043207140e080fb05a604bc65c8c5b17622e0c21f825905d104be1698395070609ac0e281c107ba04bc5cb8b5d04b60ba64838069107d04be1ca838304d607140e081c300860814483889f107e1c7c03490b321562db45bd81e511d2) (ReplayFast.packedGroup 6 0x18dc2e883150d0e1f1431b82ef041a17ec39a85e10c3e196c107810b08b211dc098836902f206844f9896913d227ec502857106c906860d085690ada25920d0c1bd137e27dc50489ed13a60fa41dd81a0837b276c4b389d113e221e44fe4179836e06f440d413182161164098820f0d0e1f1431b82ef041a17ec39a85e10c3e196c33885e902be0d3c0bc856b09ce092435a83ab0c8e23ac4ec89bd13b50eae3038a0082f327cc50389e913f6281450181790ade0d9627085b28217083c08586870bf626943e2863705de1cd44d6842c8493283432389e082171a1c3e2863705de08342fd87350e1613240854131841e1a1c2fd89a50f8a18dc177820d0e6a2344542867306c2168c1e58249052610b4385810b9366042c098420f8d0e17ec09f848d10ed08361b2835b05a104c618a86870bf61cd431b87c505de178432d81270a6619c446882f509fe057c24685e9041a030c098820f134d083604e820d075517a61ae802c841b187c106406580ca10b2299c48d0f8a1a1c31b82ef0e6a0da40618127062a17ec1fc833b0432178430f865b075617a40e183610d4e19d434485330f82098c1068dd11ba6372c4bb8dce8bd31a1c3e2863705de1cd418a85fb06760e0412084d30b3e168c26fc9a108590c5634386370caa17ec3e287350676104420d85ad038a148c4688a8507321a9c18a420d8d0623fc26f86a50fe20834080826113a10eae6e4863911fd04364a1810d161904de0dd85690b66255c53b85450202028c1ba410d875617a40c540a58a8a0404052885b15d62bb45718a5513521ad41aa810d1049029635c8137107a214c410845d06aa029442b81bb0ad204340414137850a0b7c010897908d204da3f6c80d127224c449a893b126611a42b489be856722e40808ae8841b1fc4159882913da27a44f589e70a960832159c7fb0fda119c35a806b0f861f743d882b3140615a44fa47fb905a20ac4ce88328fe323c4477880911e623d447c856908b606f42d947ed93fe28144fb8a090a8a08323f3c10110d2218443688550ad2267a33fc815020221aa322c18b02022c52106c56904190ea640087f10ffa1fec4ce880482bf057c1f64287850e0ea2273c64513f6276c4b3811509cd1916303867f0fce1fb42c98645137228144f0896f07d227dc08a81348c0f281c50689f9141623ec26c86b508ba1f0a273ca0112ce274417889f0863f06e445f88c1113e22a445e83310c0e09e418f43c989ce0f240ba8d551aa635443988d4e813f236c407809f120d27066798d23088634824dfc4d90b6526f627087c29373150c32845b38d6a150c2d949b18b5216c421649af8a9e14cc2d1842c935b0cec12382b08b6716cc2c98650934f0cec11781c3061e19c41b48216934b167c2a7867290f3045404d436986d200b21d4c2d503c20ea243bc6870ce223442a7857b02ca14ca3f9c54f0aea07121e5c8d1150a1a9c1e546838d061ff43f980a50fed04c66e88dd31b92373c3988dca821f04c443c8115021e21da4d0c5a50561267e22d87c2933b15a422d86b50f851cd634385fd0b97172c31b431f85aa1cd2174c277081e105418f82e90731266e29483ee9333105c8a683dc8e7b1ba412e873d0e3d265e08b870b07aa010c46581fb010e1d6c025430b80ce0c2c3e7499584b242fc37242a78a4a0a9a0dac1fb07aa06d24c9c2c503cd252e26582cb0259251622187d104c21c34066860e8cc7198c30846d381d235da0d7c0bf035e03020d9c003081502de02e808906261f040038171016e06ca1b3c225080e1b020d9c36703651a9671f89931c950b36323835305ae043c35286d305991a9632386a4923324644a286471295264e2608e4285e30d5417848b38d2a38ea3c2c27900421e1239ac6b30e6915ae2b4856b13f10d3e4e58353069e275236ac8b30daa2152459c025004222ca4c8c14103b112567588eb7092a3aaa352c3530d4923b619e88ec87bf43341ef470587f21c124c4c40f038926162e28d2a9307069c02d837b089226da2a9c05b070d025625481c48127024c2a98094884b091c212889292fb171c694497b8b9e17f24bac46d08f602fa4b9c44907e5240e0088902875f12b41d883af076d25c627e82d9066e063a4afc01b220102c623880b08c8319041e9493f89fe1852492c7f506ce05a248dc4770bfd244e162812c9177064425c812a8c2f185c18346618cc222ec25049118aee11ac0e248fd80aa0e1a474c43f077d233e2958419081e105402f84a5038a22d42c2c585057d22d60b8816b066e157226ec71308860e7c1df40b181621372452c471038913d60cb87a10aee107c00883dd02b20ee427a914903892266220840107c1225e02e828b846a1e5c10a821303be289c14587f48d8b105c79a46bb8196101c35d45e38066029a274c061070d047e08f8170811301743ca852d03320c4c044816e898b0ffc41b40dd85260372223c28d14a50b9617281c2807706ec2a2810100750ea61d480250bc50bc62b980a50c1613120fec2f103f9026e04d80a506aa1b120d0c45d0c12026c88d8446826b0d442b881a08047008c16b84e90269223e18c82b906ba084a445c4a9091d22260758f609103398c2de8e5e90a303d441cc0e91d0520d62e290388b3b13bc0e243798672070a1bac59d06ea0de409bca5b026d01ae198806a905f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35c1b88025116d01ce07080c303760354098807300ca05ec3ee87b106e204345814073938201cc1b8819d03c2046a039c7b50f5a01cc2c980d70f0a05ec050897e826319fc1b887ad0b2605ec098806481c3166c2cc859502be0ea43f380d501c220420afc46708d2117c571402180c61f14343863705de1cd400289ad0bf60cec32a89a5007617a4043820d0ba2174c011861f11a206840108459038a148c26f40e18b3604043f6846508b6043206ac6d5004e04043f6402184c60bbc2f4833b0bc2196c070828506e203543db87ad013a1c742c9815f0d060b7c15881c703e21b54013802113722172070c0e1050609e433f87f6834305fc4d98019008e000c06081d502bf15ec1af8165036103860ce80e10237057c48540e185aa0784070894d12862564442860b0599038608d87db072e07bc36a81011186232445e856901c106764558aa302022472031c7c50d0e18dc1778735000a26b42fd8263067619544d2803b0bd2021c10685d10ba6008c2f0861f0206234427f87f30aea116420884d109ae1e5403182431515057e53481011141046e322806b1191035635c81ab06e206e43da87ad0b2601ac0328179056606fc0808545105e2332031c1070bd20bd419d865b068e0c3c1af82b10186075c03180070236027c0af803d82f2062c3ea87dd0fca1ec41b8803c813f027c06a893b102e255c4868287123d057e06181010d060f24448831f0ae62302081c57f0cbd00160028103023323442bf86728207001434386370f8a0bbc39a833b0bf619544d2803b0bd2021c10685d10ba6008c2f0861f0cb61fcc2ba866d02be116426884d709021e5408381a1037a01940bc8545020604640df84a10f0e1e0c0ce87b106e221c453b8785119106fe27284e11171040e061810282f32ba458a8aa510da0a1c53541038372187c2a281bf050a040c3da86cf0942138452b817910b906fe4e28aed10e229dc59483550142138435987ca837b041c2f0854b03161f543ed87dd0fca188c3d881bd06e200f4250858d09c2216c52a85b7135100f658189bb154600f443541bd86be070c11783348343041c30f81a102320d7c0d681c3013a09d40d5894312ae256449c8815129222142b784e1004a150c1ba41ab8c321eac3da87ad0fc601cc2c981bd137206ac03241bd90221b5406b41ab92b6247c1a9856f0c0a19f20d0c61f0186027c06a8065102e255c0bc890c81ab19444dc858b12922504484809b11b9027e3ea87dd0fca1ec41b88943123a238c40a803d814204d2002c6870c6e1f141778735067617ec32a89a5007617a4043820d0bc2187c32d803d000a11642d184110ce619b40af809f01aa24644dc87dd0f62454412f82750c32256448e86471299035634385fb0c6e19544d2803b0f8a0bbc39a833b0bd2021c00284110b4619cc01e85e10c3e035204fc6870bf618dc32a89a500761f1417787350676021c1078673041a174c01183f90bc2187c749809f01ab0b8c0a19150813f030c04f8e2120fe42341308441120d027e06180d5213238c421f809e81ab0354713843d0f76203c4a18917050e241a06ac2610886241a002c7350d0e17ec00289a50c6e19540e285230a4e09a43e282ef067617444d689a1135d001634385fb0c6e19544d2803b0f8a0bbc39a833b0bd2021c0e280d5007a08342e885d30046178430f83cb048208fc002842d076e1c2c00088ed0341001646886870bf618dc32a89a500761f141778735067617a4043803d041a17442e980230bc2187c2d683a507da000c0028047034304ac4d981a1021e03bc17141a19c6e192c71a417b82f626e4035894681c306e435a87c3137e136c57340d5827e15ec468408788ee0a4c0df808701c207140e1870b085a06ac00b896a807b1f14343863705de1cd42f4820d0ba217ec32a89a50076174c01185e100ca03540e28561007903562f086870bf618dc32a89a500761f1439a85d300461744177820d0bd2019422c85a3082219cc107866d0186028c58e8a77156a271459481150c8e0bc2051c285026218643da864f01a901965728a9f14ca21941438b0c807b1a1c31b85d10bf619544d2803b0ba6008c0328aed10e22c7458a8a7709c2116c012828301460dbc01e80d680cb1a1c3e2863705de08342e885fb0caa269401d85d300461784142845d02061ed4327813100ca02d41db820f0006000405f80d581aa05e630480a31b8504c642e886f109621141dd81e10c123f92032c28502061ed432787ab0ef2117403280d594d629bc52b84d9004a0dba032c45d0c12028c22280d507b60192085c6750af219c2081c45d0c3100ee235891103a62342011c6870c6e19542fd87c50e6a0cec17785e10c3e196c08585d1041a2694098867111a217a40af87f30aea116423b84d7020e040c08c835f038609d4011817913fe28344f689e111f2227435984e105ae27dc2b7803a82f326e403588f280471f6c3ee87450f6218644f5889b1062008c4ef41318bc2196c09f83690afe0aec0e284d70f2a116423b810707da040e081858b02621eb42c9865113ee15c44b74131826215c4415854913e904c64b6868112b9040e09888f113ce20ac4fa89f113ee152c2708102826305e40988a0913a6026c4b7417992ce274404d89fc826305e44dc85b30faa13843f28963139a16dc414410b8d0e) (ReplayFast.packedGroup 6 0x3d642b0c0eb1cad156e02985058012001a055c0ab07c9026600884290476019c04c85050771153e07380eb1e05152e85581c9125915167a780eb1ca1150e07680f91ca915060758cf88a73222472f4533895a0ebc35f83b10aea249a28ac5c51cc614460758f6489cf03ac72e4273887a09ca272cf4501d6393a270c4c107b1137e27f84b921a106be34d81ae89b7096c0f4843d059f0b3c38644d98b7e3d821e5c6930eb1033e221826107b1012e465870b0eb607ec08b83d5036a265c06783cb08ee012a269cf5d01d6396a264c5510a6d1286854843d024110c628a84aa87eb0fd4544855a874b10d421884ad094a0e943a3449f890e151a24cc0eb1d1d04062ba8100890711ec23ec0ed209d11ee07c854088f3171c81544738aea1672237ca6102e111a634a86351165119e2e3902088cb0b0c22e445f8b8e3c7222ed0f903cd116e7b180f7209911462e38f588893171475b4303889211441818f5688a30c0417f8f7288933fdc82d83051ec1111646885830ce510b611a88b0868b08744ca418d868a0632215c4af21d9109e1c4827081270044049412f88de11e409740b3895a1afc05983b08687004404c40b5816a2a341a185fe87db0f341d841a1889206821a1c343028d0fa600880550fdd0ece2cf85a109690dbe289888a82bf12a40af81c506de12420a2c4a5076504ae0a2812a879f006c09243cb8aaa1eba1ddc63b077618da1abc01b06ad0f26006886287770cfc22843b78282093e19d824e87571aac5138652809300640244295852a177a04ac4ed012908961128da9043a3eca112c223044a360a148c2910d5d0ea600789608737154431b4397802212b4395839308e60eda1c9c4a9084d0e1610f899486f319d4081866e859b0dd4254899b0dee0ed20d7c25b059903960d780e50f1a0e043b74375882a26221b9c41b08221fcc1cd4371a05e1a6c814436f8aea15f41f7436980b625ca0e0c3b1077211b40e0436588420f3c3f5435b8d52015c0b180bf051a1f321aac2350d550d4e2568004869f12a428a848e86970b6c191833188421032191c1c504d2133c248431f84b21bcc37c8181006e0c8c388834b21a60f941f085670a76067c01f870101f2185a18ac05f062314ac1c8430f8b7e3e52178c5bf1e510bbe2df8ff685c717046d44225844a087c6c742e18b7e412a0afc51d02bd0b7e20d841103890b5e3628f40859b0b2c35e870f0c990aee0759024856703b475942939fde381412c8fcc850f349c67a82591a3d0a161b1835b042d0a0e15781c284f3016c20b8999151a0ee48a48983096909d606586fa84cf130434e425f84ca099c01687f51161092634d860c848307a421b825302c508fe25c8078846f110c1d686e8841f10fc139420d858a0c040c041f18a7600fa0f7c4b90dd9078602f838683af1afc3a684b9127d075601280a683a700244b041bf86ba0de2063c01b018d06f611b8053042906ee1a185f9153500d601a847b01c906e67169089087e425a0d8c44104ba43fa0d5ca8907ea106c0e241a1889607120cec5bf1e1d06562df8e768327170c7db418b9f4a16fc7dd4185860a1cf20bfc311014d05ee17a8698814705ec0518df682f7238412c825d1fbd05e6447821482bf144c0e2415d8a9e033c29b4149885e10c42aa8726826f0e0449240a18c3e028205bc52d016d04d62d181928217042c35541318a9e2072093c2a90309046e0058936822b153c488410f8dd610a4123839301a1043612c843f0f220792085c90f00260ee40ca879a805300a40f2410189e20712070c5c11db9035e12b828d131609c2040c477086210ac04083b681ab03d473140c388fa246a051c0a31c310296762825b1d31028e12d8e008143125424c849f2049027e346893c8137170c69d40879f3603e47dc407383da01ae10e873880cb16d410e821f1ad5018e1c49152807b3d0c1628f26807717047fb402781da3ab2011c0eb01f23bb2010c5c520f1001600286870b9500163e2873506761a1c31b82ef0bc2187c32d85fb0caa269401d85d30046174410680050cea19c4085813f06d20b840e28087068e116401082bb09ae12043ca810707da027c01e81b900d60404013868300c6035c0c5837305aa1f7406a87f880c7019444a88c900c6228a035c54500d6019403984a10efa1e0c3f287b106e2271455a8135014221c2039c58d09c226ac576809b14ad01ae2a281b901ae0cc40c582d50cc21f542c684e10fca21244c385b71475008634387c50c6e0bbc10685fb134a1954002810b038a19d422c867105c20d1c39a833b00760da4043813f0ba2174c01185e10cb60084013c33b05de0ac40bf89b303ae43ca010c0c30c3e012c093801d00d600840dd82df00e6035c0328179037e040405280a3004e21c409b8b1c81af1ad4198818b0fba1f843d8838506e209e4141884280e7043c04f40218d060084039406b91da05741f6402180420a0c06a87dd137201ac43f407380ca225446488ad118a228c08a80638ae2026a010c3a9100213643ff40058d0e1f1431b82ef041a17442fd8655134a00ec39a85d300460cec2f0861f0cb617a4043800504c6018c010813f06c219b426981c30ac209d40ea817f00960384039868301ae1ec406a83711005035e3ee878902f6231c0bc8887112a231429c84830292144206ac6cd0f62)) (q (ReplayFast.packedGroup 6 0x4b47a5409381ea023c294803d027a124424784ed0972024c0ff82571afe378c4808f97075a164407780cf025a08dc11082231e0e0b5417e815501fe3e54267884105be027a09ec03d01d239c2049c08f007a13a40748e6a811f023c0ac8383007a04f404983d11205056601e813d011e08a4049cfa10a463d2431383ea811f04f401e808f0126148c7a486250a5e056420a897101e23c320acc03d027a023c297862500b63e8421a8192811f04f401e85231e9216b421b805f0a5e1894049808f1bd609647dc82c50cfe00da049c03d027a3e4a047c03d027a3e2c04780930cd63ecc0be8742812704f401e8f8b027a00f4047866b1f6608a43a1408f827a00f40dd85231e9100f609e8093007a14bc3128627083216b41938518807b171c049852f0b5a1894193803d011e016c09e8385082a25c42e080f105ad024e01e8553012604f4273808f807a016c09e81590b5a18942978327209a023c7fa85c7204a2a3420c82250e7207b40848d34811f14bc31285ad011e06ea0acc03d0aa6024c09e8f5e807b00f447e813d012600f40ac86250c4e106428c41598b8e08a47b6403d827a171c0ac85ad0c4a14bc193803d1c2e105c2ce403d827a171c0ac852f0b5a1894193803d1b46105c171403d827a171c0ac81bb045a00f429785ad0c4a0c9c02f80f1070a105c1a285c11e8218246a24385886a18e2116c52f0b5a18941939003082e18d201ec52f0b5a1894193805f1fea40947058d97082e0874828856b05a61824165803c82b3171c049813d02b208b40758dae845b135409e80930b8e0e140ac822d01d63562116c529043a03c4248848f070e12e42768003045a17e42b4422d9e0a08b41d68f6e89ab04f404985c7070a05646bc8ddd043a3dc416282d282b33d7c2948491091e0e1c27680031eb2174c4cd815902bd08b62948491091e0e1c1168f6a870b024c2e3813d070a139c2b4852909d212442478387045a3d521c2c093027a3d7c2748f52845b1334302419d9436266c26684cf05bd04f609e86730b5a1894313852f086e10641c284fb045a022c047819d1f123e347d1868d1e1108b627d8385027a19cc31284190b5a10dc11684d51f1237947c6825901723e920cec0f3033913ee09e8673070a189420c8f9f09ab03e409e8673070a189c1874385827a19cc31284190b5a10dc29786270af60e1404585c7011e17d426a85c11e6e1a34839408f86261f040cc80bb011e05b21c2c625083216b421b8627045a0e142e3869501f23c84149902709f60e7c318469581e63c721c2c22d0c4a106431382f90b8e17d407c8e051a5e0e14813408b8d52022c27e422d8a5e0c4c3e08a43045a09c2349c5c7200104f609e80f90d051a263af8de48d0703b4736413d8ce61a0c09e8625082a14bc4b886808d0704f4341852f0d121892346c25b09851a2602d88b503461a0607c80ed08a303cc71d413d81da03e42bd84510ce616b4312852f00be06ec21b8417007604f430c46738ce6150a228c0f90ce61a040dd84508d0303b407c857b0d121a0c34086250a5e017c2d68437027b096445a8eb9032244ac09e468981f2169a341c0f90ce61142261c2c30986034a340c5c71c0915ee07c867d0d0215ea0ddc6250f8206ec0cc46818c4a105c2da457b8ce615ea33ec0f90cf919fe0c888b48cfb171c24241bb83761e3a339c4810a4519b6221823711760f9a304c00d0a71148e0498a9c8a33171c33740938c1201541c386090cda03dc0a180e90b8e024c760444b8596132c22e438380aa112c1f983f70a460e0a225c055089606841c185188cdf1704837466d8c1203dc2e3822911fa1e4a330c5c709a9197e21b825307b113562e090268127015420c883b09aa4404057809280c71bd403180e28ca7171c6b146518b8e4092327c5c70c7119362e3864b8b8241da323c5bf1d65182630480f700b60e1c2ca46458b823a82304c60901ea03dc07484e91d6118e62e290708c6b170480b46098c12188e07a80e91b6d18662e08e0c8c13182430c862301ea03a46b04623868a03d40748d0101d203d408b84170b823aca30cc5c70c2f03d4305c0e91d55182607a860781d23a5a2e9c40f0aaa105c2e9434583da0d121d6c443075a43a2302c0030bf3133c16645f58b8240122f4c5c11dcd174e294874d143615fc04a45cb88860984509457f8afe1d1a2c5c0f501ee162a14bc5c70b8a386a04fc2970bfe027c2fd43b584b218c20bec055002210640be42298022106441d84d504520ed20bec36902fa14641da85230be916de20b81168b67171c2d945b58b8240d22d9c5c120cd16762e08e288b3703d407480ef1c7510d654483f7088a0fd421a86750cde167c32f45998b8e1714834459581ea162a2c9c5c5209d16362e0904a8b1703a4758456ba09634d41c2c1ed0709159e2e2908283a700640e9454b86ca0c8a1cdc39b0ad5141602985048a730064003451584c208021cdc4e50a2a0e6c2a545058032141228ac4e50a2a159a26fc6bf09be1d3228ac5c10a2a0d4c29c456789ca152e2e385668a13142421e825b07ca12dc2a587688af3096c21e85788af703b472c439b8a2a12b4299874d0d7e0f342e8839b08e515e685483d90eae072434b4571858a0c7a1a8c351007d15be00680068ad715ac2b6c0f909cd15ae2a18f5e8ad303c42a78e328acf) (ReplayFast.packedGroup 6 0x1d340678883130a07b405f840308ca03ac21e8ea28807171478f427b853600dc1c187750f2a12e4296802b0b4e100c4be81ed017e117c161827b069102fe02b801b03461aa427e83b500fa02f432f80be880700ac01b83830a5a1e542d38a75076a0f9e07880eb1c710ed627e855912e10a6e01b838309021a4c2e2829a87070e0c015803700ae07c404483b507ce0fac0f680f101d6390c4af8d6900d63ba21f5c0eb1a110f9e1da838307bf03ac74f43b581f20e0e015803700ae07c4044835b07063ac469a81ed209a01ac6cb895f01ce3c9a1c1c02b006e015c04480ed0d0234044af81ed1ac201ac75a435b9fea03b474b42c183460d6a0f8c67d03e20a2633e865081a710f412d80d283e3171c3a541458aaa12ca05bc5c51add00de01e839b005602dc01b814501ea03a42cd8eaf1d6a257c21e8d6108920d4c3a686bf1d6613fc25c840707bd06b6075903082e3171477b4137803e3b72067c5c50b8240541a99012806f00dc01e8595073502de2e3803d0c2e0e6a04ac4b90a19023e21e81ad1259022600b856e8043171c0104037807a03dc1cd402b807a00ac01b80b701f203ac047839b0b8a36fc296874d1b8900de01580b7007a023c1cd865b011200dc0f880f901e203ac2e08edb0f2a129472080cf1dba09b400f8094806f022405b803d011e0e6c07c80eb006e3bb41448ea6806f0b141c180370eea0a2425c812d825a3a8a01bc03704a609843e09018806f10fc16281e9006e1c440c890d31d3e017418986fd02e1022605b808f026e00f404480eb1dad022612c865b058a223407887110e1a434c39085c101d63b34102831f2206086422085c505ea3b540449084853740343c59010826f02dc01e808f073603e409b418d81d6063209bc09f06261f0400385c1210229c42b3409f81d63a6a015c0b7007a023c1cd802b026e027c1f585c701f2385c3ba84b90af2386209bc02b0b8e380401580b7007a023c1cd800701f2385a016c137005900ae05b803d011e196c01583b507d607c612c843f01f203c418f82c105361f6487f81f107cd0fae05b83e18b8e03ac75e43b58b8e03ac75f40cf9db639043ba82f909723b7c68381ed019d00ae01e808f073600ac05b85c7076a1f5c00380f90cdd0ed605b85c7069303ac74c42d582321dd2015c0b701d600aa003c31300ba14b400387748057194c05b803d011e0e6c01580f907060b541a48e9a87073a741448eda80570964015871f215622341a8c5c71d910b5616a82898a5a0a221a4ce991d3e10043ba84b90bce3a8a16ac5c71d81086e2e38e9882b3224c43983f90c260d22044ca850e5e224a003c089000d044e2e08382816f056405b803d011e0e6c1f0858702260a2430c852d07d60b5482641138c32196c48083eb082a086c1da821f0bee1c7c37984b7080642cc87a869d0152044c1a8421b8cb6412c82a87750972086c34e44159ff23fdc7fa877500f612e40f686d71a4e0fe41ff81171fdd0fae2e082b2804f009c81943e182b216d21c2c5bf1fdd0e0e2e2905682b302dc01e808f02b20e6a133c5c508f105660ac8e0f1c0e099c705852d0eea0a2425c85791bfd099e7078e13098217142bc8e1106d637fa0bdc5c51c2105661c1826d04ce0564826852d0eea04641b2415984c20b54144838502b241443ba84b9046e05ec250415982b21c7c3b4871305ae08641fc85ff0392184c4a2428980ba0c4c3e0828903310b5627f852d142e0b5482843859fea14b43ba81191105099e21f80f3070a09641f0905f04ce13043ab83d90e42072410243e181da15e42608eb8870b0e147fc836b06c90e1613083850b8a171c7fd90611e5a40ac02e84c10c12033c0f68d3a870b10fc1b582571ffa130430a8a5d09fe04621c1c027206614b43ba811910690dae1898a710f810d962e2905c860f03b4224411f8c262a5205bc03d011e0e6c183852d0eea12e41b28ff3011201741898007816e047c00343659c12196c12c8155206238242f090430b0e086c1e143278c660012183c03d027b04f481f421b8eae1b8439080cd08861ba43898a95014e18441a6821b0a92157c18342fd8b823b42171c5bf1c190b5e22083e0811f023c311401f801a0d941a7801f094a0c8a116ce250b7a388a114c5c50b8e41b20d6d0f107a5052e2df9054824b0494246408f81ea162c0a2814b01d2023c0f68eb500f71f4406787110972434c03d8490811f023c0748d0082a31714752414b807a08a20a2c0f5044903762e38e3c812b0d3c19183cd0842186c23f80dd0bfd023e07a858b007a0894116859b045210fc00c855b01d235842e38eab028a023c1ef84b9091a12442e084a504d20d94759408f828613fc0a8814b011e124424781ad0f3e133c04a88db08d623620a2c3f9080e0514759834f0a950b560ac8768845b089401e8229087e03fc303422981d23aba112c0e91d590886427902083770bbc7f741938b7a38320c6c5c51dd505f62de9034829f16f484540ff84b203fc87a80a9029e054487f40ff8e3e1da407f910282b3098421f90b32156058434e898121cd05562e09040827b03b475740ff82aa0f9204fc5c71c29024e2e29044811f050c27f815502a2052c33b867506d6063446b403d811e23f404785530126023c01e838700be3754047838700be00f47a38529092212e47a28f4d058a))) (q (q (ReplayFast.packedGroup 6 0x56354807d002902ae34d850f01550e7e1cf83d289db14ac247849109da135c2be82be8d2f016c85e46838cfe0c5a1dac3b5091d19fe337831509c919f66f180eb1b6113f602d852b034622d442f43178d2a3e4203ec1a3009e0b6427e833700fa0c5c1ae80848ccb0c040758e7d1b62197e221873c89cb1bfc272408b8a56022a314c6691f39188625c8236863f021c39d408b8116217a179cde114ea35f214cc3c70196110c12e8a4a822b0ec4069c477022a0d5a043c0871f2e19fc043c08705323e1a043c08701a6061e37f839a81fb12944af868b090e061a069c65f05323ddc12d831f1cda137c15b8f99087a021c7cd80d31e0e18841368257146e18a407e8a6305e6227a310c4df1f32257c21e868b09fe14b41f290d11f3a1da43b684b90d361ee40b380790cca0af4310465f8532021c7c846178eba1dc439f45b98e421dac30b431f85320c7c7c940d389960b2c06940ab860a02aa18fc2990d050a8689480a68533197c14480870542021c33e8697020e137c2dc826d04ae0adc0a1843d01d636c4734825d146e0a641b1831e8b73257c075868b1cd213fc29685b90e6119b6180869b015506060c082bd0cd91a5e043869581d639ca349c25d0196029c346c6e121ea1d5c3b4873e8d170ed40d18057116a25c41d885ab0ac60b022d1c417138e263c0af80030b460b3233ac3d1076117ae18085ea8cdf19f43418f92810f021c33a866f010e196433ec0eb01f239d233ace6d0cfa196433a4087810e1a267cb867f81d639e2043c0870cef3ddc0758e68810f00f433b80870cd303ac73f40878cee19bc3358677060219fc20b825b00be217c4db8a8d086e13fc33480868cff03ac2a546779f3239b42de8f950cee19f60748f448cef105c736885f0ceb03b47c9467380be1822337c0eb01ea393a335cf870cbf03ac73546598a561d32329c25b03d106be26581ae8c9f110c1308182830b110c0c2464d8f52145622185148167105c0d9836f0165192e07484d2816702cc4db46398f1a0d5a16fc05b03420b7c1f9463581920d5a318c4410081189e0758e8a8c331ac46b44617942e110412e88d30dd118563df912705ad182e25c81388c0b0b5c86985228ad715ac81145f98b86171c7d645f78c163d622fac3db05410d8e12d85428273068c02b86a908c601e409c803105a20d8c042428580b2118c03c82e7050a0b422f4c50f060a1bc22e9c5c11fa916ee2df905a8b6716fc7e6459d81ea134a2cdc7750a5a1e5429e868b06f1165610c895083e707cc4a845938b863cb2189c3131fdd109e0308929109a0d74213888e8af703a475a45798eea14b408c45678ace170c2df90928adf170c79f456b8b8641122b3d06b0b7a41b22afd09b0b7a42522a7c5bd2081153625c848a84f703c413d454b9cf616f473b4543a15e17c2297cdc50b7a3702291c7110e4a1a1228cc0130815135640584d489f73b0c2de8ec689cf16fc35b44e38b864172270c1dd0f32077a26ad02b0b7a409a261c6c70dc912de22086588957039c736418b8c9a062a0cac1951cdd127e2df901c892f1b1c88142cf8882098416787be892b05ec6f1448584ce16ea14bc2970d1111fe2cd8e54860f0c1c78d438387063e9a23cc3f905ad117e7e6844981d63a12166c4a50599057e252815e8583006c160414988ea0522050c39d014102d620b80b48383103c0e0443581d2153a201c0f70a8506de2a6849e8057071c0154083836e020a0aac22902a90e362df8fd48707171483e43138b863fea183c0e71d2d03be0778f1285fb16fc7de42c39f461cf47d242a181ea0e6a144c0f101d638d2114c0f101d638da0e7c5170955066679780e71d71063679080e71d55055678880e71d0502fe29683b50f2902e6256870a806f16fc811402b806e02fc003803d02aa00ac05c818d01f2055205cc19904321f04129800706d608a405c80eb0bd102e614482c3054217040e78d4701723522161c5c11dea3bc405cc43d01710a2607582fc8453001c1b580f90719073e0f681e50e0e073a015c155006e02fc015800700ae00f404482890452193c015805701121f0412983130b32171c2e285c120f241d421e87d70472130c5338f3884530a2402b808904510a2602b8089000e0dac144851900ae02243e0836b0b66094c2e385c120e610f405c864a851317042714155806e02fc015800700ae00f4144808902aa001c183859282ab1f04129836b0b6a05542c685c11a6e415482c81ed087a1382144c037017e001c14440cf890a4092050c4950142125c82740bf806e0e0c3ba8795097214b40158057007a033c05f80890e9a0f84201844908be03ac16181ed086a03c472342c399ee343416180d288bf117c073887c88bf03c471f4449807a00dc201877509721054224845f03da10d4232c0e71e55117e0738d148893340475a81ed086b096c21e83d8882b3ab40738f228807024c14dc0eb05350f864af83b48537171477040bf806e0e0c3ca8775097214b4015829b07c2100c2e380eb1a0607b407880bf1c79100e3ca852d14ea0ed42e380eb01e238f21f0c3e1053700ac01b83830f2a1dd425c852d082a119c14d85c71a5e07b405f8402882b1e542968a75076a0a6c2e3840381ce3c8214dc5c71d5509ee0738eae819f00dc1c1877509721e54296802b00ae00f414d827b0112) (ReplayFast.packedGroup 6 0x148c21e910521a61a8a148c1df12561384148816e8aab16f470f454984560c340e144cb8b7a40e221ac5bd1e7d10a636d86e48757077c4958017843207ac4ca4009802e00221a7c01307550d2e1a7834a874b15842fb40d38b62034a1bec03d07350d662658434851f03cc14743438aaa0e9219bc2590be1014e00880530852019c11d83b9068618042ac833708110a861e980cb0541057e059837d082e000c1dc8923025e057a0cfc25d0b22029c05486110a9215cc1ac8921033d15f62e085c51de515de02885768af715ec7b145778dc216e22b8c0f90e95158e21f86a08ac303d42b042e185c24092254c6ef1b2d11fe3408562886b10d423f42cd895214a450d857f059915b602e86088ad3017c3f74565888e34d22b1c28f1e4d0ace159904a8abb1b74826455b80be06c22a0c0eb1b8114f61e882ae8a7703ac07c8d088a0f110c12e817f0e2513f6274818680c7018c28386f489e3110c1e944eb81ea15b2272c0f50a81132e07a8568896f171c76244ab81f23ba21d0c0f501d603e41d08e5c86cf1a84321836688c712b4876444781da3402213c2012059047e2df8e2a811b110412e815904321c4c046871f07f2058408f882288470044205441d882e1892206c0eb079703e476743a1800e13a41cd438981e203ac71f437f8b7e36421bbc5c51c910dc607880eb1c990cbe21e820082d3068c0b4431f8eea1e5429681a3017e133c26683e109d50c661e58f8e861f16fc81042ff8b7e4092050c493000a028217ec37120590a061808280826b15dc09a42f38b8e3b2a09dc0f71ca902ae21e80aa8013036c004813a855f12bc1d8428f81ce03c47584245855e18f20f1c59f0b521344095418b83c607a20b5c32f040102ee05d88b4822b009473880eb1f1d044602e8114817b18e40b140258d1219bc00a82ff004901f61d0877e804b009400a807d017a05ac6f181111afe062c68e855b00320a220c5c43d078e0f4c26288370eae3e541fc80cd0f9e08ec12987c6822322642008769106e1b5c87a90ab078e12e468e8f77096e439c0c88111057a0914783416b80fa18a420e867c827310041e38836817b02f433f8f90817b01f400a80bd02721f3c033835d04e20a3c3e4816b1f6104e605e807d0c5205ac00a807d0cde04e4272416b9bd23df40458fae8273018411c82bf0a56217c543855d02d604062c28454817b02f403e8025073a16fc6f68f810116062a05ec2fd004901f60128015020210f403e8f9d061e02f46bf8a750f9e347412982f2817b10f420087b30bce0f1c25c8d1d051204e4272407d85120404314866f002a02f403e4317878e065620087ba817b006c21e83db00b22a9c1cd8285034612e4267818304a6058c38a80bc820306543378015004a0c3c7c88101102506560ca82888203016403ac391062a144c28e82df0b62129c2468473020218ec31b841305620bac1bf85df063201d44264195804a19bc0ca83890bf1065600a866f032a0ddc34a4195804a0e740758194804b009400a866f05ff001c272418781660bfc18f40fd88461032012c3170e760f6c00a80fd030e10f402e867d051218a4304841d1f3634747bb82610a2a1e9c3d49105006643ec47480a7004a1f4220ec0eb1cd2022c73e40fd87b6061c1ed866f002a03f414443fd879a11ca18bc317079719bc00a80610796045427243cb85120e2604384e486fb02cc0d8437780c20d361c885130a3a00fc16f432b80c22a3419084170a260b7c2528674822b14ac15f8a8908aa15f424840fd8792257c345828501fa148428b84cd038a0f3408a431f895a1d3435f836f0a3a135c27883ba85ff12b43a686bf06de070428e84cd0389035e0cb823b083e1f3c06b809685cf0f2c85442d985ce118a017c4cb05960f2c01742c38196178a128c427153609444238381063108de00884290dd608ec3e7844710e906c64db8321016b02d40978454829b01841be838904e228620a1c5790b3504663ae83d2802b0054344408b8f7e053428a4015802a19aa043c08b09f900fe253841c802b0a241618107002a1a0c21e83db0cde021c18f8119020e10f41ed803f0736050c07f8f768233378c6f88de101ea0b6408c414383620bfc3108490807f097432d843d0902050c3ba84b9046e43442f390a909420d341fe803e863f196c21e84811f1a379412e81b1092212e411b90d10bce42a4250834d05fe14ec01fc757007e15920d8c3db09fe14b40d882ff07350b0e3418015010e10f4161832b020e10f41bb867d0cca097418f43779be63e747e08f8501fe15c2195c67d09ca18a417c86651afe3e6c44c82fb00890b0e7c68fa71bca0c04161431f9a3a0bce7cd832b07a5005600a828885b31dec1cd4289851212ac78340158cde005453a82d9017e139216cc683087a0f6c16c839b0bea3e743658f7685b3005453a831f0d060b646bf84010c16179a16cc07d00ae068c53a809d087a0f6c09c84b9100e04647c282f30d3619b420084ff12e222d42b18af68233096c3f4407d81d639f200ac31f0d0619bc043801500fa1392081c491091e04641bc85570a7901f60d180570a5a1dd43ca895505b2040c2ac85bf0a7a23442ea8f94802b10f41ed8629002a0e6c1bb80390a1e1cc43b490b307a6346a00ac43d002a13fc1f290d10ed212e485990ab00f20f4c15e86531a35)) (q (ReplayFast.packedGroup 6 0x40d407680e92066050c7ad409f806a027c03b803502b2103407580f503c239620acc40d01d603d41c48ecd1cb202fc2008dbb1dae185476941459362051203bc03500ee027c6c940a181f21d0204fc0eb1ac901de03b8035013e02841ce9031207a3ab420085c3207203b407480e720663d6c79181cf206e096c81d869b02d610dc2c38971017a015c0d1801b0a42034c4ba812508ae2b840db83a315f102860758ed91da60d8c1628ed6813f027c75680ed01d240cc18a8f5a813f10340758ed901e238fc07a8e59010e026e6dd8083841a3b5a03bc035013e3fc201ac07702ce01dc01a80a1010606741358d33080234e412d85e512ee10f469b821902b2026a135c0eb01ea03c46838cf919ee10043ba80bf09721b5c678419d83c2067418e8d00833b07842724083888e01de01a80a100ee13cc041819d1ac216fc2e18d991b3a15e4369419d81d603c41528d671aae1dd405f84b91ae2353404ac2c5058d020e0f082ab03c20a9203bc035014201dc0418095078e16fc0ce857b032a192c757419d8b860f1c1ce87750f2a12e4249850d0ea61d3c1d3840109f215e48224123853e076204ac39d0a52286c1c384b9000614342df875d0baa040c82a4083878e16fc04a80eb01ea170c04183c70eea1e5429684b9092614343a9874f074e100476e82d51dc1025629481e10b8603ac07a83591cbe398c222819c80ef00d405080771d2e16fc2e18ff71ff615e41204077878e048c03b8401106e03ac078818b1b6a02fc71c407781d63a7201ac077006a059c22380951a7e34cc2008d3904b610f40b58d3c812b03ac6898d0706021004686825b087a1f6201ac077006a09ac04a42ab8da63582152c0eb01ea3562135c26b1b4236546cd825b087a0f4c08c87570d8e1dac06682090cc60f92135c0eb1ae6359c6b6825b087a0e7c2f8409589e600d61a683c700ee00d404a826b01d2134c20087bb1ec509ae75d8eaf1caa100433d87710d8e128a04ac0eb078e03d4041c4d308021eec73040358b7e0d341e38077014202541b985c301ce0a9420088370f761ecc21b8439087641740e7839d1e56328470781a300361aa40b18357076a0494146894f006a06dc1358adf13460d1c24e849b01050a961e390491922411479281cf2086096c3088e090346006c1da812509fe148425c84cd0a1a01a482381c50eae1d643ae82c90d361f7c22c80cd054a43ec30682f70c920aac4964095878e03ac0788095080220dc3dd87b3086e3bec7238dc302c6094c2a182c51df10fae2e18ef6812b3b9472083011dbe096c30882091b7a1c7c0d1801b21660254092434d878e01dc1a68ff308021eec7fc434d878e03ac74e84010f763a8a0b3cced01d633ba03bc3eb00ee02840b38d01062a0c760748d1882cf139407580f11a2633dc0438cf1041a344203bc0a100ee059c6b083150da5059e07580f5062a356203bc3eb014216fc2d6831506b2170c03b80e91ec23d947b1825b0c22375c02d834c80ef3aec72a84a3063a1c8c75c81671d6a061403b8db709fe016c1c845f98c46375a251cebb1caa128c75a45ad81d603d418a85499cce0c0473282c521623982279cd8d08ef03ac6af44479a4e0fce0758cfe87d7048c050424181d23d4a0c5c0eb01ea394a091c1231d2e03a418a8f52824703ac07a83151ca50286050812307d634d2091c0a1024303e422340a18242062c1e380a1024603ac1f98d9682470f1c6b485f91db5028612080eb01d23d7c2df81230142412a120ceb10b7e03d47738e5d0246124c002873683170f1c090824101f203b409e818b1ac1090607c80ed0806048c2df80a11d65048e1e385ad0c4a10dc1fc83d323320e9a090c35b024609046cb8d35078e04841f9d03f08021eec82641219b2e34d482985bf2096190c23f9051209a096c34d86111c160fcc21b812107a50fce02f866507e50906091835b01d603d472e8eef060203c47218d091dda08341628dbf04821c7c104825b1dd1048e07c835b01da358468083c702460dce757818b88021eec75a4183817a11dc1ab41239ac234040798e3b1d76100c2a4805f1b6e006c0d185bf1d663ae475a84c104b6062c0c182bd086e01e409183f309e60dca120d0b3215609041e94665882202f2329c4030c7318e4321ceb101d23d7a31cc0eb01ea3972318c3c70bf310043dd8ee88a930964150c2a108863ad21adc35b07bf03e41ef450f9e5a06bc83044718a2a40b2176c05d0462207a10bc2350085031e02c832d042d021602c80c7010a11c41764217842e152410943a9860a143c368427fa046185c7f740af8bf20ea43d080af04fd18a6291843d114d01b603685228c433fbc8038e0112264022163c259058d185e291910521a61d22308c4430541005e0ee801703bd182e11e81da8bf31e8413f8a51032d17de0d1801b024501f621e8523220a434c03e83be8bc7032c12c85230882178a0a7c5f7029e42122fbc25b0a4600cc2aa8e1d1a8218c46d345558dc615522fac5bd2095175636390fb0d0910a630b90fb0d8e10a408245b9a12216f48474461a1f61b1c23084528b130f041df84b9086e16222b9c573201d132e26590348a9f153c82245a9845607d44c8459f8d8e185a2cdcd33068a36522c2c6a909a515fe87d8616850342b41404573a06a3874844820d210d156687d810489c3) (ReplayFast.packedGroup 6 0x396400c9165013504862b8803501bf03c406f800b01d6103403e80f9021718e4721801922ea3b6a06fc0f90ec900d606f8035021634bc0098d271a62053c0908d350816088c69984e11a71053e06f810b1a6200d469780131a02349c0908d3501d2039c2058d191a2a1aa467a84291a66067402f410b81be0fcc08580df006a056404a80130816088c00980eb01ea03c46828d0719f233dc214831f19e1042e06f83f3006a037c0a7801302b203ac07a80f10816341467c8cf702161aa4683842919e1056606f853a829f03ac68141018c72059c72140ff8816088a06fc15901be040407f8013029e088c0c9834706b5064e13c81c6829f040406f8159029e0d6c7f98e971b1a3fc418380e91ea60c7c3ba8dff0972032c21f869d0eae1b840c9414f81fe004c08080df02b205bc0a782910526153c13d834b1e49053e0b7801320621054112831f0696053a149c01307c90a46009836309c215ec75a831f08c905be009813d004e10a416440ff8202037c0ac80351d56364407f902301da40940f083a481ff3fbc810816f1c0a0c7421f902701fe3d640a180ce82df0e94067831f0319040606f8159006a0254009810102de088c0e380f901d60cc423d42238b460b344c741c7882e26641dc84b5076616ac8a4845507dd05be080803501be02540098553025b03e407580f10d2e390a080c03501be025408080eb02de0d6c0c58db51d361dd425c8ea7058a04b20b7c01302de0b0c766416f80260b0c6dd8d650bc63b4a080c03501be025400980f901d603d407881c702021aa431c84d31cb2185c730410181e203ac009834c812b03ac04a8e9881bf056401a80df021604040b7819d04460d6c74b805f0481088e0b78013068e017c2fc83ab076e243c0f5899522260c0c11184f680bf0dbc009805f0521067600985690806057c31c416f8026027402d869705920b1c1ba83588203033c0c683a5010e135402f852b150e0fdc42f81011169042e01a80eb01ea03c40bf801302160d6c0c581c706de14ac02f856902dd042e01a817f01ea03ac0ce810b110200d40bf819d01d603d40858293002603e402f831106620dd61b782918a5605be14883b7125e0d3c0b743318b7a3b9a188c0eb1dfe083477e429381d614ba135c39f1da9042e009841707ba15a408583c51cc236bc72c821909b9067600980f101ea03ac02d8697066e0b1c1ba417f81e203ac07c85611d323b0476583111c79037e01a80df02fe3fbc74b8d8d1fe20c1c7f9801301d23d4c3548dff019610fc34681939202029a0bfc0eb01e2062c74c8d5f1d3638e474e80130d5236d4065843f0d1a029c1308ea281bf056401a817f033a09ac14983a301be153c0be84290325037e0bf8293006a067413583df1b2a382419882590196037c12b826d0b0e20fa1fdcead085236da1efc17f033a00d4135829307be0f9627084291c1d0f7e0bf8293033a381c6c985e3206d0e8e822903908523842149c035033a09ac149836384f63abc79280e90b090a4e149822509c215ea112c2251eb50a4e354841509c20a4c0738eb485271aa4795426b9b2206341d290230d5238142f19028833b00d40099021205e36440c683a5204606741498e05019610fc053803320521e9c238419da05a40bc810902904b60cbc26d87a7057a4414135417f806a06741b1817e873f16f476843758b7a39121b1c0eb06c60dd4161c3871dbe359c6de825b0a46110c161438789c210a46e143759b76020e0418ed886e73b846e284291da90d8e07a80eb06c6134c72c84e11cc10d8e07880eb0d520d361c48e4109c2391a19bce490d52398a0bfc0f101d6158475f8d631d7a3b2c71e86a91b72096419b80cb087e05fa0cec0eb006a004c0ce42d3858e44b2147c0e91ec909ae03c84b9215240a20e3c26b1c7105660ac81c70026102c1ad828f068e03e407580a10c72390c77386a9044636fc16982c51dd90d1e01384a900260b24065834701da3acc11185071d690d1e00982c92096088c283904c848b0dd41bd8826838f056401a81c7074a0d1c81380cf031a07841229022868f025415541c782b200d41d281c7204e033c0c68245062a408a122cfef1b220c7412286a8863b3fbc14986bb1c0909160008003076a068c27f81250de206dc17a816914ce1b0c12241c781f203ac07882ab1d863b2c6b18ebd1c7a3b042f587250c56434c0e38ebf0623021c17bcdb9041a3b220e3c4070d42158c28584370c6a36e20acc159038e004c205835b004e0b2404e8429027a15a432942c988fe0b2407684030d5236da164c47f0c721aa470541c782b200d40e38687019e0e9429683790ee9071e0ac80351fde4084817818d074a071c3548e05205240b42ea864c838f0e94067902f1b22321464490210bc2187c0e38003205240b417e83112046096c21e84a10b9205ac26384bd07f610143bb4159806a056407c80eb01e20aac04a801306a6103431c8e43083a1aa476d84291b7d025607880eb01f2158475e8e3d1d8202fc0f087751b723afc25c80951d910b1e20b826e82b300d40ac82ab87be03ac28c8e9884d71aa47294159806a056428c80eb033b3b2c7628ec9058a0d8a0b3c6a91b7d056601a840d01f203ac0788ec10c72390c00986a91b7e15a42148eda813f000c1c3407781da34d201ac03500ee027c756839d0b7e)))) (q (q (q (ReplayFast.packedGroup 6 0x24a4426835d04e2018416384e90b8605e205dc52b10be02ec15f417981d62134494835d097601840e882fd01ce3c8404381891eb205e40ba84130672256c316891482d305a407585f482d303ac0b441d580c2027c29480ff138e2a241fa834306f212220b4c01d008213541748277037a16f40b441d180c20b4c6c841bd8a56233c245404b81d6413a020c0410906012c02085c301d6033a06cc00b0515012e020848301d6010414e8013003a225c329404181d60102024c013008607ec46583d5009608c406c8048828f004c1084041803a010418584d5003a010411986ab069e288c0de82b4808300740208147051e41146ce902b2072135444b800b1a760f1c0ca905c828f010413c8041028e170c1d2414780820a4400e81d5046a01741098253000e08e40208207049e0fe42008a31149240a40a384090c2610f42ab854d03a1093e2e1822da05240bc21e877f0ed2058421341d589aa010600e80130082075444b828e83ab010481c8d9d208a004c00e9057080e417421e877f0f76039c07487691e5a3d9487a90ab033a0174708860904c21f440ea8d3a8083004c00e8041042308d41aa834f02fb289c10882b4808305f4009801d0b7a41046cc9055087a039c0748f291ec2067402e8e0d0c121a3413080411a6d067602c90bc82d303a47b040918f3a36da00ec01d012202bc01a801f02d2067475b81a58b863aaa0cec01d012202bc01a800b0f3a039c0ce801f0b26232c0fd80430032288406c836c833b007404880af006a05a4005801f009d05a6057805e8123024400f819d003a01540b48192833b03ac048c4d5003a024402a8169883209ba0a0c0fd022e018a048c1f909a9013e0c6806f07490076027801d033a03ac027801d0625013e00e824f021e44d4075824f021e44ec00ec24f001e09ac00e81a5120a0344123814105d60ad419e804f02d207ec04880f500a2134a0b4c00f1d5e09ec0748f2509a6014417c8090809f241406882eb056a0ccc19e804f0ad603c411680f509a605a42b7422d9e6605a42ce41a5803a09ac2b3418b81d603e476d410b803617ba00ec24f021e0074085824e803b09ac161801d01f216e200ec2c304d6093c0078393031603d4269822d0e12014416d80fd0756096400e81c50abe0a7c21981a50a4223920c5c2c304d6093c4af80f103150b0e135854e8583170c760409d813a0a9607c8082853b16f4076904a85270274164410b932e010c085811684d7093c135890501a2091c17582b50b9e0cfc2fe426b849e0a4c075819301d6003c078818112be09ac214852e85270a4c75985bd1d6d0a4e14984d4852b381479086a907490a4e265824f001e10a407382930b7a0e8c4af8f2c852738344af8f28849f093c00f8ffb006a017c2e18fee849f093c00f8035208a017c13cc5c32045093e01a801f0016093c13c827f2072017c148427f89c201b4200827f019d0a462e1902084f3007c01a805f09c640a2127c0350016007c6c9805f1b22093603e8d9a844b03ac09e422390c63d6a103c5c31b2107e602f803483e710fc12640df844a03ac06f41e194820b920e3c00f0c1506de0fc81d8833b3a942e18e988327139c27d418b886a3cf20c0ce450b7a39220b3c01b076a068c0db812482b70af43d14047808e006402541599dee343c18b8ee0829f070c12181f2826f12e4250412187d63b12085c0190f79025600f803500160254080c47f00de194a04ac03500be007c0138035019e002c09e807d0ab9020e07580f10201017e0da81fb0086232c1ea870b076e093c3198294803f007c0c5808300be0e7400f80eb055644d2041c035036a017e00f80350016017c03784ed06b501be00c917480bf007c01a800b10c60d2400f8477003e03ac74e8db508023a8c30a8ea6803f020c03780350016007c02f80ff09d5011e0da800b03f6010c1ea8a2102b6011a02fc01f00de00d407880f901d6017a00fc08300de00d4078809501d6037c27580f50016134c7198429003e02e46d78e5f0b7a0cda06fc0f51cb1025601a800b00de03c404180eb012a03e41e480df01720dcc08584290b7a04dc720410b801636f46d684e10032007c6e382dd1b81037e00581010852042a04ac00b01e23b3471f80190d52103400f80b91dae3b442aa82dc810701bc01a808301f203ac07a8639017201bc01a81b51101020e037803501f203ac07883c90106017e1e4800b07b615a408580b900bd020e075806f006a002c04a808301e203ac00584291dca390476f83010032060204acdbb070e36f2037c06f012a00d4005806f029e03c407a80eb0086086406f815901d604841524159801605640b3879d143607846d784b9075a39820b3c4d30b7e050c76e41598802185c7308e470eea1aa425c86d71b85053e07a80eb081a0e246b28e59017e07846dd8ecd0802181476941219ada078403e8d6681370514449406f80de00d400580eb01e20a946b98d570d5235341068d7080df048401a800b00de03ac07883a51d9638f435482f680df00d400580eb01ea026c03783711cce00648ba8ee500fa3bea037c30101ea03ac01a80f10086232c10c829f040e1c8c399829d058a01bc77183151cc901be0218219040e1c94869862b03f6002c200807d01f644c40378e47086e032400c80471cca371c1eb82c0813703d407583891db2) (ReplayFast.packedGroup 6 0x3d6c2bb870c80970074007840b061d002600c838b0032012c0368043048e00241778043048e003c03f80ed2096382c1ff818080ff07ec00788e7078a0252004c043048e0bbc007801d0e3207ec00480430432039c03f86e50d8e01da004c10b001101b6025801900da0d6c00780ed1a6a0f1c04ac6290ab901b6025801900da349c1e380951e36042c6ff84c51fee03440f5807b1ff1025669383c705de03440f58ff9143a10f4320406d8096006400780e701d20254085806d01a207ac2c380c3011e04642ac8e0e818733d403d8d3880db003c03683c70c520b8c12c807721f61b1c7b186e50e120864229406d99ea34dc14383ff00d9025668a83c70c523caa03fc5f905f23732025c01900963fbc067800f01ce0e9414a870904b201fa025c01900960106007804080ff118403bc43f0eba1dc4396869c80db10fc086404b82de0d6a00cc019035a03ac03b806d0096006400e90210b7e40d404d80951fe101de075806d0032012c03b814301d23d6a03bc01900960882036c01900da03ac013406d81d6012c00c806d00fe00746c9903d206e100406182352076010c34d8d3101d23d6c02e8239042a084c18684bb082a01dc703858704da09c4065828d10cd01de196816700ed030e7f880350016010c30282191c0e0ea4111407f81d64082036c04b003203ac110402d848619740a7401981d600640169043009601fc03640bd855a06da03fc225003a039c792864b046a010c69990231b2a017411c821304a618447048167018e01de15686570c7501b60169041009600b401b4019805a410c01a8ff3001603a42ea852304b6134c073875d0066218c7928e090b0e00641df80a703f6165a016c0eb005a012c00e807f00da08d404d8149017a010c2ae8195078e01da05ec07f005a01b400e804b0136052420082a9046a010c05e81950bce0f1c07380e90972346468a8491024a01740b28214817b00b4036804b00fe007404d8149046a010c2008d3901d2039c1e38f631e561ecc21b858706ae030c05e4149846a366c6d0843d008633bc1e987570ed6033401c8d7700ba084c129832f1b3d01b60c98035001601fc0a48401009600b40c7814301d23d8c0368f52831f00d4005807f029210040218219031e1dfc03680e90ed23ffc1838f531ffa058435485151bfd063e7fc80e91ec6218c2c38e0f12021c5a0a4c035001609346c6409b846a00140a4809a830310fc12c810d821a1b6c38b407f8096033c0258d91005a00748148181046a05241d2805d112e08e40e782150426002c0c7830d04a608b41fc8a49044e0bf425d807e8303364401a8fef001609fa0a4c23510f610c44a98892805b03ac076804b0302052407380e9005a409c27c8f291ec2017482a87bb078e34dc0058538805b012c17f804b034a012c217818101ce1d84016800b000216fc814818d0bce12e42468491024a059c27f81910dbe3812016c1a50ec216fc00e81cf00ba40a40c68295087a067403d826105da09b40f58a59031e0774381802d03b5060602580350016052407481811fee13e47b088631c1a10fc086825903d6165438b41a58b7e0e920c0c04b0292060401a4193812a0d6a0c0c00b030207cc1c2418181ce16fc14a414986fe3662025c0ed01d607e4025801d002605240b4c8970816194a0a4c40b2095049e82581d71c19012e075804a81ab18cc2ef40bb83ee1c0a025c049004e1784009801d01aa02ec024822501da004c69a904d087a012c16441218ca615b423f40d583f6232c08b870b07aa18cc0a485de817712a4024c0130083102c00ec04107160072020c049008205a40908eb708f60104024819300823adc00e8235125202ec06a4121809204840b481a4824301240b4801d00820484160809f024e0752090c041009205a4160804902d200740308041032608d4494884d0176094c4478413067207642fe81eb0c26079438680cd0b86048476582491d91046e08d800b1252213451287f503bd05a600e804102d23adc23d827705d206f406a4169803a0184163804102d216f40bcc0f91d6505a600e827700c20b1c17480410b7a3b9c75981bd02b303d472f404982b2010400e81d102b201040b48eb7009211ea0acc169008235bc76a817902b23b1a0bcc169008200740bc81471de505e60098169008235bc6878ed51dc23adc00e85e101e206040ce8dc5087e032c34680a704c23bda0b4c169008200740e8817902d2010407c85bd036a3aca024c049003905e60b48041003a05e40e8c217032505e60b485bd008200740da80491dcd05a60b48179034b010407c81a482f303e40098041003a03dc72a85bd112e3aca0b4c04102d2074402081790b863afa0bcc04102f200740c981210b863b24078856103120b141678e3d04720b9c6dc84b9018e0b6403c42079d860c5c77841d18b863af20c4cec10ac2001c765417d8b7e358a0b4c169069e0074355801302f905a6020801d046a05a40c941799d5e358475a8d01062e3aaa0b4c01d046a010400985bd1dba342c6b58ef11da23acc21e80f11c8a06746e0804b8d1a23da020c01d071603b40b4804b003a01040bc8235125202ec074851082f305e4075880a82f303ac0bc40bb80c202ec08841798082007481582e904ee06f41474169803a01040308169058e05e42e182ba82f300742d48041046a)) (q (ReplayFast.packedGroup 6 0x1d5c39086e5054900d60198019001e027400b4033803a002400c8463002e0e2c47e817e802f005c0148027019e007400c806d0702002402a800f083243b4481842b01fa12c446f8063078a071407182a722aa10dc10c83bf0eae1c8437282c8805300640078292802f002400c800f003a118c810902904b640b40148e05002e252c22185231e42441401988fd078602a417e84b90322054c0ad848c8053002400c801d08c6042c0c6401f80120064057807e803300a4004801f003208d442682f51252094c00e811b04fa02f4020806f006a053419281d9053e10cc76b8ef91ae234443088dc6806b007c004801d003208d4494884d017a00d419683090ca501060758029803a002400c801f006a08d44948253023609f403080411ac23ab47588eab1a020f1c75c84c100d211a407b8e5500520a846db404180320074004801f006a08d449482530236012c02780ed0081013e00f8009003208d4494884d06ba007405e82d1006a094c08d827d00c20aa4132832d04be06fc0bb8309146217f40f585d908361044309863f152e12cc2a385a10252039421b81e50e1a0334307845a809700740048019003e00d411a827d019d01068198d971a6a41343088e0a806b08d4426806109d20c5444784130d2214d40bb401f803e002401a800b00823ab4080801d003200d401680091d72012c294804880970c5472a8e9700163aec75a81850121010600c801d0082002401a802d009214a40058100809323441b08a84808300d4005800900820402016c00b017600b2020c035001600240208241006a0024005804101d2037c2bd879d1ece3da42ea825b0bf21a6c3d4858e803300640048049009603e4773831502b1012600c86470091012e2df80498032002402780490012007402f8277081e012a02fc0490032007c02f8eaa80930064024806f8012013e75580f91d820c541d24049801200d4024801c8053068c1a0808508de031c10580bc803303ac02780290031013e0048315005203a41d2831509b100a600e800900520126024827d04ee098c118822b00261c640e1806f009e194a037c40f0489013e29281a9061a05b2024c01301fe061a014c0350012002c0808009006a002c0fc8029008203a426c404180de13b2014c0350016013c004c00900923abc0c5800900923b340208eaf00fa007c0878ebf01a207ec68383c703d6091c0078e9d1dbe096c49680f500521c4426980c9220a1d448aa850d07f212e43c083a680fb00240248ecd1d5e010400e8235017a3b8c07a818b09a6001c11c80c71dca36f40458ede8093020c04a800900820124087830b001e0314255840d00fa0d6a041c0410092091c068801d0106173c43940838012010404a8049048e010c06881eb021e0c2c04780f10106026c74d8ed30602430204dc00f0136042c0508ea71d460b3c6da40a180fa0c048898dc2813738e403e8e468107020c75e408f9db23b2c7548efb011e344a04ac00900820124123804301a207ac087830b1d5a3a5c7558d01011e3ad2041c0831d3101260208009003a012406180d50136025476c8ed71da60b3c0868dba812b002402080c3046a010c024801d01aa046409180f9014214ec3188094824708d405e842d00b2084c132832d04be06fc0bb8a310bfa05142ec863e8233002402080c3046a010c024801d01aa043408c80f5024a000c109821504a60d7413882f503ea048c2194125808200243cb889703d636bc03d8e60823335c47648d11062e3be2086c235017a10b402c821304ca0cb40df897b02ed035602080c3003a004c0b440c3803e01260208009003a35847568049046a030c755840101aa1ecc1e380431a01035621e8eb48187004c205889702763ac2024c0091d5a358474b803500be010c7558219080225dc75a4041801201040248ebf001201043d2404980120104757801d0a32062a020c009009201040618ec31da203541c58ea081ab003c03e8ef08187010400480c30082012400480d50b7e0e2c74c40d58bca16fc76240839d960c040788e3d021636e424b807680830124020800901060e2c1e5800f073a007415284290555020e00e8049001e102a024c041001201240418d6b1da2007c7618401040e3bc4685800b03363bd430a8dc0810701240418009008216fc062c0f91d81020e02480090106030e2df8ebc810712040208009003e05f4041800b033616fc04acec503123b240458db88107101c00f85bf01e21204762856103123b2471e85e7011612e46dc8167091901260208009003a004c024840b00ff03e477340498092010400480f9002635a42038eed01061854774404180123acc2d7804100120124758807f07163a5a03fc01307f603dc72a86a908a101060048ead00123ae47598d61080e004c00e840b1d6213042f38eb4806f1ea43e9860d0cce184c33c401981da0b82004c009035a03ac00c803700120104087902306163fcc06881eb03f634cc82180c5125a3c94388810b220a161c1e940418012411a01bc0eb001208940049041006e010400c406d801e1c6411e81c703be07d4141404b808607ec465870b07aa1d5406a400981d6002400c804b0032003c119881903d601b481b8e070b0e1f4413083290e220324869847910e901b608584148097009c7f884150216381c025903501a207ac81b80e9125a) (ReplayFast.packedGroup 6 0x1ae00f865b030d007e035801f1fce061c04b84df1fd901ae00f807706a612b43ca806b00fa02041e285a5075e0e6c27f8423012e075c039408181760fe404040bb80d601f403b8353095a1e5439586bf0e9a1ab400884b909fe0e6c04b8073087e0472040c06b00fa02ec41b80811fc902ee03b8096810301dc04b806b00fa01dc1a984ad0f2a0b5c3b490b30e9a1234211851909fe12e41cd83bd00e501de256898e80d7108c256874d091a10c41fe806a80e73f8c6c48e870c3a3dea035c40b002606cc2a984ad076210c41a98081072a1d3409880c10f2a094c1fc84ff07360454035809701360f8c3b886c7040a01ca00fc00900ee007c81e801f01d63b6200fc01d084612b405d875d003e1afc0f783b0803f12b400f8033091e10843f986be80670f4432a83b10c6e00cc31d401f895a02ec3ae848f030e123425c83c1078a0ec453f85b1095a02ec3ae848f030e123425c83c107860f141d885330ec6007c2e081b88177002405c80bb017a19a487d81ed132603ac78040bd81d6344a05dc0b9001e007405d8d2d09fa352c26f8d42817743ec0f681e720ca0b2c2e08f31009e416a05ac00f1f9d02ce01580a08163171433b40198b460062054c5bd013902862e2809c813f170c04e4039807243540b9409d9d2203ac7ec401982be105c1b78369034e07141e880188137177410f853e812f3f440758e88812b02547f084411fc90256221843f1fd1024628f808f8c4e3f4a041c571019d012615282c8805b0124016407f9b8a03ac708407d80f201ee6d980eb1be901e6004807780560452039c0e91d0101be0c5813c80db027c07f4019882e006201ec009007901ae1cd83a1107101a64af803480c70834007405f887a263202acfe50e263f1a027c4ad091a1d34266804f08421fca027c3b1079a1734239868f0bf5012e03089b70642168c059832b016901063e7869f083e065c3d08551012e035c06d80b0801f003c2e380091f1e003c2e38009004900c603c803109721dcc1ab400f8012003c08a80411c0a408402580cf005640bc18a902d1eb20614814404b801e01047028009022a00ac8179021204640a402585092049012e03d80770392130a020c04b004e012c0278009022a010421180b91b260d14698404f8096002441a811480970104004800f022a00ac2e0804b00aa0fa4027818708fe194c2548673068a1592027c04b0012003c08a85c100aa00ac2ad8009056e003c08a8041009e096401581ff0572095c2e28a3520c60c147b240559d6603b4074904b1ec21964089404b8012003c08a8041009e09640ff804b00aa017c09e843f04ae09b42ae8a3700c608740e484a9020a00442bf406383fe002426e85cb078a2a2c19d86eb071e092a02fc1d7084602e42cd4055801e01040048115009e09640ff82b704ae09b42c38a36809f072c0e689948097002408a85c120823acc0768127022501060078db70082012c00481150b823834059817a8083003c6db8e071c120104025c0ed1c15010602084df1c1d01060048494801f003c02080cf004e012c084804f209a34d40f6806b1b2e13d42c6404b8096013e23f895f0ca6157407684a9079201cc680404b805640fc826905304b610f44578f5f079211fc69a895f03da01ac6cb40418012003c33740358036068c0f18971026a14c2007c009001e00d481690211f1a00ac8178041205206bc7908087074901060048f8d005640bc816902320520bf412d81af09b602ac2508f21057a08fc1cd4035801200d401e8186806b1d3435f8575095a102c0048115005600d429b85330aa2174431b4035895a073c00f83d10caa16c415786370c762354019c6910be6268417585de8053016c16f85130355007e2ba81c509ae034c1f6400f8012121400f805b0052002401e81130b8a105c546906320c2217c27f800f04aa3d92014c0090631007e00e802b0012007c1e4839b001e17148319045207202ac830401f803a00ac00f895f0b8a418c82e850f2071007e00e85c520ba36740398d3a803b002408a4019894a0ec200bc0151f3d003e004836502290026007801907160d6c004801911fa00a400e80090032003c1c580af10b2002400c838b001e00a400e801f015e005c2df8e03203e022c80d40178052005c00ec01d0012006400f8463001e0e2c80090090c423804803808b0972286c805401f803a002400c8463001e0e2c05781ba802f002400c838b001e02bc24f400f8066003c00b85bf01d6007a019c00f002e002400c80af0b7e0aca007c019001223f401980090052005c00c838b015e003c2df8572801f002400c80af001e00d40e980410096148c2df80eb220a13c4685404b8012006405785bf0a8101060048019015e16fc0758ef0806b002400c800f006a12fc2918359220a14ac38d8156806b002400c80af006a16fc84f820d213900d60048019015e047a019c009003223f400c80090052005c057884f001200cc00c80af001e00d40e982e30a4616fc88284f11a6d00d60048019015e00d40cc403380120064057814a8053002400c80330052003c0964029806600a201ac2f10012006405781af0b7500ce00c800902160c541ac4017802e00cc01a8571081a0064007801d0012015420c90ed0962050446f806d070203f4071915504320dec15385830a4a06a448183c50b12))) (q (q (ReplayFast.packedGroup 6 0x17fc317822f0bbe07f40f0812908fd0086003805d00c200f400481b1010e17142e382970042099c1c1808b20f5021e003803d00c201740d88598803b0074003405d800e00d402e80eb001216d408a406f81d600d202ec007006a0024012805d01d6198202ec03501d601740088041000e00242c6802480bb01040038009004a00d42e280eb01d2039c8278f65010e3cb2020c0ed006b001c004811500ba17040bc80070012045402e80350b8e03e47554035806a01844db843700ba01bc07985b7000e01040238009022a024475a8d611c763ae468084c103da09d432983d91b6e068c1298084812303e402e406f808e009a01ac035008e01ba02ec035008e3b6c0308007001204540158eef1dd23bb475882c50b82171c7738ec10b6e26dc7678d09086e024404581ed01ea390c6df845d00ba3972048c02b1dde00bc2e085c7086e3b9c4db8ec0806b011c0038009022a024477480071dda00ac7778ecf087a00bc72183db0b82171c7738ec11d62022c5538dbf1cba016404c8089006902460038009022a024404a80f91d7209cc7564095800e00ac07c8eba81233b4c77c8007001204540158efb07b6011c1078dc300b2171c762808901ee03cc1cd80691c8d011e0038009022a171c04880471d91024602380070012045425b80950122011c003800900ee3af47558ebf058a022c21e82e701ea36e401784b907360a1471e4095808e001c004811500560bca048c007001204542e38091008e3aaa048c061008e01dc1c8852b01ea395a03bc0070012014e2e38114808f001c0048115002205c400880070012045402380b7000e002408a801100a600340ff805f1a1e3b5477e81ed04ea029c03f8ee1087a112c7248eb701ea0b141cd805d08b9017e00380090b8a045202ec4b90509014e0238011000e002408a802b00a6066c08b83f900ba001c0048111029a012c128405d8056171477f8ed51dc201fc77e80fb05f61452029c0470022001c004811503fe17140538d0f1daa35bc77081ed087a09d477e807f0896067472440478022001c00481150056014c04a4007800e011c28f8e8a808f03b40608007808e001c7eb8499000f001c06380b1013a00442244007818e16fc06180c5000e171c33b80c70122025c21e80a900ba08d406c821304a601dc200877f00be1da40b082011a4901de1858076818f031c33b80b1013a004428140c7816202740088fcd018a017406380d90719031e68f80c70b7e0c2c7ea40c78122025c1e381951b0d03164288544816302c42e1845f0c3e051c2de844e818703ac7464091812205544288545010f021c08840c181d63f4a05cc01b017202f67a880bb81d23a1205cc01b0172345c09c8d74817303a467e83c7106e10046ae40b38406003a04cc0590131009e2068026815b00241be40ab8012025a038c07107c502a674a80eb1fb9029e0088ea50096025204dc0111d4902660568098812b15f42a54047808e3a1a046c0110141011e0758fce8037006c046851e8037011c00d808d1fa5006e00d808d801200ac023866e810300240078f868037006c07c8081013e0b5431340818a5a03e4313401b8036112203bc0eb1ab9011e0a1801b8036011c01580770cdd006e28f8081013a0dac00284af00ee107404b8fd31fd63f2404680f100f63c5c02b81a300360f84304812b0a4e0fc2040c5c5008e045203bc047002202cc08a404780ee0024023407780120242039c6010bfa11d42c0406b801201ac0048e8280d716fc742806b01f23a2a035c00900cb0044054404f808e004404e85bd1d19011e008809d0b8a0454009834b02a900ce21e8692803f004c7e78fc302aa007c7ee8fd7006601ec3548f4f01563f6a019cfcf1fae10f47e1801307b6097434686e3014e3f540878d87008e032c68f401f9fae007c86991051f9e004c21e87050efd007e7418155020e3f0c7e780130e4a1e9c7eb843d01d23d3c3ba86a9097201ec2f385910e261a342f6819e80231464032806b006600440278fd08023004403586bf003e196c25680730a660a8c247407380ca00441fc86bf0066108c05c874d09fe0f8c3b386d900e613343f9842101a6045403b8d871a3e01ec04d86c080ef0194019800f1fe2075c6ff4073860e003c0aa40658a32108c019806507ce019400886bf0066133c2668763038a108408a80eb0c89019600883f900d61afc00f830100e6133c266874d0ec6071427f8421022a03ac03286d101c101ce00f830100220fe4035828901d603c43a68e411aae13fc37340118d7e12b41d8874d0e560044356806b0066007c1e684730aa2073c53d86370c7a0e6c2eb8a8b0c0603d403980971faa3f0c2f48d8680e7003c303404f801e3fca019c06b0d7e12b401985db009d00ce00f865b09de13340198532809f01cc3b1804f003e196c0d984d7072e0714304842108d61d3428c815d030619dc03d809703ae02546c48fe306ce3482039c4b9009e12b43a686ad076213fc2ba84ef00d60f3404b81c50a2e0e6c06f80f521a23f5a027c009036612b4040848d099e01ac027807314f601da027c081009e12b424684cd099e002400f865b0366073c0e283bb079a195c1d889b500ef18f403b82b081030d64019c4ad039e1964205874d091a15d426b85b109de0ec401988d480ef0cec199821480e7007c32d84c90e99) (ReplayFast.packedGroup 5 0x6c03e84b90b7e011c36b40338062004c02b802f001201ec001803100260144017800901d610fc7478d5d0152097420083010fb1000e018801300ae000c01e802f001203ac0558e851d1e01ec02780a90602167c3744013807a00c4017800901d600740558e931d0201ac227801b01520c040258d5d006e3a1400986090d5233f403d80331d1d012e004801b01520074740810b00f6197c74740378012006c054801d1d0202ac6ae84011d1e10f432f816b0b8601ec12980370139011e76184011ad500f618a803181ea00c2017c0f5005e00c6075801d1ca639440568548805f03ac017805d1ce100be0758031005e171c02c40318062094c07880eb003a00f473485c50b8e02740088f13014600de0e7803f02c61b2401b88a4807b00c412d8031003a0054075801d0b8e05c400880a4806303ac023803119f617142e38d0f0022340a018c04b01d600740188011007a0be4026821b0056004407585c71d96358c10e80b300220d4201ec0f101d6037471a403181e203ac01883771c6900c6075801d00620544735403185f2012c075805f10c602fc01e830104121c7c85990ab03d20af401885f680bf03ac08a80790b8e171401e8ec700fe0c04339800d2206167c7704047809603ac08a831b00561c3439085c700b2011c10440598b8a007474c801d0135013600e8014809703ac73480eb011a1402023c30101520c040758009007a004476c8ecb003a171c00a403d80123bfc2e28e7e806f133c0994035803a02d47f8402f8cd60076037802f00be004482e8007003a00ac02f802f0022418c01b804d006a00f48304037808e017c01b807e808f012c07580468097011c0038009006a0f6c074839b00b2017c026804b003a00ac017801101123cb4831905d0346257c8308085050a1a6c1298136809b013400e805d8b8a171c75e80111da90136075801d009a0044233404d906a0072025c0e7008d00d60108035006f00440174035803a024c14d801c805f00742e3802f006a03ac814402f806a03b400e85c700de40940109021000e007401582fd000e00ac8179023087a40b40178f2104ce0e940e78037007a381414289710972013201ec261089a1ca432740378cc2001c015902f0f9e019c11d850504a60bd4697831b21f600da010c0070012045401a806f007a00842e2847c80430174010804b00c201d420b853c80eb00f40f840618a36068416f85250731012e329803d800e01740108061007a002403a805d009601bc1334021804200d4037808701da194408885c70749021e003805d029a0184004804b0b6e26dc19084170fde115400085b1025e070423684d10bf6)) (q (ReplayFast.packedGroup 4 0x1e7443180ab00723d3a009c4dd0a0e0f1406490f302a900460088017003a02047e68005002a170c04e80a90032004c03d829909e2361c3ab80af019a02ac0228fda8027005c00e808102aa004400b801d01023f341e38015021600fc6c38195012e016c00983908033005c00e80811f85005e008801d002e000c00785a6802f00440018502802300740088017000600a405040178032005a00dc0030069005e00e80170006020200bc0970006007400f8f76800b005c08a802b011a001200bc005003a002403680970006007a002c01b005e005c00485c303f6232c04e8327000a129c01682690c360f5c2ef401b803600bc00b8009013d006e00d8359000a129c3438431002e002400e8323084a00c408184ff090e01cc10c80970c36208c1fc83e30ee21b1c01983cf00fa02e402a40338036007409f867106be0cd2017c0170012006c05e4017822a171c0178017003a00ac7e2821d00363d442e2809d086200fc7428103064605d427f85290c36025c41183f900e100be015801b01de3d4200bc0170056014c00d80bb005d005e029801d002d00c62948102805f0e6c47e8d748053003c44140138a3a00a2001c003005e00241144003805e00240758e87005e0024075801d1d0200f401780ab00060e74018801300ae014407580330eea) (q (ReplayFast.packedGroup 3 0x4e00180091d15002e004800301da0302003c0030b16000c00a8013002e00647af81210036002c0018d351c16004c00380091f2600746cb82370b1900760018013000e00247c981ed04ea413200dc0030026001c0048f93079200840158eb101ce01a4793401980de004a00bc04100250056001808300ee004e001835a8023147c001808e8017000c01340058046000e00d8003000a007400580250022003c01d40118036002c0128003000a174a005c009000600147ea85b30006002400280651fa9001600d8003002e001400e80811fad001600c8017003a020400280150152004468f800b03f6010c10c801300f6) (ReplayFast.packedGroup 2 0x9800d000600440078007001203e40758eef002a002c00280190ca607b416280010c320a040f3400d8006005c041800f001a001400cc00f0026000c003801101f203ac02480631ddd005e2e38008802b002400181f0802701e4008400f8022003c003400b800614ec2b24009822a002c00980090a3d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30473 : (runProg 6 (evenMask 217) (s30473,get4 s30473 0) p30473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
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
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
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
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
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
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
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
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h9 h50 h74 h89 h115 h116
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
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
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u119 := (R u116 (R u115 (R u113 Z2602 113) 115) 116)
  have u123 := (R u116 (R u115 (R u113 Z2603 113) 115) 116)
  have u99 := (R u116 (R u115 (R u113 Z2604 113) 115) 116)
  have u83 := (R u116 (R u115 (R u113 Z2605 113) 115) 116)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s30473 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4745,(R Z7643 u99 99),(R u65 Z19 65)⟩,⟨Z1044,Z5402,Z1044,Z1044⟩,⟨Z1931,Z6266,Z1931,Z1931⟩,⟨(R (R Z2785 u114 114) u117 117),Z7108,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z286,Z4915,(R Z7777 u99 99),Z286⟩,⟨(R u32 Z1216 32),Z5603,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2083,(R Z6488 u123 123),Z2083,Z2083⟩,⟨Z3181,(R (R Z7215 u74 74) u83 83),Z3181,Z3181⟩⟩,⟨⟨Z472,Z5097,Z472,Z472⟩,⟨Z1484,Z5816,Z1484,Z1484⟩,⟨Z2305,(R (R Z6753 u74 74) u89 89),Z2305,Z2305⟩,⟨Z3462,(R (R Z7292 u74 74) u123 123),Z3462,Z3462⟩⟩,⟨⟨Z694,Z5234,Z694,Z694⟩,⟨(R u96 Z1645 96),Z6084,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2434 112),(R Z6950 u99 99),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3710,(R Z7496 u83 83),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z158,Z4774,(R (R Z7688 u89 89) u99 99),Z158⟩,⟨Z1103,Z5462,Z1103,Z1103⟩,⟨Z1962,Z6320,Z1962,Z1962⟩,⟨(R u50 Z2957 50),(R (R Z7143 u99 99) u123 123),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z309,Z4975,Z309,Z309⟩,⟨Z1315,Z5686,Z1315,Z1315⟩,⟨Z2159,(R (R Z6519 u89 89) u119 119),Z2159,Z2159⟩,⟨Z3234,(R Z7233 u74 74),Z3234,Z3234⟩⟩,⟨⟨Z557,Z5137,Z557,Z557⟩,⟨(R u32 Z1520 32),Z5862,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2334,(R (R Z6809 u83 83) u99 99),Z2334,Z2334⟩,⟨Z3521,(R Z7343 u89 89),Z3521,Z3521⟩⟩,⟨⟨Z749,Z5267,Z749,Z749⟩,⟨(R u50 Z1724 50),(R Z6128 u89 89),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u112 Z2473 112),(R Z6991 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3821,Z7524,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z187,Z4821,(R Z7707 u89 89),Z187⟩,⟨Z1137,Z5529,Z1137,Z1137⟩,⟨Z1993,(R Z6386 u119 119),Z1993,Z1993⟩,⟨Z3005,(R Z7180 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z349,Z5035,Z349,Z349⟩,⟨Z1371,Z5723,Z1371,Z1371⟩,⟨Z2203,(R Z6598 u99 99),Z2203,Z2203⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7250 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z617 u74 74),Z5165,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1559 96),(R Z5978 u83 83),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2359 48),(R Z6851 u99 99),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3614,Z7378,Z3614,Z3614⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5305,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6172 u74 74),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7048 u74 74),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3860,(R Z7566 u123 123),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4876,(R (R Z7730 u89 89) u123 123),(R u65 Z239 65)⟩,⟨Z1167,Z5562,Z1167,Z1167⟩,⟨(R u48 Z2044 48),(R (R Z6444 u83 83) u123 123),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3115,(R (R Z7198 u74 74) u119 119),Z3115,Z3115⟩⟩,⟨⟨Z403,Z5068,Z403,Z403⟩,⟨(R u32 Z1431 32),Z5760,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2253 48),(R Z6692 u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3385,(R Z7269 u74 74),Z3385,Z3385⟩⟩,⟨⟨Z658,Z5197,Z658,Z658⟩,⟨(R u96 Z1602 96),(R Z6034 u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2401,(R (R Z6906 u74 74) u89 89),Z2401,Z2401⟩,⟨Z3656,(R Z7439 u89 89),Z3656,Z3656⟩⟩,⟨⟨Z941,Z5361,Z941,Z941⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6216 u74 74),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2734,(R Z7082 u83 83),Z2734,Z2734⟩,⟨Z3879,(R (R Z7597 u83 83) u99 99),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4752,(R Z7650 u123 123),(R u65 Z62 65)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5413,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1946,Z6282,Z1946,Z1946⟩,⟨Z2797,(R Z7120 u89 89),Z2797,Z2797⟩⟩,⟨⟨Z290,Z4921,(R Z7790 u99 99),Z290⟩,⟨(R u96 Z1229 96),Z5655,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6495 u89 89),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3190,(R (R Z7219 u74 74) u83 83),Z3190,Z3190⟩⟩,⟨⟨(R u9 Z513 9),Z5108,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨Z1500,Z5830,Z1500,Z1500⟩,⟨Z2312,(R Z6757 u74 74),Z2312,Z2312⟩,⟨Z3498,Z7310,Z3498,Z3498⟩⟩,⟨⟨(R Z718 u74 74),Z5250,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1649 96),Z6098,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2453,(R (R Z6962 u83 83) u99 99),Z2453,Z2453⟩,⟨Z3738,Z7502,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4789,(R (R Z7693 u89 89) u119 119),(R (R Z164 u2 2) u3 3)⟩,⟨Z1121,Z5480,Z1121,Z1121⟩,⟨Z1969,Z6338,Z1969,Z1969⟩,⟨(R u50 Z2961 50),Z7153,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4994,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1330,Z5693,Z1330,Z1330⟩,⟨Z2167,(R (R Z6528 u89 89) u123 123),Z2167,Z2167⟩,⟨(R (R Z3258 u119 119) u123 123),(R Z7237 u74 74),(R (R Z3258 u119 119) u123 123),(R (R Z3258 u119 119) u123 123)⟩⟩,⟨⟨(R Z562 u73 73),Z5144,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u32 Z1531 32),Z5871,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2338,Z6819,Z2338,Z2338⟩,⟨Z3527,(R Z7348 u89 89),Z3527,Z3527⟩⟩,⟨⟨Z766,Z5273,Z766,Z766⟩,⟨Z1749,Z6138,Z1749,Z1749⟩,⟨(R u112 Z2477 112),Z7017,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3825,(R Z7532 u99 99),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z191,Z4839,(R Z7711 u89 89),Z191⟩,⟨Z1141,Z5537,Z1141,Z1141⟩,⟨Z2007,(R (R Z6406 u83 83) u89 89),Z2007,Z2007⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7185 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z353,Z5052,Z353,Z353⟩,⟨Z1378,Z5730,Z1378,Z1378⟩,⟨Z2208,(R Z6616 u119 119),Z2208,Z2208⟩,⟨Z3331,(R (R Z7255 u74 74) u123 123),Z3331,Z3331⟩⟩,⟨⟨Z622,Z5174,Z622,Z622⟩,⟨(R u32 Z1573 32),Z5992,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2363 48),(R Z6876 u123 123),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3618,Z7404,Z3618,Z3618⟩⟩,⟨⟨(R u50 Z896 50),Z5312,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R Z1843 u52 52),(R Z6180 u74 74),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R u50 Z2548 50) u52 52),(R Z7055 u83 83),(R (R u50 Z2548 50) u52 52),(R (R u50 Z2548 50) u52 52)⟩,⟨Z3864,(R Z7571 u83 83),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z262,Z4883,(R Z7738 u99 99),Z262⟩,⟨(R Z1195 u83 83),Z5568,(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨(R u48 Z2050 48),(R Z6452 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7202 u74 74) u83 83),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5072,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1446 96),Z5772,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2260 48),(R Z6710 u123 123),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3395,(R (R Z7274 u74 74) u119 119),Z3395,Z3395⟩⟩,⟨⟨(R Z665 u73 73),Z5202,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1607 96),Z6046,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2406 48),(R Z6910 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3663,(R Z7443 u89 89),Z3663,Z3663⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5376,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1901,Z6238,Z1901,Z1901⟩,⟨Z2748,Z7087,Z2748,Z2748⟩,⟨Z3883,(R (R Z7608 u83 83) u119 119),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4761,(R Z7657 u99 99),(R u65 Z68 65)⟩,⟨(R (R Z1090 u81 81) u117 117),Z5422,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1953,Z6292,Z1953,Z1953⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7125 u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z294,Z4929,Z7800,Z294⟩,⟨(R u96 Z1238 96),Z5661,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z6501 u89 89),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3202,(R (R Z7224 u74 74) u83 83),Z3202,Z3202⟩⟩,⟨⟨(R u9 Z525 9),Z5116,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨Z1508,Z5836,Z1508,Z1508⟩,⟨Z2318,(R (R Z6762 u74 74) u123 123),Z2318,Z2318⟩,⟨Z3505,(R (R Z7321 u83 83) u89 89),Z3505,Z3505⟩⟩,⟨⟨Z724,Z5258,Z724,Z724⟩,⟨(R u96 Z1653 96),Z6108,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2461 48),(R Z6982 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3759,(R Z7514 u89 89),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z178,Z4795,(R (R Z7697 u89 89) u99 99),Z178⟩,⟨Z1126,Z5505,Z1126,Z1126⟩,⟨Z1974,(R Z6350 u83 83),Z1974,Z1974⟩,⟨Z2985,(R (R Z7168 u119 119) u123 123),Z2985,Z2985⟩⟩,⟨⟨Z336,Z5007,Z336,Z336⟩,⟨(R (R Z1354 u74 74) u89 89),Z5701,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2179,Z6552,Z2179,Z2179⟩,⟨Z3264,(R (R Z7241 u74 74) u89 89),Z3264,Z3264⟩⟩,⟨⟨Z579,Z5149,Z579,Z579⟩,⟨(R u32 Z1535 32),Z5934,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2342,(R (R Z6830 u89 89) u99 99),Z2342,Z2342⟩,⟨Z3555,(R Z7352 u89 89),Z3555,Z3555⟩⟩,⟨⟨Z774,Z5286,Z774,Z774⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6154 u119 119),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2481 112),(R Z7039 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3829,Z7545,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4858,(R (R Z7716 u89 89) u123 123),(R u65 Z225 65)⟩,⟨Z1147,Z5541,Z1147,Z1147⟩,⟨(R (R Z2026 u99 99) u119 119),(R (R Z6416 u83 83) u99 99),(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨(R Z3077 u52 52),(R (R Z7189 u74 74) u83 83),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z366,Z5058,Z366,Z366⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),Z5743,(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,⟨(R (R Z2236 u99 99) u123 123),Z6634,(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨Z3339,(R (R Z7260 u74 74) u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u9 Z631 9),Z5184,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1578 32),Z6012,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2377 112),(R Z6892 u99 99),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3639,(R Z7413 u83 83),Z3639,Z3639⟩⟩,⟨⟨Z920,Z5333,Z920,Z920⟩,⟨(R u116 Z1858 116),(R (R Z6192 u74 74) u89 89),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 (R u115 Z2662 115) 116),Z7060,(R u116 (R u115 Z2662 115) 116),(R u116 (R u115 Z2662 115) 116)⟩,⟨Z3871,(R (R Z7580 u83 83) u89 89),Z3871,Z3871⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4899,Z7751,(R (R Z272 u2 2) u5 5)⟩,⟨(R (R Z1199 u83 83) u119 119),Z5576,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨(R u112 Z2065 112),(R Z6460 u99 99),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z7206 u74 74) u99 99),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z5080,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨(R u96 Z1456 96),Z5788,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2274 112),(R Z6731 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3434,(R (R Z7283 u74 74) u119 119),Z3434,Z3434⟩⟩,⟨⟨(R Z670 u73 73),Z5208,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1633 32),Z6054,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2410 48),(R (R Z6915 u74 74) u123 123),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3670,(R Z7472 u123 123),Z3670,Z3670⟩⟩,⟨⟨(R Z1015 u52 52),Z5390,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1919 u97 97),Z6248,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2754,(R Z7093 u123 123),Z2754,Z2754⟩,⟨Z4733,(R (R Z7634 u89 89) u99 99),Z4733,Z4733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4767,(R Z7669 u119 119),(R u65 Z116 65)⟩,⟨Z1095,Z5453,Z1095,Z1095⟩,⟨Z1957,(R Z6306 u89 89),Z1957,Z1957⟩,⟨(R Z2866 u52 52),(R Z7133 u119 119),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z298,Z4946,(R (R Z7813 u119 119) u123 123),Z298⟩,⟨(R u9 Z1257 9),Z5681,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2146,(R Z6508 u89 89),Z2146,Z2146⟩,⟨Z3211,(R Z7228 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z545,Z5131,Z545,Z545⟩,⟨(R Z1515 u89 89),Z5852,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2329,(R Z6782 u89 89),Z2329,Z2329⟩,⟨Z3512,(R (R Z7330 u83 83) u123 123),Z3512,Z3512⟩⟩,⟨⟨Z740,Z5263,Z740,Z740⟩,⟨(R u96 Z1657 96),(R Z6120 u83 83),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2468 48),(R Z6987 u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3763,(R Z7519 u89 89),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z182,Z4805,(R (R Z7702 u89 89) u99 99),Z182⟩,⟨Z1130,Z5521,Z1130,Z1130⟩,⟨Z1978,(R Z6366 u99 99),Z1978,Z1978⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7176 u74 74),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z345,Z5019,Z345,Z345⟩,⟨(R (R Z1358 u74 74) u89 89),Z5706,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2189,(R (R Z6586 u99 99) u119 119),Z2189,Z2189⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7246 u74 74) u89 89) u123 123),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z599,Z5153,Z599,Z599⟩,⟨(R u96 Z1549 96),(R Z5964 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2349 48),(R (R Z6835 u89 89) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3579,Z7359,Z3579,Z3579⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5293,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z6164 u123 123),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u112 Z2485 112),(R Z7043 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3852,(R Z7550 u123 123),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4863,(R (R Z7725 u89 89) u123 123),(R u65 Z232 65)⟩,⟨Z1160,Z5551,Z1160,Z1160⟩,⟨Z2030,(R Z6432 u83 83),Z2030,Z2030⟩,⟨(R Z3101 u123 123),(R (R Z7193 u74 74) u99 99),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z379,Z5064,Z379,Z379⟩,⟨(R u32 Z1420 32),Z5749,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2243 48),Z6680,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3372,(R (R Z7264 u74 74) u99 99),Z3372,Z3372⟩⟩,⟨⟨Z648,Z5189,Z648,Z648⟩,⟨(R u32 Z1582 32),(R Z6022 u123 123),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2387 112),(R Z6902 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3647,(R Z7434 u89 89),Z3647,Z3647⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5353,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R Z1866 u99 99),(R (R Z6200 u74 74) u99 99),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u116 Z2672 116),(R Z7073 u99 99),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3875,(R (R Z7585 u83 83) u89 89),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z282,Z4909,(R Z7763 u119 119),Z282⟩,⟨(R u32 Z1206 32),Z5583,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2073 112),Z6476,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3158,(R (R Z7211 u74 74) u119 119),Z3158,Z3158⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z5086,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨Z1476,Z5801,Z1476,Z1476⟩,⟨(R u112 Z2281 112),(R Z6749 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3452,(R (R (R Z7288 u74 74) u119 119) u123 123),Z3452,Z3452⟩⟩,⟨⟨Z678,Z5225,Z678,Z678⟩,⟨(R u32 Z1640 32),Z6064,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2430 112),Z6939,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3680,(R Z7491 u83 83),Z3680,Z3680⟩⟩,⟨⟨(R u116 Z1030 116),Z5396,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1924,(R Z6258 u99 99),Z1924,Z1924⟩,⟨Z2780,(R (R Z7098 u83 83) u99 99),Z2780,Z2780⟩,⟨Z4739,(R (R Z7639 u89 89) u119 119),Z4739,Z4739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4747,Z7645,(R u65 Z20 65)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5404,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1932,Z6268,Z1932,Z1932⟩,⟨(R Z2786 u114 114),Z7113,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z287,Z4916,(R Z7779 u99 99),Z287⟩,⟨(R u32 Z1218 32),Z5624,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2084,Z6492,Z2084,Z2084⟩,⟨Z3182,(R (R (R Z7216 u74 74) u83 83) u89 89),Z3182,Z3182⟩⟩,⟨⟨Z475,Z5100,Z475,Z475⟩,⟨Z1485,Z5819,Z1485,Z1485⟩,⟨Z2306,(R Z6754 u74 74),Z2306,Z2306⟩,⟨Z3465,(R Z7296 u89 89),Z3465,Z3465⟩⟩,⟨⟨Z695,Z5236,Z695,Z695⟩,⟨(R u96 Z1646 96),(R Z6086 u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2435 112),Z6952,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3712,(R Z7498 u83 83),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z159,Z4779,(R Z7689 u89 89),Z159⟩,⟨Z1105,Z5463,Z1105,Z1105⟩,⟨Z1963,Z6324,Z1963,Z1963⟩,⟨Z2958,Z7147,Z2958,Z2958⟩⟩,⟨⟨Z310,Z4977,Z310,Z310⟩,⟨Z1317,Z5689,Z1317,Z1317⟩,⟨Z2162,(R (R Z6520 u89 89) u119 119),Z2162,Z2162⟩,⟨Z3235,(R (R Z7234 u74 74) u119 119),Z3235,Z3235⟩⟩,⟨⟨(R Z559 u73 73),Z5139,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u32 Z1521 32),Z5865,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2335,(R (R Z6814 u83 83) u119 119),Z2335,Z2335⟩,⟨Z3522,(R (R Z7344 u89 89) u99 99),Z3522,Z3522⟩⟩,⟨⟨Z761,Z5268,Z761,Z761⟩,⟨(R u50 Z1726 50),Z6130,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u112 Z2474 112),Z6994,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3822,(R Z7527 u119 119),Z3822,Z3822⟩⟩⟩,⟨⟨⟨Z188,Z4822,(R (R Z7708 u89 89) u119 119),Z188⟩,⟨Z1138,Z5531,Z1138,Z1138⟩,⟨Z1996,Z6392,Z1996,Z1996⟩,⟨Z3006,(R Z7181 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z350,Z5043,Z350,Z350⟩,⟨Z1374,Z5724,Z1374,Z1374⟩,⟨Z2204,(R Z6600 u99 99),Z2204,Z2204⟩,⟨Z3320,(R Z7252 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z618,Z5168,Z618,Z618⟩,⟨(R u96 Z1560 96),Z5982,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2360 48),Z6862,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3615,(R Z7381 u123 123),Z3615,Z3615⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5306,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6174 u74 74),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R (R Z7049 u74 74) u119 119),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3861,(R (R Z7567 u83 83) u89 89),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z244,Z4880,(R Z7731 u89 89),Z244⟩,⟨Z1168,Z5563,Z1168,Z1168⟩,⟨(R u48 Z2045 48),(R Z6446 u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3121,(R Z7199 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z404,Z5069,Z404,Z404⟩,⟨(R u32 Z1432 32),Z5764,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2254 48),(R (R Z6696 u119 119) u123 123),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3388,(R (R Z7270 u74 74) u123 123),Z3388,Z3388⟩⟩,⟨⟨Z659,Z5198,Z659,Z659⟩,⟨(R u96 Z1603 96),(R Z6036 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2402 48),(R Z6907 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3658,(R (R Z7440 u89 89) u119 119),Z3658,Z3658⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5362,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z6220 u74 74) u119 119),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u50 Z2745 50),(R Z7084 u89 89),(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3880,(R (R Z7600 u83 83) u99 99),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4757,Z7651,(R u65 Z64 65)⟩,⟨Z1070,Z5414,Z1070,Z1070⟩,⟨Z1948,Z6284,Z1948,Z1948⟩,⟨Z2807,(R Z7121 u89 89),Z2807,Z2807⟩⟩,⟨⟨Z291,Z4923,(R (R Z7791 u99 99) u119 119),Z291⟩,⟨(R u96 Z1232 96),Z5657,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6496 u89 89),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3192,(R (R Z7220 u74 74) u83 83),Z3192,Z3192⟩⟩,⟨⟨Z518,Z5111,Z518,Z518⟩,⟨Z1502,Z5831,Z1502,Z1502⟩,⟨Z2313,(R Z6759 u74 74),Z2313,Z2313⟩,⟨Z3500,(R Z7311 u99 99),Z3500,Z3500⟩⟩,⟨⟨(R Z720 u74 74),Z5252,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1650 96),Z6100,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2456 48),(R Z6966 u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3741,Z7505,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4791,(R Z7694 u89 89),(R (R Z165 u2 2) u3 3)⟩,⟨Z1122,Z5484,Z1122,Z1122⟩,⟨Z1971,Z6340,Z1971,Z1971⟩,⟨Z2962,(R Z7163 u119 119),Z2962,Z2962⟩⟩,⟨⟨Z331,Z4998,Z331,Z331⟩,⟨Z1333,Z5694,Z1333,Z1333⟩,⟨Z2168,(R Z6532 u89 89),Z2168,Z2168⟩,⟨(R (R Z3259 u119 119) u123 123),(R (R Z7238 u74 74) u89 89),(R (R Z3259 u119 119) u123 123),(R (R Z3259 u119 119) u123 123)⟩⟩,⟨⟨(R Z564 u73 73),Z5145,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u32 Z1532 32),Z5872,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2339,Z6826,Z2339,Z2339⟩,⟨Z3528,(R (R Z7349 u89 89) u119 119),Z3528,Z3528⟩⟩,⟨⟨Z770,Z5275,Z770,Z770⟩,⟨Z1751,Z6140,Z1751,Z1751⟩,⟨(R u112 Z2478 112),(R Z7031 u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3826,(R Z7536 u99 99),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z192,Z4847,(R Z7713 u89 89),Z192⟩,⟨Z1142,Z5538,Z1142,Z1142⟩,⟨Z2018,(R (R Z6408 u83 83) u89 89),Z2018,Z2018⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7186 u74 74) u123 123),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z354,Z5053,Z354,Z354⟩,⟨Z1380,Z5731,Z1380,Z1380⟩,⟨Z2209,Z6620,Z2209,Z2209⟩,⟨Z3333,(R Z7256 u74 74),Z3333,Z3333⟩⟩,⟨⟨(R u9 Z625 9),Z5177,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1575 32),(R Z5996 u99 99),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),(R Z6880 u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3619,(R Z7407 u119 119),Z3619,Z3619⟩⟩,⟨⟨(R u50 Z898 50),Z5328,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R Z1844 u52 52),(R Z6186 u74 74),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 (R u115 Z2659 115) 116),Z7056,(R u116 (R u115 Z2659 115) 116),(R u116 (R u115 Z2659 115) 116)⟩,⟨Z3866,(R Z7573 u83 83),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z263,Z4885,Z7743,Z263⟩,⟨(R (R Z1196 u83 83) u119 119),Z5570,(R (R Z1196 u83 83) u119 119),(R (R Z1196 u83 83) u119 119)⟩,⟨(R u112 Z2058 112),Z6454,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3141,(R Z7203 u74 74),Z3141,Z3141⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z5076,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u96 Z1450 96),Z5775,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2261 48),(R Z6712 u123 123),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3397,(R Z7275 u74 74),Z3397,Z3397⟩⟩,⟨⟨(R Z666 u73 73),Z5203,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1608 96),Z6048,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2407 48),(R Z6912 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3665,(R Z7444 u99 99),Z3665,Z3665⟩⟩,⟨⟨Z989,Z5378,Z989,Z989⟩,⟨Z1906,Z6240,Z1906,Z1906⟩,⟨Z2749,Z7088,Z2749,Z2749⟩,⟨Z3884,(R (R Z7614 u83 83) u119 119),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4763,Z7662,(R u65 Z71 65)⟩,⟨(R (R Z1091 u81 81) u117 117),Z5423,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1954,Z6294,Z1954,Z1954⟩,⟨Z2840,(R (R Z7126 u89 89) u123 123),Z2840,Z2840⟩⟩,⟨⟨Z295,Z4932,Z7809,Z295⟩,⟨(R u96 Z1241 96),Z5671,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2136,(R Z6502 u89 89),Z2136,Z2136⟩,⟨Z3207,(R (R (R Z7225 u74 74) u83 83) u123 123),Z3207,Z3207⟩⟩,⟨⟨(R u9 Z528 9),Z5122,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨Z1512,Z5837,Z1512,Z1512⟩,⟨Z2326,(R Z6763 u74 74),Z2326,Z2326⟩,⟨Z3506,(R Z7322 u83 83),Z3506,Z3506⟩⟩,⟨⟨Z735,Z5259,Z735,Z735⟩,⟨(R u96 Z1654 96),Z6112,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2462 48),(R (R Z6983 u89 89) u99 99),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3760,(R Z7515 u89 89),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z179,Z4797,(R (R Z7698 u89 89) u99 99),Z179⟩,⟨Z1127,Z5508,Z1127,Z1127⟩,⟨Z1975,Z6354,Z1975,Z1975⟩,⟨Z2988,(R Z7173 u74 74),Z2988,Z2988⟩⟩,⟨⟨Z340,Z5014,Z340,Z340⟩,⟨(R Z1355 u89 89),Z5702,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2184 u74 74),(R Z6556 u119 119),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7243 u74 74) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z588,Z5150,Z588,Z588⟩,⟨(R u96 Z1546 96),Z5954,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2343,(R Z6831 u89 89),Z2343,Z2343⟩,⟨Z3559,Z7354,Z3559,Z3559⟩⟩,⟨⟨Z775,Z5288,Z775,Z775⟩,⟨(R Z1760 u97 97),(R Z6156 u119 119),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2482 112),(R (R Z7040 u74 74) u83 83),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3830,Z7547,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4860,(R Z7717 u89 89),(R u65 Z226 65)⟩,⟨Z1148,Z5543,Z1148,Z1148⟩,⟨(R Z2027 u119 119),(R Z6418 u83 83),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z3078 u52 52),(R Z7190 u74 74),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z374,Z5060,Z374,Z374⟩,⟨(R (R Z1411 u83 83) u123 123),Z5744,(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨(R Z2237 u99 99),(R Z6640 u119 119),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3341,(R (R (R Z7261 u74 74) u99 99) u119 119),Z3341,Z3341⟩⟩,⟨⟨Z634,Z5185,Z634,Z634⟩,⟨(R u32 Z1579 32),(R Z6014 u119 119),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2378 112),Z6893,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3642,(R Z7423 u89 89),Z3642,Z3642⟩⟩,⟨⟨Z921,Z5338,Z921,Z921⟩,⟨Z1859,(R Z6194 u74 74),Z1859,Z1859⟩,⟨(R u116 (R u115 Z2663 115) 116),(R Z7064 u119 119),(R u116 (R u115 Z2663 115) 116),(R u116 (R u115 Z2663 115) 116)⟩,⟨Z3872,(R (R Z7581 u83 83) u89 89),Z3872,Z3872⟩⟩⟩,⟨⟨⟨Z276,Z4900,(R Z7759 u119 119),Z276⟩,⟨(R (R Z1200 u83 83) u119 119),Z5577,(R (R Z1200 u83 83) u119 119),(R (R Z1200 u83 83) u119 119)⟩,⟨(R u112 Z2067 112),Z6462,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3155 u117 117),(R Z7207 u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z5081,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1458 96),Z5792,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2275 112),(R Z6735 u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3437,(R Z7284 u74 74),Z3437,Z3437⟩⟩,⟨⟨Z671,Z5211,Z671,Z671⟩,⟨(R u32 Z1636 32),Z6056,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2411 48),(R Z6916 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3672,Z7482,Z3672,Z3672⟩⟩,⟨⟨Z1027,Z5391,Z1027,Z1027⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6250 u89 89),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2774,Z7094,Z2774,Z2774⟩,⟨Z4734,(R Z7635 u89 89),Z4734,Z4734⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4768,(R Z7678 u119 119),(R u65 Z125 65)⟩,⟨Z1100,Z5455,Z1100,Z1100⟩,⟨Z1958,(R Z6308 u89 89),Z1958,Z1958⟩,⟨(R u116 Z2878 116),Z7134,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z299,Z4948,(R Z7815 u123 123),Z299⟩,⟨(R u9 Z1266 9),Z5683,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨Z2151,(R Z6514 u89 89),Z2151,Z2151⟩,⟨Z3222,(R (R Z7229 u74 74) u99 99),Z3222,Z3222⟩⟩,⟨⟨Z547,Z5132,Z547,Z547⟩,⟨Z1516,Z5856,Z1516,Z1516⟩,⟨Z2330,(R Z6793 u83 83),Z2330,Z2330⟩,⟨Z3514,(R Z7332 u89 89),Z3514,Z3514⟩⟩,⟨⟨Z741,Z5264,Z741,Z741⟩,⟨(R u96 Z1658 96),Z6122,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2469 48),(R (R Z6988 u89 89) u119 119),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3764,(R (R Z7520 u89 89) u123 123),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z184,Z4812,(R (R (R Z7703 u89 89) u99 99) u123 123),Z184⟩,⟨Z1131,Z5522,Z1131,Z1131⟩,⟨Z1988,(R Z6368 u99 99),Z1988,Z1988⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z7177 u74 74) u89 89),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z346,Z5028,Z346,Z346⟩,⟨(R Z1359 u74 74),Z5707,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2191,(R (R Z6588 u99 99) u119 119),Z2191,Z2191⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7247 u74 74) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z612 u74 74),Z5155,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1556 96),Z5966,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2350 48),(R Z6836 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3591,(R Z7367 u99 99),Z3591,Z3591⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5294,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1770,Z6166,Z1770,Z1770⟩,⟨(R u112 Z2487 112),(R (R Z7044 u74 74) u99 99),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3854,(R Z7559 u123 123),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4864,(R Z7726 u89 89),(R u65 Z233 65)⟩,⟨Z1161,Z5558,Z1161,Z1161⟩,⟨(R u48 Z2035 48),(R (R Z6434 u83 83) u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3105,(R Z7194 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z380,Z5065,Z380,Z380⟩,⟨(R u32 Z1425 32),Z5751,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2247 48),(R Z6684 u123 123),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3378,(R Z7265 u74 74),Z3378,Z3378⟩⟩,⟨⟨Z652,Z5192,Z652,Z652⟩,⟨(R u96 Z1599 96),Z6026,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2388 112),(R Z6903 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3649,(R (R Z7435 u89 89) u99 99),Z3649,Z3649⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5356,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1871,(R Z6202 u74 74),Z1871,Z1871⟩,⟨(R u116 Z2673 116),Z7074,(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3876,(R (R (R Z7586 u83 83) u89 89) u123 123),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z283,Z4910,(R Z7766 u123 123),Z283⟩,⟨(R u32 Z1209 32),Z5585,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2074 112),(R Z6478 u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3163,(R Z7212 u74 74),Z3163,Z3163⟩⟩,⟨⟨(R u9 Z460 9),Z5087,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨Z1479,Z5810,Z1479,Z1479⟩,⟨(R u112 Z2286 112),(R Z6750 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3454,(R (R Z7289 u74 74) u119 119),Z3454,Z3454⟩⟩,⟨⟨Z679,Z5227,Z679,Z679⟩,⟨(R u32 Z1642 32),(R Z6066 u99 99),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2431 112),Z6945,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3704,(R (R Z7492 u83 83) u99 99),Z3704,Z3704⟩⟩,⟨⟨(R u116 Z1031 116),Z5397,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1928,(R Z6260 u99 99),Z1928,Z1928⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7099 u83 83),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z4741,(R Z7640 u89 89),Z4741,Z4741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4749,Z7647,(R u65 Z24 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5406,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1933,Z6276,Z1933,Z1933⟩,⟨Z2795,(R Z7118 u89 89),Z2795,Z2795⟩⟩,⟨⟨Z288,Z4917,(R (R Z7787 u99 99) u119 119),Z288⟩,⟨(R u32 Z1219 32),Z5649,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6493 u89 89),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3184,(R (R Z7217 u74 74) u83 83),Z3184,Z3184⟩⟩,⟨⟨Z478,Z5101,Z478,Z478⟩,⟨Z1486,Z5824,Z1486,Z1486⟩,⟨Z2310,(R (R Z6755 u74 74) u99 99),Z2310,Z2310⟩,⟨Z3467,Z7297,Z3467,Z3467⟩⟩,⟨⟨Z697,Z5242,Z697,Z697⟩,⟨(R u96 Z1647 96),(R Z6088 u119 119),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2436 112),(R Z6959 u83 83),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3713,(R Z7500 u83 83),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z160,Z4784,(R Z7690 u89 89),Z160⟩,⟨Z1114,Z5473,Z1114,Z1114⟩,⟨Z1966,(R Z6334 u119 119),Z1966,Z1966⟩,⟨Z2959,Z7149,Z2959,Z2959⟩⟩,⟨⟨Z320,Z4981,Z320,Z320⟩,⟨Z1327,Z5691,Z1327,Z1327⟩,⟨Z2164,(R Z6522 u89 89),Z2164,Z2164⟩,⟨Z3236,(R Z7235 u74 74),Z3236,Z3236⟩⟩,⟨⟨(R Z560 u73 73),Z5141,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u32 Z1522 32),Z5868,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2336,(R (R Z6816 u83 83) u123 123),Z2336,Z2336⟩,⟨Z3524,(R Z7345 u89 89),Z3524,Z3524⟩⟩,⟨⟨Z763,Z5269,Z763,Z763⟩,⟨(R u50 Z1729 50),(R Z6134 u99 99),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u112 Z2475 112),(R Z6997 u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3823,(R Z7529 u123 123),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z189,Z4824,(R Z7709 u89 89),Z189⟩,⟨Z1139,Z5533,Z1139,Z1139⟩,⟨Z2001,(R Z6402 u83 83),Z2001,Z2001⟩,⟨Z3009,(R Z7183 u74 74),Z3009,Z3009⟩⟩,⟨⟨Z351,Z5045,Z351,Z351⟩,⟨Z1375,Z5727,Z1375,Z1375⟩,⟨Z2205,Z6612,Z2205,Z2205⟩,⟨Z3322,(R (R Z7253 u74 74) u119 119),Z3322,Z3322⟩⟩,⟨⟨(R u9 Z619 9),Z5172,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1561 96),(R Z5986 u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2361 48),Z6864,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3616,(R Z7400 u89 89),Z3616,Z3616⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5308,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1818,(R Z6176 u74 74),Z1818,Z1818⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7050 u74 74),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3862,(R Z7568 u83 83),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z247,Z4881,(R (R Z7732 u89 89) u123 123),Z247⟩,⟨Z1177,Z5564,Z1177,Z1177⟩,⟨(R u48 Z2047 48),(R Z6448 u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7200 u74 74) u123 123),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z405,Z5070,Z405,Z405⟩,⟨(R u96 Z1444 96),Z5766,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2255 48),(R Z6700 u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3393,(R Z7271 u74 74),Z3393,Z3393⟩⟩,⟨⟨Z660,Z5200,Z660,Z660⟩,⟨(R u96 Z1605 96),Z6038,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2404 48),(R (R Z6908 u74 74) u99 99),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3660,(R Z7441 u89 89),Z3660,Z3660⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5368,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6224 u74 74),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u50 Z2746 50),Z7085,(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3881,(R (R (R Z7601 u83 83) u99 99) u119 119),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4758,(R Z7653 u99 99),(R u65 Z65 65)⟩,⟨Z1071,Z5417,Z1071,Z1071⟩,⟨Z1950,(R Z6288 u123 123),Z1950,Z1950⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7123 u89 89),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z292,Z4926,(R (R (R Z7792 u99 99) u119 119) u123 123),Z292⟩,⟨(R u96 Z1235 96),Z5658,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z6498 u89 89) u99 99),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z3193,(R (R Z7222 u74 74) u83 83),Z3193,Z3193⟩⟩,⟨⟨Z519,Z5113,Z519,Z519⟩,⟨Z1506,Z5833,Z1506,Z1506⟩,⟨Z2314,(R (R Z6760 u74 74) u119 119),Z2314,Z2314⟩,⟨Z3501,Z7313,Z3501,Z3501⟩⟩,⟨⟨Z721,Z5253,Z721,Z721⟩,⟨(R u96 Z1651 96),(R Z6102 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2457 48),(R Z6971 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3756,(R Z7512 u89 89),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z173,Z4793,(R (R Z7695 u89 89) u123 123),Z173⟩,⟨Z1124,Z5487,Z1124,Z1124⟩,⟨Z1972,(R Z6344 u123 123),Z1972,Z1972⟩,⟨(R u50 Z2964 50),Z7166,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z332,Z5000,Z332,Z332⟩,⟨Z1348,Z5695,Z1348,Z1348⟩,⟨Z2170,(R Z6534 u99 99),Z2170,Z2170⟩,⟨(R Z3260 u123 123),(R (R (R Z7239 u74 74) u89 89) u99 99),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z565,Z5146,Z565,Z565⟩,⟨(R u32 Z1533 32),Z5874,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2340,Z6828,Z2340,Z2340⟩,⟨Z3531,(R Z7350 u89 89),Z3531,Z3531⟩⟩,⟨⟨Z771,Z5280,Z771,Z771⟩,⟨Z1753,Z6144,Z1753,Z1753⟩,⟨(R u112 Z2479 112),(R Z7037 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3827,Z7543,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z193,Z4848,(R (R Z7714 u89 89) u119 119),Z193⟩,⟨Z1143,Z5539,Z1143,Z1143⟩,⟨(R (R Z2024 u99 99) u119 119),(R Z6412 u83 83),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7187 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z356,Z5056,Z356,Z356⟩,⟨Z1385,Z5733,Z1385,Z1385⟩,⟨Z2219,(R Z6624 u123 123),Z2219,Z2219⟩,⟨Z3335,(R (R Z7257 u74 74) u99 99),Z3335,Z3335⟩⟩,⟨⟨Z628,Z5179,Z628,Z628⟩,⟨(R u32 Z1576 32),Z5998,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2375 112),(R Z6884 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3620,(R Z7409 u123 123),Z3620,Z3620⟩⟩,⟨⟨(R u50 Z901 50),Z5330,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u116 Z1856 116),(R Z6188 u74 74),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R u115 Z2660 115) 116),(R Z7057 u89 89),(R u116 (R u115 Z2660 115) 116),(R u116 (R u115 Z2660 115) 116)⟩,⟨Z3868,(R (R Z7578 u83 83) u89 89),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z267,Z4887,Z7745,Z267⟩,⟨(R (R Z1197 u83 83) u119 119),Z5574,(R (R Z1197 u83 83) u119 119),(R (R Z1197 u83 83) u119 119)⟩,⟨(R u112 Z2061 112),Z6456,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3147,(R (R Z7204 u74 74) u89 89),Z3147,Z3147⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5077,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1451 96),Z5784,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2269 112),(R Z6714 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3399,(R (R Z7276 u74 74) u123 123),Z3399,Z3399⟩⟩,⟨⟨(R Z667 u73 73),Z5204,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1629 32),(R Z6050 u83 83),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2408 48),(R (R Z6913 u74 74) u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3666,Z7446,Z3666,Z3666⟩⟩,⟨⟨Z992,Z5380,Z992,Z992⟩,⟨Z1912,(R Z6244 u83 83),Z1912,Z1912⟩,⟨Z2750,Z7090,Z2750,Z2750⟩,⟨Z3885,(R (R Z7629 u83 83) u119 119),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4764,Z7664,(R Z87 u74 74)⟩,⟨(R (R Z1093 u81 81) u117 117),Z5427,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1955,(R Z6300 u83 83),Z1955,Z1955⟩,⟨Z2864,Z7129,Z2864,Z2864⟩⟩,⟨⟨Z296,Z4935,(R Z7810 u123 123),Z296⟩,⟨(R u96 Z1242 96),Z5674,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2144,(R Z6504 u89 89),Z2144,Z2144⟩,⟨Z3208,(R (R Z7226 u74 74) u83 83),Z3208,Z3208⟩⟩,⟨⟨Z531,Z5126,Z531,Z531⟩,⟨(R Z1513 u89 89),Z5848,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨Z2327,(R Z6768 u89 89),Z2327,Z2327⟩,⟨Z3509,(R (R Z7323 u83 83) u99 99),Z3509,Z3509⟩⟩,⟨⟨Z737,Z5260,Z737,Z737⟩,⟨(R u96 Z1655 96),Z6114,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2465 48),(R Z6984 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3761,(R Z7517 u89 89),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z180,Z4799,(R (R Z7700 u89 89) u99 99),Z180⟩,⟨Z1128,Z5510,Z1128,Z1128⟩,⟨Z1976,Z6356,Z1976,Z1976⟩,⟨Z2991,(R Z7174 u74 74),Z2991,Z2991⟩⟩,⟨⟨Z342,Z5016,Z342,Z342⟩,⟨(R (R Z1356 u74 74) u89 89),Z5703,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2185 u74 74),(R Z6570 u99 99),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7244 u74 74) u89 89) u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z590,Z5151,Z590,Z590⟩,⟨(R u96 Z1547 96),Z5956,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2344,(R Z6832 u89 89),Z2344,Z2344⟩,⟨Z3564,Z7355,Z3564,Z3564⟩⟩,⟨⟨Z777,Z5289,Z777,Z777⟩,⟨(R (R Z1761 u97 97) u114 114),Z6158,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u112 Z2483 112),(R Z7041 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3831,(R Z7548 u119 119),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4861,(R (R Z7723 u89 89) u119 119),(R u65 Z227 65)⟩,⟨Z1149,Z5547,Z1149,Z1149⟩,⟨(R (R Z2028 u99 99) u119 119),(R Z6420 u83 83),(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨(R u116 Z3092 116),(R (R Z7191 u74 74) u89 89),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z377,Z5061,Z377,Z377⟩,⟨(R u32 Z1418 32),Z5745,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2238 u123 123),(R Z6648 u123 123),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3351,(R (R Z7262 u74 74) u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u9 Z637 9),Z5186,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1580 32),(R Z6016 u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2385 112),(R Z6897 u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3644,Z7424,Z3644,Z3644⟩⟩,⟨⟨Z923,Z5339,Z923,Z923⟩,⟨(R u116 Z1860 116),(R Z6196 u74 74),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R u115 Z2664 115) 116),Z7068,(R u116 (R u115 Z2664 115) 116),(R u116 (R u115 Z2664 115) 116)⟩,⟨Z3873,(R (R Z7583 u83 83) u89 89),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z277,Z4903,Z7760,Z277⟩,⟨Z1201,Z5580,Z1201,Z1201⟩,⟨(R u112 Z2070 112),Z6464,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7208 u74 74),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5082,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1466,Z5794,Z1466,Z1466⟩,⟨(R u112 Z2279 112),(R Z6737 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3439,(R (R Z7285 u74 74) u123 123),Z3439,Z3439⟩⟩,⟨⟨Z676,Z5217,Z676,Z676⟩,⟨(R u32 Z1638 32),(R Z6058 u89 89),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2428 112),(R Z6933 u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3675,(R Z7483 u119 119),Z3675,Z3675⟩⟩,⟨⟨(R u116 Z1028 116),Z5393,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6252 u89 89),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2775,(R (R Z7096 u83 83) u89 89),Z2775,Z2775⟩,⟨Z4735,(R Z7636 u89 89),Z4735,Z4735⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z139 u83 83) u99 99),Z4769,(R Z7680 u123 123),(R (R Z139 u83 83) u99 99)⟩,⟨Z1101,Z5456,Z1101,Z1101⟩,⟨Z1959,Z6310,Z1959,Z1959⟩,⟨(R Z2890 u119 119),(R Z7140 u99 99),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z300,Z4950,(R (R Z7844 u119 119) u123 123),Z300⟩,⟨(R (R Z1276 u17 17) u57 57),Z5684,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2154,(R Z6516 u89 89),Z2154,Z2154⟩,⟨Z3223,(R Z7230 u74 74),Z3223,Z3223⟩⟩,⟨⟨Z548,Z5134,Z548,Z548⟩,⟨(R Z1517 u89 89),Z5858,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨Z2332,(R Z6795 u89 89),Z2332,Z2332⟩,⟨Z3515,Z7333,Z3515,Z3515⟩⟩,⟨⟨Z746,Z5265,Z746,Z746⟩,⟨Z1712,Z6124,Z1712,Z1712⟩,⟨(R u48 Z2471 48),(R Z6989 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3782,(R Z7521 u89 89),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z185,Z4816,(R (R Z7704 u89 89) u99 99),Z185⟩,⟨Z1133,Z5524,Z1133,Z1133⟩,⟨Z1989,Z6370,Z1989,Z1989⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7178 u74 74),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z347,Z5032,Z347,Z347⟩,⟨Z1360,Z5712,Z1360,Z1360⟩,⟨Z2197,(R Z6592 u99 99),Z2197,Z2197⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7248 u74 74) u99 99),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z614 u74 74),Z5160,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1557 96),Z5968,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2351 48),(R (R Z6837 u89 89) u123 123),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3594,Z7372,Z3594,Z3594⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5303,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6168,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7045 u74 74),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3855,Z7560,Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4866,(R (R Z7727 u89 89) u119 119),(R u65 Z237 65)⟩,⟨Z1164,Z5560,Z1164,Z1164⟩,⟨(R u48 Z2038 48),(R (R Z6436 u83 83) u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3108,(R Z7195 u74 74),Z3108,Z3108⟩⟩,⟨⟨Z400,Z5066,Z400,Z400⟩,⟨(R u32 Z1426 32),Z5752,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2248 48),Z6686,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3380,(R Z7267 u74 74),Z3380,Z3380⟩⟩,⟨⟨Z653,Z5194,Z653,Z653⟩,⟨(R u96 Z1600 96),Z6030,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2389 112),(R (R Z6904 u74 74) u83 83),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3651,(R Z7436 u89 89),Z3651,Z3651⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5357,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1873,(R Z6206 u74 74),Z1873,Z1873⟩,⟨(R u116 Z2674 116),Z7075,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3877,(R (R Z7587 u83 83) u89 89),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z284,Z4911,Z7767,Z284⟩,⟨(R u32 Z1210 32),Z5586,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2076 112),(R Z6480 u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3179,(R (R Z7213 u74 74) u123 123),Z3179,Z3179⟩⟩,⟨⟨(R u9 Z462 9),Z5088,(R u9 Z462 9),(R u9 Z462 9)⟩,⟨Z1480,Z5813,Z1480,Z1480⟩,⟨(R u112 Z2287 112),(R (R Z6751 u74 74) u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3456,(R (R Z7290 u74 74) u123 123),Z3456,Z3456⟩⟩,⟨⟨Z680,Z5231,Z680,Z680⟩,⟨(R u96 Z1643 96),Z6072,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2432 112),(R Z6946 u83 83),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3707,(R Z7493 u83 83),Z3707,Z3707⟩⟩,⟨⟨(R Z1036 u83 83),Z5399,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1929,Z6262,Z1929,Z1929⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z7103 u83 83) u119 119),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z4743,(R (R Z7641 u89 89) u123 123),Z4743,Z4743⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z4751,(R Z7648 u119 119),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5407,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1934,(R Z6280 u119 119),Z1934,Z1934⟩,⟨Z2796,(R (R Z7119 u89 89) u99 99),Z2796,Z2796⟩⟩,⟨⟨Z289,Z4919,(R (R Z7789 u99 99) u123 123),Z289⟩,⟨(R u32 Z1221 32),Z5652,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2110,(R Z6494 u89 89),Z2110,Z2110⟩,⟨Z3189,(R (R (R Z7218 u74 74) u83 83) u99 99),Z3189,Z3189⟩⟩,⟨⟨Z512,Z5107,Z512,Z512⟩,⟨Z1489,Z5827,Z1489,Z1489⟩,⟨Z2311,(R Z6756 u74 74),Z2311,Z2311⟩,⟨Z3488,(R Z7309 u89 89),Z3488,Z3488⟩⟩,⟨⟨Z706,Z5248,Z706,Z706⟩,⟨(R u96 Z1648 96),Z6092,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2437 112),(R (R Z6960 u83 83) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3715,(R Z7501 u89 89),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z161,Z4785,(R Z7692 u89 89),Z161⟩,⟨Z1119,Z5477,Z1119,Z1119⟩,⟨Z1968,(R Z6336 u119 119),Z1968,Z1968⟩,⟨(R u50 Z2960 50),(R Z7150 u123 123),(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4992,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1329,Z5692,Z1329,Z1329⟩,⟨Z2165,(R Z6524 u89 89),Z2165,Z2165⟩,⟨Z3253,(R (R Z7236 u74 74) u123 123),Z3253,Z3253⟩⟩,⟨⟨(R Z561 u73 73),Z5143,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1523 32),Z5870,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2337,(R Z6818 u89 89),Z2337,Z2337⟩,⟨Z3525,(R Z7346 u89 89),Z3525,Z3525⟩⟩,⟨⟨Z765,Z5272,Z765,Z765⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6136 u99 99),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2476 112),(R Z7004 u99 99),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3824,Z7530,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z190,Z4825,(R (R Z7710 u89 89) u123 123),Z190⟩,⟨Z1140,Z5534,Z1140,Z1140⟩,⟨Z2002,(R Z6404 u83 83),Z2002,Z2002⟩,⟨Z3018,(R (R Z7184 u74 74) u119 119),Z3018,Z3018⟩⟩,⟨⟨Z352,Z5049,Z352,Z352⟩,⟨Z1376,Z5728,Z1376,Z1376⟩,⟨Z2206,(R Z6614 u119 119),Z2206,Z2206⟩,⟨Z3328,(R Z7254 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z621,Z5173,Z621,Z621⟩,⟨Z1572,(R Z5988 u89 89),Z1572,Z1572⟩,⟨(R u48 Z2362 48),(R Z6874 u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3617,(R Z7402 u99 99),Z3617,Z3617⟩⟩,⟨⟨Z883,Z5309,Z883,Z883⟩,⟨Z1822,(R Z6178 u74 74),Z1822,Z1822⟩,⟨(R u50 (R u49 Z2532 49) 50),(R (R Z7051 u74 74) u123 123),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3863,(R (R Z7569 u83 83) u99 99),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z261,Z4882,(R Z7736 u99 99),Z261⟩,⟨Z1188,Z5565,Z1188,Z1188⟩,⟨(R u48 Z2048 48),(R Z6450 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7201 u74 74),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z5071,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u96 Z1445 96),Z5770,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2259 48),(R Z6704 u123 123),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3394,(R Z7273 u74 74),Z3394,Z3394⟩⟩,⟨⟨Z664,Z5201,Z664,Z664⟩,⟨(R u96 Z1606 96),Z6040,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2405 48),(R Z6909 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3661,(R (R Z7442 u89 89) u123 123),Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5374,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1899,(R Z6230 u74 74),Z1899,Z1899⟩,⟨(R u50 Z2747 50),(R Z7086 u99 99),(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3882,(R (R Z7604 u83 83) u99 99),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4760,(R Z7655 u99 99),(R u65 Z67 65)⟩,⟨Z1076,Z5420,Z1076,Z1076⟩,⟨Z1951,Z6290,Z1951,Z1951⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7124 u89 89) u119 119),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z293,Z4927,Z7798,Z293⟩,⟨(R u96 Z1236 96),Z5659,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z6500 u89 89) u99 99),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z3201,(R (R (R Z7223 u74 74) u83 83) u119 119),Z3201,Z3201⟩⟩,⟨⟨Z522,Z5114,Z522,Z522⟩,⟨Z1507,Z5834,Z1507,Z1507⟩,⟨Z2315,(R Z6761 u74 74),Z2315,Z2315⟩,⟨Z3503,Z7315,Z3503,Z3503⟩⟩,⟨⟨(R Z723 u74 74),Z5257,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1652 96),Z6106,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2460 48),Z6975,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3758,(R (R Z7513 u89 89) u99 99),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z174,Z4794,(R Z7696 u89 89),Z174⟩,⟨Z1125,Z5501,Z1125,Z1125⟩,⟨Z1973,Z6348,Z1973,Z1973⟩,⟨Z2984,(R Z7167 u119 119),Z2984,Z2984⟩⟩,⟨⟨Z333,Z5001,Z333,Z333⟩,⟨Z1351,Z5696,Z1351,Z1351⟩,⟨Z2176,Z6538,Z2176,Z2176⟩,⟨(R (R Z3262 u119 119) u123 123),(R (R Z7240 u74 74) u89 89),(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨Z567,Z5147,Z567,Z567⟩,⟨(R u32 Z1534 32),Z5907,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2341,(R Z6829 u89 89),Z2341,Z2341⟩,⟨Z3533,(R (R Z7351 u89 89) u123 123),Z3533,Z3533⟩⟩,⟨⟨Z773,Z5284,Z773,Z773⟩,⟨Z1756,Z6152,Z1756,Z1756⟩,⟨(R u112 Z2480 112),(R Z7038 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3828,(R Z7544 u123 123),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4854,(R Z7715 u89 89),(R u65 Z221 65)⟩,⟨Z1145,Z5540,Z1145,Z1145⟩,⟨(R Z2025 u99 99),(R (R Z6414 u83 83) u99 99),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z3075,(R Z7188 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z359,Z5057,Z359,Z359⟩,⟨(R (R Z1407 u83 83) u89 89),Z5737,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2228,Z6628,Z2228,Z2228⟩,⟨Z3337,(R (R Z7258 u74 74) u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u9 Z630 9),Z5183,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1577 32),Z6004,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2376 112),Z6889,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3632,(R (R Z7412 u83 83) u89 89),Z3632,Z3632⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5332,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1857,(R (R Z6190 u74 74) u89 89),Z1857,Z1857⟩,⟨(R u116 (R u115 Z2661 115) 116),(R Z7059 u99 99),(R u116 (R u115 Z2661 115) 116),(R u116 (R u115 Z2661 115) 116)⟩,⟨Z3870,(R (R (R Z7579 u83 83) u89 89) u99 99),Z3870,Z3870⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4892,Z7749,(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1198 u119 119),Z5575,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u112 Z2064 112),(R Z6458 u99 99),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7205 u74 74),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5078,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1452 96),Z5785,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2273 112),(R Z6720 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3433,(R Z7277 u74 74),Z3433,Z3433⟩⟩,⟨⟨(R Z669 u73 73),Z5206,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1630 32),(R Z6052 u83 83),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2409 48),(R Z6914 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3668,(R Z7449 u119 119),Z3668,Z3668⟩⟩,⟨⟨(R Z1014 u52 52),Z5389,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1918 u97 97) u117 117),Z6246,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u50 Z2753 50),Z7092,(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3886,(R Z7633 u89 89),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4766,Z7668,(R u65 Z115 65)⟩,⟨(R (R Z1094 u81 81) u117 117),Z5429,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1956,Z6304,Z1956,Z1956⟩,⟨(R Z2865 u52 52),Z7130,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z297,Z4940,Z7811,Z297⟩,⟨(R u96 Z1247 96),Z5679,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2145,(R Z6506 u89 89),Z2145,Z2145⟩,⟨Z3210,(R (R Z7227 u74 74) u89 89),Z3210,Z3210⟩⟩,⟨⟨Z544,Z5130,Z544,Z544⟩,⟨(R Z1514 u89 89),Z5849,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2328,(R Z6780 u83 83),Z2328,Z2328⟩,⟨Z3510,(R Z7325 u83 83),Z3510,Z3510⟩⟩,⟨⟨Z739,Z5261,Z739,Z739⟩,⟨(R u96 Z1656 96),(R Z6118 u83 83),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2466 48),(R Z6985 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3762,(R (R Z7518 u89 89) u119 119),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z181,Z4802,(R (R (R Z7701 u89 89) u99 99) u119 119),Z181⟩,⟨Z1129,Z5513,Z1129,Z1129⟩,⟨Z1977,(R Z6358 u89 89),Z1977,Z1977⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7175 u74 74) u83 83),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z343,Z5017,Z343,Z343⟩,⟨(R (R Z1357 u74 74) u89 89),Z5704,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z2188 u74 74),(R Z6572 u99 99),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7245 u74 74) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z591,Z5152,Z591,Z591⟩,⟨(R u96 Z1548 96),Z5960,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2345,(R Z6834 u89 89),Z2345,Z2345⟩,⟨Z3566,Z7357,Z3566,Z3566⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5291,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1762 u97 97) u114 114),Z6160,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u112 Z2484 112),(R (R Z7042 u74 74) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3832,Z7549,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4862,(R Z7724 u89 89),(R u65 Z231 65)⟩,⟨Z1155,Z5549,Z1155,Z1155⟩,⟨(R (R Z2029 u99 99) u119 119),(R Z6424 u83 83),(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨(R u116 Z3093 116),(R Z7192 u74 74),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z378,Z5062,Z378,Z378⟩,⟨(R u32 Z1419 32),Z5746,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2240 u99 99) u123 123),(R Z6676 u119 119),(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,⟨Z3359,(R (R (R Z7263 u74 74) u99 99) u123 123),Z3359,Z3359⟩⟩,⟨⟨Z647,Z5188,Z647,Z647⟩,⟨(R u32 Z1581 32),Z6020,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2386 112),(R Z6901 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3645,Z7429,Z3645,Z3645⟩⟩,⟨⟨Z926,Z5342,Z926,Z926⟩,⟨(R u116 Z1863 116),(R (R Z6198 u74 74) u99 99),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2671 116),(R Z7071 u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3874,(R (R (R Z7584 u83 83) u89 89) u119 119),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z281,Z4904,(R Z7761 u123 123),Z281⟩,⟨(R u32 Z1203 32),Z5582,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2071 112),Z6468,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z7210 u74 74),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5083,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1475,Z5795,Z1475,Z1475⟩,⟨(R u112 Z2280 112),(R Z6748 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3451,(R (R Z7287 u74 74) u119 119),Z3451,Z3451⟩⟩,⟨⟨Z677,Z5224,Z677,Z677⟩,⟨(R u32 Z1639 32),Z6062,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2429 112),(R Z6935 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3677,(R (R Z7490 u83 83) u89 89),Z3677,Z3677⟩⟩,⟨⟨Z1029,Z5395,Z1029,Z1029⟩,⟨(R (R Z1923 u97 97) u117 117),Z6254,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2776,(R Z7097 u83 83),Z2776,Z2776⟩,⟨Z4737,(R Z7638 u89 89),Z4737,Z4737⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4773,Z7681,Z141⟩,⟨Z1102,Z5459,Z1102,Z1102⟩,⟨Z1960,(R Z6316 u99 99),Z1960,Z1960⟩,⟨Z2946,(R Z7142 u99 99),Z2946,Z2946⟩⟩,⟨⟨Z308,Z4971,(R Z7845 u119 119),Z308⟩,⟨Z1307,Z5685,Z1307,Z1307⟩,⟨Z2156,(R (R Z6518 u89 89) u119 119),Z2156,Z2156⟩,⟨Z3228,(R Z7231 u74 74),Z3228,Z3228⟩⟩,⟨⟨Z556,Z5136,Z556,Z556⟩,⟨(R Z1518 u89 89),Z5859,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨Z2333,(R (R Z6807 u83 83) u89 89),Z2333,Z2333⟩,⟨Z3519,Z7340,Z3519,Z3519⟩⟩,⟨⟨Z747,Z5266,Z747,Z747⟩,⟨Z1723,(R Z6126 u89 89),Z1723,Z1723⟩,⟨(R u112 Z2472 112),(R (R Z6990 u89 89) u123 123),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3820,(R Z7522 u99 99),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z186,Z4818,(R Z7705 u89 89),Z186⟩,⟨Z1134,Z5526,Z1134,Z1134⟩,⟨Z1990,Z6384,Z1990,Z1990⟩,⟨(R Z2998 u114 114),(R (R Z7179 u74 74) u99 99),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z348,Z5034,Z348,Z348⟩,⟨Z1362,Z5720,Z1362,Z1362⟩,⟨Z2200,(R (R Z6596 u99 99) u123 123),Z2200,Z2200⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7249 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z616,Z5164,Z616,Z616⟩,⟨(R u96 Z1558 96),Z5974,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2352 48),(R Z6838 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3613,Z7374,Z3613,Z3613⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5304,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6170 u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z7046 u74 74),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3859,(R Z7561 u119 119),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4875,(R (R (R Z7728 u89 89) u119 119) u123 123),(R u65 Z238 65)⟩,⟨Z1165,Z5561,Z1165,Z1165⟩,⟨(R u48 Z2039 48),(R Z6440 u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3109,(R Z7197 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z401,Z5067,Z401,Z401⟩,⟨(R u32 Z1430 32),Z5754,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),Z6688,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3384,(R (R Z7268 u74 74) u119 119),Z3384,Z3384⟩⟩,⟨⟨Z654,Z5196,Z654,Z654⟩,⟨(R u96 Z1601 96),Z6032,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2390 112),(R Z6905 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3654,(R Z7437 u89 89),Z3654,Z3654⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5359,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6214 u74 74),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z7078 u119 119),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3878,(R (R Z7593 u83 83) u119 119),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z285,Z4914,(R (R Z7774 u99 99) u123 123),Z285⟩,⟨(R u32 Z1215 32),Z5597,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2079,Z6484,Z2079,Z2079⟩,⟨Z3180,(R Z7214 u74 74),Z3180,Z3180⟩⟩,⟨⟨Z471,Z5091,Z471,Z471⟩,⟨Z1483,Z5815,Z1483,Z1483⟩,⟨Z2295,(R Z6752 u74 74),Z2295,Z2295⟩,⟨Z3460,(R Z7291 u74 74),Z3460,Z3460⟩⟩,⟨⟨Z681,Z5233,Z681,Z681⟩,⟨(R u96 Z1644 96),Z6076,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2433 112),(R Z6948 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3708,(R Z7494 u83 83),Z3708,Z3708⟩⟩,⟨⟨Z1042,Z5401,Z1042,Z1042⟩,⟨Z1930,Z6264,Z1930,Z1930⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7107 u89 89),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z4744,(R Z7642 u89 89),Z4744,Z4744⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30473 ok30473)
