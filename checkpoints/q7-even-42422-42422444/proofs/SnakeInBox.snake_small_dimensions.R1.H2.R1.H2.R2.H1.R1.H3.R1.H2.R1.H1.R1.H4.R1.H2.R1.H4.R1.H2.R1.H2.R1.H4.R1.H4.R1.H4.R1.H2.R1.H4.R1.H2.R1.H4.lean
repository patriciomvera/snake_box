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
private def s26628 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 8043699236229295472668) (lf 1106053) (lf 1106053)) (node (lf 11879653543) (lf 141297310679060) (lf 11879653543) (lf 11879653543)) (node (lf 59928551710733) (lf 8707601871202370748430) (lf 59928551710733) (lf 59928551710733)) (node (lf 1702429936701104186) (lf 1071967769774112842) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 95117487743115) (lf 8043618180232095678508) (lf 95117487743115) (lf 95117487743115)) (node (lf 131404458746023) (lf 1157518573728776228) (lf 131404458746023) (lf 131404458746023)) (node (lf 5839167571) (lf 91267652698132) (lf 5839167571) (lf 5839167571)) (lf 3227943)) (node (node (lf 188437) (lf 9371873833230728282170) (lf 188437) (lf 188437)) (node (lf 12416524441) (lf 141303082745938) (lf 12416524441) (lf 12416524441)) (node (lf 14832853205) (lf 1062931982679949334) (lf 14832853205) (lf 14832853205)) (lf 3506545)) (node (node (lf 990895282853224588) (lf 141296371138568) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1515697) (lf 639588114242846732) (lf 1515697) (lf 1515697)) (node (lf 8389533805) (lf 909817292870205476) (lf 8389533805) (lf 8389533805)) (lf 7600959357463881646096))) (node (node (node (lf 11208351879) (lf 7379481342685233922078) (lf 11208351879) (lf 11208351879)) (node (lf 96218878664843) (lf 7784898580) (lf 96218878664843) (lf 96218878664843)) (node (lf 130305886822541) (lf 1062927585170522126) (lf 130305886822541) (lf 130305886822541)) (lf 1153061708313116862)) (node (node (lf 7526974222789667537028) (lf 8043618181331607306286) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7583703081) (lf 765703206922960934) (lf 7583703081) (lf 7583703081)) (node (lf 65426781003847) (lf 107760327360532) (lf 65426781003847) (lf 65426781003847)) (lf 3424565)) (node (node (lf 47830836387863) (lf 9372081006510169096264) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124061) (lf 17247944820) (lf 4094124061) (lf 4094124061)) (node (lf 8523603999) (lf 738675009203240986) (lf 8523603999) (lf 8523603999)) (lf 3391869)) (node (node (lf 122606218076303) (lf 725157614727577612) (lf 122606218076303) (lf 122606218076303)) (node (lf 116561924391109) (lf 6272586616372495335436) (lf 116561924391109) (lf 116561924391109)) (node (lf 69826572574767) (lf 1062940778772971558) (lf 69826572574767) (lf 69826572574767)) (lf 9297861658262689251352))) (node (node (node (lf 92918464454789) (lf 9150422816960100646942) (lf 92918464454789) (lf 92918464454789)) (node (lf 95119232770189) (lf 1157555956185153558) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532717255) (lf 82471559544852) (lf 131405532717255) (lf 131405532717255)) (lf 3514795)) (node (node (lf 113809185431687) (lf 9371909855430677545006) (lf 113809185431687) (lf 113809185431687)) (node (lf 12483739828) (lf 1157532867782803498) (lf 12483739828) (lf 12483739828)) (node (lf 8120901657) (lf 1071986461069115412) (lf 8120901657) (lf 8120901657)) (lf 3424585)) (node (node (lf 84628054252200188107194376) (lf 9298239990318203011150) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228341815) (lf 1062924286098046984) (lf 4228341815) (lf 4228341815)) (node (lf 106390194915959185433296928) (lf 1062934181703204890) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 7895909104260166680592)) (node (node (lf 1351717) (lf 88520081948684) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 909804096046317580) (lf 1646665) (lf 1646665)) (node (lf 13577380161132323242032) (lf 93466408157226) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 6198817663272125448220))) (node (node (node (lf 10403029131) (lf 9371927861033094037534) (lf 10403029131) (lf 10403029131)) (node (lf 25841409253391) (lf 1157536165243994138) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436465169) (lf 891802890870751252) (lf 5436465169) (lf 5436465169)) (lf 3490065)) (node (node (lf 9346855575561) (lf 9371864823832450269238) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282290327) (lf 141300398473284) (lf 12282290327) (lf 12282290327)) (node (lf 67626072694811) (lf 8707601875600417259542) (lf 67626072694811) (lf 67626072694811)) (lf 3408225)) (node (node (lf 102815008776331) (lf 9298276025712291807322) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819226783) (lf 747672310437429256) (lf 12819226783) (lf 12819226783)) (node (lf 958573) (lf 765702102109732900) (lf 958573) (lf 958573)) (lf 9371720687753653223440)) (node (node (lf 96218610196615) (lf 1157518572252381198) (lf 96218610196615) (lf 96218610196615)) (node (lf 181424653697099) (lf 909805195020632078) (lf 181424653697099) (lf 181424653697099)) (node (lf 66528305913909) (lf 909835981883523142) (lf 66528305913909) (lf 66528305913909)) (lf 8043555121041219354652)))) (node (node (node (node (lf 9463472261) (lf 8855419025868775440412) (lf 9463472261) (lf 9463472261)) (node (lf 11879653541) (lf 91270269943828) (lf 11879653541) (lf 11879653541)) (node (lf 114912724082885) (lf 882783597793673230) (lf 114912724082885) (lf 114912724082885)) (node (lf 114852675792889672658288700) (lf 129750157590610) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 112711552835723) (lf 9371864818334892130348) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959783715651750) (lf 909817295487451172) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 46734814781461) (lf 93463991631892) (lf 46734814781461) (lf 46734814781461)) (lf 3424553)) (node (node (lf 679959) (lf 9371909862027747311674) (lf 679959) (lf 679959)) (node (lf 67624059232299) (lf 17247944786) (lf 67624059232299) (lf 67624059232299)) (node (lf 14832804045) (lf 82471560036374) (lf 14832804045) (lf 14832804045)) (lf 3375481)) (node (node (lf 52228882915351) (lf 1157516372826439688) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105521) (lf 882782497342128140) (lf 2105521) (lf 2105521)) (node (lf 62129722466349) (lf 90167872995364) (lf 62129722466349) (lf 62129722466349)) (lf 7896134284241535614992))) (node (node (node (lf 13356032135) (lf 6862999530218191224862) (lf 13356032135) (lf 13356032135)) (node (lf 102266125508746) (lf 10805493780) (lf 102266125508746) (lf 102266125508746)) (node (lf 8707854109071898132620) (lf 693636807732150292) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1056889)) (node (node (lf 7527046286980976582788) (lf 7600959373956556062766) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879702673) (lf 891803996489564198) (lf 11879702673) (lf 11879702673)) (node (lf 119311441649815) (lf 1071965570347876372) (lf 119311441649815) (lf 119311441649815)) (lf 3408193)) (node (node (lf 118208171548823) (lf 9372026965513663807564) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094009373) (lf 630578715964833800) (lf 4094009373) (lf 4094009373)) (node (lf 14967070879) (lf 8707610884998695272474) (lf 14967070879) (lf 14967070879)) (lf 3539325)) (node (node (lf 8191210140627843104918) (lf 1157509776025010188) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630279) (lf 6125057699778824273932) (lf 1630279) (lf 1630279)) (node (lf 1648386740367253550) (lf 91267653058598) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 6420223625954293252120))) (node (node (node (lf 110512261111941) (lf 8043681222930297585694) (lf 110512261111941) (lf 110512261111941)) (node (lf 97318390243469) (lf 88520753365014) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405532717199) (lf 882790193923571732) (lf 131405532717199) (lf 131405532717199)) (lf 3326217)) (node (node (lf 113811198697611) (lf 9298239972726016966702) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416622757) (lf 93469293559850) (lf 12416622757) (lf 12416622757)) (node (lf 14564384921) (lf 130849669234708) (lf 14564384921) (lf 14564384921)) (lf 3195211)) (node (node (lf 7969822190145161576584) (lf 9372026969911710318676) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228309039) (lf 74774978134024) (lf 4228309039) (lf 4228309039)) (node (lf 2105567) (lf 1062934182240288794) (lf 2105567) (lf 2105567)) (lf 6420178585559972954128)) (node (node (lf 95119098552453) (lf 141296640360460) (lf 95119098552453) (lf 95119098552453)) (node (lf 119310502125765) (lf 76973599244300) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194349) (lf 909834882371895364) (lf 16175194349) (lf 16175194349)) (lf 6862900449926877265948))) (node (node (node (lf 11476787339) (lf 9371765736944066543656) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510375) (lf 1157554856941944858) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436416017) (lf 1071946878649925652) (lf 5436416017) (lf 5436416017)) (lf 3424537)) (node (node (lf 82208726765350394861289480) (lf 9371900852629469298742) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8120639543) (lf 1157554859894734918) (lf 8120639543) (lf 8120639543)) (node (lf 122060556427466) (lf 6272640665065582018582) (lf 122060556427466) (lf 122060556427466)) (lf 3514795)) (node (node (lf 981871590655615114) (lf 9372081028500401651824) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 499761) (lf 882780299258789896) (lf 499761) (lf 499761)) (node (lf 958501) (lf 7453367401470543560740) (lf 958501) (lf 958501)) (lf 7600842263873569800208)) (node (node (lf 95668787273862) (lf 1157533965415399438) (lf 95668787273862) (lf 95668787273862)) (node (lf 113813212455051) (lf 78073110364174) (lf 113813212455051) (lf 113813212455051)) (node (lf 66528440148023) (lf 108859436449862) (lf 66528440148023) (lf 66528440148023)) (lf 7895990175650529263644)))) (node (node (node (node (lf 13221601413) (lf 9372026939125384740892) (lf 13221601413) (lf 13221601413)) (node (lf 12416524425) (lf 107762944606228) (lf 12416524425) (lf 12416524425)) (node (lf 130305886871749) (lf 891790799330131982) (lf 130305886871749) (lf 130305886871749)) (node (lf 140754468700348) (lf 7919796306) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 95118293082253) (lf 9371873825534146887724) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959233624260750) (lf 90168611192868) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120960776315076) (lf 93466675986452) (lf 120960776315076) (lf 120960776315076)) (lf 3244331)) (node (node (lf 5704458261) (lf 9371927876426256826426) (lf 5704458261) (lf 5704458261)) (node (lf 12685107371) (lf 141303082827884) (lf 12685107371) (lf 12685107371)) (node (lf 14832738461) (lf 82471560314902) (lf 14832738461) (lf 14832738461)) (lf 3473785)) (node (node (lf 86441664234464075638292494) (lf 891801246032773128) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 46734412161093) (lf 1062926485121302540) (lf 46734412161093) (lf 46734412161093)) (node (lf 139104127393965) (lf 1062939680201080868) (lf 139104127393965) (lf 139104127393965)) (lf 9371909838938003128336))) (node (node (node (lf 40133852274697) (lf 9150404802561591132190) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403964965) (lf 1157515274254319638) (lf 59926403964965) (lf 59926403964965)) (node (lf 43435743043599) (lf 882787994900283412) (lf 43435743043599) (lf 43435743043599)) (lf 2105593)) (node (node (lf 43433863553039) (lf 7822347324439237607470) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686381) (lf 141298384912422) (lf 16174686381) (lf 16174686381)) (node (lf 122060287959190) (lf 1062960569982205972) (lf 122060287959190) (lf 122060287959190)) (lf 3522881)) (node (node (lf 819742003801809030) (lf 8855401038958056620110) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12685107373) (lf 639585919380340744) (lf 12685107373) (lf 12685107373)) (node (lf 17114587343) (lf 7453367395972985421850) (lf 17114587343) (lf 17114587343)) (lf 3506559)) (node (node (lf 270367) (lf 1157516373094875148) (lf 270367) (lf 270367)) (node (lf 118211393167559) (lf 765688907970199564) (lf 118211393167559) (lf 118211393167559)) (node (lf 140203907735727) (lf 891806190211219498) (lf 140203907735727) (lf 140203907735727)) (lf 9371765728147973521432))) (node (node (node (lf 110512261243017) (lf 8043708244528061857822) (lf 110512261243017) (lf 110512261243017)) (node (lf 130303739076749) (lf 747686059164614682) (lf 130303739076749) (lf 130303739076749)) (node (lf 131406606491791) (lf 1062934181702746132) (lf 131406606491791) (lf 131406606491791)) (lf 3326221)) (node (node (lf 113811198828687) (lf 7896026217641687826484) (lf 113811198828687) (lf 113811198828687)) (node (lf 65424767508519) (lf 93469293854762) (lf 65424767508519) (lf 65424767508519)) (node (lf 16711885001) (lf 8188231700) (lf 16711885001) (lf 16711885001)) (lf 3342667)) (node (node (lf 32437673631771) (lf 9371927891819419615318) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341855) (lf 675614719083724808) (lf 8523341855) (lf 8523341855)) (node (lf 2105565) (lf 747687703600218148) (lf 2105565) (lf 2105565)) (lf 7895918111459421437968)) (node (node (lf 94569275629700) (lf 141296773791758) (lf 94569275629700) (lf 94569275629700)) (node (lf 14564270279) (lf 76973733740556) (lf 14564270279) (lf 14564270279)) (node (lf 16175177937) (lf 1071964470836346948) (lf 16175177937) (lf 16175177937)) (lf 8043492070646436053020))) (node (node (node (lf 13624500363) (lf 7527055302971760164908) (lf 13624500363) (lf 13624500363)) (node (lf 131403519221927) (lf 141297579884570) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948559) (lf 765703198936973332) (lf 16174948559) (lf 16174948559)) (lf 3391773)) (node (node (lf 79724190736521) (lf 9372062982216054931510) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639513) (lf 141300532723782) (lf 8120639513) (lf 8120639513)) (node (lf 120960977551514) (lf 765694407810039830) (lf 120960977551514) (lf 120960977551514)) (lf 3285391)) (node (node (lf 1286173) (lf 88521021857818) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 909801899304763400) (lf 1564857) (lf 1564857)) (node (lf 16174882985) (lf 882795694837497892) (lf 16174882985) (lf 16174882985)) (lf 7896026197850478526480)) (node (node (lf 22542605918217) (lf 1157554856136638478) (lf 22542605918217) (lf 22542605918217)) (node (lf 981897982156300426) (lf 7231799294908138962958) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1684415537855774774) (lf 108859839381574) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 9371765730346996776988)))) (node (node (node (node (lf 10134560903) (lf 6862963501421172195358) (lf 10134560903) (lf 10134560903)) (node (lf 163830319906859) (lf 17247649812) (lf 163830319906859) (lf 163830319906859)) (node (lf 130306155323589) (lf 1071934784022396942) (lf 130306155323589) (lf 130306155323589)) (node (lf 69827243728991) (lf 129750291873900) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 112710479093893) (lf 9372080991117006307372) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288703017) (lf 141298250973220) (lf 3288703017) (lf 3288703017)) (node (lf 14765695172) (lf 1062957271447273492) (lf 14765695172) (lf 14765695172)) (lf 3391789)) (node (node (lf 46731190542357) (lf 9372062984415078187066) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819325083) (lf 141303217029230) (lf 12819325083) (lf 12819325083)) (node (lf 6376087583) (lf 7453223280784909303834) (lf 6376087583) (lf 6376087583)) (lf 3219847)) (node (node (lf 87421577519247) (lf 141296371646472) (lf 87421577519247) (lf 87421577519247)) (node (lf 117111747322053) (lf 76974001389580) (lf 117111747322053) (lf 117111747322053)) (node (lf 138554371571884) (lf 765703201621360678) (lf 138554371571884) (lf 138554371571884)) (lf 9372080975723843518480))) (node (node (node (lf 110510650499207) (lf 7600896314765679738910) (lf 110510650499207) (lf 110510650499207)) (node (lf 90673421238059478307602444) (lf 1157536164975558678) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912858300615) (lf 1062931982679457812) (lf 114912858300615) (lf 114912858300615)) (lf 3350935)) (node (node (lf 1216014783430770703) (lf 9371873826633658515502) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12550856885) (lf 91270270599206) (lf 12550856885) (lf 12550856885)) (node (lf 8120901719) (lf 130849266352148) (lf 8120901719) (lf 8120901719)) (lf 3227975)) (node (node (lf 963870386419851398) (lf 8855419053356566134862) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12685058205) (lf 882780298318872584) (lf 12685058205) (lf 12685058205)) (node (lf 778329) (lf 882790197145141274) (lf 778329) (lf 778329)) (lf 8043465042451602014224)) (node (node (lf 1319071) (lf 1157532865769537548) (lf 1319071) (lf 1319071)) (node (lf 117661570236615) (lf 882782500697964556) (lf 117661570236615) (lf 117661570236615)) (node (lf 131957436039342) (lf 1062942977796227114) (lf 131957436039342) (lf 131957436039342)) (lf 7896134288639582126104))) (node (node (node (lf 7379454317793297612932) (lf 9371909846634584522782) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8707709976289488486540) (lf 882794047985975322) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125297806) (lf 84670582833172) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3326223)) (node (node (lf 7600842271574581174410) (lf 9371909858729212428340) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12416639127) (lf 107762944720964) (lf 12416639127) (lf 12416639127)) (node (lf 67626206978123) (lf 693636813771980822) (lf 67626206978123) (lf 67626206978123)) (lf 3277139)) (node (node (lf 50031738740763) (lf 9372062999808240975958) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325179) (lf 8707556831907562078216) (lf 17114325179) (lf 17114325179)) (node (lf 1777825) (lf 747687706016137252) (lf 1777825) (lf 1777825)) (lf 7527046280379342618640)) (node (node (lf 161631296618535) (lf 738678859104550926) (lf 161631296618535) (lf 161631296618535)) (node (lf 13490495625) (lf 747675606019375118) (lf 13490495625) (lf 13490495625)) (node (lf 68727597867093) (lf 1062957271984472132) (lf 68727597867093) (lf 68727597867093)) (lf 9371657643955939688476))) (node (node (node (lf 42334217707533) (lf 8855220876281263800364) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015105904783) (lf 141297579933722) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027432081) (lf 91264968343572) (lf 14027432081) (lf 14027432081)) (lf 3490079)) (node (node (lf 7674566190327676371080) (lf 9298077849736501100602) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622839) (lf 141300801110090) (lf 16711622839) (lf 16711622839)) (node (lf 8389369941) (lf 891795195094941718) (lf 8389369941) (lf 8389369941)) (lf 3408241)) (node (node (lf 85837127663781805736230924) (lf 1157502079175065608) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548473) (lf 74774710206472) (lf 1548473) (lf 1548473)) (node (lf 16107765928) (lf 909817290185850916) (lf 16107765928) (lf 16107765928)) (lf 7896044212248988041232)) (node (node (lf 97318121824421) (lf 141296774594574) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679437) (lf 693632413443768334) (lf 1679437) (lf 1679437)) (node (lf 69827377979483) (lf 111058593923146) (lf 69827377979483) (lf 69827377979483)) (lf 9150422815860589019164))))) (node (node (node (node (node (lf 1138821) (lf 9371864809538799108124) (lf 1138821) (lf 1138821)) (node (lf 12416524455) (lf 88521021014036) (lf 12416524455) (lf 12416524455)) (node (lf 59928551661581) (lf 738668411999256590) (lf 59928551661581) (lf 59928551661581)) (node (lf 1702429936633724986) (lf 111058594201674) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 112709673787531) (lf 7600977387255553949740) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403384938639) (lf 1157532867380150308) (lf 131403384938639) (lf 131403384938639)) (node (lf 1522266157846528083) (lf 882798990016725012) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3260711)) (node (node (lf 221205) (lf 8043744288718243676218) (lf 221205) (lf 221205)) (node (lf 16711622825) (lf 141303216980050) (lf 16711622825) (lf 16711622825)) (node (lf 14832853197) (lf 1071939182068908054) (lf 14832853197) (lf 14832853197)) (lf 3252619)) (node (node (lf 1302559) (lf 725164211529007112) (lf 1302559) (lf 1302559)) (node (lf 1515681) (lf 5682236762817187397644) (lf 1515681) (lf 1515681)) (node (lf 7584194605) (lf 1062939679261343780) (lf 7584194605) (lf 7584194605)) (lf 7600977371862391160848))) (node (node (node (lf 13355835527) (lf 7600842271570151194654) (lf 13355835527) (lf 13355835527)) (node (lf 837765199746654346) (lf 10805477396) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 130306960629901) (lf 1071934784425279502) (lf 130306960629901) (lf 130306960629901)) (lf 2105473)) (node (node (lf 7527046280383705464964) (lf 8855274920576303972398) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7583703057) (lf 1157518573862993958) (lf 7583703057) (lf 7583703057)) (node (lf 47834326425623) (lf 909835981346619412) (lf 47834326425623) (lf 47834326425623)) (lf 3359035)) (node (node (lf 47832447000599) (lf 8043708269816829296716) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107771) (lf 10805526644) (lf 8389107771) (lf 8389107771)) (node (lf 14967070935) (lf 738675009471676442) (lf 14967070935) (lf 14967070935)) (lf 3416479)) (node (node (lf 105014031999119) (lf 141296639574028) (lf 105014031999119) (lf 105014031999119)) (node (lf 112163609419908) (lf 7231817308207136849932) (lf 112163609419908) (lf 112163609419908)) (node (lf 62129856700463) (lf 1071947978161930278) (lf 62129856700463) (lf 62129856700463)) (lf 6862900447727854010392))) (node (node (node (lf 110510650499205) (lf 9297996769550045495326) (lf 110510650499205) (lf 110510650499205)) (node (lf 130303739125925) (lf 88520753315862) (lf 130303739125925) (lf 130303739125925)) (node (lf 113813078204559) (lf 738675003700232212) (lf 113813078204559) (lf 113813078204559)) (lf 3547567)) (node (node (lf 113811198713999) (lf 8855419035764380090414) (lf 113811198713999) (lf 113811198713999)) (node (lf 1482805) (lf 891806195512819754) (lf 1482805) (lf 1482805)) (node (lf 14564384981) (lf 129750157590548) (lf 14564384981) (lf 14564384981)) (lf 3457353)) (node (node (lf 101715094462601) (lf 9372026966613175435342) (lf 101715094462601) (lf 101715094462601)) (node (lf 4228341807) (lf 1071931485487005704) (lf 4228341807) (lf 4228341807)) (node (lf 1827037) (lf 1071941381092163610) (lf 1827037) (lf 1827037)) (lf 8043483056850111528976)) (node (node (lf 3020234789) (lf 141296640081932) (lf 3020234789) (lf 3020234789)) (node (lf 40136939708425) (lf 909804098328018956) (lf 40136939708425) (lf 40136939708425)) (node (lf 111225898279995991998988336) (lf 93466676592682) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 6346391615862070296604))) (node (node (node (lf 11476770955) (lf 9372026940224896368670) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810471) (lf 88521021472794) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965261) (lf 909817289648668692) (lf 7583965261) (lf 7583965261)) (lf 3522833)) (node (node (lf 26939175854093) (lf 7896134305132256542774) (lf 26939175854093) (lf 26939175854093)) (node (lf 105015642742935) (lf 141300398506052) (lf 105015642742935) (lf 105015642742935)) (node (lf 67626072629275) (lf 738672810045767702) (lf 67626072629275) (lf 67626072629275)) (lf 3440993)) (node (node (lf 120407194820747) (lf 9372063002007264231514) (lf 120407194820747) (lf 120407194820747)) (node (lf 17114325167) (lf 8707610875103090622472) (lf 17114325167) (lf 17114325167)) (node (lf 892997) (lf 765702104391434276) (lf 892997) (lf 892997)) (lf 6862972500923845558288)) (node (node (lf 100616656707719) (lf 882794047180668942) (lf 100616656707719) (lf 100616656707719)) (node (lf 181425459003467) (lf 78070828662798) (lf 181425459003467) (lf 181425459003467)) (node (lf 8389566517) (lf 909835984165224518) (lf 8389566517) (lf 8389566517)) (lf 9371720694350722990108)))) (node (node (node (node (lf 11074084997) (lf 9150566931048665137180) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 141298384551956) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306155323595) (lf 8707745986390446866446) (lf 130306155323595) (lf 130306155323595)) (node (lf 114852675792889672121417788) (lf 129750291808338) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86321394720901) (lf 7896134299634698403884) (lf 86321394720901) (lf 86321394720901)) (node (lf 8781442908838841073806) (lf 1157536165915082788) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 64327135158293) (lf 1062942977795899412) (lf 64327135158293) (lf 64327135158293)) (lf 3457321)) (node (node (lf 679963) (lf 8855419042361449857082) (lf 679963) (lf 679963)) (node (lf 67624193450027) (lf 17247977554) (lf 67624193450027) (lf 67624193450027)) (node (lf 16980353237) (lf 1062931983217033238) (lf 16980353237) (lf 16980353237)) (lf 3408249)) (node (node (lf 34636696870927) (lf 765700456466169864) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105505) (lf 891789696731086860) (lf 2105505) (lf 2105505)) (node (lf 68726792233005) (lf 90168141430820) (lf 68726792233005) (lf 68726792233005)) (lf 8043708236831480463376))) (node (node (node (lf 7305658333200028598407) (lf 8043591150937750011934) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102266259726474) (lf 17247944724) (lf 102266259726474) (lf 102266259726474)) (node (lf 8707854109071898083468) (lf 738672804676943892) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1056881)) (node (node (lf 1171471) (lf 7600977388355065577518) (lf 1171471) (lf 1171471)) (node (lf 16174686383) (lf 1157533967026012198) (lf 16174686383) (lf 16174686383)) (node (lf 122609976533143) (lf 108859436351508) (lf 122609976533143) (lf 122609976533143)) (lf 3440961)) (node (node (lf 118207768879239) (lf 9372062994310682837068) (lf 118207768879239) (lf 118207768879239)) (node (lf 8389107757) (lf 5682227753418909384712) (lf 8389107757) (lf 8389107757)) (node (lf 14967038159) (lf 765696604551594010) (lf 14967038159) (lf 14967038159)) (lf 3359103)) (node (node (lf 8191210140627843104910) (lf 738678858970333196) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 179225630408775) (lf 738667310205927436) (lf 179225630408775) (lf 179225630408775)) (node (lf 1648379043718479918) (lf 882798990956462122) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 6420241640352802766872))) (node (node (node (lf 92919001391241) (lf 7600977379558972555294) (lf 92919001391241) (lf 92919001391241)) (node (lf 130304007577765) (lf 141297311498262) (lf 130304007577765) (lf 130304007577765)) (node (lf 131406606491847) (lf 891797393312530452) (lf 131406606491847) (lf 131406606491847)) (lf 3178765)) (node (node (lf 96217938911367) (lf 9372026949020989390894) (lf 96217938911367) (lf 96217938911367)) (node (lf 12685058213) (lf 1157554858015686698) (lf 12685058213) (lf 12685058213)) (node (lf 14564368585) (lf 130849803452436) (lf 14564368585) (lf 14564368585)) (lf 3244363)) (node (node (lf 972878685320454280) (lf 9372081013107238862932) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228309023) (lf 6124994647185017716744) (lf 4228309023) (lf 4228309023)) (node (lf 1826977) (lf 7231871364596804927524) (lf 1826977) (lf 1826977)) (lf 6862900443329807499280)) (node (node (lf 99517145063557) (lf 141296640376844) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490512069) (lf 76973733462028) (lf 13490512069) (lf 13490512069)) (node (lf 132507192107185) (lf 909834884653596740) (lf 132507192107185) (lf 132507192107185)) (lf 7379409283991684235292))) (node (node (node (lf 13624270987) (lf 9371864816135868874792) (lf 13624270987) (lf 13624270987)) (node (lf 97318524510351) (lf 1071945232335880218) (lf 97318524510351) (lf 97318524510351)) (node (lf 7583965201) (lf 90167738400788) (lf 7583965201) (lf 7583965201)) (lf 3473689)) (node (node (lf 82209907429036952849072140) (lf 8855401025763917086774) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639541) (lf 1157555959406379078) (lf 8120639541) (lf 8120639541)) (node (lf 999920078253801626) (lf 747680007018823702) (lf 999920078253801626) (lf 999920078253801626)) (lf 3539297)) (node (node (lf 981886983952629915) (lf 9372081032898448162936) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 466993) (lf 891787498513547272) (lf 466993) (lf 466993)) (node (lf 565285) (lf 882795692421578788) (lf 565285) (lf 565285)) (lf 7822203192758487072784)) (node (node (lf 100066833784966) (lf 1157536164438687758) (lf 100066833784966) (lf 100066833784966)) (node (lf 120410282221707) (lf 78073244581902) (lf 120410282221707) (lf 120410282221707)) (node (lf 69826975031351) (lf 1062958371496099910) (lf 69826975031351) (lf 69826975031351)) (lf 8043564128240474112028)))) (node (node (node (node (lf 13221798021) (lf 9372080982320913285148) (lf 13221798021) (lf 13221798021)) (node (lf 6789194545579406164104) (lf 141300398063636) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 112713566560397) (lf 909805195557945358) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153060608667254972) (lf 8188231762) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 112710479126669) (lf 9371909854331165917228) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719405) (lf 1157554857613033508) (lf 3288719405) (lf 3288719405)) (node (lf 120960776315076) (lf 891820483057057812) (lf 120960776315076) (lf 120960776315076)) (lf 3309867)) (node (node (lf 3557007381) (lf 9298239979323086733370) (lf 3557007381) (lf 3557007381)) (node (lf 12685107355) (lf 129753177604204) (lf 12685107355) (lf 12685107355)) (node (lf 6376087639) (lf 6125057707475405668378) (lf 6376087639) (lf 6376087639)) (lf 3506553)) (node (node (lf 86441664369572614550798358) (lf 1157533965012746248) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 5167980613) (lf 1071933684510261260) (lf 5167980613) (lf 5167980613)) (node (lf 138554573168844) (lf 90167873273892) (lf 138554573168844) (lf 138554573168844)) (lf 9298140877041540218896))) (node (node (node (lf 40134926016521) (lf 9371765731446508404766) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538124898317) (lf 1157516373765963798) (lf 33538124898317) (lf 33538124898317)) (node (lf 61028197556239) (lf 891795194289242132) (lf 61028197556239) (lf 61028197556239)) (lf 2105585)) (node (node (lf 43433863667727) (lf 7896134300734210031662) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879653521) (lf 1157554857747251238) (lf 11879653521) (lf 11879653521)) (node (lf 118761685827734) (lf 1071967769371164692) (lf 118761685827734) (lf 118761685827734)) (lf 3547567)) (node (node (lf 963857191877664902) (lf 9150548944137946316878) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12685107357) (lf 675614712372822024) (lf 12685107357) (lf 12685107357)) (node (lf 14966972575) (lf 882790194863439898) (lf 14966972575) (lf 14966972575)) (lf 3539327)) (node (node (lf 270365) (lf 765700456734605324) (lf 270365) (lf 270365)) (node (lf 113812943986823) (lf 7453367388276404027404) (lf 113812943986823) (lf 113812943986823)) (node (lf 132507191861423) (lf 891806192492920874) (lf 132507191861423) (lf 132507191861423)) (lf 8043618169236979400728))) (node (node (node (lf 6198790635083801870468) (lf 8855364983772758523934) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6936768500368374268044) (lf 1157516374034399258) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297862) (lf 1071941381091704852) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3211535)) (node (node (lf 6420178585566483398790) (lf 9371765743541136310324) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65425170161703) (lf 141298653642794) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564270233) (lf 6051225692985136201750) (lf 14564270233) (lf 14564270233)) (lf 3391821)) (node (node (lf 50029859676187) (lf 9150666042126304673878) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325111) (lf 6125012661583527231496) (lf 12819325111) (lf 12819325111)) (node (lf 1810593) (lf 8707610890496253411364) (lf 1810593) (lf 1810593)) (lf 8043492064049366286352)) (node (node (lf 98967322140804) (lf 1157507577135939598) (lf 98967322140804) (lf 98967322140804)) (node (lf 13490512009) (lf 675618010907705358) (lf 13490512009) (lf 13490512009)) (node (lf 16175177905) (lf 107759924822084) (lf 16175177905) (lf 16175177905)) (lf 8855148809891132719132))) (node (node (node (lf 1155085) (lf 7600842279266732589100) (lf 1155085) (lf 1155085)) (node (lf 105015105904807) (lf 88521021767706) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027448465) (lf 882796790993436692) (lf 14027448465) (lf 14027448465)) (lf 3440925)) (node (node (lf 97316511015053) (lf 9372080996614564446262) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639157) (lf 141300800831562) (lf 12416639157) (lf 12416639157)) (node (lf 122060489179290) (lf 882787995840184342) (lf 122060489179290) (lf 122060489179290)) (lf 3309935)) (node (node (lf 15944730714125) (lf 141303082745889) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564849) (lf 1062924286098554888) (lf 1564849) (lf 1564849)) (node (lf 16711753897) (lf 882795695105933348) (lf 16711753897) (lf 16711753897)) (lf 9150404794865009737744)) (node (node (lf 31338833174537) (lf 1157555955648282638) (lf 31338833174537) (lf 31338833174537)) (node (lf 113263389532298) (lf 675618014934253582) (lf 113263389532298) (lf 113263389532298)) (node (lf 2039929) (lf 1062960569982271562) (lf 2039929) (lf 2039929)) (lf 7527109337371195686940)))) (node (node (node (node (lf 11208302727) (lf 7527046288075924013086) (lf 11208302727) (lf 11208302727)) (node (lf 163831125213227) (lf 129753177489428) (lf 163831125213227) (lf 163831125213227)) (node (lf 114912724033677) (lf 78073110872078) (lf 114912724033677) (lf 114912724033677)) (node (lf 115457138711704186097745982) (lf 129750560309356) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 112711552835717) (lf 7896026214343152943150) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288702993) (lf 141298250989604) (lf 3288702993) (lf 3288702993)) (node (lf 120960776315076) (lf 1071964470836232212) (lf 120960776315076) (lf 120960776315076)) (lf 3457325)) (node (node (lf 46732801155093) (lf 9372080998813587701818) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911211163) (lf 141303217045614) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376054815) (lf 738675006787321882) (lf 6376054815) (lf 6376054815)) (lf 3244411)) (node (node (lf 105014032031895) (lf 1157554855733985288) (lf 105014032031895) (lf 105014032031895)) (node (lf 112713432342661) (lf 5682272791614206427148) (lf 112713432342661) (lf 112713432342661)) (node (lf 1135039063399170220) (lf 882796791933206566) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 5829873772398985314328))) (node (node (node (lf 110511187370119) (lf 7822257243650597011486) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318390292645) (lf 88520753037334) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858300559) (lf 1071939182068416532) (lf 114912858300559) (lf 114912858300559)) (lf 3416479)) (node (node (lf 96216999387275) (lf 8855392014166615818286) (lf 96216999387275) (lf 96216999387275)) (node (lf 1499317) (lf 141298385207334) (lf 1499317) (lf 1499317)) (node (lf 8120901717) (lf 7785299988) (lf 8120901717) (lf 8120901717)) (lf 3260743)) (node (node (lf 13745439023113) (lf 9150566958536455831630) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091061) (lf 891787497707831304) (lf 16980091061) (lf 16980091061)) (node (lf 778321) (lf 882790197547794458) (lf 778321) (lf 778321)) (lf 5829873768000938803216)) (node (node (lf 1319069) (lf 891801246301208588) (lf 1319069) (lf 1319069)) (node (lf 113263121064070) (lf 882782500966400012) (lf 113263121064070) (lf 113263121064070)) (node (lf 1144046262788145326) (lf 1071950177185185834) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 9298140881439586730008))) (node (node (node (lf 7379454317793767399558) (lf 8855419026968287068190) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8707709974640019669132) (lf 891801247240732698) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125265038) (lf 747687700647411732) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3408145)) (node (node (lf 7600842271574581174406) (lf 9372026952319524274228) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 101717107859607) (lf 1157554859760517188) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626341195851) (lf 6125057705276382412822) (lf 67626341195851) (lf 67626341195851)) (lf 3293523)) (node (node (lf 102815008792731) (lf 9372081014206750490710) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819292335) (lf 6125057697579801018376) (lf 12819292335) (lf 12819292335)) (node (lf 2105553) (lf 747687706284572708) (lf 2105553) (lf 2105553)) (lf 7600833256674315042832)) (node (node (lf 161631833489447) (lf 747686058359308302) (lf 161631833489447) (lf 161631833489447)) (node (lf 14564270217) (lf 765690004797292558) (lf 14564270217) (lf 14564270217)) (node (lf 68727597867061) (lf 1071964471239229508) (lf 68727597867061) (lf 68727597867061)) (lf 6420223628153316507676))) (node (node (node (lf 42334217805837) (lf 9371729710346070769708) (lf 42334217805837) (lf 42334217805837)) (node (lf 131404458746027) (lf 747687708901818404) (lf 131404458746027) (lf 131404458746027)) (node (lf 16174948553) (lf 1062940778772611092) (lf 16174948553) (lf 16174948553)) (lf 3178789)) (node (node (lf 7674638256168252850316) (lf 7896134307331279798330) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622761) (lf 141300801126474) (lf 12416622761) (lf 12416622761)) (node (lf 6241820701) (lf 891795197376643094) (lf 6241820701) (lf 6241820701)) (lf 3441009)) (node (node (lf 121506572230797) (lf 725157614459142152) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548465) (lf 74774978641928) (lf 1548465) (lf 1548465)) (node (lf 16644636840) (lf 8707773020082839044132) (lf 16644636840) (lf 16644636840)) (lf 8043618164838932889616)) (node (node (lf 101716168335525) (lf 88520216494094) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928820162635) (lf 8707556835206096961550) (lf 59928820162635) (lf 59928820162635)) (node (lf 69827377979451) (lf 111058862358602) (lf 69827377979451) (lf 69827377979451)) (lf 9297996768450533867548))))) (node (node (node (node (node (lf 1138823) (lf 8043708243428550230044) (lf 1138823) (lf 1138823)) (node (lf 11342766217) (lf 141297579147284) (lf 11342766217) (lf 11342766217)) (node (lf 100344237589254090412032012) (lf 747675608972312590) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727732084845) (lf 111058862637130) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 95118293049483) (lf 8043699245025388494892) (lf 95118293049483) (lf 95118293049483)) (node (lf 131404458745999) (lf 891802896977936420) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 891806189405683732) (lf 1744981) (lf 1744981)) (lf 3309863)) (node (node (lf 679957) (lf 9150548933142830039098) (lf 679957) (lf 679957)) (node (lf 16711622809) (lf 10805477458) (lf 16711622809) (lf 16711622809)) (node (lf 16980353243) (lf 82471157383190) (lf 16980353243) (lf 16980353243)) (lf 3277175)) (node (node (lf 17044242358287) (lf 738678858701897736) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105529) (lf 639588118403596300) (lf 2105529) (lf 2105529)) (node (lf 68727060930637) (lf 1071946878650302500) (lf 68727060930637) (lf 68727060930637)) (lf 7896125277042280857616))) (node (node (node (lf 11208417415) (lf 7895990176750040891422) (lf 11208417415) (lf 11208417415)) (node (lf 102266259734699) (lf 8657993748) (lf 102266259734699) (lf 102266259734699)) (node (lf 8707854109071898132676) (lf 78073245368334) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1056895)) (node (node (lf 7527046286980976582794) (lf 9297996778346138517550) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702701) (lf 882796797234806822) (lf 11879702701) (lf 11879702701)) (node (lf 65426781003799) (lf 108857154650132) (lf 65426781003799) (lf 65426781003799)) (lf 3350935)) (node (node (lf 5838921751) (lf 8855365009061525962828) (lf 5838921751) (lf 5838921751)) (node (lf 4094074909) (lf 17247977588) (lf 4094074909) (lf 4094074909)) (node (lf 14967070927) (lf 6272640667264605274138) (lf 14967070927) (lf 14967070927)) (lf 3473789)) (node (node (lf 122606218043535) (lf 1157507577001721868) (lf 122606218043535) (lf 122606218043535)) (node (lf 116561655931012) (lf 8707556834106585333772) (lf 116561655931012) (lf 116561655931012)) (node (lf 69826438094895) (lf 91267250405414) (lf 69826438094895) (lf 69826438094895)) (lf 7895918115857467949080))) (node (node (node (lf 92919001325701) (lf 9371783745845017919518) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304812884139) (lf 141297311449110) (lf 130304812884139) (lf 130304812884139)) (node (lf 131406606491851) (lf 747682203089190932) (lf 131406606491851) (lf 131406606491851)) (lf 3383707)) (node (node (lf 96217938911371) (lf 9298140893534214635566) (lf 96217938911371) (lf 96217938911371)) (node (lf 11363716799950966136868) (lf 1157533967294447658) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14564384969) (lf 129750291808276) (lf 14564384969) (lf 14564384969)) (lf 3539273)) (node (node (lf 119307280507017) (lf 9372062995410194464846) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228341791) (lf 74774575480840) (lf 4228341791) (lf 4228341791)) (node (lf 1827033) (lf 84670180638746) (lf 1827033) (lf 1827033)) (lf 9371648630159615164432)) (node (node (lf 1315079681447624741) (lf 1157554856002420748) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 12101460473106039078920) (lf 1062926485121810444) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 13577380161132323012656) (lf 891820483862380612) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 6420178592157042720796))) (node (node (node (lf 13624254603) (lf 9372080983420424912926) (lf 13624254603) (lf 13624254603)) (node (lf 61026049810447) (lf 141297579606042) (lf 61026049810447) (lf 61026049810447)) (node (lf 5436448785) (lf 90165456699412) (lf 5436448785) (lf 5436448785)) (lf 3391763)) (node (node (lf 44531361898509) (lf 9150512902146787754038) (lf 44531361898509) (lf 44531361898509)) (node (lf 855785096552431766) (lf 1157536168196784198) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 121510733373595) (lf 738672810179985430) (lf 121510733373595) (lf 121510733373595)) (lf 3473761)) (node (node (lf 120409073901723) (lf 9372081016405773746266) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325151) (lf 747672312719130632) (lf 17114325151) (lf 17114325151)) (node (lf 892965) (lf 765702104525652004) (lf 892965) (lf 892965)) (lf 7379481334988652527632)) (node (node (lf 100617059360903) (lf 1157532865903755278) (lf 100617059360903) (lf 100617059360903)) (node (lf 181425459019851) (lf 1062927584632930318) (lf 181425459019851) (lf 181425459019851)) (node (lf 69827109511255) (lf 1062958370959016006) (lf 69827109511255) (lf 69827109511255)) (lf 7527055294175667142684)))) (node (node (node (node (lf 13221568645) (lf 9298140883638609985564) (lf 13221568645) (lf 13221568645)) (node (lf 12416524453) (lf 93469293232148) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082829) (lf 882783600075374606) (lf 114912724082829) (lf 114912724082829)) (node (lf 114852675792886373586534460) (lf 129750560243794) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 95117487743109) (lf 8043708252224643252268) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781505959783715651726) (lf 90165456699425) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 64327135043605) (lf 93466273333268) (lf 64327135043605) (lf 64327135043605)) (lf 3506473)) (node (node (lf 1234031379621265428) (lf 9150566947541339553850) (lf 1234031379621265428) (lf 1234031379621265428)) (node (lf 67623924883483) (lf 1157555961956515948) (lf 67623924883483) (lf 67623924883483)) (node (lf 14832803997) (lf 1071939182471790614) (lf 14832803997) (lf 14832803997)) (lf 3424633)) (node (node (lf 52228882915343) (lf 882794046778015752) (lf 52228882915343) (lf 52228882915343)) (node (lf 9445588753034933305504) (lf 909804095509004300) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 139104396091597) (lf 1062939679798427684) (lf 139104396091597) (lf 139104396091597)) (lf 9371873810140984098832))) (node (node (node (lf 1122313) (lf 7896026205547059920926) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 1157509776696098838) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 747680004065902612) (lf 1695823) (lf 1695823)) (lf 2105599)) (node (node (lf 25840603766799) (lf 7896125293534955274286) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879686313) (lf 1157536166049300518) (lf 11879686313) (lf 11879686313)) (node (lf 122060287959238) (lf 108859839004692) (lf 122060287959238) (lf 122060287959238)) (lf 3473729)) (node (node (lf 118209782161559) (lf 9372081008709192351820) (lf 118209782161559) (lf 118209782161559)) (node (lf 8389107741) (lf 630578720125583368) (lf 8389107741) (lf 8389107741)) (node (lf 17114587351) (lf 8707628899397204787226) (lf 17114587351) (lf 17114587351)) (lf 3383707)) (node (node (lf 8191210140627843072142) (lf 1157515273583230988) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 179226167279687) (lf 747674509460684812) (lf 179226167279687) (lf 179226167279687)) (node (lf 1648386740299874350) (lf 8707746001783609655338) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 7895981166252251250712))) (node (node (node (lf 110511187435657) (lf 8043699237328807100446) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915460010125) (lf 738678859909857306) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439662223) (lf 909811792090447892) (lf 122609439662223) (lf 122609439662223)) (lf 3195149)) (node (node (lf 113810124955783) (lf 9372062977818008420398) (lf 113810124955783) (lf 113810124955783)) (node (lf 103366442524836) (lf 1157555957527330858) (lf 103366442524836) (lf 103366442524836)) (node (lf 16711885013) (lf 130850071887892) (lf 16711885013) (lf 16711885013)) (lf 3260747)) (node (node (lf 1269787) (lf 9150566962934502342742) (lf 1269787) (lf 1269787)) (node (lf 4228243487) (lf 675614716399370248) (lf 4228243487) (lf 4228243487)) (node (lf 1810649) (lf 7305658340891777351716) (lf 1810649) (lf 1810649)) (lf 7379409277394614468624)) (node (node (lf 99517413499013) (lf 141296640409612) (lf 99517413499013) (lf 99517413499013)) (node (lf 110514274869385) (lf 76974001897484) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194321) (lf 909834885056249924) (lf 16175194321) (lf 16175194321)) (lf 7600770212876601507868))) (node (node (node (lf 11476885643) (lf 9372026945722454507560) (lf 11476885643) (lf 11476885643)) (node (lf 131403519221931) (lf 1157555956453589018) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027448525) (lf 90167872618516) (lf 14027448525) (lf 14027448525)) (lf 3490073)) (node (node (lf 82209907429036952849072136) (lf 9298122883533751631926) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825541145) (lf 141300532674630) (lf 3825541145) (lf 3825541145)) (node (lf 122060556427418) (lf 7231889371298733047830) (lf 122060556427418) (lf 122060556427418)) (lf 3211631)) (node (node (lf 981886983818403978) (lf 141296371245064) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 96718788214909369626001440) (lf 891787500795248648) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16712081609) (lf 8707745998485074772004) (lf 16712081609) (lf 16712081609)) (lf 7895990169053459496976)) (node (node (lf 100067236438150) (lf 88520216166414) (lf 100067236438150) (lf 100067236438150)) (node (lf 120410416439435) (lf 78073513017358) (lf 120410416439435) (lf 120410416439435)) (node (lf 1684415537923154006) (lf 1071965570750857286) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 8855220867485170778140)))) (node (node (node (node (lf 882795696314450053) (lf 6862945487022662680606) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1400875) (lf 141300532297748) (lf 1400875) (lf 1400875)) (node (lf 130306960629963) (lf 909805197839646734) (lf 130306960629963) (lf 130306960629963)) (node (lf 2089087) (lf 8188248146) (lf 2089087) (lf 2089087))) (node (node (lf 112711552868493) (lf 9298140892434703007788) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719377) (lf 1071946882073083940) (lf 3288719377) (lf 3288719377)) (node (lf 14765719765) (lf 909834881834975252) (lf 14765719765) (lf 14765719765)) (lf 3326251)) (node (node (lf 5704491029) (lf 9372026955618059157562) (lf 5704491029) (lf 5704491029)) (node (lf 103916399583387) (lf 141303082860652) (lf 103916399583387) (lf 103916399583387)) (node (lf 6376087631) (lf 6272631660065350516762) (lf 6376087631) (lf 6376087631)) (lf 3539321)) (node (node (lf 86441664369572614550798350) (lf 1157536164036034568) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 5704851525) (lf 76973598736396) (lf 5704851525) (lf 5704851525)) (node (lf 138554573168812) (lf 90168141709348) (lf 138554573168812) (lf 138554573168812)) (lf 9371927853336512643088))) (node (node (node (lf 1188989886728896521) (lf 7379535385880762466334) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 59926403964941) (lf 1157518572789252118) (lf 59926403964941) (lf 59926403964941)) (node (lf 61029271330887) (lf 909809593067159572) (lf 61029271330887) (lf 61029271330887)) (lf 3219847)) (node (node (lf 1215997190170869775) (lf 8855364992568851546158) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16174686377) (lf 1157555957258895398) (lf 16174686377) (lf 16174686377)) (node (lf 999917878962077846) (lf 111058459639828) (lf 999917878962077846) (lf 999917878962077846)) (lf 3178821)) (node (node (lf 963870386419859607) (lf 9298122896727891165262) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16980091067) (lf 738665108095533064) (lf 16980091067) (lf 16980091067)) (node (lf 17114587295) (lf 8707745992987516633114) (lf 17114587295) (lf 17114587295)) (lf 6420151563962208682000)) (node (node (lf 270361) (lf 1157518572118163468) (lf 270361) (lf 270361)) (node (lf 118210990497927) (lf 882782498282045452) (lf 118210990497927) (lf 118210990497927)) (node (lf 139654084813006) (lf 909820588720734250) (lf 139654084813006) (lf 139654084813006)) (lf 9297996766251510611992))) (node (node (node (lf 7379382255801213173892) (lf 9371873817837565493278) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8707709976289488486564) (lf 765700457674129434) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8191291231262545068174) (lf 84670180179988) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3244303)) (node (node (lf 7600770206283894702214) (lf 9371864822732938641460) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 65424633159703) (lf 141298653675562) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711884953) (lf 7231817313704694988822) (lf 16711884953) (lf 16711884953)) (lf 3457357)) (node (node (lf 50031738724379) (lf 9372026971011221946454) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 7231817306008113594376) (lf 12819325103) (lf 12819325103)) (node (lf 1777873) (lf 8781397866791225835556) (lf 1777873) (lf 1777873)) (lf 6346436645261274316816)) (node (node (lf 98967590576260) (lf 725164211931660302) (lf 98967590576260) (lf 98967590576260)) (node (lf 14027399365) (lf 693632409685622798) (lf 14027399365) (lf 14027399365)) (node (lf 9445818464107209818288) (lf 107760059039812) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 9150296715071022415900))) (node (node (node (lf 24740957921293) (lf 7822203208151649861676) (lf 24740957921293) (lf 24740957921293)) (node (lf 96218744414351) (lf 141297579900954) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432137) (lf 891803990382395412) (lf 14027432137) (lf 14027432137)) (lf 3359007)) (node (node (lf 114910844559503) (lf 8043699252721969889338) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416639145) (lf 1157554860163170378) (lf 12416639145) (lf 12416639145)) (node (lf 8389369947) (lf 8707745990788493377558) (lf 8389369947) (lf 8389369947)) (lf 3342703)) (node (node (lf 85837127663781805736280084) (lf 10805583988) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564833) (lf 1071931485487513608) (lf 1564833) (lf 1564833)) (node (lf 16644964552) (lf 891802891676336164) (lf 16644964552) (lf 16644964552)) (lf 9371765723749927010320)) (node (node (lf 10920724719606218145800) (lf 141296774578190) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 119860459298954) (lf 8707538820807587446798) (lf 119860459298954) (lf 119860459298954)) (node (lf 13872528070710125068344) (lf 1071967769371230282) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 7896044218846057807900)))) (node (node (node (node (lf 13355786375) (lf 8043555122140730982430) (lf 13355786375) (lf 13355786375)) (node (lf 163831125229611) (lf 141303082745876) (lf 163831125229611) (lf 163831125229611)) (node (lf 130306960629957) (lf 78073245089806) (lf 130306960629957) (lf 130306960629957)) (node (lf 140754603065566) (lf 130850071937134) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 112711552966797) (lf 9150404811357684154414) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583703085) (lf 90170759004196) (lf 7583703085) (lf 7583703085)) (node (lf 1761367) (lf 107759924707348) (lf 1761367) (lf 1761367)) (lf 3506477)) (node (node (lf 46732801187861) (lf 9371864833728054919240) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550758555) (lf 141303217078382) (lf 12550758555) (lf 12550758555)) (node (lf 8523604047) (lf 8707601877799440515098) (lf 8523604047) (lf 8523604047)) (lf 3309947)) (node (node (lf 122606218076311) (lf 141296371925000) (lf 122606218076311) (lf 122606218076311)) (node (lf 117111478853765) (lf 6051225687487578062860) (lf 117111478853765) (lf 117111478853765)) (node (lf 1957999) (lf 891803991187963942) (lf 1957999) (lf 1957999)) (lf 6862891440528599253016))) (node (node (node (lf 110512261111943) (lf 8043618172535514284062) (lf 110512261111943) (lf 110512261111943)) (node (lf 130304007577771) (lf 141297311170582) (lf 130304007577771) (lf 130304007577771)) (node (lf 131405666967751) (lf 82471156891668) (lf 131405666967751) (lf 131405666967751)) (lf 3449251)) (node (node (lf 113809185431691) (lf 9371900848231422787630) (lf 113809185431691) (lf 113809185431691)) (node (lf 1532085) (lf 141298385240102) (lf 1532085) (lf 1532085)) (node (lf 8120901705) (lf 7919517716) (lf 8120901705) (lf 8120901705)) (lf 3293511)) (node (node (lf 84628054252200188107210772) (lf 9298140911126400680014) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12684992669) (lf 909801896485748744) (lf 12684992669) (lf 12684992669)) (node (lf 761937) (lf 891797394118197274) (lf 761937) (lf 761937)) (lf 6420169578360718196752)) (node (node (lf 1319065) (lf 1157533965281181708) (lf 1319065) (lf 1319065)) (node (lf 117661167575174) (lf 891789697536802828) (lf 117661167575174) (lf 117661167575174)) (node (lf 139654017433774) (lf 93466273660970) (lf 139654017433774) (lf 139654017433774)) (lf 9372026936926361485336))) (node (node (node (lf 7379454317793767399556) (lf 9150566932148176764958) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8707709976289488437388) (lf 1157533966220705818) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092016033906830) (lf 765702099425329172) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3440913)) (node (node (lf 7600842271574514024582) (lf 9372080995515052818484) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12819292327) (lf 1157555959272161348) (lf 12819292327) (lf 12819292327)) (node (lf 67626072694859) (lf 7231862349700968775702) (lf 67626072694859) (lf 67626072694859)) (lf 3391829)) (node (node (lf 102814874558603) (lf 9298239996915272777818) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819292319) (lf 738665111182671880) (lf 12819292319) (lf 12819292319)) (node (lf 1712289) (lf 7231889378995314442276) (lf 1712289) (lf 1712289)) (lf 7895981161854204739600)) (node (node (lf 161631833538599) (lf 1157516373229092878) (lf 161631833538599) (lf 161631833538599)) (node (lf 7969930299079227113608) (lf 882783596853755918) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8121131093) (lf 107760059318340) (lf 8121131093) (lf 8121131093)) (lf 8043537106642709839900))) (node (node (node (lf 1206988891270283277) (lf 9371765739143089799212) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 131403384971407) (lf 1157516374705487908) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027399313) (lf 91267250044948) (lf 14027399313) (lf 14027399313)) (lf 3162407)) (node (node (lf 7674638256168252850312) (lf 8043708259921224646714) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416622745) (lf 141300801159242) (lf 12416622745) (lf 12416622745)) (node (lf 8389369933) (lf 909809593604456470) (lf 8389369933) (lf 8389369933)) (lf 3457393)) (node (node (lf 990895282853224602) (lf 1157503178686709768) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1548449) (lf 74774710485000) (lf 1548449) (lf 1548449)) (node (lf 136355549610152) (lf 909817292467552292) (lf 136355549610152) (lf 136355549610152)) (lf 9297996761853464100880)) (node (node (lf 92919941079177) (lf 141296774627342) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710789) (lf 7231862345302922264590) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727731871803) (lf 8781713139655863271498) (lf 68727731871803) (lf 68727731871803)) (lf 9371783744745506291740))))) (node (node (node (node (node (lf 9262121092) (lf 9371873816738053865500) (lf 9262121092) (lf 9262121092)) (node (lf 97318121808009) (lf 90170758299668) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344827939109294114897932) (lf 765690007481827342) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727329366109) (lf 1071986461069115474) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 112710479093899) (lf 8855355984270085161004) (lf 112710479093899) (lf 112710479093899)) (node (lf 7010555477762724118670) (lf 1157533966891794468) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 64327135158341) (lf 909820588183601172) (lf 64327135158341) (lf 64327135158341)) (lf 3326247)) (node (node (lf 221207) (lf 9298122885732774887482) (lf 221207) (lf 221207)) (node (lf 1531963) (lf 17247928402) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 82471291600918) (lf 14832853149) (lf 14832853149)) (lf 3342711)) (node (node (lf 34636696870935) (lf 747686057956655112) (lf 34636696870935) (lf 34636696870935)) (node (lf 1450145) (lf 738667307118788620) (lf 1450145) (lf 1450145)) (node (lf 68727060930605) (lf 90167738777636) (lf 68727060930605) (lf 68727060930605)) (lf 9371864802941729341456))) (node (node (node (lf 13355901063) (lf 8043564129339985739806) (lf 13355901063) (lf 13355901063)) (node (lf 95669055742090) (lf 17247928340) (lf 95669055742090) (lf 95669055742090)) (node (lf 8117504253868195217548) (lf 78073513803790) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1056893)) (node (node (lf 7527046286980775231620) (lf 9371783754641110941742) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702697) (lf 1157532867514368038) (lf 11879702697) (lf 11879702697)) (node (lf 65426780905495) (lf 1062958370958917652) (lf 65426780905495) (lf 65426780905495)) (lf 3375425)) (node (node (lf 100615985504407) (lf 9298086866831360507980) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107765) (lf 17247977590) (lf 8389107765) (lf 8389107765)) (node (lf 17114587355) (lf 747682206042079258) (lf 17114587355) (lf 17114587355)) (lf 3506557)) (node (node (lf 8191075032088930599054) (lf 725164211797442572) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 116561924366468) (lf 693631316213841932) (lf 116561924366468) (lf 116561924366468)) (node (lf 1648386740367253582) (lf 91267384623142) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 8043492068447412797464))) (node (node (node (lf 110511187370117) (lf 7600959365160463040542) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739125901) (lf 141297311465494) (lf 130303739125901) (lf 130303739125901)) (node (lf 122609439694991) (lf 765696601867108372) (lf 122609439694991) (lf 122609439694991)) (lf 3211529)) (node (node (lf 113810124955787) (lf 9371927869829187059758) (lf 113810124955787) (lf 113810124955787)) (node (lf 93091568025198314593222676) (lf 1157536166317735978) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16711885015) (lf 129750560243732) (lf 16711885015) (lf 16711885015)) (lf 3162443)) (node (node (lf 972878685320454294) (lf 9372081009808703979598) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8523341883) (lf 74774709698568) (lf 8523341883) (lf 8523341883)) (node (lf 1827025) (lf 84670583291930) (lf 1827025) (lf 1827025)) (lf 6346391609265000529936)) (node (node (lf 99517413531813) (lf 1157555955514064908) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912455614661) (lf 1071933684510769164) (lf 114912455614661) (lf 114912455614661)) (node (lf 13577380161132188794928) (lf 891820486144081988) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 6641539521041959993372))) (node (node (node (lf 10403045515) (lf 7822203205952626606120) (lf 10403045515) (lf 10403045515)) (node (lf 61026049777679) (lf 1062938033081122842) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965257) (lf 1062939679260966932) (lf 7583965257) (lf 7583965257)) (lf 3408153)) (node (node (lf 26939175854089) (lf 9371873831031705026614) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825655833) (lf 141300532396102) (lf 3825655833) (lf 3825655833)) (node (lf 122610245001371) (lf 738672810448420886) (lf 122610245001371) (lf 122610245001371)) (lf 3490145)) (node (node (lf 837756402579759242) (lf 9372063014101892137072) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 516145) (lf 765686708946944008) (lf 516145) (lf 516145)) (node (lf 958533) (lf 765702104794087460) (lf 958533) (lf 958533)) (lf 7527055287578597376016)) (node (node (lf 100067236446375) (lf 891801246435426318) (lf 100067236446375) (lf 100067236446375)) (node (lf 120410416455883) (lf 1071934784021889038) (lf 120410416455883) (lf 120410416455883)) (node (lf 69827109511223) (lf 1071965570347974726) (lf 69827109511223) (lf 69827109511223)) (lf 7600842270470639566876)))) (node (node (node (node (lf 11074117765) (lf 9371927859933582409756) (lf 11074117765) (lf 11074117765)) (node (lf 11342749833) (lf 141298653020180) (lf 11342749833) (lf 11342749833)) (node (lf 121509793849541) (lf 891790797048430606) (lf 121509793849541) (lf 121509793849541)) (node (lf 140754468831420) (lf 130849669234770) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 112709673787525) (lf 8855364991469339918380) (lf 112709673787525) (lf 112709673787525)) (node (lf 8781505959783715618958) (lf 90170758676516) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974726248130400518164) (lf 93466407550996) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3195179)) (node (node (lf 1946361877) (lf 9298140900131284402234) (lf 1946361877) (lf 1946361877)) (node (lf 11585104751533025091626) (lf 141303082811500) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 16980353229) (lf 82471291879446) (lf 16980353229) (lf 16980353229)) (lf 3449251)) (node (node (lf 52231030431771) (lf 1157532865501102088) (lf 52231030431771) (lf 52231030431771)) (node (lf 1613893) (lf 76971317035020) (lf 1613893) (lf 1613893)) (node (lf 132507057627309) (lf 1062939679932645412) (lf 132507057627309) (lf 132507057627309)) (lf 8043735258429244735504))) (node (node (node (lf 22541666230281) (lf 8043600158137004769310) (lf 22541666230281) (lf 22541666230281)) (node (lf 24741897609229) (lf 738678859641421846) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197556295) (lf 765694402843820052) (lf 61028197556295) (lf 61028197556295)) (lf 2105597)) (node (node (lf 43432789811215) (lf 9298077843139431333934) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879686289) (lf 91270270304294) (lf 11879686289) (lf 11879686289)) (node (lf 999917878962077846) (lf 111056177938452) (lf 999917878962077846) (lf 999917878962077846)) (lf 3506497)) (node (node (lf 118209782145159) (lf 8043744299713359953998) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685107381) (lf 639585915219591176) (lf 12685107381) (lf 12685107381)) (node (lf 14967038111) (lf 7305793443383040573466) (lf 14967038111) (lf 14967038111)) (lf 3441023)) (node (node (lf 1318945) (lf 747686058225090572) (lf 1318945) (lf 1318945)) (node (lf 179226167328839) (lf 8707610877302113878028) (lf 179226167328839) (lf 179226167328839)) (node (lf 140203907735759) (lf 882798993238163498) (lf 140203907735759) (lf 140203907735759)) (lf 6641611576436974796824))) (node (node (node (lf 110512261177481) (lf 9371864810638310735902) (lf 110512261177481) (lf 110512261177481)) (node (lf 130304812884133) (lf 1157515274522755098) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405532684431) (lf 84667898478612) (lf 131405532684431) (lf 131405532684431)) (lf 3293453)) (node (node (lf 113811198697607) (lf 9372080992216517935150) (lf 113811198697607) (lf 113811198697607)) (node (lf 1499191) (lf 141298653626410) (lf 1499191) (lf 1499191)) (node (lf 14564368537) (lf 7919796244) (lf 14564368537) (lf 14564368537)) (lf 3293515)) (node (node (lf 2080612379) (lf 9298140915524447191126) (lf 2080612379) (lf 2080612379)) (node (lf 8523341871) (lf 675614718815289352) (lf 8523341871) (lf 8523341871)) (node (lf 1810641) (lf 7453232293481722200100) (lf 1810641) (lf 1810641)) (lf 7526983229984559317008)) (node (node (lf 98967590600869) (lf 88520215658510) (lf 98967590600869) (lf 98967590600869)) (node (lf 14027399367) (lf 1062926485658894348) (lf 14027399367) (lf 14027399367)) (node (lf 16175194289) (lf 1062957271447388228) (lf 16175194289) (lf 16175194289)) (lf 7822131141761518780444))) (node (node (node (lf 13624369291) (lf 9372080988917983051816) (lf 13624369291) (lf 13624369291)) (node (lf 97318524477583) (lf 88521021751322) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448521) (lf 90168141053972) (lf 14027448521) (lf 14027448521)) (lf 3522841)) (node (node (lf 82209907429036952849055752) (lf 9372026953419035902006) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639529) (lf 141300532691014) (lf 8120639529) (lf 8120639529)) (node (lf 999920078253801626) (lf 765694405528338454) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244399)) (node (node (lf 981886983952621706) (lf 88520216551438) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564861) (lf 909801897023062024) (lf 1564861) (lf 1564861)) (node (lf 16712081577) (lf 882795694703280164) (lf 16712081577) (lf 16712081577)) (lf 9371729694952907980816)) (node (node (lf 1384489) (lf 141296774299662) (lf 1384489) (lf 1384489)) (node (lf 119860593524939) (lf 5682272792713718054926) (lf 119860593524939) (lf 119860593524939)) (node (lf 1684412239320891446) (lf 108859570946118) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 9371729701549977747484)))) (node (node (node (node (lf 9597689991) (lf 8043537107742221467678) (lf 9597689991) (lf 9597689991)) (node (lf 32438747504683) (lf 10805198868) (lf 32438747504683) (lf 32438747504683)) (node (lf 130305886871693) (lf 1062927584633438222) (lf 130305886871693) (lf 130305886871693)) (node (lf 69827243729007) (lf 1071986461471785068) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 95118293049477) (lf 9372026947921477763116) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583703087) (lf 1157555957124677668) (lf 7583703087) (lf 7583703087)) (node (lf 14497259716) (lf 107757643005972) (lf 14497259716) (lf 14497259716)) (lf 3375405)) (node (node (lf 29139004497941) (lf 9298276008120105762874) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325099) (lf 130852689182830) (lf 12819325099) (lf 12819325099)) (node (lf 8523604059) (lf 7231862351899992031258) (lf 8523604059) (lf 8523604059)) (lf 3187075)) (node (node (lf 86441664369572614550765582) (lf 88519813513224) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1459212463857270853) (lf 76973732954124) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 131957301805228) (lf 7231889380094826070054) (lf 131957301805228) (lf 131957301805228)) (lf 9372026932528314974224))) (node (node (node (lf 92918464454791) (lf 7527109338470707314718) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926403915789) (lf 1157533965952270358) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197523471) (lf 82468875190292) (lf 61028197523471) (lf 61028197523471)) (lf 3252619)) (node (node (lf 1216014783430656015) (lf 9298086850338686091310) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16174686353) (lf 141298385190950) (lf 16174686353) (lf 16174686353)) (node (lf 122060220711062) (lf 129749620506644) (lf 122060220711062) (lf 122060220711062)) (lf 3211591)) (node (node (lf 963870386017198214) (lf 9371909873022863589454) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12685058221) (lf 765686706262409224) (lf 12685058221) (lf 12685058221)) (node (lf 778333) (lf 8781532969282489057306) (lf 778333) (lf 778333)) (lf 7895891089861657165840)) (node (node (lf 270353) (lf 882794047046451212) (lf 270353) (lf 270353)) (node (lf 118211393151111) (lf 8781532961585907662860) (lf 118211393151111) (lf 118211393151111)) (node (lf 139654084812974) (lf 909820591002435626) (lf 139654084812974) (lf 139654084812974)) (lf 9371864807339775852568))) (node (node (node (lf 7379454313395251101828) (lf 8043744273325080887326) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8707655931444491223180) (lf 1157518573057687578) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781587041621250719886) (lf 84670314397716) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 3293455)) (node (node (lf 7600842263877932630150) (lf 9298122882434240004148) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416639143) (lf 1157533969039278148) (lf 12416639143) (lf 12416639143)) (node (lf 1794139) (lf 693636811490279446) (lf 1794139) (lf 1794139)) (lf 3490125)) (node (node (lf 6107160603) (lf 9298276023513268551766) (lf 6107160603) (lf 6107160603)) (node (lf 12819325087) (lf 693629114908885000) (lf 12819325087) (lf 12819325087)) (node (lf 2105561) (lf 747687705881919524) (lf 2105561) (lf 2105561)) (lf 6420241635954756255760)) (node (node (lf 1368103) (lf 1157509776159227918) (lf 1368103) (lf 1368103)) (node (lf 14564270277) (lf 738668406630416398) (lf 14564270277) (lf 14564270277)) (node (lf 8389599349) (lf 107760327475268) (lf 8389599349) (lf 8389599349)) (lf 9297870667660967264284))) (node (node (node (lf 42333143965709) (lf 7895990184446622285868) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384971431) (lf 88521021800474) (lf 131403384971431) (lf 131403384971431)) (node (lf 16174948557) (lf 909818389160312852) (lf 16174948557) (lf 16174948557)) (lf 3408159)) (node (node (lf 6493974569610265067656) (lf 8855355991966666555450) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416639129) (lf 1157555959674814538) (lf 12416639129) (lf 12416639129)) (node (lf 6241869853) (lf 882787998121885718) (lf 6241869853) (lf 6241869853)) (lf 3375473)) (node (node (lf 85837127663781805736280076) (lf 10805583994) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105535) (lf 74774575988744) (lf 2105535) (lf 2105535)) (node (lf 16644964520) (lf 891802893958037540) (lf 16644964520) (lf 16644964520)) (lf 7527109330774125920272)) (node (node (lf 10920724719606218129416) (lf 88520216461326) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 119860593516682) (lf 675618017215954958) (lf 119860593516682) (lf 119860593516682)) (node (lf 140754200232120) (lf 111058459705418) (lf 140754200232120) (lf 140754200232120)) (lf 8043618171436002656284)))) (node (node (node (node (lf 10134610055) (lf 6862972508620426952734) (lf 10134610055) (lf 10134610055)) (node (lf 102816082665643) (lf 141303216979988) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793800333) (lf 78073513525262) (lf 121509793800333) (lf 121509793800333)) (node (lf 140754602934462) (lf 8188248180) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 6346382602072256233604) (lf 9371765740242601426990) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288670225) (lf 141298251022372) (lf 3288670225) (lf 3288670225)) (node (lf 65426915254343) (lf 107760058925076) (lf 65426915254343) (lf 65426915254343)) (lf 3391797)) (node (node (lf 1237015) (lf 9372026963314640552008) (lf 1237015) (lf 1237015)) (node (lf 855787295844155546) (lf 10805493876) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6375989279) (lf 8781388854094412939290) (lf 6375989279) (lf 6375989279)) (lf 3342715)) (node (node (lf 105014032031887) (lf 88519813840904) (lf 105014032031887) (lf 105014032031887)) (node (lf 117111747289221) (lf 6125012663782550487052) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826572574799) (lf 909818389697478694) (lf 69826572574799) (lf 69826572574799)) (lf 8043483061248158040088))) (node (node (node (lf 84122371432581) (lf 8855274911780210950174) (lf 84122371432581) (lf 84122371432581)) (node (lf 103915460059301) (lf 1157554856673509398) (lf 103915460059301) (lf 103915460059301)) (node (lf 122609439695047) (lf 82471291109396) (lf 122609439695047) (lf 122609439695047)) (lf 3482023)) (node (node (lf 96216999387271) (lf 9150548926545760272430) (lf 96216999387271) (lf 96216999387271)) (node (lf 1532087) (lf 882798996258062378) (lf 1532087) (lf 1532087)) (node (lf 5973286937) (lf 8187953172) (lf 5973286937) (lf 5973286937)) (lf 3342663)) (node (node (lf 84628054252200188107210760) (lf 9371927887421373104206) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091053) (lf 74772293779464) (lf 16980091053) (lf 16980091053)) (node (lf 729169) (lf 909811792627712026) (lf 729169) (lf 729169)) (lf 7600761199080276983824)) (node (node (lf 1319057) (lf 1157536164304470028) (lf 1319057) (lf 1319057)) (node (lf 117661570228358) (lf 891789699818504204) (lf 117661570228358) (lf 117661570228358)) (node (lf 1974385) (lf 1062942978333311018) (lf 1974385) (lf 1974385)) (lf 9372080980121890029592))) (node (node (node (lf 9597722763) (lf 9298140884738121613342) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 909815645750247450) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 882795691481792532) (lf 7583965263) (lf 7583965263)) (lf 3457297)) (node (node (lf 1187857) (lf 9371846809433940754486) (lf 1187857) (lf 1187857)) (node (lf 12819292311) (lf 141300398456900) (lf 12819292311) (lf 12819292311)) (node (lf 50033349713947) (lf 738672807764066326) (lf 50033349713947) (lf 50033349713947)) (lf 3318163)) (node (node (lf 120409073885339) (lf 9372026973210245202010) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325175) (lf 7231871349203642138632) (lf 17114325175) (lf 17114325175)) (node (lf 9445732885817342951584) (lf 7305676355290286866468) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 9297933711458680799248)) (node (node (lf 100617059377319) (lf 765700456868823054) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 891790796242714638) (lf 1663051) (lf 1663051)) (node (lf 8121131061) (lf 107760327753796) (lf 8121131061) (lf 8121131061)) (lf 6420241642551826022428))) (node (node (node (lf 1207006484530069517) (lf 7527109346167288709164) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 105015105872015) (lf 765702107411333156) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948497) (lf 91267384262676) (lf 16174948497) (lf 16174948497)) (lf 3211559)) (node (node (lf 7674638256168252833928) (lf 9298086856935755857978) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622837) (lf 129753177489490) (lf 16711622837) (lf 16711622837)) (node (lf 8389369885) (lf 909809595886157846) (lf 8389369885) (lf 8389369885)) (lf 3482023)) (node (node (lf 8117414157133615939724) (lf 88519813005320) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105533) (lf 74774978920456) (lf 2105533) (lf 2105533)) (node (lf 1941613) (lf 909817292601770020) (lf 1941613) (lf 1941613)) (lf 9371783738148436525072)) (node (node (lf 11342766245) (lf 88520752545812) (lf 11342766245) (lf 11342766245)) (node (lf 42336231399437) (lf 738668409717555214) (lf 42336231399437) (lf 42336231399437)) (node (lf 69827243499579) (lf 1062960570519355466) (lf 69827243499579) (lf 69827243499579)) (lf 8043681221830785957916))))))
set_option maxRecDepth 524288 in
private def p26628 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcb427f863311de11ac15181b70c6223c4311838b0bb212ec419c5f50e161c3431d863d0ce21974371817701d615040a6818d01563b0c41944f98c5a18cc477862f11e6161c43e8ee70b8200b431888f10c46155c2a8838b070a0dfc1c7839911d2176425d84f90bea1c2c31d86dd091e052c3d881191dd93bee316863311de18bc479858506d6271403b89f50fe13bde03780068b833b9c2e08efb1df13b9e316863111e2155c1c5838505e23c0477348e78112001a2e0c62d0c6223c4474862f11e617644ce862d0c6223c447484bb0c5e23cc2ec86230bea1c3431e865d0c6623bc2e0858511c2161c43e836b0ab6154477f88e707b210aa473c073012a1dd40db8ef68b830dac316863111e218cc477862f11e6188c4cd83d307b23bfc2e086fb0c7a1c3478088e711d2176425d85f49e030bbc178886900a21ec2473c36b13360f6477c45c186d618b431988ef0c46156c2a885490b8e1704231845f08d6167447088e70eea10ac078845a9dff0a841518869009e1dd277ec55707160e140a54efb86d618b431988ef0c5e23cc1cc88e10b0a0f644cd4ef98aae154424d4ef788d603ba1b5c62d0c6223c4319862f0aae15442c9836b097612f447488df1deb0e642494ef389c62bca778c2a308d6171a777c3270c190dae319862f0b261654316855107160dfc739836b1ddb1fc404e818086d715fc316863111e218cc477862f11e6188c2ab838b070a13fc196860d1dd61c841b582ef05e218ec43487b10df2052c2e3805108ce237a739c62d0c6223c431788f30aae15442ec8e729dd70cb427f85f50c1a1c2c774c7230e413b9e0a587b09dcb156c1c58389012a03fa337c6430cdd012602480069dc705542fe8a789dc32b2c4e2822f15253b7e319862f0b29227e316837f0aa20e2c0c087f11392289c0b98a71113e289c316837f0aa20e2c0c087f11db2043c3d84ed98aae0e2c1c281470032052a4fac55107160dfc0c0489f8c5a15441c5838506fe289c0c087f1113e001c76c82cd13ea3b7618e82c09db318b42ab838b070a1c5c00588e9029604643d849f5959e2724316838906fe27d454c489f939218b42ad838b07120dfc44f806d00ce03ec76c81eb0eea07f403a825310f93b6e036800693eb094c117887c913f2adc316838906ee01b40338acf13ea0a1c130889e9db327d4316855b07160e244ce80fd01c21dd276bcacb161a098c5594ed595e210bc58e4ed380ce05ba768c19902d13b3e03080069cff1a1c73f83ac9d9b0e241bb802900460a1a765c027077d3b2603380069d8f18cc317859282c30d5c0b081aa9d8b0ab40e382128a2718a425c85130a813af623a8ebc9d6715243168eb29d870ddc2a481aa82bb05740034ec1837605f275fc2a504b13af61cc83dc9d77132c24a4e9784c23a5a1e4c46f0a4a22a41e4855f07ce26e626583a6936f26dc4dc838c9d730e6428484269153140428183a6908f0f9c22a43c988de0f242af4821908e02c40578820908f211c05688a89d6f07b4109472b8e560db21e4c3c908a93ad61d980069d6716dc22d4eb18c861baa373c63d0e19190632086e70a813abe195869c8daf151422a469d89fa162c11c84070d3a1ba436b472b8d4e1cb43954d819b16137c6c04ead855a0cdc0e389ab935a26ac1c64a9f855a0cdc0e38252953b2a7454f838c8d4306f47548557071919ce0bc82c70ce61c3c3504eab866e0ab41c64a099412282c1c64aa195422a8c1c64d919b2a15846c84c8b991615846464a0f941a283c1c64ea9837a0522753c4311b89194e32987190d911c7636f871c9d4b195435c4ea39c561b22750c0b90d02195638186548d471cb435146378caa18dc34081d89d3f0db437e86ff0d593a7639186f88e371c0c38d4e9b87960ee2724ce4907c53a6633f82189d2f19fc74549418c6618bc31689470b42250274ac26304ce2782749c55b0aa20064003800d1d2300242154e8f87120dfc009801104b93a362ad838b0712025407d46bd8dbe1af2745c26104393a2600b80d49d0f017c72c46398c721a52742c3e51c920872720ce4107553a0e31c86869d031a1c1d78e7f8c721afa73ec7190ca539ee31986310aea15dc1e081ef0756076435e86df0d0938be71783aa8c6b1adc31a86c907c939e6319862d0b691b2e38186ca9ceb39d456f8e778ad62a6273ac5690ace2a0a739c49511d139c6319862f1cb939be0088413074d39b65408565159539ae319862f07120dfc03280110826164c12a80a69cd3042c5364e678c6618bc73346d98de21b62733c2430b2939961e585749cc7098c10c4e619642397e319862f0ac2159c5888ae11cbb10442c94e5b963610bc5774e598022001a72bc11b144d1c5e2ab85510026126a33dc7170cf5192e38b864a9cab00e407e4e5381e2005c728c05f01ad393e2f588cc928b17a44a24af98ac22be2726c05f1c89392e72383e49c931a4c723c6df0d9d391601180069c870f941d78e419c661b2235ac7170d6938d631986311c6938fe11682189c6b38d40ec4e2384c6388c33fc68f0c6a19fc0ec4e3d803e001a71dc05f1c73005c0034e379c5a087271ac1ef0aed38ce38c86b68d231c0c3484e31846a10044424e2f878215d2716c68f1c571c6433f4e29885e0eba713ca4104c628d2712c6330c5a09dc2db4e2384c60872710c42f07c9) (q (ReplayFast.packedGroup 6 0x18cc316858a8d3f0e241c2837f06ee006c01286a08d3718cc318857c8b1716142c588968d3318cc318855b0aae0f742ba46978bb6395a339c5f50d3e1c8c38541918c6618b4494862f125a16040c8464387b20e8a29bc6330c6208142bb419183223b1c4698b0e847308e40c88ec70c6618b4494862f125a0dfc1c4825d111214dc3c3817113ea200a29bc1911d8e18cc31689290c5e24b41bf838904ba22242c38ee10472156c1c580ff01f6119e0348e3884730644763862d0c5e24b431989290c6215441c5838906fe08e4233825d1112161c4e2899b0302200c03a87870082010c2be44678472064476386310c5a24ac317892d0c6624a4311855707160e14039800911a6266c4b6814b0b0e1edc44484c105e202342fa87870e2a0a8c23580ef058b190c331423983223b1c316862f125a18cc494855707160e141bf802d058a052c3db82390f0e023404588891006161c50e8117113d08e6318862d12560e2c1c2802d0aae0b140a587b7002201cc763862f125a18cc494846b0472222404b880308ce23542ed8117144d119e1bf8191070a0b3211cc6230b0e08e42b58ada858b00b41c28389032218b414e886b0426000c0008ec70c5e24b431989290ab615441c5837f04ba03fc44487870b0e3b844e2807501c2200c4f8817f04ea088c0ad80d2853b18c40f7829c83230644477429d8c6615da0c8c8df00e607043168631125618bc49686331252188c0c8891d097a119c11c8889038e23542ed832705d617d4162870a84730a742c3832b0472171c74e86988323237c03981c10c5a18bc496863312520644016804f0f0e06dc151846b01de196c31d86990a6e23540e388890b0e0cac11c45378c5a064402887b70c6224ac317892d0bb63b920c8c8df001e3b1c3168631125618bc49686331252156c2ab855107160e241c2837f0322176c46a81c71112161c4cd8537029605f450e87b700c204ec0518007147e007c07e45378ab60e2c1c480a9014e017c07e419191be003c03981c10c6218b4495862f125a156c2ab838b07120e14776878701fa017c0c88803014e13fc19681c711aa0bac29b811711d114de0d986728323156c1c4838b01fa02ac46f807303823b1c316862f125a18cc49486230aae15441c2837f0122222414e8587065625cc4cd82390d2e1a6c322863f0cea1c940a58a1d02fa18343db813b029a14dc51f81910332213a776c8df001e15441c5837f01be3bb40e380a901463bee030817c9ddb18b42ab838b070a23544748ee58c6218b449582eb0c5e24b419381c109823b94162c63b0d3e0b12772c6310c5a24ac1758e738c461c2c2fa48f18ab60e2c1c4804f01fd237e316855107160dfc47788df0302200a477c6330c6215da474c14b0f6d237e31688df11aa3b1c317892d0c6624a42ad838b0712071c0e5820f111203fc0b8878691c318cc31881ff0aed237e76386310c5a24ac317892d0bb62c3c316862f125a18cc2c0892891a718c4316892b0c5e24b41c2837f0bb6227e16688d490fb19c439186668fe318cc2c947b18c7e1bf23bac38506fe0b32361c00904b905c60b8822d0b0e01d405489c48b8318cc31885748723155c2a8849486d700dc00343698c6618c4317862d0c46155c2a888f311de23c41b488df08ce12f41c885c110fa0a742c385c70df618f4360836b0d860f121b5c36b00e618b43f887b106d2237c2ad838b071200b401880ff0ee90dae316863311de0da446f84670c6223c431788f30b8221f42c38623053a171c37c863b0d320dac58785db11a60cac1c2837f047221a60e082cc8b8318b431888f106d218bc479838506fe17042ed88d3059a20ce3198631038e15f2361c38f09351706316863111e21fc43d882f10c6623bc1b488df097a119c1b5862f11e6188c2ad8551161e17d42c2871111c218fc3618833078a17041c7842a906718b43f887b106d2237c01680311dca1dd23f8c62d0c6623bc31788f306d639cc587858511c21fc41c885570aa2126c76c8e8f000e022444f47f1872218b431988ef0c6223c41b5862f11e6155c2a8838b070a0dfc43e8587161e176c469849b059a052c00686d5841e07422e0c0730c5a18cc477863111e20da446f84bd08ce188c17885f50e1a18f42e081b50cba1fc40488775054603ba2e0c0730c5a18cc477863111e20da446f84bd0c5e23cc3118eeb106616143ba809511c113e676c8006872318b431888f106d218bc47988e90bb20e441d28011113d0e46317862d11e618c447888e90bb218cc477836911be0dac2ad8551070a0dfc1c888e1085601cc587858710fa025404e87750fe23bb417782eb1df621a21c8c58507222b6a1b4c36b0c5a18c4478863311de18bc47984f911c216141b488e90bb22c3a1b4cef9071e18b431988ef09f22384231862f11e6161427e863111e2188c1c2837f0b8201cc20386d30daa18ec31f86f90e4a171c1b4829d0542183443e88690bb63bee4698ee7838e0b322e0c62d09f223842e0802d0ab60e2c1c480ff1df61dd227cc4f906d62c3c316863111e218bc47985570aa2176477a88e889f31704016836b0c5a18cc477862f11e6156c2ab85510b0e3b9c43e8ee50eea13e42158073013a1fc4776849b11d120ce317862d11e60cb427f863311de11ac15181b70c6223c4311838b10653bb6317862d11e6) (ReplayFast.packedGroup 6 0x218c1b482e906960db4316863301ce236c318855707160e140a580e9032a1e5c025857c832b0204319862d053e0a6c14a886d112e232c0228a9f0442001a074c6330c5a01340288797053e21b2073c6a90cee199c317862d0c6625a419681b3010218c44b386230ab60e2c1c482eb01d21ef40ca8539097212f44aa891f143a04a4096886306d20d2c1b68197015603ec3cb80e70c6618b42ab838506ce0a7c071886d032e014443181291d51039e31686330c62259c0ca84bd123e12e44aa85390cce03a43de82eb0d5219dc3178969065a06cc0408623134a04a4096886306d20d2c1b68197053e039c436805112f1065631686330c62259c175862f12d2176c73940e985d606cc260811702790206317862d0c6625a4318896700e629c43de81b509820bc404088db032a18f42a8838b06fe05f421a80e91d9d18fe767855107160dfc0be41958c6618b453887bd032a218c04088db086a03a42a8838b06fe001c02f80610c7e045c502818513a10206040838506fe238416646758dfe1a2a339c1b51111197e3878668886b18b43198434832b0654074862d0c66001c21ac011001e29c43de862f12d218c44b385570aa20e141bf84348c8b24a4576463d902213fc08b817910fa04f2195c6ab06d906561c5805f10d50206074863d000e18cc317862d07160e241bb806300be018419582871d86232c43180ad0f2e020c04081910b36162c5658195156518fe0be88108c7b18cc3188389070a003c00484fd842615da21ac49b059a252434b88da865718bc316863312d215442a4837f06ee018c02f806100ca0c7c27789fd122a17f44af42c787a615d20cac6330c5a0e241bb80ab04c20a1c46540e98c5a18cc00280e9006e008c00f8021017e030446589430b76065451b8a331482389c2178a39044e02541f941958c5a18cc0748a710f7a00dc0118021003e3c0201bc6310c66156c1c5838901fa00e401b857c81d318cc31888ef01d200f42ba415b8c6618b42ad8eb30b7503a62e088ef02b618b431987970c62259c53887bd05e213040da862f12d2188c2a8838b070a0dfc21a80ab003e0084074894308c213f446580cb10c6147c16383670536225c76288db0bb6045c2fa88110e1205f4322814d03290b1e316863314e21ef40da8073070a0ddc075832b06960b1a27ec62d0c6629c43de81b500e60e141bb829501d60cac1a482c785ca0da2074c435004202ac477862d0c6629c43de8797058e056c318896705e213040da80730c5e25a43118557019a033c43188cb069a0a5419580eb01d214ec232813b0322065c75e8675129219142ec87090be90cae31686310c66259c17884c1036a18bc4b48623070a197432f863d0c7e1c3435685f506da176c19588db1d8a225a21ac62d0c6629c43de879711de0b1c2ab855b07ba0014000854907120e141bb8e57086a1154759841303c20a1c0518241042510d6477862d0c661e5c318896714e21ef426081b500e618bc4b4862312860edc46585bb01620a544f989e901d610d4217865f13d618fc20986e5032213f42a043b78c6618b41c4837703c20c9e2da828e858f001400086330c5a18c42a4838b06ee009c01181ad10c60edc2ba89551d6a04844a180af13a5056e31686330f2e00140008a710f7a056c163846508c211a40c88943123e3ad4339886d005e260400c801b064d19ce00086330c5a001475a855b0aae152401e8e5707ba033c20985b708a5056e316863314e21ef414a829f0536232c436889703c2056c4c08019003a0c9e7808a00858f18b43198797000a0004318896714e21ef417884c100e618bc4b485570aa23c0c018891f02b6028c51385d91dea25220adc02d070a0e243168633005e21b41938213038218c44b382f1098218bc4b4862302b63b1446d85db0ce60b1a193c6330c5a15241c58377004200940f089d1035a232c056886282b718bc316863312d215441c5838506fe0cb419383231022236c48a817d1d8a056c01081e110c6274405688ca9e0706d40a080ef0cd21c3c32e4f018c6618b42ab8549070a0ddc25a82e51dff255409183689df7138c4af43b78c6618b42ad838b07120edc00e83b5128603f448f8797006202bc4be4ee5876a15d272bc62d0c66156c1c4838b01fa1e5c2ab854908c211a42328943123e064422a841307b929c676c8e9d0c6618b4003805f00c2019472b88111dca29c2777c265156929c6316863307163b0c43185510a9229c4776c15309de257a772c62d0c6618bc4b4863112ce155c2a885d9092a252274ec55707160e14004814a9caf15441c5837f1df528761c583850aae051a4cdc6330c5a156c2a8838b07120dfc21383eb00d601bc1f4895f01f605fc76189430f2e204443180af02a6275a4b9c6e90cd925b65558ac504c62baa495cac115ba098c5534929933a0f0c56f48e980d623a248ec6330c5a0a0c2db48e98042001a0bcc32d02f1237e2ed8eee91a7234c2ba48d5956e29141c2837705ca2c8416a836891a700f42bb489f8cd21c3c371472d8c7e197a0cac67503291bde37b872d0ce91776317862d161e18c44b585dd129522260a0887d02f121ae0308ec2909f0204003472595d22c042508b108b1718cc317862d0b161c944b4480380e209623dbcae107fa2bea3c3c6310c5e18b44b585e912b51c962c488988b17))) (q (q (ReplayFast.packedGroup 6 0x23ba0cbc6330c62156c2a48455032b0ecc2ba41618c6618bc0b0819082f300341e683a2824718bc316878712b6048c523417582ea203c3fe81590fb105d60ba884502a624420bbc39908550206319862f0322166c2c5808082eb05540a8886082c718b43f7862f0c5a233c4638ee3114d03160aa8a78810318b41c4837f138a0964040874500f61d82040c07700f21f8a025c3cb074900e6319862d0aa20e2c1bf8081007206044084039810218b4319855b07160e241c2837f06ee00e408f80c501fe1a843cb87bd0096064403b89790276268a0b0c59b0b162712095cec704b9012e31686310c66259c1c4837706fe0e1401c811f018a1a843de855b0716020407f8797009618bc4b4812b0bb2176c4a488db1d72247c34d803112f201d477388968257156c040804b0aa210a42bf862d0c6218cc4b3838906ee0dfc1c28039023e031435087bd05e2130431789690c463baa062c62d0c6600b40628391129103a65308401135103160258039023e18b431985510a920e2c1bb80c5029a06a47768862818b18b4318863312ce18bc4b48039023e0cb427f855707160e14062404b8072047c317862d0c6625a419684ff0c62259c2ab838b070a012c0a680e9005a04ac4a480c5818a12ec0d982f10232050443e8174825703a4025806f0072155c2a88493023e18cc31685570a920e2c1c28377001a001c00b801d035a12bc431895502420312093c0af13e103a601c80e902122662074c6330c5a012c0a6863112ce0e241bb837f070a00e408f86a10f7a0bc4260862f12d20cb427f81b30c46155c2a4813b02ea19c431d870b0bea176c46d84b105763bfa073c2530b29012e31686330072047c1c58557070a012c062c1470f79012e316863306ee152401c811f071606a44318557024212c44aa40398c5e18b4319896909fe18c44b38623070a0dfc025863b0e4200e4062857f11be0b3446d40c5818a00e4025863b010218cc316855b0aa20e241c2837f06ee09742158429112e049c09589a5135608c44da80711d26039c07489490732247a095c1270c5a18cc040837f071200e412e88970aa2156c0628429071601d411a82370f2e2a0451880ff00e23a4a093c62d0c6600e4025863b0e4218bc4b484ff0c62259c31188df0eea236a062c039010218cc316838906fe0644763825d112e162c03d89c4807318bc31980390b2618cc316862f12d218c44b3832d009618ec39084ff0c4600e42bf860d0bb2252409385570aa23bd201cc127018a002c025863b0dba18bc316863312d213fc040863112ce156c2ab855107160e241c2837f007210ac214838f073225242ec84bb091e04643de814700a23a4c40181d08073049c062800b032200e409580c50322002c0408389070a0dfc1bb89a5136e271400c83fd0b1626fc12c812d80e2001a01cc0810c6618b42ad838b07120dfc03b807b007104ae06283d9024d00e63cb889701f600e412c812980d2001a093c0c5041e1a6a062c04b0c7619c4317862d0c6625a427f81b3010218c44b3855b07160e2407f8797024e176c46d812902f201d444b81c70d3618b4319804b0c76039c0628948825318cc31680e71292156c1c4838b010203fc3cb86d30c5e25a427f85570aa20e14094814b09361ef41c78399032201dc232812b080d049e319862d009618ec07389490e4219c43178969065a13fc311860d0afe049c06281288257162c4bc81c7005e21b2094c62d0c660e2c1c2855702961ef408b88db0ab60e2404080ff0f2e247c34d80e9038e01d444b41278c5a18cc2ad83890716020407f87970c5e25a427f81b30aa205e403b823908560e6448f862d0c66156c1c4838b010203fc3cb8557070a052c4c080310f79039e31686330ab60e241c5808101fe1e5c39086dd0ce218bc4b4832d09fe06cc31889670c4615442ec84bb0c1a15fc0738179091e01dc1c7842b0471039e319862d0aae0e2c1c2811901cd03a631686330ab60e241c5808101fe1e5c2ab838512f200c4073c14b0f79031631686330ab60e241c5808101fe1e5c025863b0da619c43178969065a13fc0d985510a923be41c78399032201dc2328177080a05341ef89cd09de3bea025c62f0c5a18cc4b4832d0366020431889670ab6155c2a8838b0712199c07388db00961ef426082f1027e04f4016811901fe25243cb802f006221b448f87750382071c44b807509360a6c1c783990322119434e404b8aae0e2c1c28147010218b431886330ab60e2c1c480c50f2e03fc025804d0af9031631686310c66259c074895501ce236c09480c505de04ac43640c58c5a18cc07388db01d2255435481b30c5e18b43198969065a188c094836d0dc2155c1c5838506fe052c09580c500160b32062ced907160e142ab814b01be015c003862d0c6218cc4b384b90c5e25a427f81b30102188c2ad8549018a218c28d834d0a82232c23284610472250c4cd80c907d20f3422a40c58c6618b42a4838b024e0da41a08349122a232c062816082570e2c1c28557029600b476c862d0c6218cc4b384b90dc2196c317896909fe06cc3118051008a247c23485410a2603b428d895f0156218c7618163000d04a604086330c5a155c1c58385053e0a6c14a886d112e232c54f82210296011427c40e98c5a18cc354862f12d20cb40d9863112ce188c094812d0256) (ReplayFast.packedGroup 6 0x1e64151846b010215fc77887010dd21984076839100ee24b40fb814b0f7e00c408c89211d7a252a040c55b0aa20e241bf825908520202110c3d90ae907de01d81f50246017c4d18a270c5e18b42a8806706fe0e2c0bf881300d20244318896b0ab6155c1c4838501fe052c4c087990f7e00bc018807700ea21bc490892d11323af454f813e83eb18bc316863112d60e2c2ad85570aa20e241c2837f001a0044009818101fe0b340a588130f3223743df8117144e26042f0803112960e744904123800e0e1401d801f00420ddc1728122824f39fc0ed41238c5a18bc1c583850076007c2ab801702921efc04888f30246155c2a484ae824309d4115403d92960464409403b807600f42e083d30796026208dc063000d0266317862d0716155c2a8838506fe0b340a58327093623743df8a270236252a048c3cb0b81021e039862f0c5a156c2a8857f13ea10ac40980771259013617781f6807700f4317862d0c6218cc1c5855b071200ec3cc82c701f900ee01e804d07a6013400580df0076083c02b404d807a18bc31685570aa20134039800f010a24840438a270796126c509894b090e2862043c62f0c5a01cc042892107160e142ab814b0f7e00f401d85510c7e204c08c894b0796126a042c62d0c5e0e2c1c2855702961efc318896b007200c4090899d08062602026c62d0c5e0e2c1c2855702961efc0e0855106fe060404388130232045c4a588dd0936013403a8899038e23ba026c38f0c5e18b4318896b00720e141bb8979024200bc490886f07323ab40b0403d807618bc316838b0ab6155c2a88389070a0dfc02680fd0f32021404c814b03021efc4098087023202444a585c11d7a24b44708077000e00f40b0815b1d8e088475f4099810a18b4317855b07120e2c02680fd0f32155c2a8838506fe052c0c087bf102602640098091010f268c4c080e113a10216026803b0c5e18b41c5854906ee021443281ab010e3b3a054c41300ca0282042c62f0c5a021440980730ab60e241c5804d01fa1e64318896b0072155c2a4838502961efc0438099071e04844908127005e21bc05489d1142a02b40578405128e39ec50f8455141638944708e6a824f0134316862f0ab60e241c580fd0f32021440980990aae00e4318896b00e60e140a587bf071e048449080870c66260405485768243130423582a3036e00c407783c50cc61acc36240998c5a18bc1c583850aae052c3df855b0aa20f7424d8921129600c408c8980810f18bc316855b0aae004400783dd064e19144904085807618bc31685570aa202644328085010e001a04cc03b0c5e18b41c585570aa215241bb81ab1d9e021e0088099012e126c1948898810b18b4317855b07120e2c02680fd0f3200e4319854900ca021404384551132166c49689470b12049a054c62f0c5a0e141bf88130232045c4a588dd07320b340e380a8812318bc316838b0aa20e141bf8181059a204c08b88dc809b18bc316863112d6170417485c105420f6422f862d0c5e01343cc81b7005a0244374866101da03bc09086fd0dfe1c44318896b0c460a744378051041e1efc26083270be9048603980390c5e18b4311855b0aa217142e384050afe0bac56b40918c5a18bc02687990b820f6422f82a1005a18c44b580390c461a3438085c50b3a00f40eb820510de0bbc0fa404d8b820f64150802d0c5e18b4318896b0716156c1c480fb009e0134039886f0f7e0bbc0da84c102423be44a5832911320244409811908c60504192866d11ba1ba43ba868d038207da194c62d0c5e24b401c8633045a16242cd85dc824318bc316863112d6130403985570aa20254049889910260ca40908463823213ec339445f805a18bc316863112d600e41c5855b0aae15441c4853f0a7a11ac2318799125a03ec027804d012a024c039886f0f7e226440982ef065219cc08c8120854300e4317862d05420a8c437804f0f311016317862d0ab615242ce843708b6251a201c62f0c5a155c2a8838f091a048201ec55b0a920e241bb803c864f18bc316863112d6155c2a8838506fe0b3424d813f91ba17844a541218936252a01ec45b051e00f201dc03b0b8100f6317862d128e00e446785a308c900ee319862f0c5a156c2a484050f320c9c21683b308aa00ec1a48eb280770c9c201859d076600e4316862f080a1e6423582a3036e18c44b586230716155c2a48377005a006401e803b035a21bc3df886505de13042e286fd0dfe19ac090813e8693097c20286330c62156c2ab8389070a0ddc1ee857703c2084c143834908be123c73d898901c226c2247c99301c226f222fc001000a090420980a2869327a473d89dc864f18b431784050f3218cc1c48377128e0d2422f8025064e1196317862d128e18cc46785bb016227ca22fc62f0c5a251c22f8349080a1e64319838b0aae15241c28377029206b43df8865015e25f44f9802f0b760edc437445f869200e422f862d0c5e10143cc82a3036e188c1c5854906ee00b400c81ad10ca02bc2e280ed086b1c04203c6e90cc110161c5855b071239521a4c62f0c5a00e42ab854907120ddc2ce85a3119e0a3c34f81e5004a00a43df834911e5100e2ad85490766116a1c8c2a308d603aa090c121096a256a1a4c4b502450bae201842b12590ba617782f110de01443df429b894212b44ad42398426)) (q (ReplayFast.packedGroup 6 0x19c63388b1a8df702c405987508ddf15242a884ed0aae12b431986310c5a097c36e86970cd224ec49c893f0bca168458d46dd8a721b7458e469795e21a5c59346ab8d562aea376c6330c5e24c449a858711151b86555843715691a861bf8377063d19b6350866d15d51b76317862d0aa2152449b89350cc217ec276831d11f51b4e319862f116a161c45b46c58d8a09841338acc8d8b3bbc55146ab9556128455846a99c661a3a350c433086e2b9234fc2d5147a042c516469d95560b5451b469b8ee202b4416469789422c2a34acabd05aa292a345c019007a011409946738a92156c055845b163a2bac57b867108621982338caeb09422c0a336c43115ed19a63348ef314c919a627084dd14c1199e319862f007225742fd890a8cc70ebc2d586450d711986317862d126a24dc2fc892e89f718bc31684fb09f224242fc89068cb717741d746458e061bba321c4df125d18fe7348b028c7b2ac40858a528c47188c543463b8c1a29f2311c56b15ad18362b58aa68c172a5c2b58adc8bd3138c1f244fb8c5e18b427d89028bcf3a744fa458b803e162a2eec6b90b83185c38186ef0b59169658d84a71481128e25185c115dd128e2d284a28a7318cc31685391165171e47185e712651716319863112a6179c47545c195ce129451b45a58942129c51e45a385c204e2251cb090946291a2c5c199027115f634a86030d4a1c7a29fc62f0c5a22e445b85fb0bf23a1229ec6170b5905f6318862d02f914e649b85a1126105f60be85390bce179444d45398c5a18c40be83690bd2230228dc01f03320372289c7190dd9142e74081dc89f7253c2fd895089f317fc2fe803a897b12e449f85fb127912ee586842f15d1123e30b848e897318bc31688fd120217e447f448f8c5a00ec46385fd114d100e318862d0076175c466439d90f2167c43943298b3e230a193c9b1046a2aca177c62d1122156c1ef8551085218cc441888f10e616842024171880208d4177408187be15441bf838b02fe02042ad84290c6618bc2a48377063e13bc193839d065203a43bb87f311ee05c447c40e987be03a42718324865318cc3178328873b0c9c2ad83df0aa210a43178217091e22bc2fd839c864f0f7c2a8854909de18bc20180e9064a138c193440387be15442a484ef0ab610a4201839c891f0f7c074830d0649119616781dc88c7271c11a8b0c88bf07f40e84405938e1004586440390fe17fc442439d87be15442a484ef0ab610a44e68a79162a38c411a887f02b2206a194c90b0fee243c0b8877a81d303a45344327910217ec44a4325939a100458a42ef9c92086a062c0c505d716942d18038818b18cc0b1859f11461fb42ff80c485d329b42718b1c854329b41868b1c853b1d9c3c180b30e9d088e05780b1104d0886319862d10aa214c2d0882283ef0644319862f124a167c4418587124d0176410878080b70174000805a83eb0abc07d41b38b5606061f08e470de505f644e8e4f117d058623f82b701f905762368846829311d4281855e827f18ac2e2413b8a161842095c1bb0301048e1578258817f02fc0ae411d827204d400c82fd0295039e196860a8133003432140938a86151c2144087803e034a042c2f10982150444f813c807b0064003403b86fe0e142a88557071618b4317803b0246024c0348087007a1efc24d80850132252c0c08813023a2374166800b09f100f601e80998076021c00b809300d2048c513800700160c9a01ec1230c5e18b41c585570aa20dfc24d80850079021e091862f0c5a18c44b5838b0ab6155c2a8838906fe021407f8799036e026408f8efd0f7e0bc426080870e1e19a409e849b007b060401e40998c5a18bc2ad83890716021407f8799036e048c318896b0c46155c1c281490f7e0bc426080870e1e1c3433485f501322484018898f0806050204cc6310c6615dc316862f0ab60e2c0428123070a155c0a487bf07ba00ec011863112d6188c26082f1010e1c3c38685f5012601a40738099000d039e011855b07120e2c07f80690aa215241c2837f06ee084c13a80d301ae06a4221831d084e04ac11140998c5e18b4318896b03961c5c09f40878c5a18bc2ad83890716021407f8799024600e40db803b0156188c32e86fb0722021c778409381ce02160b0803b00be38e4317862d0aae048c2a8849b1296058401d805f0716156c1c2814b0f7e02144098119000e284c4c0802307ba28541e18920810b18b431785570246154424d894b0c6225ac09d85e111ba02640b0803b00be01cc2ad800700460f744908833010a22643cc8093065104ee316862f07160e142ab814b0f7e048c2a8849b1296058401d837f133a289c08c813b102629140be801f1d9d05860918009001e0262073c1230c5e18b41c4837f01ce05840058253064e226454c89c9045e2b3a0b0c5510ab6048c0b08427007601ac71c80e682c318bc316838906fe24b476382591132058403d89f51025039e317862d0716156c1c4837f01fe1e6407381f5036609620fac62d0c5e24b444c807902c106ce31787f101cf156c1c4838b01fe048c01d862f0c6615441bf8377084e10ac03581b30046110c06b8e790512238407341b38d32048e01d80ab0c5e18b401c86330c62188c1c5855b0aae15441c4838506fe02440fa812300be019c034806b02fe204c0d9822101fe) (ReplayFast.packedGroup 6 0x1a5638786c0821b1c8c08646478e32191a2a0c6eb0a811a2e37285408ccb1b8c2a0436d8d5e0db20d8c6ad06d90436332810c832706c40c940ed836e03b209dc62f027507d60df81f481530044054468980260e921c8c1b7072119ce3158ef08cd3132c75e466185f63b1232cc2eb128103fe0df80fe81f306fc07c40f7837e03da07ec1bf01f903ee0df80fa82ff06ec0bf41ad837206b20d4c1b90351175631985d4829706f40a54147837a051a2fbc6310bed069e0dc81a6835706e40d546218c5a188230fc62d0c3d1876316861c8c2718bc30946118c5e1842307c62f0c1d195e031871682c306fc0b0464380e20fda31fc049158917be38786888bd70db42a08eb10d61179e353836c8bc30db435986b08a73066406a4537889e146e01183be89f7017c07880a289d70664769445d80ce146a22bc4a109ba390a148c45d0a8e115a145c28b06e60a421c5c5370d310d2638c86b71c5d05762a4855b08b62c6c4f9866d0b8d02762e382eb02f9012604e8af102ba2bac316838b0ab6155c2a4837715de12b430b803b00720d24024807109f6116c4f483f30a722ba42758587094606b4449893710b23a34057879089f70e2c2ad83890bd50d260ae855b0aa215241c48377009201c41a4845b051e13ea1a4c15d013a2bc45758aef0c2e179c02480710aae152425686330c62154400f85e1000e17bc276834907e9179e577838506ee0b9434e8368809302740ae8af115d62bbc30b80390076155c2a484ad15ce18cc318862f0c5a156c2a8845315ca13a436784dd12a227a42518069003e001c47785810aea2ba402485928bc3007c038838b0ab615442a4838907e60fdc2768199000e23bc06a808f0e1913ae3198631004a19a21a4c34911dd12f654b85651619027625e88e10a92156c0ae85e108b60e2c2a8838906fe0ddc275807107e60fdc276831d045214e412e809d0136059c0038025035914e631986310ab6155c20885750a6e0f72275c5490ab6057422d8557095a0e2c2a8837709d214e42f38711164e13ac2e3806d063a0b840d6816e8a7315442a484e90aae12b458d867313e512f62f0815d06ee0e2414785490ab6116c2a884bd00e213ee1fb868b045512f62f0815d06ee0e2414785490ab6116c2ab84ad097a2c7434b87110a7112f627d84bc8bc30e2c2ad838900d217842f5c27500421bf4090822703d2190c102800701a6023407f45e18bd601a42ab8549095a18cc3188551070a0dfc1bb85e107ee13b418e865904520b942bb8ee7058117862f580690aae152425686330c621544216863f0bde13b433083f50d2e1b6c55e8b270c660e141bb82e50d2a178434f45ef80d20e141bb831d0cb208ac11482e50bde195c16046618c7e17ac03486330c6215442a484ed07ea198436dc01f0cd323bc00383498aea01262ad855700920d22330c5490aae12b425186db0cc2185c73046618076175c46a463f80d2057455a863f063a08ac12f8e7a8bd705742ad854908a6198437e81210bd6190e1c5854906ee190a330c5510a9213a42ad815d08a601a42ab84ad097a13ec34b8afd09d63b5418e86dd0bde08a227dc5510a9213a42ad815d08a6155c25686610cd21bbc21784b9063a13ea377cafb09422bca27dc55b02ba152422986ef1cf512f62a8854909d2155c256815d163a19c427d831d09791b3e5788ae70c5a15442a48ae509d219b426e893e8c870c7417081a88bd701a413a802101b90486034812089d7156c2a4845315fa3b542a4855109d6155c2568afd16161a5c3218a788b8f17ac318862d0b8d168e01285a28c07180c38e86ce8e2f091c11447118cda10bc4f5470d808203fa330c5510a9213a42ab84ad0d562ab421786608dfb09d401081ec8bcf155c2a484ad02ba0e2c2ad855108a613a433484a3004a0b840f68139026e09d4761806d063a179c0b646698aa21524274862d0cc213ec217831d15f619a430b89508db718c4317862d0aa215244ab89590bf617e4482894d0d170c7427644bd82ba18fa25cc4b909f218bc31684bc8d0f01a406e46598332007c0b381330bcf179c003465780da0e241bf80cf01a20f9c00381671d8e025c0e6825c8bdf15441bf8ed302da032c0038097025517861b485a111d5012600c804886930e6c1ee415d8c5a18cc2da85b704fa38942f086ab0aae15242568349063a2af427d815d1d8e2acc2b08ab68bc318b431985b704fa0d242ad85b50a921154038825f085a18c42ab831d045215dc73d81ef15de2bc45768ae7095a076434286870dbe1a9436d87070cb20b0416785e10ac21c9473386568bc318bc27d85ef09ae120c2f085d911ad19660e386578ad22a1a31ec6a50cb112be36f86568693156c31686330b6a15242db827d08aa01c42a884ed07ea0fe41c58ec304be10b471286310aae12b438684af0dfa0b3c477868b0aea0f7415f839b082608a4003822d069218f40ee8e7b0d0a26f436f864f00fd1bf609c8ed9026912be2ab8549095a154427684a3095e2c245938a4714ea061437e470d93ae042c4f744af89460e141bb82e50aae1524257870d0d3e18f2386ca5d146e1a740c2882c8d3f1a7c285470990aa02b43c645eb8c6218b42f5894506d117ae2f285eb11c91c1641880af0ee51c0e2ec88bc8dff0ebc2f786bb0de31bc438246fd89c2215a2e3c5c7126d)))) (q (q (q (ReplayFast.packedGroup 6 0x18cc31785950b26156c2ab85510a92105c0bf889904ca2b041218238832b058c062860b0c6618bc2ca859301be22fc2ad85570aa215240ca892b154e091c1338427113201c4221802311c90b1e06280df01222b7a11cc5691505058e0b180c501be0244318862d119a00ec2ab855115be124438141958122037a0b1c0c501be06540b1860a832b02445714163818a037c30b809115c1031606f80c500520074011838f0c1618cc31785950c62155c2a8849107d2058c0ca82c682c70e241c28163048608e21f4c3e9160e122451343e9890e123450c42c78c6618b445e88bb0b3e22c20bfc06b0886035c47883ba818b18bc31985931196165406f80c507d205fc121822b057e23bc319863107120e141638eb686532c2430b8b0a82ff232c062862f0c66164c1f484170b2a0e241bf825311c6001a0b1c389070a0dfc1bb8e9511222a82062c551071e155c248862f0c66164c46584170c160dfc1bb88e500de01ac03883eb02fe0c7c06284b916162b5459289fd090e099445840c58c660bac062832902c523962a4862f0c66164c20b85950aa20e241bf83f7000e13b446e825311c7072447748dd863a08aa465c38f0c6618bc2ca85930ab61544213809b11cd188e01482128c1722fc3058af71ce22b742b38b188c1722fc31786330b261654311842104a2182a311c3df0c6618bc2c980df0ab61544048842681bf22fc31986310ab6152446084530aea15dc1e081ef01be2bac3118ab510f627cc4658671024d232e55a8b1b05aa2904581845d1cd121ee024866d1195188e45f80df11c22a5c2b48b1881bf18cc3188575078223042ad88bf0a92114c024862f07120dfc06f862310f62384129859b073a0fe446e88df885e236a46ec63f150e08bc4de48db9c820f8243dc6330c6215d406f857703de0f0443d88db0c6618bc1d586b90d960f841fc859291b722fc31986310aee07bc06f88c110f6156c2a484530c7521ee319862f05d610bc31f887b1555235e219842f13d114fe0248389070a0dfc1bb863b0a7e278455088cb8d8a39ea29fc8910a7e39ec55e489184ca098c4ee463b8c7e1a5c29f8af08c4718c431985770aea23042ad88bf0a92114c024889111ae083c72983d90c763a5446586228c7718cc31885750aee224446b83d9041e18ea46bc6330c5e156c2ab8389070a0f74109842104a2166a448c6330c5e0e2c210859281bf18c4319857703de15d41e0855b117e1524460845300920e241bf8ae5158e224476f825311ae0bac132826313d62ab472980211ca2265406f80350756192435f48d786fe0124460889107123b7c129822d158e2b9431886330aea0f042ad88bf0a92114c4658aad0716235434c83ab0d52086246ac0211d0d232e31886330aee0e241c281d71cf6084c7298698873b18cc316839c9123012456386310c6615dc0f7862f11c22ab4131887b83b21a043488e3f0b290ae615c81d4873b223c1ce887a911f0bac319862d111e168444848c780ca105c1f948c3803607a2460ce71009218cc318862f0ab6155c1c4837f0aea16542c9857707ba105c1078252917f18cc31685b6917301ac00348b380260e8a457c33d04b1228e01481ec913f0a2c1468029054e07aa44ec3610355014602883010295226e26584c3077122664f189e50abd225e1e08578912b0414624489381ba0354445c2a901fd22260828b38910b10bc1f0488384c63a62440ccf90202329243fc1310b1313240a5449f8c8a1b2c348843304ca162410c42d1893e0b4236ec22d0db921f6156825890f30cdc152838c90e7270c4e0838c90df2994531838c90db1584537486b9a06040465c486385fa051e267814690c30ac42ea48598de21a0a42bc1051939215609884c90959214e0828c92908f12841d648458a1210a2419c563106315846e9482d83fe07a2395c72b036d07d623c81f4904708d403f481b841e0f4c2bc4811878212741de474f8e9e1b422c4c3e10b1216aa407c6390de91c5e1ec871690070be42fb47fd887a0f3c1dd47f388621a9635283aa8fe3158467147ef8ac2361a3f6c3cb07451f8e18185f68fb308442fb47bd87820e8a3d8c01107451e5e6cd826118110b6e10182db03d51e4623b85d48f0f11c42ea47838ac2300a3c0c1050eef04246154775895e1a4a3b9c5f70aed1dc601486ee8ecf042466e4751820a31823a7c63904311d161e383ba8e4b0f2c1d0472387960eea390c10518551c7e0828c688e3b042466d471984ca086238bc00d07491c460828c5a8e1f0b540ee470d820a317a33cc67906d91c2e0858d1685a709840ee42d185a60b442f546ef87960ef2375c5790aea0c0c374c4c70bed1b9618381668dc70c1c74546df84c2086236ec1ef03a11b6e0cc80868d9f1c2c77486088d83193c34946b7850607a2359c0611cb11ac619882588d5f19043984615804e1852356c01303a91a9e0338e3c8d4b0f841e083f907450f361e6801d00a91a7e20083e08c2b003c76745ed8c2a17b2345c431075d06d62e187b10d15020610a8080818b135c0624085836a021234cc59d0e2117162e2803881cf189c0734697809225b230dc2fb1d5517d631485f4836f189430d40ef836e03ba075c1b701d505060da8140827b06d409e46098c4e18222e1c62b0b8519e637486788ca31a9432846498d4a1922327c6df0c9d) (ReplayFast.packedGroup 6 0x129c16a812683c7037c31f80490c6218cc2bb81d70ab6152422a83b713c2056c43d415d86d218c421987050bca39e458d40df8c6618b410a81e301be3b34011815d093e065c2dd415d81be078c0ae80c5156602442b18aa682bb057411682190d1e38ac71a40df83c608541c4837701be188c06f801f03c6057411686330c5a16dc1ce44058c6618c4717439d880a24941ce86330c62156c2a4845308c61a5c2bb857503de0f0425183ab0d721a44365821b07ca13e455e44a3842a389c13185a488c718cc31782ef116d101649286330c6218b421685bb0aee15d40f783c1080a2aac34b8e98880b10bc471439d818a18cc3168ae9073a10b42dd84ba873b18cc0628ab3042a18b473d85b71dad037e0f1815d045a249410a80c50c6618c42ad854907120ddc143845502b6127c10c868f1c6638ac2bb857503de0f0420280df11ae0bbc1d58ae885df1c0c2c288b483c708541bf8389018a0574470825482bb118c4708463005200941ce82ef0c6618c42ab85490aee078c0f084b502b6156c2a48455094602740ae44a3818a2402231c463093a08541ce838906ee0a1c1778001000a0314319862d0ab615441c284a3004e007407e82e50122065c21285bb0146127c0be88be894708541ce838906ee0a1c17780c50ab6152422a815b093e128c57489e90cda1b4a251c39d042a0e241bb828702b6127c23186ab0ce21a6473d44638002128c0e881ef08c5128e319863111a613f224fc21511222302231c215073a0e241bb828705de00040028925018a18cc318862d0ab6154424f801d01fa15d40488197076a10942dd80a307fa118c19382631159127e10a839d07120ddc143815b0ab6152422a85830b8a18cc3188575078208541c48377050e056c49280c509460b3c0ed81270d022ba44f4849f15d5128e10a838906ee0a1c0ad892502ba098c25145c5818a2acc4ee86e10dd9160e2ab854909590e7617780010c6618c42ab85490042008c00f801709fa07440f7839d0aea0f0425a80c5070a0ddc17289090b8a1a74494858315651a761c2837705ca1714062862f15d21a742c388ec9253031409382d50b0628fa484ca47020228aa27ec6330c620e241c284fc917f031458882351395128e319862d02fa2aec5778e7b085a16ec72d439d803e008c25142ef842a0e241bb82ef00420e74311c289019e39e21cec2ef004618cc31880010c4607442ba83c1003e00840f7862d117e16dc2ad854908a61a5c1ce88e3956a29042d2c5a5024e0b5458d48bf8ab6152410c868f1c5622fc229839d080b076455a42ef800208540028925018a18cc316855b0aa20e2417780291d9a007407e8091032e10942dd839d014627cc362840510e1188e319863107120e143118021002e13f2311c6330c620bbc311857685df0854319863107120ddc177815b050e07842bb42ef8ab6152422a8001000a2494062838906ee242414689f3161a19b401b82ef11c6028a29cc0670a7123c62ad8557009e23c474383dc924f243c0a8880c924b031457c8af4924301b40b7491f89c60c3474243fd87120e141bf8377123e10044db83fd123f031456d83ff1389245617081309223018c05149098ab615241c4837708b20a341ce44fb801213ea483c069044d2416545842f150d240e01481ea8c470e241c2801d0c45240658882311535037e01d86330c5e037c45b48ff804a07a247dc01b000d23e6038822891ef085406288bb061a29a41188a4e91e701c411548ef80ca104c1f948eb88560fd2472c55b0aa2031421283f907120ddc146854908b218cc31888e50da6099404885750c7e239e1e088cc91cb156c2a880c5084a0fe41c48377051a152422c838506fe0e7412a88e50e060244470863f10f62a82472c8e10d89238e1fc8acd13e61c0c362842991c2159454b41f7818a156c2a8838906fe096421482ef0da607dc4e38265136907de200823503ee2b32466c43111b5232e01483bc9193090400781d091831b144f948bb818a0e241c2837f06ee2c5454e823115a922c677088b1150208d44d648b1846208dc4da445f8016117a44cc3a1002210a22cfc61716310e6e116870284730fe438140c5818a18cc318862f07120dfc1bb8239012215d402485950b2610841cd825311c20a241438e79019e032400342398472031412f86330c62156c2ab838906ee15dc2ba859f07160f74144820f1cf210b43a7856b14fa39ec543474f87162b5c73d8aa68b3f08e42cf88e11ce908e611c86330c5e156c2a88edf0b26091c21347038e9e0f822cfc0c50c6618b41c4837705120a1c22785b4897318cc316838906ee0a2414384490b6908e646080c507120ddc30582391cce167a11cc703097239c411c47038ace12e2305c6330c5a11042da44b99ce22b7c062838906ee182c4608441088612e2305c0c51cf21c0c30588c08e0739e47388adf018a0e241bb8703097312e41464703918e23041df83bb0aae152438184b08afb15f410e47038ab615442a4838900d60fdc27686a7033205fc06a460b87120ddc0118029051d167e47082888973399c73b449184ce07621f4c48709050b1e1238063044d065602780fc82ff010c07f41639c961a4a06fc59f1191031606f8091058e0314319862f0b2a164c2ad855102c6109c128823882c7037c0ca802903d20b1c0b180c50c16)) (q (ReplayFast.packedGroup 6 0xdc2af403b806e0e3201cc23d044d00de01b80910ac200ea01bc0df00920dfc1c480c5006e18cc31680390b6e12e447082551cf2112431885750aee0654305838b010223dc458806f0826004405140df8c6618c42ba83c1006e012431680390b6e12e4470825f1cf210b430582190d1e38cc06f83ab150d037e2b28091806e0124319862d007216dc25c80c503ee2c3a040c037009218cc31680390b6e12e4048856501be238404040df806e0124319862d007216dc25c88e1150102060488039006e182c0be86330c5a00e42db825f1cf210b43188080812318cc31680390b6e097c01b8e79085a182c02480c50c622b2c5748081843a0d24347403b80922b3a01cc0df007600e406280810b022c3a040c0e901be00ec040804907120ddc302809103c20a240fbc0c511c215a454941e181be100a048c0df007603a430280c51622012456580910c5a155c2a4825f1dae09944f8802103da0aec17084b1147e12942f188d8810303140408b0c81bf03a406281e1161a158406f41e181d2185c59080e90c2e397c01b40df8b3e2c82048c297007600e40628581160102063028b18809300dc31986310aa215241c48377009201c40f0808101be0a3c11388dd09da190c04883f481bf00dc03880490aa2152422180230c860fcc2768007063a07dc47c409183ee3ad42ba4081809200a401b8071018a0e241bf8081000e037c048821b11f102460248081005200dc038800701be03142ad85510a920c74276809111d5037e00880de852f0ca45814293924e217a0cac55b07120652110c1530ff5086e470825c83ef0314747855b0aa2026c2154081810201220f1c8a5114e17e445041e18c1600da074c0c501d22c520cbc4130131037e2b180de83232004426815111e9056e3e1881d02aa2062074c56116490206062808111c22a4a040c0c50ad6024456d40378102158c01b809101bf158456f4081806e02440628adb0ace2c3a027c01303a100de04081d7009218cc316838906ee013c1448197006d013e2a8854902b6013c06f84ef01020124350855b0c6618c42ba83c103ae2494074859d08a606440f0863b04c639ea0c8c59d05d63b542478e5a81d315442a4815b009e037c27780490d4218cc49280c50c5e18b401b842d0b760ba45868b1d159a0a840fb40378c6618c42ba83c102b6013c06f8925018a00dc0748ae9032229a201bc92502b6013c31986310aea0f042ad85570aee083c1ee8037018a2bc41d586b90d960f84743832481d324940ad804f01be18cc3188575078207842a8854909de03a435c80490d4218bc0f1830d09c607de48785810ccd078e1d58a5c81d324940ad804f01be18cc31885750ab6155c2bb820f07ba00dc06286cb07c20f9474380e883c3012431f8ad514ae06461d5815d89c618d20adc08103ae012449286330c5a156c2a4838906ee115414385bb02b6057429f8acc809f01241bf8389018a095404081d7124a18cc318855b0aa20e1405581e10aee15d40278213005a0f6421284fb07fa22c443887590322221c14b85a108d604fc21a80ec83c3020412f81e103ae18cc3188389070a15dc2ba8e7b04262a1c1ec856b0e9d078604081d7071201241bb82890c6618b40cbc42d0b69013e319863107120e142bb8575009e084a0aec04903ae0e241bb8287018a18cc317849f1cf622d445b8ae90b0e0bba0adc92511ae19b44f940df80ce00dc31986310ab6155c2bb8575041e0f7404ec013000d02062ad8549013a1154229891d0c6618c42ba85770ab6152404e8455009200dc49280c50aae0e241c2837f06ee2a8406f820f11e20f747438013000e096406380c900ce020204ec049006e249406286330c62156c2ab8389070a0dfc1bb85770aea027455080df041e0f740ae83271d0e2aac0628ab300920e241bb828713ba056c21886c50da5057604e8aab018a2acc1bb838506fe0e240248aa1124a057414389dd02b610c4362846282bb027449280c51566057420089b10c6218cc2bb80df041e156c2ba855707ba00dc743415d813a2aac3188633124a0ddc1c2837f071201245508575078218b40ae825f0b76237c55a415d924a1c0c2178e791569037e31986310aea15dc1c4838514fa084c1ec860c813b39e406288e1124a027425d80df0aca241206fc09d018a249421484ba813b238406284bd124a18cc3188575078223841c5809d00920dfc1c480c504aa00dc2a4837701be2ba41d586b90d221b2c1f2815d11621acc74381ab14d20a340ab822081bf0e2c1c788e10092037c35c840502fb159454340df86fe0e2406282550d221b2c1f083e508020fec06f84f911760576447821881bf087410d82930cb208c4757409d809203147364037924a0314319863107120e141bf8377000a000406f809d02ba012431f8acb154200842bb88e1032e00dc4f081e104aa10c40ad81f7159a2394051415d8c6618c477286330c6215dc04e802915760e141bb802705ca008c4ee89250c6618b40cb85c7076e10cc2dd8ab4813b249406286330c6218b42ad85510aee15d40f18027004602441d983b5006e0edc21285bb013a27e45888b1b0f6e099c21988aa813b0e141bb81d705ca18cc31685bb0a9206b42e3817d013a29044f982d502ba1a6a0f1c6330c6215d41e0857703de037c024863f03c6007c51a8ad306d3) (ReplayFast.packedGroup 6 0x17542d7832b10a20364413846104460d0c4b780ec861f1cb417681bf037205443a9829f005e0c840d7855d070e18941a381910bc20db40b98733080e03bc29d846b036e216c2ce85d485cf06e402a81510e5a0c3c17382f1105e21742b9c55910050c3e0dc81bb061e0d1c3fc81748a3b1604589434586fa154c309432b8aba0e1c2d885d4861f01540a88345037e06e43a981b1035e06ec1be855d0aa60e1c18782950546209c42d85d50ae216742d985b1109221440ba84690a3a184c0db879f0d5d0c3e02a8151068a06fc0dc875306421cb40d7832b06da197c203862910920c3c2b9885c861f01540a881b90e5a06fc3a981af068a0c84195865f06da101c31488490ae2216c2f386a30bc21ca41be85530c2601541908151036206e40dd837d070e1e7c42f80e70c12176c2c3882b02b6071c12a8215061d18a601884690c0f05042b7c17301dd0d160dc862b0c52216c2b7885c80ab06ec1be855300aa184c4064191805e0a7c369814080ab06e40dd87d1068a1cb4191805510160bc426081bb037206c42a583751626187c0ba81b903761f442908627037e1d0c0d7819110120a8c23585e10bd61c5430385f4832306e40dd87d10a42189c0df8743035e15741c385d50b3a06dc39787310e661b9c2f085f5052a181c3f586410b66118440240558e5a06c458981bb037e1d0c0dc87d1108220242c2858703221f8402a899f006200bc3ff85730fb901560df855d0aa606f442180550ae60f64748805280ab06fc1be8387037a016c02a820f0d85210e00b801913f606145244841837606fc3a181bd0ade15b43ee805b005e267a3fcc54b06ea187a0d8c54b06ea187c0d847a3837e06e43a582a3107d054e0dc81bb1082054c3fc4221837206ec110479d837206ec0de879d02a61e8a09ec39102e604f23d3c80b02a221723cfc15109fe217a396c1b9037606f43d381510f3d06c60dc81bb108605d2076c0ed0e5a06c2421c55306fa184c4698843037220f40dd814f0fed234e0dc81bb0bfe17ec1494843837206ec2fc82218442210a464c413002223bc1fa866701220e8a460c697009122fe081810b18c922ee152825c916f22dc63584891add22de243848b18bd0bf617e84cf029522d613a81e8916309942d548ad855e03fa455c41107e9229e13e822a914b0ef423783be91230cfc1528252911f0fd423683f6910f000c768487b863a23e213cc5350c3d09ae13c826b007521e620983f0817f091c16386570842004448880bf014d21361f383ed0b050576217815d1c5120760048e3a90330c9429283f49003008c06a47bd879615e23dcc7bd07551ede0ff81ea8f6304c409a802709591e960df81b91d111d660df81b90e9f008c22180d48e6f15ac54447058ad629fa376c56b15491b862b18afe8da7197c19546c585ee07aa2f1c4730bc50bee17d82f303d5036e007825103a9036606c800501b51b06033819909d61ade0b386ab8a0e04aa350c3d3003a0eea17fc5770af2134417f85f684b7215409c425784ae0dec12d469d85e6074a25bc2a308d604fa259c4b70a8a12ca34dc4c509591a6600c81388d2f132c26183bc8ce3150c2a78458849b093c125803a84930924126803a8cdb0cec09d466780d6110c1f9465980421ada326c44907e50b8e01282e303d9191e23e80fc8c7f11cc22fc52508b5028e007841704a2028a0fec1fd0016006c41681d308be18ee0f5835b05e600da31ac0b70caa18ce35c83aa8c631314258462f86ca14d40d5462d88e603fa311c001039607a230dc22700060742306c2730075182e0ff82ff05f2128e25181d28bcb0904113822903c213e22f1c2a9018603ea2e3c241048610aa2e2c5270c3d16ee1b1835911e5169626884cd0d1116861ad835311e5167e009807109f607540e88229065e15421afc53106be187a2c6c53106b2187a2c1c013074e0fd445984cb0a4a140423780488abf123c321855b87760efc211c523084514fe297889c89f3003c12088c909f214fc0ea455780da08a22a4c005000208a411381d103aa13ec19785488a7f0cbc29f455191f2089c2a4c3550a7f0a9c01d45118a2204aa27ec50d025513ee0ea82fb03a1082e005820b03a513e6120800f11920bec0ea44ef80520eea25ec021050607b225dc509009112e60e8833703a512d60ff81d1094700040f5449f80520efa247c07107e5118e236845887fb01a413a802107fa048221ac22b0662089a214c2051185108e26280c482bf10cc1f240a5848e195c052833302be3b02202c071005223cc1fec1e9044e0d4c17a83fc880708ac11383fd855a0cc401d43fb83fe15ea1d9c1bf037a006c00583b2879306e40de8914876f06e40dd831d02cd0ece0fe8052873b06fc0dc827501a50e360df81b9037a1ee439b80af0f490e2e009833b0b1a04ec1d343898b2a165c19d83858a1e18421bfc277045600140f6437780323b3a1a4c52b00910ca603f80350c8e19320b2c3570a5205940d4432781fe03e41548906864b10441f942ef867e164430942eb89aa0c140a542e9856e03fa150c4c509a604da14bc23510461b0410c421b87ae15ea0fbc4210f610786031822706aa08a20cac5c902fa0d8c2da417d8b9216e20a4c0a701420abc07e40e98846037e2e48596806f00dc43c40c5806e0522048c0370791020601b861a8093))) (q (q (ReplayFast.packedGroup 6 0xffc2da8599071629620c5c1b9037605ac0c540ef837206ec0b5804d00aa295403880ee831715a45374189837206ec0b5804d00aa295432b89a714ee06fc3218a5f031210cc21789d514b601a44004189809a06fc0dd878b127e23f440285fb00ea01dc49e888d0b22248a077c22904862934076c8ab01d9015602a80ef009a152c1ba81878c3e05ce2e485b681df01540dc81bb02d629dc2a5837d0aa60dd4310861102e606e40dd816b14d629cc30b80ef03c617f446740ef837206ec0b58a6b07060df41c3837504ca275407781778282297a0b9c1b9037605ac5378a6b0ab20e0c53985f70c2e258c2eb896480ab06e40dd816b14ee0df42a987f900aa18440c3817302ee29ac30b8a7282ef0df42a987f90c22061c0dc81bb02d629dc02a81730bfe17ec2ac838302ee17dc4b041778b3a0df42a987f90c22061c0dc81bb02d629dc02a81730bfe06f42fd87bb06120c2c4b8804d0afe06bc178818912ba0a8c2358e9f02ed06262e4804c82e706e40dd816b14de08542ac83830bee05cc2fe85d712c505ce0dc81bb02d629cc4b8804d0ab2152c1c181bf035e0df41c38375037a25943df881310ca25ac27b8519098221bc26e8a5f02e60a34035874f0536296a0b9c57f0b3a17240b98968830f06e40dd816b0ff20df42a98611030e246c5378559070617dc0c44187837206ec0b58a770ff229bc1be85530c2201542ac838314e617dc30b8619031617e40c3418d88920fda0c5c1b9037605ac5358971009a15fc0d781bd121e1fec3da891709ee13040b985c9122506262eb8918830f243c2eb890c82ef0a8c2e14173854611ac0da415b8c2e17c209fc065082e0fd202ac1b9037605ac53b81bf06fa154c02a8611027d01560dc81bb02d629dc0df837d037a1d0c39c877b0f2a17ec3c9813b00aa1e3a0a0c4dd10dd04fe09f85fd0bf21dfa09fc77d0bfe1e62077c06b037e06e412f80d901a611240108a6b04c62942026c1b9037605ac026886d14cd03b62b58a5881d7098438140e78866099438140558232280a026c05501ce05640dc81bb02aa154c1be86130fae01343e981b10a39013602a80e702aa05640dc81bb0aba0e1c2ea804d0a2e14540ba85af0f99013602a80e702b2055407680eb037206ec1a287d7064613d431381bf0e7606f43cd81b10ab20e0c0d786410cca1c9c34686950c1201343e58031078a0e3c077813d8bee1f52077c1b9037615642a985d909361f3a026c1b903760d143eb81bf0e7606f43cd838306fa15b42b887d50f82176c017829f009a21a43e340ed837206f40dd879b097e13043e5856d0fa903ae07381b900aa05640aa81bb0aba0e1c2ea83450fae0c8c313859d037e1cec0de879b036206bc29d846108d21f343e581770b6615b40ba87c50faa0d1c14a82f10e55039e02a81b1037e06e40d781bb06fa15742a983870f3a03b43e4874b0282045c0a982f101ce14ec2358461107e20e42ea81770b66184c2ce8175103e08841a78295065a1caa073c0550f3a045c0a984c105e205040dc81bb01da1f2427b81bf0e9606c40d7855d070e039c0ba85170c82150439882c50cde03ac2ea859d036e0d9c31480ef106a00bc2b8881481d701543ce811702a613040d781b9037603b43e484f70282039c0ba85170c821c0438982f1037e1d2c41f85f50ac219ca073c54b06ea18840a080550f3a045c0a984c1037206ec07687c909ee06bc07385410cde0b14320871305e206fc3a5813f107204f41958345103e17d411082950162176431480eb107605cc41a413d837203b42ce814100aa1e7408b8153098206ec3e484f7035e039c3208701027904fe2ce814100aa1e7408b8153098206e40dd80ed0f9213dc0d780e70c821c040bb813d907e1e8c09f40ef8cde0b1430340e781da06e402a8515107205dc2a583750c4203b43d181b9107e01543ce811702a6130417881bb0f9213dc0df874b036216741a284b704421c0437c832d080e3ba409e80e70bb2176c2c28587107620a441b80ef02b505de2ae83870b5e17520b9c1b9037e1d2c0dd87c90aba154c039807702ee20da077c1b9037e1d2c1c1837d02e601cc077802f059a071c40a417386fa15742a9838704ba10ac0e383990af1055e2b18a1a81db055c02ac1b90376015441e80ed121605cc1a8834d02ea0cac4504173837601543fb81b9107a15741c380ed121617541a28927065a13fc2ce81bd0f66045c48684c105e205040df877b036206bc0b981750a4206dc39887330c821784230829511fa16cc45041738aba0e1c2ea81bf0ef606e441e81af065616bc45088fd052a147c23085ea827b1b3c2fa40ed837a01543d98117121a05040dd87f7037e1dec0dc883d035e0df42a980ed010b0a8c26082f1065a02140c7818d03120db420389730279021619684ff08d60a8c26082f10bd615040c58187058a0e440b98084828306c44bb40ed8c26249a02ac1b90e5a01540a880ed0982217408bc559070617da076c1b900aa05440df875306421cb40d88383035e06ec1be82e7102e00bc14f82ed061e05d4076885b0c5611ac0c88341105e15cc42e81411e0603bc08b865d105617bc434804c82830bb414f802f037206ec1be838700e601d40b9815b0282097433581c10cea01320c8c2ed053e00bc1b68191080e15ba076c1bf03721d4c0d7855d070e) (ReplayFast.packedGroup 6 0x1d0e00c81308e730194003412185ca0c7409042b788fe0ada103c23b040e0742399c2ad115d1cc6286849486a70ce409542f385e60d4a397c26303b1172e2e583888e5b0a04171427183fe073a100c2710402079a395cbf91826138c60f426d84f609b226fc72b0e5a137c2708dcc8e5b375c2718dc88e5734ec69984dd1a611ca63948d231a36137468c47299b02138c2708d788e4f230422d471580e20c5c139822a8e27004c0e9470980e2089a357c6af02b11c0601383668df31b24373c5130a790cf6036833d02cd0cb6280832d09291b4e21683248d9f22a427646c3896612c426283ba8d5f13b4281848e8d4708fc114461b83f2186a234c0d308d2035a34ec2cb06220b0215bc2b701f51a5618b861e8c3708ec134861a8d1b0d6c155803a8d0f009c254814b026119d62e4813b8b2e164c19f813a8cdf14042618523009119ae0828c7087c70ffc1f144598a56116225dc3a50746130c25d466788260e8a2fdc26104ca368a21fc25f05350d06237834087a301bc21f43cd801a0f32162c06d0bf50a8e162802105450f2601283c8818b0f4406246658172135c183818302dd198e1318c228cbf15ac6af465d80ca0d9a136c26d00751906630800b167518ee22083be8c5707fc08b462988f621821c8c2050721179603185e48c4f083c00581d28c4b01a4114429380d6110c01182928a37110c28d44998046126230cc5c90ae918362b48cfa8bcf38cc71583ab0bce0762232c26308c90ad623b82b48c1315ec15ac2b50ba9181e2b18dbe8bc3091c2f045fd8a9a0cb22fdc245062a08a22fcc85902b517d6296861c8bdf159c66c457d8c2e15f22f5c5c90af1179e0f788968bc3105c2cc45db84c230622ecc3650c41175e2b38d568b8b15ac2b185671b19170e2b38d928b63159c63545af8ad631722cdc22d0b2d16462b8859a8b0f07fc0e84585848607422c1c567180515ce28285928adf159c5e4456d8ace36f22adc56719751546132821c887f10e421f8049082a13941fa45418ace306a29dc5671c1114762b38e128a33159c6fb45178ace308228ac567196913fe2b38cc289f3158c2b38d0a89ef1054272818e85270eec14983be87e314340a443418a9e151c23a84ed07e10a4e14984430682199a27ac17b029113ce13182190dba0762278c82d03fe074c31d81d083b70b540ed44c185f600da25fc44f050616e225bc267017106ce21981b2893718f437a449988860a4c2af449782ca1a1a235c4311c8511a629981a8867b0cf4114446184ca10dc331442387860eaa203c52901a9101613b81ec875f12841d743fd86220cdc11443c587ee0fcc291850309d9027e0dd81bf013d0ede1f9852509d90ece10181e686a70d4c01d439d86a60d54451439986663b0219ac3350c210d261fb888f06910e4600d81ea87170d840d64377855203f21b6c27708690d9e22083f70ab60fca1acc263180d0d3e01383d109520ef21a6c5010a120fd21a3c01d07a60ef21a2c02707790d0e24c854d092d0d0621183f6865b1514276432b80ca2322193c0710aa1029603180a486470d5427c43218b060fca0c4c46d03110c3e17a869c8617104440c40bf80ce02fa178c00906ed0bbe456832685db101445142e9804222d2173c2430a910b6e03288788147019405142c587fa12f2151c06907390a7e18e8920853701b446e429580d2229a149c06b0eb109e61b2827883fb0ecc0fe422380da0eda110c47f05d1078e1ac85c4836f143c177405189a601420dac02505b506c60f581ed03f607e430641af83a2000c114419188e603ea0c7c07107e9062e2e48576831311bc1d14177862209aa0acc4f30a8613c20aac02504e207b20a9c5050c2104f61528286822f003c12881d0810b0a9c1ad81df050d01562d98458809b0df42a98611009a021409e85d7022e01540bb890c827b01540dc81bb05250216026837d0aa6184402a8559070606e40dd808502aa05643eb85d702790216026837d0aa6184402a8559070608842eb85f702a5013659180550a9606e40dd8375009a188458b81750c2e2c7a026cb2312ea0df42a9861100aa01342ac854b070606fc0dc81af03760dd40de85c90c3e17dc582817509c2234c485890d107a1fdc3d9877b010a243a0bbc1b903761e9a0a0c45b07dd03be0dc81bd000204ca076c06507e901560dc81bb02d601540768a5080ab06e40dd816b14ee29cc2a583750c3e013402a8a55037e157409089d501de097c479817314d6116430b81410e1103be02681b9037605ac02a8a550242152c1ba861f01de09dc0b940ef837206ec0b589d50a960dd430f8a73009a015452a8657134e29dc0df855d14d6185c0a0853d0de6391c0778a5f08b20f843c68077100d050621684330c86297a076c54b06ea187c0dc81bb02d6015452a8a7707060df41c3818b13aa01a44538a6b01da10b43218177031103b60dc81bb02d6015452a804d00d208a41218a4d14ee29cc4538a6b0456097c0a080ed14bd050629e86f31c8e0e0c1be838706ea05041f2418b837206ec0b58a7701de297c1ba838306fa0e1c0a081b9037605ac026854b06ea187c0c5825f04ce05cc535418b837206ec0b580ab01de297c026805514aa195c4d381d70a960dd430f8387031629341218229044a000c14781d503a207bc0ec86851c8e0f941f1842d07f2)) (q (ReplayFast.packedGroup 6 0xbc111807680a700041d2404d8206285a018c0e10ed100be017804d037206ec1be8375024a00bc02681b9037a0afc098402f837e06e41c3837507921c14017801f00d6021c07580d4805f0f240dc81bd005e1274099802700622abc55c84a1155100c60de81b9005e12740998019004e001409a82cf01de0f24382803100ba014c56884a1158501764fb84a113cd014e0de81b9093a04cc0138005026a0b3c1e481bb00a6059c183873b094204145144053837a06e424e8133004e1cfc250810b14b500c61c38375050e06fc0dd8ac913da265c13082d30d021a44018821d00ea02a40448ad8806306e40dd86e302cd00be1c3837507920a1c2ac854b070606fc0dc81bb06fa154c0de802f000203bc09884ad059e01741e6800b0012124c129803100a62b244f68873142e2a3c130822f10ea1eac08c87de80a7000c1c1837d070e0dd40828053141d01760dc81bd005e000409882cf0ab21c141e48383037e06ec1be8553070e0dd402e80a9001e124c12a83870706084c0018375050e028404f8053142e2a3c0f880ad04c227b2056c1bb037a219c3d481190fb5014e0dc81bb00ee059c18380528143265c082897e80bb0f240178001063e06e40de8131059e000c0dd809f00ba25ec4cb826105a6042c4c18167060e38da04fc38306fa0e1c1ba8ac9020a283a02ec1b9005e000c1c3837507920a1c0dd805d060e059c03b807480f70384117875680eb0e0c0df81b903760df41c3837513da21cc437826101c21cf40a8874880bb06e40de80010262047c1c181bf03760df41c3837500ba27b4439826101c21cd439e87490ec6078c3b7810f029e043429083510cee064a02ec2cf00a7041437089ce80631bb453d402f837a15642a581b9005e0b3c3d8402f870e0dd41e482870e0a15642a581bf037206ec2ae81bd0f6200bc03280a90142001c01e808907ce009c0978abf154a278c4c683dd071a098402e80310ed900be1c3837507920a1c01781c90e0a0df41c382590a96154c03a80531dee13b203bc1050216280a029c00507e60c940298ad9020a284203ac1bd0ab2152c0dc87b10e0a0f2421683ed000e00f4013812f063e01dc285826100ea2b2203bc1bf013e2b0a03ac50b04c20414506402f837a15642a581b90f620e1c1ba83c9050e1c140df81bb005e276c4d7807507ce0fb4003803d025e261c07087410eba01ec3c24075879206fc0dc807507d6001c01e812f130e1d1c07086fb0f1100be0de85590a9606e43d8838706ea0f241438705005e3bdc00383eb07da171c03a89c10216269a03ac1bf037206ec03b829d015a21c403a87e4815b02b4058884a805f0e1c1ba83c9050e1c140df81b90376009c00c812f005e277c4d9898b0e8e038437d87410eba1e2403d83e70f0900be0df80af13ce26844bd8747005e1d7410b822f0ef20ae44ec402f837a1e643d68031005e049a3ccc1bb042e08bc03a89d905721fd23a3c1bf03761fa43b6807510ed02be0df81b9037609843f488250eda21dc05780750a1626ea39fc10b14e51cee55486e18dc23a2a04fc9bb13220984070876c811306fc0dd809f0112028231bc4110745109631b80b6816707c40ec407987961a2203bc1bf0372109403b807900f61d1c059875680f306fc0dc81bb0e7a02cc39d4077837206ec03c80af00ee1f0a212c73f00ee109239fc1bf03761d6c03d873e8ecb10cc132853c8e9b00a43db473783fe079a370ce2d05a5171e4ea8103139d10960dc81bb0fce02b43e6431f86ea0df41c3838304ab28240828aae8393273c08289ec824b0014092416387b207da0abc1630431014e2b5838f0aba154c02985c7140e040c1118a4c824b05a418f405380a60e1c1be808904a6072412c858f0ab20e0c3b9405380a6154c2ae838f0112109c1be8375000e3bdc1f5831f009901760df81b900b9014e044855d071e0df41c382590b1e014c2ac812507ba009c04d41258ab20e0c2fb857480a702241c3837d00a6094a075c4490511039e13081d880a7002c0df81bd0ace288c107805300320404521408981120944370810502ad026e073809b13fd039e04d81051475026e0848101142d0176410805d0eca02cc3a6405d837e06e402e408981120df41c38255082e1cda044c38f045a0fe42a5855d0aa60f7c212842704a2091c2c7809b011203ac092856b14fe2a143cc80e713b21154218870304be16e23ccc54b037e06e42ae802101a6035414184528e0b152c2a984e8824b00a400340eb8aa615741c783df084e0224212858f048e094411683f906ea1e64092813d0b7210b42b58a7b14fe03ac4ec41258aa615741c783df084e0224212824704a208b40df81b90e0a1e9406c80d504be007c011856b14f629fc4c28a85145e08641e1868f1c6638ac1d6812503b91c161fc855d0aa60e3c1ef8425084e094412380890f3208b4216879b04be1c0c382479b889e10b41fc81bf0372034c00b856b130a2a141e188da8f330f7c2a581bf037215741c3837505121e6406980d90046114a3ccc22d0ad6039e53f8a9501ce27623cac01711711e4e2848494894707ec16484a28f1f14ac258478d8ef607b41b0803a873314341cc478b899a17da3bfc4d110051df603580dc8ef707ac15381ec8eb30acc07f475386e20dbc166474f86ba04dc0d341a9835206ac3a5c01f026d) (ReplayFast.packedGroup 6 0x3623dac88f07ea105402447b3888e01223d8c5671b0d1dd6209804c8d8b1dd405b430186021b1217dc2fb059916ae13185130b550ad62bd82b50ae9182630485748367099c0d94687804e1a1c09c46a3800a04da280cb85045e2ffa1f5c5010d2e0faa0a3c00d028d157600f855c8c5f0dcc317468d89a21a32056c547015904a60118128815f02bc35643eb80520faa1a3c10b068d081e00582068c670c4435145d9889e18ca07dc50301f50cd628283348a6b14d42ec47ad8842094405780da8f5709a401c40af809e004c1d380af11651ea62b08d7c83c30a2c15481e1051d1e9e1b0835b02611e9621b84311bf91426295852d0b6911fe23f85088f47326c1318c828f3f35dc1958d568f3b042461d479b83e21e661178882897712ec117823117211e3e2b48e028f1b15a46ed47898a06148c0244785801239323bcc411137218da373c06b0046093234fc55104ca1b9c34742ed893201c4092812711560c2c192811f0d121404176464b90c6016a1b5c065001e045c1b580a28373195c0dc82c688031a7c20080e10d8e192c411421b883e012410d876f899a100a33fc27d00d2089c07780d68c67008c1dd44c584c219fc36f448d81de1d6423e83a285b7139c16d448b841e0f64075404b879615d4266804a891310dc24882670d0219142d543bd87960ef2058c437000618dc20883c1016218ca243c487187a33dc2448d04890f121c61b848d19e5121e24584871861130626284c08edb102402447638002000c292852901b9049e21c81268ebb11bc23e80d4879b10ec1f943bd877a0f341dd4757877a1e3c1dd474f8a6603441c546678022199a3a4c4d509d60ccc095474780261d0601282b88e7f004c15c455f80ca157a225c01f1d0d10f6225843c818711cc06146d7897209620f2c1eb03a607a40f281d08c5f171c1b081668a1311e42cb4161918e105c12880a3089205842cb44d384120742267cdb9094715846de43478206041c61b432f85ae128a01bc2c9006d08162aa86d68037081400d42f38a520bcc276815900d6034428183f285e714a444e42a389a6133c2aa854d074a109a0c4c2a30c5d05e619782f281f714942368048817713442fb4083801a0d1c38b81790d42130c284852b0312012200dc8c300360f64006809900ae11e447d80bb010603ea39ec43107551aa60b78169066614421bbc719086e1aa41d540c381860dda39dc13f118e149420b80110c6e06241d384cb11520122344c44102a1170e16f83170581051e02c81470d1107960f285c28e6b0acc07b42a780da090c2c28229044e075427d82a70b8d1c9e68285611a011c9613280b6852f038420082968e0b12bc05b4701913a04e22aec0870aba03720d6c169035a05b237dc02707751be67538c088ddb000416d8413085a1ee2040c2c1010208a2371c2e11145191e15486468dc30bd401d46d580323bda346c555098e232c22d467786de0dec14640fb855203ea337c3630c3d19b62c988910b2d19762b28d488c9b3154310c56118a117ee00183a68097012c73287bd00020c0c37486ee8bd30c0c01d440387ae0e921abc403173a345411a8d1c82d7059c0b5806f09d106b61ab81ac89ab221c353447588ea0122077c47901dd0c1626a83050bed179660285fb1b31171e19783550075170e1ad802e8b3f17242da459b864a22ac04886368b23000400283f301220fd22afc413025d157623987588ab310dc13384248aa7134423780488a97170c6b8452f8a5e12b22a4c569184913c62b48dc08983131c30c443d887a01220d5c74f035512ee6338235170d127e45b8d6b1b0e123463244938216311a201c403046e08bc6964403974a08c45d043ed8a4a0efa1f5c49f114a14940244185830a3a8204fc1330272133c04f4365803e066409940a9803e02a2151c53506ca0a8c310433d80da01a43174315862a0cf21e8c4330df20f921e4c3d507450e7e0028003073e0f2437783cb079b14ac1d1846d064d0f262b4856b1a710e7e2b58005073e00143918894873f1c8c699438d803a002402e820f109e0e1e1e9801d00ad0e0e26184ac86fb158c6c143759ac215ac6d543678ac635221a4c3a7074a0fe4473432b9d020762017c02f098109b6017826c864f00bc25d4323805e1a32190c02f06910c7e017866e85e700bc17942f7805e1c02176c02f0e4d0b9e017878c818b00bc06242b9805e13c214ec02f07a109ae01785e484ab00bc32e424d805e0d9a0d8c02f03610926017832a82ef00bc0bb4223805e092210bc02f0499084e01782e683c700bc13541c9805e21320dfc02f080506f60178326837700bc2a441b9805e0c8a0c6c02f0b3d0546017855e829f00bc176412f805e0c8201bc02f006d0476017811c812300bc0484081805e0202024c02f009100ee017803a824f1024097800307e504660178119025e1c8c74d8005024d04be1e384090745049e33783f6824b10440028001064a3ad41d1411f88221c9208cc003073e0fca086c06b031903be04a88ac81d7004c0e888b30b1e15e2058c6450d2210dc13288b1043216fc2cd40af8cda1642056c0670342224a054c1990b160286099809f85ee052a04dc411064a000c1d14089801a1e5203bc42f0bd101d6723888480bb002c36a404d80d61932017c09b005e0174026402f80ba00bc1118a6280bb))))) (q (q (q (ReplayFast.packedGroup 6 0x1e362b5878c900f15ac403485f82161e220a4c1f70842052242ec56518711d1660d8561182d05261ea81488bcf10c42e482610bce1a3c36482190e8a0f8242dc5bf09112166147885186c21ce2427c10517c916162b285691c2d12462b285691b7d02160428584830b10cc1338185092121362b48cce9097041c0818bd2909315a45f448438ad215ac6e548419c8e057a41fc56919ed20f62b48d04907715846dc473d87821cf241cc103195d20d62b28834906f159468048358ad23822417c5650ad23082415c5650ad237fa414c5691829209e2b48dd89003042c400482587ae199a411c5611b0520862b38d6a8f73042467645838b062ff233fc7b9003e112433f804c8f071e0c600403d801a00f240fc0050779206e0818c649033158c60048178ad615946e748138ad6204a40ac5651c31204e2b48dd2901b15a46de480b96621e6c60c480983e21b9a403c5691b5d0c862aa854d00a60bb424d83210bdd03b62b5856918190246008841311de03b404883a2900b15a42b28dea9007104404c4801820632923ffc5651bc91fee2b585691b8d1fe62b48c1a8fef15a470747f58ad237a2004c01900111bf6034827d044d180e13383d08b1b099c29e437f801a001a174c2770eaa05f40b9858d06fd09d612f83d084070ba437e820300d209d416e81be897f176425f85710cb117b621683c10bd910f621e84748733180c1f240a7802210841238657014e0e641d347eb80460ef202cc3d900b11fa60808cd68fcf349c0828c448f131e243ac85690fc7041462a47e187f202623c4c7890eb31d6468d47db8f7a399402587e28fb310bc22b465d8ad219723d9c10518a11ebe2f587d90c311e262b48d448883185c220477f8b3e05f476585090cdd1db6131876c8ee708b4183838905811dbe6a085611a891db60ee842f0b8317043404759820a310a3a2c3f90e891d560b9835f02f914fe098853f026d1d1611680de8b0b17ac3bf818a871b09542c282430ae20e2202cc00d00b205143e04387804e0ef215bc177062e1eba05ec00b003a001c005820f0d420e3440d8387017a0ada213c50f084d17ce69f8105189917b630c859f0be617b239cc6b702dd1bae35b8ed288df14c430e42f78a560bdc22a431188de0c420d5c1ab0265189612186248dcf08bc262435586aa0a22309c42d0a7914e60378325061603440b5409b88e211ec04d44958022029a0a9ce5d1156054c2cb4337866e0b341c0825c887710ec3d9433f8b2e164c0a9c33f02a50d662ce85e504ce0d62159c5430a8a1252050c0a102710a9e00982a6811f007c29c4041856611e4047804101fd06de0db861306761ab2358cc19183e185c60e4689994e32b43028caa8c770cdc12c45f1801a23ea2f7c6ef093600043b74059803201621dac0650022001c1da8666846308c45e2822f1b0508c611a82311755131e15686b08953004439c446d801e1ce21e3c54f0aaa12541e383a507420004236874489370f2c3044321824e131c02485230a560c8400287228883098c2f8440f881e1db21f7c06f07de1066037829d07e50fbe20a840b0f120c821e6c5d10dd50f2607f875904420e043b9431f823e1044093831f11560fbc00183b10c6d0e7e03583cc86af126c05b417f8d4e019c22e80d5055205fa17bc4a90091095612186ac849b10641e441198332019c275816705820ce435540c580de13941fb40538fb6042c220824d018a009c12a86890c761bec08c8571046e0bdc03783570d421b9c3ed82b700a60e7c12b87e10bde1d542b18d1c8eab1d545c18b9f165607c426247558ac62fec5ac8d2901c207c43aa45ef80de17ba3f0c2e1120517be68a85651a590e7e085839f1a2d031606281090fb50316062844111de231c3ed84f9020a30c2062c7db088217bc06283f700de014c08487e08fcb34e42b08d348fc3042c66a44b1821230c2062c0c50f961f6a062c44100de139c27283f300a618ec062842b0772155425847c78ace30f22f7c4410bde01bc1f983f709ce13943ed8109071e1f1c2aa87e08f8f1f7427c45ef8f8e1f6c08485ee8fc318ec21547c782161f6a11bc1d109721f1a118c23704622ec23edc7db0c7614ee2b1853a823311042dc81190b691f7e30f82870b790d9e2b383668fb718ec3ed47dd882a102c02447db80a620cc3ed475f81c218143af47db80a6373a3ebcc970fab040c699470f96ae040c59f45f185aa1c3c42c85f08fa7040c65b47d1821622523e7c10519051f362b185610aca35ba249c10509251f2e0828347021230a23e4c4d3007511d637d8ecb095611d2126c0030002093231dc44102fa167c2e481198cde110428485270c7600141fb405388820f2c08c80530e451f1e75f8259056216e208cc441023107e60fc81fb00751f161e585d88ef301ac208877911560e9c45484948ab303842ac47c38bee0c1426381368f830e943c983a28bd30ab42f4468b862e00ea0d2c06b009a0434224850308ba03740d284ec899712843454311869a132c024426984d20c4401d47bf8a5603521f5c02907d51eee25585251d951ebe1888069007200ea0fac49d0b15044e2188456806700cc05b400980121ce206ec01f01b9043e08781130f5d077e17a81de812b02540fa41df86b6077c172451f8a3e064a3dcc071021a0134224829504fa059411380ef81de) (q (ReplayFast.packedGroup 6 0x237c35c83ff0caa1a4436588f7175623f45ff4355885e107c1aa86b90d0238a4211849d16b611942c543558d221b2c1f284d709d60c1c10e82631aa213746ad4309801a35ac42f800d03ea0c245fe8265085e03946b94309883e10bc18442d18e1635aa0fac19711e207d4166c781120107d600682d103ea0d5423c82cd0a162d741ac8d8b08461ae432284268a17041426dcc5b17ae31bc63684a111b107d61aa81f5020a136c59a81f5020a108c35c8655170e2f5c070872489b710dc5eb44d98942196a1aacd7317fa10dc13280e485a300341d4841f05a2022c216844706120d5416784d908462d740828b3489b31aec35f86f11d061bb46a88d5b02b6356223cc42d086e231c40c4355803e066442a858a8613352c6b9826301c90b46353800d00290aa600f81990efa023c154828906320d6c08c41f596ba2eac5ff83c301c210dc132863481e70b3c0fa408b803e1a9c0cc806f0efa023c04580f306aa059a07dc7b11ad50396072865b1ae103966b584a11ae100ce23c80fb011d00360068d850e3e003600688fb1ac10036473803311ee065c2998d51001a337c2858d8881c71afc36887f2801b1e145ff8265151a2a44006842f05e22eac3f88d8b016e038c0728d8904ca10bc34f83d111b21db418484d909b60b42299c78517fe09940068d89120210bc3f88d8b0172196c0c1849d0b45012634886cb02bd00ce473804911f614cc45f878900662402285c4a705aa142a019c8e716ba35446c58d8904c610bc3b6853d0cb60b3c37986f5093a1af42578e830b160eac397803317fd14ce299890199be20960808c648a6710bc6c485330f12362c394861707330c341cc4533804a2d74359841f175610bc5ff853304ca0384001882491fb01840af48fb91ce23de08288f598da1f6463748e78092239c6bc48f18eee35e2476cea5016d239e024877691c710dc132865a91c3099443fc0e1104b02dc3f8c6551cfa1ae436487f28eef0414631415b8942056a3acc06f00791c6e2b08d528ddb098c0ee45a78b4e363a299cd851b1614cc6c446018fe233822d3c5611b2514ce4708bfe8093065c475804911cd027e0828c6e8093222c04f806f0be20b34299882500221cec33388e907aa01246c4810919c914ce04f806f0be20b3444585330eee027c44581050a650b360da802505c2107c0f6877b0cee0a34166858186320b02299c06f0be231946c488e117fe05bc20fc021036a0b840cc887f0b150b6e45f8d1a813f027c0cbc8bf0eb105be0808cde813f235c04f8197104a199c1ea888b11ce23ac39d80490896238a024c617095201bc20f804909ce0b6c29986ed02de10b435c83070c8a1c6c34f86010b4e1604600409f813e23ae63481051b09027e46b888b013e239e63781051b15027e04f88e391c6316c4728c2a91c7238c472810519bd23962538440813f01bc04f8c5b18ca098c250865b085a0c9445b409f813e238e0828d50813f01bc01e88e104c6238c20888ab06160c9408284e5085a2ffc27a865b0332007c1eb849d013e0e82471c1050cc9238621b82650cb614f425084a70de62eac66f84af007a237605b80e116b9236621b82670cb5235e6c488d3820a31b22c6c4370b19232e21b83ae91930c7432b488b9ac2207e0828c5c8f77040c2f94335866a16622a8c88b011d13d6035843b0fba0fca20fc01100c2107c27a43cf89d606643dd855082ff0f3c0bf47ef8006207a332c7ef1b05109e29e8d8881bf172421380de8aa313a42838166887b10f406f415f82be10cc13286650aa1142628485948ca7194c05b43e389ba0f8a361c067011e0efc06a81a10d85230e01d827305c519be2b3856b1af916a62df85a88beb0e04144417189c60c340b8413b82760e9a2cac17d0cde167a237c5f508de0efa1c2c3850b2923062b3856b1ac5203e62a85671891181e40785670c0d109e213859489df10e41e784ee917302ec2bb48b798d61584633484b90962fba45ac56117ed22ce083810117a922c65f4856717b922be5f488ad8ac22f92453c6850d2613ca28bc5171816158460645178ac6145a41fc4f9107d229666085611991228e6628561199d228664c8561193913fe2b184fe912f17243ed483f99ee158467a473383a61ccc0ea44b7886612da413c1030f111f363e6856b107d1f36671856719b9160e07685828d1b1f3434688271ad91a362b3856b1b1918be18e806d053e18cc35b430f861e0b922f7c8971ae5164e2e480df0b26093c308417f803e05fa1e6c3cf079908c610a82308a1f15542f74471882204ea0a9c41102a5086e008821a88370dc4317426984e609a20dbc50f036d0156238805487db1514346436b8a460fb20b0c36b02c1086e20d821a8baf175c6a547878fb6126c3c383810bed225e2b48dde901f36bc2b08dac88f709941e841298eca203c38c408d8252113c2ec806904fa008c2dc80d7044e11ec021808d11591d763ae817e912305fc361478580ce0dfa375c56919391a8603386a10f0a034418a86ea911b098c217832a910f340443cc101196d21de0808d0290eb2cfc0808b4c90e70414658479d820a1e72438c109166505fe0cc817e8a1710bc131850a90df041464a486d820a04246174869820233ca433cb8b0f362cea432c569195509762e7825c8a5f130429748638206324a1bfc01706fd) (ReplayFast.packedGroup 6 0xa0c08285650eaa30e206bc11b01ae0e4c0204145820a0424620411b80ce008420f82e1028a3b2206bc01906820414084879d187e31043ec8c348083002425e804118ca0b840b74041801212f41708780803323a402080d7023600641cf856b10c634ba06bc11b0032035c4008d3c81af035c00c87ca8237006408d88e900821f2c1c9800882370064474804100d600840da80d705c20e440f687c3002a046c1508609027e231c179844704b50a8615082ec876315a42b585ef1bba34e46d7836b89c20c342be40d78032008446a808905c207b406b844701a2096a00cc8e900820dac1cf87f506d623a4020839f00320e76084860c803301ac47482e10332006420f436b91d20104004834106d60e4e41e831f8ad20c7a1b5c1090ad2041461e4355917215e2133c10904cd0d061708391083d0106035844905060104026432182121f32062c0c508560fca18fc1011975099e2b485651a15035e03583f707e6140c276852904cd010601080d7008207a2183c26709d90bb61a083dc84cf01ac2a38447112507762a1854d095a02820c1c5f903b9022e18f82db063e0bb46bc8d8b060e3544045832117fe099c2198d890c0614f426b81830de50c862ce808b00da0c741cf831f18ca0bb41e7816e85db0c7c07d83070b3a0e7c04582ed09320ec2183c31f0b3a0e7c0458c6505b60c1c0b7431f8b3a0c7c0cb42ed824e01c41e582ed06421e1c1e283b881171674045431f81160c7c0eb8355073a0ec41c9836b013d0ec618e887b07d623ca1cec35501160e7c0118ec9073a005418e86a105350e7618e86570d190d56045831f073a027c1aa836b89ba0daa1aac39f063e022c1ce81d706aa1dda1cec6470f010e4e3378d68863f0c7c3884355863a0dec092887b11e6092445d431f81160e7c3c0830780da0c7417086e312060aa6139808081170aa404580fa8303060429e408b85520b6c1548d611b1631941cf808b17fe09941838d790866040466f80270d6636245d587650de612bc04188dc860f0aa4632839f02020e4c66f408b855235846c58c65073e008c74380670f0a0c7c6a882630116040466f819906aa362405484ab073a0c1c26b84e90a0e1b942be43079aa235840118e870f0a13ac3a483070632153c711828905c607bc15583b10af10e76011855d01a608843de408b811605ba18fc04502dd0aa6154839d063e027c26e871106d704145eb860318d90c7e40f839d05520a2c18f809f0bae04141cf849f0686098c6368617081a30ac013846f11790c7e3bb839f07261e02092c125063e1bba154c85f103e027c3c082a909ba0f7c1cf839d0e22098c0828c6d0afa0c1c0cc8067004613ac0b3836b062910d6167830702310d562a6854506a91036252844085531e041cf839d0eee022e221808b05510e761cf839d10be0e7c3c0804580523b2420f82e103320114481439d8f020b84371889f073a0ff63a982c087d70a9414785a10ea63b721cfc0090ea235d21c9c02705f50c5628384e885f7049c37782fb0e45047e18f88ab07d6047a17dc34f063e1e1a171c55108b90b461c9888483c30ffc46f41bf8f5235ea08dc40d073d023e008811a801323ac00487b1011d00260478009037e042c3c4810503c2159c14d825f1b2613646ca41e1885e318a0dfc00903c210dc0858109037e334c6728ce70536128416841bf83c204240858437001206fc0f081050156136a0dfc50b0a66348c25081be85a3097c32d41e183c20a7e0828bd683c3002404781050212042c1c78c43012e1f320dfc65b04be03920c4c13f048e105c16381e1014903960da807105c606fc47f408f91d6023c6b580e51ad235cc3ec8d7081cb023c6b58767011e00240c48bfd086e35cc072825f05360b420c4c08f00120b4404bc0711c7a0c7443d819902ce0c5404b86c0811f023c21a89011af2362c00483a90d320a445ff81891aa236242c686030de6135c3948183895e0a7c0c184b6831335e42178d8b1b12185c17d806d0f121ca40ac815d127e12740c485a285f70b840128c6502061e2476e83fd05f51a660048647032d10d621a808f104910d60048071011e362c66f803d16ba10d46a88d890d322ffc048843704ce16345d586f30d3f03843824699811e002466f864705b510d666f8715004a0b8463281031a3621ec21a829a8cf3060c14f408f811e041447a8c62811f0424085808f001204143c08c4309b6191e18e8308811f002408585330f021284082808f18dd18d61bd88ba887f0a6c45d887a811f023c621843f0cb514ce6728d210a171c54170829b10f6009421ac02f1db9023e216808f086911e63d581b5118510d6038842d086e0c943c14427802210840fb8247058e191c488435589d21d22047c01f089601c401e808f06a90e66192830b02a6026c22d437b80e20dbc1bd828f08690d560388643078a1abc2a285290141023e247808f08120bba184c06d0896066427583150d6d0b3600d8b5c8467185c271839883eb129c32d403f80d638f2006c2330cf10026475800912021e04004c009001a03ea004c8f70eee207c0fa810b020a00fc621800918da31bc26d8c5b09420aa4131842d0cb505160cc8018807f0b841c8401980321d0c34c8145007e1efc2564045808a1d0a0fac8eb11160b340cb830903ea0d5447b8b5c86ab0d5421783c30846))) (q (q (ReplayFast.packedGroup 6 0x2e1c6338c6b09761d7a074c02f0ea1006e084801b005e057401280e882bb042c66940298052047e01783cf005e046a074c2e1060100be2b5802e81cb03a41a7843c816304145ee407f84ee0a6a017c02f1026053c017c01b005e01fc05880e50ff2047c1d48253063e20342b48d051bee142c0128431179212ac252822f04be08e208fc27705361e2413982e9020e20da058c07f005e047c058815d0ff1064e0808be282bb20343fb843704ca05740c98b791c2a37e4683891f004a1e243598bcb01c2141a0c9c15d0ad2099421b8e131a0a37dc48f8129004a1e2411786b317910576132815d020232f20aec43703ea096a058c07f0ff201fc08f802f01ca1fdc1d4880d0162026a08fc07f005e0ea40728193055230646098c1d085e307c0ae811f05362fcc12f81f482bb1ac460f8c13183210bc60e83a905221e240ac872b02ba24fc24e84a70a6a168c5f942a98752064c154811f0536097c41e85691c26383c70884db03e90aa61d481930f12041c2b48d05004a0b840f68e131c1e38446fb825f09c60f420c9c0710135047e036831d023d039641a807f803600bc0728193055201fc4178549105215a46138457085a04242cf859517ee09e429685a280ff00bc072819305520afc16b807f0a161e3c21881090ad22f4470f8d0f045e1374012853302ad01fe285856909c21944084810500fe044c668407f96e22f0c11780e100fe33fc1fc802509490b5e154841f1056044c22042bf85520b9c27842a987520afc129c091013600142a841e9821233c20c9c0e5005e07a40c9854907520a44278878f0862042c3c4856902120aa401282e10d6607b40f5877b16fa2f4433b8735045e0384129875a8553041461f419385520b5c2bf84a105ce15a4085810905f610c408984cb0d72195432281931c390bee70288e31c010b9e2b48db70226370a16bc82f094212442b287a5075e042435c810b0caa19142c2819384ca118405b80b90b5a19cc29083510dee064a0f4c0e5005e0ea415f84110136000c00283a3074e11c42b885d303d607a416e828c857f0414134c5650ad2330a072c0e504ee0a6c42f40e581ca15a408581090f1201b420f82c508f2343a072c02f01ca09a4154c569182a309c3ec8c2284d300bc25080e50ad21594085810502121e240368cc3058a0a6c26d847904be343432d8d1081cb0ea403880e50136099a08fc02505c207ac15481ec805f00bc08f826884eb01c413a42698ad2304208fc02f023e00a42c1411f805e03b408f8458805f09a43fa8269005e1fec00d839d004a0b840da827303d61f0c0f78569100a2db430c83c1057e1acc42f42bf9b662efc252822f01c20fe4194427584ee0db41158317057e08041d94273804a0b842024269805e09a40148812810b02143aa4269805e00a40a7c56910ad00a601483cb0ee21c8c0a787570dc616cc3ed414f877a0f2c3fe80530a9a1a5c2608898805f00bc3fa814f005e15a46f68df11bc613740848cfb004a0b840f682751bdd053e01787f5005e053c2b48df10ff637b46d9801b021233ec01282e1095207b43bd8def16da2efc33b828d01ee094c30b822f01c20d8c3b0414f805e01c422d40e580e21c5401282e101ca06d413481ea805f053c22c802f04e6375c6e88dc91baa36ac094847b0eca08bc26f86f30dea2ed42578e470c7223f2139c14f08b200bc1398109108617bc26e878d08f60f44676825f0dc509ce0828c9e805f15a4346802f097a1e22017c029063a01b4162829b04521eac139802f00760b5c76e414f823e204c08f83ed029e042401488070f9a1e3437182e1036a0d3c132867705ce0ec41f785a2829f1c54038814f05f60c821f6c11f0d190bee17081b50ab9047e27780290fde1c8c1e582fb023e1d5c1f686088abb240c134c2690101154620884a48a7f0fe4252c4a5095514ce12f84aa80931954024452580de166a285c011084219d41d344e18d7e1c1c2704507845e13621d9c3b30075138625083af0bda211a26dc4370862380226cc43704ca1b1438c44c98ad6326a25fcb770786374a25ec10b1ba512de4658cce860307b429f830102961514264870089571d540f6445b8ff6201404dc15306160c9404d85c908b512962e4866c893f30dc0838c4e85ef19c417b4149802201840fb842102920f5c39883a688b300a43b88723078e1162237c08b18d10d7e2db835f0b71110e217853c888315a42b28e1a885306640b3441f8ad22052206c56919760fae0818d44879f022c6c243c5801235d21dcc56b00110e4629280ac8033080c00c4283821230fa00cc28300323194022c5691975006600c84bf05060ee402283910f110116022887687730064141808b104e15a4022834182023412141c85f00320a0c0828109008a0bb62b48c3c85b7042461a42a18ad23342141c019097e046e045871e8033006408d87f51ae908ce0828c848237006408d88010f11046e00c811b008304140848c328033010417687890032040c644401980320104176878905b620e411984bd0506040c1504233868208cc0818cbc846708cc1c8c103197108ce21782328683040c65f42db80820b6a176c04110bd05be08585f281af32240808cee8083035c141842901ae01040b7841f097a0a0c41e8101054315943aa8cb684b7040465f416f81ae0104084841f097a) (ReplayFast.packedGroup 6 0x282066c01302e207d41a880cd020a075c084812305aa2fb45f582d708ad0b5600986a7028a30fc22b842d012903361a88171002607d41d48439197632e45f186a71d9232f42598c3705aa129c2e48095085a114406680cf0dfe1014769835f0bbe0af4468443986a205c400981f50752075c080843918322fcc1268051010a0a1c22a819d0a5604d221cc0130d4e3b24681809508a2033406784051da605cc18c861e812b019c2ca859f0a86068429386a90b25015e02c8057002e0252200c05901290d4600981be82e30d440b885f3021620e20b8c40102e210e408587b28873158408587e28803107c200856102162e9a200c10b17490d4620083390026024c20284d506a209cc210c8730ac20ece0828cb486a30ea40098421076604141a843b3802604141d94421802606fc3a244018802108421c83470be510e63e581718ede05c470984238ac238320b8c1710fa5108620f810902162e6a20fcbc90ac22f1220cc6ad098e1c4a200c3390026024c202831302da019c2008013037e106445a8bf4883304240c9433980261ccc19c828486270af418986ad10fa1c4a202c8a909d110062008c35020a33f2200c101021232ba049c2b301260e9a142c4fd0a220e9a125c24b0b9503fe01d80ff050a03621fbc2ab0b8d0fbe2b38c8c87db159c62a43e99936159c664405f80be38f21f1c00b041e1b5c02e4095841e017431383d901321c5c04a864a86c7002c3ca4123987632cc353836280af122c005820f00ba0f6425c812300ad0f4645384370e090ef62b08cb6876706fc45643b18ac2329a1d7c56118710e761b18cb3171a2f841b6c263114e10dc34f436383ea06fc5f34351996a2fa40df8caa866730f43538c5485af10b4143c17d032a0b5c1c0828680671124026810d00660b8a175c333185d0146175861900a2062a1a5c0271ded0ca60008003089e176429b8329015a18c219dc411025d0cce3538c468653066401185d9089e1d7214ec34f08320a7420a8474863701bc18d83f285df01bc17783f6863f33441f18cb48637102c17142ef89ce1652120c20f05d1089e07084d883db090402e41a380da09b40f6408783c600ec0d1808681bb090c02e408780d20374043847305dd07b611581ed044d0c160728bf28603039460d41c7814614ea0aec15d1c1d05862e48389038e058410b425181fa028a0b0c1970329030612880db0b920e22051c16108da231c06080a280eb01d445342fb84c2198a174c5eb0176062a0aec43702b903f605e8117118e028c104843901f903960e980e503a90b9e30a8d328447088c0e8416182c2231c051863f027d055e131842f02ad0b5e10b84d3050d0b4e2f382be85a3159c6f442cd885e229c35e8e4705a20eaa15fc8311b9d0aa60708261114e10cc382429f84c6176a14ccde904ef15846f242758c723a0c279414780b2051a0dfc0e31d0618e40df80e680632f046fa8b6f086e00c2139cdf70ac237ca132c2170f91096e13685bc80b715ec182805a820f340c0838d4284a715645e1423982fa14c40b94201912e20d20fac8a7085e1af472386a483e7229c72384dd1c41051e10783d9002e051a02cc20f00b107b611d831b007506fe36e86de823f075438980e5845a07bc26240b980461b0a019c555006500be6a880198032006a014c02917fe0a7c014c0291b0e20840148d87005e35d41e78561112e360a04dc5c90efd00a6014809b023502d607080348137026c0828897116d00d632983e4801b038413086490c7a3a0c31c8035016e02d416986df053207cc1a5800d0a3d026e017875080c7004403184210cae091c1d384950b3214341998610805f026c346802f0036002404d80850a9600242e480fb09c218e42eb80e501722302072cd5d0173098410c87731d1500be072809b0d1a01c4004802f04be047c216819703de152c00483a9003603ec25083af09c21aec31e8e830db207643cf8d4b02160fa405c8d1309ae19e20cbc4450b92062c2f584d10aa61f742b987b482bb108c07088ec823f190c2ca85270b3d039604d80fb0a96026c08f80e50ace35a2072c1130ace35ca04dc01b00120574004809b01d2199400480e902a9026e072809b0012065c6bf85e71ac9065e04d81970eee00242f381131acd047e08f8d7c832f00246bc85e71ac1026e004801b013605766ad8d511aae35640898d4f01d21c6a04dc09b001203a43328155820a22da0a9c10518d5026e04d80e5837e169c08f88230226364204dc8f111ae00242e4850b013631945d5810119be065c036829b007a097c5ae80e101c9047e6c381131b2903a620885c90cea17ec0a940e5886202dc212865503de1ae439e8578805f05f40b984450b76187a00dc01b005d01fe02980e501bd00be03f802f1ad600bc03f87b0813f080401d407f805e00a638681050b61006e017801b17fe00bc14f401b823e00bc014801b1aea362404f8d790862362c03f8d6101d2337c01282e103da097c48f87890d660b345d58d61080203846c180b71cfa1b2429f83e081d300bc412407f9af209cc03f8cdf0e52129c235409f803600a408f8275005e361c1298822803700bc4698029005e006c07487770137044c04f401b805e047c014801b00fe01bc2f8809b0122095c084860105c21cb40aa81b5007603dc189888b0582041419d8c6f166a)) (q (ReplayFast.packedGroup 6 0x98c3094059872e20442414035809601240188105193a04240858c31189202f464f8027194213745c4856119322ce41a7805d17ba0984070847b00b200d202ecc9f024602a4194849d19361e8c0c184350af9012e02480310096017403e80310092012c437805d80ba041403f809b8ace32aa03fc00f0ace158c66182cd0182332202ec1051926328400788a1018207cc64d404b809200c4025805d00fb145403ac10500910176018804910de012e02581050ace32ac5ca8cd1063e137436486cd1c661b6402e8481072a0eb202ec4830942333a025c10519263274650856109ba32640848c310096002c02e822d0216055c6248c9b0d4e179c5ee404b994213746498b891672012c5ee801f0216312464f80950fb2326a02cc0c91935012e1308431016901260188049009601642ad80310092012c02c805f8ace0fac30a834080b3325c0808cf302060b9a025c049006201646fb8cbb1c2602f41f58dd317920ffc29d804b000238440808d0500be383c1318181085a10cc1dd817f1835017e0008dd317920ffc19487fd0136306c03f842d04c20e6a025c0bd16ee075c02a812318360c04154804b1c1d016601880590ace372202cc56700622ed464b8049017a2da43ea8dd703ae15846e7805900be30243cb80e100ea374421980b71baa12bc379876480eb00c45da8049017a2da460480e103ae1e5c0008c970faa01443fe808501be08b40e686df05821a4c18c864f027a043c03e405f8002000c6e78c9703ae0ca46e882631baa0404679834f033202a424e83cd03060f2416780d302321a1c18c85f480b302f45b481d700aa048c60482a901ca3744025c5c905d219841c440498062012c02f804900b10186164820a809301246f48dd3001e0b342b18e0f01823822024c5671b8a01241078117057d012600780551066373c08b80db03de0824165803b0faa018418c807518120b4c0738dd100921a0203ac061033e3b4c0b3817b020213a467985450a4602a2025c0310096017e28c8dc8809700c4025851d1bad012e018804b00b3156c64b404b8062012c005805500b2374c6f48bc907fe01d470782410a7501662b385611b9e040467987d50016015402e822d0d4e30246ea824102523742025c03100be00c402c80010096159c2b08dcf020233cc06680a10fa903360188bb51b8a075c60486f90f2e03842f384251ba20a4414581ef09b21da411682210712073a050cdc51baa02546e88263085e1db4079865a812b0144050836508a21304256405980b2017e6e98de9179212fc1ff83eb03c2233446d8e0f183610b42b180951c1101662b387d5009637145da810119e61a9c60482a905a6374202ac2c9041a074a025c56716d100c601880550096004c1c3886c806301540258031046501560258dbd00aa1eb441d4055809600c40b78db08097012c009838700aa017c018811c80ab012c02c804b00be00c40098387020a32b46558b3b09ba01545c587ad0761015600981d70216312c3538bdf04c203841548297006a32a416b8ca68097017c025810505b5012e06681ad00be05143d6801309ba04243f583cb00f21fb40828c3d18722f4c3e082b3036e1814130889b0096101402a88c4835b03340b7c01302de1fac1e580790fda1f0415985a511361864231416f802601e43f683c7108904760828ca2819b00c4020805f80be004c08e87ad0062033208ec05f0f5a09cc02f87ad0062004c14c87eb079601e43f687c105660fe410d889b03de10b41f086c90e4e38ac0ec81db04c2307202fc0310026017c6f0811d070e33f208ec101195d017e02b816f0062004c02f83871949017e018805f02de06b40098387023a303c353811f820634f208ecbbd0026047c15482c9023a379a0d6c013070e2daa0b7c03100be015c009887502de32945c781ad0fd62f8a0d6c0130552225c65c416f802606b4202816e835b0acc080807919f105be0808cf902de040c66b416f8026048c18282cb050a1fbc0d6412380463b2202fc03100be004c066c3870531017e091816e8063017c01887ad1916041402f80310f5a133a02fc0cd00621eb402f8420837f33442b08cc680bf1eb400981bf020a07d402f88ae83eb042461c8561187905c6599805f165d033601887ad04e61eb4066816f877a32ea066c3510f5a0334091c1010e4d03362258744818f15845b940318062031c6da8105190d031e02b8031018e124c64481031a55031e0188013029a031c0668c9102120bac5ed8113191d033608280c78062004c0eb8b6719122ec426780c71b7610bc0808cef0d4e301c1ac887e818f004c1268c890752075c0808cef0d4e301c143834905661152018c1710916031c018816f0062031c0b88013019a2cf40848c350d4e2f841ce811f059204762e482e9153e0e22066c1050063031c65787bb018e32bc0b883a90026075c0668df504c6040467e86a7049a304c145829101f200c2066ccaf0752004c0eb810119fa1a9c1268c13050e021408f8455040a0674295811c818f05c400981f5019a031c08281bf0216042462c8c5317aa30a400f8c5708ae032621680a0818f03340b8801303ea06fc0648cb917c6313c2e48051068e38f400f80c68193004c0fa81bf0202040c6a18bf919ae38f400f85c900a2031e05080c9018e0d7c09840a18b3e165413c852d0a8a) (ReplayFast.packedGroup 6 0x1417f85cd08aa096c19e800d0f8604e434d857a801b0d1c3b74003805600340018031006a04146468567190500d609280348063000c64581050057000c6de800d006236c40248db9024a00aa024c003094500c60018dbd001a0ea426780350057159c6d5400380ba003401580030abe003c726803104a213fa018c00f1c9a03f4450402b801a00c4001855f020a028c27f80a31141000e00180bd000600c4006802b00ba01241b1800b07d2229c35e806f0ace32ac25b8be88093000c0058627041e0154174805f07c500ae02b800380620034001805d0056042408580490ace315461e8563053a330a024cc4918620a74450402b801a00c4001805d024a004c084810b005630f41a58c548057004c1d7834b0c41000e015801300ba012402e802b002600040018031001a014402c809b1925016603280590216159c6678cc918aa158c25082631986238c32d8be9085a0c6a02cc1d7193e1e8c64d836b0942312447181830cb62f74167842d033204643be80d505c60c6407a828880a300c402e802b001a004c0008065009601642b3856300a2330a02cc0511141012e019810d009a069428182f3060d00fe1b387e4805700ac01f805d009333442b38ca0807f003401580310092051401f810517322d246668cad06da2fb2024c00d005600c40748105037d00ae024802b0062074c0ea81ef045a012c082888307d1012e0158049001a01740728059009622c202cc1d503a60ab40eb8259098e0dbc160830f007e145a025c1d5049e112402a819504c90126015800d0062075c3568713055a0394024841904b20b041b78379020a0b9401f88ae809318dc2088571027500ae02482c90596003401881d70096016402e8065007e0fa413a86bf021601bc2b3826500563152037cc93193e232c5ee406582121f1c618402b863200aa02cc04b00ba13fc450404b801a00d4018805d0096042c326404b801a00c4024805900ba075c14582cb0c1e012c159861d115e098445288a70d7a228c30b88cb0d12233a02cc049001a00c40eb806b1c7a1f2c035804b025e1e4c33485a50569012600682c9059600c40eb805d057a012402c824b007600ac085880e80b30124006805d057a0b24165803103ae019402f863b007601640e84065821a013422486ab0a0610ac2a3847709da05ac13c85b48093003402e82bd05920b2c01881d701d2012402f863b0076013c02cc02b03de016474b830d0c9901660858bd480930b2c14282c900d6012402c402b80de3bdc39c819f033600aa02fc5cf04120bfa024c0070e7205b40248279039200ac06585bc80bb04140184059821a013422486cf081208dc294820901fd00c6018800d00b2156c02f81c680b300c42ad800d00ba00c403285670ac6382414e805880bb0034018805d0ab6019400586d500b10176018805d00eb156c032c56707d50176018851d00620b4400680310ab614ec02e8001071e15bc02c856716ee12fc708806500a2306c17d815c80cb0c6c019842d1c1e0eac13185dc80bb00c4006853b00de016401f807f0a8101662b38340806300340188059017a003c02e8c970faa325c1a5886880bb01940078e6f024e0ed420986671d76146c1f8405980620034051855f057d00c6018805900ae325a02cc0590062015c3ea4059801a01bc02c8cbb192e0cec1de4059801a00c400586d500ae21a2018c00d0062016465d8c97024a0ef202cc05d00b204943ea405980b21f5202ec05d024a0a74434405d857e01660298013024e01e43f6849b0b4a1e4a018c00d006232ec64b83bd006b0cec037805c806300c46eb80350206351a01ace13001a01bc19d8422806300c46e2811f1bd20034037833b04ed00c60068035006201d43ea83eb090a004c19c83a7080601540db814b020604540888d410c0a1e82018c035001a075c037803100fa0cec5da8dd50202121c02c8c090f2e038403f800100a2374421b83570b1901fe02a80e50596099418c819b0e7101f60068035090a075c15f804b80de004c19c83a708063bdc20784e702d206840ce802a806b003401a804b00eb1f5402ec01301d210441268779074e0acc19681408097040c3b74035801a075c0378031006a0cec1a18bb51baa0404679804b00020164604879701c201446e8828b09b21dac116847f01f101460288085026e14bc0984059863600cc2168dd104c6196c29e849d0dea162c74184648097003419d8bb50686075c02a803f18121e5c07280e105960584132828b06e603dc3b54035801a01bc0188035020200340eb841f0096374c7048d05067208d401f80491836089c707404b801a040420f81d70ac21c9c6e7803f0672305c13080e100920f447034049807e01bc189812f02da059c1f384e7033608dc10487de806b004c15f403196d22ddc19d80c6801b00d4018800d020a0fba01ac00d0ada00c60068031190604146d5400d809200341d9856700690036006800f0096012401a8e4d020a159c6688be909ba09842b18cc3022e07bc0ec80c10d0a21046644035801a012c0248031020a042c624861509610036006807d001a00c403a8c94801b012c0248035020a159c5ca8cd1144a28841ff831f09ba1b2436386cd0da2144c35a86d90212042c61e8c55004e333c2b18cc3017a0d3c5a28059072a00345f4833301520ca41e68cc905c6)))) (q (q (q (ReplayFast.packedGroup 6 0x1f5a020c093000600cc01480410122201439d8411013203a404a810510ce32a204acde7177a1e6c5b54091800600a404d80910e76104404c8095020a0284116822f0386165c42d8b9281431b7c262868f03e238cc5a188cb168d025604a822d045e070c2cb885b178d025636f84c50d1e07c42898b7516f216345bd4091800600a404d85650142024404a40a18dbe131434781f11c6602846608cb711963312050c101020604145b98d410eb2340204dc0e90aca15a441a81051985025625d81050461010604a80030052159404d8411013201040508105165e1e6c5f340a18006202c01440418e76010204dc84f182d0256001802901d220ba049c033012602544378dc8812b000c032c029012a01946e2885300cb026c0328dd6813710c44098457020a213204ac0b11811024e0198093000600a443281050fe9024e01980030052024c04a8565013602840a2810b020a316466382f10291026e04d81050541026e1308dfb179a10c411788090e061f845bd4095983e04145f64093800600a4049809501360282051c113199d028600180290ad220d465d8163020605243c44095812a026e0828569199e044c65a40958ad220d47088df71792179c11781290fed024e00180291092000c0148569020a306a042cc1b020a2fa2020cb85020a2e02019c03300f2010203fc0030f1101e60a7881280cb0414650404b80061c346b54041800600cc6b580030e1900ce03280330096010439d844b04cd010640e844b0156010403c81f10aca041414184a1021230d461c888d0a1630ea03cc011020a04240b8404d82122d3a025c81d0896012c3ba873b0ffe1cec2b28d011c1a382c472886a809701840258b3f197a30dc0f883690aca0f040fb8cb6809721d40f88565009621ac131872f0d0a1a0472386910c8a0134217821d02020f942d685ff1a11013667e8df911ca37ea025c1010a163402019c07f011200cc026807900c204140258b3b0f3632a203cc10517150136044806b009a041403c808504c61e640f88565168e2d245a084a10da6196a042c569199101e6035844900960c9403c404d811201ac0828b29172e07c4250856517221044192804d085a2e4c131832a80670224042803301260e4c02587f681271e640f8870e80670224042839300661fdc2b48799010f07c45bb408580d62f2c5e68b2d03e215945e28411064a01342168bc704c61704397407f810a01fc0018085010e217c037810905d9021e0828085810a1e14206408587261034037c01f033201ba03fc78500fb000c42f406f83ba1d241c884e88097007c025406580de01f43c2806480fb000c03e801f073e01fc45f808480fb007c001839f0cca01f4042c0950f1101fe001815480fb000c40d40798212217203accb90f322e3a037c06f0212000c390406f8006240201fc7cb007d01960018789000622fa030c0411101017e001868c80bb01a471e40598b421b8202ac53b057d01460078222809308240e882b106a900fe24f83470fd100de018829b04760d841c5803b006e0b6476e400d8a8614a4095802a8007000c0068243007e01c438488f90c6601240e7820d0379012616483f7071100fe001800d01ba090c018803f00ea042c08283ec807f003401f80510216003401f80510006090c01881b904262254009825509f60e3402487c1074a151426181ab0f9501460018243006201443eb8003048600c40ac81b90426004c0578255009e05bc27d838d07f210741658389009207bc3e083a506a609942df85c90a8a130c18b861d0356069c08381750d6206cc2448de080a3090c2f98bf91a6602bc12a83f9071216fc0d985c91a8500fe001800d0486189415b82c9041a073a018c31d0aad0036006853b020a13fa006c00d000607b40068003006200d415f810b007d00d62008061028d00c6103831d00da18bc319829b04520d8401b820b0075003600680510062004c3e8403180a200d400687d1000601c431981d7031a08ec02a803b062e23cc13687cb0062170a028c00304d600d403886330c5e21ec14d823b06c200ec01b8edd05ea0b6417c87130e9e123c06284770aed00d60068035020a228201ac00304d6004c0018093080a014402786ad09f60b2c0248285005605bc104803b006a0c5c11240518026024c2028003047e08ec142802b00aa00ec02885c30f950146001823b047e004c02a803b02de024c202828500560124028803586c20d6c01a81350f95014600980550092000c11f816f01261014142802b0f9608ec11f803b062e004c16f80350d4608aa024c2fd02960a8c1d340358d360e0c1d2400d801a0afc00180710c66075c009818d0476015401d83170b4223cc13680310581003615f8003001a09ac0b7829880570c74036816c801b000c1358013006a00ac02a83a90006024c229800d0e261ab4104848d047e00ec2e1831703de0b040ef835d0536036413987270ede041c0c28192806b15541ea87c0801b0b2c00980930056015400181d7001a00c402781bb04123b6c01d8087062e0b7c112889d0f4e162409c4031802600c2006c003002600d40dd8edb001900d6001802b0026075c018c23b0cc20bfc3c88629074500ae0098055000609ac049802b0e261ab4104823f0076068c2e1800c8057000c1d481d705960aec15e81a304da0a54112822b0cc2) (ReplayFast.packedGroup 6 0x48a00ec00703ae0dec020808b007208f4092805300f2000c00e8015025a009c01f401d800e075c03c801d02a206441e9805b8422016a045c041047a001c00181d7043e0a3c2d083fc80a7001c0eb837b008201e4038887b063a02dc14d40418082001c001805300de19740454053800e000c0eb80530d1901060208007000620141cf408f85260e7a037c10300190106020805f80be001a031c0070006017400f813102860052020c041001a001c001800900e6018c081865c80c7001c00181d710f60c7421f833706de0de41bd8edd06120482020c00700060024031856900822f3a031c0bf000d0116082800c808301c4333841311de39bc0478591088e0c42006c007000603fc003800308de00342b586ea801b00340038045075201c4001846f0ad201040848411187a049c049809702163152022c007008a000c07f4045800e000c23785691956001c001800d08de15ac2b4812519390036003800308de15a40068cb48083001c001804508dd0036003800308de0114003800308de003415084dd0ad60f7c2b4856500821f6408486031956018c5f28c99187201a41bf844b00dd018e003800308de15a4006856b054201043ec810909ba180c65583df193a30f40428063010601be011885e8083001c001884d08dd0036003800308de13240038003001a32a41ef80830796042461d8027068a1bec085808f0f12008c1e382f6801b332c003800308de33341ef83a902262f9c034856b19360dfc08581090f1201bc61d40078082001c01f826b0019001e003802500820b8434e81b0801b001c101804100da18cc00640418162001a01bc03703fe0d54314804110c100de07b860b0c520fea003c0db000e036400380db006e349c06e8d9b054e03c201bc14d01e6001e003810b0fcd001e06d803701ca039c00382a7020a03e2003c073000e0ea406680290f0a09f437e80bd0e39039608280fd01b500de08280e7006e09ac62d403781b6039c2b38c73021e0a9c0318ba8800f001c07d80e7006e00a2011c31d004613ac08e844d0629001e08c80fb000e31e407d801301c9001e08281190026040c693810100da33ac0138006824f102c2e8833f111d048e0c78071066a08a207bc1fb01ed014e092805300620a6c24c82490c6901260ff804881df03bc24740a780d2029a065c01f0195047e3ce886a823b019c21440d580060352055c0ab0051046e6d481051901046606e80ba806f0234057400d8c5e003401b411582162d4a088c42d00e9043e2b08bae821b35d40018d9c820f041c1e240d181a20bcc32140bf80060432053c0bf014d04362b28008820f0264014408b8116347a07fc269116d02e62b480db0066201a056c6750cd218642f583030f15008e01180b9015a0eec1df847d112103ee07d8d9c81fb159c63940fb820a31d207cc56118f503de305857681eb10bc47040f38186349a078c5611b4103be07787088197032c0b288f281cf15a406d40e5870e037e084809481bb159c06dcc7d020a369206cc569005d03566cf810518ed03360048d4c818f15ac01740bb9b360414639404980920d541558622808315542fb83fa8037021400d832f01761eb400981ff0e7e1d042c387130972001410b828505ba1cdc20d80408177159c60480bb003607fc063810917e2009447f81b50f6e19dc19183548177006c0ff801b031617ac30580ba8137049c02983cb0c6e026a064cbd9020a3012063c1ff0c36090c0d784b502f2073a062c1d303aa093c0fc403980e223cc01c868a8187042c060c10318f102f603380bd055e1b6a05ec45d0c5a1b6a05bc23d10b102d605a82b7048a078c47940b58e1205dc47c40b18406006a057c08b1aa902a638b83d90c3213343d740a58472061a050c56b0051026e3ed849b0baa0e042fb86e90a1d01be225806e813309f414a867f089204340d28017092d025667581051859024e1fa845f07e5021e1db83f480f72d8c2b08b6480f30b1c2f08417027e231c28280a5031203c4061407582fa09742dc4033812615ac049803300ea01e40a78011021204142b283cb070e07dc61c407980ea024c019807b010601e203dc07b010e15a404a888903e21b9c6064095820a2e22043c00300f602540f8809901361e6408580871a6d026e001810b010e2e8a04cc10b00fe0ca409140958006042c5aa8087802a048a03dc07b03e202542b480870f320414664407b8ad201ea04ac56900f607c43e280950dce225c41740958ad2021e0828b9480f704145a240758066024c03a881301261594019801107960e1c0fb888680eb01d4041881280eb025403a8dd116d21e6c5da40758aca085400181d701320a2c14f8075024e03e40928bc516e6095c03d8c1680eb15a4043829f000601d40ec86850d0212bc7238691020608643c4822f0a022f1c5e087ef02bd02660118569013207bc0f881c30f7a2dd473187230b7e1a3c21685aa8133383c3cc8bc8812b02542b48565102600441e5838703ee21e46824095812a15a40418dd2812b02542b48b7703e22f243738c1a812b1f144094093812a024c001811a8127000c01480330a6e113c04985c50b921422049c033012a000c049870c812b000c1e7800301f600cc049c0030f8a00a2020c8b3109500ce019856b0066000c2b381531b0d00ce0198041000601e401440918fa2)) (q (ReplayFast.packedGroup 6 0xd02006c569000e000c00680ff01522d12005c01f0012002c0038003005200ac2b48041002200e40518cba802310c42b4800703e2000c08187890536097c05984251d06038408280e300222f22005c02b0016001c00180290ad2159400b801d01d2330a00ec0e9020a20d200bc007000600a42b48cb5002b04146fb400b800e000c01481f1005a00542b4882b008238042138252801300ac00f800b0096001c00b8003003a0c74018829b052a08b412f8009001a02cc2b481f10cfa1a04341867b0c8a1bc40e282c31dba0b3c02781050fee38442218e12809f38147008df702b6380a00ec0070006209c0038003001a03fc053801c809700ac0278051003e01cc00380230006012c4098569108617bc02f878d0fb2377202fc00700060072025c01f000e008c0254057808a007a027c04f00a3005c00f404f8016007c003802b0046000c0278d6b176a372440b8023003e001c6eb80031ad6232412382c71a661bf412f8dd101663a8c03b404f8056014400f802300ae017c464810b009d017e5dd8bb317721f645db4057803e0a5413e83170149014602f801e809f007c03f80068047007c0118007000615ac014800b000e000c014808d008a0f3a011c01f0ad60184027802b000e000c014805700a200b41c785670d1a2324084802319c50186003807d00a1015e003804f0056000c24c80a080a315ac00380030f61013e2b5804f000e000c014800904fa01445d582c706f9014600380030052002437e8295066209f402783a9020e35e41e1807307fe044446d404f8ad6001c0018009011200a200fc01f0ace01440018057009e036c3a081e880af015c028c0511115015e000801f071e015c0ff87b7105a0cbc1aa83230596073c127860680af000c335804f80a235840018d99009a035a00fc051003e35846d58003002636643a080d6803f014402b801f1b2e000c6ae401f80ae014400f80ab000619aa00fc051103e000c00980c9003e3b24249401f8006007c0848ce8801f00640ff801309721c4c027832f001e012412c405780ae006402687b880af0064009874110d90146406810500c500ae028802b003203ea028c00300ae31d40018057020a3672021c00301b5003e00781ff09721eb41978043011e014202ec2dd0b01015e030804d804a01d2015c033005608cc6d8402b8056001c001804d00520e7c14a831d10bd013643281050057001c0eb87f50219002e005802b03fa002c015881d00ba001c02b805d01ca01a2015c00b00d201e400c805d000e036c2b380b90055002e02e800b0032027a005c06900ba002c06e8b5f009a007c0848b4a809b02740338114801701a400580210382013415c81050c81013602681ff0cb204145a1404d809a008403d806b00eb0b843db406b8fb204245a8406980ba025c034806b01ba366a035c1fd003101a63c2881d000e015c00c80c10f110176001803300d601a45b38d610ad636ac3c2882700b901a60358075000601a45ae856916ed01a6034837f000602664098d6a80eb000c2b58b5d078a207400ec6fd052a09f41988075003a114434a407b820a2cf2035c06b020a042c03d807e81130a5418e807c80f70c7414a800c80d701ec019806b020a2cda03cc78510bd01ae01981d7021601e43c287ce809b016c170804c801701ac044800b0132006406e409981ba07f402d810505c221c2005c00b012f2d8400c805b05c221d2005c7950016031a044c06b000600cc04480170cbd0226019800300d60e3c044837500d60224001856b020d0226001807b01320ee203dc033000604142d7406b80d601ec019808906fe005c59b810516cd022603d80330112005c6d54089802e00cc3e7407b80f602243ca800b003202ea03dc07b11122da203dc09700f6027e0738b5a80f7025c035833b00f5025e00c801311d1005e04c80168127065c177408f85ba021600c87370502027a03cc07f1a49018e2b48c8c80bb124c644405b80421eda029c21703f20742023c26f04fe00ea021c0370b0d010604280288073000c668856918dd00ae6a580331ab900760b9825d0b6d005e0038003002a023c0144015810e010400e80b506f2001c0eb807900e200541fa85110056022a00ac01d002e0a6c00a86af0ec614a423380ee802b001c00b829b0bfa021c020801d016a0de41b8829303ae01e40018447095a011c02e8015028600e43a540178082001c0eb8079003a0a4c0438017016a000c0298043091e033c2f1812d00b60052029c0870082007405a837906e2001c0eb8079063a0344023803900c5011e00380030642204a021c8f90b1e0de41b885790bd215d200bc0b506f201c4003800300a623cc00b8015025a049c06580cf07ba1ce42a286ae802f005c27b84e707b613d200bc467008e010c00b88f300e2034404985430d3604cc01f4053816a0de41b88071063a014c2fe83dd002e119c02180470126150c20a869b0246087c0698469007206a2049c5fd09da10ec20340878082007405a8379000e00340eb807900e222ac18584110d5615a404383a107ae13d42728103020a3512043c07111560d34196831d0a720a6a042c5690109014e2a7840b010d0076029801d00e201041cc808b8ad215ac409810b1a7100e616c803900760c8c152808a803b001c0eb837b0082007438488f9062e0a3c155808b870a) (ReplayFast.packedGroup 4 0x20fa00fc10900a9007619781ff096a073c16e82cb0039005600680150021005e19780c50596014a00ac091002a005c02e8015002e0cbc10b8270802f0cbc00081cb0596005c00ec0490075005e16e81ea802b005402e80c4802b18ac19782cb00a60b7418c81ff000b07940f3800510a10046008800d000602ea008c00d0ace010a006c00b005e0064388400b8066001a004c215000f004400f800700060024006808d0052002c011814e8023007c00380030012003404680290016204a006c00b0046007c003800300ae0262005c01f0016011400f80090016003414d83c707961f6c2d987231d36000419385450f81003603e80068017007c0048007000600343c48011011a002a008c00700060f3c041829b04be15a47098b771c1e384405986170d021f6c32285a8801b007c003800900de0234001800b840200a2004c00d003e001c011800b00060024032400d8016007c0038003001200a4015802301da204c2b4868d108617bc0388ddd094223640458ddb063a21ec162829b012608f413d80590101002e00f8009001600340038003005215a40088015003a021a008c007000632d407f880316890036005801f000e000c0048029005600443c48103001900460038003008200a42b4806d001a00445bb8b7d02262dfa008c03d020a))) (q (q (ReplayFast.packedGroup 3 0x36c00983a90692158401a8da116c21eb40568bad01ea368a007c7790a49001600780050021003e004800e8023001c0088019002607fc02d84b50e9a008425c80eb003608b4015808507820ddc08f40118012006400982dd002e003a002c747003100060068011002a000416e82e1065e158c2b3801d042e382408484f88003007c006801103fe00143db84b5000212e41978085006d00160028021801207ec1c083710c161cdc0c5828c800b07fc08b81eb000200940e984b9057a014c002803e803f0044006801f065e008441682cb008d007e197802103fe20b40e7865904fe085c01b4015801a004400a801f009a) (ReplayFast.packedGroup 2 0xfe404a87db023600240018005019203540848da71b4217246d185e508660602006c001000e1fbc015400780020034001800501861f9c0098003000a036c003810501be31fc35380c90236044c06a800f01f1001e001800518f204046758003000a004c35380c901b6001c06a800f01e1001e0038003000a)) (q (ReplayFast.packedGroup 1 0xac0018029000200143e280ae8007001c01580010026026c00080070056004c3f680030002001406d8007005600342b0809d004e000c00280131c8a) (ReplayFast.packedGroup 0 0xb0006039c000400380320704000c00b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26628 : (runProg 6 (evenMask 217) (s26628,get4 s26628 0) p26628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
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
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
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
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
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
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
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
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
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
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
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
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h74 h89 h116 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u52 := (R u116 Z2628 116)
  have u122 := (R u121 (R u113 (R u89 Z2928 89) 113) 121)
  have u123 := (R u121 (R u113 (R u89 Z2934 89) 113) 121)
  have u125 := (R u121 (R u113 (R u89 Z2937 89) 113) 121)
  have u105 := (R u121 (R u113 (R u89 Z2939 89) 113) 121)
  have good : Claims4 f s26628 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5160,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1022 116),(R Z6172 u74 74),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1934,Z7090,Z1934,Z1934⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7812 u122 122),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z276,Z5459,Z276,Z276⟩,⟨Z1192,Z6356,Z1192,Z1192⟩,⟨(R u9 Z2087 9),(R (R Z7226 u74 74) u125 125),(R u9 Z2087 9),(R u9 Z2087 9)⟩,Z3501⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z5731,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u96 Z1456 96),(R Z6636 u105 105),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2375 112),(R Z7378 u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3831⟩,⟨⟨(R Z723 u74 74),(R Z5964 u74 74),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1652 96),(R Z6884 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u50 Z2745 50),(R Z7545 u125 125),(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z4860⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5225,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1071,(R (R Z6221 u74 74) u122 122),Z1071,Z1071⟩,⟨Z1969,(R Z7164 u122 122),Z1969,Z1969⟩,(R Z3261 u125 125)⟩,⟨⟨Z295,Z5537,Z295,Z295⟩,⟨(R u32 Z1219 32),Z6402,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2203,(R (R Z7256 u74 74) u125 125),Z2203,Z2203⟩,Z3566⟩,⟨⟨Z519,Z5788,Z519,Z519⟩,⟨(R u32 Z1522 32),(R (R Z6704 u122 122) u123 123),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2411 48),(R Z7409 u123 123),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3874⟩,⟨⟨Z765,Z6030,Z765,Z765⟩,⟨(R (R Z1759 u97 97) u114 114),Z6934,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2796,(R Z7613 u105 105),Z2796,Z2796⟩,Z4919⟩⟩,⟨⟨⟨Z179,Z5265,Z179,Z179⟩,⟨Z1127,Z6280,Z1127,Z1127⟩,⟨Z2015,(R (R Z7187 u74 74) u125 125),Z2015,Z2015⟩,Z3337⟩,⟨⟨Z333,Z5576,Z333,Z333⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6456,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2261 48),(R Z7283 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3654⟩,⟨⟨Z591,Z5833,Z591,Z591⟩,⟨(R u32 Z1573 32),(R Z6759 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2471 48),(R Z7469 u105 105),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z4762⟩,⟨⟨Z883,(R Z6074 u105 105),Z883,Z883⟩,⟨Z1818,(R Z7009 u105 105),Z1818,Z1818⟩,⟨(R Z2862 u52 52),(R (R Z7685 u122 122) u123 123),(R Z2862 u52 52),(R Z2862 u52 52)⟩,Z5057⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5306,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1160,Z6320,Z1160,Z1160⟩,⟨(R u48 Z2039 48),(R Z7206 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3397⟩,⟨⟨Z354,Z5679,Z354,Z354⟩,⟨(R u89 Z1400 89),(R Z6564 u123 123),(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2314,Z7315,Z2314,Z2314⟩,Z3759⟩,⟨⟨Z658,Z5866,Z658,Z658⟩,⟨(R u96 Z1606 96),(R Z6811 u105 105),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7505 u105 105),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z4812⟩,⟨⟨Z968,Z6124,Z968,Z968⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7045 u74 74),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2962,(R Z7769 u105 105),Z2962,Z2962⟩,Z5097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5183,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1028 116),(R Z6182 u74 74),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1951,(R Z7130 u105 105),Z1951,Z1951⟩,⟨Z3181,(R (R Z7824 u105 105) u122 122),Z3181,Z3181⟩⟩,⟨⟨Z283,Z5480,Z283,Z283⟩,⟨Z1196,Z6370,Z1196,Z1196⟩,⟨Z2145,(R (R Z7231 u74 74) u105 105),Z2145,Z2145⟩,Z3510⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z5742,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨Z1475,(R (R Z6648 u105 105) u123 123),Z1475,Z1475⟩,⟨(R u112 Z2385 112),(R (R Z7382 u105 105) u125 125),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3858⟩,⟨⟨Z737,Z5980,Z737,Z737⟩,⟨(R u96 Z1656 96),(R Z6907 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2750,(R (R Z7550 u105 105) u123 123),Z2750,Z2750⟩,Z4877⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5236,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1093 u81 81) u117 117),(R (R Z6226 u74 74) u123 123),(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1974,(R Z7173 u74 74),Z1974,Z1974⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z299,Z5543,Z299,Z299⟩,⟨(R u96 Z1235 96),Z6414,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2224,(R Z7261 u74 74),Z2224,Z2224⟩,Z3615⟩,⟨⟨Z545,Z5813,Z545,Z545⟩,⟨(R u32 Z1533 32),(R Z6714 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2431 112),Z7418,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3879⟩,⟨⟨Z773,Z6044,Z773,Z773⟩,⟨Z1765,Z6946,Z1765,Z1765⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z7617 u105 105) u125 125),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z4938⟩⟩,⟨⟨⟨Z183,Z5272,Z183,Z183⟩,⟨Z1133,(R Z6290 u125 125),Z1133,Z1133⟩,⟨Z2019,(R Z7192 u74 74),Z2019,Z2019⟩,Z3359⟩,⟨⟨Z342,Z5582,Z342,Z342⟩,⟨(R u89 Z1335 89),(R Z6466 u105 105),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2275 112),(R (R Z7287 u74 74) u122 122),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3663⟩,⟨⟨Z616,Z5849,Z616,Z616⟩,⟨(R u32 Z1577 32),(R (R Z6763 u74 74) u125 125),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2475 112),(R Z7480 u122 122),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z4770⟩,⟨⟨Z921,(R Z6092 u122 122),Z921,Z921⟩,⟨Z1846,(R (R Z7019 u105 105) u122 122),Z1846,Z1846⟩,⟨(R u116 Z2867 116),(R Z7741 u105 105),(R u116 Z2867 116),(R u116 Z2867 116)⟩,Z5062⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5362,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1175,Z6332,Z1175,Z1175⟩,⟨(R u48 Z2048 48),(R Z7211 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3434⟩,⟨⟨Z374,Z5692,Z374,Z374⟩,⟨(R u32 Z1420 32),Z6584,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2342 u105 105) u125 125),Z7320,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,Z3763⟩,⟨⟨(R Z666 u73 73),Z5871,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1633 32),(R Z6841 u105 105),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7523,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z4818⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z6136,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1901,(R (R Z7050 u74 74) u122 122),Z1901,Z1901⟩,⟨Z3009,(R (R Z7779 u105 105) u122 122),Z3009,Z3009⟩,Z5109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5189,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 Z1035 116),(R Z6194 u74 74),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1956,(R Z7142 u122 122),Z1956,Z1956⟩,⟨(R (R Z3207 u122 122) u125 125),(R (R (R Z7830 u105 105) u122 122) u123 123),(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨Z287,Z5487,Z287,Z287⟩,⟨Z1200,(R Z6375 u105 105),Z1200,Z1200⟩,⟨(R (R Z2183 u105 105) u122 122),(R (R Z7237 u74 74) u125 125),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,Z3521⟩,⟨⟨(R u9 Z463 9),Z5746,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u89 Z1497 89),(R Z6684 u123 123),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2389 112),(R (R Z7396 u122 122) u125 125),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3862⟩,⟨⟨Z746,Z5994,Z746,Z746⟩,⟨Z1723,(R Z6912 u74 74),Z1723,Z1723⟩,⟨Z2780,(R Z7560 u125 125),Z2780,Z2780⟩,Z4893⟩⟩,⟨⟨⟨Z159,Z5255,Z159,Z159⟩,⟨Z1102,Z6240,Z1102,Z1102⟩,⟨Z1990,(R Z7178 u74 74),Z1990,Z1990⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z310,Z5559,Z310,Z310⟩,⟨(R u96 Z1242 96),(R Z6424 u105 105),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2238 u105 105) u123 123),(R Z7267 u74 74),(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,Z3619⟩,⟨⟨(R Z559 u73 73),Z5824,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u96 Z1547 96),(R Z6741 u105 105),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2435 112),Z7445,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3885⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6052,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1796,(R Z6975 u105 105),Z1796,Z1796⟩,⟨Z2822,(R Z7653 u105 105),Z2822,Z2822⟩,Z5001⟩⟩,⟨⟨⟨Z187,Z5287,Z187,Z187⟩,⟨Z1140,Z6298,Z1140,Z1140⟩,⟨Z2023,(R Z7197 u74 74),Z2023,Z2023⟩,Z3380⟩,⟨⟨Z346,Z5592,Z346,Z346⟩,⟨Z1369,(R Z6486 u123 123),Z1369,Z1369⟩,⟨(R u112 Z2285 112),(R (R (R Z7291 u74 74) u122 122) u125 125),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3670⟩,⟨⟨Z621,Z5856,Z621,Z621⟩,⟨(R u32 Z1582 32),(R Z6778 u125 125),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2479 112),(R Z7494 u105 105),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z4778⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z6104 u74 74),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u116 Z1852 116),(R (R Z7034 u122 122) u123 123),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2878 116),(R Z7750 u105 105),(R u116 Z2878 116),(R u116 Z2878 116)⟩,Z5068⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5422,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1181,(R Z6340 u122 122),Z1181,Z1181⟩,⟨(R u112 Z2064 112),(R Z7215 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3452⟩,⟨⟨Z380,Z5706,Z380,Z380⟩,⟨(R u32 Z1432 32),(R Z6600 u125 125),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2346 u105 105) u125 125),(R Z7340 u122 122),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3823⟩,⟨⟨Z671,Z5895,Z671,Z671⟩,⟨(R u96 Z1644 96),(R Z6860 u122 122),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u116 Z2673 116),(R Z7529 u123 123),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z4843⟩,⟨⟨Z992,Z6152,Z992,Z992⟩,⟨(R Z1919 u97 97),Z7058,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7795 u122 122) u125 125),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z5137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z5211,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R Z6208 u74 74) u105 105),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1962,(R Z7154 u105 105),Z1962,Z1962⟩,⟨Z3223,(R (R Z7846 u122 122) u123 123),Z3223,Z3223⟩⟩,⟨⟨Z291,Z5508,Z291,Z291⟩,⟨(R u32 Z1212 32),(R Z6392 u122 122),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R Z2187 u74 74) u105 105) u122 122),(R Z7252 u74 74),(R (R (R Z2187 u74 74) u105 105) u122 122),(R (R (R Z2187 u74 74) u105 105) u122 122)⟩,Z3528⟩,⟨⟨Z472,Z5751,Z472,Z472⟩,⟨(R u89 Z1504 89),(R Z6692 u122 122),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2405 48),Z7403,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3868⟩,⟨⟨Z761,(R Z6004 u105 105),Z761,Z761⟩,⟨Z1749,(R (R Z6916 u74 74) u125 125),Z1749,Z1749⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7571 u105 105),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z4903⟩⟩,⟨⟨⟨Z174,Z5260,Z174,Z174⟩,⟨Z1121,Z6264,Z1121,Z1121⟩,⟨Z2004,(R Z7183 u74 74),Z2004,Z2004⟩,Z3328⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5565,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1281 89),(R Z6442 u123 123),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2248 48),(R (R Z7274 u74 74) u105 105),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3645⟩,⟨⟨(R Z564 u73 73),Z5828,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u96 Z1557 96),(R Z6754 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2457 48),(R Z7450 u122 122),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z4746⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6064,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6999 u123 123),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7668 u105 105),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z5030⟩⟩,⟨⟨⟨Z191,Z5302,Z191,Z191⟩,⟨Z1145,Z6310,Z1145,Z1145⟩,⟨Z2027,(R (R Z7201 u74 74) u125 125),Z2027,Z2027⟩,Z3390⟩,⟨⟨Z350,Z5642,Z350,Z350⟩,⟨(R u89 Z1389 89),(R Z6542 u105 105),(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2303,(R Z7304 u122 122),Z2303,Z2303⟩,Z3703⟩,⟨⟨Z634,Z5861,Z634,Z634⟩,⟨(R u96 Z1602 96),Z6788,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2483 112),(R Z7499 u123 123),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4804⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6114,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u116 Z1860 116),(R Z7040 u74 74),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2958,(R Z7760 u122 122),Z2958,Z2958⟩,Z5072⟩⟩,⟨⟨⟨Z263,Z5427,Z263,Z263⟩,⟨Z1188,(R Z6348 u125 125),Z1188,Z1188⟩,⟨(R u112 Z2071 112),(R (R Z7220 u74 74) u105 105),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3465⟩,⟨⟨Z401,Z5723,Z401,Z401⟩,⟨(R u96 Z1446 96),(R Z6620 u122 122),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2360 48),(R Z7363 u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3827⟩,⟨⟨Z697,Z5956,Z697,Z697⟩,⟨(R u96 Z1648 96),(R (R Z6867 u105 105) u123 123),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7539 u105 105),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z4853⟩,⟨⟨Z1016,(R Z6164 u123 123),Z1016,Z1016⟩,⟨Z1924,(R Z7075 u105 105),Z1924,Z1924⟩,⟨Z3108,(R (R Z7801 u105 105) u123 123),Z3108,Z3108⟩,Z5145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5164,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 Z1024 116),(R Z6174 u74 74),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1943,(R Z7092 u122 122),Z1943,Z1943⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7815 u122 122) u123 123),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z277,Z5473,Z277,Z277⟩,⟨Z1193,Z6364,Z1193,Z1193⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z7228 u74 74),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,Z3503⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5738,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1457 96),(R Z6640 u105 105),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2376 112),(R Z7379 u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3854⟩,⟨⟨Z724,Z5970,Z724,Z724⟩,⟨(R u96 Z1653 96),Z6886,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u50 Z2747 50),(R Z7547 u105 105),(R u50 Z2747 50),(R u50 Z2747 50)⟩,Z4868⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5227,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1089 u81 81),(R (R Z6222 u74 74) u122 122),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1970,(R Z7167 u122 122),Z1970,Z1970⟩,Z3264⟩,⟨⟨Z296,Z5538,Z296,Z296⟩,⟨(R u32 Z1221 32),Z6404,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2204,(R Z7257 u74 74),Z2204,Z2204⟩,Z3589⟩,⟨⟨Z522,Z5791,Z522,Z522⟩,⟨(R u32 Z1523 32),(R (R Z6706 u122 122) u125 125),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2428 112),(R Z7410 u125 125),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3875⟩,⟨⟨Z767,(R Z6036 u74 74),Z767,Z767⟩,⟨(R (R Z1761 u97 97) u114 114),Z6936,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨Z2797,(R Z7614 u105 105),Z2797,Z2797⟩,Z4926⟩⟩,⟨⟨⟨Z180,Z5266,Z180,Z180⟩,⟨Z1128,(R Z6282 u122 122),Z1128,Z1128⟩,⟨Z2016,(R Z7188 u74 74),Z2016,Z2016⟩,Z3339⟩,⟨⟨Z336,Z5577,Z336,Z336⟩,⟨Z1307,Z6458,Z1307,Z1307⟩,⟨(R u112 Z2269 112),(R (R Z7284 u74 74) u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3656⟩,⟨⟨Z599,Z5834,Z599,Z599⟩,⟨(R u32 Z1574 32),(R Z6760 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2472 112),(R Z7470 u105 105),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z4763⟩,⟨⟨(R u50 Z896 50),(R Z6076 u105 105),(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1822,(R Z7013 u122 122),Z1822,Z1822⟩,⟨Z2864,(R (R Z7686 u122 122) u125 125),Z2864,Z2864⟩,Z5058⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5309,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1161,(R Z6322 u105 105),Z1161,Z1161⟩,⟨(R u48 Z2044 48),(R Z7207 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3399⟩,⟨⟨Z356,Z5681,Z356,Z356⟩,⟨Z1403,(R Z6568 u125 125),Z1403,Z1403⟩,⟨Z2315,(R Z7317 u122 122),Z2315,Z2315⟩,Z3760⟩,⟨⟨Z659,Z5867,Z659,Z659⟩,⟨(R u96 Z1607 96),Z6813,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z7509 u122 122),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,Z4815⟩,⟨⟨Z970,Z6130,Z970,Z970⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7046 u74 74) u105 105),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u50 Z2964 50),(R Z7773 u122 122),(R u50 Z2964 50),(R u50 Z2964 50)⟩,Z5101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5184,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1029,(R Z6184 u74 74),Z1029,Z1029⟩,⟨Z1953,Z7132,Z1953,Z1953⟩,⟨Z3182,(R (R Z7825 u105 105) u123 123),Z3182,Z3182⟩⟩,⟨⟨Z284,Z5482,Z284,Z284⟩,⟨Z1197,Z6372,Z1197,Z1197⟩,⟨Z2146,(R Z7233 u74 74),Z2146,Z2146⟩,Z3512⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5743,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1481,(R (R Z6652 u105 105) u125 125),Z1481,Z1481⟩,⟨(R u112 Z2386 112),(R Z7389 u122 122),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3859⟩,⟨⟨Z738,Z5982,Z738,Z738⟩,⟨(R u96 Z1657 96),(R Z6908 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2754,(R (R Z7551 u105 105) u125 125),Z2754,Z2754⟩,Z4878⟩⟩,⟨⟨⟨Z139,Z5242,Z139,Z139⟩,⟨(R (R Z1094 u81 81) u117 117),(R (R Z6228 u74 74) u123 123),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1976,(R Z7174 u74 74),Z1976,Z1976⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z300,Z5551,Z300,Z300⟩,⟨(R u96 Z1236 96),Z6416,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2233,(R (R Z7262 u74 74) u122 122),Z2233,Z2233⟩,Z3616⟩,⟨⟨Z547,Z5815,Z547,Z547⟩,⟨(R u32 Z1534 32),Z6716,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2432 112),(R Z7427 u105 105),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3880⟩,⟨⟨Z774,Z6046,Z774,Z774⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6952 u105 105),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7645 u105 105),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z4952⟩⟩,⟨⟨⟨Z184,Z5277,Z184,Z184⟩,⟨Z1134,(R Z6292 u125 125),Z1134,Z1134⟩,⟨Z2020,(R Z7193 u74 74),Z2020,Z2020⟩,Z3372⟩,⟨⟨Z343,Z5583,Z343,Z343⟩,⟨(R u89 Z1338 89),Z6476,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2279 112),(R (R Z7288 u74 74) u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3665⟩,⟨⟨(R Z617 u74 74),Z5852,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1578 32),Z6766,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2476 112),Z7491,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z4773⟩,⟨⟨Z923,(R Z6096 u123 123),Z923,Z923⟩,⟨(R u116 Z1847 116),(R (R Z7020 u105 105) u123 123),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2870,(R Z7745 u122 122),Z2870,Z2870⟩,Z5063⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5389,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1177,Z6334,Z1177,Z1177⟩,⟨(R u48 Z2050 48),(R (R Z7212 u74 74) u122 122),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3436⟩,⟨⟨Z377,Z5694,Z377,Z377⟩,⟨(R u32 Z1426 32),Z6588,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2343 u105 105),(R Z7325 u105 105),(R Z2343 u105 105),(R Z2343 u105 105)⟩,Z3764⟩,⟨⟨(R Z667 u73 73),Z5872,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1636 32),(R Z6849 u105 105),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z7524 u105 105),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z4819⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z6140,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1906,(R (R Z7051 u74 74) u123 123),Z1906,Z1906⟩,⟨Z3018,(R Z7788 u122 122),Z3018,Z3018⟩,Z5110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5192,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1036,(R Z6196 u74 74),Z1036,Z1036⟩,⟨Z1957,(R Z7145 u105 105),Z1957,Z1957⟩,⟨(R Z3208 u125 125),(R (R (R Z7831 u105 105) u122 122) u125 125),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z288,Z5498,Z288,Z288⟩,⟨(R u32 Z1203 32),Z6384,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z7248 u74 74),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,Z3524⟩,⟨⟨(R u9 Z465 9),Z5748,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u89 Z1498 89),(R Z6686 u125 125),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2402 48),Z7398,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3863⟩,⟨⟨Z747,Z5996,Z747,Z747⟩,⟨(R u50 Z1724 50),(R Z6913 u74 74),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z7564 u122 122) u123 123),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z4896⟩⟩,⟨⟨⟨Z160,Z5257,Z160,Z160⟩,⟨Z1103,Z6244,Z1103,Z1103⟩,⟨Z1993,(R Z7179 u74 74),Z1993,Z1993⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z320,Z5560,Z320,Z320⟩,⟨(R u96 Z1244 96),Z6432,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2239 u105 105) u123 123),(R Z7268 u74 74),(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,Z3620⟩,⟨⟨(R Z560 u73 73),Z5825,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u96 Z1548 96),(R Z6748 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2436 112),(R Z7446 u105 105),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3886⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6054,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1798,Z6993,Z1798,Z1798⟩,⟨Z2823,(R Z7657 u122 122),Z2823,Z2823⟩,Z5007⟩⟩,⟨⟨⟨Z188,Z5288,Z188,Z188⟩,⟨Z1142,Z6300,Z1142,Z1142⟩,⟨Z2024,(R Z7198 u74 74),Z2024,Z2024⟩,Z3384⟩,⟨⟨Z347,Z5597,Z347,Z347⟩,⟨Z1378,(R Z6488 u123 123),Z1378,Z1378⟩,⟨(R u112 Z2286 112),Z7293,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3672⟩,⟨⟨Z622,Z5857,Z622,Z622⟩,⟨(R u96 Z1599 96),Z6780,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2480 112),Z7496,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z4779⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z6108,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u116 Z1854 116),(R Z7037 u74 74),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2879 116),(R (R Z7751 u105 105) u122 122),(R u116 Z2879 116),(R u116 Z2879 116)⟩,Z5069⟩⟩,⟨⟨⟨Z247,Z5423,Z247,Z247⟩,⟨Z1185,(R Z6342 u123 123),Z1185,Z1185⟩,⟨(R u112 Z2065 112),(R Z7217 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3454⟩,⟨⟨Z382,Z5707,Z382,Z382⟩,⟨(R u96 Z1440 96),(R Z6604 u105 105),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2347 u105 105) u125 125),(R Z7355 u105 105),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3824⟩,⟨⟨Z676,Z5934,Z676,Z676⟩,⟨(R u96 Z1645 96),(R Z6864 u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u116 Z2674 116),(R Z7530 u125 125),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z4846⟩,⟨⟨Z997,Z6156,Z997,Z997⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z7061 u105 105),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z3052,(R Z7798 u105 105),Z3052,Z3052⟩,Z5139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5213,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z6214 u74 74),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1963,(R (R Z7155 u105 105) u122 122),Z1963,Z1963⟩,⟨Z3235,(R (R Z7847 u122 122) u125 125),Z3235,Z3235⟩⟩,⟨⟨Z292,Z5526,Z292,Z292⟩,⟨(R u32 Z1215 32),(R Z6396 u123 123),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z7253 u74 74),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,Z3531⟩,⟨⟨Z475,Z5752,Z475,Z475⟩,⟨Z1506,(R Z6696 u123 123),Z1506,Z1506⟩,⟨(R u48 Z2408 48),(R Z7404 u105 105),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3869⟩,⟨⟨Z762,Z6012,Z762,Z762⟩,⟨Z1751,Z6917,Z1751,Z1751⟩,⟨(R Z2786 u114 114),(R Z7590 u105 105),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z4904⟩⟩,⟨⟨⟨Z176,Z5261,Z176,Z176⟩,⟨Z1122,(R Z6266 u105 105),Z1122,Z1122⟩,⟨Z2007,(R Z7184 u74 74),Z2007,Z2007⟩,Z3331⟩,⟨⟨Z329,Z5568,Z329,Z329⟩,⟨(R u121 (R u89 Z1284 89) 121),(R Z6444 u123 123),(R u121 (R u89 Z1284 89) 121),(R u121 (R u89 Z1284 89) 121)⟩,⟨(R u48 Z2254 48),(R (R (R Z7275 u74 74) u105 105) u122 122),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3647⟩,⟨⟨Z567,Z5829,Z567,Z567⟩,⟨(R u96 Z1558 96),(R Z6755 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2458 48),(R Z7452 u125 125),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z4751⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6066,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1814 u97 97) u115 115),(R Z7000 u125 125),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R Z2838 u115 115),(R Z7669 u105 105),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z5049⟩⟩,⟨⟨⟨Z192,Z5303,Z192,Z192⟩,⟨Z1146,Z6314,Z1146,Z1146⟩,⟨Z2028,(R Z7202 u74 74),Z2028,Z2028⟩,Z3393⟩,⟨⟨Z351,Z5649,Z351,Z351⟩,⟨Z1394,Z6552,Z1394,Z1394⟩,⟨Z2309,Z7307,Z2309,Z2309⟩,Z3704⟩,⟨⟨Z647,Z5862,Z647,Z647⟩,⟨(R u96 Z1603 96),Z6793,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2484 112),(R Z7500 u125 125),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z4805⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6118,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u116 Z1864 116),(R Z7041 u74 74),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2959,(R Z7763 u122 122),Z2959,Z2959⟩,Z5074⟩⟩,⟨⟨⟨Z267,Z5430,Z267,Z267⟩,⟨Z1189,Z6350,Z1189,Z1189⟩,⟨(R u112 Z2073 112),(R Z7222 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3488⟩,⟨⟨Z403,Z5726,Z403,Z403⟩,⟨(R u96 Z1450 96),(R Z6624 u123 123),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2361 48),(R Z7367 u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3828⟩,⟨⟨Z706,Z5958,Z706,Z706⟩,⟨(R u96 Z1649 96),(R (R Z6868 u105 105) u125 125),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z7541,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z4854⟩,⟨⟨Z1017,(R Z6166 u125 125),Z1017,Z1017⟩,⟨Z1927,Z7077,Z1927,Z1927⟩,⟨Z3109,(R (R Z7802 u105 105) u125 125),Z3109,Z3109⟩,Z5146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z5167,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u116 Z1025 116),(R Z6176 u74 74),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1946,(R Z7100 u105 105),Z1946,Z1946⟩,⟨Z3163,(R (R Z7816 u122 122) u125 125),Z3163,Z3163⟩⟩,⟨⟨Z281,Z5476,Z281,Z281⟩,⟨Z1194,Z6366,Z1194,Z1194⟩,⟨Z2136,(R Z7229 u74 74),Z2136,Z2136⟩,Z3505⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5740,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1458 96),(R (R Z6642 u105 105) u122 122),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2377 112),(R (R Z7380 u105 105) u122 122),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3855⟩,⟨⟨Z735,Z5974,Z735,Z735⟩,⟨(R u96 Z1654 96),(R Z6894 u105 105),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2748,(R Z7548 u105 105),Z2748,Z2748⟩,Z4870⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5229,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1090 u81 81) u117 117),(R (R Z6223 u74 74) u122 122),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1971,(R (R Z7170 u122 122) u123 123),Z1971,Z1971⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z297,Z5540,Z297,Z297⟩,⟨(R u96 Z1229 96),Z6410,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2205,(R (R Z7258 u74 74) u105 105),Z2205,Z2205⟩,Z3613⟩,⟨⟨(R u9 Z528 9),Z5792,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u32 Z1531 32),(R (R Z6708 u122 122) u125 125),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2429 112),Z7411,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3877⟩,⟨⟨Z768,Z6040,Z768,Z768⟩,⟨(R (R Z1762 u97 97) u114 114),Z6941,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨Z2807,(R (R Z7615 u105 105) u122 122),Z2807,Z2807⟩,Z4931⟩⟩,⟨⟨⟨Z181,Z5267,Z181,Z181⟩,⟨Z1130,(R Z6284 u122 122),Z1130,Z1130⟩,⟨Z2017,(R Z7189 u74 74),Z2017,Z2017⟩,Z3341⟩,⟨⟨Z340,Z5579,Z340,Z340⟩,⟨(R Z1329 u25 25),Z6460,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2273 112),(R (R Z7285 u74 74) u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3660⟩,⟨⟨Z600,Z5836,Z600,Z600⟩,⟨(R u32 Z1575 32),(R (R Z6761 u74 74) u122 122),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2473 112),(R (R Z7471 u105 105) u122 122),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z4767⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z6084,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R Z1844 u52 52),(R Z7017 u105 105),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2865 u52 52),(R Z7734 u105 105),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z5059⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5312,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1164,(R Z6324 u105 105),Z1164,Z1164⟩,⟨(R u48 Z2045 48),(R (R Z7208 u74 74) u105 105),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3403⟩,⟨⟨Z357,Z5684,Z357,Z357⟩,⟨(R Z1411 u123 123),Z6572,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2330,(R Z7318 u123 123),Z2330,Z2330⟩,Z3761⟩,⟨⟨Z660,Z5868,Z660,Z660⟩,⟨(R u96 Z1608 96),(R Z6815 u122 122),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7510 u123 123),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z4816⟩,⟨⟨Z979,Z6132,Z979,Z979⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7048 u74 74),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z3005,(R Z7777 u105 105),Z3005,Z3005⟩,Z5106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5185,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 Z1030 116),(R Z6186 u74 74),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1954,(R Z7134 u122 122),Z1954,Z1954⟩,⟨Z3184,(R (R Z7826 u105 105) u125 125),Z3184,Z3184⟩⟩,⟨⟨Z285,Z5483,Z285,Z285⟩,⟨Z1198,(R Z6373 u105 105),Z1198,Z1198⟩,⟨Z2156,(R (R Z7235 u74 74) u122 122),Z2156,Z2156⟩,Z3514⟩,⟨⟨(R (R u9 Z429 9) u25 25),Z5744,(R (R u9 Z429 9) u25 25),(R (R u9 Z429 9) u25 25)⟩,⟨Z1486,Z6676,Z1486,Z1486⟩,⟨(R u112 Z2387 112),(R Z7392 u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3860⟩,⟨⟨Z739,Z5990,Z739,Z739⟩,⟨(R u96 Z1658 96),(R Z6909 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2774,(R Z7558 u122 122),Z2774,Z2774⟩,Z4882⟩⟩,⟨⟨⟨Z141,Z5252,Z141,Z141⟩,⟨Z1095,Z6236,Z1095,Z1095⟩,⟨Z1977,(R Z7175 u74 74),Z1977,Z1977⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z308,Z5553,Z308,Z308⟩,⟨(R u96 Z1238 96),Z6420,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2236 u105 105) u123 123),(R (R Z7264 u74 74) u125 125),(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3617⟩,⟨⟨Z548,Z5816,Z548,Z548⟩,⟨(R u32 Z1535 32),(R Z6724 u105 105),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2433 112),Z7429,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3881⟩,⟨⟨Z775,Z6048,Z775,Z775⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6964 u105 105),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2813 u51 51) u53 53),Z7647,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z4960⟩⟩,⟨⟨⟨Z185,Z5280,Z185,Z185⟩,⟨Z1138,Z6294,Z1138,Z1138⟩,⟨Z2021,(R Z7194 u74 74),Z2021,Z2021⟩,Z3373⟩,⟨⟨Z344,Z5585,Z344,Z344⟩,⟨(R (R Z1359 u74 74) u122 122),Z6480,(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨(R u112 Z2280 112),(R (R Z7289 u74 74) u125 125),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3666⟩,⟨⟨Z618,Z5854,Z618,Z618⟩,⟨(R u32 Z1580 32),(R Z6772 u105 105),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2477 112),Z7492,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z4774⟩,⟨⟨Z926,(R Z6100 u125 125),Z926,Z926⟩,⟨Z1848,(R (R Z7021 u105 105) u125 125),Z1848,Z1848⟩,⟨(R u116 Z2872 116),(R Z7747 u125 125),(R u116 Z2872 116),(R u116 Z2872 116)⟩,Z5065⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5414,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1178,Z6336,Z1178,Z1178⟩,⟨(R u112 Z2058 112),(R (R Z7213 u74 74) u123 123),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3437⟩,⟨⟨Z378,Z5696,Z378,Z378⟩,⟨(R u32 Z1430 32),(R Z6592 u122 122),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2344 u105 105) u125 125),Z7333,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,Z3820⟩,⟨⟨(R Z669 u73 73),Z5874,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1642 32),(R Z6853 u122 122),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u116 Z2671 116),Z7526,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z4820⟩,⟨⟨(R (R Z988 u81 81) u115 115),(R Z6142 u105 105),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1912,(R (R Z7052 u74 74) u125 125),Z1912,Z1912⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7791 u122 122),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z5111⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z5197,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1042,(R Z6200 u74 74),Z1042,Z1042⟩,⟨Z1958,(R Z7149 u122 122),Z1958,Z1958⟩,⟨Z3211,(R (R (R Z7832 u105 105) u123 123) u125 125),Z3211,Z3211⟩⟩,⟨⟨Z289,Z5501,Z289,Z289⟩,⟨(R u32 Z1209 32),Z6386,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2185 u74 74) u105 105) u122 122),(R Z7249 u74 74),(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z2185 u74 74) u105 105) u122 122)⟩,Z3525⟩,⟨⟨(R u9 Z466 9),Z5749,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨Z1500,(R Z6688 u125 125),Z1500,Z1500⟩,⟨(R u48 Z2403 48),Z7399,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3864⟩,⟨⟨Z748,Z6000,Z748,Z748⟩,⟨(R u50 Z1726 50),(R (R Z6914 u74 74) u122 122),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z7565 u122 122) u125 125),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z4897⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5258,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1105,Z6248,Z1105,Z1105⟩,⟨Z1994,(R Z7180 u74 74),Z1994,Z1994⟩,Z3320⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5562,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1245 96),Z6436,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2240 u123 123),(R (R Z7269 u74 74) u122 122),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3632⟩,⟨⟨(R Z561 u73 73),Z5826,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1549 96),(R Z6750 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2437 112),Z7448,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z4737⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6056,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1800,(R Z6994 u105 105),Z1800,Z1800⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7660 u105 105),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z5010⟩⟩,⟨⟨⟨Z189,Z5291,Z189,Z189⟩,⟨Z1143,Z6302,Z1143,Z1143⟩,⟨Z2025,(R (R Z7199 u74 74) u122 122),Z2025,Z2025⟩,Z3385⟩,⟨⟨Z348,Z5624,Z348,Z348⟩,⟨Z1380,(R Z6492 u125 125),Z1380,Z1380⟩,⟨(R u112 Z2287 112),Z7297,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3675⟩,⟨⟨Z628,Z5859,Z628,Z628⟩,⟨(R u96 Z1600 96),Z6783,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2481 112),Z7497,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z4784⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z6110,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u116 Z1856 116),(R Z7038 u74 74),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2890,(R (R Z7752 u105 105) u123 123),Z2890,Z2890⟩,Z5070⟩⟩,⟨⟨⟨Z261,Z5424,Z261,Z261⟩,⟨Z1186,(R Z6344 u123 123),Z1186,Z1186⟩,⟨(R u112 Z2067 112),(R Z7218 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3460⟩,⟨⟨Z389,Z5720,Z389,Z389⟩,⟨(R u96 Z1444 96),Z6612,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2351 48),Z7357,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3825⟩,⟨⟨Z694,(R Z5943 u122 122),Z694,Z694⟩,⟨(R u96 Z1646 96),(R Z6865 u105 105),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z7532 u105 105),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z4848⟩,⟨⟨(R Z1014 u52 52),(R Z6160 u122 122),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1922 u97 97) u117 117),Z7063,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R Z3078 u52 52),(R Z7799 u105 105),(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z5142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5217,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z6216 u74 74),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1967,(R (R Z7156 u105 105) u123 123),Z1967,Z1967⟩,⟨(R (R Z3258 u123 123) u125 125),(R (R Z7850 u122 122) u125 125),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨Z293,Z5529,Z293,Z293⟩,⟨(R u32 Z1216 32),(R Z6398 u125 125),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2189,(R (R Z7254 u74 74) u122 122),Z2189,Z2189⟩,Z3533⟩,⟨⟨Z478,Z5760,Z478,Z478⟩,⟨(R u89 Z1509 89),(R Z6700 u125 125),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u48 Z2409 48),Z7406,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3871⟩,⟨⟨Z763,(R Z6020 u122 122),Z763,Z763⟩,⟨Z1753,Z6932,Z1753,Z1753⟩,⟨Z2787,(R Z7598 u105 105),Z2787,Z2787⟩,Z4910⟩⟩,⟨⟨⟨Z177,Z5263,Z177,Z177⟩,⟨Z1125,(R Z6268 u105 105),Z1125,Z1125⟩,⟨Z2009,(R (R Z7185 u74 74) u122 122),Z2009,Z2009⟩,Z3333⟩,⟨⟨Z330,Z5571,Z330,Z330⟩,⟨(R u121 (R u89 Z1287 89) 121),(R Z6448 u125 125),(R u121 (R u89 Z1287 89) 121),(R u121 (R u89 Z1287 89) 121)⟩,⟨(R u48 Z2259 48),(R (R (R Z7276 u74 74) u105 105) u123 123),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3649⟩,⟨⟨Z588,Z5830,Z588,Z588⟩,⟨(R u96 Z1559 96),(R Z6756 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2462 48),(R Z7454 u105 105),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z4754⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6068,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1815 u97 97) u115 115),(R Z7002 u105 105),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R (R Z2839 u115 115) u117 117),(R (R Z7670 u105 105) u122 122),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z5053⟩⟩,⟨⟨⟨Z193,Z5304,Z193,Z193⟩,⟨Z1147,Z6316,Z1147,Z1147⟩,⟨Z2029,(R Z7203 u74 74),Z2029,Z2029⟩,Z3394⟩,⟨⟨Z352,Z5652,Z352,Z352⟩,⟨(R u89 Z1397 89),Z6556,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2312,Z7310,Z2312,Z2312⟩,Z3708⟩,⟨⟨Z652,Z5864,Z652,Z652⟩,⟨(R u96 Z1604 96),(R Z6799 u105 105),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2485 112),Z7502,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4807⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6120,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1866,(R Z7043 u74 74),Z1866,Z1866⟩,⟨(R u50 Z2960 50),(R (R Z7766 u122 122) u123 123),(R u50 Z2960 50),(R u50 Z2960 50)⟩,Z5083⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5453,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1190,Z6352,Z1190,Z1190⟩,⟨(R u112 Z2074 112),(R (R Z7224 u74 74) u122 122),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3498⟩,⟨⟨Z404,Z5727,Z404,Z404⟩,⟨(R u96 Z1451 96),(R Z6628 u125 125),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2362 48),(R Z7370 u105 105),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3829⟩,⟨⟨(R Z720 u74 74),Z5960,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1650 96),(R (R Z6881 u122 122) u123 123),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z7543 u122 122),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z4857⟩,⟨⟨Z1018,(R Z6168 u125 125),Z1018,Z1018⟩,⟨Z1930,Z7085,Z1930,Z1930⟩,⟨Z3115,Z7808,Z3115,Z3115⟩,Z5147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z5171,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z1027,(R Z6178 u74 74),Z1027,Z1027⟩,⟨Z1950,(R Z7111 u105 105),Z1950,Z1950⟩,⟨Z3175,(R Z7823 u105 105),Z3175,Z3175⟩⟩,⟨⟨Z282,Z5477,Z282,Z282⟩,⟨Z1195,Z6368,Z1195,Z1195⟩,⟨Z2144,(R Z7230 u74 74),Z2144,Z2144⟩,Z3506⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5741,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨Z1466,(R (R Z6644 u105 105) u122 122),Z1466,Z1466⟩,⟨(R u112 Z2378 112),(R (R Z7381 u105 105) u123 123),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3857⟩,⟨⟨Z736,Z5978,Z736,Z736⟩,⟨(R u96 Z1655 96),(R Z6903 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2749,(R (R Z7549 u105 105) u122 122),Z2749,Z2749⟩,Z4875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5230,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1091 u81 81) u117 117),(R (R Z6224 u74 74) u122 122),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1972,(R (R Z7171 u122 122) u125 125),Z1972,Z1972⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z298,Z5541,Z298,Z298⟩,⟨(R u96 Z1232 96),Z6412,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2209,(R Z7260 u74 74),Z2209,Z2209⟩,Z3614⟩,⟨⟨Z544,Z5794,Z544,Z544⟩,⟨(R u32 Z1532 32),(R (R Z6712 u123 123) u125 125),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2430 112),(R Z7416 u105 105),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3878⟩,⟨⟨Z772,Z6042,Z772,Z772⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z6943 u122 122),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R Z7616 u105 105) u123 123),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z4932⟩⟩,⟨⟨⟨Z182,Z5269,Z182,Z182⟩,⟨Z1131,(R Z6288 u123 123),Z1131,Z1131⟩,⟨Z2018,(R Z7190 u74 74),Z2018,Z2018⟩,Z3352⟩,⟨⟨Z341,Z5580,Z341,Z341⟩,⟨Z1333,Z6464,Z1333,Z1333⟩,⟨(R u112 Z2274 112),(R (R Z7286 u74 74) u125 125),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3661⟩,⟨⟨(R Z614 u74 74),Z5837,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1576 32),(R (R Z6762 u74 74) u123 123),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2474 112),(R (R Z7473 u105 105) u125 125),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z4769⟩,⟨⟨Z920,Z6088,Z920,Z920⟩,⟨Z1845,(R Z7018 u105 105),Z1845,Z1845⟩,⟨(R Z2866 u52 52),(R Z7738 u122 122),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z5060⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5333,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1167,Z6330,Z1167,Z1167⟩,⟨(R u48 Z2047 48),(R Z7210 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3433⟩,⟨⟨Z359,Z5686,Z359,Z359⟩,⟨(R u32 Z1419 32),(R Z6576 u105 105),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2336,(R Z7319 u125 125),Z2336,Z2336⟩,Z3762⟩,⟨⟨(R Z665 u73 73),Z5870,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1629 32),(R Z6822 u105 105),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z7511 u125 125),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,Z4817⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6134,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1899,(R Z7049 u74 74),Z1899,Z1899⟩,⟨Z3006,(R Z7778 u105 105),Z3006,Z3006⟩,Z5107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5186,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1031 116),(R Z6188 u74 74),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1955,(R Z7138 u105 105),Z1955,Z1955⟩,⟨(R (R Z3206 u122 122) u125 125),(R (R Z7827 u105 105) u122 122),(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨Z286,Z5484,Z286,Z286⟩,⟨Z1199,(R Z6374 u105 105),Z1199,Z1199⟩,⟨Z2162,(R (R Z7236 u74 74) u123 123),Z2162,Z2162⟩,Z3519⟩,⟨⟨(R u9 Z460 9),Z5745,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R Z1488 u25 25),(R Z6680 u122 122),(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u112 Z2388 112),(R (R Z7395 u122 122) u123 123),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3861⟩,⟨⟨Z740,Z5992,Z740,Z740⟩,⟨Z1712,(R (R Z6910 u74 74) u105 105),Z1712,Z1712⟩,⟨Z2776,(R Z7559 u123 123),Z2776,Z2776⟩,Z4884⟩⟩,⟨⟨⟨Z158,Z5253,Z158,Z158⟩,⟨Z1101,Z6238,Z1101,Z1101⟩,⟨Z1989,(R Z7176 u74 74),Z1989,Z1989⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z309,Z5557,Z309,Z309⟩,⟨(R u96 Z1241 96),(R Z6422 u105 105),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2237 u105 105),(R (R Z7265 u74 74) u105 105),(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3618⟩,⟨⟨Z558,Z5823,Z558,Z558⟩,⟨(R u96 Z1546 96),(R Z6731 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2434 112),Z7444,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3883⟩,⟨⟨Z777,Z6050,Z777,Z777⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6966,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2821,(R Z7649 u122 122),Z2821,Z2821⟩,Z4966⟩⟩,⟨⟨⟨Z186,Z5284,Z186,Z186⟩,⟨Z1139,Z6296,Z1139,Z1139⟩,⟨Z2022,(R (R Z7195 u74 74) u105 105),Z2022,Z2022⟩,Z3378⟩,⟨⟨Z345,Z5586,Z345,Z345⟩,⟨Z1360,(R Z6484 u122 122),Z1360,Z1360⟩,⟨(R u112 Z2281 112),(R (R (R Z7290 u74 74) u122 122) u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3668⟩,⟨⟨(R u9 Z619 9),Z5855,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1581 32),(R Z6777 u123 123),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2478 112),Z7493,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z4775⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z6102 u74 74),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u116 Z1850 116),(R Z7028 u122 122),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2873 116),(R Z7749 u105 105),(R u116 Z2873 116),(R u116 Z2873 116)⟩,Z5066⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5417,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1180,(R Z6338 u122 122),Z1180,Z1180⟩,⟨(R u112 Z2061 112),(R (R Z7214 u74 74) u125 125),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3439⟩,⟨⟨Z379,Z5704,Z379,Z379⟩,⟨(R u32 Z1431 32),(R Z6596 u123 123),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2345 u125 125),(R Z7336 u105 105),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3821⟩,⟨⟨(R Z670 u73 73),Z5883,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1643 96),(R Z6856 u105 105),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u116 Z2672 116),(R Z7528 u122 122),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z4825⟩,⟨⟨Z989,(R Z6144 u105 105),Z989,Z989⟩,⟨(R (R Z1918 u97 97) u117 117),Z7053,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7794 u122 122) u123 123),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z5114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5203,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1044,(R (R Z6206 u74 74) u105 105),Z1044,Z1044⟩,⟨Z1960,(R Z7153 u105 105),Z1960,Z1960⟩,⟨Z3222,(R Z7843 u122 122),Z3222,Z3222⟩⟩,⟨⟨Z290,Z5505,Z290,Z290⟩,⟨(R u32 Z1210 32),Z6388,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R Z2186 u74 74) u105 105) u122 122),(R (R Z7250 u74 74) u105 105),(R (R (R Z2186 u74 74) u105 105) u122 122),(R (R (R Z2186 u74 74) u105 105) u122 122)⟩,Z3527⟩,⟨⟨Z471,Z5750,Z471,Z471⟩,⟨(R u89 Z1503 89),(R Z6690 u122 122),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2404 48),Z7401,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3866⟩,⟨⟨Z749,(R Z6002 u105 105),Z749,Z749⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z6915 u74 74) u123 123),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R (R Z2783 u114 114) u117 117),Z7568,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z4900⟩⟩,⟨⟨⟨Z173,Z5259,Z173,Z173⟩,⟨Z1114,Z6260,Z1114,Z1114⟩,⟨Z1996,(R (R Z7181 u74 74) u105 105),Z1996,Z1996⟩,Z3322⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5564,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1247 96),(R Z6440 u122 122),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2241 u105 105) u123 123),(R (R Z7273 u74 74) u105 105),(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,Z3644⟩,⟨⟨(R Z562 u73 73),Z5827,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u96 Z1556 96),(R Z6752 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2456 48),Z7449,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z4745⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6062,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1809,Z6997,Z1809,Z1809⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7664 u122 122),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z5028⟩⟩,⟨⟨⟨Z190,Z5298,Z190,Z190⟩,⟨Z1144,Z6304,Z1144,Z1144⟩,⟨Z2026,(R (R Z7200 u74 74) u123 123),Z2026,Z2026⟩,Z3388⟩,⟨⟨Z349,Z5641,Z349,Z349⟩,⟨(R u89 Z1388 89),Z6536,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2295,(R Z7300 u105 105),Z2295,Z2295⟩,Z3677⟩,⟨⟨(R u9 Z631 9),Z5860,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1601 96),(R Z6786 u105 105),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2482 112),(R Z7498 u122 122),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z4799⟩,⟨⟨Z936,Z6112,Z936,Z936⟩,⟨(R u116 Z1858 116),(R Z7039 u74 74),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u50 Z2957 50),(R (R Z7753 u105 105) u125 125),(R u50 Z2957 50),(R u50 Z2957 50)⟩,Z5071⟩⟩,⟨⟨⟨Z262,Z5425,Z262,Z262⟩,⟨Z1187,(R Z6346 u125 125),Z1187,Z1187⟩,⟨(R u112 Z2070 112),(R Z7219 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3462⟩,⟨⟨Z400,Z5721,Z400,Z400⟩,⟨(R u96 Z1445 96),Z6616,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2352 48),(R Z7359 u122 122),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3826⟩,⟨⟨Z695,(R Z5951 u125 125),Z695,Z695⟩,⟨(R u96 Z1647 96),(R (R Z6866 u105 105) u122 122),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z7536 u122 122),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z4850⟩,⟨⟨(R Z1015 u52 52),(R Z6162 u123 123),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z7065 u122 122),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R (R Z3101 u122 122) u123 123),(R (R Z7800 u105 105) u122 122),(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩,Z5143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z5224,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1070,(R Z6220 u74 74),Z1070,Z1070⟩,⟨Z1968,(R (R Z7157 u105 105) u125 125),Z1968,Z1968⟩,⟨(R (R Z3260 u123 123) u125 125),(R (R (R Z7852 u122 122) u123 123) u125 125),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨Z294,Z5531,Z294,Z294⟩,⟨(R u32 Z1218 32),(R Z6400 u125 125),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2197,(R (R Z7255 u74 74) u123 123),Z2197,Z2197⟩,Z3564⟩,⟨⟨Z512,Z5785,Z512,Z512⟩,⟨(R Z1516 u125 125),(R (R Z6702 u122 122) u123 123),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u48 Z2410 48),Z7407,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3872⟩,⟨⟨Z764,(R Z6026 u125 125),Z764,Z764⟩,⟨Z1756,Z6933,Z1756,Z1756⟩,⟨Z2795,(R Z7605 u105 105),Z2795,Z2795⟩,Z4916⟩⟩,⟨⟨⟨Z178,Z5264,Z178,Z178⟩,⟨Z1126,Z6276,Z1126,Z1126⟩,⟨Z2014,(R (R Z7186 u74 74) u123 123),Z2014,Z2014⟩,Z3335⟩,⟨⟨Z332,Z5574,Z332,Z332⟩,⟨(R u121 (R u89 Z1293 89) 121),Z6454,(R u121 (R u89 Z1293 89) 121),(R u121 (R u89 Z1293 89) 121)⟩,⟨(R u48 Z2260 48),(R (R (R Z7277 u74 74) u105 105) u125 125),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3651⟩,⟨⟨Z590,Z5831,Z590,Z590⟩,⟨(R u96 Z1560 96),(R (R Z6757 u74 74) u105 105),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2465 48),(R Z7461 u105 105),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z4760⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6072,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z7006 u122 122),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨Z2840,(R Z7679 u122 122),Z2840,Z2840⟩,Z5056⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5305,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1148,Z6318,Z1148,Z1148⟩,⟨(R u48 Z2038 48),(R Z7205 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3395⟩,⟨⟨Z353,Z5671,Z353,Z353⟩,⟨(R u89 Z1398 89),(R Z6560 u122 122),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2313,(R Z7313 u105 105),Z2313,Z2313⟩,Z3756⟩,⟨⟨Z654,Z5865,Z654,Z654⟩,⟨(R u96 Z1605 96),Z6808,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2487 112),Z7503,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4811⟩,⟨⟨Z967,Z6122,Z967,Z967⟩,⟨Z1871,(R Z7044 u74 74),Z1871,Z1871⟩,⟨(R u50 Z2961 50),(R (R Z7767 u122 122) u125 125),(R u50 Z2961 50),(R u50 Z2961 50)⟩,Z5088⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5455,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1191,Z6354,Z1191,Z1191⟩,⟨(R u112 Z2076 112),(R (R Z7225 u74 74) u123 123),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3500⟩,⟨⟨Z405,Z5730,Z405,Z405⟩,⟨(R u96 Z1452 96),(R Z6634 u105 105),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2364 48),(R Z7374 u122 122),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3830⟩,⟨⟨Z721,(R Z5962 u74 74),Z721,Z721⟩,⟨(R u96 Z1651 96),(R (R Z6882 u122 122) u125 125),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2734,(R Z7544 u123 123),Z2734,Z2734⟩,Z4858⟩,⟨⟨(R u116 Z1019 116),(R Z6170 u74 74),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1931,(R Z7088 u105 105),Z1931,Z1931⟩,⟨Z3121,(R Z7809 u122 122),Z3121,Z3121⟩,Z5152⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26628 ok26628)
