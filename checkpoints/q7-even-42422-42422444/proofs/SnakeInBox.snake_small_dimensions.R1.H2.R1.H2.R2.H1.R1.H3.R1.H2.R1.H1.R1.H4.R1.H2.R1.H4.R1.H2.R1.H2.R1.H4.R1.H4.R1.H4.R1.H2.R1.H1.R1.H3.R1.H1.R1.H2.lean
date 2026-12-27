import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s35896 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3482023) (lf 891802893958037540) (lf 90119)) (node (lf 8560081976655523119240) (lf 9371648634557661675544) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12027664488512367419398) (lf 9371864833728054919240) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 14967038159) (lf 8560181039900245147660) (lf 14967038159) (lf 14967038159))) (node (node (lf 9887797121271134789642) (lf 3457321) (lf 8781695107665167712298) (lf 9887797121271134789642)) (node (lf 97318524510375) (lf 7527109335172172431384) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724082885) (lf 130849266090017) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803273) (lf 78073110609934) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10256777044238889312262) (lf 3539285) (lf 1071964470836346948) (lf 10256777044238889312262)) (node (lf 1499191) (lf 7527055300772736909352) (lf 1499191) (lf 1499191)) (node (lf 16174948557) (lf 7231799291609604079624) (lf 16174948557) (lf 16174948557)) (node (lf 1974385) (lf 1044916484390141972) (lf 1974385) (lf 1974385))) (node (node (lf 86441664369572614550765582) (lf 7379382255796850196496) (lf 137447141703762) (lf 86441664369572614550765582)) (node (lf 8389107771) (lf 8855337969871575646252) (lf 8389107771) (lf 8389107771)) (node (lf 14564384921) (lf 9076870015751124008968) (lf 14564384921) (lf 14564384921)) (node (lf 69827377979451) (lf 1062931982679949334) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 4764803079) (lf 3408145) (lf 1044926379994791974) (lf 4764803079)) (node (lf 102266259734699) (lf 6346436649659320827928) (lf 102266259734699) (lf 102266259734699)) (node (lf 57729259986953) (lf 1044912086343491596) (lf 57729259986953) (lf 57729259986953)) (node (lf 663585) (lf 1044912087149379596) (lf 663585) (lf 663585))) (node (node (lf 81605370651179753903570950) (lf 3277107) (lf 1107993268392067122) (lf 81605370651179753903570950)) (node (lf 8781505959783715618958) (lf 9371900836136794882072) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523139599) (lf 1062960569982205985) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040943787) (lf 909805197839646734) (lf 16040943787) (lf 16040943787))) (node (node (lf 84628054252200188107210760) (lf 3211625) (lf 8781560015069509140550) (lf 84628054252200188107210760)) (node (lf 135801968320663) (lf 7527172394363048755240) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327672045637) (lf 9076536749378697986056) (lf 64327672045637) (lf 64327672045637)) (node (lf 958547) (lf 891794097865015316) (lf 958547) (lf 958547))) (node (node (lf 270353) (lf 6641539514444890226704) (lf 270353) (lf 270353)) (node (lf 4228341815) (lf 9150666019036560490540) (lf 4228341815) (lf 4228341815)) (node (lf 67626072629275) (lf 9076437672385918910476) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672658288700) (lf 891797393312727066) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 9740205152083120300038) (lf 3490073) (lf 891806189405749290) (lf 9740205152083120300038)) (node (lf 90673421238059478307651620) (lf 7527046284777389129752) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8560262142083443769540) (lf 81372518170644) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241445) (lf 6124994650483552600078) (lf 15638241445) (lf 15638241445))) (node (node (lf 44531361882121) (lf 3195205) (lf 127550328815666) (lf 44531361882121)) (node (lf 11879686313) (lf 7822230220953321111580) (lf 11879686313) (lf 11879686313)) (node (lf 114912858267791) (lf 630578717978099720) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127393965) (lf 8559964871516177481748) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10404368998033204142090) (lf 3506545) (lf 9076870049835984470086) (lf 10404368998033204142090)) (node (lf 12416639157) (lf 8043735271623384268840) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003799) (lf 1044909887320375304) (lf 65426781003799) (lf 65426781003799)) (node (lf 8523817079) (lf 9076870022348193775636) (lf 8523817079) (lf 8523817079))) (node (node (lf 25841275035655) (lf 6862963493724590800912) (lf 25841275035655) (lf 25841275035655)) (node (lf 17114325175) (lf 8043735274921919152174) (lf 17114325175) (lf 17114325175)) (node (lf 6241869901) (lf 693631316213841932) (lf 6241869901) (lf 6241869901)) (node (lf 115457138711704186634747966) (lf 1062934182240288794) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 5033271307) (lf 3490079) (lf 7453376411968333201450) (lf 5033271307)) (node (lf 8707655931444491223180) (lf 9371729699350954491928) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119860593524939) (lf 1071946878649925665) (lf 119860593524939) (lf 119860593524939)) (node (lf 66528037642313) (lf 7231871352502177021966) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 46732801155093) (lf 3244363) (lf 1108016358136594482) (lf 46732801155093)) (node (lf 64324987412517) (lf 7822203200455068467230) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712209) (lf 8559928836122088685576) (lf 1712209) (lf 1712209)) (node (lf 140203907735787) (lf 7231871355800711905300) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 85837127663781805736280076) (lf 3473789) (lf 9224444004624952574026) (lf 85837127663781805736280076)) (node (lf 94905178124558541550600218) (lf 7896017206044386557996) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798002144061472918) (lf 8560199052099731406856) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1144050661371723958) (lf 1062931982679687190) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 22542605918217) (lf 9371846788543219826704) (lf 22542605918217) (lf 22542605918217)) (node (lf 1548465) (lf 7896125296833490157620) (lf 1548465) (lf 1548465)) (node (lf 16980353181) (lf 9076563773175485513740) (lf 16980353181) (lf 16980353181)) (node (lf 2105599) (lf 909817289648783396) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 1351817) (lf 3178761) (lf 1062939679261343780) (lf 1351817)) (node (lf 1400875) (lf 6641539518842936737816) (lf 1400875) (lf 1400875)) (node (lf 118211393167559) (lf 738665108095639560) (lf 118211393167559) (lf 118211393167559)) (node (lf 14966972575) (lf 9076689873965052117004) (lf 14966972575) (lf 14966972575))) (node (node (lf 112710479126669) (lf 3244331) (lf 1062942978333311018) (lf 112710479126669)) (node (lf 105015105904807) (lf 7527172385566955733016) (lf 105015105904807) (lf 105015105904807)) (node (lf 130305886871749) (lf 891820483057057825) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150666052579048063176) (lf 7453367389375915655182) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 118209782161559) (lf 3391835) (lf 8781695121958818873412) (lf 118209782161559)) (node (lf 34638307680295) (lf 8043564134837543878696) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948497) (lf 675614718681071624) (lf 16174948497) (lf 16174948497)) (node (lf 111225898279995991730552880) (lf 1107966880112853012) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 105014032031887) (lf 8043465042451602014224) (lf 1071984262448529512) (lf 105014032031887)) (node (lf 4094009373) (lf 7822338316140471222316) (lf 4094009373) (lf 4094009373)) (node (lf 16711885001) (lf 5460875833932270125068) (lf 16711885001) (lf 16711885001)) (node (lf 69827243499579) (lf 1125982378402660374) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 2617434119) (lf 3522833) (lf 7305793449980110340134) (lf 2617434119)) (node (lf 128655344124075) (lf 6862945483724127797272) (lf 128655344124075) (lf 128655344124075)) (node (lf 99135754527527676485877768) (lf 78068681285646) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1827025) (lf 1062926485658894348) (lf 1827025) (lf 1827025))) (node (node (lf 113810124972175) (lf 3359035) (lf 1044943972181000242) (lf 113810124972175)) (node (lf 3288719401) (lf 6420223628153316507676) (lf 3288719401) (lf 3288719401)) (node (lf 43435743043599) (lf 130849266352161) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 78073110872078) (lf 1941613) (lf 1941613))) (node (node (lf 101715094462601) (lf 3244397) (lf 1062958370959016006) (lf 101715094462601)) (node (lf 1107986675685179542) (lf 8043681228427855724584) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 102762974726248130400518164) (lf 765686706799460360) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974899) (lf 1044916484390404116) (lf 974899) (lf 974899))) (node (node (lf 1319057) (lf 7822131135164449013776) (lf 1319057) (lf 1319057)) (node (lf 4228309039) (lf 7822230230848925761582) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139083) (lf 7231790286609372577804) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067180221) (lf 1062934181702942746) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13490069641) (lf 3277083) (lf 1062942977795964970) (lf 13490069641)) (node (lf 97318390292621) (lf 8043555118842196099096) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262142083443769480) (lf 738675003700289562) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1062977070777794724) (lf 8559964868217642598414) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 82209907429036952849055752) (lf 3162439) (lf 135247849734194) (lf 82209907429036952849055752)) (node (lf 16174686377) (lf 7822257242551085383708) (lf 16174686377) (lf 16174686377)) (node (lf 122609439694991) (lf 8707493781512778776584) (lf 122609439694991) (lf 122609439694991)) (node (lf 9298240007368015970476) (lf 7231817312605183361044) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 120407194837147) (lf 3408249) (lf 1071967769371230282) (lf 120407194837147)) (node (lf 16711622837) (lf 7379481350381815316524) (lf 16711622837) (lf 16711622837)) (node (lf 103367511432038939215151126) (lf 1107960283043086344) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440148023) (lf 738672805616582678) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1324083581899038726) (lf 7895981161854204739600) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 516129) (lf 7379535397975390371892) (lf 516129) (lf 516129)) (node (lf 6241820701) (lf 738667310205927436) (lf 6241820701) (lf 6241820701)) (node (lf 140204578889967) (lf 9224480007033692536858) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 2885902347) (lf 3227941) (lf 909820588720734250) (lf 2885902347)) (node (lf 1433647) (lf 7527082313574408159256) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1044926379994693665) (lf 1679437) (lf 1679437)) (node (lf 1621361844068098120) (lf 765690007481827342) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 1243039680132481045) (lf 3457357) (lf 1126035154961088562) (lf 1243039680132481045)) (node (lf 33538661720085) (lf 7822230222052832739358) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436465169) (lf 5534689829625983565832) (lf 5436465169) (lf 5436465169)) (node (lf 132507192058031) (lf 765693303869227028) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 121506572230805) (lf 3408255) (lf 1071984262045827154) (lf 121506572230805)) (node (lf 105015911211163) (lf 9371756731943835041836) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973401673) (lf 9076707886164538376200) (lf 5973401673) (lf 5973401673)) (node (lf 66528440393833) (lf 1125982378402398230) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 89462576903014139050622984) (lf 6198808653873847435288) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 46734412161093) (lf 7896134304032744914996) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604059) (lf 76971317280780) (lf 8523604059) (lf 8523604059)) (node (lf 3162371) (lf 1071946878650040356) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1613965) (lf 3178765) (lf 1125990074984054820) (lf 1613965)) (node (lf 10994520702001000833034) (lf 7600770210677578252312) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 126457663258823) (lf 1044909887320236040) (lf 126457663258823) (lf 126457663258823)) (node (lf 1056863) (lf 9076707888363561631756) (lf 1056863) (lf 1056863))) (node (node (lf 112711552966797) (lf 3391789) (lf 1107978974741299242) (lf 112711552966797)) (node (lf 131403384971407) (lf 7600977376260437671960) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871693) (lf 1062957271447273505) (lf 130305886871693) (lf 130305886871693)) (node (lf 9150666052579047833768) (lf 8781532962685419290638) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 117659959230615) (lf 3375457) (lf 1062957271984472132) (lf 117659959230615)) (node (lf 65425170161703) (lf 7600869298665473605672) (lf 65425170161703) (lf 65425170161703)) (node (lf 6107603027) (lf 9224065665972369047560) (lf 6107603027) (lf 6107603027)) (node (lf 132507192074417) (lf 8560172037099036901396) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 8191075032088930599054) (lf 9371630615761105649680) (lf 1071986461471785068) (lf 8191075032088930599054)) (node (lf 12685107357) (lf 7822347323339725979692) (lf 12685107357) (lf 12685107357)) (node (lf 1794139) (lf 7231763265011608305676) (lf 1794139) (lf 1794139)) (node (lf 139105067163867) (lf 9224443976037650251798) (lf 139105067163867) (lf 139105067163867)))) (node (node (node (lf 1122313) (lf 3326229) (lf 882796794214907942) (lf 1122313)) (node (lf 24741897609229) (lf 7822176175558769311768) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147973) (lf 738671705165406228) (lf 128106595147973) (lf 128106595147973)) (node (lf 1777825) (lf 666610813532012558) (lf 1777825) (lf 1777825))) (node (node (lf 113260302041231) (lf 3375425) (lf 1107994367903711282) (lf 113260302041231)) (node (lf 7583703085) (lf 7527046286976412385308) (lf 7583703085) (lf 7583703085)) (node (lf 61028197523471) (lf 8657993810) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792233005) (lf 9076842997451894620174) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7969822190145161576596) (lf 3244399) (lf 8707908146763358076998) (lf 7969822190145161576596)) (node (lf 3825655833) (lf 7822338313941447966760) (lf 3825655833) (lf 3825655833)) (node (lf 118761551593620) (lf 8560054936911655288840) (lf 118761551593620) (lf 118761551593620)) (node (lf 8121131093) (lf 1107966880113115156) (lf 8121131093) (lf 8121131093))) (node (node (lf 160532187643941) (lf 9297870661063897497616) (lf 160532187643941) (lf 160532187643941)) (node (lf 8523341871) (lf 7822239238048180518958) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356763) (lf 9224038646573628030988) (lf 138003676356763) (lf 138003676356763)) (node (lf 1153060609606910140) (lf 1125984577425653786) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 92919001391241) (lf 3440925) (lf 1125993373518676010) (lf 92919001391241)) (node (lf 103915460059277) (lf 9371720692151699734552) (lf 103915460059277) (lf 103915460059277)) (node (lf 43435877294091) (lf 747687700647411745) (lf 43435877294091) (lf 43435877294091)) (node (lf 15638257831) (lf 693632413443768334) (lf 15638257831) (lf 15638257831))) (node (node (lf 97316510998665) (lf 3342663) (lf 127551134302258) (lf 97316510998665)) (node (lf 3691421747) (lf 7822176178857304195102) (lf 3691421747) (lf 3691421747)) (node (lf 131405532684431) (lf 5460875831733246869512) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826572574799) (lf 6125057704176870785044) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 119857371906203) (lf 3506553) (lf 8707908148962381332554) (lf 119857371906203)) (node (lf 9150418326558640242840) (lf 9297942734051098345516) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 135804250415255) (lf 8707745983091911983112) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204444672231) (lf 7231889371298733047830) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 127005875314855) (lf 7379481334988652527632) (lf 127005875314855) (lf 127005875314855)) (node (lf 1056825) (lf 8043618184630142189620) (lf 1056825) (lf 1056825)) (node (lf 14832853197) (lf 747674511742386188) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099734106302) (lf 747687703600218148) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 24740957888523) (lf 3162407) (lf 9076707904856236048426) (lf 24740957888523)) (node (lf 25841409253391) (lf 8855247886883911794712) (lf 25841409253391) (lf 25841409253391)) (node (lf 42336231399437) (lf 93467145814058) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803303) (lf 9076563774274997141518) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14295474325) (lf 3539279) (lf 8781541999571487998020) (lf 14295474325)) (node (lf 93091568025198314593337364) (lf 6420241649148895789096) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7583965257) (lf 666607514997129224) (lf 7583965257) (lf 7583965257)) (node (lf 140203773485263) (lf 765693306016710676) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 8117288054694580748428) (lf 3539327) (lf 1071986461069115474) (lf 8117288054694580748428)) (node (lf 855787295844155546) (lf 7822257251347178405932) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8120901717) (lf 74774575988744) (lf 8120901717) (lf 8120901717)) (node (lf 136905775456473) (lf 882787998121885718) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 101716168335525) (lf 7379400274593406222360) (lf 101716168335525) (lf 101716168335525)) (node (lf 178126521466949) (lf 8043735278220454035508) (lf 178126521466949) (lf 178126521466949)) (node (lf 6376054815) (lf 76973598982156) (lf 6376054815) (lf 6376054815)) (node (lf 3227907) (lf 7305793448880598712356) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 882795696851353736) (lf 3326221) (lf 7231889380094826070054) (lf 882795696851353736)) (node (lf 102816082665643) (lf 8855148807692109463576) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535120453701) (lf 882782497342234636) (lf 44535120453701) (lf 44535120453701)) (node (lf 1056861) (lf 76973599244300) (lf 1056861) (lf 1056861))) (node (node (lf 43432789811215) (lf 3359023) (lf 1044942872669356082) (lf 43432789811215)) (node (lf 7010555477762724118670) (lf 7896134288639582126104) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854107422429315212) (lf 1062958370958917665) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726091) (lf 8560181040999756775438) (lf 15906726091) (lf 15906726091))) (node (node (lf 13745439023113) (lf 3490145) (lf 1126007667170377796) (lf 13745439023113)) (node (lf 135802102669463) (lf 7896026211044618059816) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327135158341) (lf 7305649318299359805448) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445818464106941382832) (lf 9076680871163843870740) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1318945) (lf 9150287701274697891856) (lf 9224480053213180903534) (lf 1318945)) (node (lf 16980091061) (lf 8855392013067104190508) (lf 16980091061) (lf 16980091061)) (node (lf 52232909840411) (lf 8559928838321111941132) (lf 52232909840411) (lf 52232909840411)) (node (lf 1144052860663316666) (lf 8560054946807259938842) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 40134926016521) (lf 3375385) (lf 91267250405414) (lf 40134926016521)) (node (lf 26941055082509) (lf 6641602569237720039448) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668906183) (lf 891794094777704468) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925351) (lf 8707529813608332689422) (lf 1925351) (lf 1925351))) (node (node (lf 9346855575561) (lf 3506497) (lf 1071967769371164722) (lf 9346855575561)) (node (lf 11879702701) (lf 6862999529118679597084) (lf 11879702701) (lf 11879702701)) (node (lf 100949364644900102929432590) (lf 1126029657402867745) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091621) (lf 1125977980356427790) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 32437673631771) (lf 3375473) (lf 8781713137456840015942) (lf 32437673631771)) (node (lf 8120639541) (lf 7822347321140702724136) (lf 8120639541) (lf 8120639541)) (node (lf 65426915254355) (lf 882780298319118344) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727597867061) (lf 9076843000750429503508) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15369314469) (lf 7379454313390888255504) (lf 15369314469) (lf 15369314469)) (node (lf 12819325087) (lf 7822320302841473335342) (lf 12819325087) (lf 12819325087)) (node (lf 1126021967399051418) (lf 6272586616372495335436) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 2089087) (lf 1044919782925287450) (lf 2089087) (lf 2089087)))) (node (node (node (lf 900812294652559497) (lf 3359007) (lf 8707746001783609655338) (lf 900812294652559497)) (node (lf 130304007577741) (lf 7379481339386699038744) (lf 130304007577741) (lf 130304007577741)) (node (lf 1486237360156401674) (lf 891802890870751265) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16577781959) (lf 7305649321597894688782) (lf 16577781959) (lf 16577781959))) (node (node (lf 7674638256168252833928) (lf 3490121) (lf 129750157590578) (lf 7674638256168252833928)) (node (lf 1482805) (lf 6862963501421172195358) (lf 1482805) (lf 1482805)) (node (lf 8781587041621250719886) (lf 639585917232857096) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1648386740367253582) (lf 738671708252438548) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 1286173) (lf 3375485) (lf 8781713139655863271498) (lf 1286173)) (node (lf 67623924949035) (lf 7379508371979579588652) (lf 67623924949035) (lf 67623924949035)) (node (lf 135804116066455) (lf 8781541966586139164680) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775440055) (lf 891795194289471510) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 126456052383911) (lf 7822239221555506102288) (lf 126456052383911) (lf 126456052383911)) (node (lf 1564861) (lf 8043681235024925491252) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 765688907970199564) (lf 16980353237) (lf 16980353237)) (node (lf 1056895) (lf 7305676355290286866468) (lf 1056895) (lf 1056895)))) (node (node (node (lf 42334217805837) (lf 3309863) (lf 93466273660970) (lf 42334217805837)) (node (lf 61027123585063) (lf 7600878297068635340824) (lf 61027123585063) (lf 61027123585063)) (node (lf 59928551661581) (lf 10805198898) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789388457) (lf 78070828908558) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 47830836387863) (lf 3375445) (lf 8707773037675025088580) (lf 47830836387863)) (node (lf 103366442524820) (lf 7600833269868454576168) (lf 103366442524820) (lf 103366442524820)) (node (lf 14027448521) (lf 666607519426314248) (lf 14027448521) (lf 14027448521)) (node (lf 8855513644349823500462) (lf 882786895388885012) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1302559) (lf 6346364587667236257808) (lf 130849669234770) (lf 1302559)) (node (lf 1548349) (lf 7600959372857044434988) (lf 1548349) (lf 1548349)) (node (lf 8120901657) (lf 1044909888126124040) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302006923448) (lf 8707773012386257649686) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 101716168335497) (lf 8043483061248158040088) (lf 101716168335497) (lf 101716168335497)) (node (lf 15369674949) (lf 9371846809433940754486) (lf 15369674949) (lf 15369674949)) (node (lf 14967070935) (lf 8781532961585907662860) (lf 14967070935) (lf 14967070935)) (node (lf 3318163) (lf 882795694703280164) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 17314168838) (lf 3514795) (lf 909817290185850916) (lf 17314168838)) (node (lf 8560118005452542083208) (lf 6198817661073102192664) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1468216364308684806) (lf 9371873840927309676616) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 17114587351) (lf 8707754992490189996044) (lf 17114587351) (lf 17114587351))) (node (node (lf 11611021453) (lf 3522857) (lf 1044928579823796266) (lf 11611021453)) (node (lf 97318524510351) (lf 7600896311467144855576) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323595) (lf 130850541649970) (lf 130306155323595) (lf 130306155323595)) (node (lf 136905372803241) (lf 1107963581577969678) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10256777044239291965446) (lf 3359063) (lf 107759924822084) (lf 10256777044239291965446)) (node (lf 31339772796967) (lf 7600842277067709333544) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027432081) (lf 7305586267904576503816) (lf 14027432081) (lf 14027432081)) (node (lf 62129856946281) (lf 1062930883168059412) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 87421577519247) (lf 7526956208386795044880) (lf 1126035154961088594) (lf 87421577519247)) (node (lf 4094074925) (lf 9150485875051465343020) (lf 4094074925) (lf 4094074925)) (node (lf 14564368585) (lf 1107960283043627016) (lf 14564368585) (lf 14564368585)) (node (lf 8389615675) (lf 1071939182068908054) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1543626759) (lf 3440913) (lf 1071947978161668134) (lf 1543626759)) (node (lf 1053944579064430763) (lf 6420223625954293252120) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 57729796874309) (lf 1062926485121409036) (lf 57729796874309) (lf 57729796874309)) (node (lf 106390194915959185433296928) (lf 9076842996352382992396) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 81605370723237347941498886) (lf 3309875) (lf 1126007667169984562) (lf 81605370723237347941498886)) (node (lf 8781505959233624260750) (lf 9371909843336049639448) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523106831) (lf 111058459639841) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846250187) (lf 1044913185855520782) (lf 16846250187) (lf 16846250187))) (node (node (lf 84628054252200188107194376) (lf 3309929) (lf 909835984165224518) (lf 84628054252200188107194376)) (node (lf 855785096552431766) (lf 7600959370658021179432) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 64327135043605) (lf 7231871349203642138632) (lf 64327135043605) (lf 64327135043605)) (node (lf 958515) (lf 909808494092828692) (lf 958515) (lf 958515))) (node (node (lf 1319071) (lf 6862900443329807499280) (lf 1319071) (lf 1319071)) (node (lf 4228341807) (lf 7379508373079091216430) (lf 4228341807) (lf 4228341807)) (node (lf 104576584825608357357961290) (lf 6051198665889813790732) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672121417788) (lf 909811792090644506) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 9740205152083657170950) (lf 3522841) (lf 909820588183666730) (lf 9740205152083657170950)) (node (lf 90673421238059478307651596) (lf 7600833261072361553944) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7969930299079227113608) (lf 1044916484390002708) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676933) (lf 675618012786769934) (lf 15906676933) (lf 15906676933))) (node (node (lf 82209907356971112272592904) (lf 3227973) (lf 129749620506674) (lf 82209907356971112272592904)) (node (lf 11879686289) (lf 8043591149838238384156) (lf 11879686289) (lf 11879686289)) (node (lf 122609439695047) (lf 7231754255613330292744) (lf 122609439695047) (lf 122609439695047)) (node (lf 9298240007368016167116) (lf 8781325800401094754324) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10404369013426366930954) (lf 3539313) (lf 1107994367904088134) (lf 10404369013426366930954)) (node (lf 12416639145) (lf 9371900844932887904296) (lf 12416639145) (lf 12416639145)) (node (lf 65427317907527) (lf 1062924286098292744) (lf 65427317907527) (lf 65427317907527)) (node (lf 8121147447) (lf 1107966880113393684) (lf 8121147447) (lf 8121147447))) (node (node (lf 30239724199943) (lf 7379472327789397770256) (lf 30239724199943) (lf 30239724199943)) (node (lf 12819226783) (lf 9371900848231422787630) (lf 12819226783) (lf 12819226783)) (node (lf 6241869853) (lf 9224065668171392303116) (lf 6241869853) (lf 6241869853)) (node (lf 115457138711704186634616894) (lf 9224443978236673507354) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1812062219) (lf 3522847) (lf 891806190211219498) (lf 1812062219)) (node (lf 8707709976289488486540) (lf 6715425574329711493144) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128656686547147) (lf 90167738400801) (lf 128656686547147) (lf 128656686547147)) (node (lf 66528037642281) (lf 747675608972312590) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 46732801187861) (lf 3293515) (lf 1126030756914511922) (lf 46732801187861)) (node (lf 64324987412501) (lf 6715425577628246376478) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436465229) (lf 639585921662042120) (lf 5436465229) (lf 5436465229)) (node (lf 132507192090831) (lf 747678907507195924) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 85837127663781805736230924) (lf 3506557) (lf 1107996566927343690) (lf 85837127663781805736230924)) (node (lf 103916399583387) (lf 8043591158634331406380) (lf 103916399583387) (lf 103916399583387)) (node (lf 1108007568553853078) (lf 8707773004689676255240) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1117028512710705334) (lf 1071939182068645910) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 57727112241189) (lf 7822347307946563190800) (lf 57727112241189) (lf 57727112241189)) (node (lf 1515697) (lf 8043699249423435006004) (lf 1515697) (lf 1515697)) (node (lf 1826911) (lf 882782497342373900) (lf 1826911) (lf 1826911)) (node (lf 2105597) (lf 90165456814116) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1613961) (lf 3211529) (lf 1071946878650302500) (lf 1613961)) (node (lf 32438747504683) (lf 6862900447727854010392) (lf 32438747504683) (lf 32438747504683)) (node (lf 127007486189767) (lf 747672307484598280) (lf 127007486189767) (lf 127007486189767)) (node (lf 17114587295) (lf 909804096046317580) (lf 17114587295) (lf 17114587295))) (node (node (lf 11611119757) (lf 3309867) (lf 9076861027243566923818) (lf 11611119757)) (node (lf 96218744414351) (lf 7600959361861928157208) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 891820487016497220) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579048063144) (lf 882783597793673230) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 118209782210711) (lf 3490139) (lf 1044942873474957380) (lf 118209782210711)) (node (lf 30239992635415) (lf 8855220874082240544808) (lf 30239992635415) (lf 30239992635415)) (node (lf 8855378520966094717072) (lf 6272586614173472079880) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 111225898279994892218925104) (lf 1125981278890770452) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 122606218076303) (lf 8855121781696298680336) (lf 9076870068527682142312) (lf 122606218076303)) (node (lf 8389107741) (lf 8043699245025388494892) (lf 8389107741) (lf 8389107741)) (node (lf 14564270233) (lf 5682236762817187397644) (lf 14564270233) (lf 14564270233)) (node (lf 140204713140459) (lf 8781695096670051434518) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 4764917767) (lf 3178773) (lf 882796791933206566) (lf 4764917767)) (node (lf 1417261) (lf 7379454317788934766616) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485861384) (lf 78073983025166) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1810649) (lf 1071933684913651724) (lf 1810649) (lf 1810649))) (node (node (lf 113811198713999) (lf 3473723) (lf 1062958370958917682) (lf 113811198713999)) (node (lf 3288719377) (lf 7527028272577902870556) (lf 3288719377) (lf 3288719377)) (node (lf 52232104534031) (lf 130850541650002) (lf 52232104534031) (lf 52232104534031)) (node (lf 68727060930637) (lf 1107963581578231822) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 119307280507017) (lf 3309933) (lf 1071965570347974726) (lf 119307280507017)) (node (lf 9076653869361651826838) (lf 8855337967672552390696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120960776315076) (lf 7231889363602151653384) (lf 120960776315076) (lf 120960776315076)) (node (lf 1007699) (lf 1062930883168321556) (lf 1007699) (lf 1007699))) (node (node (lf 1351717) (lf 7895918111459421437968) (lf 1351717) (lf 1351717)) (node (lf 4228309023) (lf 7896017207143898185774) (lf 4228309023) (lf 4228309023)) (node (lf 121510733373595) (lf 7453151215494289850380) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067049149) (lf 1071941381091901466) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 11342651529) (lf 3293467) (lf 1071950177184923690) (lf 11342651529)) (node (lf 130304007577771) (lf 8855211858086892765208) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262142083443753096) (lf 891797393312587802) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040927463) (lf 675618017215954958) (lf 16040927463) (lf 16040927463))) (node (node (lf 79724190736521) (lf 3211591) (lf 137447141425202) (lf 79724190736521)) (node (lf 16174686353) (lf 7822320292945868685340) (lf 16174686353) (lf 16174686353)) (node (lf 131405532717199) (lf 8781280757807751200776) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298226494919463764140) (lf 7453178241490100633620) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 120409073885339) (lf 3424633) (lf 111058459705418) (lf 120409073885339)) (node (lf 12416524441) (lf 7527055302971760164908) (lf 12416524441) (lf 12416524441)) (node (lf 103367511432038939215052822) (lf 7305793433487435923464) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523800631) (lf 738672807764066326) (lf 8523800631) (lf 8523800631))) (node (node (lf 1324087979945549830) (lf 8043555114444149587984) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 499745) (lf 7527109350565335220276) (lf 499745) (lf 499745)) (node (lf 6241755165) (lf 738667312487628812) (lf 6241755165) (lf 6241755165)) (node (lf 140204578889919) (lf 747687701452734500) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 5033385995) (lf 3260709) (lf 8560199070791429079082) (lf 5033385995)) (node (lf 26941189316623) (lf 7600869289869380583448) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388921925) (lf 1062940778772611105) (lf 44535388921925) (lf 44535388921925)) (node (lf 1621361844068098088) (lf 8560054940210190172174) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 1243039680132513813) (lf 3490125) (lf 891820483862380612) (lf 1243039680132513813)) (node (lf 64325524299813) (lf 7896017198347805163550) (lf 64325524299813) (lf 64325524299813)) (node (lf 5436448841) (lf 6051198663690790535176) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735759) (lf 7231889370199221420052) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 121508719730843) (lf 3441023) (lf 127551134302290) (lf 121508719730843)) (node (lf 138001528610987) (lf 7379535393577343860780) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901719) (lf 1044909887320637448) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445950812216) (lf 7305793441184017317910) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 89464347826477860678582280) (lf 6346382606463792283672) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1459212463857270853) (lf 8043708256622689763380) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087583) (lf 1044912086343630860) (lf 6376087583) (lf 6376087583)) (node (lf 3187075) (lf 90167738515492) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1351829) (lf 3244301) (lf 1044925281288912932) (lf 1351829)) (node (lf 1342097980676988938) (lf 7822131139562495524888) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 126458200129735) (lf 639588115115261964) (lf 126458200129735) (lf 126458200129735)) (node (lf 778273) (lf 1044912086343893004) (lf 778273) (lf 778273))) (node (node (lf 918828892453732493) (lf 3440941) (lf 891820483057057842) (lf 918828892453732493)) (node (lf 105015105872015) (lf 7896125281440327368728) (lf 105015105872015) (lf 105015105872015)) (node (lf 8117504253868195217548) (lf 107759924707361) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9150666052578913616040) (lf 882783600075374606) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 963870386419859607) (lf 3408225) (lf 1071964471239229508) (lf 963870386419859607)) (node (lf 65424633159703) (lf 7822230227550390878248) (lf 65424633159703) (lf 65424633159703)) (node (lf 6107619411) (lf 6125057697579801018376) (lf 6107619411) (lf 6107619411)) (node (lf 132507057856689) (lf 8707745989688981749780) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8191210140627843104918) (lf 5829873768000938803216) (lf 1108015258625015916) (lf 8191210140627843104918)) (node (lf 16980091067) (lf 8043708252224643252268) (lf 16980091067) (lf 16980091067)) (node (lf 51133398278219) (lf 7305550241306580729868) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067032763) (lf 765696602404110362) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 40133315338247) (lf 3162391) (lf 909818391979180070) (lf 40133315338247)) (node (lf 59926403964965) (lf 7895963151853741735960) (lf 59926403964965) (lf 59926403964965)) (node (lf 110514274869385) (lf 81367216168980) (lf 110514274869385) (lf 110514274869385)) (node (lf 9445732885817342951584) (lf 7231790287708884205582) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 113261375783055) (lf 3408193) (lf 111056177938482) (lf 113261375783055)) (node (lf 3288670225) (lf 7822194192156302082076) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644900102929465414) (lf 17247928402) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1639371844329504812) (lf 1071934784425279502) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 7969822190145161576584) (lf 3285391) (lf 8781695123058330501190) (lf 7969822190145161576584)) (node (lf 8120639543) (lf 7896125290236420390952) (lf 8120639543) (lf 8120639543)) (node (lf 120960574849172) (lf 8707628889501600137224) (lf 120960574849172) (lf 120960574849172)) (node (lf 8121131061) (lf 1125981278891032596) (lf 8121131061) (lf 8121131061))) (node (node (lf 160532187676709) (lf 6346436645261274316816) (lf 160532187676709) (lf 160532187676709)) (node (lf 8523341855) (lf 7822257252446690033710) (lf 8523341855) (lf 8523341855)) (node (lf 138003407790235) (lf 675616913275142156) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606779068) (lf 882790194863439898) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 110511187435657) (lf 3473693) (lf 7305793452179133595690) (lf 110511187435657)) (node (lf 130304812884139) (lf 6641611576436974796824) (lf 130304812884139) (lf 130304812884139)) (node (lf 1486237360290627659) (lf 90163309215777) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16577847527) (lf 8559982882616152113166) (lf 16577847527) (lf 16577847527))) (node (node (lf 6493974569610265067656) (lf 3408201) (lf 1108013059601662002) (lf 6493974569610265067656)) (node (lf 3959857203) (lf 7895963155152276619294) (lf 3959857203) (lf 3959857203)) (node (lf 131406606491791) (lf 5534662808028219293704) (lf 131406606491791) (lf 131406606491791)) (node (lf 69826572574767) (lf 738671706104954900) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 981886983952629915) (lf 3539321) (lf 8781695125257353756746) (lf 981886983952629915)) (node (lf 1531963) (lf 9371729710346070769708) (lf 1531963) (lf 1531963)) (node (lf 135804653068487) (lf 8781532959386884407304) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204444672215) (lf 765694405528338454) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 100067236446375) (lf 7822203192758487072784) (lf 100067236446375) (lf 100067236446375)) (node (lf 401441) (lf 7527172400960118521908) (lf 401441) (lf 401441)) (node (lf 16980353243) (lf 765688905822715916) (lf 16980353243) (lf 16980353243)) (node (lf 9445881521099733975230) (lf 8560036937906308562980) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 42334217674763) (lf 3211559) (lf 1044928579018309674) (lf 42334217674763)) (node (lf 61026049810471) (lf 9371756720948718764056) (lf 61026049810471) (lf 61026049810471)) (node (lf 59929625469003) (lf 93467146076202) (lf 59929625469003) (lf 59929625469003)) (node (lf 132506789404841) (lf 882783596854001678) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 954862087519273109) (lf 3162451) (lf 891820486144081988) (lf 954862087519273109)) (node (lf 93091568025198314593222676) (lf 6641602578033813061672) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436416017) (lf 666607517144612872) (lf 5436416017) (lf 5436416017)) (node (lf 140203773255855) (lf 8560054943508725055508) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 8117414157133615939732) (lf 5756068777307456864272) (lf 129750157590610) (lf 8117414157133615939732)) (node (lf 1126004373065261210) (lf 8043618180232095678508) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973385241) (lf 1107960283043348488) (lf 5973385241) (lf 5973385241)) (node (lf 1153058410315186392) (lf 891795195094941718) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 128104447402149) (lf 7526974227183351070744) (lf 128104447402149) (lf 128104447402149)) (node (lf 117111747322053) (lf 9371900851529957670964) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604047) (lf 1107962482066341900) (lf 8523604047) (lf 8523604047)) (node (lf 3252619) (lf 882795692421578788) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1006706695) (lf 3211535) (lf 765703201621360678) (lf 1006706695)) (node (lf 129204361732267) (lf 9150296712871999160344) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933166964805) (lf 882782501436162060) (lf 48933166964805) (lf 48933166964805)) (node (lf 761889) (lf 1107962482066604044) (lf 761889) (lf 761889))) (node (node (lf 43433863553039) (lf 3506479) (lf 1062957271447273522) (lf 43433863553039)) (node (lf 8781505959783715651750) (lf 9371873814539030609944) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898083468) (lf 1126008766681628705) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726059) (lf 8707754993589701623822) (lf 15906726059) (lf 15906726059))) (node (node (lf 31337759301653) (lf 3514795) (lf 909835981883523142) (lf 31337759301653)) (node (lf 105015642742935) (lf 7379535391378320605224) (lf 105015642742935) (lf 105015642742935)) (node (lf 46734814781461) (lf 738665111182671880) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445818463007429755056) (lf 9224254823753788719124) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 270367) (lf 6198817656675055681552) (lf 270367) (lf 270367)) (node (lf 12684992669) (lf 9371900847131911159852) (lf 12684992669) (lf 12684992669)) (node (lf 67626072694859) (lf 8707502790911056789516) (lf 67626072694859) (lf 67626072694859)) (node (lf 1135045110511911098) (lf 8781415875692177211418) (lf 1135045110511911098) (lf 1135045110511911098)))) (node (node (node (lf 40134926082057) (lf 3408153) (lf 1125991174495682598) (lf 40134926082057)) (node (lf 59926672416805) (lf 6715389545532692463640) (lf 59926672416805) (lf 59926672416805)) (node (lf 119310502125705) (lf 891794098737430548) (lf 119310502125705) (lf 119310502125705)) (node (lf 15705358564) (lf 8781316789903305113614) (lf 15705358564) (lf 15705358564))) (node (node (lf 26939175854093) (lf 3522881) (lf 111058459639858) (lf 26939175854093)) (node (lf 11879702697) (lf 7379508363183486566428) (lf 11879702697) (lf 11879702697)) (node (lf 114912858300615) (lf 1126030756914511905) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104396091597) (lf 675621311321653268) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 50029859676187) (lf 3441009) (lf 1062958371496099910) (lf 50029859676187)) (node (lf 3825541145) (lf 7896134297435675148328) (lf 3825541145) (lf 3825541145)) (node (lf 65426915254295) (lf 891787497708077064) (lf 65426915254295) (lf 65426915254295)) (node (lf 66528305913909) (lf 9224416953340374351892) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1026919682631073957) (lf 7822176171160722800656) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 17114325179) (lf 9371846805035894243374) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029609626) (lf 693631311784656908) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 69827243729007) (lf 1062934181703204890) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 1006739467) (lf 3408159) (lf 8781532978078582079530) (lf 1006739467)) (node (lf 130304812884133) (lf 7527055291976643887128) (lf 130304812884133) (lf 130304812884133)) (node (lf 1486237360290619402) (lf 90165456699425) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16577781927) (lf 738668409717555214) (lf 16577781927) (lf 16577781927))) (node (node (lf 1220629) (lf 3539273) (lf 1108015258624950322) (lf 1220629)) (node (lf 31339638579237) (lf 7600833264370896437278) (lf 31339638579237) (lf 31339638579237)) (node (lf 8781650092566125297806) (lf 7231763262812585050120) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1648379043718479918) (lf 8560027921910960783380) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 15944730714125) (lf 3391869) (lf 1062960570519355466) (lf 15944730714125)) (node (lf 67623924949019) (lf 7527082324569524437036) (lf 67623924949019) (lf 67623924949019)) (node (lf 999917878962077846) (lf 891787500795248648) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 136905775308983) (lf 909809593067388950) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 126456052433063) (lf 7527172381168909221904) (lf 126456052433063) (lf 126456052433063)) (node (lf 1564857) (lf 9371846808334429126708) (lf 1564857) (lf 1564857)) (node (lf 14832803997) (lf 8560054939110678544396) (lf 14832803997) (lf 14832803997)) (node (lf 1056893) (lf 765702102109732900) (lf 1056893) (lf 1056893)))) (node (node (node (lf 9887652997286160605194) (lf 3326247) (lf 1107978974741020714) (lf 9887652997286160605194)) (node (lf 61026049777679) (lf 7822239225953552613400) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 8657715250) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835899593) (lf 1044913185855258638) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 47832447000599) (lf 3391829) (lf 909834884653596740) (lf 47832447000599)) (node (lf 101167217803412) (lf 7822194198753371848744) (lf 101167217803412) (lf 101167217803412)) (node (lf 16174948559) (lf 9076464691784659927048) (lf 16174948559) (lf 16174948559)) (node (lf 9372026984762365821102) (lf 891794094777843732) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 17044242358287) (lf 6420151563962208682000) (lf 1108016358136594514) (lf 17044242358287)) (node (lf 4094124085) (lf 7822320301741961707564) (lf 4094124085) (lf 4094124085)) (node (lf 14564384981) (lf 9076842994153359736840) (lf 14564384981) (lf 14564384981)) (node (lf 1153058409375531192) (lf 8781559988681230073878) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 128105521160359) (lf 8855139800492854706200) (lf 128105521160359) (lf 128105521160359)) (node (lf 1026937276964864197) (lf 7896161326730020814902) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 14967070927) (lf 882782500563746828) (lf 14967070927) (lf 14967070927)) (node (lf 3326211) (lf 891802891676336164) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 1155209) (lf 3547567) (lf 909817292467552292) (lf 1155209)) (node (lf 8560118009301034123400) (lf 6346391613663047041048) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1468220762355195910) (lf 9371900862525073948744) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 14967038111) (lf 8781541968785162420236) (lf 14967038111) (lf 14967038111))) (node (node (lf 13758505101) (lf 3162411) (lf 9076843012845057409066) (lf 13758505101)) (node (lf 97318524477583) (lf 7822257240352062128152) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082829) (lf 10805477426) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789159081) (lf 1125977980355887118) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 100615985504407) (lf 3424599) (lf 1107993268392181828) (lf 100615985504407)) (node (lf 31339772698647) (lf 7822203205952626606120) (lf 31339772698647) (lf 31339772698647)) (node (lf 16174948553) (lf 675614716399370248) (lf 16174948553) (lf 16174948553)) (node (lf 111225898279995991999184976) (lf 1071938082557018132) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 105014032031895) (lf 7822104113566684741648) (lf 8781713156148537688168) (lf 105014032031895)) (node (lf 4094074909) (lf 9371846803936382615596) (lf 4094074909) (lf 4094074909)) (node (lf 16711885013) (lf 1125974681821544456) (lf 16711885013) (lf 16711885013)) (node (lf 68727731871803) (lf 82471157383190) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 2617368583) (lf 3457297) (lf 91267250143270) (lf 2617368583)) (node (lf 128654538801323) (lf 6641584554839210524696) (lf 128654538801323) (lf 128654538801323)) (node (lf 57729259970569) (lf 1071933684510367756) (lf 57729259970569) (lf 57729259970569)) (node (lf 1827037) (lf 9224416948942327840780) (lf 1827037) (lf 1827037))) (node (node (lf 81605370723245044522893318) (lf 3391797) (lf 909835981346619442) (lf 81605370723245044522893318)) (node (lf 1450033) (lf 6346391615862070296604) (lf 1450033) (lf 1450033)) (node (lf 52232104534087) (lf 1126010965704917025) (lf 52232104534087) (lf 52232104534087)) (node (lf 16846250155) (lf 1062927584633438222) (lf 16846250155) (lf 16846250155))) (node (node (lf 84122774184073) (lf 3342697) (lf 9076707920249398837318) (lf 84122774184073)) (node (lf 1107989974287311014) (lf 7822320299542938452008) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 102762089264516544363790356) (lf 747672310437429256) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1007735) (lf 8781559987581718446100) (lf 1007735) (lf 1007735))) (node (node (lf 1319069) (lf 7379409277394614468624) (lf 1319069) (lf 1319069)) (node (lf 4228341791) (lf 7527082325669036064814) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357961242) (lf 6272559594774731063308) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792886373586534460) (lf 84667898675226) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 10268844169) (lf 3162395) (lf 93463991697450) (lf 10268844169)) (node (lf 90673421238059478307602444) (lf 7822194189957278826520) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8560226109437932765320) (lf 81371645354004) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676901) (lf 7231799294908138962958) (lf 15906676901) (lf 15906676901))) (node (node (lf 82209907429036952849072140) (lf 3293509) (lf 130849266352178) (lf 82209907429036952849072140)) (node (lf 16174686381) (lf 9371756723147742019612) (lf 16174686381) (lf 16174686381)) (node (lf 131405532717255) (lf 630578720125583368) (lf 131405532717255) (lf 131405532717255)) (node (lf 9298240007368016167084) (lf 675621315750838292) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10404369013426501148682) (lf 3252619) (lf 1044946171204354122) (lf 10404369013426501148682)) (node (lf 12416639129) (lf 9371909852132142661672) (lf 12416639129) (lf 12416639129)) (node (lf 65426780905495) (lf 1071931485487251464) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827109511255) (lf 1125981278891311124) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10846928735012546469894) (lf 7527046280379342618640) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 17114325167) (lf 7527091336166825705524) (lf 17114325167) (lf 17114325167)) (node (lf 6241820749) (lf 738667308058443788) (lf 6241820749) (lf 6241820749)) (node (lf 115457138711704186097745982) (lf 1107970178648277018) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 2885804043) (lf 3178789) (lf 8707755008982864412714) (lf 2885804043)) (node (lf 8707709974640019669132) (lf 6862999526919656341528) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128657491853515) (lf 1125990074983677985) (lf 128657491853515) (lf 128657491853515)) (node (lf 62129453998121) (lf 765690005334343694) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1243022086335823893) (lf 3342667) (lf 135247850012722) (lf 1243022086335823893)) (node (lf 31339638464533) (lf 6862999530218191224862) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436465225) (lf 9076437670186895654920) (lf 5436465225) (lf 5436465225)) (node (lf 140203907735783) (lf 8560036929110215540756) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 86322065875085) (lf 3359103) (lf 9224480033421971603530) (lf 86322065875085)) (node (lf 138001394393259) (lf 8855247897879028072492) (lf 138001394393259) (lf 138001394393259)) (node (lf 1777753) (lf 8781559980984648679432) (lf 1777753) (lf 1777753)) (node (lf 1144050110474928310) (lf 82471157121046) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 57727112241161) (lf 7896161305839299887120) (lf 57727112241161) (lf 57727112241161)) (node (lf 9445588753034933305504) (lf 9371864822732938641460) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087639) (lf 891789696731332620) (lf 6376087639) (lf 6376087639)) (node (lf 2105593) (lf 1044925280483164196) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1220749) (lf 3293449) (lf 90167738777636) (lf 1220749)) (node (lf 25841543503883) (lf 7379409281792660979736) (lf 25841543503883) (lf 25841543503883)) (node (lf 1035945575865450695) (lf 74770146402312) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 778333) (lf 8560199054298754662412) (lf 778333) (lf 778333))) (node (node (lf 13758603405) (lf 3326251) (lf 1071950177588068394) (lf 13758603405)) (node (lf 131403384971431) (lf 7822320290746845429784) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306960629963) (lf 107757643005985) (lf 130306960629963) (lf 130306960629963)) (node (lf 8855486620552901755048) (lf 8560172033800502018062) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 100066162573463) (lf 3539291) (lf 9076843027138708570180) (lf 100066162573463)) (node (lf 65424633258023) (lf 7379508369780556333096) (lf 65424633258023) (lf 65424633258023)) (node (lf 50033618231379) (lf 693629112761401352) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507192107241) (lf 7305793440084505690132) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 105014031999119) (lf 9150269686876188377104) (lf 1108013059601760360) (lf 105014031999119)) (node (lf 12685107381) (lf 8855355984270085161004) (lf 12685107381) (lf 12685107381)) (node (lf 16711884953) (lf 6272532573176966791180) (lf 16711884953) (lf 16711884953)) (node (lf 140204713140443) (lf 1071939182471790614) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 4765048839) (lf 3277077) (lf 8560172046994641551398) (lf 4765048839)) (node (lf 26941055131685) (lf 7527028270378879615000) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614661) (lf 1062927584633036814) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810641) (lf 9076870017950147264524) (lf 1810641) (lf 1810641))) (node (node (lf 113811198828687) (lf 3522875) (lf 1071965570347876402) (lf 113811198828687)) (node (lf 7583703087) (lf 6420241642551826022428) (lf 7583703087) (lf 7583703087)) (node (lf 61028197556239) (lf 7785300001) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727060930605) (lf 1125977980356149262) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 119309428007063) (lf 3342701) (lf 108859436449862) (lf 119309428007063)) (node (lf 1107989974220062870) (lf 9371846801737359360040) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 990910679573102740) (lf 7305676339897124077576) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1007667) (lf 1071938082557280276) (lf 1007667) (lf 1007667))) (node (node (lf 29140078370853) (lf 8043492064049366286352) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341879) (lf 8043591159733843034158) (lf 8523341879) (lf 8523341879)) (node (lf 138003542139035) (lf 666609716167868428) (lf 138003542139035) (lf 138003542139035)) (node (lf 139104127525053) (lf 84670180376602) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13490135177) (lf 3375389) (lf 93466273398826) (lf 13490135177)) (node (lf 103915460059301) (lf 9150359763266782461976) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663051) (lf 891797397272313882) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 9076473702282449567758) (lf 16577798375) (lf 16577798375))) (node (node (lf 97316511015049) (lf 3227975) (lf 1062977062656868402) (lf 97316511015049)) (node (lf 8855234388183685070992) (lf 6715371534432717832222) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 131406606491847) (lf 630578722407284744) (lf 131406606491847) (lf 131406606491847)) (node (lf 9298240007367613317292) (lf 693635711978651668) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 120409073901723) (lf 3449251) (lf 1107996566927065162) (lf 120409073901723)) (node (lf 16711622825) (lf 7600842279266732589100) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415303) (lf 882780299258789896) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 747680007018823702) (lf 7986667575) (lf 7986667575))) (node (node (lf 1324087980348203014) (lf 8855211853688846254096) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 466993) (lf 7600896326860307644468) (lf 466993) (lf 466993)) (node (lf 8389369885) (lf 747674507313201164) (lf 8389369885) (lf 8389369885)) (node (lf 140204578824383) (lf 7231871364596804927524) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 5033517067) (lf 3309861) (lf 8707773023381373927466) (lf 5033517067)) (node (lf 61026184060967) (lf 7822230218754297856024) (lf 61026184060967) (lf 61026184060967)) (node (lf 51132458688581) (lf 91267250044961) (lf 51132458688581) (lf 51132458688581)) (node (lf 1621357445551554600) (lf 8781415869095107444750) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 99516339658901) (lf 3359055) (lf 8560181070686570725444) (lf 99516339658901)) (node (lf 64324987297813) (lf 8043591150937750011934) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965261) (lf 6124985639985762959368) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735727) (lf 7305676346494193844244) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 121508719730837) (lf 3473791) (lf 1108013059601662034) (lf 121508719730837)) (node (lf 138001528610971) (lf 7527109346167288709164) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973401625) (lf 1062924286098554888) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955258445145505848) (lf 882787995840184342) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 89464347826477860678565896) (lf 6420169582758764707864) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 178125984563269) (lf 9371873829932193398836) (lf 178125984563269) (lf 178125984563269)) (node (lf 6376054863) (lf 1062926485121548300) (lf 6376054863) (lf 6376054863)) (node (lf 3195139) (lf 1107975676205875236) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1613973) (lf 3260685) (lf 1071946879053185060) (lf 1613973)) (node (lf 1342104577746755594) (lf 7895918115857467949080) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 126458200178887) (lf 666609719321985036) (lf 126458200178887) (lf 126458200178887)) (node (lf 761945) (lf 1062926485121810444) (lf 761945) (lf 761945))) (node (node (lf 1171471) (lf 3457325) (lf 909834881834975282) (lf 1171471)) (node (lf 131404458746023) (lf 9371864807339775852568) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707800064226900869260) (lf 909835981346619425) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960235) (lf 9076680867865308987406) (lf 16040960235) (lf 16040960235))) (node (node (lf 117659959279767) (lf 3440993) (lf 9076870048736472842308) (lf 117659959279767)) (node (lf 101717107859607) (lf 7896017203845363302440) (lf 101717107859607) (lf 101717107859607)) (node (lf 1522266157846528083) (lf 738665109035188232) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9445818464107210014928) (lf 8781532965983954173972) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 8191210140627843104910) (lf 6198808649475800924176) (lf 1108016358136643694) (lf 8191210140627843104910)) (node (lf 12685058221) (lf 9371873825534146887724) (lf 12685058221) (lf 12685058221)) (node (lf 51133398212635) (lf 7453124193896525578252) (lf 51133398212635) (lf 51133398212635)) (node (lf 1144052860663447770) (lf 7305676349792728727578) (lf 1144052860663447770) (lf 1144052860663447770)))) (node (node (node (lf 22541666230281) (lf 3277079) (lf 1062940778772971558) (lf 22541666230281)) (node (lf 33538124898317) (lf 9371702677753190219800) (lf 33538124898317) (lf 33538124898317)) (node (lf 128107132035271) (lf 81372517908500) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892581) (lf 666610815679496206) (lf 1892581) (lf 1892581))) (node (node (lf 113261375897743) (lf 3440961) (lf 1044946171204288562) (lf 113261375897743)) (node (lf 7583703081) (lf 6641611578635998052380) (lf 7583703081) (lf 7583703081)) (node (lf 100948774286038799349235726) (lf 1071986461069115425) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1639378441399271468) (lf 9076870019049658892302) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 7969822190145161560200) (lf 3309935) (lf 1044943972986585158) (lf 7969822190145161560200)) (node (lf 3825639465) (lf 8043699242826365239336) (lf 3825639465) (lf 3825639465)) (node (lf 990910679573102740) (lf 765686711228645384) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8389566517) (lf 8781695095570539806740) (lf 8389566517) (lf 8389566517))) (node (node (lf 11611218085) (lf 6420223621556246741008) (lf 11611218085) (lf 11611218085)) (node (lf 12819325111) (lf 7527172397661583638574) (lf 12819325111) (lf 12819325111)) (node (lf 1126021967399051466) (lf 7231799293808627335180) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 9445872513899808129212) (lf 9224254827052323602458) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 110512261177481) (lf 3490077) (lf 882798990956462122) (lf 110512261177481)) (node (lf 130303739125901) (lf 6715398552731947221016) (lf 130303739125901) (lf 130303739125901)) (node (lf 12175256455500821782538) (lf 882795691481792545) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040911047) (lf 8781343811501069385742) (lf 16040911047) (lf 16040911047))) (node (node (lf 7674638256168252850316) (lf 3424585) (lf 1126027458379579442) (lf 7674638256168252850316)) (node (lf 3959873587) (lf 6420241643651337650206) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092566125297862) (lf 6124958618387998687240) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856700463) (lf 7231862348601457147924) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 119859250954395) (lf 3187075) (lf 1044946172009840714) (lf 119859250954395)) (node (lf 34638576115755) (lf 6715425585324827770924) (lf 34638576115755) (lf 34638576115755)) (node (lf 122609976533143) (lf 882780301540491272) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204444672183) (lf 765694407810039830) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1035927981531660455) (lf 7600869285471334072336) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1056817) (lf 7600959377255090946100) (lf 1056817) (lf 1056817)) (node (lf 14832853149) (lf 7231889365801174908940) (lf 14832853149) (lf 14832853149)) (node (lf 9445881521099197104318) (lf 747687705881919524) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 42333143965709) (lf 3227943) (lf 1062942977796227114) (lf 42333143965709)) (node (lf 61026049810447) (lf 7379517368183718068248) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928551710733) (lf 93466273333281) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803301) (lf 891790796242960398) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1237015) (lf 3227987) (lf 9076689904751377694788) (lf 1237015)) (node (lf 846777897163456660) (lf 7379472340983537303592) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 7583965201) (lf 8559955857719852957704) (lf 7583965201) (lf 7583965201)) (node (lf 9372026984762366017742) (lf 8707628896098669903892) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 8117414157133615939724) (lf 5829855753602429288464) (lf 1108015258624950354) (lf 8117414157133615939724)) (node (lf 1126003273486385306) (lf 8855274919476792344620) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 8120901705) (lf 1125974681821265928) (lf 8120901705) (lf 8120901705)) (node (lf 1153058410315186360) (lf 891795197376643094) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 97318121824393) (lf 7600761203478323494936) (lf 97318121824393) (lf 97318121824393)) (node (lf 15369576645) (lf 9371909858729212428340) (lf 15369576645) (lf 15369576645)) (node (lf 6375989279) (lf 1125976880844259340) (lf 6375989279) (lf 6375989279)) (node (lf 3260675) (lf 8560172045895129923620) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1543577607) (lf 3244303) (lf 882796790993535014) (lf 1543577607)) (node (lf 129205167038635) (lf 9297870665461944008728) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729259987013) (lf 891789696731193356) (lf 57729259987013) (lf 57729259987013)) (node (lf 1056857) (lf 1125976880844521484) (lf 1056857) (lf 1056857))) (node (node (lf 43433863667727) (lf 3522863) (lf 1071964470836232242) (lf 43433863667727)) (node (lf 8781442908838841073806) (lf 7896161310237346398232) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1695823) (lf 111056177938465) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 891790799330131982) (lf 16846282987) (lf 16846282987))) (node (node (lf 84628054144109948558278664) (lf 3539297) (lf 8560199086184591867974) (lf 84628054144109948558278664)) (node (lf 135802505322663) (lf 7896044225443127574568) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327135158293) (lf 8560027915313891016712) (lf 64327135158293) (lf 64327135158293)) (node (lf 974965) (lf 7453376399873705295892) (lf 974965) (lf 974965))) (node (node (lf 270365) (lf 6346391609265000529936) (lf 270365) (lf 270365)) (node (lf 16980091053) (lf 9371909854331165917228) (lf 16980091053) (lf 16980091053)) (node (lf 50033349713947) (lf 8781289767206029213708) (lf 50033349713947) (lf 50033349713947)) (node (lf 1144052309766652090) (lf 765696606833295386) (lf 1144052309766652090) (lf 1144052309766652090)))) (node (node (node (lf 9740061028098951421958) (lf 3424537) (lf 1107976775718043686) (lf 9740061028098951421958)) (node (lf 59927477723173) (lf 6862963498122637312024) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595147913) (lf 909808493555621908) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 666610817961197582) (lf 15906709733) (lf 15906709733))) (node (node (lf 44531361898509) (lf 3547567) (lf 1107996566926999602) (lf 44531361898509)) (node (lf 11879702673) (lf 7527082315773431414812) (lf 11879702673) (lf 11879702673)) (node (lf 114912858300559) (lf 137447141703713) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104396091565) (lf 7231799298206673846292) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 50031738724379) (lf 3457393) (lf 9076861042636729712710) (lf 50031738724379)) (node (lf 8120639529) (lf 9371873823335123632168) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003847) (lf 909801896485994504) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329169461) (lf 1062930883705405460) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1368103) (lf 6420241635954756255760) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 7822338317239982850094) (lf 12819292335) (lf 12819292335)) (node (lf 1810525) (lf 7231817308207136849932) (lf 1810525) (lf 1810525)) (node (lf 69827243728991) (lf 84670180638746) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 1812045835) (lf 3440927) (lf 882798993238163498) (lf 1812045835)) (node (lf 130304812884109) (lf 7600842268271616311320) (lf 130304812884109) (lf 130304812884109)) (node (lf 120410416455883) (lf 1044925280483049505) (lf 120410416455883) (lf 120410416455883)) (node (lf 15503777959) (lf 738668411999256590) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004497941) (lf 3162443) (lf 1126029657402867762) (lf 29139004497941)) (node (lf 33538661834789) (lf 7822194193255813709854) (lf 33538661834789) (lf 33538661834789)) (node (lf 8781650092566125265038) (lf 7305550239107557474312) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503584177088541343790) (lf 738671710534139924) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 85835946946058649289785356) (lf 3416479) (lf 9076861044835752968266) (lf 85835946946058649289785356)) (node (lf 67623924883483) (lf 7600869300864496861228) (lf 67623924883483) (lf 67623924883483)) (node (lf 1108007568621101206) (lf 9076689871766028861448) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 140204310192311) (lf 82468875419670) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1384489) (lf 7600959357463881646096) (lf 1384489) (lf 1384489)) (node (lf 1564849) (lf 7600977391653600460852) (lf 1564849) (lf 1564849)) (node (lf 16980353229) (lf 8781415867995595816972) (lf 16980353229) (lf 16980353229)) (node (lf 1056889) (lf 882795691481907236) (lf 1056889) (lf 1056889)))) (node (node (node (lf 9887797112474236461066) (lf 3408169) (lf 1125993373518938154) (lf 9887797112474236461066)) (node (lf 91277957943850287122169870) (lf 9371765728147973521432) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947084) (lf 17247649842) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835899561) (lf 1062927584633176078) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 47832447049751) (lf 3424597) (lf 1044942872669470788) (lf 47832447049751)) (node (lf 103366241058964) (lf 7895981175048344272936) (lf 103366241058964) (lf 103366241058964)) (node (lf 14027448465) (lf 6124994647185017716744) (lf 14027448465) (lf 14027448465)) (node (lf 9372026984762097385646) (lf 909808493555761172) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 86441664369572614550798358) (lf 6641512492847125954576) (lf 1126030756914511954) (lf 86441664369572614550798358)) (node (lf 4094124077) (lf 7896107278036934131756) (lf 4094124077) (lf 4094124077)) (node (lf 14564384969) (lf 1062924286635638792) (lf 14564384969) (lf 14564384969)) (node (lf 2056315) (lf 9224281846451064619030) (lf 2056315) (lf 2056315))) (node (node (lf 128104447402121) (lf 9150287705672744402968) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630279) (lf 9371900852629469298742) (lf 1630279) (lf 1630279)) (node (lf 17114587355) (lf 7453376395475658784780) (lf 17114587355) (lf 17114587355)) (node (lf 3350935) (lf 8560181053094384680996) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 1220745) (lf 3358983) (lf 1044925280483426340) (lf 1220745)) (node (lf 8560118009301034107016) (lf 6420178589958019465240) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1468220762757849094) (lf 666607520298729480) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 17114587343) (lf 891789699818504204) (lf 17114587343) (lf 17114587343))) (node (node (lf 95118293082253) (lf 3195179) (lf 8781713122063677227050) (lf 95118293082253)) (node (lf 131403519221927) (lf 7896044216647034552344) (lf 131403519221927) (lf 131403519221927)) (node (lf 121509793849541) (lf 17247928370) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835670185) (lf 7305793436785970806798) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 118208171548823) (lf 3359067) (lf 1126007667170099268) (lf 118208171548823)) (node (lf 65424767508519) (lf 7895990182247599030312) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027399313) (lf 8559964864919107715080) (lf 14027399313) (lf 14027399313)) (node (lf 111225898279995991998988336) (lf 81371645493268) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 122606218076311) (lf 7895891089861657165840) (lf 1062977063193772136) (lf 122606218076311)) (node (lf 8389107765) (lf 7600977387255553949740) (lf 8389107765) (lf 8389107765)) (node (lf 14564368537) (lf 9224479997138087886856) (lf 14564368537) (lf 14564368537)) (node (lf 8523833403) (lf 1107967979624742934) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4764852231) (lf 3490065) (lf 1125991174495420454) (lf 4764852231)) (node (lf 128655344107691) (lf 6715371531134182948888) (lf 128655344107691) (lf 128655344107691)) (node (lf 99135164195684672269221896) (lf 738668406630522894) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1827033) (lf 8781713105571002810380) (lf 1827033) (lf 1827033))) (node (node (lf 96217938927759) (lf 3424565) (lf 108857154650162) (lf 96217938927759)) (node (lf 3288719405) (lf 6641539521041959993372) (lf 3288719405) (lf 3288719405)) (node (lf 61028197556295) (lf 129749620506657) (lf 61028197556295) (lf 61028197556295)) (node (lf 15772246187) (lf 1071934784022396942) (lf 15772246187) (lf 15772246187))) (node (node (lf 119307280507029) (lf 3178861) (lf 1044943972181098566) (lf 119307280507029)) (node (lf 1107989974287310998) (lf 7896107275837910876200) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 102762974726248130400632852) (lf 747672312719130632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974931) (lf 909808496374530068) (lf 974931) (lf 974931))) (node (node (lf 1319065) (lf 7526983229984559317008) (lf 1319065) (lf 1319065)) (node (lf 8523341883) (lf 7600869301964008489006) (lf 8523341883) (lf 8523341883)) (node (lf 104576584825608357357895706) (lf 666609714020384780) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067180253) (lf 1044919782925025306) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 11342585993) (lf 3244315) (lf 1044928579018047530) (lf 11342585993)) (node (lf 97318390292645) (lf 7895981166252251250712) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262138234951729288) (lf 738672804677034006) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15369543845) (lf 675618014934253582) (lf 15369543845) (lf 15369543845))) (node (node (lf 82209907429036952849072136) (lf 3342661) (lf 7785300018) (lf 82209907429036952849072136)) (node (lf 11879653521) (lf 7822239228152575868956) (lf 11879653521) (lf 11879653521)) (node (lf 113813078204559) (lf 8559919828922833928200) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855504637150434525356) (lf 9076473705580984451092) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 102815008792731) (lf 3375481) (lf 1062960569982271562) (lf 102815008792731)) (node (lf 16711622839) (lf 6641611587432091074604) (lf 16711622839) (lf 16711622839)) (node (lf 103366625961301253300994070) (lf 74774575726600) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69827109511223) (lf 693636809342795798) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1324087980348211239) (lf 7822194185559232315408) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 17114325151) (lf 7896026217641687826484) (lf 17114325151) (lf 17114325151)) (node (lf 8389369941) (lf 7305649320498383061004) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711701987074490430) (lf 1125984577426194458) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 5033287691) (lf 3195173) (lf 891806192492920874) (lf 5033287691)) (node (lf 8707709976289488437388) (lf 7379508360984463310872) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128657491869899) (lf 882796790993436705) (lf 128657491869899) (lf 128657491869899)) (node (lf 66527500509225) (lf 7231889366900686536718) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1243039678521868309) (lf 3391821) (lf 137447141703730) (lf 1243039678521868309)) (node (lf 64325255864357) (lf 7527082316872943042590) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583965263) (lf 9224011622776840503304) (lf 7583965263) (lf 7583965263)) (node (lf 132507192058063) (lf 747678909788897300) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 103914386186389) (lf 3383707) (lf 1062977062656868434) (lf 103914386186389)) (node (lf 138001394393243) (lf 9150395803058917769260) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973401685) (lf 909801899304763400) (lf 5973401685) (lf 5973401685)) (node (lf 2039929) (lf 1107967979624480790) (lf 2039929) (lf 2039929))) (node (node (lf 57727112224777) (lf 5829873772398985314328) (lf 57727112224777) (lf 57727112224777)) (node (lf 1613893) (lf 7822347327737772490804) (lf 1613893) (lf 1613893)) (node (lf 6376087631) (lf 909804095509250060) (lf 6376087631) (lf 6376087631)) (node (lf 2105585) (lf 1062939679261081636) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 1351821) (lf 3326217) (lf 1107975676206137380) (lf 1351821)) (node (lf 32438613270539) (lf 7526983234382605828120) (lf 32438613270539) (lf 32438613270539)) (node (lf 117661570236615) (lf 74775448141832) (lf 117661570236615) (lf 117661570236615)) (node (lf 778329) (lf 909804098328018956) (lf 778329) (lf 778329))) (node (node (lf 13758734477) (lf 3375405) (lf 9076870034442821681194) (lf 13758734477)) (node (lf 105015105904783) (lf 9371846792941266337816) (lf 105015105904783) (lf 105015105904783)) (node (lf 121509793849485) (lf 1044942872669356065) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150634525732254580904) (lf 8707745986390446866446) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 117658348617879) (lf 3318163) (lf 8781713136357328388164) (lf 117658348617879)) (node (lf 65424633258007) (lf 7527082322370501181480) (lf 65424633258007) (lf 65424633258007)) (node (lf 5839167571) (lf 693629114908885000) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107185) (lf 882786896328556564) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7010483411371519295630) (lf 9297843639466133225488) (lf 9224480049914646020200) (lf 7010483411371519295630)) (node (lf 12685107373) (lf 9371864818334892130348) (lf 12685107373) (lf 12685107373)) (node (lf 9150562459341049888920) (lf 639588116256112652) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 140204713140411) (lf 9076870023447705403414) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 79187223900077411688054791) (lf 3293461) (lf 8781532975879558823974) (lf 79187223900077411688054791)) (node (lf 33538124898341) (lf 7600815246673852039192) (lf 33538124898341) (lf 33538124898341)) (node (lf 119310502125765) (lf 1125977980355747854) (lf 119310502125765) (lf 119310502125765)) (node (lf 1777873) (lf 1107962482066882572) (lf 1777873) (lf 1777873))) (node (node (lf 95668115996815) (lf 3350935) (lf 108859436351538) (lf 95668115996815)) (node (lf 3288703017) (lf 6641602571436743295004) (lf 3288703017) (lf 3288703017)) (node (lf 52232104501263) (lf 10805477458) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129722466349) (lf 1044913186661007374) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 6789122479188201341064) (lf 3211631) (lf 1107994367903809606) (lf 6789122479188201341064)) (node (lf 3825655861) (lf 7600977385056530694184) (lf 3825655861) (lf 3825655861)) (node (lf 120960776315028) (lf 765686708946944008) (lf 120960776315028) (lf 120960776315028)) (node (lf 679987) (lf 81371645755412) (lf 679987) (lf 679987))) (node (node (lf 160531650773029) (lf 8855148803294062952464) (lf 160531650773029) (lf 160531650773029)) (node (lf 4228243487) (lf 9371756733043346669614) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356811) (lf 666609718449569804) (lf 138003676356811) (lf 138003676356811)) (node (lf 1153060609606910172) (lf 1107970178647736346) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 13490266249) (lf 3391773) (lf 1107978974740758570) (lf 13490266249)) (node (lf 130303739125925) (lf 9297933715856727310360) (lf 130303739125925) (lf 130303739125925)) (node (lf 50033081294923) (lf 909811795781828634) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638257863) (lf 693632411296284686) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697059465) (lf 3293511) (lf 1071984262045827122) (lf 114908697059465)) (node (lf 32439284441139) (lf 7527028273677414498334) (lf 32439284441139) (lf 32439284441139)) (node (lf 122609439662223) (lf 9076428662987640897544) (lf 122609439662223) (lf 122609439662223)) (node (lf 1957999) (lf 8707556838504631844884) (lf 1957999) (lf 1957999))) (node (node (lf 102265185861787) (lf 3473785) (lf 1126010965704982602) (lf 102265185861787)) (node (lf 16711622809) (lf 7822203208151649861676) (lf 16711622809) (lf 16711622809)) (node (lf 119311441649815) (lf 8560172030501967134728) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826975031351) (lf 765694403380854806) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100617059377319) (lf 9150359758868735950864) (lf 100617059377319) (lf 100617059377319)) (node (lf 466977) (lf 7822257255745224917044) (lf 466977) (lf 466977)) (node (lf 14832853205) (lf 747674509460684812) (lf 14832853205) (lf 14832853205)) (node (lf 140204310388927) (lf 7305658340891777351716) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1155085) (lf 3326245) (lf 909820591002435626) (lf 1155085)) (node (lf 34637770743847) (lf 7896017195049270280216) (lf 34637770743847) (lf 34637770743847)) (node (lf 59928551710789) (lf 93461844148257) (lf 59928551710789) (lf 59928551710789)) (node (lf 1621361843598065704) (lf 765690009763528718) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 117108525703317) (lf 3490127) (lf 8707755023276515573828) (lf 117108525703317)) (node (lf 93089501971846011145191444) (lf 7822239229252087496734) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436448785) (lf 6272559592575707807752) (lf 5436448785) (lf 5436448785)) (node (lf 132507191861423) (lf 7453250299084138692628) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 6936696433977169445004) (lf 3506559) (lf 1126027458379579474) (lf 6936696433977169445004)) (node (lf 138001260044443) (lf 7600896322462261133356) (lf 138001260044443) (lf 138001260044443)) (node (lf 5973385289) (lf 1071931485487513608) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955257345633878072) (lf 8781532967083465801750) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 97318121824421) (lf 6641530511643681980440) (lf 97318121824421) (lf 97318121824421)) (node (lf 178126521434181) (lf 7896161325630509187124) (lf 178126521434181) (lf 178126521434181)) (node (lf 8523604055) (lf 1071933684510507020) (lf 8523604055) (lf 8523604055)) (node (lf 3219847) (lf 1125990074983792676) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1613989) (lf 3293453) (lf 765703199473877030) (lf 1613989)) (node (lf 1342104577880973322) (lf 8043492068447412797464) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1646665) (lf 738667307118895116) (lf 1646665) (lf 1646665)) (node (lf 761937) (lf 1071933684510769164) (lf 761937) (lf 761937))) (node (node (lf 25840603766799) (lf 3506477) (lf 107757643006002) (lf 25840603766799)) (node (lf 131403384938639) (lf 7822347312344609701912) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 1044943972181000225) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846266603) (lf 891790797048430606) (lf 16846266603) (lf 16846266603))) (node (node (lf 1253401) (lf 3473761) (lf 1107993268392460356) (lf 1253401)) (node (lf 135802102669479) (lf 7527091329569755938856) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 7231862342004387381256) (lf 1744981) (lf 1744981)) (node (lf 9445818464107209818288) (lf 882786898610257940) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 8191210140627843072142) (lf 7379400270195359711248) (lf 1126030756914561134) (lf 8191210140627843072142)) (node (lf 12685058205) (lf 8043735273822407524396) (lf 12685058205) (lf 12685058205)) (node (lf 67626341195859) (lf 639588118403596300) (lf 67626341195859) (lf 67626341195859)) (node (lf 1144052860663447738) (lf 765696604551594010) (lf 1144052860663447738) (lf 1144052860663447738)))) (node (node (node (lf 40133852274697) (lf 3326231) (lf 1071947978161930278) (lf 40133852274697)) (node (lf 59926403964941) (lf 6420241640352802766872) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455614601) (lf 882786895388745748) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925349) (lf 8559955861018387841038) (lf 1925349) (lf 1925349))) (node (node (lf 1187857) (lf 3473729) (lf 1062960569982206002) (lf 1187857)) (node (lf 7583703057) (lf 7822203199355556839452) (lf 7583703057) (lf 7583703057)) (node (lf 100949364644900102929465358) (lf 129750157590561) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091627) (lf 1107963581578510350) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1269787) (lf 3342703) (lf 9076843028238220197958) (lf 1269787)) (node (lf 3825639449) (lf 9371864816135868874792) (lf 3825639449) (lf 3825639449)) (node (lf 1761367) (lf 9076563770976462258184) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 1044916485195890708) (lf 7852433461) (lf 7852433461))) (node (node (lf 12148088997) (lf 6862945479326081286160) (lf 12148088997) (lf 12148088997)) (node (lf 12819325103) (lf 7600959373956556062766) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253801626) (lf 675616915422625804) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1153060608667254972) (lf 909811794909413402) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 110512261243017) (lf 3522845) (lf 8560172049193664806954) (lf 110512261243017)) (node (lf 130304007577765) (lf 6862972505321892069400) (lf 130304007577765) (lf 130304007577765)) (node (lf 1486230763086635018) (lf 882795695575695396) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16040911015) (lf 738668407570071566) (lf 16040911015) (lf 16040911015))) (node (node (lf 7674638256168252850312) (lf 3457353) (lf 1071986461069115442) (lf 7674638256168252850312)) (node (lf 1378133375436881971) (lf 6641602572536254922782) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 8191291231262545068174) (lf 6272532570977943535624) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438094895) (lf 7305649324896429572116) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 119859250970779) (lf 3219847) (lf 9076843030437243453514) (lf 119859250970779)) (node (lf 32439015923739) (lf 6862999537914772619308) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804653068439) (lf 891787498513547272) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905775440087) (lf 882787994900512790) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 126455515512999) (lf 7822230214356251344912) (lf 126455515512999) (lf 126455515512999)) (node (lf 96718788214909369626001440) (lf 7822320306140008218676) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832804045) (lf 7305676342096147333132) (lf 14832804045) (lf 14832804045)) (node (lf 9445881518900173848766) (lf 765702099962249252) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 42334217707533) (lf 3260711) (lf 1071950177185185834) (lf 42334217707533)) (node (lf 34637770711055) (lf 7527091320773662916632) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928820162629) (lf 5503336481) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388489) (lf 909805195020877838) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 30238650343447) (lf 3342675) (lf 909834882371895364) (lf 30238650343447)) (node (lf 103366442524836) (lf 7527046293573482151976) (lf 103366442524836) (lf 103366442524836)) (node (lf 14027448525) (lf 8781316786604770230280) (lf 14027448525) (lf 14027448525)) (node (lf 9372026984762366017710) (lf 765693308298412052) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8117414157133615890572) (lf 6198790635077291409424) (lf 1126029657402867794) (lf 8117414157133615890572)) (node (lf 1126004372998013082) (lf 7527172396562072010796) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973286937) (lf 8781695088973470040072) (lf 5973286937) (lf 5973286937)) (node (lf 1153058410315055288) (lf 909809593604456470) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 128104984289447) (lf 7895909108658213191704) (lf 128104984289447) (lf 128104984289447)) (node (lf 15369609413) (lf 7822320307239519846454) (lf 15369609413) (lf 15369609413)) (node (lf 8523603999) (lf 882782498282045452) (lf 8523603999) (lf 8523603999)) (node (lf 3293443) (lf 8781532974780047196196) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 2617319431) (lf 3293455) (lf 91264968441894) (lf 2617319431)) (node (lf 129205167055019) (lf 9371657641756916432920) (lf 129205167055019) (lf 129205167055019)) (node (lf 40136939708425) (lf 76974471659532) (lf 40136939708425) (lf 40136939708425)) (node (lf 729121) (lf 8781695091172493295628) (lf 729121) (lf 729121))) (node (node (lf 81604190059559036492267526) (lf 3162419) (lf 107759924707378) (lf 81604190059559036492267526)) (node (lf 8781505959783715651726) (lf 9150539907251877609496) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535523139655) (lf 111059332120650) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943819) (lf 909805195557945358) (lf 16040943819) (lf 16040943819))) (node (node (lf 84628054252200188107210772) (lf 3178857) (lf 8707773038774536716358) (lf 84628054252200188107210772)) (node (lf 135802505322647) (lf 9371783751342576058408) (lf 135802505322647) (lf 135802505322647)) (node (lf 48933972254741) (lf 738665113464373256) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007733) (lf 891794095583313940) (lf 1007733) (lf 1007733))) (node (node (lf 270361) (lf 6420178585559972954128) (lf 270361) (lf 270361)) (node (lf 16980091037) (lf 8855419034664868462636) (lf 16980091037) (lf 16980091037)) (node (lf 67626072694811) (lf 639588120685297676) (lf 67626072694811) (lf 67626072694811)) (node (lf 2072701) (lf 882790193923768346) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9740205143287027277830) (lf 3473689) (lf 882798990016790570) (lf 9740205143287027277830)) (node (lf 59926403915789) (lf 7379472332187444281368) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906181) (lf 81369363652628) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241477) (lf 9076464695083194810382) (lf 15638241477) (lf 15638241477))) (node (node (lf 26939175837705) (lf 3178821) (lf 1126010965704917042) (lf 26939175837705)) (node (lf 16174686383) (lf 7600869292068403839004) (lf 16174686383) (lf 16174686383)) (node (lf 131405666967751) (lf 6272523563778688778248) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104127590605) (lf 675621313469136916) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 50031738740763) (lf 3482023) (lf 1071965570750857286) (lf 50031738740763)) (node (lf 8120639513) (lf 7896161319033439420456) (lf 8120639513) (lf 8120639513)) (node (lf 47834326425623) (lf 74772294025224) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 1071938082960162836) (lf 2023543) (lf 2023543))) (node (node (lf 30239724216359) (lf 6641602564839673528336) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292319) (lf 7822347324439237607470) (lf 12819292319) (lf 12819292319)) (node (lf 6241869909) (lf 693631313932140556) (lf 6241869909) (lf 6241869909)) (node (lf 69827243663455) (lf 1107970178647998490) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 2885787659) (lf 3473695) (lf 9076680883258471776298) (lf 2885787659)) (node (lf 6936768500368374268044) (lf 7822203197156533583896) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1053962173398221003) (lf 1062939679260966945) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1908841) (lf 747675606824828942) (lf 1908841) (lf 1908841))) (node (node (lf 46731190542357) (lf 3195211) (lf 130849669234738) (lf 46731190542357)) (node (lf 29140480991253) (lf 8043555122140730982430) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092016033906830) (lf 639585919380340744) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1648386740299874350) (lf 747678905359712276) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 85837127663781805736280084) (lf 3441021) (lf 1071967769774112842) (lf 85837127663781805736280084)) (node (lf 94905178124558541550665754) (lf 7822230229749414133804) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108004270018969750) (lf 909801897023062024) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1144050661371723990) (lf 1044917583901769750) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 31338833174565) (lf 7822320286348798918672) (lf 31338833174565) (lf 31338833174565)) (node (lf 1548473) (lf 7822338320538517733428) (lf 1548473) (lf 1548473)) (node (lf 14832738461) (lf 765688910251900940) (lf 14832738461) (lf 14832738461)) (node (lf 1056881) (lf 891802890870865956) (lf 1056881) (lf 1056881)))) (node (node (node (lf 9887797121270329483274) (lf 3424553) (lf 8707908131370195288106) (lf 9887797121270329483274)) (node (lf 91277957943850287122137102) (lf 7379535382582227583000) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114897932) (lf 127550328553505) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108474212521) (lf 1071934784022134798) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10256632915856673923078) (lf 3473749) (lf 1062957271447388228) (lf 10256632915856673923078)) (node (lf 846777897163456660) (lf 7379481348182792060968) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14027432137) (lf 675614714251886600) (lf 14027432137) (lf 14027432137)) (node (lf 9372022478413690945710) (lf 81369363791892) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 86441664369572614550798350) (lf 6862873421732043227152) (lf 135247850012754) (lf 86441664369572614550798350)) (node (lf 4094124061) (lf 8043681230626878980140) (lf 4094124061) (lf 4094124061)) (node (lf 16711885015) (lf 1071931485890396168) (lf 16711885015) (lf 16711885015)) (node (lf 69827377979483) (lf 1044917583902031894) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8560118009301034123428) (lf 9297861658262689251352) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 47834058006599) (lf 7822338331533634011208) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070879) (lf 891789697536802828) (lf 14967070879) (lf 14967070879)) (node (lf 3449251) (lf 8707755005684329529380) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p35896 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x470c22d47f58fea000a980c28b03b54a269448402903f243c40f52ff8a8a101a97ec1e503954bee8d48886a5f3020c13352efa5de2332498c94512614bde65988c0a5eb01ac2d0845aa5e7056c03d52f1839a1fde00187f710f14b7e01692dea5df251449886dea35701b48d552ed8a7e00ac97252eb800e0bfa974c18302294b9e0c18156a5cb101c465c0031196255c3f647bb8f761b7a971c183016924be4ab892ea5c3127422d52dfa3ee073296ec537080d15860858560a44f01b491352db846e2e3296cc41d07d94b5e0bd802323a7029440ec00323a6207246dc19d01be0cec0914843824610a446d884281e303c41cd92c88c631f7c15a86650e1505de318862b072e05da96ac2c301a9111e28482cb01ad1116222862f088d4b4e1cf87b4a5a300140038170a59f13fc2e886328e131f7c38452cd8a0e0352965c2ad0e0d4b260d28176a58f0b0c131410982120d1495c52c58c4a18a424b52c38afa180427c8632a5831a5437f447f87d213ac23f529b8c464a6c0c052998ade0fa4213437f833a0dfc09e815e90c705f42d2929910c54afe2b680f9023d4af60d080750b96058a3d2c7db0b8e1cf43d252bb85c20bb477d4825867e15e43118825023d4ae62c0813090f721ec0e552b781b614ba95ac28b0451213e42783ee91b722f446d52b381be172494b48279236209a958c2b709ea03124b1c96310ab246c42a52af8c9e112a956c6a70c7520164028862a557483438552a986ba0852366c19d0d994a9e2b8819d067e037c366c1230d9a057a952c6412547193431d4881927e220294bc19f252d22d61eb8121116a20f64a6883ca54322d41eb5243a4860f5a932d26507ad208e41e894d10454a7e0ce813b0bd6491692281609083246c420529d855a1c2a941c73925054a6e42c8910904b20f44a68914900320044125299900a243242cc96710b149e693c88fca52f048c3668162a52b04940885293a3fe0fba948d28d07d94a3e1f8928da3fe06c2414c805105124f61f6884fa3fe06ba366c84f12ba20ea364c80112791a4e36686370d911a4634986350d21235e49f88d691072014441528b880a4a261f79287917e2322942c2b709ea1c2a941c3870f494a064a4895b92ba256a93fc3f124fb231c43281b2a4f7479c0e551ff90da231648788c490df21bc8ff83f0a4f325344af46fd900a210a37dc6fd0c721bea93bc06708ad49d632986f4a4e7195420a527183060542937c003008620243f449c588e208c405c89c4a3eb21c4404c955101121ee43d91f5080949b617681b2a4d71f843038632a4d3170c2f292628e9315ac3ee833307521d24933c3d70eda49963ff88b4a4c749140b149198c46246429452618fb216fc3c4925d8c4649743e1525f8c46484c92ec9651221496e0d28391076a0f924a5c3bd129549663978daca4af160c297471b8fce141438d525587e6175c24952538fce1c6a459c8b307ad49463978dbaa49f37043918dbaa49b1c0c36d524b88ba125a924cdaf0e46369a923c8051239252e0e7832285df0bcc39182ee8fff1ffc4a552458c46213c4ae8912a45b48b40ae5243916622464ae88909233244c47dc95d11f5200e40189190c45490631384d691d7246c475523f865e1d3c1eb9213116225964b38964a47b0bcc452c3d7114a2574459523b8b121de2423c945108d48e61ec82f8a46f197431d5235943a1ce450d48a7929a229a919c6a50c7548c631e863a825f069c097418f8346063a917c6970c7548b642a83d7100622e23e6c7cd0ded48ae1da8370a4531e6c3f185dd0f6d489e22b91c7042904ce0d38132a44b068c1dc818ea4471a7490f52218caa18ea90fc6530c75487643a921b928a207290cc6a708cd485e3e486530ec922a64b388a8a42b1a7431d47f3903a1fcc43a81c88f8f1f642f987c6a4271f643e3521192ba213a907c7df0e1248361eb893d127e22da905c623120e259c488490392ce240a476c96711d9249e4aa8926a413474444352078cb21d8a43bc877106b24cc41a48cf921e233a902d1d508b51fc63f88002a40701941388216a40307240d891e7a3b221c2446d1e70006474c42347fd8ffa22328ffc7fd118d47f644587f980061fde3fc87f6a357116c8e391aaa3f7470c20151f98ffa21ea8fbc87b080e47d63fe88d09037255c40d51f3919e243c43c51f182f20452470c94511c1222644481af0fe621a2432c7fd10dd1fae3f58865036547be11991ed836647ae8ec888491e722fc47951e9845646ce00191b3036520ae4aa882aa3cf056c0a151e588621a228f1c02d039547861398212a3bf009413d81cca3bb107420151db82b603aa44fc89f23b32554432481192aa2042450c9331141475e22c91d5800623848e9c9450fe1474665981c8a39f01b422c51cd91c6116a8e5c46f08b247268de83eca38f222c471c90f11c54716237845890e701ac22d47ef8fde21cc0e351c3a352237a8e0c459237f0fc48dec8dd117f255445f51bb819602ca8dcc0290626072a8dbc1b1236b000c8d9c86512aa1fa28d8c06b047e11d48d7c15b010146b623783f0a35701a410b51a992ae232a8d3c9451111469613991a1039a468e4438cb392ae21ca643c4a7080d31f663e872f0e42321a63eccb30e4631f28d0c06904e6085a8cfc02d0399467632d8760a33713c415a86650e11) (ReplayFast.packedGroup 6 0x47e449253ef86de4c0a9f6c6950c754d069a08456a7d708ac0d753e98d3618ea9f3c17b014949f693e83eca7cb0c9c0ec53e384321e5a9c1c1e327054f8613d802503914f7e03187f8a7bb1a6c12a8224a7b7222410a53d992b622da8e6d1cd11154f5e0368456a7ab0dbc114530b80b64c2a94ec05b25394f4e3fb81caa7a347640d753cf8d9225b29e6c6990922118a9e5c05f04254f2601093aea78f10741f693c5a50e100a9e1c6450c754f0634a86f4a77f1a6423153bd8de61f5a9ddc3470ef14ee60d089111172200441e80c7079a048a9dbc0ad27654ed615f8716a7670f0c0ca53b180ae0d2c09a53af9196100a9d6c4170d194eae15e80d8a753129c22b53a78c0e13529d2c95b11654e8e2c8815902a94e868fe8214a73f192c31d539d8582098a9cdc49d0dfd4e660119366a72f064c05a53958caa10429c9cdad0a4638623e6c69d052a1f323b4c7690cdd4e462c891cea71f47f4109538d8a02494a9c5c47508de378a773c5191dcd4e2600188bf23594e1e2c38130a6f719449bd53859ce6107c66c53838052072a9c0c53d26614dfe27d8410a6fb007c3fd537b83e6075a9bcc8e108b14dde99292d4a6eb056404053738a4646b29b8c23700fd4d069a088e4a6df115c35786daa6db1ff449b536b8c9e10c495853698c9e104272cc0211cb14d9e3f8935511c24bfa9b2c4bf26794d8e8da81aea6c30ef414f535f8f3a1e541c987b6a6bb0d1c3bb432d90d2469c10a4329865a0f6c194535b827e0292431c5eb10c54d6699283f0a5ff105c97f5357a3b24ce29a9c65126a54d5699283eca6a707ec18a81d8a6a300743fa4e59803639629a7c4fb0e2d4d36381866ca69707dc0eb5349903e222a9a3c819118d4d1620a8413093a105c9a1d1c908ad4d063fe8212a67f0cfc45d533d885a104299dc64f0862104299cc1e1035d4cde13a8212a65f193c997533588ae1b5435953338ffe25aa188c271004a0732183c311060e22ea998c02d08094cbe2188412a65b0d34995c57f0eed4ca631f863aa64f46f422b5325917e000a991c23303654c861388212a63f498c3e2479f86a61e7a98ec88b04254c6e41a87f4a633006c3fc531786860c9a1b6c36706da0f9298ac5e1073e4b22989c35304294c464a4895b0f414c3e0f781d6a61b11bc1f6530b817201fa984c23325a14c1e0158404a5c313ec97052ffa4c21042970c2c924a54b56237851b07e14b4e62a88baa5a3079c0d752cd855a4a82965c01d0ff14afe40b888aa5730a5c0eb52a783b6076413481dd254d4ace1348212a563127420852a79112084a94fc1f503ad4a7600d80b90fe2204c03f52999186245c35a5283842649a60ee826903ad498e401896ea4c3127422b523f8fda46a4202495d804e257291dc16502a948b623a845692cf1bfc2c892e092bb12a420349578d9224424aac3ad247d210e2bb884290c7066c431494d833a498a4a5c19d245925160ce9268927f0e9c9304825833e2092499c5c3253d24a61a1894a924300ac97f491f8ae64aca48ec5c9254d236e2b988da92371f7c965490f89d64a62485c19f257d11fe2e2847e917b1f7494147db8fbe4a723b7c7dd0edd1db63ee876c82c306740b0415f833a057a0aec19d02b9058e0ce81628f871f643e147c58fb21f123e0c7d90f81030e0d080c28ed71f743b540c983420322062c1a101891c163ef87048e171f7c3854123833e048a08ec19f0239047e0cf811e8243067c09047a18fb61e823d1c7db0f451c1e3ef8706915b22f4456489d917a227242bc8bd10ad23be48d890a91b3246c47748af92362362430c91b10c11fee45787fa906f22bc41b4831915e20c240cc8af1031203e457880e9097243c425482f921e20ba40bc90f102d2036487880c91d324fc4744895927e2252482c94d120923f64a688fc91ab253446a490992ba2422473c95d11cd00be4b3802e920f259c483484992662122416c9331059245e4a2892890272514409491592ae2482405c9571015244e4aa891e8c4724743114911922e188a45cc9150c4522de4898622900f244431143d791720f5a3f4c8b707ad00be403802e80071fa400147fb8ff6000a3f6c7ed000505f60cd817c82ff066c0bf40c78342031a0c0c19b030118c62788630834b069496840f1811603c23f2c7e524751f8e3f192d2a50b06a496a525583524b320d3c1a725711e961c387a4a48f0684958437f8b860dfa8cdc7df25091f9e27f925481b306a406c40d38352034a06bc1a901ad05ce0d2817281ab06a406a4171834a05c20b7c1a502dd05d60d28174832f068c0cb41938346064a38cc7e70e311c5e3f387168e2b1f9c38a47e18fbe466a09ac1a7026904c60d381308f6f1f8c3db477b8fca1dea3ebc7e10fad1de63f287788eef1f943bb47758fca1dd23b9c7e50ee506460d18190832b068c0ca47d58fc21f523e9c7e10fa51f463f087d08f6b1f8c3da47b38fc61eca3d8c7e30f611ebe3f187ae888f06a42234109834e042243fc94d10fd1e7e3cf879a91770f5c3119247117522c61eb835f115222c28c1c8b107ad43a61eb88bd1175137e32a84d10829136626c84df21d21cbc8c144df8e561cb486444d98e4e1ca439290ca8547137c31484d8853b0a741ee82a2a5af018c96b489992ce2262982d1a910cd21ee016887aa6071a6c12a8226a387)) (q (ReplayFast.packedGroup 6 0x1a54386864b0ded55fe34a939eaafb1adc31d533f8af24cfaabdc699092211925b5c03716d555e68fe93caaa1b0ceca865577895a09d49a05267867e15e4933557581b6057aab9c95b0f4555c63db879aaadf25443b75311a6221dbaab6c6a50f3555ae351863a8a4b14a43908524aa1b00d4159950d0245152645c89050a91501e3ee833f0af2501c3b655698d06494aab3d53b005a2344201556584b60ddaab1c2b904cd3b76ab18edd0a363fe2ab1c5190a3a3b52ab0c44b0a0a13fc349555f846206baa6cd53729b14c86032932098d317e42ad4c11833a068402f807a981731a460881e3181531a60f081e718d1557614581d6aab71a8437c555984ea1b6aaabc5d9073e03bc96455558292554e2ea8174aaa3042c3028192aa9f15a42f68622aa9b035400280d6aa971a9c2315549812252d2aa3c2c301b1551603187faaa87122423255418d420a44114553fa4e652249ca553d80d21feaa9dc02d0ff554e619094aaaa6f104c27c8414a3db47b410a5535873a0ae412f553388ca13dc233538980da4e22a98c42503ce4b44336952f922a219aa96c6e709f61c62a95c433082554a600d84ad2409549e472845aaa4b182c3e95523851e0a0c1ba52af8c4e18a420a92af081d5486351935eaa3f20b4435551da77e17ec232551b8c9a4ca2a65c6a706d6532c3ce55198c9e10c431f868caa2f07cc3465515847e06ba93ac9bb006e28c2642c7c924e906a63908c84834706a40d19513898e02c2a88d1e7035d543e0af817d10b22132a86c83d2541542e2fb83b302fd54261c587a0aa0f2024001550587460f5aa81c8bf23b20fbc07081b0aa0307e402c94ff868a0762a66c4fd299953f60c192e729f7053ca7cc5d52591099621e841084c309841f08264a73f18f49cf54f7804e12a497251dd896247722b1c2b709ea1c222afc823018d0ebe2b186270abd060604b83af030153d61a182bb039e0812a79c60b032d096e2c1857b0825095e12d825706e953c634c93c2a9df131c23154ed882a1be437d869d0eb94dfea57937f0e311c6e38d937f24a553ae4ad887ca9d30afca2c94af28a54ae632b92b8a9cf194434654e58cb618eaa71c69f0996118aa70c57f0ee5537e18d81daa9bb20c446354db89f61c52a6cc44b08255346a6894d7a9ae12b425890a4a9af42e425490aca9ab0f1c3058194836f06dc0eb52e18cae4b82a69c22704520934123828906e9534673f8e75094e39daa67c6530c9a5092a66c2bd01560352a65c6a7078a0eec11453bd878a4ef2a64c6ff298f0afc92954c58d4e118c90c94c388221054a44c5f92911530638186b2a97f11c41f654bd8c0a4eca9ecd3d90f4152ee1348224a9731a84112532788e24c9c1f854b786de0552a5ac5df259152ce21283eca96302e402054af8a0a1c62a56c5890ef552ae32b829703b552a6854841f2131529e2ac8110a94b07cc32881d8893313dc26d4495893218b424a54a38ec21d942bf877a901f203c46354a1883e0fb2a4fc34d0cfa081a9dec607277952761a5810ca93719740ed54998232010aa4bd4550cdd525620e83eea8df51bc95a549384520e3c112549185020b240eb548fa8ce089c35082a2a91b07f40eb548b8d42195c37f54898afa496aa43c4ad08b55216352948386de1e729eac6a5051a4f52a40c3470ef551fe129947d86ca089aa3dc8c311c249daa3cc6a109b5124e2e88492a8ef095498180930722052c0068172a8eb121c2178376a8e71a9ca38c65d045251be0eb8225076a0d0ca32546d84525194112546b877e042ca34c605032d519e3538226a8cb0b041c78374a8c7148c1f7546183ae074c31c83b50451517e0d481a328bb0a2c057542f8cb250baa2dc0650ff54d5e0f081c926ae21c2a2cc4fb0dde0afc38c5457883a19b42019455919e248aa29c65d0821514631c86350d961b14a27c5010e315136146865703b5512e2828714906f040c203883711a1512632987c90ebd4b8637b86ff25c2075aa23c0212352202c65993310086072c29b811706020442a22c46f27ad4be616192f8a7a70c2c9e9544381b2510615e8224a87f1a8c232535d8eb64d72a1ec6ad0e0d50ee2bf87788e730414098433986721ce43b5470785621c1a3aec60307821d743e954398d4e08a4112838f0586099a9dfc489277d50de16580d8a86b15f42c58110a86716340985431800e0014964542f8ab210529b8c19706420a8295fc23726e24afc9e5542d8b1a1deaa15c641037550a614693dca84f192c38686f8a59f1c3436352318d2e48c2961c1fb18fb0c5c0ec436d98fa0db292dcc7d259d18ce63e92c287cb31f492d437798fa18ca1bacc7d07c90bf61ba83d906ed0bee17e83df05f5509638c8715057e508e1258224a8431d3c36f541f804e100aa0ec469093a118a946d28d07dd506e2638466a4bb17dc1d9925ca83320d407f4ad98bee0ecc45d4aa5954a2b7c09e8ad8a82f1a941b78226a82b491c4008852a8270cfc2bc876d0e125046364894ea81f23141f7540d8d4a4f528d5c5a106ba46aaa05c23726815026119846f1279501e3ff88b8a80b14641f7540380ca028aa00c9170d65207e40f886ca7ff4d2405253fd8916118a9fdc94712ca1f0a922c19d071201e492253f982fa201431153f783c607229fac2ed03614fce1f688bf11094d060369340a7e3) (q (ReplayFast.packedGroup 6 0x36ba724cf8b09963922b67d55f24d24f2ab66c1eb2d97220c4a156c988f24b62b63c51929295b1602e87f8ad87146477b56c180b61fe2b5fc28d2b3d028640d80a0ad7b1c8c83c56bb8e46442ab5cc72320b95ade38e90c8ad6b00840158d08ad6709a424e92d6ad6316cc3cd56af84f64b5ab56c5450205227e44f82d6ad571c8c8815631ac62440ab54c7231f495a9e8b996a58e46430ab51d1812d43431c38f90caa3031c8c3969180ad3f1c8c797569da0725a6e391901ead3316cc233569785be06c2b4ac2df2d2708cc034835723d94f1620f93c4ac930084b24569180424d52b47c23323d95a3616f91b2ad171cb4808516fa1821cb48b75689846621b44459283a50606bab43c41d11a2231cb42c403283a4b62b41c88b26415a0625892e4acff08cc99053df804e4f7ab3ed1110c7a442ab3dc1af29764fda991c2df264559e61859382acef076c1a181d6aceb0b1cb285673804e5512b38c72f2cdf1c84868566d8e423d92b35c7211e0d59a603193aeaccf0d5c10a56658e421cbc7d65663862e076ab30c7fb25ca231c28783f0acbf078c8f1565d83c64d32a37c6370c6a0a2ca379300acb71cbc6a056598e42351ab2bc7212cab1cbc6a353c5a78a5282b29c41d1a39101629e8404aca3075c0ed8343040d593e7f281e51f95593669c87231aa9592e39190c0ac9300ac67f56478e4640e2b22cd3f2c871c8c6b856419a3e1c8c68a563f8e5e58f639390a09fdb1c9c7f656178042585ab1dc72f1ce924f621281e712792f465e886b2ac730c840ec5637844e07641a9830105ad58d68968723214d58ce39790aeac631c8c84b562f80563d4ab16c51b05be4a3ab15cfe32c531c8c806551f85da1474a8f56278e421cbc7f55625ac3e588e73c96218e463aa2b0fc7210e5e3a02a8fc0e92a3e4fd2b0ec7211ab5586e3909122ac33107ca315287883e146c9435617883e100ab0ac52322e5584e3908f26ac231674ae09526ac1f1c846b3560d85da148c07494dda9ba0fc2a00d4011185582e010802b1a0924c636d893127ed582600e9607a36a4c22b02c2bd06e9580e28d81e7003a046421295a5101e010aafec0292bf9532631b86350f92532464248f387e223cc28a5601805610840f39498abff14fc0158406abfb09cc9c755fb8e4243caafcc5190a363c82afbd5a5003a4c92afac3c303254de69bc88c2a50f0fbc94393078a7e4c1aaf9ce930e423a2aaf8c53d080d57be312862b0ab557b61248226881309940fe81d703b24d7420455eb83c607846704485890a0ddc25d8462abd311bc9b355e789861212a3bc49128ee4f32af2c23300d246ca946c42503ce4a32ad8c02b0ff151de2fd942928ee18b426e53e5872a0e34a334ad983362b625e8c91710d12bb6982840283ef0f741f181f727c92b960a595e295870ed41ba4485890a56c255cc1db262e075a553c1fd03b104ee09d8ab9154e04f45764ab9827e2b0a09dcab917a204ec57255e3872205caaf0c79307261ecaaefc1db0576081aa4ec315293a07625e3cbc706e914d631286270a6957663e48794978f0c5c575c1f903b12b8e46383ee94c72f1c57180f914c529beaec8aeb01ee29baaeec3450261576607e80fb14112ba653680f915d1575e1e1819688131024aeb95d8abb70af406b55d5abaa38f416f8e80abb3102434884fb0dde1c5aaebc2bf0d2109762e987ae84b3097412c8374a8ef17eca14947709fa1372aeac2e105da38c2ae9c59d08b1574614681d6aa7f1314233953f08c5573e31a83210f92485c0ec87610aa219f41a6877aab9b09cc9fb55cb84e639a2ae4c4390a9e104a921d2430485571e15c82a0ab8b173c2eb846488a711bc22955c38b0a1dcaae0c06b0ff556fe20e9330ab7b045c02154bb845652eaaddc767289156e621e84128a67167403591d68a6314cc3158530ab6f0b8473755b5883e078494655b384a251f2ad8c48f06ed5686a448466a67f067c99f4ad98fb22b624aac7d912a9255e3ef8956916b067c45a52ab83424aaa933c19f24cd54360d0950ca9ef019ca7b53d380524f4a41bc02b106d4afe02f92bea6e30ef49b8525d83364972922c5cb2489210e0cf8842927f17a449f5407833e501aaa7c4e52a9d53b632a94eca8eb10b4a3a5471a8e2526a412c7dd1049563632595a0aa3b1224a8e51dd804e4772a67c639299d51861449460a887551ca215473a8e6526aaa1c5792b1954262e6950884071a64aa1420184060f8c1004c858d3a3212a13c695284d1ce61a28738a5871934961547f8d4a51faad7c2372795522e146948aab5b00b40e447cd8cae1f32ad5c6a708c955461df9550aa930e6caa455a98cba1052132c64f04c954961e39524a9e70f1ca7955a78cba104aa16c34f28594d762bf935ca86f1424a1b5433869e50ca9d8c58b276103c62ed80f08fc717843f155a5884a0fbaad1c4fd01a95686386868aa8fb1a94a3e4931926221d2acfc65b0642076aacec5750cc21db2acdc7b30c561deaaccc5d30f65565e0cf8337116519ce16486732a5956561568708ab270aec1de81cf0531564600280d4ab1f1edc91887b2ab1b0cfc3b6558b824614a447dc8fb107556262ac8412916b15e419f88b4a5570adc27a92aa92af13d44ab919aab0f1a5490f5585a3b620ac0014ac382722b0a9cfc697273d560e3259328ab03) (ReplayFast.packedGroup 6 0x61f60ee9696965710945954bd197a206ba932d2650ed561ee0d781c1042561e611582692dd561de390906eacf7078cb3d587590f2072ac39c273046601a410952ff918e239497f58718ab23e22c35d86b0fe95f5e03697d6ad070194b41578180c6008c0bd97810fe961be0ba80f2b0db1c9c870586b906a040abf9c5592fe561a639098678e5e4092c32c28d0d4251c2c31c72b21c561864028970ab431cac8284d9d80ba018c6ce41a38346131cad094ee9f5f393c7d7831323bd617e3908d9eb0bb1a94114585ba46634bac2cc7291ae5615e394916cb0ab5d0c85958538e521cb48cc585189a2099297fc46f00d64bfac27c3bb0fad61362ee849aa9db134414b94ed2955526600e9498b0970a2ca3844858d461212c24c01b2a89611e23c83f0aa7f1a7ca9f5845803a49be08c842524dd4d16237806b2689610e394917ab0836084c1b51a580524692c1fd07b307b1c7483c583b9c361c7470c507da0fa1c7c83c5837b06e4322c1ccf310e3a3cbac1bc71d218d60d63919178a34b0d5c18591a4b067148c8bf5831a2f660be38e9178b05b438438e90de9f631c947d8582ba29a1c748a55829a17a609e38e90bab04b42fc38f90bab04709cc978c02906164bc2c10c7290e4645fac0fc6592465607624e84692a95606e0129792b0331c9c8585817af0e429ac0ac2e32001604e3919122b0231674035846f2381603e39797d89eeb1c8c7ba580d8e4e3c22c05c22b282d60263938faeb00f1c9cc02c72121c9600e3938e82b0031c9c85e57ff8e424092bfec55909bd5fee28d95a52ff34df446357f783c60094be05683804a5a0ab7cc15b2df15fd631a85590ec55fcea6a8764afe31ca483d57ef8e5245fabf6c31515d558de0ee822b2c6d5fae3919724afd31c8c77b57e78c6a102432457e5884a00749aa57e38e3a3a0abf0c72321655f6ebed9078afbf1ca480757dd88e23852bedc72320895f66391912cafaf5f24b4454dd85da148ca6e57d58466084aa6ec47129b946f6a2291bd23595f4e6f496cf846211c4bdb886d11165b3abe8c5231de15f3e46a8850af9b01ac0349042a9331094a4c534daa5e4d32be5c1e72d2d5f2623797b6af8f11a41f657c584ea085a480c85712015f0e03197c18fee4f82bdfc4cf09820ddabdec553099e1052bddc1e710da5a5abdcc86d2f6f231447192ffa5fe0fb2bdac5b32af55ece3548648af63174c2db57af84e24fdabd6c72f21b15eae2a984cd08295ea62d98464978f0a045e357a78a32146c79346dd8f721b72bd2c15901e55e8e397975ca9074ef42d99482ac671c84b1957a18e5e42aabcfc72f2e1d365602e8d94af3b1c84826579b8e423a82bccc23f268d2f1e1448bc6af2f019c9bb534780ba11e40ad934707e15e563fb93f6ad071fe4b41579388f2016c9ac579180524d62bc7d40107e15e361ce8796abcf1c8471e4485abce16bc2d48484a6c700a49b1578b804609d49c7551183c609cca8857898e423eb2204c4092b715e1e39090aeaf0b134414b92b92f0659d6b3a80b2af07134414b92b9016601542085781909205128d0c3572341579e23395e708c95dfe2a6843b08255df61de8298a98753bc26381a329855dee26381a329895de60119544aeeb119cbba8462aeef08ccb33577588ba514ca4495a8aee710e4bb8c54d08255dbe11f929ca987530c233576d83ca0722bb5c7211e2d4716035859d23895da639090d8aba701acae957678e3a45d2bb2d0b70c7a42d2bb1c4750a655d7ebaf8fe2aec3148c9ac575f8e423faaa93c06b095259cca93575d8e4242eabadc72122a952063b294810ebd5d663e4939aabff57fc85d536383c64d8aaffc7212165470e8e195fe92631c0c49857578e424442baac8e912215d4e391970aacfb59f431f8643230d5d4625492d6ae9f1cbc87b574d8bda1522b33c0692ccd5d2e3918f84a60f107498357498e465c5aba3c7ff2a855d16391906eae871c8c8a557418e5e5a7ab9fc8fd0a4d5cf63918f26ae7741cc31e9074ae7341b431e906aae6f1cbcb5e51fba3f6115ab99c0272a8a5ccab9ac7fb2e6712a44729276ae6323949d454dda9ba476ab97c81710d93ede3918fb6ae5b0184b94572b80c24d62b94c41d26a95c9e3978e18ae4b1cbc8a557238e461cbc7de51e9a3d2505a7e0c05f00d236ea714ce2900ba3f02b90c7231ff15c7e3918f36ae3b230c8d395aeae3708dc10a56ad82f65ab2b8cc0631b7d5c5e806864522e55c56806864722055c4e806864122d54d1e9a38080ae23017c1188f2f05be47b41ab8fbcae1f436431e90d0ae1b017c11891b2ae135c248d9570ba2e6190c881570991165c1e1698214ae0b18240c952dd893a4b72b81c87123b25a5ab80c23f23655bfe709863f1bed5bf6881863f22d55bee8b5863d22e55be623c823f01015bb639796ecadef1f243ce56f5890e5482b79c72f2de31c8484f56ef83c6557ab76c7212c4e191c84f56eb83c65446a8893f6add318dca0b836f281a16ccab1839d0f355b9e17690d8adcb08c493656e38e5e5b6ab70c321254d5616176805d2b095b7e23c805d26b15b7602e87faadb71c846f856d982de0e44914c39b044d093632286370b66505c1b78465049a48a2b6bc29725c15b0e28d96c2adab146c28c8f3cada7146c28c8f369b5f146c28c8daeada31c8c6fd4f8b85be)))) (q (q (ReplayFast.packedGroup 6 0x1cfc50c86ed0fa122a61cd99128f030684195819b033e25d40cc891b033a279cc3a8a0b143e1e0434d9303044e324c1cd834706820d0c50d8a09140622a4c89819b033e0d1c1a096c09153067c0ce819b13ce0e6c3548a0b0c360f2c1e4877d06c228743cc88bd2aa6256409b88a886c3067c0ce819b13ce0e6c354862107a60f2c1e485e10d7a05d450c81370cc61c2c45583608f03067c0cd832b143e066448d819d13ce06844ba9875322e282c3c0822719260e6c1a38341325e1e5cc98c5e10f6d64be0cf819d0336279c3f196c1943a1dfcb6047818342066c0cf8975057a06744f386a50d42086c3f18a05143a1e0465c86b10d5a283c50c85030e2d645e11482210d36643e1cd98b98012645ac3ac19f033a066c4f383dd077a0ed41e08a07045261745058a1f0d361a843f18a1d0f0232ec36b86d314224d3c50c56c18f0232f2aabc6ab0f0a32e20a0c59d0281533e19183270cb6075a91ac2c32881324e1148227057a0e6c1ba432b9236001c1a2810919260efc39c81050c4e16340cb923500960caa91ac32331aa0c9a195c6390d4a1a84aae87d50ebe0caa649d23519254c6e284990e992f0ffc64b52358342066c0058009000a012c0228743133603c4aab85db133a26c4a1881a50ed60e44c5289a128ce12540d689a70d62317a649c1a10336002c0228c37135132360d0819b0bbe17544d389ad07d214346464c45835a318a61fd4cf065130de61b8c8d187e148c6564c37988a30dc28e8c92988b146428d8c44a4570094c3a8c75804a5b02637c3912455264e98d98b8923731bc3918c748eff067c0cd923514111dae1cb92c88e87067c0ce81a10336279c022899289db067c0ce89f913fe1dfc5004073805a078c20e93c728ae64bc201928909da232446891d9122647e40d8866f039607241c183330ae21cecab380731236253c3a1876a92370ac444a86c9048609cc48d592fa78e1abca2b592d80be1fb2561c341158564ae0129894b25309cc0e4530f8cb60a149875927852a537a8fad2fd03ca47d4a4c4a6f8c9e18ea531ca6f14c564962e785fd06ed648e0f081b13243479cad6591f8d4a1e72a48c6a10cae524437b5565aaca1372c8ec4fb0dde4ed2c8dc5d108ba16ea914c6a7044906de14081b691571b244555031a452053a773cee7205640c428e8ee09dcf646c7738ee2b237148c28d9038b2330ebc2ae857d0821645e161808704cd06de0f781b6ae0b02bcb8280b2b2230decc8859158bc205d2c89c5e10f6564363f185e127ba05d2123c5df02e906de123990d0c7218dc0db5911866a460ac87c2cb01a9643612382810449540e40481e12a06010ac85c3bd057e0dd2c84c11901d1632e31e98cab20f51249119217068e18fc3bd55d98d3a5762c82c4212791640e2e7857b0bf20ddac80c06108e211620b2c16502a1406682d827b203140de1388275206d5f4628c97d0b1ff1c9c6f058fd8e4e36828c5c727231563ee3908eb2b1f3016cc4b48278572209ac7bc27104f6412aa5dc1e1267252ec0e458f584625a0aa41d4832d3163cea9985df09355e16327865921092f1e32d8bc692ab17bc4aa56e98caa5e12a41c6a52905093612696e883ef19440fb49578342255a955c7df255549763ec925c88131974204589b8d32626abc1c6552f0562ee32d98baacc7196cb31577f8cb25dfabb9c64f2ee5563631e958caa3b1a64a8e55c98c9e5722adcc64f2b71562632c9588b1e30d4c0ab482782ae0f0c15040c5904e0312c77c0a50b2263b61a998eb82f2055ac74c59102ad639e14693178cae075a95ad3012aba4ad4c6a83b5262d5ec6bd887968e370b2438d584b808e5942a2fd45f30956396134985cb1c70e3c1b858e1a5ee5692be3c4172f8d637e21281e72961637603b8040b1ab196c145945f2cc66352c6dc1e3310d636621e868e836f06dc0dd546fa8be51ba553c651154d631e3528651318d635e8da9338b1ab557414598bb28d9634e2638414b1a3131c20858cf85c241bac4cd899275963361868310b1971c3434458c9883a59c2b08c06b094e5842c59c02d31654eb601691a91966100c9d695acb18f517c14592b52aba08941b581fb28c95a1620e967b119e2314b4258c586a66172bd4c6a32f515a663519698b1871c8484158c1a83a0fc2c5fc65b246522a64548360b17b06740cf80e6b1770c7414981dab173066c0cf80feb16f1a3c1648716b16b4c94ad250e78e561cbc87358b3883a503cb3d41d3860207740e95477a8ee55ea954c069255162c634c869f0e2d62be34f921e95c754ec57151c380d6167425391c2acf721b443c967ab15b47e4b3d58ab805a4a22a41d483281962a643c93e0b14f019c02d8de6b14b1a6c1298363044d628e39087271f8947468e887ecb1431cac873c72121cd21ce2ce88728b571a642d5589f8c7208941419450b13b1c3434653ad83ba4eb2c4dc255260655ec24887930d950f1e1e387d6b1331c0436d5785af0a1c34a7658978fee477ac4ac7f70621624e18691deb1230094a2d4101803a046408052fd803e4bf2c47c06b00c63a7ac46c05d00c6365a8c0c72f2301622e3919172af571964bd545ab8976130c1bb848d0b561192c44c1c3042d54a60339528b10f49ec0d758858e5e601ac41c0632fed62062a7840ea07b1ca481e587f85da431a81ec7232079) (ReplayFast.packedGroup 6 0x28140a68a0b0416281cac983bd057a0a7c14c8a030d9e06f410c8375073e0e5c50e8a09035a07a443f8009189225ac49d835d0f8a50f450f86ed143108660cd819f140a027c1a08009141206b4624835718a5053604f820918dd03460439284819f001c0b740898112091a04fc32b123618841e983c90c26067c0ce81a1013e086410e897301a2087c04a80cb014e02a406680cf0012092ca0689ed287227d40058049008e1d7424a89f113d228044f986d704fa226c44c88d9127212dc3f0844f13f627e438b814d2a81087e068819d033e0684195821d12e6086404f891b28d627dc12980050016002402489f109da090c28184fd13e6552c4fa840f043d13b60ce819f034225cc0a6836325f213b427e94cd287251e411244ed833a067c4f889f713ea486420783ff092a307464c8c9508ea27ca129c19f033a18942ff860b0c1205544fa921906de0d8c3da84ed185e329425684a9197649cc64d424381aa4a1415e822081a306740cf81a1065608744b9809f01a2027caa8819d033e0684195821d12e608641df891b049653540ca931b0486280430489fb05860af44fa86d113d61bec0048cb5184a08fc630424b833a067c4fb81a112e6029c0548009287227d40058049092a27c420789f3043f0ffc60e8c9908ea325210ec09f077e246c10e821f0496001c129816f014e0e44c8b424b813e087c10e80d181960344121421f813e08740cc891b077e051cc8b80a7057a0cac0cf800b0012001c0028049008e4c6c06a862d0c5218bca18876b07be324c31c86370d421a349b8852d277630dc5188a9f151a29b4333821e843b086404f832b1236067c0d0821d06c2262435680050016092a356c32b0cc7067c0d0800b000e06942ed833886c305242ea81a484a7065431281a48497067c0d08979282e051c3f1897f28ce263c24a878513061ac465c421d800a086404f832b1236067c0d0839b2aaa262400480072862558c133816f2a921784a0682c5028e260c4c7898b2aae25fa10cc32b033e068404f83bf12360864981869b0452089c12982b903320dd41a18347043a092c003800b01e20ce661b89848497029c942862d000e4b2210ec2b9033e06740d08973014e495410e421992361a6c04f832b033e06740d0821904aa0ce412589728673051c00396d88497027c1df891b0432092c0cc825306ea0d0c1a38ac3049e0cac0cf819d13de27f44f483392aa2090c054819d033e27d44fb86210c3e0f3c0188007009227c4207866707fe30e42148c5905da22bcab74339833a067c04f83bf12360864125819904a60dd41a1832b13d20d1c4fe8ac313de09541278007009227c4333821d0306033c10f863d0d221a3c3288c3e843f317462182df18fd08760ce819f13fa27a44f8866728d64c6cad189f70d2227d42078c968433246c34d86a9013e0efc19583d3079e0f2c0cf819d033200c41128219043a029c10f89eb04866294561837513de0d1c1a189fd13d206b4120889310fe07b4333804913e1090e1df81950c52564210fc0a7077e051c0ca86292a990876354832b0c360f4c1e5819f033a06640d0897312f20e441f28ac3068e0d0c4be898d12ee06b4120889512c222f44c7821b8bc250c210cc19f033a068415e828312e6051c0ca80070c4a578a04fc32b1236067c0d0819b12ea086c10e869b246a027c354819f065606740cd89e7072206844ba891b03320f9456183470686282450d8a03043e281410c824f140e090c19c865f0cce198c0f18a0d14324954a5786bd25721dfc6364339833e066c50d8a090d52187c30d83cf067228743bf88bd25021dba19cc19f033a066c4f385e102ea50343d94243833e066c50d8a090d52188430d83d3079e00c412181ed10fa21fc4ad893b117a1f6c50e86bd1431090e0cf819b1436198c50c86bd0efe318a10fc19f033606844ba83d3079e0f2c01881ad0482224c43f87d103d9027e354819f065606740cd89e7072206844ba891b0c42186c1e983cf07960664180803100de032c0688089010e4f741f28ac3141e281413483431412003c1218a03112e224c0d688eb10fe309c23e81e9004a019c0e6921d013d08760cf832b033a066c4f3821b072264c40cf832b033a066c4f3821b0722087450785df28610876195821b0336067c0ce89e7072206844ba821d3172281210ec32b0436066c0cf8a1d043a06744f38391034225d448d819904561ac411282bd07ca2b0c1a3877f196d0876195819b033e28740ce89e7072206844ba891b033218e435386a1043a087c5028a070672283c3588ca1196a0d8406580d1185a0f94561827b068e0d0c3bf81d718d90d8661184710016324219cc5030112177c24b421b92360cacc3a81a10336067c4ba819d13ce282cc8b878106720d843f18a1d0f061a8410d87d5140a18a42fe93b5142e28643c286ad19711e0e195819b033e0ce40ce89e706c21f8c50e8a0b123661d40d089750332324c1a383410efe1e0c65e43618672246c19581a10336067c4ba819d13ce1a94c87822686731e040d0832b0336067c4ba8199123606744f39875322e282c30f861b079e0f2c354869b2606089c649834706820d0c50d8a0306721df41b08a1d0efe4c443e8c6670092283219cc19b033e282450d819d13ce187c30d83cf115228743bf88bd12be1ffc3b783390cc6)) (q (ReplayFast.packedGroup 6 0x186c1e983cf0796067c0d0803101e205340de8009019e0e441cf816702da25f44bc897f12ee263c10e81ad06c207a44c4887d0f0a55ca0b6c16702da033c1c883df010e0efc05394cf0216060c0d24167819e0e440a680f10112027c0cf81a1039e059a0b6c0cf073e0e441f080f1029a00240de8089013e08240cf81a102da564c0b3c04702cd05b6043946b0112001404f861b07a60f3c1e5819f034200c41b0824312fa25e44bf898912ee263c10e81ad0f0a0862067c14d010e033c12f83bf062a05b2067c0050112033c04382472aaa03c40a68009077e027c0cf81990342062c0c1816f068e0d0c18b92b9078e083c053897d12f225fc4c48977132250c40d687890bc21e64632420f848e55540cf81a1043e059a0b7c37503ea0a14a67414d800a021c1df816f029a083c06781830645083e0a6816f0112021c1df83910646042c0c18663034b03c40448005010e027c05380a90016002402381a50092176c2ef840f041e0d842308252841f067c125820f14ad05360788089000a021c1df809f0412067c0d0946b029a0f841c8839f2efa059c06a8629032a05240048243a636035492a95a30a0611842078693031e094a0a6c08702de03c40448005077e027c0cf819906ea002c0048007286252d42ed85e105e6090c1658693031e28dc5208a4f029a292a179c19f03420ce212fc087000a022412380f1013e067c0cc81a1001600240039431296a176c61b8985148a2a141218049041d05be0788089000a021c04f819f03420c041f183df068e0d0c0b7800b000e50c431685db01aa0ce20b7c0cf048e060c0b74247828e033a0b7d55502de029c10fc0a9033e002c004800728620124a5a85db08c2091c10f820f14fe2a041f48a84848f292451c8a43149a28fc5208a45089e1cec1f490fa841f067c10f820b14b629641f48a5e82df067c0d0897d12ee25e44bf81ad041e00246288c470052264a0b6c1970c4a50c20b3c97b12f2082c4bf40f18332027c1048087077e0014044839b01da059caaa819f03420dd416189890c360f2c004800701e250c4130816f130a17843548137028e263c191897f0f0a1e8c0858959130e241c0b6416787360dd416282b90012001ca1882612a92178494f86350c721b0a076c3e30012097a044c087077e06641a28105064602241cd837503ea091a044c087077e0d14082800501da0c8c0de819902ce187c1e983cf034200c404489bf000e012c0268739286626cc4e18587139e199c4e3873b0ede0af60f5888312a505de2f0839f28610226002808701da00240cc8167011103b607681770e7102261df8345020a0684191800b000e012c02681090e72533cad386270b0e065c61b80ad13ca277c4dd89d70112278a0c7c21d18be08c46114167820a0d141df805102ce063c05394ce82cf01440828345077e059c12194ce82cf04141a283bf07c2059ca678739014e18bc06a4299889e169a129c19f1492290c5238a41147e113c1ff8c948497067c1058a7f145229945438a83011306b415e4087800a00240cd819f0112021c04f820904a60a641258a0485330e6c12f424b8336067c0d08975008e280c0248a0d000e002c0cc8031043a087c1258391072e282c0ab8a09041606b45038c3103da533450c8a110a120a645099903142a103c15ec3ff18b10a6628d8c5a8497067c0cd81a112ea01245068007286252d412542538342066c0cf808912ea027c1f082c3140a002c00380492862087ca5a8a0d0497176c50783e91425091e15c94ce8113001c04441ed87a60f3c33286312d9607b2121c3bd2c090226022808882eb0b0c12f414d8d560532068cc3118a60b8c6314089800a04241a280870342066c044899f01a205ac1cd839f072e26740ba8587001614b210cc1e929d61e8a0bac19b034226844d889a90e7a00240258c45133505b630d86130f0a03be28685a481a30ef40cd81a11356066496494b529f2642c1ba85db0bc2269c4d689af057226a44d886ab043102260028109013e06840cd80d1011201344d2408980160222068c39b0722267410589a28113066c0d089ab2592176c64689a8810f00140448087000e06840cd816f073601144ce40878112067c0d0819b12ea2814043839b019d0226068819f0342066c044839701de25d406580ce81df0e5c076800502dd022600281a5011205d40b6804501dd05d62ed80890342066c0848045135226ac005804d191a2692044c0d1013e08240cf81a1033625d450480cd18de282c1058a07077a533404482430bb6177c5098175141d090e003817082eb066c0cf839f143a1ac43d2895912c2241c47481a508d2066c0cf839f143a2844310861b0c2605b42ea8461142e113c3c28c3d0b46146c23d40898336067c50881a112ea0664044955302ea0dd45078461142e17841a3844f0efe328a10fcc190462315210ec233046e305a077c61f0c360f3c1e581a1033605bc0ba80db01da03bc2ef85e1134226a44d389b10d621cf43d2895f114e23f41798529035a0fa44cd805713490346068804501a206840cd8005000e04240b7817113560e7c1cb85db0baa26c44d089a9135a1cf42868cac84331a4c2868ca6829b31ac1388c2c81a3067c0d0819b12ea05341cd808701a218b40ba414d8342066c0cf8975013e082431083d3079e0f2430981990062) (q (ReplayFast.packedGroup 6 0x55e2500d2930365032e065819493ff3b747f9900d0a463b624b1c96302bd27f61768da693f716a423249f98e423bfa4fbc721208927d6176904c93e74124170908893e35f4482a851d1dd527a6b61905c93cf0b7c79749e59e4e0b7c85d476f8e3a1dba4f1c9e305be0bb486849e39e6e0b8478049d781c2048a4e7cf132daa3caa4e6c9cd05be5b9a4e6cf0305c23cf24e5d09f1393146c86349c78e5e34a24e0c72f209126f636787c4936336f428c8dbe935f0f5c42a815e935b179428685672e7e22e24d5c5e709c6021a4d4cdfb0e4237da4d3c72f1bcd26966ec89a38e5e374a17bc34905ed26863978dec933f0794604499d81ae266e4cd80a901562b524cdcadb014e2d324a2c2ad2a09150e2b286270c5e067c29b854301ba037c5b18b5716be2d645b285e5027a16143ef862311722d9c42b86fd0ffe235419f866102c25674037899b0242151421445438aca18bc2a1899d006225145cf899f0fbe035c06c806f129a17c42f68adf01522e4a4a2c0310aca18bc0cf85e513422514311806f10ae03641bf8b6b1381268608b87df174216140798b990a1a31024cec565033e26742f289a10c461f7c1e88b75027a1b324d0c8570dfa0dfc091833716ad26762b28627033e2dcc5b18b7f173e0cdc3ef86cd024604dc09c883f0dfa2a94400954f032a2e4c04a80a91396210e15b80c68a8715940cf87dd067e26740918841107a254445c85e516fe2e7c330959d0a86210a4cec7dd0ece14dc2b286270c5e00c44cd806f129a25142f885ed15be267c5c980a901ad266e0cf803101b2266c4ce899f0b8617944d087dd116e48444d180dd16b200dc4df49a3904a03d407c815f026e064c55249a1970600dc4e7499f96fe00dc4e5499d933a2e0427a89c2933b00dc27889cc93372df401b89c893330f841f182f8932f1974ad495370bf60dda1a2c10f022a161c1a249958306043a4c9c3210ab2263a4c8c3632061263e32c95a703b2013c4c794d90d0e1d8a4c7c5890ec507e6092810e83eb07d40fc837482e717841cf8172931b262c68a8d1f05c633aa4c5c98b1a8e0bb4678498b85c20b7c67c49899af234741708d40930f1a74b7b49858e4e39c24c1c6a3298506a627c85051909033e0d480ce92ff06a4c85497b835264924bcc1a9320525de0d4956492eb06a4c3245ab835216aa4b9c1a92ee925860d48bc692bf06a4bdf4485835212124adc1a92a7d09660d4825892b306a4a6942578352095a4a9c1a92a45250e0d49488927706a4a36493983525192475c1a928e9232e0d494c4917b06a4a3948ab835251c21b6c1a906d922a60d4925a8c6706a4319489b835249aa1bbc1a906ed0dd60d4837491071204231487d8352122432183fb086210bc216951d2a7e080c1bb85d30d861b2c16294ae90df009c9e34219804e086240ec061264d205606a928528811fce0c192e9021e0d161a281348abb157420847e3ae5e4c2a3e8c69729c910063fd88d108011e961c190e88f47190c9f64799895249da3c2c64f26511e0e24486990d85157632c855c8f03238c9d4477f82324d4441680e48ed7193c9b3474385c246ca37dc23125391b5e0ee955e8d630d4cc7246ad8cb207b2196c05f04620cb4aaf46ab84ea198e8fe82168c631a54910462188e2473a30fc28d2971186e11882128c27009c3fc45d58e062e32276c81d014512e631e93e8896f23949eb444986ae0842220c7f92cf50f4e030922c879f541c02043cb805a1fdcad643c9895a21ca1cbc51b26b10d8628d97988673192c90a432b95fe26d401b8a2284a702e411889bc843b087490141a984a606a463c4323955e27ac0708ab285e7194499442c38fe6028a15ec1e1236d097e25391fa84a71c8c3978cae849711c4bb0424788ea09c4a0542439646113c594421fa64208768d183108433232ca0f420f8d2a4f0a0f6c697278507ae8e682128383006c8da92d0834b09c4b754199a4da148c4374191803e635a0c7c03b130905d613895ac82df01b48ea93d682db1784964416788e247020a6c1d90576076a078c1f5050a075a076c44100161122068c2c701b1033e2bd85d906ed032e1df81110321021e22785c1116e24242d3402f805e0d1406583bf020a0c8c01780cb020a0d140d0819d079e0f4c30f8087037a0efc193873f0062001c025804d008a50cc4ca89971332199c15e876c8197021c3a1409f87fe12e2044c65103ad00be043809f033e06740cd89e7005e51ac4fb819d033e06844b982090c42187c1e983cf00620024002804700924c6c4f489f113f6199404489eb043a063c0f686310462250c6098c21110618f40f5868d037a09c4325829d13d9022698d89fb0cca0b0c13095a30d5227d431883ff128222bc214402f833a067c04381a112e6066c4f3809f041200c404a80cb014e02a44f689f5011203d40858183000e27dc0048047009227a44f8840f07fe312c60e8c3918b201a411889eb182205d4130881510260e741ca86a9105a1fc44ff89ef317a070401789590f4902260ce819f010e06844b9819b13ce029c1df8089033a067c04380cf13d60d041a189ef13d206b4004800701a1033e0ce819f0342021c4b980cb013e082406783df01d9033e0ce819f010e066c4f383bf034225cc0538089808e533a043c087072e0d0400492ea810f02240028087013e) (ReplayFast.packedGroup 6 0x2d7c30a8135002a05544d88dc08c2b00c402b80c905662bca24bc0db01be04d49d8803100a62bcc4df807509de0acc064411b82c2057c03a80db01be26fc0298134808b152c1ce8399023603f45ae839316ae0e941cf8aaf027206741bc885b10c248444b7816102be2e6424b8b590ad60ddc2ee85d916b62d7c03a8045137d15ae2c1858b01bd125e1bc854b073a0e4c1cc8b57073e2abc09c885b242205840378805023603f45ae87dd033a0f842ba862309e613ac27889bf16b62d9406a85dd0d761c5c26584968a970e741cc811b01fa2d741c98b57074a0e7c55781390fba06741bc83e10b7a18542e485cb0b862d7c5ad8b630bf611744bc837716c2161c2c18a3916b203e419f817d10ba216441e9183165200c401b803b137e2bcc06b80ab168e0ab42da8b650f221ea49c68673032b19e431d411b873a0e4c1cc8b57074a0e7c557813907b218a4317811b0b96170c5ad8b631152140c28084f716b226fc5b28b5d0cc202640bf885f0d92158c36786d116d21e343ea411b89c20e741c9839916ae0e7c55781390fba06741ef837902ba046c42d88592422201c0af85750ad615e406d8b5916c228e427f81a7032a2d6a08dc4e10c5a2d5c1d281390fba06740bf811b242222dc2ba856b16b22d84319850716ba02644df411b96ae0e9409c817f02fa13843ee837902c2057c06d809714724cfc2bc811b16fa02ec4a889bf0a12141c5b28b590cc21dbcace415d96ae04e43ee819d06f22d7c2b888b70c464844402815f01b6025c06f40fd873a0e4c1cc8b57074a0e7c55781390fba06741bc83e102ba2d8407e854b109a48444b28859120e05fc04a8099137e035c018866716be15c448e88b7147213940298b588ccf0e741c9839916ae0e941cf8aaf027225e40678b630c062da42bdc7890f8a12b42d340fd87320e740ae8b61073e2abc2e480fd0af62d7a2a5c399073a05745b0839316ae0e941cf8aaf02721f740ce83df06f2057c06d854b16be037c2b881a7012e03d40228acd137d152e1cc839d02ba2d841c98b57074a0e7c55781390fba0f7c1bc85d912f215ec0678b630c062da42a585791472069c07a89288a970e741c9839916ae1e241d2839f155e04e40ce837907c22c644d587c516b61b3c3688b6509cf1aec38b415d873a0e4c1cc8b57074a0e7c55781390fba06741ef837907c215ac0ae885b10b248442a58161100e01bc27484e709c626fc5b28b5b170203622a5c3e106f20f7c1cc839d073e2abc1c98b5702720e940ae885d120a15ac1ec85c90b862d7c5b180fd0c4e161c2c18a3916b203e41ff854b0e7e1d145b4878d0fa503f61ce8399073e2abc2e18b630b7a03f41bb415d8ad61f740ce817f02fa025404c80f501f226fc51c80d501ae0144037803100a62bcc5ac866709ca0ffc21488d311ae4844488815d0b92036c9c38b5e963306744b4896f24222184401816102fe13a40378095163103f61ce839307322d5c1d2839f155e04e41bc83e10bf217f45b08b690ad61d145cf87c712d225bc908886102fe05f404a809901ea03f407c89bf16aa28e406a95dd00de036c0ae4b9f873a0e4c1cc8b57073e2abc09c87dd033a0de41f086cf0da22d9438b87190d76197c5ad85cb09c6201c45b940710b2484451c9575012d2e662f186070bf618045b48b6316c21e243a287c2925305f442d921110b21f740ce950f02c2036c2968929100e15d42bc8b5914720fcc09a8b5b00a601d44df492989ca138c5ac83f316b5065607a839d07260e645ab83a50c5e18b41cf8aaf06f2172c95b950e81c704e409e8ad716c617fc0ca404586f2216c908816100de201442c839d0732038c28b80df01b60f7c1f08929008a04d25c1c39d0732138427584f116b62d945c0c5dd0d76002c24d49298c5e16342c5858101b22d9c5ac8b6100a21f74579954f067a2d748c194cd05522d1a04bcb57074a04e40cd83df06f20f840be817f01ea0254098812f2866069c31785650b162d9c5b08b590fba03f45aa8097137e014406a8af300de0cf4333816110a2215442b87ff07ae553c3b682a916ba1cfc3a28b47277a2da204bc7dd16ae0e9409c819b06f2025c2798b47116e48440b080bb11760cf44948af296ff13ac45b921102c201bc03a8b1981aa26fa06fcb191472037c5af4b1981c603745224ad3812e0aac0634acd833613a404c8acc8a9314342f28548959b17d494d43b98772065a513c58d069e1dda3a7c74f0f85280e5018acd146603f45134acd81ee03e458c4a0395a6280c07d8acc813f17b404f4b7d833e15e44014b758fbe4b323a9c7532655210e27a884296e72dd45b99065047e375a5bacfff1b8e08dc7ec4b73846608c470149d7866e275a5b5c4f724952ca607c812095bf398c81b901a95b711c49e34ad5847e11d4561c70317a12a9638693c0953f1a9c2d9836f0f352a1e996868c950b079c9a69308950713f40684a818c9618f4c4e4a7f8aa61052532c71d1a91293e7ac853d1eb92936b2781e103ce4082525ced103ca3b6a524cd490e4e34fa523cd39083a34ea50fc1e319d9287668c96531a2d286ea548a19884210948494a1786160c34763435586aa17dc1ab835902fa61843e14a1584664d02509c72f1d55283eb8181ca941b1c8c8484a0b8e5e413a504c41d210912fe25f8376940f07841e54a058462))))) (q (q (q (ReplayFast.packedGroup 6 0x182c44d85fd16ba2d8c0a9844f189e62c422f40998c4e18941ce839907be15bc2ba85690aee2d7c5b38b6114721ddc2ab8133001614aa043c4eb0a5a178c0ce8b7f0c46025440284cf15ae17fc305860916c62da45ae8789010d01561cc839d07262d5c1cf8aaf0a5a189c2f1862500a62d640ce837907c201544df809915ae0e9405e8971018e038c31184e509e22d745b2889b0bf61aec5b48b630e2e1e244de40e387320e741c98b57073e2abc29686270c4a2d641f087df0fb21f745b28b6916ce1aec44d85fd0c06494c5ae815316c219c41ff840d1899031e31385e3073a0e4c1cc8b5707be15d42b48b6716c21ddc2fc86030e7e2d8c5b487890f8502f61bc83e110ae20140b084cf00de025406a40998a5a178c0ce85ff0c1618243028b6316d22d745b087890fb20e9c272954f0ad2031a02ac399073a0e4c5ab839f155e14b42f1805316b206741ef837909e6015405e8a390aee026456b85ff0c1618243028b6316d22d745b087890fb20e9caa780c790060d7a04cc6270bc618941d280c701322d7444d860116d22d843ec80f927f1031e0bf885f10b2200440383d5018d02f61bc839f073a0e64557839316ae14b40298b59017a057c06d83df00aa13cc2f1819d07c203f456b809701c6217c022880116ce210c0638b6505661aecab48af281fb189c2f185ff0c16181439c8b6316d22d845aa87890fb20e9c2b492630e9d038e27986270bc618940ce8099012e2d7442c889b0c022da45b087d90ad2201a05ec4f316ae2abc29686270bc618940ce884d10ae038c4b28907087e2b5c04c8b5d113618045b48b610fb215a4311405596ae2abc29686270bc600c401b8a39026604d407a80db02be2134071896510b2241c21f8ad7074a05f2029c39f073a0e64557839316ae0f7c1bc846100a626fc02a83770a5a110c0af816101b601d45ad80bd006204d406f83f30a6902f61bc8399073a0e4c5ab839f155e06742308053137e01541bb852d0886058403a8b5b017a178c1f080fd16d2182c44d8ad716ba0e940bf84e910be20044218ad316ca2d1c37684e681fb0de41cc839d07262d5c1cf8aaf033a118402989bf00aa0ddc296844302c201d45ad80bd0bc61f6429c85ff0bf6250c56b8b5d16c2542c07e84e910be21645b38807100215b44218a3916ca1a04a16453986f20e641ce839316ae0e7c557819d08c2014c4df805506ee14b4221815f02c201d45ad80bd00de178c5b187890a7616942d38539089a2d8496287e70c0a1ea45af81530a3a3f1a29dc39d07260e645ab83a707c22434477882912de210c3e28b650d9e139a05ec06f06ee178c05e853b15ae17fc305860516c62da45b083a70f1214e448688ef06bf22b44b7835f0e521f0a29dc3770bc60e9404c8b5d0c66226c2fd8b6116d22d8c3ec87890a72243448388ef100a201c4b7817d0a761f0a29cc5a50b4e143422687e716bd110e5ab8aaf06ee14b42f1884d12ca216448380e3087e2b5c1d2809902fa2d74319889b0bf62d845b48b630f121f0c2a085a4887f178c2ff860b0c122d8c5b48b5d074e15ea071c84d120e21644b2885716ae2abc29685e3033a165c5b084cf15ae17fc305860916c62da45ae87d9074e1e243e184e90b4a14e4311405587320e7402989bf08c20e7c557839316ae0de41f083d90c4e15942c4857d0b1615ac5b38b6114720cfc060809500aa4a5c091806f00ea20fc5ad880110862d9435d9253087e126a060c0bf02be214441e811f121603d40cb8ad6817f04dc071405587320e742c58a390b122d9c19f87dd0afa2d841cf8aaf0ad61594313819d07262d5c1ef837907c20f6404a805500ea02fc0608b5b0886057c1bf813702722d8c56b819301ea20942f685ef16ba2da43c6991a8887214442a9211107a0f5c45b890b074617b409dcad7168e02b45ae40558b1628e401a8af3006216245b3833f0afa2d842b5856502c621344288853113220f4400811f248e03ec5b28b550d0a53d410294af168e06f436783a3055609fa029c39f073a0e64557819d07262d5c1bc83e107b2014c51c813b0c4e15942c4857d0ad62d9c5b087dd067e015401880d901ae01bc0b1885110aa215c41e890b15ae029c0548b4716ba0e8c4a285ed07ae2d9431182a909c62bcc5ad86850d764e3202ac33f0fba1b3494b8137027201bc0718ad701b2029c0c98055168e03d457983a3055222d209dc399073a014c51c8461073e2abc1c9837907c20ddc09d925501b20254018805515e60cec30a80db0886037a30acb57155e14b4366815f0ada21345b088590b2d14b609c813d15ae17fc5b14497920e1692221c46124ad04ee024846107320e741cf839307be0de41f080d7001a02541bb8aaf002202142218b5b0c0a17e42cb813b0a5a216c908811a8887125c22145978bc62d5c30285f915ae04ec267c3a502fd125e26792ae80a70f7c1f0858b00a511861cf839d07322abc1c98b5707be0de41f0862b0bba1eac2ec87ad0ba62d6c5b1813d023621444299211107a200424b859708c2014e02980d9001a04d2230cb57155e2d8c09e8b5f16b603cc51c861501b2035c00881551d92110c767846f1d96131c23046158062015446d8af28b2f2abc5ad849716c62d7c0ce8093137e01d4277861501e628e46d88c150ae622dc2cb8dac8c2b2d5c5578b63027a) (ReplayFast.packedGroup 6 0xe6406b8b5f07262d5c1d3805316b215d40228b6509e20154063839f155e06741bc83e107b218ac07c8b610b0228e406f81a70be617dc5ae8ad701522d543a392672a860adc1568949137e2d1c90880ab017e057a0d3c33f033a22e499f894d107a0adc0378123137e00c406c40f98bde1d14401896f0f861df43d740d7873a0e640298b59008a2d9427880550bb2033c1bb8b610b0e17bc3a294071471026632f839d0732014c5ac804516ca13c402a80c701f2174c1bb81a71472035c0b1809916d22d7c067858516c22d9c2f78745280d035e2b2864b0d9e197c1ce839916b213c41cf8aaf033a0f6435487a931961c143b8857f12821f4c5b088030bde2da204cc399073a014c02a80c7008a03e42e98377034e28e42b280990d9e2d645b284f1073e2abc0ce839316ae0de41f083d902c62da41d380d70afe1ebc5b0877d0bde4c7a06bcb69074e192c367865f16b22d94278819d16ce1a2419f8637241e1bdc15b89bf0156035c05f80311239069e2b2864b0d9e0e741cc8b5916ca13c41cf8aaf033a0e4c5ab858d0b022d9cc658b6102c62da41d385ef0e8a497a07cc099093a192c367865f008a01540638053073a0e641c9839f06f20f841ec8b630216034407c80e30b1a632a085c6cf073a0e640298b59008a2d942788055018e0e7c557839316ae0f7c1bc83e106ee17742ec8b5b16be0fa42b780fd16d21bcc5a3959512822154457837f0856036c06f8031026903e61ce839307322d5c1cf8aaf16c604f404c849d0d9e197c0298b59008a2d942788055018e06741bc83e107b218ac2b280d116be038c2c08b610a1a17943d788070efa125a071cb5f0aca2d5c5578b63027a2d645b284f1033a28e406f854306fe2d8442992110afe1b2445b8b670ac656542f5891d137e00c44ce40d1873a0e640298b59008a2d942788055073e2abc1c9837907c20f6406780d081331b3c32f839d0732014c5ac804516ca13c402a80c7073e2abc1c98b5706f20f841ec8b5d2afe02645b180870bb2033c1bb80d196c2161c2a18a388133174c32581630dea1a743d7408796be15bc278819d027a179c40186231282215c3f0856306fe058457989bf01be01bc02880d0808b0154063839d0732014c5ac839f155e06741c98b5707be0f840438b670aea01145b480e30d9e1b8437286ed0dd62d1c5ae84e5013203e4929865f02162d840b18b630bce05743118ad710ae0dfc06d80df02ff041c0d341638ba61e343d7410b89ca0ffc2f688b9100e23544768429013e00c404a809b053102661ce839900a62d640228b6900aa038c37286e1010e2d9c06383e10bb2033c1bb8b610b0e28e419f809924a603e635c863a81c70f841ec87d50f521c5a04cc39f073a0e64557819d07262d5c1bc86e10dca1bb43758b4716ba0e8caa790e90c760aa433c8af2808b0e741cc808716ce01541c98b5707c20e9c07c837701322d6c35d92530e2e197c3678045019e161c5b08a390bde1d1490993332a8501161f0839d073202645ad86bb0e2e1b3c929865f00aa03e41bb80e307262d5c1d3805316b2021c5b38575008a2d842f78745242625ac3ff876d067a2bcc3d78679067101161ce839916be1aec1c98b57074e0e7c55783df06f20f642c08a3901be058c3a38b5502162b5c09c85f7008a24740bf8031006e025414cc447137d042e085832682c70e9caa189471292259490887c706fe058c5ae8b6300de2daa04cc05501f20ddc071839d0732021c5b3805316b20e7c557837907c211a414c85f70be617bc56b8b5d16c2033c2c08b5f1472037c07983e901522d543a38f1907f618fc04c40a9a8d655440548137137e00dc48e429985320e741c983990f0e2d5a14cc39f073a0e64557819d00aa031c0298b59010e2d9c2ba84eb100e259423480f906ee0e4c5ab83a707c21f0c3e287450d9e2d8438b80cf0b021ea435c8b5f01be03cc1fd83e91e3503f6275819d027a1e244d585e916fe2d74311809510ae2014267816115ae01d405489be81f30e741c9839916ae0e9c0298b59010e2d9c2ba8055018e0e7c557819d07c217743d685d316b61c5c5b184eb0d9e1e242f4931e81c70e741cc805316b2021c5b3857500aa0e7c557819d07262d5c39f80e306ee17742ec85d301f1038e043805301c603f4071864d07c21c5c0bec6b92af903f6326865f0c561cfc1ce839307322d5c1d387b916ce1b3cc6587af0efa1d7c3e0858112d65d1c51c40e387c21c6492986b92b0d021e1ef83e1017a021c38c92532b0e1dd2043c3e1017a0154063839d0732014c5ac86710d062bcc0438b690c761adc38b86cf0dc61a745ae80e30be60e741c9839916ae0e9c02a839f155e1cfc3b887c706ee09744b485dd16c624245ad813d0f120a6207ccb5b16be2d8c275893e81c70e741c9839916ae0e9c1cf8aaf033a0f7c1bc932b0eee289c5b085650b0a28e406f85ef16be00ec19d950d123e048c4df806f107a50dc5c188b8810f19c41f080bd07b2038c04340c787320e741f083d90fbe1f643ee8b6516d22d9c04380bd018e19c4071c7710fa61e2c31d40c787c202f438c92530d2a1b9431d40bd8cea026635c9252810f0f7c1ec83770f561f543bd864b0dc219d431d4055873a0e640298b59073e2abc1c98b5706f20f8431286270a5a01545ad8099010e1f7c3ec8b6516d2)) (q (ReplayFast.packedGroup 6 0x1f7c6038b65006e14145ac40a98c5e13840ce894d0c4601d442b8b5b02be13fc05f8b59012a02a49dc40c1955e2d7c2e484e1033a00c40618b650fbe2444311880110ae210c060815e818702dc5af8aaf0a0a14045ac800b16b6024c1f480751b51025e05b83d906f20f7c5ab8aaf018e2d7c2e4862f09c2067406d80df026204d4018809716ca141427d850116b2002c5ae8b5b01260fa406780751836030c311409781be0f7c31780db026a00c409880f507b20de45ab80c716be1724270819d0fbe032403a8b5b09fe13dc5ac8b5d019e201c48888591206235c04b8ad7020e2d841ff84270a36151a067c5ed0bea2d840838ad681930adc3ef8b5f0b9218a4270862d033a030c0648623104248440b08137027204f405f8ad716c6041c5b085b70bda12f45ae40c796be1724317860f0ade15c42b9856716b22d9c51c8b6109fe13e428385050ea62d6c5ae89bf16ca2da41d386d1018e046c95e813901b605fc56b40c7909a214c4b286c92426158c39f865f0ef1030e42b882902c2030c060c095017d02a60188037026a28e204cc0450c5e18b429580150a5d021e71087211c25015627b8b5c808b0e641ce839f155e0e4c5ab83df07c201142de860d0c2e17242e585c316be2d6c5b1805516d20e9c0438b670b0a0ddc3bb877b0bf61cfc32f8b5d01322d94368921312da1b2438287090d520ad412e8af30f2219f495140998d7602f438b922304b9021e1ce839307322d5c02a8b69074e0e7c55780450b862d8c2e48b5f12f22d842e58b5b0c3218342de837907c20f642a5874515ae17fc1bb85830b0e28e404c8b650d764e34043865f0efa4fecaa14099867e2d645b0874516ae0e9c330959d24ce251c15b82ad12ca26fc5a39213014e1b3c36882a1053e2d74ad3948e810f1aec12e4055873a0e641cf8aaf008a170c5b185cb16b617245af897b0b0616142c38b5916ce28e402a8b650d76058a02ac33f07b20e741cc839f155e170c5b185fd0f1a1f543e9873f0d9e185c330959d129e1b2438280538d520972022c39f073a0e64557839316ae0f7c1bc83d900a62d6402a80c7008a2d9404c80a916d203041bb87ab0bb2174c3ea877b16c61b3c5b386610216021c5ae40c1873a0e640548b690132014c5ac804516ca13c402a839f155e0e4c5ab83df06f20f841ec862b0aca033c068857f0b1a2d8451c80df0a861e343ea87d30d9e1d443aa8b550f5e03ec198820f023e030441f94ab0d9207fc3f08af281a30e741cc80cf16be15940548b690132014c5ac804516ca13c402a80c7073e2abc0ce83d916ce198406888030c46201c4a8894110ae241c06a8b6101ae1f543e986cf0e7e1c241e6876c81af0e7c1ce8399155e0e4c5ab877d0f1a2d8c09e80ee81ab0e7c1ce8399155e0e4c5ab837907b2160451c80df01e60dfc06a878d16c503461ce839901522da402a839f07260f6406886cf0faa1f5c3c68b630bca17ac5b08ad70aa205540c940d1873a0e640298b59008a2d945b38661019e02a45b4809900aa031c1cf8aaf07262d5c1bc83e107b203445b085811472037c07980d50f1a2d8c2f380e281ab1f4c79d873f2a862524780921106b6057a068c39d07322d645b386610c560e7c557819d06f20f6429b85e50bda17c42c78b6316ba2b5c3c695250faa194c37886f3168e0ab43a48b55020a18ec0cb87af0d7e538c2da40cf873a0e640548b6900a62d640228b6509e201541ec80cf0b0a03442c38b6116ce1e3451c86610faa1f4c367873f2826501c15685ed168e1bcc5ae40a9873a0e640228b6500aa014c5ac80fd06ee02a42c28b670cc2035a054c05501fa0ddc2b28099073a0e640298b59008a2d9427880c7073e2abc1c98b5706f20f841ec80d516ce198405486a90f5203e42f78b610b0228e406f80f31e761ef43df954328221c1207cc6a9033a0f841ec880302ba255c4a089bf0e0a1f6c36786d1168e2d744cd94cd26060a7a06ac565033a15fc2c68b611472037c2f788b90c46253441e885700de057c09b813915ae064c07a811d006200dc06c89be81330e741cc805316b201145b284f100aa031c1cf8aaf033a0e4c5ab83df06f20f841ec865f013203e435487a90c7a1eb43ea837716d2159409d858501a904ee5ab83a70cbe2d645b284f116ce1a243268651064a2d543a383330eda4aac4a887ff137e200c5ba85f30bee2d1c4cd82a081ab15940ce857f0b1a2d8406f85ef1006188c4a689571282215c03789bf0e0a1f6c0af80d50da204e44cd40f981320e741cc805316b201145b284f100aa031c1cf8aaf033a0e4c5ab837907b203e45b381a716d20e9c07e83770aca15fc2c685850f5e2d8406f877d0bde200c311896f10ae1f140af86d10da604e409d80be81fb0154063839d0732014c5ac839f155e0e4c5ab837907c217742ec85d316b62d7c5b1856f01f9069e1ec87d50fae1eac3b8837681f3026432f839d0732014c5ac804516ca13c402a80c7073e2abc0ce839316ae0de41ec857501522da40b187d50fae2d8c3d5878b0e7e193409e8377265203e424d806f02c2214490887ff116e550c2f28a390b022d8207ccb5716c604f41ec87d50efa1f5c2ba819d16b626ac5ae943f2ee64e9a054c39d0732014c5ac857500aa031c1cf8aaf07262d5c1bc83e101520ddc2ee85d316b603f45b140a9873a) (q (ReplayFast.packedGroup 6 0x405217fc3e1023900de35483e307c20a9432d86530e7e183c17f8639044618d41fd80591dce05f42ff803704e627fc5d28bab175e2d1c5d182310fb217bc302460f8c6a26640dd4037986e016430c860f03ca00dc195460fa3123cd428e9168806f00dc307820b15f918666a98cf70a4635fa01bc60f0416186457a80371365183e58d8a29006e26da2ffcc370c6a0b640dd89ff131a278c0f2801f0cd6249443291f9035e072c0e4838304e6082c58f8955163905f64f889e920f102f605e83e107c61dec315817d0f6d02f630785ff017a488c38c46339dfe3c1c28c8ef88c3328ec5288a41148a28fc3ec85ef075a1714275925e8c2f3b6479782e11dfd18566e58f8b1be118461f083e32b35183e0be925307c21ec22ffc5ff0c1e1de4315863b0d6e494c38a83e10d3a1eca307c5ff07c655f4929460d8c1a17042e28b408c1b2cd42df8b308c0b13ac61b847f0b8a5d522ffc0bd0bfb0f8c3ba43b387661f0a2fac8a90b5e4b122adc6290c5e156a2f8c48106ed17ae20e94628bcf009466b45d98c962a922ebc4bb1105170e23c823f25320fc22ddc4870902130c47586592ee20dda2dcc5732b15169e32c8a7e8b2f1674a9344cd805257021c8c609015a575a0ced507007d066e93892e707224b220a0c19d0336050225fc4cd097d13f62eb837687e713f41f9457d901220ca2bdc7cf063a528a2b8d6571a7d15b652487290e46360a2b5c65b317605341ba43c1852a4b841e081da8ac7337c2afc72f19b1155e3978cc08aab10742024135821a154409a454ba5c64b7497445478e4633e22a1d239064d069e0d3916a8a77417439090548a731c8483345358c5e4902296c067290d028602d801b017202843f6452b80ba00b44464525883e5a42284c2df1395141e77381e113fd13fe157838307ad13a61c8814b3229139e3d092790a4d138634d9422899f1e343af44c58bf613dc1bb44b58b121dda24bc5550986103a230c4712685117e47a88e12562116a082c6530209110e03297c4887f055c0a88391296910ae99b84b125f6507a206c47929410fce05595da87ab195426288ca87a309cc9e543cd895a11c493b4139827207221dcc65d03b1034e16380d2876b108457692d0874b505cc3c940c8743104c0fc810f024e112a1bfd43529b10da60578a8301690d8ea6f831b078604321afc1e3061a0d6e93d81b0867f05441dc8154867b10940f381b12a5e19ba19cc227044a0da41b1813a8663107c0f09290864b15641908111285a1d8a17ec479047e49f215ac42503ce4a42159c1e303610aae23497a885330a0418a837484bb233c4628403283a0fb210dc5b3296d083e7fd82e12259069e8b98e192d9244b20bfc5b32f521f24b7a41638e5a0576391911882770a041ba41398136010208ec00d30dd046e1c9821a82170b241a18374820b1f2434e86f681fb1a8c4fd40f9828e4892077c4f315a5027e272809e81c756cc4b040d7ad9a466a06ad90d05f90346317857f2b4e1372067c3d907c20a7a064c4ad00ce008c90240c78d8654d436340c383c646da060c723226902fe31f91e52a320d34995932e815315f41bb40a7876a0dd204cc3b51271025e9dc83d107aa157c0914075aac6503413040558be6139440140538ade0fa448c40518d021f92022c39d07320e4c1cf83df06f22d5c557819d008a1384317809916be17240638053137e142428384fd0a062d945ac8b5d16b61f7c1f4805501b6037c0988135019e00c4028891115e6235c332842a80ab0e741cc804500a626fc04c8b5f0a0614245b287df09fa0de41ef839316ae0e7c55780c70b9218a4270862d033a0154311885702be0dfc09b8b630b6e16e43c8846280ab0e741cc804500a626fc27e8b5d0a0e2d642848b65073e2abc04c8b5f0b9218a4270819d07262d5c1ef837907b217cc2f685e70bea2da45b08b6315ae1e343a9875d0faa1f4c5b38b550d9e1cfc1998661074256749078949055a48445a3815f014e02fa029c099008a0e641ce839f155e0e4c5ab83df06f20f6404b80550c22014c5ac84ff09f214145ad8b5d16ca01d495e85f30bda179c15b885316d22d845b188010f1a1d4c923875d16ce02545aa8333017e0e844a5405387b20de41ef839f07320e741c98b57008a026404b8055155e031c5af85c9015202fc0af88510ffe23f40298b6501822d7427b8b5b07d21492060c0450c520e641ce83df07b217cc2f685e70bea2da45b08b6315ae1e343a9946b0fa62d9c5aa873f06665672029c379073e0e741cc8aaf01322d7c2e48393008a025c1ec8b57015202fc0af885311d20f7c02a84fb0a022d745ad85f30bce01d45b48b6308fe1e3402940a987b20de41ef839f07320e741c98b57008a026404b80550c2218a4270862d155e067404a80a916ba17cc2f685e716d22d845b1878d0ea61d743ea8b6716aa1b3c19983a101822d9428086ed16b6538c5a380750b760aac09b894a81830adc330920e815313dc27d8b5b16ca01d4a0a92bc80ab2abc0638b5f0b9218a4270862d033a02a407980c116ca1f7c4a688070c4601d4476885716b6057c1bf84ff026e04e405f8b6316b22b5c04a8193020e16dc5b0844d00aa0ffc25a40c1816e2abc5af85c909c214142808b5916b6024c1f48075129a005460d40a9955e031c5af85c90c5e030409a8a390152) (ReplayFast.packedGroup 6 0x570c018809b066a09fc0b6883d018a2edc6018b79070603ba062c16d0dfa17142b9819f09c6031415f8bba818b05b441f88810ae6067c19a80c5057e2e140d681e9037e1dd41a38bf8857f1f642f9862284ff2dec13f807902ee2b2a062c19f0dfa03140b68c0516f60ec43d2416d8ae6275a062c7d90c3a275c602409b97ae299c5d18bdb16b22f545e98573033e0cec15483b10fb2138c2f985c5116e188c45d88e70dfa0de41c4837d02462aec5e480db0bc205b4572806f17b2025e227847c806b00d45eb8a6717462f6c5ea8bd30ae6067c16540358d521c0406282e5006a0abc15f403596f6270c5c28b4916f22ddc2b980e1006a026c27185f30b8a025a15fc383035a0bbc15f8d211a3a346468986691246233c9c08d1a857f067c19a818f006a0afc2b989e113a227744ed85210fb20ec427185f311750bbe68b8ff503ca3f32172c6a9286e01bc17282af04fd0b960cf8b7b170a2d245bc8b770ae60b2e3ec83b109c617cc2e2925f100625bc39287c484ff0cd41c181ad048a225c4498895114e09fc60280e105dd09fe0cf87d90fd20ec45dc8bb5176e15cc2e284e30be6200a062c33514b228fc5478a8b15120aa41d88383035a1f640628981286e111c0378095048a223c4488899116609fc4cf8c5c818b138c15483350342026c03b80c509fd0b1601b85fc857f0cd401a80e113c227444e187d907620e0c0d6923c854f33d450f8cea854b0cd454a8a4114b60ec427f40ef8fb20ec495040ed806e17f401b82e92b86081402882a501da0bdc31a870124a61c64a9686a90d761af436786e50dd2195432b83fb03761dcc31586270afe0afc0778b31168628c45828b1316722bec59f84eb0fb20ec42f782a7066e0ffc1c190e9032e25c4478860d0f8a12cc3be844d0b6903be17495c3057e03b417b876701de2c3c5808a2d165e2bdc59b8b33066e038415384e507061f641d8819712aa4a842e48b17107a2aac1a3890b073e2b3c11cc3bf06e903be27585c5058a08e45a28afd160e2c5459d87d9076217cc07742398b8a13ac165823907fe2be459e8b0316220e0c1538337032d08e61f490ed1fe243d48148c8b0cd6249443291f904710b2e2f685ef167908e62e283e909d6044c48881af11ae06c41c18239084e0c1c97e42c58b8a0fa42758a25145e288451a8a23146617cc15383830fb20ec41ff88b911763fc447e82e505ce14a215fc19f145e28c45168a3307d20ffc64440ed8ade15dc5184051806e162402883e30e321954076420585921c6432b8204854b00dc17b82e914562c340cf8337057e2c8435d938d298e1c5415283e1058a2bfc36786e50dce2bd45968b2307061f641d8918312ca17743da85f30efa1f1215fc03705d228acae18b250ae6067c17b85c5057e494c38c952d0d7a1b9437482ca85ef0d243ba42e98b1a0d3c3bc4205869a081400481fe85972bd45918b2d15fe2c3451585f309c61f641d880ef854e0cdc07742bf87ba0a941f182c5057e0b2c164943b0ef2014457f8af5164e189c2b2858d161a26e45158337070606842778197165a1b943eb41978fb20ec42f788ba806f194c38c80370c21014e275856f0b8a014c17488ba83030e0c0d692d2822717142b7891111d211fa07bcfcd1fa610747e740ef870622ea01bc6530e2a1aec38c82c905960afc1f187590cb2196c3ab87510e7e18d4a16877b0aca16142c483fb006e03bc088862707ba064c0cb97a909aa02ca077c0590efa044c07b80ef15a2280c5a189bb0bee0eccc30818081df063c17b81bf14f62fec5fb89d915de0cec594882301dd063e195818f13bd0cae01c803515190bde69387211a4903de02c8bb9160a297c5d88ae113a600e407b8d031a0e107468040f9968606fc5fe40378ca61c5435d871905920b2c15f82c50eb2196432d87570e0203e401b425383c2078c698424383c2078c6bb40f987c61dec2c287a72bc218d42c4942d0c4e0f841ee863905fe0bdc112863507f601641b897a909aa03e400680f3028e02cc19582432c82044c12985071a7e146469c4507822617fa121c0590656044c28385ff0e463fe48008e5d202640147ea8425094e0794121886e8bff1c8c1294507a9a2286c5268b22865719c42ff40f982fa3b9c02c80190166044404980f90c0a09cc195898d175a298c5d5850d1a090cae283832a8c0b1864333850714063e3217fc1bb0026266201bc6530e2a1aec38c83e30ef6161431a858907f61594a1682c905960afc16287590cb2196c3ab87510c721d9c38082230f3a00dc00985910e2a50b438c82cb05920f8c3bd858900b2161431387a70d760afc16283e10e020bdc07982ff02925ea4006811309aa02cc30786050ce3199c6bf8e2b1d66444c84689c522bd199e39186618e424312302c2530c0a1464bf0872329a237a485396490cc118163028723212918163028cc32a523642302c0610cce1814b2646679cce39cc73098231c89181625680b90e6e2752129c2530c0a427c39791028c0b18146ad90671d3a27147034605ad6a1812129d06f1d42383c6b3903304e6094a302c4a70cc2333471086051ba11986030847108c22b6c5ee841f1311183e2ff86610c1e347c8008dcb1cba404c8028e5909622b6a330d7211fb9183e28c8fd11ff6401c68d8e5b003e12c4302c1e528ad17fe8058ff70a32)))) (q (q (ReplayFast.packedGroup 6 0xc7418b8374832f12b49ad852c8303185417182e11b4505debbd86990bae080ca8e93bf10fa0f542e7897682e7008420f84a7275d05b61b58374829700b407c4149861647d20a3d61923fe4fd2091c271264200949044121869604ba08fc65d03ad046e01087f88227156490340fb80ca4f848d1933681f364a48d183d081ef1cbc73440ef861a072a076c0652fa903863958df481ab02c4afa80b2818b573c91140bd84ea4cdc9b6924c814f08fc23a930a813f0f0ca34409b83c2079c772407780ee3b147b8851b1f0901de03b8ebf0a463db204bc1e713c501de28e85191d79015607083370a4e23ec08f40538e5e3c22028c385066e1b3201dc3670f2d00de16f82ed1ec900d650b8eba805f02f431a803705ee570c102805101da0b1492987192a5a1aa435d86bd0d9e1b9437486550cae0fec0dd8035005e067c19d85770076014c02a807716b62da45af8b5d09d6171406282bf00de1bf446d8123013e2aba03bc2f72b8601dc01d85770676067c354809b014e1f641d880d517122e4427585f301de22ec488838506f623a45598b710bc24c54572806f012e2e5a077c3b10fb216f42e085cb172e2acc572817316e204dc0a4991115ba216404e950a81ab1f642bb819f02da210437e83d7070a0dec06a8b8715622db427282bf0bc22b942df8b8a81ab03841f485c50b720bac76a40a7971e2e6c1f480e11e223b840f18ed4813715dc0cf95c305ee0ba406d80f3024620e441d883f107a1bf44b288e711ae026c5c78b951736243c1ff94e11739026e1d880ef06f6026c0538b6d16de13ac2e282be814f1f6435480a7170e13ac2e2847f117201bc2f484e91725029e1cf84e50be60afc3e285c50b7e1df406a8b8a81370e7c5c48b9116e213ac2f982bf0f8a17043be80d5172d0156354805305ee570c03b803b0aee0cec0cf8055035a0e0c07b8a1d037e026c07c80ef014e20f406d812281f3570c07c83470ee9029e1c1819f0fb20ec40779597107a2244091824504820374037820b262a2b245638393068e029a02ac03b0aee0cec0cf86a92b860bdc174805517be2fcc5f384eb0fb20ec42f980fb02260afc45d86fd07120df40908ac1179e03d40b983af028e2ba45f741138b7a17042e58bf115822b9498a8bcf00de0df4105924281f71f640cf80db01e6048c1cf8839108220f44b283d711721f141be85c10efa2f3c06a8bf080ab00ec2bb833b033e1aa4ae182f705d203ec41c883b107e20f437e896511ce235c02a80f3073e044c1d880ef06fa046c5ee8bcb09ca0afc2f985bf0f8a2f8c3be80d58296035208dc7d909d6171423f82bf117201bc5e685e909d22faa089cbe517da243c1ff94e117e901560898be508fe01e402a411381de0e241be805508fe2f7455e8bcb09ca0afc2f08ae50b7e2f8a07dc03b0aee0cec0cf82f711b6048c09080db01ea015407d8bed17ba1f642758113075e17bc5f440fb8aee048407a819f05ee046c1cf83af02ee03145f080fb16522f145738347047105de2728be517ea0fa42f683ff1916044a062c4e50189046e2728abd158a03163ec85f3022501560379315157e2b1455e83b10fb217141f484eb0be60afc45c89111176227446a88e9046a243c23d84a904f9014e17b95c300ee00ec2bb833b033e014c02a8baf17522e945d387d909d617142f988b9022620f4037807902462ad404fc0db2629015601d85770676067cae181ad0706287404d8bbd17862efc27587d90be6027c09180db01ba2adc1cf85e1259201bc12288971122015445985c1074e2f045728bb2813f1f641c181ad1076210441e889109fe22e412283a70b82172c0378bb3178213a455b409b835a001c4ff40538aee067c0294077807615dc0cf82af0552014e5a78b4b169a2d1c5a9816d09d6171437e82be805f0ba401782af055228da017d5c305ee0ba40178a5f14a6298452d8a3714ba15bc19a87d909d60fa42e285f30302027c08983ad074e01e452a8a5713da0d1c1f2402fab860bdc174802f0136302c03b81ad1482014c522407794da01dc534409b85de2874212841f1ff901de27583e905de027c02981ad14e629ac3ec85f3022601bc03b80d912f9014e2e284eb0ade28e45288a43066a1f641d885f300a60bac45d402fab860bdc174802f147229045228a5114860cd4275856f07d217143ec83b10be6027c45d838506f627ac08d8a3c805f570c17b82e9005e29b45398a6914d60fa43ec84eb0be6026c089809f98aa319c0f18c8e813701e40bb89ee805f0ba419a8383035a03dc0df80c501362a8453d8a970fb20ec41a3802f21d222cca1d88f11122027c54e40c5837e06b41c1833505d22a545488a770fb20ec41a3802f054a22cca1d88d911222a4c04fc09f04e2090204dc56f05d213ac1f485c518aa3fc462b809b14fa2a6c1a383ff28762a8a04dc3b115b2065c45d85e30be62a6453c8a110afe158201ac2050c6a00dc17b82c524a61af40dd80512b861aec1fd87190cae195437486e50d9e1aa4a9680ed05d21d9c01a803101360cd413f80c514b228fc5468a8f15162a241c181ad0b8a17cc27181e918a200bc16541e987621f6417480ef117621fc2b281e927760b2e0df8a7484ff0abc1548b48818b067c17482f72b8600c404d8335018a2ffc5bb8c01176a05b41c1883d01dd03160cf82e905ee) (q (ReplayFast.packedGroup 6 0x1a16342871a907b11e441e485788f2215a42cc23f0466376242bd40107d9215697b94b290a71234241837690a30174c2f484d803618321b8c72706e1210e3908d5490835d9c8b9451d939e210487f851d2221210628d9614812f025c4c5483fa0aa41d47ed8f972f323bc241ed3f32b5d20ee11b8479253920e610e8d3e90671c84414c727212120963908e6e904701940348e5090431cbc826480783c20bba402d03f1ce609c480e480383ca19b2400c7271a911ffe0f081b08fcf1f9c3f4d63d212d1f9e39786be8fcb10e41bb47e185be5c323edc06d2c0d07be0f781f106e91f66118805f10ca1ff494147d58862172a3e9c65d0f9f51bc9f447c788de1ad23e2c88b110a205c46291d900fe0fb401c81ae857f08c415f429b86ea0db41b281932c720a6a22fc59d08be14523e1c53d12b919ee33d94ac889701342c5844a875b0eb486f47c1a2021c9c88a47bf8e3a1c9c88140cd86ea254c06697048e1712c438547bd84664f6a3dac7a51be61c746f847b380461e9a3d8c7a50f5f37c43d6c7a50e4237a2399c7330cdd1e9e03387f88f4b1c8cb93434d804e019c1a6421d861a08723d0c27b0dbd08761ab821c8f23529ca1697f48f1b0b440e5478b8a1e56fa3c4d31502a91e1e2e088628f07045c086477f83c264a2081c17b0a7e040a3bdcded0c7a37aa06ec41f275d024e00e8469236619c43bf822b07d2056406e80b7012517ce31a886d1116557c93485f28eeb18d43ba8779af6e077444581d704d217ca3bbc06b0edd1dd603686350ee711c4bdc955e8ee3045c02c476f80061fb48ec8cb329751db64368879297518a6bcf96fa8abb18bc314855d0ab51b061ce86c12ac51d7e23c823f0fc6545239cd4270eba127439c475d8d2a18f4967475983ea075a3abc42529611d56032827123a11d4e31b935e8ea318fca64862f320d1d3e3d486c48e93129c4904747805610749d7474589920dda39cc46927ad1c96378812e8daf1b5c0eb4719a692500a38bd7e31d011c564fb904c8e17018c01193e68e1317b48624705acde430237ec9f91e0d1ba6bff901e8dcf1ba401486e68dd31ba4720801f19a51ba601280230dd11bd621797708de30d2ca7f45a1aed2430a2cfc59f21961684859459f8b3a167c85f46edac3e39e2375d8a12d411ba600d8cfc8dcf008c00e8cd48dcb0174b8046e38e5e622a23fc72308fd1b86a2594db08211b4e391872922851b468d987f1234e5c1a366c1e3236a5a5a364c72720bd1b0e39091168d7f1ca488246bd8f72528a35dc63d081106a62c985cb0352261c2d683768d7300a4bca46b784624d8a344c72121f502f625680bc8d0f2194c564683ade2425a333c6370ccd0d6e00f830d06b51a0639190f28cfb1cbcb55467386a616444c34671a6a220b4c8446698e4e4432333d7ab0f925ec44c34661ad764262311c72f21311876c5b868887ab18741ea8e608c3b40641388275205d186e170860e83f31564a1781f9024a1824065435b83c20d6a30ccd970462396a30ac3210229173e2e7825b132d184603084712fc9183e0f381b0864b196c192460d80be28121bcc56706f1182e2e9958e85870094161458980565ab22b9c01b31bd150e01298f8833b0194bc540dd803a0672028c0dd00a102f603280bc80ab15cc02a43c18cae0f02068c58901a111861a085428647018423040df81be0c8a0d2c0250349181601093c48c07286452345ff80ca64aa2fec01f2a050e2e01693c486770e2c19d414180d605022fbc06d2fa910ae032842a8be7018430d45ef8ca2545a1d9c5f7076517b603293368bd31a6443e45e38c861e0a2f0c06d04251776036845a8b9b19549b243438502524204cc3430131172e2689394898b174426245c78ba657822dcc651291916d632b9926878f182c1e345938cb25ef22c2c233254d1586a3798be8a931d8c30187608a5301b4902452186ae0b5a284c28109c10e8ea74811e833b04640ce42a9846621b444581af03660854109833505520b8417583a311610e06237823300da47048d685931186231c8d3891710ca085410986b5035e06cc1d182a907021e8419a93a48a0f1cbc81f44ff8e5e433a278c01f2ed913be11f933889d311d4030859b23ad139e10382010686526a272c7291ce1138e30086030dfd13561ab8662896736843948d8e88ff1ca47a1447b9c7e1c7471e43c387863502223c479257d109e3918ce287cb0bb428443e3847e08c484343d587aa3a421ebcd8f0e46367a1eac2731ccd0f0e3948d7a83d701b40f543b18cc2437a1d7c723075b1cbc8bc43a79d661c7475a439f8a9a0dda1c4c6330a3a148c84b42e585ca42bc95d8fde86fb148c8b5437b8f521e5a1bcc5bf0a910dc63908e2e869f132cb4c4181830218544fe8dc4869b12a49d7434983c6052e118814a867754242e68962866f0aec14d432b8e5e3a9a183c30d0626293a174c2e905ef3d943908f5c85d31cbcba542e585ca0b7c1708f2085cb605476b42e38e4e4112165c06700ca410a162c72f30410afeadb8e64856342743919112855f180cc2742a7acb635aa04dc2a70136292a152c5bf135909fe3978de284fb1cbcc0142458e5e3d6a120c5c709cd08e615884f10e1508d61778d4f03c6348a105c5fb0b5212ec1bb4205883e4cc20f4c59d2a51044eac4864f064258e43438112833f) (ReplayFast.packedGroup 6 0xc040e480a503ba05e402c858110c6131445c82af0e8a5d2a486cde9218e0e24ac28efe907f18f431f865f20aa5cec73490791bb220fc00382ef1a5d20fe4f8883e843f18f431f81bd00d209cc10f8485000a5724373890d13a2248473c49d1a34a0b847c24921a186248469f490d938657946b6421f8412223448689d1043e0b446f490c72186170c84b49d19d523a947458d970b871cdc39a85c2867b26b419e9634938b148c896433d93060cf44e29622939f08fca6049c58d46009413d89c5000a273c9fb88791366001403193191a5d273e01280631ad60784be049c584f6009403189c527ee21e463a8de90d9a4c646d689cb800e33124e2c27b00c6260c09b90c125e2239c7bf8301061a45b4bf98744867b260c0348273138a3a8c4448619000a004466f8ea9067a3a2a4e2c27300d20094bfb806909aa43024e1c1e1240126fe118890d921a06ca4dec0250c1926ee1188888935b1a8c4d6963512b6260c8bc8ea700c6009431d895b0c7a45c486282e1057a1b946b789b9800a385a4dbc2332d0526b64d6963512b6260c75389b720ee1a8c4d949b79d4e00940f18271034a4fdc70b887123b245e49fa800d1e5926ce0318025088124f6119893c93630c3491541a5846206924d6d12712b645a24d5c0612409144e25392e50a264812469c8d31a1d1cc60f38ad4867b13c439887370679267e00f8948911f00b42539567240a252c8d992e50fea106c20c85e507d24914447499d883e585c2fe88c8933700b4253806d0a52144c9724999803e24ee0f0891891a700146df474b90b61d343a588d29213019c90248f58de2081a18dc8f512110c56aae92b526020a2c18a831b1275265e14481f4931b02fc997933b09f618044ba84da931321b4991498184665c22304d59f064250bc3a28609276d25f6176867090bb11bc42e497b8fb225e6472990092ef0a149a5497186ca1d62342c5cb29da1a1495c496f845609a42f045b58b6a4d4c12c496d88de5cd24b5d2d91186238425393a900024f1a4b4c6790209259623897b6915f5174145955d058e612a401c06d2d111cce0f3886d12461ccc30746f783fa63620cac28d2ba21a840ca86f68fb7079c00d91b68bb359942ec4579996646a43e4869d005a478cad6830104d2485c96e86fe855b007c3ed4043805a078c210860f0086200c3378579055a22ba4b1c7231f79255611f819092a301b44a7c233111125260368948929b007c15e479184620642065c5592ffa1e44a9b97ab024e032c1d044078a361fec9ac851311a2101a4a5d53b2e6101ce0f1802d083a129c201807327a223224a4c7f72b9922260f1888923c1251e287923e8f231564bfe81f929b119ee2ac95890f22512418c867a928b02b411242a9a35a2314154494384e6129c48e49418a323e72227c46f089d24fe0f1878c92730c043c8478d8ff246dc43c878c8ce716442ee45d9ad523ef222dc06d0c7a1f2438685d92b02127413493ad110e237c10b867308b524a617091b6924308cc13880ed23d64ce248fc7ed123b24bcc4c4919846203e2487c64327d124368f591e09217190c91749099f921c7c7e249058fee64a2481c22b11fb2a04be3875c91f711bc3cc48f58e523ec2478c425003e4d52477c4712e59113ea9d885c880f113c20342a980da0aa243bc0250f4d1da6238935889cf0784a0443438686139a3b1c10d297a04422a0c11103ba56f2202c40528aa1da2080c5410626040443b91b88e0f4834383458d8cb21564a5394d90b1a1d8a476c41f07dd1ffe10293050ffd239e012989691b7638497e44f1ab4a4bdc27848d99f6e3e8a46ac1e1003e072a24bc425092d234e64384a725dd1d463e485d88e83190c3a844bf86ee12fc21b93948db31b643a0866a919b017c11891ec87d701b446693310a1e144c9bc83ea919b232446688bf11c20fac28891ce91731194a99984c89fb13dc27e48b7883a0d322fcc72f1d2d02a62fc80a8916b33246a884711ac522ce3968ce691630c2c45648af8fba0b8416e9264915b00b48fb91e2915308cc1188dec914f032c087434581960d1244ed0e7219511668da96ee827b11d411b806d035e21b49ed881711c6020409e84589047208c331489b804e57c210bc06d042d226607691eb2611225e6928d6b03c6346a3a2c5590229178e36585e30d251b1e27d93be8bc718f4a2c439d8c861a642f18203073a1b1a25ec4bd0e890e761ce9598912b1b3c56f827b2b9503661638503010a011c06c44978e06125a449cea50e063a8a448c729225d223e41680ea911b220c70a82312011220e11b88591b9110b6316862f0859048e1198122892f13c49f88802885b14bc21642af8d4a55b41578794885b10b41fd84f72679068e35185d72836131ca7781a30bf216cc9fe849700160f721cfc553073d22068ba917b0e0645b230ec64f086218fc30e487f8bae15fc1bb86010aa64ceca70487da592054a437c2612ac661721eec0d501b24eac1ee93968be3121c2f84863aa96082cad548618d3217a42eb8979040513e61fd84f908c51746a7785d12835217e99d95c912bd125e26384970902103c2a7837690bb239446384590a2246b209dd40d0d4a264409d485b804a019cc4a47e58c9e54dc3f2841285df07843af423585de08d2403c72b21451c6e43c84f085df0bbc40381e72059))) (q (ReplayFast.packedGroup 6 0xde28d872f0c6500d6132849d087a56e4003895b2efe57242c0805903ba587c01280350e420eb201ac06304f64b5c41f91b7006e00d2020c6bf008212144ad821f037a1a8c09b818d00d212cc1d394ef002200142488669046a1dfc6a9910f0fdf08cc0c8477f80d21b2400f8d4f129e3542364c069120919a6a618659000a131ca7786c90fdd0e9e259818d0d7e01044ad821f037a0a740028201074e19a43bf8985104a00447484985803e004466d482584e601a43fc8879111655ac39093f730e659f23bfc069004a09c43fc887927ee1dfc177801122111dfe0088d4e8cd3256c32c80110cd23a4466d801f10490e9e4ad83a70efe63ec4ad83a70efe12141398985003e096c670800d03c6334428d8b04930b09cc03487f90e4221e4445956b27ee61cc314477f80d21a8c01287f90e4221e44458a1d0c750e9e32c877f074e209400f872719c9209613980690ff221e439393f71d611dfe01287550d93078c0f08a048cd300943aa81e30cd112ce0c686bf008212144ad821f037a193cae48983000a1b9c03487f910f21c8450b8eb30efe338a0c6c21f0d7e01040c68983000a256c25980631049063602086bf090a087c35181370cb2193c008818d29de131c00282530d921fbe2348627010a02cc06a82690a9e103c20b943507da0c043f788c0831b193c32c895b000a094c0c690811cda018c4ff418d930a018cc4189fa80831afc0208983043e063450c8a1f803e00942af418d831a1afc020898313fa256c10f8a19004a287c3908eb31b3e26ec7574a1f887a1c8401280291c9656243938eb69433286410f86bf0082260c4fe87f9111621e40c6895b0e42287c75995cd1d5d287eab58a1d84e203b49fb86289433087c35f8041130627f43fc818d1116260c4ad8721142e3acc4ee8d9e942f1a8c32f888b04e203b4475c6290c75063610f86bf0082260c4fe818d12b612ce3908d351cde0bbc846418d8d7e01044c1821f0966087c35f8041031a260c4ad89fd0ff2078c43681af236e1c844758a11b1064232475c2bf1b1912ce0128824831b630c132849d087a260c4ad88332b121c84737908d2d5e3d52020c6bf043e1a8c32c864f031a12cca778469034601044ad88eb142e007c5088069046222243938d80942f01a4a9e87f9118e21b443c96ef2b9a37e4a598cca91d723ac00f8a058e4e35ea475c0690ff221b443c888b140a64a4aaf8e1e80831a8ca0d85af29de17442638253142e007c020805d31fd068e351941b0b5e174426394ef034623ac2074a178e4e34da020c469026e1fe43f687fb10f2202c46381c904d202cc05b850307ba0ddc2a7840f082e10bc02083ed1a5528463938cce940b078412189dd198d27fe4ff85e7803e179a4ffc7f910f2072c5028e65061a39c24fdcd311cd60bbc840418d8d7e193c32c895b043e06f43518137096653bc26385d1283611a42c885af031a0ddc21d840f0a6e068c2a789fb00ba01a44d149fb93f6078c4198a11005227fa508ca111ede26ec6da4a1191e6001c03b49ff8e4e1fe4390886d2abe38ba259c9fd0d7e19644ad821f13fe281441283a7111208c42594a0583c60094c4187550ff2423c825887901dd27fe4fe864f0cb2281401287f913fd281675887291cf527fe44588790c9e19644ff8271140608c470f8e23312637aa501c5ed04220d5c86749ff8c9e376cbc290470a8642024fec05d00d2018c6c649fb8e421c9c8c649f9a0a63a1c87690ef0247078c09149f785c225322f1c6a32af612449e6930327ba09543c985e293e311a4a7149ef8e4244ec833823313dd10de00f843693df419cb418e9c93db1c9c70449eb8c9a192c8a049e983c61d524f0c1912c39277e3978de493bb08c41e849dba27a1ca485549d784e2183235fd633043d10de012800519b90cde3979818843f087c19b9634881743046f48e79034a411219bc64f0caa1964351840b0d7e53bc4eb833730ae10dc4ecce1720ee06947534437b10626b219bd857136626b20c6c4c7086e140c207951301aa02cc083818d066e016235fc2c50d7d0336066895306d661724d6c7291d55224e26185af24311afe23490c1218a37a40f1805d0f7a430c35f89bb20891afe244909708d21a8c35f89ad1a7d1afe35197f70d7d1ef611f8ac28d7f110473c8029098e506c7ae85af10a610ecc40440b8caa193c3518635002219643de94ef08c6275c20581bd11261afc14e8005001a615cc2181e3037a080444a8b0115fe0fa421282fb0a62262c5d448938d460044242862f0f7a53bc4eb81bd31365094002820130ae078c4d98e8b1d4e224c5958cde93af430486298831cf11ef64eb849113b2615c0f197f100d20d5c39487bd22e927664eb8469000a615c35f9859135b007c4d694b293af124423490c1218a425c86181e30e0600145e88d3f0466007ca599045135b2314b3d483f80c6239a2e1c063004a4d6210fc6a3043e18ea2a1c30d0a850cf62919584843f26b419e821f2c6913162e189be843f260c10f80052c46018cb2282ef83c24c64c54421f9306087c09b883f2c4618f431f86a3098a0bbc4e989d58e4638624e9c02518ea21b443c94bb1ae235b44e8c2e10dc90bbe6f490c3212e0bbc69f44c584f60094031863d0c7e1b3c35195b9087a0994003849d09764b5c40a890d0ff21fc447388792436) (q (ReplayFast.packedGroup 6 0xd041bed0c106bf1c8c8b543518fea20b416f837d23b50d063518721043e1cbc868421f805a5a12023c65f006a00b435180470c9a4a8c918821f311a0afe00382af87ce243415782df0e4646cc70c823f22e50abe6d686170dca3caa10fc7210c52001c390802d0e5e3c1c6f8851b2dbd011ec42988d310a00b400387f5105a60e4023872905be386cc1991da808f0f9c4864037806e087c15f804713fa00d4016840b0e461fe4436887911160d0450e91a1055e488c8b443419d465bbc6cb42bf843e00dc01a82b185623764822907b1cd241cc18681e324550ac67349073055f078c4fe802d0fda620c4ec82438ca615e210fc03713fa00d401686a3008e193495192312fb6588c3fc818d911621e41388a1d01da5a920bac9ad1cf104ae782957f1e05011e01b8035005a0f9c00382c5121900de4fe8035005a1fe4a9d886d118e00dc02380d5074e5bbcb638d9e81ab27f43fc886d1b1a39ac0f182b3057e06ba023c037006a27f401687f9111621e402380d502ea078c0958721143a488a095c271140608c470f91a11bd503560238037006a27f4a9d88c7005a1fb409580d50e5e5b1c82340d5a10603540f185788257011c01b8653023b1c8406aca112105011e01b803513fa54ec023802d0ff2222c43c817504e2078c39390d31c460d5c1188210808f231c01a80470a322082023c72714120fba01bc0372c3d01063fc888b0e4e3a0c8d08eb4806f197c01a89fd005a1fe444588790d4601049188047006e4a8a023c02d0ff2222c023827101da035439181078e4e436a06ad0d9043a464a023c8290a321c9c2e1908b08f23782020c64b0c9a00d44fe802d0ff2222c39087271c5e42444ee9194806f1c843148a1d1bbe606c00396c2806b1a8c09b821f0d7e00d424280372986004402086592c7d0106a61864f0cd100de02080350022011c01b821f0d46033625d95f2808f011c10f8a1f0082087c01b8047006a178c35f895b0d4603343978e7f19b239f473d84250d0e2494b2e40cd92b61a8c03189b3025613fa01bc0470d7e00d424295c912b6087c01b961e808f001401ac0410d7e256c10f81bd0d4600d402394c329de131c0d1864f08d2035411a81070906140c0598269019a007c6a78d5319861ef46a841078d46530c32786590346506c2e884c729de256ca21849b2a2602cc1e3811d27c6627a06ac6bf0d46011ca7780412986193c0d185d1098e00d4449895b043e04dc390801901aa214c1bb8503016609a40c68107003e59520c6c13700ba38847158ccd092e38a208ec6c10f26519a06ac62f2886126c1ee80b328fe153c0938953081e04441a085830239011e01a86bf0082224c06a88630be2011c0c6801f004a336a0c6c0d50d7e010444988630be200d4023885312b6087c23d818d03c25f0cb0f418d998634e46aa89d11aa1011e01a821f143e1afc0208035043e1a8c0c68041006a087c35180470d461afc327821f01aa010444988630be211a4429895b006a018c01b9355082e4da42099589041622e415740d5806a087c50f80d50d7e010401a821f0d460ac412186a3065326ccb3842b18d46587c0bb895b06a20ac20bbc64f0c5e18ac4ad8177065218721a8c06305de595a194c87f265d03560de86bf008200d4449821f026e0f9c06a86e70a9e006409388a681ab1a8c06a818d831a090e42884410ff21db4670410788821fe4083418d92b61a8c03189b30ff21c84083818d03ff18a4919418d8256090c6bb875f1c3d04ae177965a820f19643b683c281ab256c35195c9006e011e2b1985f2d8a1db201bc0630e420eb4177883f1a8e0c2c68440358d7e0104449821f037a1a8c09b8035298653bc26385d12836068c32784690b2200dc023885306ee17d4281840f2a2602cc06a8179020e001c134828300b207740ff83df2ac6519c1a980cd0002051442288110e42063478b40cd839221e43fc872100ba37ea023c6a3298619640d185d1098e53bc449862f0876126c207947f0a9e16042bf80d50652033400382fb008e0d4201bc6a328361644a7784692986193c2e884c71126256c3908007006e214c1bb85f50a06103ca8980d50a6e041c47980590a36077479e8daf2da61ef479f4037800e1a8ca0d859129de11a40d184c70876103c29b803711e500d635f80411126087c01a812b10c611a442985f106be0094af944bb9366188a1afc035000e0d7c6c88e8f2baa1b921afc0630fe20d7c409818c88f737e484e911313a2443a1afc0072ed506363908dfb222208fc8d7412b843e1afc020803511261a8c09b862f102a0634005812b06be00a40128e4486bf0d7c6c8847b1d190d7e4d9800b0c45063621d977f12b656e4005858100b20774af980252f861f0201ac89312b61a8c0038035031a218c234885306be00943bf84bb1c751dfe28d872f1b1e5e6473e44bb9b1238dc71c84b383c61ef21afc35f0976146c25983f100ba231c3438d988977362471b847b80ba11021afc9b32da6170a0c6c95b026e5dfc095835f031a3674220918a86bf00a401287271c9904ae2a7812b114d063631788152efe001c0c6847b096601746c78da11b320b7c1af44b388820e9e3978e7a831b10ec03189b304f61fe443c81c903ba01642c0812b081e127439792d71ebd00d600386a304ca12ec40a803510c611a4b0f83e70b86) (ReplayFast.packedGroup 6 0x45aa06ac02d00ba1fe44368eff01aa002c15340d580ba080c00585911a7e14ac3588a06810f010401b803501aa017401686a30882039c391916b005a039c39486a30e460d44043818d000e35c21a8d105031a0abe0038d7281cf1a8c84b818d000e34fa06ac035006e0174020802d0d46110406a90c100ba43f41a88f2881ab00d40168041121a1ca406a805d0fe2204c07382af010d039e02e91751e625be488240d58d461c8c31e92a322fd010601b80350082017401686a308820354b38404180821cbc35196f1031a1c840038d468083017401686a3088259c402080e70e5e1a8c016805d0e4e1104b78851b0e425b7cb8792a321b5039e39786a30c7a014e951980680831c9c020872f005a5bc478186332dbd0106351863d2546014a01bc041002a00dc073803500822694034802d075249246f486cd1c250ea6351863f254660ea181c7231bbd039e01b96e2808722a46f588891bdd00de0208037006a00b402180e7060600541f1430381ce08c401a8041008600b4351863f25465b14181888b273e0f44c18430380ba1fe4436888b00160a9c394977722e9039e01a80410086017401680e7002a3bc4b62886d20e6078c36693f52099039e02080430d4618fc07342b1805a3cb404dc2730c19010e02e8041006e00d401687f90fe221b44458813008608c4b7783d101aa026c8d78469287e538c2c890cf06ae14aa04dc03500860354016805d0ff2222c11883d110da5bbc39387ed0016005404d404380ba00d401687ed10161c9c3fc892310f221b4158800b04a60f2c8f1801500864fd484186cd2099010e1d4891b1dd23bcc677830300850ac635187270c7e4a8c505409b837a026c79c82431e69010602082b105b727546f442b1adc6010601a802d00820ac41e19055046201743fc888b05b50f0e1e1823100ba00b43fc83d71116599c69f43c380ba0f5c69742dbacce425a158c05d005a1fe444582b10462599c003890c856300b400383c281cf60f4951907a8083017401a802d037a1fe43f6886d10f2248c393880b00820ac407382350796478c1d4955f123634ac82b903f0c1e0b6c02140e78d4600b402e87270ff2222c2838231032234e439180e685630104351802d00ba1c9c3fc888b10da0f5c39080e705625bbc6bc42b187ae34d2073c65f1b064a8c6a38d352eee18a2020c02d00ba1c9c3fc888b10da039c02082b1090608c4b7783d12132442439197772cfa488a241d057207e1b340038eea80831a8c016805d0e4e1fe4445886d0a0e010400384828083197cb7280412546427cbbb967c89073be4391848281cf017401686a32a761c9c46387f910da1c8400380e709765c34b7789e28977017401687f5105a54ec46384490a360fbc8ed841d05be411a224c72f1dd1039e02e87f5105a1fc440987f9111621b422482312abe0774241815b0a3601ec1f780e7016e105c3b844838cbe3c1c7a197770c524a8a224c65f00ba1fd44168ef70a365b7c8ed862905be4a8c82743e3846201743fc87f110da222c40996ef07a23ca48b489f1235d0f5e01687ed1016078420f819131ba14921e1cef102fa561483c42b1a0be5bbc8864041a0be5b9488b4037806a010401b82b10f4a1ebc158c05d056200b4351844106fa0ac4351802d00ba1104b3842b185621a8c31f92a330760ac4351863f25460dc2158c6a30c7e4a8c06a9821005a01743fc86a30eda002c69f42a7a18613bc69f40d58e5e1a8c393863f2546601201bc041006e00d401686a301aa39cc6c8805d08821ca47468e950c9a48c474989d11d1d035601b8041006a03544d4802d0d4631d4b3d866081ab00dc06a8df7006e09fc06ac037006a00b4b7990970e524414043c64d246243fc4e89102808300d40168041010e0f5c06a89fd0ff221b4b778e7b023b1c8c7574087808200d4016811d056209c4c7a808727ee21d48d3840b06ae480a0d8c93f20ad047602089fd006e00d4153811d04e2281c1e1872f0016330208ec035006e010415389a318ea21b41f181e32a2a06c408e864313e504761f181e3005a27f408e87270f1a413a1f1c02d208e0f8c321908313a241fa1f1c11d0e4e4212153c9fd0a0e09fc13881a5046231d484c888b089108760f19514823b488c08e40418d4600dc10e95f30c7e4a8c0ba86a3006a00b401b821d054e57cc31f92a313fa560c02043dd99b213bc73e42a79cce399431f92a309c9087601a802d054e0f8c1ee89d70d4618fc9518e1b043a37a21eec6a307c618fc95183dd06e111ee3938df287c700dc4d483dd806a0a9c1e1c271005a18321d3c1e113610a9e01b853b0d4618fc95188331bb21a8c31f92a32b06411483d854320ed04e6394905e806f00d435180370272087c0c682a70d4600d409c818d006e595c66f86a3031a34fc66287291ae6193491889d2831b00b420f825d0ed904e601b803513fa063409c83a705620d040f0802d0ea90e9e66f8d6b198a0694697418d806a00dc09c818d13fa0d020c6c9fd005a1a8c1d3864d254648c40c681e10fda0bbc0c8857907c6385a0c6c02d0ff2063469743a7874e07840168755307d0e9ec1f88391ae504e64fe80372c3e00d4a9d88d1005a1fe443c87ed101604e4b2b43419cd218640c88cde827300b40f09617083e04e2023cd2f1ade61cc6b64037806a1a8c01b8047043e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x479cc94437184e6009403296830a7662443aa87ed2fee239c11783ab126e077c40d95592556500a0d1c23707a103ee07d9626833709c4012866331da14ea07dc0fb012a103c19f96992f520d3c2d98489090e068c0cd8467005a1a8c25983712a361cbc4548deb2a2237ba259c02d093a1a8c118805f25ca1fe429e853f10da222cb7783d11c92546c7c74467867e17d423389a2833700540cd4467881e0cfcbd484890bea11a407d834f0d4620cca8d89c10e5e411c259904a885f1c9c82741a3867e5ea420780fb091217d40d18b73085e277c0d1805f00162782217c0fb081e068c19f85f50a71103e07d833f2d325ea41a785b30bea1274234840f085e001c23384bd04fe00b4118805f0a06000c938881126e912f6003849d207e34ac0f084c302a2177c25e85571ea214fc4584557824e26540868537060222b2233c4690716119c2ab8469005a017cb30446788d20e2c4e3442f81f60cfc20796990bea16cc1a797a9085e141c24e843f02f2060c2818de308ce36d2281c02d0462017c3fc92e5111614fc1e88f6e898705e40c18f5108cf0c2c22ec53f106d10be207802d067e5ea42349699093a17d42d980fb069e10fc0c180ad082610bc6d7818124fe36bc0c082fb0a624d641068ba8885f08c402f802d26b21fe4972851b111614fc1e88ec288271c84410440f867e03ecb4c84c713be03ec19f85f5081e001cb4c84c7082608c402f89e088275a642638538881f03ec19f9699098e17d42d9834f2f52103c82990f10462017cafe8f6b030610fa207c33f2f5211a407d9699098e17d429c823105ca57e493f434590ca5a1a19fc5032cc90b0ebd4969909ee16cc35192a30c7a126c45c86252bb2137207dd6e30e5e188c2fa80fb2f3a08c402f97a908d200b43f88813010205643fc888b0b664c4c0aa40fb8e5e03ea0bbc0370d4605da07dc0fb05865ea424384892d3212742d985f500160cfc4ad80150b7610fc1e39520867f183c82042c381f6140c35182c3068a256c19f895b0a063d1c6dd8e4f00b631d443c8fab1f260bbc7d780372efe34321a2c5031f410b0e07d85030d463e844ad82c3067f19a46c58e5500be08c444487851ca50b0e2818e4f1b76016c727802512b61a8c00a82c308ce119426185f12b920cfc2208fa6867f3e6cbfb8f9885871a8c2eb85a90b5e0ddc2a7842f081e104c22e863507f6002c2c3834481f71cbc07d862305860cfc73990931bc63d5c032895b0c0f08c4afe909c867f16ccb4c9093098619bc81f42c3ad3212742d982c30c0e256cb4c85b3093a1ec402f8231067e390cafe8e7e8c0f39d46f28231067f017c63a82710a76222c0bc98f104210b0eb4c85b30c0e130c19f81590cde374c1618e648cdf0dbca0695d702ad0b0ebd48469004a016c3f888130e4201f404080b90456505c16180071a69181e7ac80291cea379402d97a908d25a642d987f110261c84303833f02b20204115941720cd181e303948520cd188e281978881f71cbc07d453b80ca009413891d28587009402d818582fa4d6207dc503030a0b0c29d8e732126378c69c895b0462078407d909c8a773e7c2fa903e8587140c161853b2d325ea424e84690c1e256c3378d8f0c46266466c466f80ca19bc6f782ef198119be118866f1a8a1f8c99c466f804a24640f096588c1f34ec73a8de5003e078405c82712abe207ca01453b9c9e3e846868dbb12b6078411880fb1f550b0e281853b2d3212742fa8d29208239946e981e10172256c02d98f7058517d62fa97a88a77393c3078fa11a1a36ec4ad81e10172016c7d593e104f621e4161880d093a14ec465864f1f4d183e3518f951b72342c4ad805b03c202e47cd93e104f621e416188c5128263022e8c88b07a1061e3279230830b140c00381850e4e1c842e8866f2f5216cc21f818708d2001c307885311525a0c740460f8c1e146c1f888c7312239d4bbf8e828cdf393c334d8f51b75174628185d12cc906160de8185041239cc6f18805137906167cf97a90b6610fc849903f030a256ca0695c7282d198603286aa8c4739d44ad8e7e8c1f3bec7188da72b92069478045d1af5211a42e885f5a81a505c3608a9e8ba305f47328dd307e2016c012932489c351fc1ba895309c1160e46294b28b031964a6145038e5e140a2bfd85d044e0ae415083d910dd00de44980368af31964ab5453b804a07943ab4503806a5d7a25dc41f04b9021e32794c2806f17c443140358a0600dc04380350a7612ec2bc453b8a0600dc04380350d4614ec2bcc0112d5514ee006802d000a590c0f0841f09fe0974034886d2d2e3bc2281c037010e00d4281853b0d4606341e14503806e021c28180348ac709cc49845038a0614ee00890968a071a8c1e184ff00d2411227fc41f0a4a5074ab344e58e465bf225dc6a3031a1c8c0028d7089071fecb4343e3800e34ba1e1c0051a7d0ea6467876c86a356ec3374147800e3502043c72f006a00dc043814700225bc2153c1e132424ce20a3c6a3031a0014b2c40e7800a595a043c72f006e003404340d5a7ee03b48664087806e0044b3596f1006e00d4016851b000a021ca9e88c711da595a043d04d1a5207840a34041800a350201bc0370082275401b8de900831cbcb6d8037810e005401a805d010e0f9c0208037005a1a8c22080d50e461ca4b7e917f2546) (ReplayFast.packedGroup 6 0x8d4b2581e327ee108c15981af04ee09ac17082e705d61cec63d8c770e0e19aa11ad16b136641e20d2c7232189068639081a10a66007c0038ce283430094299419b806a61540b2c0352f45056e390915a812300d40ad8025012238d46cb8e9f29ba3aa2048c0250f6200d407381650b3a11c404895e682cb00d4bcd415b82ca1ec401a80e7006a066c3fd88e5320200d40cd847126b24d5400188110ff221b42cc8595034a056ca6e807d034213cc2b78cb107ca244446b818c834b5a7c77f419b9e460cf48a54165806a039c0cd8165034a1ec20b2c0e7134e000c41597a702c906963fd8978833700d4073859d134e1674001882b0a2205963908f2713ca476a0a9c153004a58ec74b4153806a039c3fd88e502a605946ff99012235063615e82b3085105964ef80e70ff62394c80961a82a700d4b1a859d2c3504b68ed851b1389039e03580631b29024628d91c0810b11c428d972a806b021401a9629006a02147f14035810a00d40738153012204b42d997a9011e5ed4245969908d2131c24e800502ca43ac87f8f6d1a9a00b4119830b03c2621a0b2d7d90716590a096c09102a616ccb4c8035098e12741a7808502ca04b40c6802d0336080c0d28e171c26158c70a41a5810a054cb4c812d006a0d3c0488165098e06340cd80e7069e00540d2419b9bee44041a490fc825b059404881530b665a64bd48035098e13241a780e7010a1a8c096819b0406121c31f92a3002a54841e387d707b20eec43e41a5805a1f84158419b805a37dc04d9100831b37fc893912b0462017c44441658122054c2d996992f5211a401a84c7093a0d3c0738085025a0e2cb218007087e060c4ea802d00be1f8475f98231e5904b66ff820f2256017c4df4091806a054c04880852d7a039e01a808501ce5a64bd4834f098e4314853802d012241141398165212e122c0964165ad325ea426390a7005a0d3c8628469093a0e2c69f800504e604b63068de8812316ccbd49699012217d201ac18d006a02140d29621010a00d40c681a5037a009411a96992f525ed42d9812d093a122c0cd90ff20aa08cc13880650426221c442881b23b20294991817902ca3c3a0cdc085006a063411a81a505865a6424e85b300ca066a161d7a908d25a6424e81bd025a009416190630716001469742c3837a256c00290771a5e22544e1829d85c241e211ac963034b39e40d28fa52f6a087e4db90c2834b06f47d2812d208906360a981a5010a063474585f5043e365c02f800b06810696042818d02a617d410f81a52f521a8c0128271046a37dc2448e1501da221c65993f7319a384cb7f92a31c3508d6042818d02a617d4c7a821faf5211a47348dd920aa122483a8211001634ba108c23f0fc613ba0d2d7a9208a425c73c8489001624820c6c085031a054c2fa97db034a5884138806525e263d46db41a587ce5ea4b4c97db08d212747ae840b1cf237a4014827100ca431cbb08eff034a429c16190c90a8a0c4c96f41a592b6001c862893b1a7d063604281a5005a0634b4c97a90bea127423493c70716084410f82351c2635ac3f080071e5108d61fe83e705860b1210fc46907ce37a469f8231000e431c77f838905da49fa108c4691cd23764697805b000e41e4bb08ef0831b00d40428235034a00d404286a301ce08440168dbf1ca23e5c7dd805b031a08fc68780072d1a3b32108c0e7034a00d404286a31f2e087c7dc863d254603ea0d2c3e7006a0214351877d037a054cb4c97a90b6617d424e84f7059a0c440d2888d04c222e424d85df02aa05441a9817904223a5c6cb8ea512b6017cb478ea7053a0b8416f889516a20cec5564211804a09c403293ff0421069604281530bea0c44b4c81a51d2e18646cb895b0b56017c75395c911123a8a0d2c08502a617d4188969900ca06944ad85ab2b920cfcbfb89d8867f63d470941a5804a02140a985f506220b341f38dff034a1f848938f1f0586001c897820f06b6355a188d6bd059b5a64822840b214e39e46f495c912b601942d590c7218a131486142359ca263d46df4153810a00d44b180e681f71ca47df40e7806a3e94042d62701f60cfcbd4848b010a039cb79409186de5034a0b80ad0122054a073d7a908d25a6424e838b01cd021607d833f010a5a64263834f2f6a001410d85390e5e08068558d3b215a08cc1d5408f811a49c2042c0fb010a023c00281bd0dce595c0f087552c3d04b62d996990d460dbca0694cb2bda1e7437982a0811f0cfc07d821b0825021607d833f2f52122cb4c849d0b665ed403781bd000a086c2338201096604b44fc823512b6121414e94db07aa15940478085011a2c245858af1136a2aa43ef822f046613d4499853b1d1d04b6259846704360014bd484690b665ed4b4c81bd086e256c242854f053a536c0478085011a0b340aa836d025a04441808347097a2304659831111aa157a21bc4372c3a07843aa8e9b127a3a62259c46704360014bd4848b08d25a6424e85b32f6a06f425982530bce256c242854f053a536c0478085011a0b340aa836d025a04441808347039621e446284bd20ae416482d83d5126112f61f683f1082e145c2c7446784365ed423389ee896700148298d2d20820784b16800d1dd9086ebd4821b0122505a233d5c90909083610695ac881f5a0c258823306e10eae00f81e12672)) (q (ReplayFast.packedGroup 6 0x45ec13d894b0a5a09f605286df09d6165492e42778a6e00b41fe919f014a0c048f8830684a700b4254983f027f04dc13885290a7604fc41142498d3a560a11ec27b095246a4659892f12ba50848ef423b83ba240a107c20f2c3d088e1248374843b427484c821183c6090a107c0350122165cbd141ff8c7e0fea0fcc64d27be24d401680630fda12c413d883f25ca4eb418085370e021b743b241758e4e1cbc85e40cd84f62472060c4a910e5024604880c12c45024601a80c1012203340ba40d584e2009443c888b01a905d6c47817530aa001435280250f4e066e3b6964482eb0094bed827109aa087a0b2c7fd25fd033601a80c1311e03340b2869713660df20b2c02502ca09c426a89e9218105960129045028741cc0f1829d236d033634b863d14de58d2065c7231d410306b0f8091006a018c06581430182059435289b3000a05d4bad801100c6009435289b30ff623940cd91c50199066e8c287210caa07fa0b2c063004a1fec47287f510921fe4491888b10f221b401a8165028207e40cd967f10e61284255853308e6002c12981af047608f435798c327ee24fc335866d039609dc6388575066622ea0cdc063004a066a0fcc03502ca018c01287fb11ca1fe444581f9238a59fc0d8903e83f3018c01287f910f2066e0cd827127ee1354866419ba0fe24fc824416580c600943fc888b10f20594b3f906b03c646dcc67904282cb009483697af22a103064f786a513660304854414380c600943fd88e50cbe05941e4801102864714b7941438e4243648c886290e52488c8c940cb81961a5c0a183290825050e03180250ff221e413884d527ee59ba073c025223a078c9fb875504d24f7483040cb830e58ca061c63d14dd02fe3919162813b1ca48384091806a039c04880bf013a030c75280cb01df002c66f40cb92aa365a061c09d017e024401a80e7004a030c06580ef028637a449f8e12828700940a184750422002c6b5893f1a7d050e8a281e3236a5452077c0252186459c0f191b705c245ca065c63f0016193c06580ef1bd233144a682e11c3103be11f80ef08ea0844c7a985a81df06446af40cb9c2a63d49199074818737fc894823f004a429c10791b2813b02fc0488035013a030c065979b028603bcc2f41438e5e39f2077c23f08ea574c46e91d9035e002caf540cb806a002c065801f0abd032e07387f91116032c6c78d9b0f0a5ddc3528d8c81971fe4436800b0e5e0f72061c0e71b263a6c11f81910016337204ec0bf012200d40738025019603bc04e800b018624fcb6d40c39c4237ac4fb8cc6813b00943fd88e50fea21243fc887910da030c2ce98f52ec6066c34e81f903c64fdc0d791b704d208ac4f9822306a6050c0a28079013a11520fcd0cd0e46461a0cdc0252ec61fec47283c90e5e435a061c02503f2066c061823f2a2a46cc0f1915505c242d2061c0c3216e4544911867b2cf23de20cdd159043a454a077c0250ff2222c43c886d001605d407787850d4a1a746ee8e272eee37ba077c00b0c7e0094077878531ea5d8c352869d210d03be13e92230336078427790b701de457213ed15909de35920bac0250ff623941e482ef2c1d032e01280bf012200d407380cb02ea379449f8e0082eb00943fc886d02ea5d8cbd04175a23e087488e40cb81ce00943fd88e50c7e05d41e489df01965d8c91189da82eb37f488f90a513a2448a065d1212ec644e205fc091019602fc74b826b02e902fe06580912c6a09acc1d826b0d2e00d407380bf004a1fe4c7a886d10f260fc13e800b04fe03bc8b6917f0c3635ca13fc1bd03c2225a13ec0252cf6430205fc26b0016193c05f87010e1a09f413f90c522f60e9c6b7427f804a09ec25686db0f4e24d213ed0b3229a150c8a440cb812200d407380cb04fa364c13598fc84fb190c01287fb11ca09f4135827f079218c46f787291c5909fe1358e110e52379a13ec6431bfa0f24702922313d9032e04880cb04fe09ac13e427fac76032e048803501966214135c6591215030e63a8879004a5d74135872905c2030c8ab426ba2aa458c120c1e301dd07e6bfb82ef001635820cdcd3d0e5235a2065c0e7004a1fec4728c7510f2190c06583c903361c84857913f226a488c0f180ef2285066e321869725460cda065cc7510f20094065911d03c6620c8909223224a03bc85240cb8d2e4a8c89287292149024601a80e70122032c0cd8df721ee3a2c87f8475042235340128003102246c40d0c0071e1d066e073827f03363a247478475047e574c0c888dd19b620448d880071c65066e012819b2ec65d5a0cdc02521f208fc8d990fb05c24252065c0912c621ec404895f3012200d4073802518ea1fec43c88e52bf6066c1e481a1030e032c390910b213e59e47b840cb826e1c84885909f2226078c32a80cb01de445a0d0c025030e0684390910b0d9a427a0d0cef91e223c5c0f1892883375d3c84a41538ae6203ca5940918f6202440a9803501ce066c0d081f904823a9411f8191000e337a120c03503f211c406d80e70efa009463a85c312560904b52823f0f8e1cf43724241a2e611c49aa856f047e1f1c8d98235870e09020fcc471026e14cc012801f00521c9c3978e831c8607e466c41a188e20684b11803501ce11c40d086970d52009463a85c331ea1fec9aa886d10f2248c47283cd030e) (q (ReplayFast.packedGroup 6 0x940018811101211c49ac851703be078405c82bd007a01f408bc2d9022e5e92108c91b0ade00943fd88e5095253dc20c84550bca14342df85a518e6482a0efc47126b2001c69785191a69072602d9745039a1c8c0038d668177014c92c802f0bb263d405d805b004a31d4001886d101213bc0e68eeb07ae15cc0e48ef2839b505c115819083930724776415f846211c431081b301020fc41f685bf05c20b740af856f1202149a05dc053006a5cf42a38053005e176405d80252fd20e94b8f40bb80a600bc2ec805b004a1fb440d81cd017612a4bf486a506de503413480a502f2055e4c894fb02ad07363fd88e50cbe099424e83d303921a9439187290c524a8c7a141c98c9e48c477a40bb80b60094001881118ea21e43fd88c71dda3c3461c8c3b281a505c23882690456020403f83f1039207348d983850b9202ec0ef8309135d08066a492231a890356352863f2546601c1084053806a00bc2ec81bd00a6080406a8e7b1cee39f40f183711cca1a941b79417074a08ac000802d003e06bc73a8cd910da0014005857f271639cc32a97b686e300d4029820101aa39dc73e8e7b03c601b44a882331cfe06bc9ed886d10d20d4c47191a7042609a438b81238d3a194c3e48967130d035601785d9004a03540f181230eaa00941d290448247078c0128755004a0e94bce40d580a643040298201006a42d4012802f0bb206f406a904706de505c128812300ce433c1a484ad0b22481215cc1e11a81035643b80d484031bb4100869700a6009403382b92182110486081e3004a411413893f710e2476420590c727ea0cbe0068efe8573080403380250d2e0ae422081e3004a1d54bce42b980a659c2128c72721a5087e11881ea8403014c01a802f0bb239dc85a8201004a1a5c9f7967b18ea379a100d0b503c600943aa904280a700bc2ec80530402087ca0b836f04a2048cc1b4251a82e0dbcc0381238d3a1f24bc68122848f413ca8d903e843f080434e8053065e00bc3be821f185230ac7328e7d1d021c74741951b1cf20df4739421f80a6087c02983788403014c1978035005e17640de820107fa534412383490dda16440168908848f091c73f8e651cfa09cc1198a15054e11bc66c800b1ce5091e123821f843e4112123c247136e0dc486b4247848e1934c7b8067005a412c824844f207e18fc48f4247885e26dc083420180a60cbc01a802f0bb206f410086a506de5034a0b857f06920ae4128859105420f141238e7529a2009448442478c9e182c3cb420180a60cbc1008e7f1cea399473e864f00da09cc11985f7111622148ec933919b2002cbe48e7284030cbc029803531ee0de410090c3208a24840058246840342aca689041142a0804237800b2125091eb3f888b0c9e019c1328005093a5f241238de286f30de4bce437d8a320aa21bcc9b72ed1014e197802f0bb255fc029434fa37e4f5a029c0530e2e0d0631e823d8d2e4a8a029c63d0d2e0d0402992a3305a06f411e83490562432413d80250e950d261b7940d104e505a11ec5910a5a08f486440538c7a1a5c0294341867a18f434b8a6f214d0cfe39090de867b18f434b833794de5e1a199d1ef0bed0cbe01a95fe84f34f3c1d9426d8e5e588208ec93f0239072e84e9223214105060f1859d00d61fe43f891b7240a21b443c8923108e1c9c39081af27ee072c0a0838304f209b436a832f0cd619b43ee857524c90ca6253887286231c8c6ad4307895a49da177c1e1003e1e32175d1f32c2d0b9e7af91b921a50b8e0f0878c85a3413c8dc8f4e859b4fd486842c385da42ea073c5910a59024616180e701210b0e83098f51bf908f611e88de85630b8c827427f895a0dc213ed2a31d5509de00689d484a700146d642118d4a18fc9519836819b41ec83b864d0199083e91199070a6a1d020fccd39027f00146f141238f921a744c387970ba61eda08ac7231c1d024688e90610246447a017c20f2c46094c0488035041e6154254988f005a0ff43f694f7027e32cc29b811503f21a9410886530f92485ca248301233e09a408286ff09f600bc26b85fb2bb108461a694f70ad200b43f6881b2a7624dc47284a9042226cc8b4827704f620fc9b782d1236509de8b4827b0a5a1b6c05185990b2a255a108d0c52fee43020fcc02d0fda1cfc3be9073042209da08ad85529ee14dcc47802d0fda32cc254813f2fb61a9408a921728920c048cf8269020a19d49514115805a12a409f97db0d4a546c326865f29ee14dca9d893704fa04540fc883f034b06948bc41f986020c2c3b28f830f721e8208ac34d005a12a409f97db0cbe1a94a8d827d03f253dc29b953b118e239439f813701ea0454180883f195632a488091710832114c1bc91ac822b19343b294d5022907e631e81f9306909f61a694f70ad200b43f6881b2a7624dc47284a9212e431413d894b0a5a1b6c051846d08de16644ab4277869a53dc2b4802d0fda206ca9d8937095241dca93973304f609f2129c091006a083cc2a84a9311e00b43f694f7196604fc13b82530d3a090413f872921821d34b2f427f936645b2120d073208a090483d4253b11e54ec12986a511ca560cabf827f22ea23ec882427f91ca1e6439490c308de425a13bc02d0fda32cc40d94f709521df413f827704f660ba13fd4f7069a15a401687ed103654ec49b88e50952) (ReplayFast.packedGroup 6 0x54ec47282050c7e5d741948727001609fc8708d450c9a242c3f790d6840b5d74034802d0ff2222ca9d88e50b3a4814ae983290e4e05bc24e8469213a4284102869d0c961f2484d86ff04664aca0e2c0350bb2014c01781c5002a00d401785d900a60714034975d043e09f4bc3800d0b96105c11e8de30f2234e211ec59d00d2472c390965921b2007c11e427d805e6144bc3421f806a00bc2ec8053038a5d74034821f001a077c6f787911a89077e2ce81df1a720904660421f80a600d401785d9000e07160e2863f043e09f413fd223300d09f62ce8069001609f413f801f03be48149b590ac84ff0044660427d8b3a09f48568d452676007c24e89aa84fb08c42ce827303be07ac9b58d3a843f429400584311a7a172c0ef90b8838b5d74b78821f0c961674034827d3022470423881c504fe007c4a6823d139909fe9188d42838b00140e2427d8a3618ca10fc21f04fa34e40ef909c84fb0cfc0ef8cf11a76146c32792313022350a10fc59d04fa424c84e8265000a09cc24e821f1bc509f62ce8069000a071423882412382091e28d8f04838b369c6f2851b038909061189901238e0f4211ec59d00d21fe4902853311161274234820482df16740b74205a84e25bc3ae41df803e078436441c58c9e10f4adc853708bd05be01680910a660fa44a3411da12a03be0088de681cf40fc0088dd280a700d42ec80532eba5e74352806b000e5964066c01f0edd02761d4820480a700bc01a85d900a601f403580cd013a1a9407780e72a761c9c4728721065203dc08e8143802237c208ec6a5213a428443982910c965d6207bc06b2a762394194859d0e4214ac1a9954121bd03be3908785213d039e849863f2546606204ec59d00d640fc0088dd3013a410401687272ec6091c34b9048813b002c99d809d1a5103362ce806b0cbe146cc0891c1012211c4bce80cd0c7a1dec4e68005129a350a066c6a5066d027624e801f24090246016953b240a23dc463851507fe0fba03ec0352eb9014e77e80530c7e18f477c8f030c666042029cee90d4a4a8cc06403da5466002017c053006a00bc2ec807d012200f43978e9f005a071407b806d023900f6048807d007a014c01a872f019a032c391802d00da1fb431f809d0c9a488c4a18eb2819b18fc39480f70d4a09f204ec7291d6d024604e809100fa00f4029803503be3a5c74f806d0e523a8c0f193d30f1a007c66f84331d565624723409d807a024403e8053006a077c39485f9001610c474f8eab19be562403681e127a6391a048c07d007a00bc2ec82dd03be39a4a06941704d208ac75196eb003e03ba03ec03d00a600d4017877d00fa02440b7872f013a0194138823c813b18fc032827131ea103c3098a0710f2222cc66967f013a546c911869722b1027670880051ad1024603e803d00a600d401785d90122077c012809d00ce0ff40de872929ee54ec29b88e50286083c06683a50692039c8b440cda0e65fdc83b4091805e1764029803d00fa1cbc31f80250e52024403384a90fda050c3269223246603320a1d07b039a002c6b940918c7e014c01a914d0c9a48ccba2407d807a014c01a814300fa0244397830304e2019401298f50ff221e444593f72cfe09041359166848300447114091860609c40328209004a1fe443c888b27ee0244b3f9131226e09fc3219223226501f601a872f0566002c181827100ca00943fc96830cc621e4119807d048235b41358d7285670c0cc09827100ca0094c7a87f92d06198c13f8879046601f412082b28607019401287f731990ace31f82b313d6488c485913884ff009403287f9111659fc13f42b39c1200146ae4143804a00f41f38053005e176415982dd03be050c1d291270e5245b432c84e52465050e033802502850b7601e80530c7e1cbc394872305ba193c919907885bb18fc83386a5254644ba167c0151e5d0ace012803d00a600d401785d90e5e1ca404e863f229a19349199068807b014c01e826c82bf00b43f0806d0e5e54ec3fc800311ca231c436881102bd07161d28ea282df09c403284a90e5e4bc442d8309004a14a429d878702dd00f60e2803c848301944a6423d8796078c8a24211a28e45343a89148813b41a41d29144807b014c04e9737005e1764a0b822b007a019c01280530e4646cc16f872f03630034797409d80a600d40ef9742807b014c0d88053007a027401282df00ce00bc2ec821123d20c0a108c053007a009404e806710ee21b416f802f0bb20454b5581df8e5e014a0e4c17931d1045606d847103664d64115941702f90276029803d006a00bc2ec809d31ea1ec204ec2df022a31d404e886d056606ccc05906a813b31d4436865f05be06cc115823f282e41b4b9c823d013900f601e81c580a606c613880650177009433182d50bfd01f60d682cf038900f605d8053006a00bc2ec803d06060454a0b822b00ce1c8c0c88007199900f602d80bb004a014c01a802f0bb21df40e48139007a0e940e6872300fa001c6bc407d8d4a1c8c3148729000e4a8c6c1403d806a00bc2ec80530392009402d803d036231d443c805b004a1fec463877d08e20fb49ac841704221cbc839824120c659e4ac48f52807b014c01e807d20b104e600188110ff624b423a823f0d6a46cc04082e1067501f634b863d254604e201ec035005e176402981c900b6)))) (q (q (ReplayFast.packedGroup 6 0x413c0c5c2432095024601689c700da024467841858e5e00d40d6802d1dfa146c0b281e1083e17f44278871041a000a0b2c0352c1d00f604d803d02ca1cbc036802f008e04dc0c2864f2cd6146c0c3801f03c24ddc3fc800310f217f4c9484170b9648c486b41878efa303c60681871a860aa41c0418580da34ec172894c82cb1cbc01e809b1a523ba40f0851b02ca412423789f5251d059634b863d254610ba01ec09b006a06b4397802f006a429469e8efd003e078428d803d216e08cc99c884f10ce105c65985cb325242e201ec6970c7a00f204dc007013504fe2d8818b02a10456bf595fe8137011c04d813f022a05940c2827f800a37da0c2d6f302cb011c04d813f022a04dc0af812b030a01b401687f90e4621b479782df264600140168c1f1c2a223c0b2418585d604ae036872f005a54ec289885d012204aa0afc4132fb50456016818504fe045482a87e11e1d0456016813702be018477882df236a045213fd097208a3bfc23882310332431a0c2c72f00c200b40c2903f046254ec3fc860d11ca222c1348273042a42741a981232c7906160308471030a08d62388061005a54ec9ac88e502c31444310413f8136011c017813f02c2063412982eb05be00140178dff0c9e614470b8273066648c470a416180de01840b0823521d64154787985105be26fc880423580c201bc238823504620acc16f87e10366233413f886d06a6239440b862127460202159c23108e2018478f864f30a25edc2e88f2c846b418c327843d05b9058684b90a7208a6144132849d056504fe04d802f046a1cbc15f813f0586011c09b8161005200146f28db3087a562423d41618a3605840028180858700146d342bf8e5e09160028dd2846b08d4122872f00c201bc8499851087a0afcac4963c848b08c403084710e5e091428d82bda6b20fc413f88c6848b11c411880611df6193cc2897b70ba23c1211ac50700c211c4224851b07e2230c470872f20824984132409b806a615401a81ad005e026c11a802d048a3c8c3f090b2848b00b4b0987e105865c3204dc09b046a0014705423d800a379a11ac005134d026e0d6805f0136446c79190b330a20b7c4df91488137026c11a8029048908d6b0d872f0e4e10f4ac490bc81375c3404d823505be4294c2890b8846b3c74c288f24835b5d14821416582ca385a048c51b080e02420c2c02d030906360028dd882c301b43fd87f523664d643fc88c7105a08bc236846b10da0fbc07480eb0aee0584be7818c80a7355c0028dfe808f011c0d6800b00a600d42ec82350c7e1a94951982b00d600540169839047a1ca416f82bd1ae508f601687f90d4a1db469f4235808e06b4029863f0d4a4a8c3c28891214d06b611a802d008e014c01a85d90016615403587f910f2222c133823d035a09248624267a08a0b8c6974235806a17640178053008e06940058267066e08d400f8d570faa35ba11ac34900d61fe43fd888b11ca5ddc26a966704d208ac1b891290faa08d21b8c739030e44aa1a4d0a70faa431219bd0630faa41da133c06b04ce007cb2242678ff221e4445823d208a0bbc697423db25246840f08d3e834b446c834800b0faa004411e8d5f229224ec705419b83c200b44ce82df141e0cc4ada87ff061611dc2e2851f2e99011e0299631034a011c02980350bb2615403582670d4a00b43fc819a84cf00d40298047034a61542ec806b005e1a9401680530ff6239419b82670e461ca41a4917322fe45e4237864d0f920a449cd84568693252c23796a684cf00b43fd88e5218611bc22b894b093a43143258291044a524c37c91bb0e22099a19bc3370e4655fc8bc894b067711c40028e18866f0c244a5957f21890c2623882eb800a37a213ec02d094e0bacc94423b883e139a0dfc1e10462557c153886704d246a4a13849d2c2d06960238053006a1764c2a806b034a41540d69096834b00d42ec8053008e6154035802d0efa1fe449581a52fb606b486182332bca08ec39a87c6835b00b43fc88a3111613543c69667037e06b4290423b80d61fec47287f91256222c237977704665794a229355239e31ec63b87c7070e129424f841b0b2a4f6211ad0c52eee45c20d2c02d00d61fb431e97db308219344a1845b0349087e3df910482cb1fec46391b3047646da023c2350bb2087c02980472c8a007c3528776808f09f411a821f00a658c401780530bb2011cb22801f0b96105c327806b0ff6000c0c8894d26aa4bfc2fe822b08d211c430b875d001a3852023c64f008e007c918806b0ff21fec44592ff20ea45c48d090c2808f193c0c38d6d02ca011a11ac053046a58c215fd03f1bc6181c7ab42358bb2087c0358053046a09f4327843d000a001c1818723058a12e4ac482bf00523e12181d0c71bd2537477f427d80a658d211ac5d9043e014c11a827d04ca10f4002849d0c9e01ac16e8357030e2234913846f2fb90b766ec847126ce00a43948f532b1241ea13ec0532fb108d610f827d04ca1274017800530a217640298235056743146f4827308e208c49a042358c9e01ac3be8dd9030e11c419190752f6e4bfc42c886d1256207440c81b30f8e1cdc2b791b1046909fe43287fd30f509f602990a6843f087c01a80532e8508f600f8d5e843f014c102c0352165014e3978052838b510c0594053806a17640298069038a) (ReplayFast.packedGroup 6 0xd4c0d78145109621b204dc1e30d4a425469e80071dfa146cc0085592b1250bc20b804d109e043c115894480a71a9400f83a50bb201740664043807a00bc01a8053300e026c054806d2f0e09ac32c801111521bd40218f5f1b663d840f18889027a4f6c7b185d906a606a2021c8a90cb201b42ac942f2ffa54ac24e80430256222486b82ad1a8904ae86790cd04e611d450a40a99eb6429485a85592b125ff413586592a56105c85c90b7150a34f204dd80700a600f4017803520863d3c820904700225ff413581e31ba6412c56a904880a700f4017803500a6026c81f90952132424c7ab806d2ffa42744a48889003e08c40fc409bac7e014e029803d005e00d428d80a9025604fc036809b2f0e051c7af8db32ff6055e0028cfe828f19642ac9589285e54dc20b849d07de230c47088730bb2112c4ca413f9eb6429485a95892ffa078c20b90b9109e09cc11884f1008d04ae8218f4f2082411cac4942f082e12741918091048a236c180858c8153014c28d803d006a10bcc00809b04a202a406ac00508f502a603697fb1001026e036847104620af2029c03d005e014c04d80a9213240fc8498f571df201b400697fd1bc626ec84e40a9ac7e026e029803d005e601c04d80a9025600c40f080d5001a196416e8db30ab25ff4a9b8def0742077c0c185d881ab42a406a800d1bc904ae054803d2f0e003432c814703c60b740038cc081ab078c036847104625bbc196888910da0d4c85688e32722261a054cf4f20825624a17800d082e12741918dd281373c0477d8ee91d76078c32c97fd05ba3c14161827319e206142784091848a34a2029c053006a01d40c3904280eb00d477e4053806a3bf40038d3c808f08f469e403d80ea011c01e8053000e02a4a0b822b281a09a406a809080eb00bc023803d00a602a406a97d90c9e12e4a0b800d013601d206ac72f0153014c023803d282e08aca068269000e06940178047007a014c00394170456503413481570c9e003404d84b92ac5026e3279417281a0dbc3528991073602b40aa9369082a16b4054405380a618fc01e86a525460b1406a405380a60354023803d282e08aca068269005e0dbc09f872f2fb20246153964280a70354023803d282e08ac017836f2a82503435280350062002c04897eb0e5e5a7c029802d05be09a40d991b310ce01848d48cb3233e0c2c4dc802d190e1c8c29b809b1f09014e875912d033211c402940d5807a0354023803d282e08aca0682690256066c0d2c2a70ae1066e0958047007a505c115802f06de00d4aff86832a82061437e819b094e0ec20cdc0050336431c6f484710331066e390881d1be1061631983891391059612390c48257011c01e941704565034134802f06de04ac0ab813f8032022c09f8155029e16b405687e526d202a621a80a882af34ec00f93568257011c01e802f06de50343528091302d026e0c18995132204a44a9409184ca00140568156807b00f400a8091005e011c01e800b0c7e00d40b28185013600b4095806d033607849e9802d13ee281c3fc87ed04d221e48d491e30602152c7c2419b99e61fe4394886d1ae64c8c326890b1ad904ae016800b1abe3c8c0f08a0f06020c2c186914d0022488c705805f0255026e0d2806d05de002c6ab87d5013635bcc118d04830b059401e800b006a34bc834801f04ce01840088dd882cb1cbc048412b805a281ca9d826904e623442a58f7a81370044218818310be16b421f92710bb607fa048c03d002a00f438a8091001600d477f8d3f216601b40c2409181220044036800b2cae253409581808123002c1f38035012201bc08e409182ca34f201ec035013600f40488191003e066c39790f720aa01b40068df704621d0c881423ba3c60c042a5419b83c2007c01a823b0e5e08440cd42dd80da1dca0cdc2dd20c6066c0068dd885bb193c0068dd9003e018415fc47126cd08ee397823b20d109f60068e0a847700340958e0a83231cbcb214091807a026c0489097006a210c0c89094837f052caaf909d0e4e219c12190a0832340fc036800d0f22378a048c03d013600d404881911a7e411485981bf0476430a0dfc1e104fa43140df82b3801a37a20c8cd3f03c242cc822806d214e193c00687731bd10246048801f00fa064410682a980da107c001923f0a1e22fc476420d801a374c0cdc06107ad06460cd806d067a064400688a88337007c820800d1ba611c4030876a830f00340b2cde70257017c3c8409182ca02444e3806d005a54ec393851310ba35246a28d430c9a116a048c047026e34a469d81870a32351a01ec09b006a00f4106809121ee3c3c82a8d4d05be04aa048c0350122590c0cd82a905be2674198845112990aa60f0802d1de20846036878c83373c8c8348c9f193a0b7c4ce835b324612740cd82730421024601780352c86078404882a905be5a5c4a6886d00da2314831864f246241d40be91ac855300d401780911de201b4177409183c2007c791906922360b7cb4b835b10ce4534659992901224522106c03d013600d469f90b3208a01b477f818583c2007cc3f91b6807b1cbc01e409189a2172c9118677190900f604d803d012234e400f81e11df240fc03687f910da4fd484f412b80da2532048c0350d1100f604d803d030a1cbc048812b035b0784774851b133a23b439384a71182)) (q (ReplayFast.packedGroup 6 0x238c39482df00da1b340488269038609cc16b8353013a4b8c973849d0ce502767c381231f05024643491a710ce32cc0e382d5042d01f60f1969710d6228443491a710da20bc39482df00d61b344a6802d00fa024404e80a92c8a0b14a1795890ab20134088810f060202b4c6282d68153036c6828005001636dc03b91da813b355c00590eb000a04b46ff409181b63d4c8318d2f20f60634ac491db086605f203ec06b06ae6224290407580ea00a43918043006a452a03ac07500521c8c021807d20f101d6014872303c64f4c021803500da452a039c0111c1500a603a8073008600d4859807d208a01b40f1802901220bac6f48d3f001a004477f926f212d024603681e300525bbc118891910da636cb7593db218a238c189826906a6048c864407d8052011a039c07300863d7401e8043218201f482280911bd2004484b841d006a42cc03681e3005a001409f8d3e8123010c01e90c103c65bbc0a58867218a090cc1b407d808600d4859803d218200b4023407380e6010c01790a71eba4314bfe983680e701cc021803d00fa01b404e90c080fb00bc04885d900e6010c01e90c1208a3d74352836f282e060c03e8991029e022ca7e409180ea01cc035804301220276444823105d6267c69f409b84a633ca048c07500e601ac02190450d4a01f4220801f1a7e00140058303212d01f60068007002a37a469f9097003e1db4238858280eb00f402190c080e7010c10240478d4a01f2021c72f008301cc020800b0d4a010c01480f5006a011c077807500fb11041d2806b0bb101d601e80d50081011e352803d00de02a403087f90fe21104436887911c235040e681e109de176417390cd04d6190cac390a90652433a020c0730d4a010c0148035008211041d285d900d601740239094808301cc3528043005200f401a90b5213201d403e90a90a7e0274020407d807a01cc0218035216a01d46f586a5005200340208f0103c2040408c90d32a3e1964919862925aa23143b6407580c211c4bc8851921a101060208dea80e701d4021803d006a01f40488073025502460218029006a00bc01e809100da1fc447087ed23521fe44458879013642a429f8c87219e033406ac0111bd503360368043005203d401e82310c1a085413483530246002c15c82e6813700a403687f111c21fe444580f5002237ac118860d2bfa085413490cf06a61a7432a84df09a2048c271991881230f9c85a8073023901f61f390472086078c03e90410122018407340918a7e00a407a87f90fda4b9443c84a703160b4203ec1e3005203d40088dd300c21fe49b18879047e0b44135904880eb01f403a80910e42427c021802900da1fe443c9383060a1c840f191b726c61ae4137822f045a01cc4a4802f1be20334006809a819b00a43f691a9260e000c45f851b2ff60fbc20b80051a76172c6a2409b85e230d461988a4812301d403e8043207e026c6e98091001a580c774409b80c211c4bc88519209901d601e9670808f379c023800d2c063bf2039c05f0d6d010e06a809b005e01cc03a800b008600b40088015074a03342ec8cc101ee33c206ac07300ea002c00880a8813700bc03980750016010c01e8035216a3504008801503c237ac7808061079609a4a0680f70bb101d60398043005a026c1d28035008601cc04d8129007a1764035807501a904a6352802d212a62cc34388d10f15026e0178073008600f401a90b51ebe426403a85d906de5034a0b8183029e09a4147828304560e6c1ba82a70e4e3504869812906320432039c09b00e604ae00896da8137026c0a0806d0256010c0168458828304ac0f1804300e6026c0168f4f0022374c030800b1a52108409fd4470fd904ae0218073013600b401e802f208e3d7c0088deb025617640058d4103c264b430691a9196609a411d412b805a5d8c393860d219a434c13986432b0e433a04dc073008600b401e8035208642d40088de700be1162039c04300fa01cc81f806d005a00f44cd809a81ab00b40a0809b8fda1c9c10e90a080e7026c0f1807d008600b4017807300ea176406a806d0e4e1fb48d48cb32b7e597c29b830125d23d8c1218f6681ab010c03e809b01aa374c0028d29041a06b206ac1e301aa06fc81f40d5846a5e7204dc07d008600b401e9047213208d46f580050552350203ac06b02dd010e01e804300ea002c00880a9013637ac0668cc0813700bc02186a500ea002c04d8011027e02a406a81e3019a04ac6a2413f852213442e681c482572b546a1826b100103560218075001600440548061002a00f46a08f01003e078400191d9059902a601e8035216a379c0298d3c813700f401a90a9214a033469d4075808600f401a9787013601d47ad8f5f1b6603340ab4075805e1a9401e8075015203340fc80d50cb21564ac4942f2a6e112ca538995021e0c6418f85d9015a13849a282252926088c6f640d58152033406a8800819b1a9400f83a50bb201ac06640a9807a00bc6f59099001a3c0428d814704a101d6352803d006a42d484a80471bce007c00680750d0e146c46395a4813700f401a809b1eb63d5c7af806108e2078c0298cff000e3aec28d91c107e2167446385d910ca4faca0b409b805e1a9401e80352ce2078c029809b00c2601c32c85592b1250bca9b844b132a043c2ec8179015a1674112985d0456) (q (ReplayFast.packedGroup 6 0x90673480231ea508be74590551eda1ecc2f941cb9fa23f6c4ba900a82cf019c0308d968157072c055975d02cd01f6268807c83971cbc0b3419386ea0a24a6f416781566152064c8e307a502ae00580c90326059cbc1822f039600142ce80ab0b95038601480e083971b3c80e823b0356072a11dc23b1fb908be06481670b96105cbc18193212e407c17594bf118e133410a97fd1eb9077e32c82148157105c39080ab1be1059e004822f0326032412281df000e059cadc8537087a193c035814b08bd059e0038005026e09042ce806b049637140b38ed2849701ac2ce824b0e5600a46fa81671e15092e6e68edf02cf146c0b342418cba557498088af009e5544ad341df819208bc12280050b3a064c0ef80590e561c84125902504823fa401490e284833fac014824083bf09140c981df04a63fa4811802930c5094e0c9822f048a077c12580050b3a1c8439582531f9600be0178fee84a701048138241848237d2020c0412049092e7eb9017005256820efc193019208bc12280050b3a1974078937f2f3a077c7f4897b1bdd077e0c980050b3a01ac129824b03bd094e39596270cba094c4bd8df484a71a5c3d881c5246d092e130849504963f9c6e2846f0e064b6a125c65d028a22a46f6847105ba02ac3328b8c848b064c0648fe3048a016412542458326091482290c51fc6032486082470497407c01496a0848f19743e9955d2186077456a82ea848b064c8628fe301920914132849d00b2407c01482732356432a122c1931fc608bc03590c1042a1964121901f03c60b7417542438cb20014be9423d8ef20b7211dc029100d08be34181938e5e00240c980c92d5608bc112423585be3cca117c0050cba1f3c39190790f624034238806b04625edc445966680b356e421e826500b22a9a0c9c009032608963919181207200a48064193819201ac09b865d2f06102437082150b2662ec3048193044a00144578495045e08d411d81412cce222c3fe92ff12ca385211dc2611fb641d4237870310b22e3211ad00722ce0514839422fa01645c40a29076844b1024bc18ff321fa43fc88087030e5a441c2b090552eee08cc44289270d6611d413f41cb8fce1cfcb7681cb100d032600480c9044a1baa116d0c3285237a2112d18101930324111802930d200a4b4e4223ac4e58aa064c215026e1824111872f0b3a0324911866706a659b4bc0961e81931674390872f2c3e3d9406490de8447087410a81370c12196403582231cf23d74011830926cd088e09b86090cb201ac3918ea91f0a008c19d9366843b5bccb18421786d60a344b84215b10a6102108c19f03ea0ee2084c16b02a901660fe85b9000e042402c420d90aa4bf2102c06126cd07fe036806911b107de23797e4819b1aec06641e18a4625f20efd0cd028a3f920e6c7291419024e0499366815711c48e4990080b302ac02c41c78e06215a0e2c4710ee904ce3788132817f071405f41858cba0614ad441c58e52609a05fc0bf2179070e1ae844281871a6406141ad8cba06b446541bf8e46465a0d6d6b3117906a61ab8660834b1cb43949164830b54dc0c294d88337428c38f909e82df11bc0b7419780c2019c0368d8c832b0dd41438758831b079ca4c418b85da4a320c3c7291425061631384da82df51ec1f640d7856e035a0abc0610495052e1f38184828f19440ca41458cba5f5a0a0c209111904fe1048882825b12241ce40e78cb6039a095c113064904a632892308247120427c40d18c4e034208ec0210769044632e8684821f19742e741018cb21bd207bc6410bdd03d632d9638805306ac01440ef80ce065a073c3db0af50396238972a81ab01a426a40478d42011a066c64f0ded02a6396809d8e463ae204dc72d0e52463a048c09119b2008c67f409180360074721408383ee2a9c9b085b880fb1a7432a84df0dfe138c3e4991880eb231c28783ee80a711c41f54049a3924f5a023c65509a2172c148955b0166089428280490106551a017c02f00871cbc01a403d89824cf2017c02f0052589a01ac0292c5500be7f18029805e00a4021803d06bd00be017804300ea00d4023807d1e4600a40068e0b012241a400380531abd02460f1805f04625bbc44488670e520242023c0290e52011c00f807d0086035404d8047003e00b404e807d0086033435280a9285e1964ac4863b093a105c1fa9645000e094c1918f0e819b0f8c778409b808e007c0168001013a01f40f18029008600f401787290136176406680d5855e3cc2066c0a9009b156432c9589132a54dc2c5804d089600543f940a99e3e001c6ab409b86ae4f6c118809b001a272a023c07d0052010c02380a903c63bc40068dd900c21e32054c1e30421027603e807500863afc04e801f000e341204ec02900ea078c021804704223d4a03ec035008600a403e974281233ddc8a6914904865ff488d407d8052078cb4b886d105e219c659872905be01d4021802f00fa1764048809d030602a4016801f019a0dbca06814f04d205640e380e506021e0a066d07b20c634bca179589031a002c24e841706464152054c02f008600a403a807d0bb21ca40f1969710da024404e818310ce32cc8d48a0f27ee011c180826920f61d142a59062813b3d4c7c383a5000200b400f8f731a0a1964002800b1b6e25947b6409183c65a5c43588a110da) (ReplayFast.packedGroup 6 0xad2045c44d0086059c0c28ead282e50341b7808b013e053a0a9c04d031a19644c98152831b45bc751816b8d4a517a0a9c7230e5a3aa4a2f87cf0d4a01440b181f71f1104463918131009a019c98c886d022245ac39697cb25a208aca0b81631e66024c00687b082230134104844d008d024e238815280fb25d402640598cba517caae828b0d4a537cb2883e105820b1c110945d03060dca026d629044a016432e96bd0262024c088809300220504036865d254e0044394872d089a010c0c6801502d60b7c8d981b3003a21b443488e3234e245c2f08269023e01341908db71c8e3e047c4807d08ea4cd47c1404d9d5601347c3416b80da3cac798880306424b2c75f40938e461cb4036816b058a024c3d880572205024e00689931f0a3cbc965886d003a1aa432e82df2f9618a43e88093220d05ae32e816b0332015c87f88030fce01b40cb41999bee051470a418d80364c64b84416b80da1974006816b05be06340a288030fce065e96589931ed9063632e884121fe264c7c0801d012505ae78781451e5503260648802827f01b429684ad04ea63bc2214131889a010cb2140e180c2006c05081c9240901661128723201a0164b5e865d01c20446485918081c317641ab872300d602ac8f682df059d02ae008814080b31c8c8068723089a1764023806b00865aac02b8d71058a18243d88f852596007443680d504d2047c0ee9697036101360c18368808f00bc2ec87232d5641e411287290e461cb46b88047009a4032023c04700a21f4c75440478cba01ac9a292ff0ff6007402c86a5062a011a02cd87109b1014632e8ea522ee51bc919404d8cba1c8c396806b2632006cc24886d0fda4d9c97f880b08e201349f486290f621f6cbe5800d0c2d013632e88411c2a45dc3049233001a3e04314818d1e55011e72386091d550106b748110805f08bcaff8025801600241178041000a011c012802f00b201440558265093a01340038ed28157099424e800702610166132849d041206f47ee8de3005208c4851859b03d620141399851213900be023823b00b202ac395802e815700a4055872b21a902ae118802900da078c444872b05ba19548714025845e010405585d9008e03840128265093a08ec0038131009a3b4a098c029009a1cac785404d8a362072012c0e1008e04c4395847100c204fc003804d00520dbc769851b26b24704bc880250b223d249738e56809b11c40308f0b0a364d64bc880251ed23a1402684d8827f3f5c0149050826308ec02340e1808e0166002805181c23712023d097000a37a42388061000e3bfc02390c104ca127422b88dd117e052c1f840479fc637a4238806103c6077cbdb886d27ea431a020c00b0012001c023800502d608bc028901d1f96373476f823108e206643958041204d014602887b12c4e015e238865d00da08f2028c22f2de1011e0b5822f00a25e7400282152ffe1964023805928de55743e7923303ba1cac8718df521aa437456a8fee80a302ac2ec800502d608bc0cb8007038a0854bbf805112ea5eac80e8dcd1dbe12fc238851b2382166c813836f0261014602b8e5f00a21a943958e8480af001c0028057203a373476f90230a3612b440e4057800e00c402b813f00a21a940fc872b1ed2437478580232f2d07e60fc8f572136428c01184e8838b019c0308d8e832f00140b5822f207e405c73281971ba6197423881c500ae4e647a741c5845e10ba0b5c22f203e425c004822f05d608bc7f1806102d639e402c9783218243141239045048608520b5c47100c208bc7f1816b208a05141189577038a430c31890c482d711c4030822f1fc619740558fa512ea4314bdb892b048243240b5813f2182273c86142418e7e0852117c72f2e86010e0058042817709c405d404f806a4602021d1810012010c027822f0482091481e872f049600146e784710cb201b431d8697206a001c77180091fa25edc4c44245845e013c122872f0cb2406c919824b8e5a40ea122c22f20790906117872f205508be397822e80a3517c028422f8cba013c00496ab000a08540b5872d246e08bc6e49007202211c4c5f92230d2e3f6c80590090dc2050424a82610ba908be32e96ab000a08bc03696cf0f6108beb5580570cba1c8c3968005042211c403097b726ce21b4117800720f21974c5f955d30fa3cca117c241317e3e240118eac84233764c5f8e1c82d756e4553875b019904fec52869b12c222aa027c72f009d04c62d6898680a322ac4c9824a809f02ac162822f0bb2591c0048007000a5dfc31a946f01e262ec4c9821107be04c40288417009e047c134813f1fe637247ed883d2e9104fe35d87b12f660912028d78328de1aec0048007000a18d4208849d12be16f40b580511fe637247ed900b1db2401c2388061069e115c29188dd2e2e249c09f94c080a318d4208849d00621ec412286a908ea21641e9849504c22ddc5208ab111ba15dc02887ea848b0184ba981c52d7908be00486350bb200140b3822f1cb63fcc7e88dc908e24d9c0118f4b00af015cac4422f800a059c31a822f2056398c6e7847126ce008c7a69589285e105c24e8322845f001431b824500ae08bc455824b92c22644aeb83910b4d015e07a832100ae529a122c0050c6e18d42089589045e22ac4b08391132108be0b386350f6208bc23881c526ce))))) (q (q (q (ReplayFast.packedGroup 6 0x5c32022c11b01b20954022865b0ca25fc439487e710823cc4440916d04660b7c20e953102a20aac93e404582360954351863b008a0234778905520ea41cc16f841d05fa37640028d2f01be5eea046c255011a00c4002814101e2054416f8f0f1e5636b405a8f2882a306cc0a8886d10d223148d396671f763ee4b6488d2811b036412a8019011a3c3c7958f2d19e6099c794408d80de1a8c16f808d02a205a47dd8d6d22ce01a4010848282d30b7c991969310da037c4694151a1fe5a4c7d9408d85be16ccb4c97a9011a05440aa80ad06a6075c0ed81dd0602227cb4b40458e461a8c32f825f0c523cbc10a907904660b7cc5d92c32d260dd47de8367008a5ac208dc255002a1a8c10a94e507ee5ea4391907922e63ef4b4a8f2e81fb1a8c179408f811e196c10a40f3883a215a06fc0210975023eb19822301be0954047872f01e6001400696f1023603f439086a902e2351a08dcee91a52146c9438021083e1c9c4768f4f2516413c0e488c081fb01a408d40f38e5e023c11180df04aa1a8c07986a902d2001cbce81371f8203f4b2c81718d460084a9e96870e4e1c848688629254643920b4c6a92f3a5bc40a587270e4243946f894e50fb218a4463949481e71cbc047822301be03cc00381691ba634a4824903f00ba0aa20b4c1371f82046e08d80212cad046e3fc87212d12436207ecde31a72008408d860d10da09a436b40f384c21cbc047822301be03cc7748dd320920d8481f40f391525bc417d853102962d7c3908181139a4d1c78340b58fb2231cb64408f8446037c3978255016a599400285b32d325ea4047849d08d202340a88179015a076c180845d19fe18147ab40b582e2001c05a96650d521a8c2d996992f5254cc24e84c908d212341bb80f32c921c8431d909f278e18a2079c0fd0642088205ac171000e1a8c05a8f931a1a3e7c7d48fc10042107c12e9688816b001c35185b32d325ea4a9988b9093a11a424d879b0c5657140b4815124e205e40569649026659dc0eb81db01e60db40ee830105b2097c05a928f278e143c41b8f5e82e30064078966481fb16cc057818325ce0a14a4e836c81e303c435185b30396078c0c496770eb20db4122879a81bf095435180150022002c11182b7026e0854a72865b12160fdc1fc82fb04c203f42318171093a1cbcbc3979d0cb63f0445492ed254e0c5c190812f01be3aea15bc2550d460854a7283f72f52599211dc23b01e50ad6822803520d10abe463840c855b107c9e442a988f2149211ac2351fc50a9e7a48fdd1a2a37147f086111fc90a460368de6816b40fc7ab8de30a7e017cc3540af816a060c05740b583b62ae41df80af816a02bc54181d6851f635410a428b803a0464a0c935084b7430c12d90c0850f0084b08427f82e6425a138d2cb2d1102ae055885920e909be83987d91c25099e20e8a8484cb45b4b008d7284bf19444bb40d98cae132c14b80d929c5096e5428d3e84ab439cb5142539bd21f64822424b88422a12123d8bb2cc6076cb3a94ce848b0e4c3c440d9816603640eb424386ca647a066c0cd2b724d7455342418a3613c20bbc54d033e263a045c177011508f632e83a305924dfa09ac65b03060c8430a949d026908ee12d84fc846b00d480141fb887207ec34841b1803606c2087c8610406043c2f4422f88e2018412f42218aa24ba210dc8cf2c2d064e9a98651032508461878588829b196c190814d0d4a539432180f52a360844103941706de00441ef886e8423196c190959f01ea053447a876283f34efca8e812d0d8e13720d8c05b036107de10d85f483d763ac05241e3ad3202b40e541df804e0442086c0272d01012e190959f01ea196c086814d00960d8c0c1829e821b0c8407a804b0219072ebd485b3087d072640585370642150407a41c5ad325ea424e84690c09023ebd485b3011d06c605c84ec831b017c8fe818c83330c8497441978fa208520c6c05f2e35059e951821482c712c402d92ec82a7017c8fe95ae826312c444d412189625562088c4b12cd1025619094a680fb04cc37883212bbe03d2035c2750c19014632c95890ab20c841bf404f80c201b46d2404784ea2132021c72f006b013c0288fd1006a0f9c02682c50e5a1c8c8089715317d00d60288043006a5a2a021c0511fe611340218d1b009a08247e88047039601f4035806700361e9c25687fb126a23941e684571b9211bc804869b27de09549ee8339202209a496187bb201d01f6028804d1fa201f472d945f0d4a5a2a03ec44d0086014468d8fd1009a082402381cb0222264c03e80952a5206142c8872d0aa619bc808411180a25f7a04fc01b0f4d022e31f864f318e62fc4c640598c0210b426d405180a20164112806b809a1c8c75498c7230101660988051009a193c391801b00ce0164919918080b3193c32f96fd2bd218a2028c225009a25d409882c50cb2013422680430e5a1c8c03583e7121e1b8408881e7013e0144754945f2aba0a2c02c80150d4a0484b3b965101163e248be83e105be046438182f514e1022e0458f32813f013439183e7013e044632c916f2dfa48ca04fc067263221b439181e72f964604045c3e70cb248ccb8591791e5e2b540068e1880d71cb409882c50cb201341048111031a054c035806113261764045945f0f9e51bc35280510422058c237800d046a) (ReplayFast.packedGroup 6 0x10412a802b0cba260c0b582b500e2010401e8255005619744c1982b028a087a038c071008301cc01580410086041a039c02b0082010c12a816b085e00ac111803d00821c9c0a286c280830954015865d130605d201ec255005605ac32e8983007a02040398035008200bc15a90c31a7e01b42c2880306424b2c7ae40418056010401e807900e600d404090c30056010401a800b0022023e8628d3f1bd21cc48604073810200f412a802b0cba260c020816b20d2451c0478101005e357c057914500fa02547bb960900be01ca057c03d04aa00ac32e898300820204047802f1abe42cc0b59069228e08cc00a81131e461c9400882fb1eee0b7c08c82611471023e32e8983228e45240b59069001645346af8079228a1c0c54281e72612105c4339453122a24bc24e86d8810300f4038c255005619744c18234807b0954015816b0446197401e804113060044397808f0b2604040178377015e01f404a80710102411c8258dd320921cc4694408184aa00ac32e898302d600bc03888a900da04d404090cd1ec2350c968801d236902060368255005619744c1802f010237ac66096091b650206015865d1006205c18b806d04aa260c01798bb0b26010405a84750192176403f8081093a16b405b8159048e02c40aa8285039e0a6a038d043216e379c69e90b500e23d6a057c02b0cba00f4047859302020ddc3978255130600440b582233176010412f932f0c3a4b0c1ba875b009e1764be681352f39023e39780110056088c020800b00f200ac020986d0056095432e898330021c9c86d8df31a921cc486940798cba00f412f8431265e4cec30e863f269e2a1a038c05f2c11013e2d6836d021100ae01582550d4a0a3a025c2330d6901160278eee805700ac14b82550d3a4ae410a87c9008a01e497040458056011404782548093195c3d181688057012c02282550446085432d802b208a431485390b3015e129c4859097021637a4863804908d203ac00290c11a7e180c10d87328093129c03880488057012cbec804b2d7a085432d804b044600ac082806d0e46440c8bc84a70216386400281731ae1042e3ec8471096d0416022804b2e8502ae119865b2d124a9cad883211eed00ae10a865b04aa012c11180450022242c055802b00da1c8c70c917322f211d43c088028057196c705805f254e0c847bb802b0fc2005479140afa08a431485390b32186129c0578de90022425c237944512d6238c8608651100502be119847507a6237447189271006530432890c08097011412a80af00960854047d2b92956195c14b8697317654e408287c9011e1c3408592c10f52134c3ca85b70c5657bca40404b8e5e012cbc340ebb1761a5c12f863d25860dd412c87a90d95012e39780eb02365e7410a804b0bb20cfc32d84a70652237c39091c3235224bc84f8f652c2e567c190965704d22bac55386bd0dbd012e19f806d094e4bb439085131eca00840259656823702bc12a80f38c86065a075c72f008a5d72057c72f008a0954075829725720774bae80f320823f7c8558727046642c4057810521261c042378bd081e75d74bce829702a25da403692b903ba1a7432b82970e4e02bc08d95390f924b840fe964901e502be95c81dd0cae0a5c00881691be604f42ec800b015d05a634e87c92a364b820a8c69d0cae3f9c7f68feb0f924b8437f8249093a3f7428c91bc823701b43938233214206bc432885c81d71cbc022975d04465e1cbce825501d6176419f832911c61c8410a815121b103ae3be813701d605a42538721042a427c86c865b023505a66418c81213a435c1be90de816b11d405a880282a3196c401413591524a9a08dd44511c6200a075c06d0e4e03ac28990d721c2196c079c7f9100503ae00a800b0042592409a8d4881b3077407a40b591c6574a047c657052e59dc95c94ab0d2e62ec08287c90e1e042c1b6837a80771ea401d408da89e1b2a03cc69d12d25392022c2550d46023c1118045214e01e409490c1011a425c10a865b016a003400382531a7e0084b4340b584aa023c1118045214e01e409490c1011a425c20e82150cb6431c77f82fb0a620e2417685eb17ae231c222800504a50236351864329ca085203cd04501b24314861823300f24304381808d0016001484b80f31bd102368608d3f0842096a03cd0c304aa1a8c32882f3212e01e400680071bd2094c1578d3e80f3425c8639045218608cc17d8eff0a620e241768b5f14020984038c41f0785011604797d9011e088c12a8045011a01c400680072d7a1a8c094872322d6440c70c8d71046205a2038c04504aa02d4778905502fa0b7c0949073083a4a3450083ef1a5e231c00288311bb2476c0758f9702b201e403885b32e5249c4b1740b584aa04a439180b5000a5ed49e6849d22d63ef46b88069320902d612a8019016a03c632d82c4816b1c8c07897111c31025e0d78097036502360478223008a0954351864329ca0b12022c11b008a0034003808d20aa41d46ec8d2f10b211e420f829d24f902360228007001a046c06c82550282023432d86510e521f9c440916d2a6235ca046c007001a0364351863b011a02d487f8d6d02d2459a05ac0b502a210740b48d6f038e33120b4c021068a4b420a8cd6b04de0abc70940b5a202353412590fc811b1c8c32f8d711c3218a4010818d05a6)) (q (ReplayFast.packedGroup 6 0x1c485b4043809a006410a85790256010c32497e72ee6024424288a9018d023e23c808e818f019432e80c7006a222c2f690d6818f1c8498c8d46816b08cc2f640af8f921a7432d8249018a083c31d95ef0ab61d4ca64853518d1029e3e698e28077195c3e480e7007607d463e819480771a5c01d4097803662d2026c72f009a5f62049c0b9079d01c698c827504664c7201bc249006d0136136801900e21cbc104804d2e8501c6111872f12b660d43978071000a1c8c70c8231058a04ac0ce8f8480e3256c0389834811f019411887c50bd901c63918d71003606a47de801b00ca197402380351c325ed48b940598d4616ccbd498f302a9013e389829e8083011c3d840378cba016200cc0410032429c02097870033010401b87150dda0064017804f00e208d4859808f12ea4312047c067218e34fc84b821500a204a47ae90c303c211bc77f8307001a23746f48811014d01c600c802f016a1a940278019005e085402892c300e21764a06941706de0a24140813b06ea53ccbc64071805e023a027c019005e013c84b8235218242cc69f80931bd2003477f814b0316431a027c019005e085402798bf00a21924048808f0bb24fbc28498a7054e46d4038408f8e42595c85d81e921bd01c602781850aa6153411e98bf0d4a51fc0cf83b903ba527c0d7919d0456089c3c786932ac21264a2940198dda197446588bd03ee023c00c93bd012e01c47d281ad1eb9006606688bd05020a2432e88cb11260144961977306ea1214431813327ca51f41cd823b0031025e32e88cb117a4ef40389809035a59b2038c8bd0502197403888ca811f085445e8281112615e4324947f02ee02ba01bc041006e1c5202cc0150c7e4cbc02c933a811711a40634037aebe1bb401b802f012e431c859808b009e5ada045d0c70022022c047871d218609ac8644097806e00bc04b80b5809e085204bc037005e022c10a814d012202d42ec8015282e004411598a70ff221b404b40b580c61fc4470975d07920cfa01bc03702020852020c041044502c600d80670fe2486ca9484ad0b2207aa020c0412e6d01ce02d8dd880871974ab581010d460fdc4b9820b08c90106c078043008200dc08082c48083603c021804100e6197446588bd016a02c400c40b5917a0a04ad9848502ee061a039d80f0086197402088cb117a01cc05a88bd05020064ad9848502ee11fa039c0730cba232c45e80b5800a02c6a6680b12fce4ab2058c8bd05020a24449865d28fe0dd4a80843b015f214c43140a180b65c62039c8bd05020a240fb889327661974465895b003256cc24285e306ea05dc068934f293a07ec039872f1a1e06b4682407385be1cbc07d8063035a1f6c7bf4043b01e1c8c021972480830054020872f04ed0106020973680e357240c9820b04850106020980f000e01c400397eb03ee01cc136408188f25f92039c65d1196127445e8269035a06c43978d0e80e35fac136865d1196127445e826903621cbc682805130b101be00d95070ae50106021804080a3044c028404f8f920a34c73814706850106020865b0da50106369804f0d02018435280db0efa01bc2ec940d282e0a341158071000e010466e81390e461844475407188e20184011929d0fe2238400383cd1ab101be23880610e5e3a5c0bd977911ca0f3489587c92916127405084551aae164410b991e809f17e402790eb1ed65afcacf832121e212b403785d906de03840038d4a80df04dc0f48763024a352a027c471009e1764a069417051a08ac94e80071a06356407a83cd03ba4f4446e404fb17e04dc226806f1eea5afcacf832101ea0a8c14482810ec60d2c092812706ea081c069949f06ca04a433c867f0a92125428583770f5655b42c8990111ca612418840418046007466e403d8ff2260201ac7f92d1100ae020802b04aa00f40b5865d130600bc15a8235042a09ac038807930aa00d403680571a7e431c7ae81e1065e37a2020c255007a00ac0b5962700826214397979d0cba260c35487d12f4601c4017806d00ae1ec4006814b0e42351c31495f71ec9010612a802b007a0104c42826b00865bc2020c255005619744c1803d310a09ac344403d809e0954015865d130601cc01582550cba260c01e804f00f2010411a802f02d60ad403881451abe3ddc040827100be09f2040c02f028a357c8598f2302320b7c991886d105e03a4291914a80f343dc01a9096809f013c12a802b02d6270403c802b04aa19744c1804f0446056c02b8081001a2682040c02b04aa19744c1804100e2088c027802f00f2056c036872f1a863d8478181e121b101e601e9757009f088c015804100e2095432e898302d600bc03c804f028a11bc040800d0e5e3d3c6948dd3003a0812040c07904aa00ac32e898302d60104111802f009e11bc0a2807101023d3c7748d2902325834826404f82d619744c198770cba260c0178071009e00343978d3d1eb6379c02f8270809f19744c1802f00e262ec2c9872f1a7a3d6c77e9603216a097c961977306ea09c40ff804f0fca0e7c4af84350ab901e603c80af005609540b5803d008640fa057c079007a00ac12a865d13060104017822300e201b440180811a724b2c7ab4081808600aa03cc03d0056095432e89830d1101c630485590331010612a802b0cba260c020807100e7451c02190c280e3) (q (ReplayFast.packedGroup 6 0x1a4013809d015255fc01383fd1436008c0478de300364262011d0d1213e008c6f840bda136015486c40a9a1be427420f808e8127595c04e802700d21fe4445886d046603b40d7826903ba4c5c19f4043801a1bb400a800d0086024c69f40a5804e12c413a87190bd9024e00c93df10da222c04990c50d3e029486180111bd208c400d92a921824e7c86540a5a6120854a8d90c08127011c04940438032595c021809d2ed2190c19f86572ad601f2021c09d004e01a43fa88350ff2222c436823301da4c240d792a904d2077410a865b2b3e075418080431ec63da41248f5e813b009c03487ed103659cc46887f9126a222c258827503be070c2f681210262641407686df014a09e411c40158bb2005400686ec813712a4b0b8099a12e1f0c850409581ba427202bc063004e584413f4015801a005402b8019208a165c8214057801a006402b80632ce6231c2b88095212e42cc20f8173261a52fc11690c480af018c00680192ce623942b88099216612a402b99052196430435282f28133006400680958e42025204bd0b90f86438204ad67311ca030485d408fa64a501200ac015001a1c5203ec657277e04b4387870d0dde594200ac015003200342b880632ce6234403e9097011e0104862407d918e00343908019004e427c03e850f11d901260249673118d01260a588ec802b1a9c00c83fd0092190c00a951d277e010426e862d0c5e14bc0914049801a01242d0401b8842006a024c019001a15c400a802700923bfc86382ed0dca024e0088de880931c84013806300062044783814300c602e411f92f2801b09b400c8049001a0f9c037c7230e5e01bc1a6914a801b006402485d9004e00341fe973703521c8c39780792205006e0f3801a80930124b91408f8962585a02ac51911d9012600c802700c61fb440593df1146222caa288c711a20124226800d03221cbcb5e81a90e460d5cbbb8093083e23b42929617247e171425784a30ace023c16f852711f223fc48388e908fa02e4396803f0b465e0402a408f811e09a406a409391165ddcb859101315e1f9a024c019001a0122048c02700ca1fb440d945b126e234425882750cc204c497686df06aa0292024c0492e45023e29081d3236d012604780270e5e1c8cb9b9181058a03548bc82690091023e01381a92e6d01f620f8525303a100203cc72f0e46460416291790cb61e8c057406f9ae2107c881404d8e5e35c2006c5d900de0174031804d0e5e00346cb406f8e5a01e404e807900de006403e808f00820caa047c0cb084e00840b996111d1501f603e832b051a01240c3407d81961c8c67182871d5101e6037801900f20134391804101b60054b3988c7004e1cbc8a48d6f195232ac88084a9083e1494476840108d60a949024079809a00640138723022259cc472801500f2107c6b883291acd01e687d910303d23552037c26d009a00640378079008206fa03cd67309620054468815d2c2e1cbc6ba406f81e201ba038c72f308501be3918041075a1a9c01387232ce612c4088872f2466005403796fd083e35c2037d9052d0e3532026c72d0099015e25492f4809b013402b87231e89015e020804d0032015c054800100b6018c6888dc31f8600442588fb5083e4a242918fc680af0134054804d0032015c32d8651004e1ca418d98530136361c210811080af009c3fd88e50fda206c30988a310da01442ec802705be5a5c0ee81d703b209a418082d700ae0c84037975101de3e42037d1610e163df202bc729034a03bc8cc405185be1a9c037404d84da01042ec872f2d3e0064026872f00a24f7c436865b0ca21ca48b697cb1ae501469ef886d00ad0136b91872f0032009c03187f5106a01c432d865100f20144108804c80f3194432d8063004e1fb4405872904ca3e1a038c0190e5e4f7c4518063004e1c8c4f38070809b3b04674804d1d8501c6352806fa36658dc8db405785be5a5c0d981dd045651840eb81d928fa0a62028cf391e8233ec026c4b13209010e013810280831a8414698e7289a187c04c8228806f0d6411993a08047016c037401980325a8c39580190046227200dc01b00b6024a011d18100330064026975e8033006402698168033013437680230032013402090c7006e113403c80571bd200bc69f806d0e3a43240288f5d03c20cba01bc44d008600dc8604043889a00bc69f821504d6430c1198899017a09a40b490c48083008c226802f0cba013400c82150082014404887a70086200c918976880871134017806d00861c84b389657213e025c006814a80871ec43908057213d0106011844d006e08540118019009a1134017865d020201f404a826b00da1c84b38965721b258247b24023809a00640218e79216608540958f5d008201c44ad80c3047a39e401190c504ea19740ce860d045637a424293cd2af61244068854d099e1a4a038d0970af2256c86290c30c925f9cbb98d3f090a023c6f4404192b6431473c800b0022010469f4043809a0064021895b005e39dc85d8d3d00ca006c03890b7018e09ac3e880c5212a5d947ad85192bed031e4ad980080e3197401a4043ac3e0134021975d0032013410a812b00e200143d88231067e1c840ce8f6480e30064026810f042a030cb78812b0e4259c4b2b90df1eca580c783800d0081010e00c8065009a010c01790b91a7a) (ReplayFast.packedGroup 6 0x1a6435491dd0e5e1ca439186290c76539402b40378e5e00da008c00d0032002c00183fd28ee0154028872f0022028202ac05b00a1011e02380190016000c02a800500de375202ac07900e60154013807b04621b4203dc0270ff6234482a905b02c604c40868f5120be14dc190929480f30194b5c4073804e5ae43f0800500df37dc0488df880ab3c5477580911e1d011e006801907fa51dc005800300a2016cb68403f8bda02942158887110a107449791d9024206cc0d7833501ad00f682591dd208d00d603280631f250036006803d0032000c01f90c3208a019411980270c2600d444586570e1100fe002803f00870194023403f800a1c9c39080270c2621b401f904921b637b4454865b0c1a557c02192a704d2077418e8317299d00fe309888b004e0154827803f0cae00d202ac65b006a413201fd04f016a438201ec00b001a00640138003007a012c01f9097218625b4859403f8096006401f96f08097018c03398a70bb2609403c9828807f1c8401387fb21b21c8442e90ba807b00f484b90c3004e00140038de902965e4a01ec0410e421cac01e8005000e012c01f90d88097018c02d8dbb03ee37d201fc721004e37c4bc9850f021a059201ec041004e1f9c84d819b213a07dc2588f9f000a018c3fc8de325da21b4a8a80d91ead003600c800b00061cbc02a800d009a1c8c39780270c261fec01e88e50cb600fc03790690156451a01fc04b21ed0036397800d006f001401f400d8e5a1cbc0138613007a196c006803720fa5a248bb40378c2624ac391872f004e1a8cbd485b308d25cdc01b9172801b184c44587230e5e003201ec72f039a00f442040558e5a1ca4397800b0006006402a807300c6019c02d85d9229a453c705807981c65032039c7230e5e009c3fd88e50cfa452c037c79908de45ca02ac72d0e521cbc028806300aa196c26c94831f7d015602d92ad000a02841268e1c80a31a9c39187290e5e009c30987fb11460154b4380510cb6015e328916c80a301440038f2e80ab228c39787e70cb601440d0404d80ca019c834404ba1fe200c82a4049832e0952023c05b1ba5010e32d96e0807f019403940118e5a17d470e400da2e641e4bbb8fbc8017002c001c00d000639e4b0f80038022006400184a900ce009c00680dd0ae10046008800d0d05000e00680110ae21a0caff80190006071412a4023a19e434c09890c080371274b4c94d680230044b5190e7002303cc008844d001a000c00d8d3f2186011c822940d06de4f5413480b12189006e0068019002211341fe801b015e085200dc067004e1c8428990de8023003400c83fd002203cc00d95fe80230044b5190e700230034001801900464f5401f80430022431c859817f2d6d004602487270d3a012c31f94e5217a5ea400884690df637ca025d0b502fe434a024c0270842079c02490b721b205fc20290da8093019411981c08087411482490432d325ea40bf849d08d2122c8278dd31136016c05c823f1192204403f403f9a8e34f40bf8a648047003400180190ae2010c01f8023217203f486740238046168201fd5ff2d325ea424e848b007d010eaff81f70e2900de119804b0f3e4e82006c26d003200340378723006e0064006800307fa5c9403c802700ca1fb440d86131116516c472813e806f1c8c0018019001a46040269737004e5034a0b8269051a08ac01b972500ce027c3f6886d103606bc0518039069900de25884a922bd003613691810e46000cbd48469001a006401b806500860124bda91110a4a35f2024c065009a1bec2928dfa80870064001800d006e5ea423496990b66010c1198065004e516c8d993a1118e0b7c1a9923b1e2e52844c540438d521a8ca9983fd1172126c31284dd2bb20b1201bd7a908d2012401b97b50bea34d482e8ddf00b6149201bc03700864222024c6a9006e5cdc021d7a9091e16cc35195b306de55c201bd7a908d217d401b8d34801b09b4021801900060034397918100ca00841f386a30b665a64bd48203093a122c0a0811d0e865bf4a7297ee8087000c8c097a9091617d4b9b40379bbe5dbc844400d87fa0034021801b1166019401387231b0a00dc6be4043801a09b42d982032f52122c01380650e5e35c40a08742801b00348c0401b80fa07e2006c5b32f52080c24585f51a6a335c6998cbf05c2009c02d97008007176400680030dd90056254841f02dd000e006801b0006005400c802700d20824b3988d111ca231c2b8804900f60154254809b2a4e015c22b9905012a164423480430e1a1d742cf80a7130d015685d90b300aa425200dc003002a003400d8018808f431c00c83fd0d52008c38e90c5015e432200dc01b0b3e549caff401b8ae20044024807b2ce6239446880270036010c31f80470fa24e7c04b90c480f742dc2cb90c2808f01a43f6881b04ea198402380ef1bcd006e210801b069a379a024d3df111621b4119930901da06bc13481dd0112010e85a8597218100fe454811c804708cc2f6842b014a221401c93d080070054034800d0032010c0018cd91d0239e49c28e730042023a001c00d0086005400c8023212e34fc024841f004e01a4b3988c711da145c15980031022202405c82312e1a01ec08b803e8047009c0349673118e595c04e8093015202f401193cd09221274c8292ed2cde59b42da875c8047)))) (q (q (ReplayFast.packedGroup 6 0x12743918de9003e5a64b50401fadba3e92003c00f022a005c01c802b000e1e94030800d03561cbc10e8037007611c40184007802642bc0208007003e351a015c013002e00e40168041005a003412a82c50d4a4a940154041a13e37c40a580e48073003402080430f5a005c020872300c2087439085a126e65fe401c40438c8a00da020c0170f5a00b40ab821c807f003401ec647006d00ee89680071ae100e685380071a7d00de12a8215303e004201ac7af0b42606cb12400d801e0032018c8f12e2500be3e594a2804f01a402f8dbe801b00240064025802e0872006c017001a087200dc06d00be36aa006c00d0033595cb22400d84aa00643208645001a006c1fe802502be16843d7895b005e0ec200dc7af0e2a004410a85a10e0a00bc0f2801b0761003612a80190c82191431a83e7004e0ff401a815f13060032013d7370e461cbc32086450f4a017c9be88c7034d0066009801904aa00c40c88d29198233c469d8d3f0e4e352410085790d5a09cc0138d432e3a4b52018c2550032004c00f8039002200c4822803d0af20ac2018c031003e004c01b8da71bd2379c28d8727271237cc3568dec805f09cc00f802e806f017c00f937d0ff22394445821500be004c3569223007600fc77e8037216d00fe02f81610ed100ee86181a3218900e6b9b803904aa00ec2bc82c4807700e4391872f04aa3864397801f058a196435692230076451c8a4827302a500ee02f82be80730064008403788f20e5a017c237107a111c01c80f88033004c12a8019005e00dcb2282db00be14942388114806f41a46ec8ef11a5e018420f8036805f004c12a801900765914016802f007e37a46df872901aa386c13998af1c2d00fe351805f09fd00ee6ec8ef11a5e071420f8f9700ba00da00cc02d0e5e00ec01e8019083e33046788d3d00be146c3b440198e5e00fc28d83ef118e54ec00c8290807f1cbc77e80531b4d00f67748dd3010a410a01dc72f0e4e0ff41f386a30c7600ec6948cc119e2352400c851b0c9a231c6a0860307dd00ee397802d083e00bc01d8fc10ff601d491f403b8e5e0ac47748dd31f26193402e97fb208d00beb4c802f2f5100de571852320f100be24e84690715001638285a1076200142b840258e2a0044382811500da00bc01288f10ae100d6391872f22e6087408a801122d6057c237802f00da23c40c84031842a15e4008402b8e461cbc10e87a5229623bc8b54027805e34f2012c4710f61008e1b780588037107432987c900360c0490b87610a6e1d9ca4b95be8037478c43d88710a6e244c1a8401980be54ea008d80f302d00363d2805f017609b2005c72f0449001e2268024800700ac001400584f6125a001c22300061bb41368003800e000c020800d0d2a004400c80270016001484b904500ca516c01a88d1118e430420e92d908060d34234849d08c642ca002c0070006006c0208011001a0064013800b000a0b2c3fd88d1118e00dc01a80230e56609445b90d48047008c0184037804e010416587fb11ca234484a8099207e12a42ee859b214655fc01d40058082009c34180050086010434a86a90ff600d4b4387210c52487c12840358ff6231c34a81fd154e16e431e870d1502563447e83bd082e0d1c9aa82590115008e0628022803700440018007008200d40068019004e1fec46888c7003655fc12a8215000a03143d88023208a4304863970d083a1cdc1f7402380463d94b638f5e80630944b63855521c9008e983966e803700440058682800f004400c83fd000e5344011800d004e002c001801b007a6294025850900621fec0238037218a42cc86488d103261d247ae403d87fa53441658047043219440fe8aa70b7218f420b83bd009e1a32018c72700320ff4a6898a50096142402392ed006e064c7b3401b804e425484b909d00ce144a003c0230022003400580030062006400386a9004e0ff40de868304aa07dc00d97b502960124944803f0c7a6322011c011001a006400580030046176403183fd29a2009c01e804703fa2a9c2dc863d0ca20ef410c841729ce1c4c25c829e808f009c10c841d216a430428990ce807b425484b96112139008e008800d0d520064013800b000600c40de8255008e00d43fd88d10d06008c32d9231000a00f401f87b100d60cfa023c25528fe142401b804731463e9201fd0c5208a00fc6f44023804e1fec468804d004619440fe8aa70b7218f404197ed019e25fc34584b529cd013601387fb11a210748ee923f218a14f48704047ace623442848699004e00dcc1681df082e1fa4b4380230ca207f455385b90c7a539c347834712fd00de32d804680230044006800b003200dc39787230cfa1a5432b86a900aa452a01bc011001a1aa400c8027006e1cbc3918051009a184c3fd87ed126a239440d914b095248143cc94f7069a17042f2841b083a5cdc8bc82750242255c05140518e5a1cbc01b801100320034028806300ce016c2ec914f27de382a028c7290e5e009c3fd88d100a2196c328917b23ba45b2028c0270ff6234434d872d0e461cbc354805100ab0d3420e88ea80a345248a791dd02524512023c19f03b2265c0ed40118006001c001801100820064013872f0e463cbc83c80050fc2386201bc00b0cf900460088003006e011a01fc231007d011e023800d00320ebc01387fb11a2) (q (ReplayFast.packedGroup 5 0xe3c1cd814f030601341ec83270cb6004c115800f00aa004420881b5082e075c13480530f61015602683d9064e196c115800f001206d40eb82690082013c3d8405380464f2c41e888b0a3a503a028c02500460134022800f258e4e7413180b3261e014402f87b480a312740268045023e004400482ad0ad901360f8804d0429013e011805f2af1011e014804707dd013632d8c7c80970d0412a403f86420852017c215005e095200ac02300ca095400c841f002a04543518525283a0862018c03f0445009610480238062057c01280228063057c01180052c56057c01180052c4d000e34e80032a7200c431d4049800607cc08f9453323a03da023c41f083a331a022c28505260dd2018c6450c6e18d414b96d700621f2455c402384aa00ac01198bf042900b6b9e8efc804700ac01181b90c6a076412a802d062e0852017c3db005d006e00d8044808701c4c16402d836e1a940164041ac161c84b5a403d8f520232017c65b063a00ba01dc03b0f3500ae01e802a807f00140158005007b1c84b4d403b8d961b1428084928057619c81c400b8016008e01582228017002c011403983e21a5c32281ef04ae1d3a01bc703046e11e4bc74017802e000a01ac18f24ea2c92018c29526f60f02016c95906ca05b2005c1bd001500ae01581ab000500ae37481ab001500a66d793928047008c012c02904a9008e002975e803f5c7c780400d8e5a36c2003d7410df900160098007000a3c1c39780070026001479740078e42001439180131dfd0016007800d000e1a9c0de801f12b60014322824f2452519c01182832ef6506c04385c728a10016003800d0d4e0094002802b2f5a45ca015c005001a001c00f802b0d4e00e4016872f213e146c10a8581006900b61fe800d218e45ac8818479001235c40a4820d1f0a085449c803680570ff401e4023a452519c1db82a105760bfa002c721000e00343538025000e007c011872312b6003435390970012085400285812c49008e00f83fd007d007e00680070d4e009400f800d000e00ac0118017049e48a40048269005a44d487982411ab500b60068007049e48a41348009002e1a9c10e872f0061008e008801f0e5e00b4015803b003e003400390d9002e427c28d96df1f5a008c12a403b805600e63d28df080571c8400fc00d000e1a9c00f8025a54a085200fc01f001a001c3538025002e093c914800904d244b48b59103005635c2018d0d11a8e00ae06f871a804b007c0038e19225a45ac8b9802d002e440c20e847926aa4f1c02e849d1f7a5a6412a401f803e003400386410d4e059a00fd64b004a00442918007005a17ac20e88c73156) (ReplayFast.packedGroup 4 0x13400081f328564dec14982570456003c1348013001200643d880530007105c20f80490021000601f80270002000c0dd81cf03a205e418082e9037607740078013001a002400c400d803a007c014800d023252642be80fe801b0094011805f0036369cab5800c8053109400e984530d657dc1e78537016e02cc24e87470022634c01486110059007e01a828b003d00d6011806d00be37ac706956b0e5a3892001c027077e01340098009001e18d43228003064d009e000800f0012009c31a86450026002400782150007008c3d8801904aa000c01785a102960ec401b8704805f008c02f872f0e4645acb5380811f09009e0dd81cf06d10006000804d005e095a000c03f00aa01040088013009a0024097822b001e06d4011865d03ae09a400080270426222c01a8db72596331201ac0230cba075c1348213111623142988053082e6344208849d07e600d41f4807726824b2c6af4001804619740eb82690a62011c000821311162314390804f00a6105cc688411093a0fcc01a83e926825e9a01ac3f1308e00d445a404f80523334ad28e20808f008c027925100d24e3a020c02300aa004c115800f001201441348041009e011c463953d249d014602883d9009a015a02ac051071e0e6c0a7818307b2013402a80ad00af06d4a67405580a2))) (q (ReplayFast.packedGroup 3 0x240f69625003220ec0064007801e1ec2001c0150019000610e822300620024026800f00025294a55800307b20f8410a865b03b2076c13480190f620954003800d0c8a00e412b86970079001e011883d088e00cc0a94003804652ac022856b03b6526c2b687b5008618e40088021083e017c29293af045e11a424e8463017d0006011800105b2003c00980090f62017c001814b042a001c00c83210ce20bda001c0130006000402682f9071a002400787b107320e5410a801904aa196c190802f0d2e1914a78803a80070004007801300124dec1348003007e012c23040038032000c01187b1107a003637185a08003) (q (ReplayFast.packedGroup 1 0x6ac11180050002005c0154001844600c410e8001000e0044b1280090032085420f865b069a0454a788002800f00041118031043a095401180070cba) (ReplayFast.packedGroup 0 0x16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35896 : (runProg 6 (evenMask 217) (s35896,get4 s35896 0) p35896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [15] 0 0 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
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
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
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
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h57 h66 h67 h89 h105 h122
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have good : Claims4 f s35896 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3335,(R Z7536 u122 122),(R u1 Z8 1)⟩,⟨Z1038,Z4920,Z1038,Z1038⟩,⟨(R Z1787 u33 33),Z5760,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2432 112),Z7003,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R Z272 u2 2),Z3512,Z7674,(R Z272 u2 2)⟩,⟨Z1175,Z5003,Z1175,Z1175⟩,⟨Z1951,(R Z6517 u89 89),Z1951,Z1951⟩,⟨Z2671,(R (R Z7125 u89 89) u122 122),Z2671,Z2671⟩⟩,⟨⟨(R Z536 u9 9),Z3715,(R Z7750 u105 105),(R Z536 u9 9)⟩,⟨Z1360,Z5331,Z1360,Z1360⟩,⟨(R u112 Z2070 112),Z6769,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2840,(R Z7242 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z749,Z4741,(R (R Z7831 u105 105) u122 122),Z749⟩,⟨(R u32 Z1523 32),Z5469,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2275 112),Z6879,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3109,(R Z7378 u105 105),Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3393,(R Z7582 u89 89),(R u1 Z92 1)⟩,⟨(R (R Z1089 u69 69) u81 81),Z4937,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1828,Z6077,Z1828,Z1828⟩,⟨(R u48 Z2469 48),(R Z7024 u122 122),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z322,Z3559,(R Z7695 u89 89),Z322⟩,⟨Z1199,Z5041,Z1199,Z1199⟩,⟨Z1981,Z6609,Z1981,Z1981⟩,⟨(R u113 Z2720 113),(R Z7149 u122 122),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z590,Z3794,Z7772,Z590⟩,⟨Z1406,Z5373,Z1406,Z1406⟩,⟨Z2153,Z6804,Z2153,Z2153⟩,⟨(R u57 (R u49 Z2901 49) 57),(R Z7262 u122 122),(R u57 (R u49 Z2901 49) 57),(R u57 (R u49 Z2901 49) 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4771,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1573 32),Z5503,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2315,Z6899,Z2315,Z2315⟩,⟨Z3181,(R Z7435 u89 89),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3437,(R Z7634 u89 89),(R Z164 u2 2)⟩,⟨Z1117,Z4957,Z1117,Z1117⟩,⟨Z1865,(R Z6207 u105 105),Z1865,Z1865⟩,⟨(R u113 Z2552 113),Z7055,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z366,Z3633,(R (R Z7712 u89 89) u105 105),Z366⟩,⟨(R u96 Z1238 96),Z5120,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2010,(R Z6720 u89 89),Z2010,Z2010⟩,⟨Z2780,Z7182,Z2780,Z2780⟩⟩,⟨⟨(R Z640 u9 9),Z3831,Z7792,(R Z640 u9 9)⟩,⟨(R u96 Z1440 96),Z5398,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2205,(R Z6833 u89 89),Z2205,Z2205⟩,⟨(R u57 Z3000 57),Z7288,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z942,Z4802,Z942,Z942⟩,⟨(R u96 Z1605 96),Z5567,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2350 48),(R Z6943 u122 122),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3233,(R Z7480 u122 122),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3465,Z7652,(R u1 Z201 1)⟩,⟨Z1144,Z4978,Z1144,Z1144⟩,⟨(R (R Z1919 u69 69) u97 97),Z6385,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2645,Z7097,Z2645,Z2645⟩⟩,⟨⟨Z475,Z3665,(R Z7728 u89 89),Z475⟩,⟨Z1316,Z5228,Z1316,Z1316⟩,⟨Z2030,Z6742,Z2030,Z2030⟩,⟨Z2815,Z7217,Z2815,Z2815⟩⟩,⟨⟨Z695,Z3877,Z7814,Z695⟩,⟨Z1490,Z5437,Z1490,Z1490⟩,⟨Z2240,Z6857,Z2240,Z2240⟩,⟨(R Z3047 u121 121),(R Z7348 u89 89),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z992,Z4867,Z992,Z992⟩,⟨(R u96 Z1649 96),Z5619,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2390 112),Z6980,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7514 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3351,(R Z7547 u105 105),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1042,Z4924,Z1042,Z1042⟩,⟨Z1796,Z5973,Z1796,Z1796⟩,⟨(R u112 Z2436 112),Z7007,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z288,Z3521,(R Z7679 u122 122),Z288⟩,⟨Z1185,Z5012,Z1185,Z1185⟩,⟨Z1956,Z6533,Z1956,Z1956⟩,⟨Z2675,Z7129,Z2675,Z2675⟩⟩,⟨⟨Z548,Z3735,Z7755,Z548⟩,⟨Z1371,Z5335,Z1371,Z1371⟩,⟨(R u112 Z2076 112),(R Z6776 u122 122),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2865,(R Z7246 u89 89),Z2865,Z2865⟩⟩,⟨⟨Z764,Z4746,(R Z7837 u122 122),Z764⟩,⟨(R u32 Z1533 32),Z5474,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2285 112),Z6884,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3121,(R Z7382 u105 105),Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3399,Z7588,(R u1 Z102 1)⟩,⟨(R (R Z1094 u69 69) u81 81),Z4941,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1843,(R Z6125 u89 89),Z1843,Z1843⟩,⟨(R u112 Z2474 112),(R Z7028 u122 122),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z335,Z3589,(R Z7699 u89 89),Z335⟩,⟨(R u32 Z1206 32),Z5074,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1990,(R Z6637 u105 105),Z1990,Z1990⟩,⟨Z2734,(R (R Z7155 u105 105) u122 122),Z2734,Z2734⟩⟩,⟨⟨Z599,Z3813,(R Z7777 u105 105),Z599⟩,⟨(R Z1410 u89 89),Z5377,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2162,(R Z6818 u89 89),Z2162,Z2162⟩,⟨(R u57 (R u49 Z2908 49) 57),(R Z7272 u105 105),(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4777,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1577 32),Z5514,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2329,Z6907,Z2329,Z2329⟩,⟨Z3193,(R Z7439 u89 89),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3446,(R Z7638 u89 89),(R u66 Z180 66)⟩,⟨Z1124,Z4961,Z1124,Z1124⟩,⟨Z1869,Z6293,Z1869,Z1869⟩,⟨(R Z2574 u122 122),Z7062,(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨Z379,Z3642,(R (R Z7716 u89 89) u105 105),Z379⟩,⟨(R u96 Z1245 96),Z5141,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2018,Z6726,Z2018,Z2018⟩,⟨Z2784,Z7192,Z2784,Z2784⟩⟩,⟨⟨Z648,Z3859,(R Z7799 u105 105),Z648⟩,⟨(R u96 Z1452 96),Z5421,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2212,(R Z6837 u89 89),Z2212,Z2212⟩,⟨Z3009,(R Z7309 u89 89),Z3009,Z3009⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4807,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u32 Z1630 32),Z5598,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2361 48),(R Z6952 u105 105),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3248,Z7488,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3491,(R Z7660 u105 105),(R u1 Z211 1)⟩,⟨Z1148,Z4982,Z1148,Z1148⟩,⟨Z1924,Z6425,Z1924,Z1924⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7111 u105 105),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3675,(R Z7732 u89 89),(R (R Z483 u2 2) u9 9)⟩,⟨Z1324,Z5240,Z1324,Z1324⟩,⟨(R u48 Z2039 48),Z6748,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2820,(R Z7227 u89 89),Z2820,Z2820⟩⟩,⟨⟨Z704,Z3882,(R Z7819 u105 105),Z704⟩,⟨Z1506,Z5442,Z1506,Z1506⟩,⟨(R u48 Z2247 48),Z6861,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3054,(R Z7352 u89 89),Z3054,Z3054⟩⟩,⟨⟨Z1010,Z4905,Z1010,Z1010⟩,⟨Z1723,Z5626,Z1723,Z1723⟩,⟨(R u48 Z2404 48),(R (R Z6985 u89 89) u105 105),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3317,(R Z7518 u89 89),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3372,(R Z7551 u105 105),(R u66 (R u65 Z68 65) 66)⟩,⟨(R Z1063 u17 17),Z4929,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨(R (R Z1814 u67 67) u97 97),Z6005,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u48 Z2459 48),Z7014,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z293,Z3528,(R Z7685 u122 122),Z293⟩,⟨Z1190,Z5021,Z1190,Z1190⟩,⟨Z1960,Z6549,Z1960,Z1960⟩,⟨Z2679,Z7133,Z2679,Z2679⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3758,(R Z7760 u122 122),(R (R Z562 u67 67) u73 73)⟩,⟨Z1378,Z5344,Z1378,Z1378⟩,⟨(R u57 Z2089 57),Z6792,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2873,Z7251,Z2873,Z2873⟩⟩,⟨⟨Z772,Z4750,(R Z7843 u122 122),Z772⟩,⟨(R u96 Z1548 96),Z5481,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2295,Z6891,Z2295,Z2295⟩,⟨Z3139,Z7394,Z3139,Z3139⟩⟩⟩,⟨⟨⟨Z141,Z3420,(R Z7594 u122 122),Z141⟩,⟨Z1101,Z4945,Z1101,Z1101⟩,⟨Z1847,Z6177,Z1847,Z1847⟩,⟨(R u112 Z2483 112),(R Z7042 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3614,(R Z7703 u89 89),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1216 32),Z5093,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1996,(R (R Z6643 u105 105) u122 122),Z1996,Z1996⟩,⟨Z2754,Z7161,Z2754,Z2754⟩⟩,⟨⟨Z614,Z3821,Z7782,Z614⟩,⟨(R u32 Z1419 32),Z5383,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2186 u105 105) u122 122),Z6823,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,⟨(R u57 Z2949 57),(R Z7276 u105 105),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4782,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1581 32),Z5525,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2337,Z6916,Z2337,Z2337⟩,⟨(R Z3206 u122 122),(R Z7443 u89 89),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩⟩,⟨⟨⟨Z184,Z3454,(R Z7642 u89 89),Z184⟩,⟨Z1129,Z4965,Z1129,Z1129⟩,⟨Z1875,Z6349,Z1875,Z1875⟩,⟨(R u113 Z2605 113),(R Z7075 u105 105),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z391,Z3651,(R (R Z7720 u89 89) u122 122),Z391⟩,⟨(R u57 Z1258 57),Z5201,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z2022,Z6731,Z2022,Z2022⟩,⟨Z2795,Z7202,Z2795,Z2795⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3863,Z7803,(R (R Z666 u69 69) u73 73)⟩,⟨Z1463,Z5429,Z1463,Z1463⟩,⟨Z2225,Z6843,Z2225,Z2225⟩,⟨Z3030,Z7333,Z3030,Z3030⟩⟩,⟨⟨Z971,Z4816,Z971,Z971⟩,⟨(R u32 Z1638 32),Z5603,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2376 112),(R Z6968 u122 122),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3259,(R Z7494 u105 105),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z255,Z3498,Z7665,Z255⟩,⟨Z1160,Z4987,Z1160,Z1160⟩,⟨Z1931,(R Z6451 u89 89),Z1931,Z1931⟩,⟨Z2659,Z7116,Z2659,Z2659⟩⟩,⟨⟨(R u66 Z503 66),Z3688,Z7737,(R u66 Z503 66)⟩,⟨Z1330,Z5313,Z1330,Z1330⟩,⟨(R u48 Z2047 48),(R Z6753 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2827,(R Z7231 u105 105),Z2827,Z2827⟩⟩,⟨⟨Z719,Z3886,(R Z7823 u105 105),Z719⟩,⟨(R Z1513 u89 89),Z5457,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u48 Z2254 48),(R (R Z6866 u105 105) u122 122),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3086,(R Z7359 u122 122),Z3086,Z3086⟩⟩,⟨⟨Z1017,Z4911,Z1017,Z1017⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5633,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2408 48),(R (R Z6989 u89 89) u122 122),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3321,Z7522,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z3380,Z7568,(R u66 Z87 66)⟩,⟨Z1070,Z4933,Z1070,Z1070⟩,⟨Z1819,Z6061,Z1819,Z1819⟩,⟨(R u48 Z2463 48),(R (R Z7019 u105 105) u122 122),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z309,Z3536,(R Z7691 u89 89),Z309⟩,⟨Z1195,Z5030,Z1195,Z1195⟩,⟨Z1975,Z6581,Z1975,Z1975⟩,⟨(R u113 Z2713 113),Z7139,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z567,Z3762,(R Z7767 u122 122),Z567⟩,⟨Z1396,Z5357,Z1396,Z1396⟩,⟨Z2144,Z6797,Z2144,Z2144⟩,⟨Z2891,Z7255,Z2891,Z2891⟩⟩,⟨⟨Z777,Z4765,Z7851,Z777⟩,⟨(R u96 Z1558 96),Z5490,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2310,Z6895,Z2310,Z2310⟩,⟨(R Z3154 u121 121),Z7428,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩⟩,⟨⟨⟨Z160,Z3432,(R (R Z7615 u105 105) u122 122),Z160⟩,⟨Z1107,Z4953,Z1107,Z1107⟩,⟨Z1852,Z6197,Z1852,Z1852⟩,⟨(R u113 Z2511 113),Z7048,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z354,Z3618,(R Z7708 u89 89),Z354⟩,⟨(R u96 Z1229 96),Z5116,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2002,Z6685,Z2002,Z2002⟩,⟨Z2771,(R Z7171 u122 122),Z2771,Z2771⟩⟩,⟨⟨Z621,Z3826,Z7787,Z621⟩,⟨(R u32 Z1426 32),Z5390,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2192,(R Z6829 u89 89),Z2192,Z2192⟩,⟨Z2959,Z7281,Z2959,Z2959⟩⟩,⟨⟨(R u66 Z925 66),Z4789,(R u66 Z925 66),(R u66 Z925 66)⟩,⟨(R u96 Z1601 96),Z5544,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2344 u105 105),Z6934,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3211,(R Z7468 u105 105),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3460,Z7647,(R Z192 u67 67)⟩,⟨Z1137,Z4969,Z1137,Z1137⟩,⟨(R (R Z1896 u33 33) u53 53),Z6365,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2615 113),Z7086,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z405,Z3658,(R (R Z7724 u89 89) u122 122),Z405⟩,⟨Z1307,Z5211,Z1307,Z1307⟩,⟨Z2026,(R Z6737 u89 89),Z2026,Z2026⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7208 u105 105),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z671,Z3873,Z7808,Z671⟩,⟨Z1484,Z5433,Z1484,Z1484⟩,⟨Z2235,Z6852,Z2235,Z2235⟩,⟨Z3034,(R Z7344 u89 89),Z3034,Z3034⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z4842,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u96 Z1643 96),Z5612,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2386 112),(R Z6975 u105 105),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7503,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z267,Z3505,(R (R Z7670 u105 105) u122 122),Z267⟩,⟨Z1166,Z4994,Z1166,Z1166⟩,⟨Z1943,(R (R Z6506 u89 89) u105 105),Z1943,Z1943⟩,⟨Z2667,(R (R Z7121 u89 89) u105 105),Z2667,Z2667⟩⟩,⟨⟨Z519,Z3707,Z7743,Z519⟩,⟨(R (R Z1356 u89 89) u122 122),Z5319,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨(R u112 Z2061 112),(R Z6761 u122 122),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2836,(R Z7238 u89 89),Z2836,Z2836⟩⟩,⟨⟨Z724,Z4736,(R (R Z7827 u105 105) u122 122),Z724⟩,⟨Z1519,Z5465,Z1519,Z1519⟩,⟨(R u48 Z2261 48),(R Z6871 u122 122),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3103,Z7372,Z3103,Z3103⟩⟩,⟨⟨Z1023,Z4916,Z1023,Z1023⟩,⟨(R u66 Z1758 66),Z5671,(R u66 Z1758 66),(R u66 Z1758 66)⟩,⟨(R u112 Z2428 112),Z6997,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3326,(R Z7528 u122 122),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z3337,(R Z7539 u105 105),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z1039,Z4921,Z1039,Z1039⟩,⟨(R (R Z1788 u33 33) u51 51),Z5767,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2433 112),Z7004,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u66 Z285 66),Z3515,(R Z7675 u122 122),(R u66 Z285 66)⟩,⟨Z1177,Z5004,Z1177,Z1177⟩,⟨Z1953,(R Z6519 u89 89),Z1953,Z1953⟩,⟨Z2672,(R Z7126 u89 89),Z2672,Z2672⟩⟩,⟨⟨(R Z538 u9 9),Z3716,(R (R Z7751 u105 105) u122 122),(R Z538 u9 9)⟩,⟨Z1362,Z5332,Z1362,Z1362⟩,⟨(R u112 Z2071 112),Z6770,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2841,(R Z7243 u89 89),Z2841,Z2841⟩⟩,⟨⟨Z761,Z4742,(R Z7832 u105 105),Z761⟩,⟨(R u32 Z1530 32),Z5470,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2279 112),(R Z6881 u122 122),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u57 Z3112 57),(R Z7379 u105 105),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3394,(R Z7584 u89 89),(R u1 Z99 1)⟩,⟨(R Z1090 u81 81),Z4938,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1830,Z6081,Z1830,Z1830⟩,⟨(R u48 Z2471 48),Z7025,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z323,Z3560,(R Z7696 u89 89),Z323⟩,⟨Z1200,Z5046,Z1200,Z1200⟩,⟨Z1984,(R Z6617 u122 122),Z1984,Z1984⟩,⟨(R u113 Z2724 113),(R Z7152 u105 105),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z591,Z3799,(R Z7773 u122 122),Z591⟩,⟨(R Z1407 u89 89),Z5374,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2156,Z6808,Z2156,Z2156⟩,⟨(R u57 (R u49 Z2902 49) 57),(R Z7265 u105 105),(R u57 (R u49 Z2902 49) 57),(R u57 (R u49 Z2902 49) 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4773,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1574 32),Z5511,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2316,Z6903,Z2316,Z2316⟩,⟨Z3182,(R Z7436 u89 89),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3439,(R Z7635 u89 89),(R Z165 u2 2)⟩,⟨Z1119,Z4958,Z1119,Z1119⟩,⟨Z1866,Z6209,Z1866,Z1866⟩,⟨(R u113 Z2554 113),(R Z7057 u89 89),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z375,Z3635,(R (R Z7713 u89 89) u105 105),Z375⟩,⟨(R u96 Z1241 96),Z5122,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2014,Z6721,Z2014,Z2014⟩,⟨Z2781,Z7184,Z2781,Z2781⟩⟩,⟨⟨(R Z643 u9 9),Z3832,(R Z7794 u122 122),(R Z643 u9 9)⟩,⟨(R u96 Z1444 96),Z5402,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2206,(R Z6834 u89 89),Z2206,Z2206⟩,⟨(R u57 Z3003 57),(R Z7290 u122 122),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z953,Z4803,Z953,Z953⟩,⟨(R u96 Z1606 96),Z5571,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2352 48),Z6945,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3234,Z7485,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3467,(R Z7653 u105 105),(R u1 Z205 1)⟩,⟨Z1145,Z4979,Z1145,Z1145⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6389 u122 122),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2646,(R Z7100 u105 105),Z2646,Z2646⟩⟩,⟨⟨Z478,Z3668,(R Z7729 u89 89),Z478⟩,⟨Z1317,Z5235,Z1317,Z1317⟩,⟨(R u48 Z2032 48),(R Z6745 u122 122),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2816,(R Z7220 u105 105),Z2816,Z2816⟩⟩,⟨⟨Z697,Z3878,(R Z7815 u122 122),Z697⟩,⟨Z1500,Z5438,Z1500,Z1500⟩,⟨(R Z2241 u105 105),Z6858,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R Z3049 u121 121),(R Z7349 u89 89),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z993,Z4876,Z993,Z993⟩,⟨(R u96 Z1652 96),Z5620,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2401,(R Z6982 u89 89),Z2401,Z2401⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7515 u89 89) u105 105),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3352,(R Z7548 u105 105),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1044,Z4926,Z1044,Z1044⟩,⟨Z1797,Z5977,Z1797,Z1797⟩,⟨(R u112 Z2437 112),(R Z7009 u105 105),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u66 Z290 66),Z3524,Z7680,(R u66 Z290 66)⟩,⟨Z1186,Z5013,Z1186,Z1186⟩,⟨Z1957,Z6535,Z1957,Z1957⟩,⟨Z2676,(R Z7130 u105 105),Z2676,Z2676⟩⟩,⟨⟨Z557,Z3739,(R Z7756 u122 122),Z557⟩,⟨Z1374,Z5336,Z1374,Z1374⟩,⟨Z2079,Z6781,Z2079,Z2079⟩,⟨Z2866,(R Z7247 u89 89),Z2866,Z2866⟩⟩,⟨⟨Z765,Z4747,Z7838,Z765⟩,⟨(R u32 Z1535 32),Z5476,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2286 112),Z6886,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3133,Z7384,Z3133,Z3133⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3412,(R Z7590 u105 105),(R u1 Z103 1)⟩,⟨Z1095,Z4942,Z1095,Z1095⟩,⟨Z1844,(R Z6127 u89 89),Z1844,Z1844⟩,⟨(R u112 Z2477 112),(R Z7031 u122 122),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z336,Z3594,(R Z7700 u89 89),Z336⟩,⟨(R u32 Z1209 32),Z5079,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1992,(R Z6639 u105 105),Z1992,Z1992⟩,⟨Z2748,(R Z7156 u105 105),Z2748,Z2748⟩⟩,⟨⟨Z600,Z3816,(R Z7778 u105 105),Z600⟩,⟨Z1411,Z5378,Z1411,Z1411⟩,⟨(R (R Z2183 u105 105) u122 122),Z6819,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z7273 u105 105),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z883,Z4778,Z883,Z883⟩,⟨(R u32 Z1578 32),Z5515,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2330,Z6909,Z2330,Z2330⟩,⟨Z3194,(R Z7440 u89 89),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3447,(R Z7639 u89 89),(R u66 Z181 66)⟩,⟨Z1125,Z4962,Z1125,Z1125⟩,⟨Z1870,Z6313,Z1870,Z1870⟩,⟨(R u113 Z2602 113),(R Z7065 u122 122),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z380,Z3644,(R (R Z7717 u89 89) u105 105),Z380⟩,⟨(R u96 Z1247 96),Z5150,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2019,Z6727,Z2019,Z2019⟩,⟨Z2785,Z7194,Z2785,Z2785⟩⟩,⟨⟨Z654,Z3860,(R (R Z7800 u105 105) u122 122),Z654⟩,⟨(R u96 Z1456 96),Z5422,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2214,Z6839,Z2214,Z2214⟩,⟨(R u57 Z3012 57),(R Z7313 u105 105),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4808,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u32 Z1634 32),Z5599,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2363 48),(R Z6956 u122 122),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3250,(R Z7490 u89 89),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3493,Z7661,(R u1 Z212 1)⟩,⟨Z1154,Z4983,Z1154,Z1154⟩,⟨Z1925,Z6429,Z1925,Z1925⟩,⟨(R (R Z2650 u50 50) u51 51),Z7112,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3677,(R Z7734 u105 105),(R (R Z484 u2 2) u9 9)⟩,⟨Z1325,Z5241,Z1325,Z1325⟩,⟨(R u48 Z2041 48),Z6750,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2821,Z7228,Z2821,Z2821⟩⟩,⟨⟨Z707,Z3883,(R (R Z7820 u105 105) u122 122),Z707⟩,⟨Z1507,Z5454,Z1507,Z1507⟩,⟨(R u48 Z2248 48),(R Z6863 u105 105),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3075,Z7353,Z3075,Z3075⟩⟩,⟨⟨Z1014,Z4906,Z1014,Z1014⟩,⟨(R (R Z1733 u33 33) u50 50),Z5627,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2405 48),(R Z6986 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3318,(R (R Z7519 u89 89) u122 122),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3375,(R Z7554 u122 122),(R u66 (R u65 Z69 65) 66)⟩,⟨(R (R Z1065 u17 17) u53 53),Z4930,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R (R Z1815 u67 67) u97 97),Z6029,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u48 Z2460 48),(R Z7016 u105 105),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨(R Z297 u69 69),Z3530,(R Z7688 u89 89),(R Z297 u69 69)⟩,⟨Z1191,Z5023,Z1191,Z1191⟩,⟨Z1972,(R Z6557 u122 122),Z1972,Z1972⟩,⟨Z2680,(R Z7134 u122 122),Z2680,Z2680⟩⟩,⟨⟨(R Z563 u67 67),Z3759,(R Z7763 u122 122),(R Z563 u67 67)⟩,⟨Z1380,Z5345,Z1380,Z1380⟩,⟨(R u57 Z2095 57),Z6793,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2879,Z7252,Z2879,Z2879⟩⟩,⟨⟨Z773,Z4751,(R Z7846 u122 122),Z773⟩,⟨(R u96 Z1549 96),Z5483,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2300,Z6892,Z2300,Z2300⟩,⟨Z3141,(R Z7423 u89 89),Z3141,Z3141⟩⟩⟩,⟨⟨⟨Z148,Z3422,(R Z7609 u122 122),Z148⟩,⟨Z1102,Z4946,Z1102,Z1102⟩,⟨Z1848,(R Z6189 u89 89),Z1848,Z1848⟩,⟨(R u112 Z2487 112),Z7043,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3615,(R (R Z7705 u89 89) u105 105),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1218 32),Z5095,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1998,(R (R Z6644 u105 105) u122 122),Z1998,Z1998⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7167 u122 122),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z616,Z3823,Z7783,Z616⟩,⟨(R u32 Z1420 32),Z5384,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2187 u105 105) u122 122),Z6824,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,⟨(R u57 Z2950 57),(R Z7277 u105 105),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4784,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1582 32),Z5535,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2341,(R Z6921 u89 89),Z2341,Z2341⟩,⟨(R Z3207 u122 122),(R Z7446 u105 105),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩⟩,⟨⟨⟨Z185,Z3455,Z7643,Z185⟩,⟨Z1130,Z4966,Z1130,Z1130⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6357 u89 89),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2612 113),Z7076,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z400,Z3653,(R Z7721 u89 89),Z400⟩,⟨(R u57 Z1261 57),Z5202,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨Z2023,Z6732,Z2023,Z2023⟩,⟨Z2796,(R Z7204 u89 89),Z2796,Z2796⟩⟩,⟨⟨(R Z668 u69 69),Z3864,Z7804,(R Z668 u69 69)⟩,⟨Z1466,Z5430,Z1466,Z1466⟩,⟨Z2232,Z6844,Z2232,Z2232⟩,⟨Z3031,(R Z7336 u105 105),Z3031,Z3031⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4819,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u32 Z1639 32),Z5608,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2377 112),(R Z6971 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3260,Z7495,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z257,Z3500,(R Z7667 u105 105),Z257⟩,⟨Z1161,Z4990,Z1161,Z1161⟩,⟨Z1932,(R Z6467 u105 105),Z1932,Z1932⟩,⟨Z2661,(R Z7118 u89 89),Z2661,Z2661⟩⟩,⟨⟨(R Z508 u73 73),Z3697,(R Z7738 u122 122),(R Z508 u73 73)⟩,⟨Z1333,Z5314,Z1333,Z1333⟩,⟨(R u48 Z2048 48),(R Z6757 u105 105),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2833,Z7232,Z2833,Z2833⟩⟩,⟨⟨Z720,Z4733,(R (R Z7824 u105 105) u122 122),Z720⟩,⟨(R Z1515 u89 89),Z5459,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2255 48),(R Z6867 u105 105),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3099 u122 122),(R Z7363 u105 105),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z1019,Z4912,Z1019,Z1019⟩,⟨Z1749,Z5637,Z1749,Z1749⟩,⟨(R u48 Z2409 48),(R Z6990 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3322,(R Z7524 u105 105),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3384,(R Z7571 u105 105),(R u1 Z89 1)⟩,⟨Z1072,Z4934,Z1072,Z1072⟩,⟨Z1820,Z6063,Z1820,Z1820⟩,⟨(R u48 Z2464 48),(R Z7020 u105 105),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z310,Z3542,(R Z7692 u89 89),Z310⟩,⟨Z1196,Z5035,Z1196,Z1196⟩,⟨Z1976,Z6597,Z1976,Z1976⟩,⟨(R u113 Z2714 113),Z7140,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z568,Z3763,(R Z7769 u105 105),Z568⟩,⟨Z1403,Z5363,Z1403,Z1403⟩,⟨Z2145,(R Z6799 u105 105),Z2145,Z2145⟩,⟨Z2892,Z7256,Z2892,Z2892⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4768,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1559 96),Z5493,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2312,Z6896,Z2312,Z2312⟩,⟨(R Z3156 u121 121),Z7430,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩⟩,⟨⟨⟨Z161,Z3433,(R Z7617 u105 105),Z161⟩,⟨Z1108,Z4954,Z1108,Z1108⟩,⟨Z1853,Z6199,Z1853,Z1853⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z7049,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨Z356,Z3619,(R (R Z7709 u89 89) u122 122),Z356⟩,⟨(R u96 Z1232 96),Z5117,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2004,Z6697,Z2004,Z2004⟩,⟨Z2774,(R Z7177 u89 89),Z2774,Z2774⟩⟩,⟨⟨Z622,Z3828,(R Z7788 u122 122),Z622⟩,⟨(R u32 Z1430 32),Z5391,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2199,(R Z6830 u89 89),Z2199,Z2199⟩,⟨Z2962,Z7282,Z2962,Z2962⟩⟩,⟨⟨(R Z931 u81 81),Z4792,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1602 96),Z5550,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2345,(R Z6935 u89 89),Z2345,Z2345⟩,⟨Z3222,(R Z7469 u105 105),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3462,Z7648,(R u1 Z195 1)⟩,⟨Z1139,Z4970,Z1139,Z1139⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6373 u105 105),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2616 113),(R Z7088 u105 105),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z459,Z3660,(R Z7725 u89 89),Z459⟩,⟨Z1309,Z5214,Z1309,Z1309⟩,⟨Z2027,Z6738,Z2027,Z2027⟩,⟨(R (R Z2810 u51 51) u53 53),Z7209,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z676,Z3874,(R Z7809 u122 122),Z676⟩,⟨Z1485,Z5434,Z1485,Z1485⟩,⟨(R Z2237 u105 105),(R Z6853 u122 122),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3035,(R Z7345 u89 89),Z3035,Z3035⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4859,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u96 Z1644 96),Z5616,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2387 112),Z6976,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7505 u105 105),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3506,(R Z7671 u105 105),(R Z268 u2 2)⟩,⟨Z1167,Z4995,Z1167,Z1167⟩,⟨Z1945,(R (R Z6507 u89 89) u105 105),Z1945,Z1945⟩,⟨Z2668,(R Z7122 u89 89),Z2668,Z2668⟩⟩,⟨⟨Z522,Z3708,(R Z7745 u122 122),Z522⟩,⟨(R (R Z1357 u89 89) u122 122),Z5320,(R (R Z1357 u89 89) u122 122),(R (R Z1357 u89 89) u122 122)⟩,⟨(R u112 Z2064 112),Z6762,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2837,(R Z7239 u89 89),Z2837,Z2837⟩⟩,⟨⟨Z735,Z4737,(R Z7828 u105 105),Z735⟩,⟨(R u32 Z1520 32),Z5466,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2269 112),Z6872,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3104 u122 122),Z7373,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z1024,Z4917,Z1024,Z1024⟩,⟨(R Z1759 u97 97),Z5687,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2429 112),(R Z6998 u122 122),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3327,(R Z7532 u105 105),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3339,(R Z7543 u122 122),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1040,Z4922,Z1040,Z1040⟩,⟨(R (R Z1789 u33 33) u51 51),Z5773,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2434 112),Z7005,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u66 Z286 66),Z3517,Z7676,(R u66 Z286 66)⟩,⟨Z1180,Z5005,Z1180,Z1180⟩,⟨Z1954,(R (R Z6522 u89 89) u122 122),Z1954,Z1954⟩,⟨Z2673,(R Z7127 u89 89),Z2673,Z2673⟩⟩,⟨⟨Z544,Z3719,(R Z7752 u105 105),Z544⟩,⟨Z1368,Z5333,Z1368,Z1368⟩,⟨(R u112 Z2073 112),(R Z6772 u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2861,(R Z7244 u89 89),Z2861,Z2861⟩⟩,⟨⟨Z762,Z4744,Z7833,Z762⟩,⟨(R u32 Z1531 32),Z5472,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2280 112),(R Z6882 u122 122),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3115,(R (R Z7380 u105 105) u122 122),Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3395,(R (R Z7585 u89 89) u122 122),(R u1 Z100 1)⟩,⟨(R (R Z1091 u69 69) u81 81),Z4939,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1834,Z6085,Z1834,Z1834⟩,⟨(R u112 Z2472 112),Z7026,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z326,Z3564,(R Z7697 u89 89),Z326⟩,⟨Z1201,Z5058,Z1201,Z1201⟩,⟨Z1988,Z6625,Z1988,Z1988⟩,⟨(R u113 Z2725 113),(R Z7153 u105 105),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z593,Z3800,Z7774,Z593⟩,⟨(R Z1408 u89 89),Z5375,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2158,(R Z6811 u105 105),Z2158,Z2158⟩,⟨(R u57 (R u49 Z2904 49) 57),Z7268,(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4774,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1575 32),Z5512,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2318,Z6905,Z2318,Z2318⟩,⟨Z3184,(R (R Z7437 u89 89) u105 105),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u66 Z178 66),Z3441,(R (R Z7636 u89 89) u105 105),(R u66 Z178 66)⟩,⟨Z1121,Z4959,Z1121,Z1121⟩,⟨Z1867,(R Z6221 u122 122),Z1867,Z1867⟩,⟨(R u113 Z2555 113),Z7058,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z377,Z3639,(R (R Z7714 u89 89) u105 105),Z377⟩,⟨(R u96 Z1242 96),Z5126,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2015,(R Z6724 u105 105),Z2015,Z2015⟩,⟨Z2782,(R Z7185 u122 122),Z2782,Z2782⟩⟩,⟨⟨(R Z644 u9 9),Z3854,(R Z7797 u105 105),(R Z644 u9 9)⟩,⟨(R u96 Z1445 96),Z5407,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2209,(R Z6835 u89 89),Z2209,Z2209⟩,⟨Z3005,(R Z7291 u122 122),Z3005,Z3005⟩⟩,⟨⟨(R Z957 u17 17),Z4804,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u96 Z1607 96),Z5589,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2359 48),(R Z6948 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3235,(R Z7486 u122 122),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3488,Z7655,(R u1 Z206 1)⟩,⟨Z1146,Z4980,Z1146,Z1146⟩,⟨(R (R Z1922 u69 69) u97 97),Z6397,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2647,(R Z7107 u89 89),Z2647,Z2647⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3670,(R (R Z7730 u89 89) u122 122),(R (R Z480 u2 2) u9 9)⟩,⟨Z1321,Z5236,Z1321,Z1321⟩,⟨(R u48 Z2035 48),Z6746,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2818,Z7221,Z2818,Z2818⟩⟩,⟨⟨Z702,Z3880,Z7817,Z702⟩,⟨Z1501,Z5439,Z1501,Z1501⟩,⟨Z2242,Z6859,Z2242,Z2242⟩,⟨(R Z3051 u121 121),(R (R Z7350 u89 89) u122 122),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z999,Z4883,Z999,Z999⟩,⟨(R u96 Z1658 96),Z5624,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2402 48),(R Z6983 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7516 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3357,(R (R Z7549 u105 105) u122 122),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1045,Z4927,Z1045,Z1045⟩,⟨(R Z1812 u97 97),(R Z5985 u89 89),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2456 48),Z7010,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R u66 Z291 66),Z3525,(R Z7682 u122 122),(R u66 Z291 66)⟩,⟨Z1187,Z5014,Z1187,Z1187⟩,⟨Z1958,(R Z6541 u105 105),Z1958,Z1958⟩,⟨Z2677,Z7131,Z2677,Z2677⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3741,Z7757,(R (R Z559 u67 67) u73 73)⟩,⟨Z1375,Z5342,Z1375,Z1375⟩,⟨Z2084,(R Z6782 u89 89),Z2084,Z2084⟩,⟨Z2867,Z7248,Z2867,Z2867⟩⟩,⟨⟨Z767,Z4748,(R Z7840 u122 122),Z767⟩,⟨(R u96 Z1546 96),Z5477,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2287 112),Z6889,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3134,(R Z7392 u122 122),Z3134,Z3134⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3417,Z7591,(R u1 Z104 1)⟩,⟨Z1096,Z4943,Z1096,Z1096⟩,⟨Z1845,Z6149,Z1845,Z1845⟩,⟨(R u112 Z2478 112),Z7032,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z346,Z3596,(R Z7701 u89 89),Z346⟩,⟨(R u32 Z1210 32),Z5088,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1993,(R (R Z6641 u105 105) u122 122),Z1993,Z1993⟩,⟨Z2749,(R Z7157 u105 105),Z2749,Z2749⟩⟩,⟨⟨Z601,Z3817,(R (R Z7779 u105 105) u122 122),Z601⟩,⟨(R Z1412 u89 89),Z5381,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R Z2184 u105 105),Z6820,(R Z2184 u105 105),(R Z2184 u105 105)⟩,⟨(R u57 (R u49 Z2911 49) 57),(R Z7274 u105 105),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨Z894,Z4779,Z894,Z894⟩,⟨(R u32 Z1579 32),Z5516,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2331,(R Z6910 u105 105),Z2331,Z2331⟩,⟨Z3204,(R (R Z7441 u89 89) u122 122),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3451,(R (R Z7640 u89 89) u122 122),(R u66 Z182 66)⟩,⟨Z1126,Z4963,Z1126,Z1126⟩,⟨Z1871,Z6315,Z1871,Z1871⟩,⟨(R u113 Z2603 113),Z7066,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z385,Z3645,(R Z7718 u89 89),Z385⟩,⟨Z1250,Z5196,Z1250,Z1250⟩,⟨Z2020,(R Z6728 u122 122),Z2020,Z2020⟩,⟨Z2786,(R Z7195 u105 105),Z2786,Z2786⟩⟩,⟨⟨Z660,Z3861,(R Z7801 u105 105),Z660⟩,⟨(R u96 Z1457 96),Z5423,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2223,(R Z6841 u105 105),Z2223,Z2223⟩,⟨(R u57 Z3015 57),(R Z7325 u105 105),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4809,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u32 Z1636 32),Z5600,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2364 48),(R Z6960 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3252,Z7491,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3495,Z7662,(R u1 Z213 1)⟩,⟨Z1155,Z4984,Z1155,Z1155⟩,⟨Z1929,(R Z6437 u122 122),Z1929,Z1929⟩,⟨(R (R Z2651 u50 50) u51 51),Z7114,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z497,Z3680,Z7735,Z497⟩,⟨Z1327,Z5242,Z1327,Z1327⟩,⟨(R u48 Z2044 48),Z6751,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2822,Z7229,Z2822,Z2822⟩⟩,⟨⟨Z716,Z3884,(R Z7821 u105 105),Z716⟩,⟨Z1508,Z5455,Z1508,Z1508⟩,⟨(R u48 Z2249 48),(R Z6864 u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3077,(R Z7355 u105 105),Z3077,Z3077⟩⟩,⟨⟨Z1015,Z4907,Z1015,Z1015⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5631,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2406 48),(R Z6987 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3319,(R Z7520 u89 89),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3376,(R Z7561 u122 122),(R u66 (R u65 Z70 65) 66)⟩,⟨(R (R Z1067 u17 17) u53 53),Z4931,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R (R Z1817 u67 67) u97 97),Z6035,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u48 Z2461 48),(R Z7017 u105 105),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z300,Z3531,(R Z7689 u89 89),Z300⟩,⟨Z1192,Z5028,Z1192,Z1192⟩,⟨Z1973,Z6569,Z1973,Z1973⟩,⟨(R u113 Z2708 113),Z7135,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3760,Z7764,(R (R Z564 u67 67) u73 73)⟩,⟨Z1394,Z5346,Z1394,Z1394⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6795 u89 89),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2887,Z7253,Z2887,Z2887⟩⟩,⟨⟨Z774,Z4752,(R Z7849 u122 122),Z774⟩,⟨(R u96 Z1556 96),Z5487,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2304,Z6893,Z2304,Z2304⟩,⟨(R Z3152 u121 121),Z7425,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩⟩,⟨⟨⟨Z158,Z3427,(R Z7613 u105 105),Z158⟩,⟨Z1103,Z4951,Z1103,Z1103⟩,⟨Z1850,(R Z6191 u89 89),Z1850,Z1850⟩,⟨(R u113 Z2506 113),(R Z7046 u105 105),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3616,(R Z7706 u89 89),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1219 32),Z5102,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1999,Z6673,Z1999,Z1999⟩,⟨(R (R Z2759 u50 50) u53 53),Z7168,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z617,Z3824,(R Z7784 u122 122),Z617⟩,⟨(R u32 Z1424 32),Z5385,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2188 u122 122),(R Z6826 u122 122),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2953 57),Z7279,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u66 Z921 66),Z4785,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨(R u96 Z1599 96),Z5542,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2342 u105 105),Z6922,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3208,Z7452,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z186,Z3456,(R Z7645 u105 105),Z186⟩,⟨Z1131,Z4967,Z1131,Z1131⟩,⟨(R Z1893 u33 33),Z6361,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u113 Z2613 113),Z7078,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z403,Z3654,(R Z7722 u89 89),Z403⟩,⟨(R u57 Z1267 57),Z5208,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨Z2024,Z6735,Z2024,Z2024⟩,⟨Z2797,Z7205,Z2797,Z2797⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3866,(R Z7805 u122 122),(R (R Z669 u69 69) u73 73)⟩,⟨Z1477,Z5431,Z1477,Z1477⟩,⟨Z2233,(R Z6845 u122 122),Z2233,Z2233⟩,⟨Z3032,(R Z7340 u122 122),Z3032,Z3032⟩⟩,⟨⟨(R Z984 u81 81),Z4830,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u32 Z1640 32),Z5609,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2378 112),Z6972,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3261,(R Z7498 u122 122),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z262,Z3501,(R Z7668 u105 105),Z262⟩,⟨Z1164,Z4992,Z1164,Z1164⟩,⟨Z1934,(R Z6481 u122 122),Z1934,Z1934⟩,⟨Z2665,(R Z7119 u89 89),Z2665,Z2665⟩⟩,⟨⟨Z512,Z3701,Z7739,Z512⟩,⟨(R Z1354 u89 89),Z5317,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u48 Z2050 48),Z6758,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2834,Z7233,Z2834,Z2834⟩⟩,⟨⟨Z721,Z4734,(R Z7825 u105 105),Z721⟩,⟨(R Z1517 u89 89),Z5460,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u48 Z2259 48),(R Z6868 u105 105),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3100 u122 122),(R Z7367 u122 122),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z1021,Z4913,Z1021,Z1021⟩,⟨(R u66 Z1754 66),Z5642,(R u66 Z1754 66),(R u66 Z1754 66)⟩,⟨(R u48 Z2410 48),(R Z6991 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3323,Z7525,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3385,(R Z7578 u89 89),(R u1 Z90 1)⟩,⟨Z1077,Z4935,Z1077,Z1077⟩,⟨Z1821,Z6065,Z1821,Z1821⟩,⟨(R u48 Z2466 48),(R Z7021 u105 105),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z320,Z3543,(R Z7693 u89 89),Z320⟩,⟨Z1197,Z5036,Z1197,Z1197⟩,⟨Z1977,(R Z6601 u105 105),Z1977,Z1977⟩,⟨(R u113 Z2718 113),(R Z7142 u122 122),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z587,Z3764,Z7770,Z587⟩,⟨Z1404,Z5367,Z1404,Z1404⟩,⟨Z2146,Z6800,Z2146,Z2146⟩,⟨(R u57 (R u49 Z2895 49) 57),Z7257,(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4769,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1560 96),Z5498,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2313,Z6897,Z2313,Z2313⟩,⟨(R Z3157 u121 121),(R Z7431 u122 122),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3434,(R Z7630 u122 122),(R Z162 u2 2)⟩,⟨Z1113,Z4955,Z1113,Z1113⟩,⟨Z1854,Z6201,Z1854,Z1854⟩,⟨(R u113 Z2549 113),(R Z7050 u122 122),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z357,Z3620,(R Z7710 u89 89),Z357⟩,⟨(R u96 Z1235 96),Z5118,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2007,(R Z6705 u122 122),Z2007,Z2007⟩,⟨Z2775,Z7178,Z2775,Z2775⟩⟩,⟨⟨Z628,Z3829,Z7789,Z628⟩,⟨(R u32 Z1431 32),Z5396,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2203,(R Z6831 u89 89),Z2203,Z2203⟩,⟨Z2965,(R Z7284 u122 122),Z2965,Z2965⟩⟩,⟨⟨Z936,Z4799,Z936,Z936⟩,⟨(R u96 Z1603 96),Z5552,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2348,Z6936,Z2348,Z2348⟩,⟨Z3223,(R (R Z7471 u105 105) u122 122),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3463,(R Z7649 u122 122),(R u1 Z199 1)⟩,⟨Z1141,Z4971,Z1141,Z1141⟩,⟨Z1899,Z6377,Z1899,Z1899⟩,⟨(R u113 Z2617 113),(R Z7092 u122 122),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z471,Z3661,(R Z7726 u89 89),Z471⟩,⟨Z1312,Z5215,Z1312,Z1312⟩,⟨Z2028,Z6739,Z2028,Z2028⟩,⟨(R Z2812 u51 51),(R Z7212 u122 122),(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨Z692,Z3875,Z7810,Z692⟩,⟨Z1486,Z5435,Z1486,Z1486⟩,⟨(R Z2238 u105 105),Z6854,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3044,(R (R Z7346 u89 89) u105 105),Z3044,Z3044⟩⟩,⟨⟨Z989,Z4860,Z989,Z989⟩,⟨(R u96 Z1645 96),Z5617,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2388 112),Z6978,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7512 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3509,(R Z7672 u105 105),(R Z269 u2 2)⟩,⟨Z1172,Z5001,Z1172,Z1172⟩,⟨Z1948,(R (R Z6508 u89 89) u105 105),Z1948,Z1948⟩,⟨Z2669,(R Z7123 u89 89),Z2669,Z2669⟩⟩,⟨⟨Z531,Z3710,(R Z7748 u105 105),Z531⟩,⟨(R (R Z1358 u89 89) u122 122),Z5321,(R (R Z1358 u89 89) u122 122),(R (R Z1358 u89 89) u122 122)⟩,⟨(R u112 Z2065 112),Z6766,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2838,(R Z7240 u89 89),Z2838,Z2838⟩⟩,⟨⟨Z747,Z4738,(R Z7829 u105 105),Z747⟩,⟨(R u32 Z1521 32),Z5467,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2273 112),(R Z6875 u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3105,Z7376,Z3105,Z3105⟩⟩,⟨⟨Z1025,Z4918,Z1025,Z1025⟩,⟨Z1765,Z5692,Z1765,Z1765⟩,⟨(R u112 Z2430 112),Z7001,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3328,Z7533,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3340,(R Z7546 u105 105),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1041,Z4923,Z1041,Z1041⟩,⟨(R (R Z1791 u33 33) u51 51),Z5963,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2435 112),(R Z7006 u122 122),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z287,Z3519,Z7678,Z287⟩,⟨Z1181,Z5006,Z1181,Z1181⟩,⟨Z1955,(R (R Z6524 u89 89) u122 122),Z1955,Z1955⟩,⟨Z2674,Z7128,Z2674,Z2674⟩⟩,⟨⟨Z545,Z3733,(R Z7753 u105 105),Z545⟩,⟨Z1369,Z5334,Z1369,Z1369⟩,⟨(R u112 Z2074 112),Z6773,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2864,(R (R Z7245 u89 89) u122 122),Z2864,Z2864⟩⟩,⟨⟨Z763,Z4745,(R Z7834 u122 122),Z763⟩,⟨(R u32 Z1532 32),Z5473,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2281 112),Z6883,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u57 Z3118 57),(R Z7381 u105 105),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3397,(R Z7587 u89 89),(R u1 Z101 1)⟩,⟨(R (R Z1093 u69 69) u81 81),Z4940,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1840,Z6113,Z1840,Z1840⟩,⟨(R u112 Z2473 112),Z7027,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z334,Z3566,(R (R Z7698 u89 89) u105 105),Z334⟩,⟨(R u32 Z1203 32),Z5060,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1989,(R Z6633 u105 105),Z1989,Z1989⟩,⟨(R u113 Z2726 113),(R Z7154 u105 105),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z595,Z3810,(R Z7776 u105 105),Z595⟩,⟨(R Z1409 u89 89),Z5376,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2159,(R Z6815 u122 122),Z2159,Z2159⟩,⟨(R u57 (R u49 Z2907 49) 57),(R Z7269 u122 122),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4775,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1576 32),Z5513,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2319,(R Z6906 u89 89),Z2319,Z2319⟩,⟨Z3192,(R Z7438 u89 89),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3445,(R Z7637 u89 89),(R u66 Z179 66)⟩,⟨Z1122,Z4960,Z1122,Z1122⟩,⟨Z1868,Z6237,Z1868,Z1868⟩,⟨(R u113 Z2558 113),(R Z7061 u105 105),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z378,Z3641,(R (R (R Z7715 u89 89) u105 105) u122 122),Z378⟩,⟨(R u96 Z1244 96),Z5131,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2016,Z6725,Z2016,Z2016⟩,⟨Z2783,Z7186,Z2783,Z2783⟩⟩,⟨⟨Z647,Z3858,(R Z7798 u105 105),Z647⟩,⟨(R u96 Z1446 96),Z5418,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2211,(R (R Z6836 u89 89) u122 122),Z2211,Z2211⟩,⟨Z3006,(R Z7296 u89 89),Z3006,Z3006⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4806,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1608 96),Z5592,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2360 48),Z6950,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3236,(R Z7487 u122 122),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3489,(R Z7657 u122 122),(R u1 Z207 1)⟩,⟨Z1147,Z4981,Z1147,Z1147⟩,⟨(R (R Z1923 u69 69) u97 97),Z6409,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2648,Z7108,Z2648,Z2648⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3672,(R (R Z7731 u89 89) u122 122),(R (R Z481 u2 2) u9 9)⟩,⟨Z1322,Z5238,Z1322,Z1322⟩,⟨(R u48 Z2038 48),Z6747,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2819,(R Z7224 u122 122),Z2819,Z2819⟩⟩,⟨⟨Z703,Z3881,(R Z7818 u105 105),Z703⟩,⟨Z1502,Z5440,Z1502,Z1502⟩,⟨(R u48 Z2243 48),(R Z6860 u122 122),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3052,(R Z7351 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z1005,Z4904,Z1005,Z1005⟩,⟨Z1712,Z5625,Z1712,Z1712⟩,⟨(R u48 Z2403 48),(R Z6984 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7517 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3359,(R Z7550 u105 105),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1050,Z4928,Z1050,Z1050⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z5987 u89 89),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u48 Z2457 48),(R Z7013 u122 122),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R u66 Z292 66),Z3527,Z7683,(R u66 Z292 66)⟩,⟨Z1188,Z5020,Z1188,Z1188⟩,⟨Z1959,Z6545,Z1959,Z1959⟩,⟨Z2678,Z7132,Z2678,Z2678⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3756,Z7759,(R (R Z560 u67 67) u73 73)⟩,⟨Z1376,Z5343,Z1376,Z1376⟩,⟨(R u57 Z2086 57),(R Z6786 u105 105),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2870,(R Z7250 u105 105),Z2870,Z2870⟩⟩,⟨⟨Z771,Z4749,Z7842,Z771⟩,⟨(R u96 Z1547 96),Z5480,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2292,(R Z6890 u89 89),Z2292,Z2292⟩,⟨Z3135,Z7393,Z3135,Z3135⟩⟩⟩,⟨⟨⟨Z113,Z3418,Z7593,Z113⟩,⟨Z1100,Z4944,Z1100,Z1100⟩,⟨Z1846,Z6165,Z1846,Z1846⟩,⟨(R u112 Z2481 112),(R Z7034 u122 122),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3613,(R (R Z7702 u89 89) u122 122),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1212 32),Z5089,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1995,(R (R Z6642 u105 105) u122 122),Z1995,Z1995⟩,⟨Z2750,(R Z7160 u122 122),Z2750,Z2750⟩⟩,⟨⟨Z612,Z3820,(R Z7780 u105 105),Z612⟩,⟨(R u32 Z1414 32),Z5382,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R (R Z2185 u105 105) u122 122),(R Z6822 u105 105),(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,⟨(R u57 (R u49 Z2913 49) 57),(R (R Z7275 u105 105) u122 122),(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4780,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1580 32),Z5520,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2335,(R Z6914 u122 122),Z2335,Z2335⟩,⟨(R Z3205 u122 122),(R Z7442 u89 89),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3452,(R Z7641 u89 89),(R u66 Z183 66)⟩,⟨Z1128,Z4964,Z1128,Z1128⟩,⟨Z1873,Z6319,Z1873,Z1873⟩,⟨(R u113 Z2604 113),(R Z7071 u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z386,Z3649,(R Z7719 u89 89),Z386⟩,⟨Z1255,Z5199,Z1255,Z1255⟩,⟨Z2021,Z6729,Z2021,Z2021⟩,⟨Z2787,Z7197,Z2787,Z2787⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3862,(R Z7802 u105 105),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1458 96),Z5424,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2224,Z6842,Z2224,Z2224⟩,⟨Z3018,(R Z7332 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z967,Z4810,Z967,Z967⟩,⟨(R u32 Z1637 32),Z5601,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2375 112),(R Z6964 u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3255,Z7492,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z247,Z3496,(R Z7664 u122 122),Z247⟩,⟨Z1159,Z4985,Z1159,Z1159⟩,⟨Z1930,(R Z6449 u89 89),Z1930,Z1930⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7115 u122 122),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z498,Z3686,Z7736,Z498⟩,⟨Z1328,Z5251,Z1328,Z1328⟩,⟨(R u48 Z2045 48),Z6752,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2823,Z7230,Z2823,Z2823⟩⟩,⟨⟨Z718,Z3885,(R Z7822 u105 105),Z718⟩,⟨Z1512,Z5456,Z1512,Z1512⟩,⟨(R u48 Z2253 48),(R Z6865 u105 105),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3078,Z7358,Z3078,Z3078⟩⟩,⟨⟨Z1016,Z4908,Z1016,Z1016⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5632,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2407 48),(R Z6988 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3320,(R Z7521 u89 89),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3378,(R Z7567 u89 89),(R u66 (R u65 Z71 65) 66)⟩,⟨(R (R Z1068 u17 17) u53 53),Z4932,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1818,Z6045,Z1818,Z1818⟩,⟨(R u48 Z2462 48),(R Z7018 u105 105),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z308,Z3533,(R (R Z7690 u89 89) u105 105),Z308⟩,⟨Z1193,Z5029,Z1193,Z1193⟩,⟨Z1974,Z6577,Z1974,Z1974⟩,⟨(R u113 Z2712 113),(R Z7138 u105 105),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z565,Z3761,(R Z7766 u122 122),Z565⟩,⟨Z1395,Z5354,Z1395,Z1395⟩,⟨Z2136,Z6796,Z2136,Z2136⟩,⟨Z2890,(R Z7254 u122 122),Z2890,Z2890⟩⟩,⟨⟨Z775,Z4758,(R Z7850 u122 122),Z775⟩,⟨(R u96 Z1557 96),Z5489,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2307,(R Z6894 u105 105),Z2307,Z2307⟩,⟨(R Z3153 u121 121),(R Z7427 u105 105),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩⟩,⟨⟨⟨Z159,Z3430,(R Z7614 u105 105),Z159⟩,⟨Z1105,Z4952,Z1105,Z1105⟩,⟨Z1851,Z6193,Z1851,Z1851⟩,⟨(R u113 Z2507 113),Z7047,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z353,Z3617,(R Z7707 u89 89),Z353⟩,⟨(R u32 Z1221 32),Z5108,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2001,(R Z6677 u122 122),Z2001,Z2001⟩,⟨Z2762,(R Z7170 u122 122),Z2762,Z2762⟩⟩,⟨⟨Z618,Z3825,Z7785,Z618⟩,⟨(R u32 Z1425 32),Z5389,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2189,Z6827,Z2189,Z2189⟩,⟨(R u57 Z2956 57),(R Z7280 u122 122),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u66 Z923 66),Z4788,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R u96 Z1600 96),Z5543,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2343 u105 105),(R Z6925 u105 105),(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨(R Z3210 u122 122),(R Z7465 u122 122),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨Z187,Z3458,Z7646,Z187⟩,⟨Z1134,Z4968,Z1134,Z1134⟩,⟨(R (R Z1894 u33 33) u53 53),Z6363,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2614 113),(R Z7084 u89 89),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z404,Z3656,(R Z7723 u89 89),Z404⟩,⟨(R (R Z1275 u9 9) u17 17),Z5209,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2025,Z6736,Z2025,Z2025⟩,⟨Z2807,Z7206,Z2807,Z2807⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3868,Z7806,(R (R Z670 u69 69) u73 73)⟩,⟨Z1483,Z5432,Z1483,Z1483⟩,⟨Z2234,(R Z6849 u105 105),Z2234,Z2234⟩,⟨Z3033,(R Z7343 u89 89),Z3033,Z3033⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4831,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u32 Z1642 32),Z5610,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2385 112),Z6973,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3262,(R Z7501 u89 89),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z263,Z3503,(R Z7669 u105 105),Z263⟩,⟨Z1165,Z4993,Z1165,Z1165⟩,⟨Z1936,(R (R Z6505 u89 89) u105 105),Z1936,Z1936⟩,⟨Z2666,(R Z7120 u89 89),Z2666,Z2666⟩⟩,⟨⟨Z518,Z3706,(R Z7741 u105 105),Z518⟩,⟨(R (R Z1355 u89 89) u122 122),Z5318,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨(R u112 Z2058 112),Z6760,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2835,(R Z7235 u122 122),Z2835,Z2835⟩⟩,⟨⟨Z723,Z4735,(R Z7826 u105 105),Z723⟩,⟨(R Z1518 u89 89),Z5464,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u48 Z2260 48),Z6870,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3101 u122 122),(R Z7370 u105 105),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z1022,Z4915,Z1022,Z1022⟩,⟨(R u66 Z1757 66),Z5665,(R u66 Z1757 66),(R u66 Z1757 66)⟩,⟨(R u48 Z2411 48),(R Z6994 u105 105),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3325,Z7527,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3388,(R (R Z7581 u89 89) u105 105),(R u1 Z91 1)⟩,⟨Z1083,Z4936,Z1083,Z1083⟩,⟨Z1822,(R Z6075 u105 105),Z1822,Z1822⟩,⟨(R u48 Z2467 48),Z7023,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z321,Z3553,(R (R Z7694 u89 89) u122 122),Z321⟩,⟨Z1198,Z5039,Z1198,Z1198⟩,⟨Z1978,(R Z6603 u105 105),Z1978,Z1978⟩,⟨(R u113 Z2719 113),(R Z7145 u105 105),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z588,Z3793,Z7771,Z588⟩,⟨Z1405,Z5372,Z1405,Z1405⟩,⟨Z2151,(R Z6803 u122 122),Z2151,Z2151⟩,⟨(R u57 (R u49 Z2898 49) 57),(R Z7258 u105 105),(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4770,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1561 96),Z5499,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2314,(R Z6898 u122 122),Z2314,Z2314⟩,⟨Z3158,(R Z7434 u89 89),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3436,(R Z7633 u89 89),(R Z163 u2 2)⟩,⟨Z1114,Z4956,Z1114,Z1114⟩,⟨Z1858,(R Z6205 u105 105),Z1858,Z1858⟩,⟨(R u113 Z2551 113),Z7051,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z365,Z3632,(R Z7711 u89 89),Z365⟩,⟨(R u96 Z1236 96),Z5119,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2009,Z6719,Z2009,Z2009⟩,⟨Z2777,(R Z7181 u105 105),Z2777,Z2777⟩⟩,⟨⟨Z634,Z3830,(R Z7791 u122 122),Z634⟩,⟨(R u32 Z1432 32),Z5397,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2204,(R (R Z6832 u89 89) u105 105),Z2204,Z2204⟩,⟨Z2999,(R Z7287 u122 122),Z2999,Z2999⟩⟩,⟨⟨Z941,Z4800,Z941,Z941⟩,⟨(R u96 Z1604 96),Z5559,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2349 48),(R Z6939 u105 105),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3225,(R Z7472 u105 105),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3464,Z7650,(R u1 Z200 1)⟩,⟨Z1142,Z4972,Z1142,Z1142⟩,⟨(R Z1918 u97 97),Z6381,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2628,(R Z7096 u89 89),Z2628,Z2628⟩⟩,⟨⟨Z472,Z3663,(R (R Z7727 u89 89) u122 122),Z472⟩,⟨Z1315,Z5217,Z1315,Z1315⟩,⟨Z2029,(R Z6741 u105 105),Z2029,Z2029⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7216 u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z694,Z3876,(R Z7812 u122 122),Z694⟩,⟨Z1489,Z5436,Z1489,Z1489⟩,⟨(R Z2239 u105 105),(R Z6856 u105 105),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R Z3046 u121 121),(R Z7347 u89 89),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z991,Z4861,Z991,Z991⟩,⟨(R u96 Z1648 96),Z5618,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2389 112),(R Z6979 u122 122),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7513 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3510,Z7673,(R Z270 u2 2)⟩,⟨Z1173,Z5002,Z1173,Z1173⟩,⟨Z1950,(R Z6509 u89 89),Z1950,Z1950⟩,⟨Z2670,(R Z7124 u89 89),Z2670,Z2670⟩⟩,⟨⟨(R Z533 u9 9),Z3712,(R Z7749 u105 105),(R Z533 u9 9)⟩,⟨(R Z1359 u122 122),Z5330,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R u112 Z2067 112),(R Z6768 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2839,(R (R Z7241 u89 89) u105 105),Z2839,Z2839⟩⟩,⟨⟨Z748,Z4740,(R (R Z7830 u105 105) u122 122),Z748⟩,⟨(R u32 Z1522 32),Z5468,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2274 112),(R Z6878 u122 122),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3108,(R Z7377 u105 105),Z3108,Z3108⟩⟩,⟨⟨Z1037,Z4919,Z1037,Z1037⟩,⟨Z1770,Z5754,Z1770,Z1770⟩,⟨(R u112 Z2431 112),(R Z7002 u105 105),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3333,Z7534,Z3333,Z3333⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35896 ok35896)
