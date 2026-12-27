import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s21275 : Store4 := (node (node (node (node (node (node (lf 188431) (lf 1318924) (lf 188431) (lf 188431)) (node (lf 9076653868811560468630) (lf 10335322138) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 138003407790235) (lf 3293461)) (node (node (lf 117658348617879) (lf 891806195512819754) (lf 117658348617879) (lf 117658348617879)) (node (lf 12684992669) (lf 16509747236) (lf 12684992669) (lf 12684992669)) (lf 958573) (lf 3440993)) (node (node (lf 3020234789) (lf 1071967769371164684) (lf 3020234789) (lf 3020234789)) (node (lf 59928551710789) (lf 1126008766681628740) (lf 59928551710789) (lf 59928551710789)) (lf 13577380161132323012656) (lf 6862891440528599253016)) (node (node (lf 3288702993) (lf 13288128532) (lf 3288702993) (lf 3288702993)) (lf 1098999269854716114) (lf 1702429936633724986) (lf 8043591150937750011934))) (node (node (node (lf 109962438312080) (lf 1107974028549603342) (lf 109962438312080) (lf 109962438312080)) (node (lf 1531963) (lf 1098969576328445988) (lf 1531963) (lf 1531963)) (lf 14832853197) (lf 3424553)) (node (node (lf 50031738740763) (lf 129753177489476) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292335) (lf 108862791794726) (lf 12819292335) (lf 12819292335)) (lf 15906726059) (lf 3309943)) (node (node (lf 11879653543) (lf 1062927584633061390) (lf 11879653543) (lf 11879653543)) (node (lf 114912858267791) (lf 1108015258624950340) (lf 114912858267791) (lf 114912858267791)) (lf 16309182643) (lf 6641539521041959993372)) (node (node (lf 168229171806259) (lf 909809593067274262) (lf 168229171806259) (lf 168229171806259)) (lf 118211661586583) (lf 114852675792889672658419804) (lf 8043735266125826129950))) (node (node (node (lf 95668115996815) (lf 891801246972297238) (lf 95668115996815) (lf 95668115996815)) (node (lf 105015911276699) (lf 1098976173398310948) (lf 105015911276699) (lf 105015911276699)) (lf 8523603999) (lf 3359031)) (node (node (lf 51131384569883) (lf 78069889089548) (lf 51131384569883) (lf 51131384569883)) (node (lf 1548449) (lf 111062083518506) (lf 1548449) (lf 1548449)) (lf 139104396091597) (lf 3416479)) (node (node (lf 59926403964941) (lf 82465788182548) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436448785) (lf 135253487173706) (lf 5436448785) (lf 5436448785)) (lf 1684415537855774774) (lf 6862972507520915324956)) (node (node (lf 134702859460787) (lf 9224173760060007530518) (lf 134702859460787) (lf 134702859460787)) (lf 14564384969) (lf 115457138711704186634616894) (lf 8043699246124900122670))) (node (node (node (lf 1243039680132481045) (lf 108862456250404) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4094124085) (lf 1098987168514752548) (lf 4094124085) (lf 4094124085)) (lf 106390194915959185433296928) (lf 3342667)) (node (node (lf 105014031999119) (lf 130849265975308) (lf 105014031999119) (lf 105014031999119)) (node (lf 126458200178887) (lf 1125997771565334578) (lf 126458200178887) (lf 126458200178887)) (lf 132507192058063) (lf 8043483056850111528976)) (node (node (lf 105015105904807) (lf 135247849357332) (lf 105015105904807) (lf 105015105904807)) (node (lf 120410953392339) (lf 137455463252086) (lf 120410953392339) (lf 120410953392339)) (lf 9372063017957162926262) (lf 9371783744745506291740)) (node (node (lf 101717107957911) (lf 137449020801046) (lf 101717107957911) (lf 101717107957911)) (lf 50033349713947) (lf 2105599) (lf 8043708269816829296716)))) (node (node (node (node (lf 581655) (lf 88520215789582) (lf 581655) (lf 581655)) (node (lf 8120639513) (lf 108861986488346) (lf 8120639513) (lf 8120639513)) (lf 9224371956933029609626) (lf 3162395)) (node (node (lf 1253401) (lf 1098971778372239402) (lf 1253401) (lf 1253401)) (node (lf 4228341807) (lf 1126029657402867748) (lf 4228341807) (lf 4228341807)) (lf 958501) (lf 3539297)) (node (node (lf 1368103) (lf 1108016358136594444) (lf 1368103) (lf 1368103)) (node (lf 130306155323595) (lf 1107996566926999620) (lf 130306155323595) (lf 130306155323595)) (lf 9445818464107209818288) (lf 7526983234382605828120)) (node (node (lf 11879702697) (lf 1107996566926999572) (lf 11879702697) (lf 11879702697)) (lf 47834326425623) (lf 140204578791611) (lf 7527109338470707314718))) (node (node (node (lf 42334217805837) (lf 93469293232148) (lf 42334217805837) (lf 42334217805837)) (node (lf 32439015923739) (lf 93463052107812) (lf 32439015923739) (lf 32439015923739)) (lf 16980353237) (lf 3260715)) (node (node (lf 1270064576834289691) (lf 13288874054) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 17114325167) (lf 134151559610406) (lf 17114325167) (lf 17114325167)) (lf 16846250187) (lf 3449251)) (node (node (lf 163830319906859) (lf 91268994875406) (lf 163830319906859) (lf 163830319906859)) (node (lf 122609439694991) (lf 1126035154961088580) (lf 122609439694991) (lf 122609439694991)) (lf 139104664576181) (lf 7600770212876601507868)) (node (node (lf 102266796671155) (lf 1071939182068531222) (lf 102266796671155) (lf 102266796671155)) (lf 9076798002144061571270) (lf 114852675792886373586534460) (lf 9298140884738121613342))) (node (node (node (lf 113261375897743) (lf 88521021095962) (lf 113261375897743) (lf 113261375897743)) (node (lf 138001528610971) (lf 111055641018404) (lf 138001528610971) (lf 138001528610971)) (lf 14967070879) (lf 3408193)) (node (node (lf 120958896832669) (lf 82465788182540) (lf 120958896832669) (lf 120958896832669)) (node (lf 9445588753034933305504) (lf 129753781469226) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1135039063399416012) (lf 3359103)) (node (node (lf 103365905588394) (lf 1071939182068416532) (lf 103365905588394) (lf 103365905588394)) (node (lf 16174948559) (lf 9224480033421971603530) (lf 16174948559) (lf 16174948559)) (lf 140204444672215) (lf 7822230220953321111580)) (node (node (lf 134152768102578) (lf 1071939182068793366) (lf 134152768102578) (lf 134152768102578)) (lf 16711885013) (lf 140204578889951) (lf 8043618184630142189620))) (node (node (node (lf 30238650343447) (lf 2105380) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094074909) (lf 13556596772) (lf 4094074909) (lf 4094074909)) (lf 1826977) (lf 3227987)) (node (node (lf 8191210140627843104918) (lf 1071954575231434764) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1663051) (lf 8781560004074392862770) (lf 1663051) (lf 1663051)) (lf 140203773485263) (lf 7526983229984559317008)) (node (node (lf 131403384971407) (lf 801734195516096532) (lf 131403384971407) (lf 131403384971407)) (lf 133055538430163) (lf 13872528070710259286072) (lf 8043744272225569259548)) (node (node (lf 105015642841239) (lf 84666959036442) (lf 105015642841239) (lf 105015642841239)) (lf 138003542139091) (lf 3350935) (lf 10805583892)))) (node (node (node (node (lf 1646737) (lf 88520216051726) (lf 1646737) (lf 1646737)) (node (lf 16711622839) (lf 765703198936973348) (lf 16711622839) (lf 16711622839)) (lf 6241869901) (lf 3326235)) (node (node (lf 12416393367) (lf 891810593559330866) (lf 12416393367) (lf 12416393367)) (node (lf 8523341879) (lf 1126035154961088548) (lf 8523341879) (lf 8523341879)) (lf 16040911015) (lf 3309935)) (node (node (lf 100617059377319) (lf 7305586271203111387150) (lf 100617059377319) (lf 100617059377319)) (node (lf 1062970472298815690) (lf 1098993765584617540) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 16846332147) (lf 7527046284777389129752)) (node (node (lf 11879686289) (lf 1108016358136594452) (lf 11879686289) (lf 11879686289)) (lf 119311441748167) (lf 9372081034555501134010) (lf 8043618172535514284062))) (node (node (node (lf 1171471) (lf 1318932) (lf 1171471) (lf 1171471)) (node (lf 94905178124558541550665770) (lf 11408850980) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 16980353181) (lf 3408175)) (node (node (lf 981886983952629915) (lf 13557309514) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1056831) (lf 909820588183814186) (lf 1056831) (lf 1056831)) (lf 1941613) (lf 3187075)) (node (node (lf 102266259734699) (lf 1107963581578117134) (lf 102266259734699) (lf 102266259734699)) (node (lf 131406606491791) (lf 130855172161606) (lf 131406606491791) (lf 131406606491791)) (lf 139104664330421) (lf 8855148809891132719132)) (node (node (lf 1482805) (lf 7305658333195195957270) (lf 1482805) (lf 1482805)) (lf 9076798002144061472918) (lf 139104664527037) (lf 7527109346167288709164))) (node (node (node (lf 10035389090458612408332) (lf 891801247240732698) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 138001260044443) (lf 130849266237476) (lf 138001260044443) (lf 138001260044443)) (lf 17114587343) (lf 3522881)) (node (node (lf 52228882915351) (lf 1125984577425457164) (lf 52228882915351) (lf 52228882915351)) (node (lf 5839118407) (lf 137450362978346) (lf 5839118407) (lf 5839118407)) (lf 1135039063399170220) (lf 3539327)) (node (node (lf 1433647) (lf 93461307228180) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 135254024044626) (lf 14027432081) (lf 14027432081)) (lf 136905775308983) (lf 7527109337371195686940)) (node (node (lf 34638307680295) (lf 108861718052886) (lf 34638307680295) (lf 34638307680295)) (lf 16711884953) (lf 9445881521099734106334) (lf 8043699252721969889338))) (node (node (node (lf 47832447000599) (lf 91270270189606) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107741) (lf 1107996566926999588) (lf 8389107741) (lf 8389107741)) (lf 1777873) (lf 3391829)) (node (node (lf 270367) (lf 557068) (lf 270367) (lf 270367)) (node (lf 120410416455883) (lf 8707809056576439468082) (lf 120410416455883) (lf 120410416455883)) (lf 140203773452463) (lf 9371720687753653223440)) (node (node (lf 7010555477762724118670) (lf 1098971775351734292) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 46734814781461) (lf 1153058410315055288) (lf 9371927859933582409756)) (node (node (lf 105015642742935) (lf 1062934181702828058) (lf 105015642742935) (lf 105015642742935)) (lf 122610245066955) (lf 3547567) (lf 10804822028)))) (node (node (node (node (lf 11342651537) (lf 10805690382) (lf 11342651537) (lf 11342651537)) (node (lf 12416524441) (lf 909818389160312868) (lf 12416524441) (lf 12416524441)) (lf 6241820701) (lf 3490079)) (node (node (lf 1269787) (lf 111061479538756) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 909818389160558630) (lf 12819325111) (lf 12819325111)) (lf 1108016365720617126) (lf 3506545)) (node (node (lf 126455515512999) (lf 891790796242845710) (lf 126455515512999) (lf 126455515512999)) (node (lf 61028197556295) (lf 16375513156) (lf 61028197556295) (lf 61028197556295)) (lf 16577880275) (lf 8043744270026546003992)) (node (node (lf 16174686353) (lf 765694402843934742) (lf 16174686353) (lf 16174686353)) (lf 119311441649815) (lf 9372076526007534436538) (lf 9371783745845017919518))) (node (node (node (lf 43433863553039) (lf 137449758998548) (lf 43433863553039) (lf 43433863553039)) (node (lf 103916399583387) (lf 891810587452260388) (lf 103916399583387) (lf 103916399583387)) (lf 6376087583) (lf 3309875)) (node (node (lf 33537051025429) (lf 16778535034) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564849) (lf 1107978974740906026) (lf 1564849) (lf 1564849)) (lf 68727060930637) (lf 3309947)) (node (node (lf 1417261) (lf 129751902421006) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297806) (lf 8707809069770579001418) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1135041812513849524) (lf 6862963500321660567580)) (node (node (lf 64324987297813) (lf 8707628897198181531670) (lf 64324987297813) (lf 64324987297813)) (lf 5973385241) (lf 9445872513899808129212) (lf 8043618181331607306286))) (node (node (node (lf 29139004497941) (lf 1098966830100152346) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150619963546) (lf 909835981346619428) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 778321) (lf 3195211)) (node (node (lf 86441664369572614550765582) (lf 108856349065228) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 127008023109831) (lf 1062947375842623538) (lf 127008023109831) (lf 127008023109831)) (lf 69826438094895) (lf 5829873768000938803216)) (node (node (lf 97318524510375) (lf 294932) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728595) (lf 135255768875116) (lf 1728595) (lf 1728595)) (lf 140204310192311) (lf 8043618171436002656284)) (node (node (lf 65424633159703) (lf 129752439291926) (lf 65424633159703) (lf 65424633159703)) (lf 52232909905947) (lf 1056895) (lf 8855419042361449857082))) (node (node (node (lf 100615985504407) (lf 1062940782329954342) (lf 100615985504407) (lf 100615985504407)) (node (lf 16980091067) (lf 1126015363751493668) (lf 16980091067) (lf 16980091067)) (lf 1925351) (lf 3539287)) (node (node (lf 1319071) (lf 1071965570347876364) (lf 1319071) (lf 1319071)) (node (lf 128656686547147) (lf 9224480020227832070194) (lf 128656686547147) (lf 128656686547147)) (lf 9372026984762365821102) (lf 7600977371862391160848)) (node (node (lf 8781505959783715618958) (lf 557076) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 102762974726248130400518164) (lf 69827377979451) (lf 8043555122140730982430)) (node (node (lf 9076653869361651925158) (lf 7748380193164053757978) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 122610245001371) (lf 3457297) (lf 10805084172))))) (node (node (node (node (node (lf 319503) (lf 134151224066060) (lf 319503) (lf 319503)) (node (lf 3825655833) (lf 1062934181703090202) (lf 3825655833) (lf 3825655833)) (lf 9224371956933029675210) (lf 3424537)) (node (node (lf 963870386419859607) (lf 909820594022334506) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16980091053) (lf 16778215460) (lf 16980091053) (lf 16980091053)) (lf 892997) (lf 3473761)) (node (node (lf 3557105701) (lf 1107996566926999564) (lf 3557105701) (lf 3557105701)) (node (lf 42336231399437) (lf 945866977925742660) (lf 42336231399437) (lf 42336231399437)) (lf 13577380161132188794928) (lf 7526974227183351070744)) (node (node (lf 3288670225) (lf 1098987168514752532) (lf 3288670225) (lf 3288670225)) (lf 134155184308437) (lf 140204713140459) (lf 6863008537417445982238))) (node (node (node (lf 24740957921293) (lf 1125988427059118094) (lf 24740957921293) (lf 24740957921293)) (node (lf 33539064422427) (lf 1107976775717404708) (lf 33539064422427) (lf 33539064422427)) (lf 16980353243) (lf 3162411)) (node (node (lf 1270046982769180699) (lf 134151224066116) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12819292319) (lf 7748542329347709157414) (lf 12819292319) (lf 12819292319)) (lf 16846282987) (lf 3375481)) (node (node (lf 12416524455) (lf 1071934784022020110) (lf 12416524455) (lf 12416524455)) (node (lf 122609439695047) (lf 1126029657402867780) (lf 122609439695047) (lf 122609439695047)) (lf 2007157) (lf 6715326497336932417564)) (node (node (lf 102816619602099) (lf 945838390623109142) (lf 102816619602099) (lf 102816619602099)) (lf 135804116164759) (lf 114852675792889672658419772) (lf 8043744273325080887326))) (node (node (node (lf 113260302041231) (lf 10805755926) (lf 113260302041231) (lf 113260302041231)) (node (lf 138001528610995) (lf 1107983372787269668) (lf 138001528610995) (lf 138001528610995)) (lf 14967070935) (lf 3359035)) (node (node (lf 85837127663781805736230924) (lf 9529573388) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1515697) (lf 115460130095146) (lf 1515697) (lf 1515697)) (lf 139104396091565) (lf 3441021)) (node (node (lf 90673421238059478307651596) (lf 801723200399654932) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7583965201) (lf 137452510462026) (lf 7583965201) (lf 7583965201)) (lf 140204444672243) (lf 7527055294175667142684)) (node (node (lf 103366442524850) (lf 891795194289618966) (lf 103366442524850) (lf 103366442524850)) (lf 16711885015) (lf 115457138711704186097745982) (lf 8043708253324154880046))) (node (node (node (lf 1243039680132513813) (lf 111061479538724) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4094124077) (lf 1107994367903711268) (lf 4094124077) (lf 4094124077)) (lf 1827037) (lf 3391821)) (node (node (lf 122606218043535) (lf 135247849357324) (lf 122606218043535) (lf 122606218043535)) (node (lf 14027399367) (lf 108863597101106) (lf 14027399367) (lf 14027399367)) (lf 140203907735759) (lf 9371648630159615164432)) (node (node (lf 96218744414351) (lf 137447141048340) (lf 96218744414351) (lf 96218744414351)) (lf 133605361377491) (lf 9372058511608756486326) (lf 7600977378459460927516)) (node (node (lf 101717107859607) (lf 9224480004834669281302) (lf 101717107859607) (lf 101717107859607)) (lf 67626072694811) (lf 2105597) (lf 9371873843126332932172)))) (node (node (node (node (lf 581671) (lf 747686058359308302) (lf 581671) (lf 581671)) (node (lf 12416639157) (lf 111061009776666) (lf 12416639157) (lf 12416639157)) (lf 9224362949183415074970) (lf 3244315)) (node (node (lf 84628054252200188107210772) (lf 1107978977626996778) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228341791) (lf 1126030756914511908) (lf 4228341791) (lf 4228341791)) (lf 565285) (lf 3211631)) (node (node (lf 3154452519) (lf 78067741655054) (lf 3154452519) (lf 3154452519)) (node (lf 130306960629963) (lf 1126010965704917060) (lf 130306960629963) (lf 130306960629963)) (lf 1153054011731607728) (lf 7822131139562495524888)) (node (node (lf 11879702673) (lf 1126010965704917012) (lf 11879702673) (lf 11879702673)) (lf 65426781003799) (lf 140204578660539) (lf 7600896314765679738910))) (node (node (node (lf 1207006483456327693) (lf 141298653020180) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 67623924949035) (lf 891806189405683748) (lf 67623924949035) (lf 67623924949035)) (lf 14832803997) (lf 3309867)) (node (node (lf 120409073901723) (lf 1062958374515998790) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325151) (lf 801734196724121642) (lf 17114325151) (lf 17114325151)) (lf 16846250155) (lf 3473785)) (node (node (lf 163831125213227) (lf 93468018163726) (lf 163831125213227) (lf 163831125213227)) (node (lf 131405532717199) (lf 111063962566726) (lf 131405532717199) (lf 131405532717199)) (lf 139104933028053) (lf 7822131141761518780444)) (node (node (lf 133053122248883) (lf 1107967979624366102) (lf 133053122248883) (lf 133053122248883)) (lf 8191327264458147414166) (lf 139105067245805) (lf 9371927861033094037534))) (node (node (node (lf 1187857) (lf 747686059164614682) (lf 1187857) (lf 1187857)) (node (lf 102816351084699) (lf 115454224400420) (lf 102816351084699) (lf 102816351084699)) (lf 14967038159) (lf 3440961)) (node (node (lf 1302559) (lf 801723200399654924) (lf 1302559) (lf 1302559)) (node (lf 5167980613) (lf 130853293113386) (lf 5167980613) (lf 5167980613)) (lf 1135039063399415980) (lf 3383707)) (node (node (lf 1062952877965025450) (lf 1107967979624251412) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 14027448465) (lf 129756465823826) (lf 14027448465) (lf 14027448465)) (lf 140204444672183) (lf 8043591149838238384156)) (node (node (lf 134153036538034) (lf 1098960780235669526) (lf 134153036538034) (lf 134153036538034)) (lf 14564368537) (lf 140204578889919) (lf 8043618185729653817398))) (node (node (node (lf 47830836387863) (lf 134151224066084) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107765) (lf 1062960569982205988) (lf 8389107765) (lf 8389107765)) (lf 1810649) (lf 3277139)) (node (node (lf 8191210140627843104910) (lf 1107983372787269644) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 181424653697099) (lf 9076707909254282559538) (lf 181424653697099) (lf 181424653697099)) (lf 140203773485231) (lf 8043492064049366286352)) (node (node (lf 105015105872015) (lf 945849385739436052) (lf 105015105872015) (lf 105015105872015)) (lf 133055538446547) (lf 13872528070710125068344) (lf 8855419025868775440412)) (node (node (lf 100617327796375) (lf 909811792090529818) (lf 100617327796375) (lf 100617327796375)) (lf 121510733439131) (lf 3449251) (lf 137449759055994)))) (node (node (node (node (lf 1384601) (lf 891801246435426318) (lf 1384601) (lf 1384601)) (node (lf 12416622761) (lf 801731996492808228) (lf 12416622761) (lf 12416622761)) (lf 8389369947) (lf 3391773)) (node (node (lf 14563877015) (lf 11946696754) (lf 14563877015) (lf 14563877015)) (node (lf 4228243487) (lf 93469628776486) (lf 4228243487) (lf 4228243487)) (lf 16577781959) (lf 3342703)) (node (node (lf 127005875314855) (lf 747675606019506190) (lf 127005875314855) (lf 127005875314855)) (node (lf 129757137731789) (lf 1126015363751493700) (lf 129757137731789) (lf 129757137731789)) (lf 16443662547) (lf 7527091320773662916632)) (node (node (lf 16174686381) (lf 693636808403271702) (lf 16174686381) (lf 16174686381)) (lf 135804250415315) (lf 9372081034555501002938) (lf 8855274911780210950174))) (node (node (node (lf 2080514063) (lf 129753177489428) (lf 2080514063) (lf 2080514063)) (node (lf 103916399648939) (lf 1107978974740693028) (lf 103916399648939) (lf 103916399648939)) (lf 6376087639) (lf 3195187)) (node (node (lf 119859250954395) (lf 14094180434) (lf 119859250954395) (lf 119859250954395)) (node (lf 96718788214909369626001440) (lf 11409063978) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 8389533805) (lf 3219847)) (node (node (lf 128654538801323) (lf 111060204470286) (lf 128654538801323) (lf 128654538801323)) (node (lf 8781650092566125297862) (lf 135253218738246) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1135043461982863572) (lf 9150296715071022415900)) (node (node (lf 29140480991253) (lf 91269531746326) (lf 29140480991253) (lf 29140480991253)) (lf 9076798001593970114710) (lf 139104127525053) (lf 8043618180232095678508))) (node (node (node (lf 11879456911) (lf 10805788698) (lf 11879456911) (lf 11879456911)) (node (lf 7010609527555859234970) (lf 134148203773988) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 14966972575) (lf 3547567)) (node (node (lf 34636696870927) (lf 91262015537164) (lf 34636696870927) (lf 34636696870927)) (node (lf 1468220762757857351) (lf 891810587452407858) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1957999) (lf 5756068777307456864272)) (node (node (lf 61026049810471) (lf 4563697684) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174948553) (lf 8781713144053909782610) (lf 16174948553) (lf 16174948553)) (lf 140204310421719) (lf 7600896313666168111132)) (node (node (lf 30239992635415) (lf 111060741341206) (lf 30239992635415) (lf 30239992635415)) (lf 1794139) (lf 9445881521099733975230) (lf 8043708259921224646714))) (node (node (node (lf 3691241495) (lf 891803996489564198) (lf 3691241495) (lf 3691241495)) (node (lf 12685107381) (lf 1126010965704917028) (lf 12685107381) (lf 12685107381)) (lf 1777825) (lf 3424597)) (node (node (lf 270365) (lf 134148203773964) (lf 270365) (lf 270365)) (node (lf 129206509478091) (lf 129754318340146) (lf 129206509478091) (lf 129206509478091)) (lf 131407143362735) (lf 7527055287578597376016)) (node (node (lf 8781505959783715651750) (lf 891810587452260372) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 64327135158293) (lf 1153058410180837560) (lf 8043537107742221467678)) (node (node (lf 135802505322663) (lf 1107970178647621658) (lf 135802505322663) (lf 135802505322663)) (lf 138003676356819) (lf 3178765) (lf 17247272972)))) (node (node (node (node (lf 13490135185) (lf 1062938032275816462) (lf 13490135185) (lf 13490135185)) (node (lf 16711622825) (lf 945847186716147748) (lf 16711622825) (lf 16711622825)) (lf 8389369933) (lf 3522847)) (node (node (lf 32437673631771) (lf 115459526115396) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325103) (lf 945847186716393510) (lf 12819325103) (lf 12819325103)) (lf 16040960235) (lf 3539313)) (node (node (lf 126456052383911) (lf 909805195020763150) (lf 126456052383911) (lf 126456052383911)) (node (lf 61028197556239) (lf 16509747268) (lf 61028197556239) (lf 61028197556239)) (lf 16577880243) (lf 9371927857734559154200)) (node (node (lf 1466419) (lf 801723200399769622) (lf 1466419) (lf 1466419)) (lf 122609976631495) (lf 2072701) (lf 7600977379558972555294))) (node (node (node (lf 43433863667727) (lf 747686058896179222) (lf 43433863667727) (lf 43433863667727)) (node (lf 138001394393259) (lf 909824986230177828) (lf 138001394393259) (lf 138001394393259)) (lf 8523604055) (lf 3326259)) (node (node (lf 51129237069845) (lf 1126029660020228204) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564833) (lf 1125993373518823466) (lf 1564833) (lf 1564833)) (lf 68727060930605) (lf 3342715)) (node (node (lf 26941055131685) (lf 134149948997646) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125265038) (lf 129755928952906) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1135043461982617780) (lf 8043555121041219354652)) (node (node (lf 93091568025198314593337364) (lf 9002776802378071228438) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 5973286937) (lf 9445872510601273245884) (lf 9297996778346138517550))) (node (node (node (lf 46731190542357) (lf 1125988427864424474) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224218816401005428890) (lf 945864778902454308) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 761945) (lf 3244363)) (node (node (lf 87421577519247) (lf 115454224138252) (lf 87421577519247) (lf 87421577519247)) (node (lf 117661570236615) (lf 1071954575231582258) (lf 117661570236615) (lf 117661570236615)) (lf 1648379043718479918) (lf 6420169578360718196752)) (node (node (lf 97318524510351) (lf 129749620129812) (lf 97318524510351) (lf 97318524510351)) (node (lf 185823237144659) (lf 137454792163436) (lf 185823237144659) (lf 185823237144659)) (lf 135805189939383) (lf 8855274910680699322396)) (node (node (lf 93696104730989123407855638) (lf 130851950936086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 52232909840411) (lf 1056893) (lf 9150566947541339553850))) (node (node (node (lf 118208171548823) (lf 1098969579348983846) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685058221) (lf 15838576676) (lf 12685058221) (lf 12685058221)) (lf 1990887) (lf 3318163)) (node (node (lf 1319069) (lf 1107994367903711244) (lf 1319069) (lf 1319069)) (node (lf 128657491853515) (lf 13288128580) (lf 128657491853515) (lf 128657491853515)) (lf 9372026984762097385646) (lf 8043708236831480463376)) (node (node (lf 8781505959233624260750) (lf 134148203773972) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 134704738771155) (lf 68727731871803) (lf 8043564129339985739806)) (node (node (lf 9076653869361651925142) (lf 9224119719063502241818) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 138003407855819) (lf 3490065) (lf 17247535116))))) (node (node (node (node (node (lf 581647) (lf 137449758998540) (lf 581647) (lf 581647)) (node (lf 3825639449) (lf 1098962979258925082) (lf 3825639449) (lf 3825639449)) (lf 8191345281055680184474) (lf 3490073)) (node (node (lf 117659959230615) (lf 11409825834) (lf 117659959230615) (lf 117659959230615)) (node (lf 16980091037) (lf 1071986461069115428) (lf 16980091037) (lf 16980091037)) (lf 892965) (lf 3490145)) (node (node (lf 3557138469) (lf 14093533196) (lf 3557138469) (lf 3557138469)) (node (lf 59928551661581) (lf 13556596804) (lf 59928551661581) (lf 59928551661581)) (lf 132507192107185) (lf 8043483061248158040088)) (node (node (lf 7583703057) (lf 13556596756) (lf 7583703057) (lf 7583703057)) (lf 1761367) (lf 139105067032763) (lf 7527091324072197799966))) (node (node (node (lf 42333143965709) (lf 91270269943828) (lf 42333143965709) (lf 42333143965709)) (node (lf 67624059232283) (lf 1125991174495322148) (lf 67624059232283) (lf 67624059232283)) (lf 14832853149) (lf 3195179)) (node (node (lf 1270064574955225115) (lf 137449758998596) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 17114325175) (lf 9224281855247157641254) (lf 17114325175) (lf 17114325175)) (lf 16040943819) (lf 3408249)) (node (node (lf 101166882300070) (lf 1107963581577854990) (lf 101166882300070) (lf 101166882300070)) (node (lf 131405532717255) (lf 1108016358136594500) (lf 131405532717255) (lf 131405532717255)) (lf 68727597867061) (lf 6862900449926877265948)) (node (node (lf 133602945179827) (lf 10066624534) (lf 133602945179827) (lf 133602945179827)) (lf 135804653068487) (lf 114852675792889672658288700) (lf 8855419026968287068190))) (node (node (node (lf 113261375783055) (lf 17248206870) (lf 113261375783055) (lf 113261375783055)) (node (lf 105015911211163) (lf 1125997771565187108) (lf 105015911211163) (lf 105015911211163)) (lf 14967070927) (lf 3350935)) (node (node (lf 121508719730843) (lf 163852) (lf 121508719730843) (lf 121508719730843)) (node (lf 1515681) (lf 8781596028473365381162) (lf 1515681) (lf 1515681)) (lf 132507057627309) (lf 3506557)) (node (node (lf 130304007577771) (lf 909809593067159572) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448525) (lf 9003083075740035301450) (lf 14027448525) (lf 14027448525)) (lf 136905775538391) (lf 7600842270470639566876)) (node (node (lf 1098981675520925874) (lf 909809593067536406) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 14564384921) (lf 115457138711701987074490430) (lf 8043744282121173909550))) (node (node (node (lf 1237015) (lf 115459526115364) (lf 1237015) (lf 1237015)) (node (lf 4094124061) (lf 1126008766681628708) (lf 4094124061) (lf 4094124061)) (lf 1827033) (lf 3162451)) (node (node (lf 7010483411371519295630) (lf 97861098684428) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14564270279) (lf 9002902918560800620594) (lf 14564270279) (lf 14564270279)) (lf 140203907735727) (lf 6346391609265000529936)) (node (node (lf 131403384971431) (lf 91264028819476) (lf 131403384971431) (lf 131403384971431)) (lf 119861130461395) (lf 2039929) (lf 8043699236229295472668)) (node (node (lf 135802102669479) (lf 747682203089272858) (lf 135802102669479) (lf 135802102669479)) (lf 67626072629275) (lf 2105593) (lf 9371927886321861476428)))) (node (node (node (node (lf 1253521) (lf 765700456868823054) (lf 1253521) (lf 1253521)) (node (lf 12416639145) (lf 115459056353306) (lf 12416639145) (lf 12416639145)) (lf 9224371956382669815962) (lf 3277083)) (node (node (lf 10330573028833030774806) (lf 1125993376136511530) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8523341883) (lf 1108019656671526948) (lf 8523341883) (lf 8523341883)) (lf 16577847527) (lf 3260783)) (node (node (lf 3691323431) (lf 675618011847245838) (lf 3691323431) (lf 3691323431)) (node (lf 1062970472298815690) (lf 14093533252) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 1153054011597390000) (lf 8043492068447412797464)) (node (node (lf 16174686383) (lf 14093533204) (lf 16174686383) (lf 16174686383)) (lf 65426780905495) (lf 138005018534075) (lf 7822257243650597011486))) (node (node (node (lf 1207006484530069517) (lf 10805084180) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 67623924949019) (lf 909820588183601188) (lf 67623924949019) (lf 67623924949019)) (lf 16980353229) (lf 3326251)) (node (node (lf 102265185861787) (lf 1126008769299300422) (lf 102265185861787) (lf 102265185861787)) (node (lf 516153) (lf 7748434245155675324458) (lf 516153) (lf 516153)) (lf 15772246187) (lf 3506553)) (node (node (lf 163831125229611) (lf 945833992576860174) (lf 163831125229611) (lf 163831125229611)) (node (lf 122609439662223) (lf 115462009143366) (lf 122609439662223) (lf 122609439662223)) (lf 139104933028021) (lf 7895918118056491204636)) (node (node (lf 133053390684339) (lf 1125982378402283542) (lf 133053390684339) (lf 133053390684339)) (lf 9076798002144061571222) (lf 139105067180253) (lf 8043618178033072422952))) (node (node (node (lf 82209907429036952849072140) (lf 765700457674129434) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 138001260109995) (lf 557092) (lf 138001260109995) (lf 138001260109995)) (lf 17114587351) (lf 3473729)) (node (node (lf 17044242358287) (lf 1107967979624251404) (lf 17044242358287) (lf 17044242358287)) (node (lf 5704884293) (lf 134151828045866) (lf 5704884293) (lf 5704884293)) (lf 1080994218401956012) (lf 3408255)) (node (node (lf 1062952877965025450) (lf 84664811470868) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 14027432137) (lf 130855977467986) (lf 14027432137) (lf 14027432137)) (lf 136905775440087) (lf 6863008536317934354460)) (node (node (lf 134153036562613) (lf 1107967979624628246) (lf 134153036562613) (lf 134153036562613)) (lf 16711885001) (lf 140204578824415) (lf 8043699250522946633782))) (node (node (node (lf 3691192343) (lf 137449758998564) (lf 3691192343) (lf 3691192343)) (node (lf 4094009373) (lf 1071967769371164708) (lf 4094009373) (lf 4094009373)) (lf 1810641) (lf 3293523)) (node (node (lf 8191210140627843072142) (lf 1125997771565187084) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 181425459003467) (lf 9224281861844227407922) (lf 181425459003467) (lf 181425459003467)) (lf 131407411798191) (lf 6420241635954756255760)) (node (node (lf 131404458746023) (lf 11408850964) (lf 131404458746023) (lf 131404458746023)) (lf 1744981) (lf 136905775554777) (lf 9150566931048665137180)) (node (node (lf 135801968418983) (lf 945840589646364698) (lf 135801968418983) (lf 135801968418983)) (lf 138003542139083) (lf 3482023) (lf 88520215609356)))) (node (node (node (node (lf 1646745) (lf 909815644944941070) (lf 1646745) (lf 1646745)) (node (lf 12416622745) (lf 91264028819492) (lf 12416622745) (lf 12416622745)) (lf 6241869853) (lf 3359007)) (node (node (lf 14564139161) (lf 1098976176418750514) (lf 14564139161) (lf 14564139161)) (node (lf 8523341871) (lf 97867675353126) (lf 8523341871) (lf 8523341871)) (lf 16577781927) (lf 3457393)) (node (node (lf 127005875364007) (lf 765690004797423630) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 15838576708) (lf 1695823) (lf 1695823)) (lf 16443662515) (lf 8043618169236979400728)) (node (node (lf 11879653521) (lf 84672461881366) (lf 11879653521) (lf 11879653521)) (lf 119311441748119) (lf 9372081034554964132026) (lf 9150422816960100646942))) (node (node (node (lf 25840603766799) (lf 134151224066068) (lf 25840603766799) (lf 25840603766799)) (node (lf 103916399648923) (lf 1125993373518610468) (lf 103916399648923) (lf 103916399648923)) (lf 6376087631) (lf 3227955)) (node (node (lf 119859250970779) (lf 15973228654) (lf 119859250970779) (lf 119859250970779)) (node (lf 1564861) (lf 1062942977796112426) (lf 1564861) (lf 1564861)) (lf 7584194637) (lf 3244411)) (node (node (lf 128655344107691) (lf 9076707889463073259534) (lf 128655344107691) (lf 128655344107691)) (node (lf 8191291231262545068174) (lf 137452242026566) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1135043461982863540) (lf 9297870667660967264284)) (node (node (lf 64324987412517) (lf 7748398205363540017174) (lf 64324987412517) (lf 64324987412517)) (lf 5973401685) (lf 9445872513900345131196) (lf 7600977387255553949740))) (node (node (node (lf 14026940559) (lf 1062938033081122842) (lf 14026940559) (lf 14026940559)) (node (lf 9224227824150620029098) (lf 135247849619492) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 17114587295) (lf 3211591)) (node (node (lf 52228882915343) (lf 93461307228172) (lf 52228882915343) (lf 52228882915343)) (node (lf 118211393167559) (lf 909824986230325298) (lf 118211393167559) (lf 118211393167559)) (lf 69826572574799) (lf 6346364587667236257808)) (node (node (lf 61026049810447) (lf 108856349065236) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027399313) (lf 9224435001823744327762) (lf 14027399313) (lf 14027399313)) (lf 140204310323415) (lf 7822257242551085383708)) (node (node (lf 65424633258023) (lf 9224281846451064619030) (lf 65424633258023) (lf 65424633258023)) (lf 51133398212635) (lf 9445881521099197104318) (lf 8043735281518988918842))) (node (node (node (lf 5838725143) (lf 909818394999078950) (lf 5838725143) (lf 5838725143)) (node (lf 12685107373) (lf 14093533220) (lf 12685107373) (lf 12685107373)) (lf 1712289) (lf 3539285)) (node (node (lf 270361) (lf 135247849619468) (lf 270361) (lf 270361)) (node (lf 129207314800843) (lf 130853829984306) (lf 129207314800843) (lf 129207314800843)) (lf 140203773255855) (lf 8043564121643404345360)) (node (node (lf 8781442908838841073806) (lf 1071954575231434772) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 64327135043605) (lf 2056315) (lf 6862963501421172195358)) (node (node (lf 135801968320663) (lf 1125984577425539098) (lf 135801968320663) (lf 135801968320663)) (lf 122610245066907) (lf 3293453) (lf 91270269943820)))) (node (node (node (node (lf 13490266257) (lf 1071945231530573838) (lf 13490266257) (lf 13490266257)) (node (lf 16711622809) (lf 11140382756) (lf 16711622809) (lf 16711622809)) (lf 8389369885) (lf 3178789)) (node (node (lf 50029859676187) (lf 1318980) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325087) (lf 11140628518) (lf 12819325087) (lf 12819325087)) (lf 16846266603) (lf 3211639)) (node (node (lf 126456052433063) (lf 945833992576598030) (lf 126456052433063) (lf 126456052433063)) (node (lf 114912858300615) (lf 16778215492) (lf 114912858300615) (lf 114912858300615)) (lf 16846315731) (lf 6346391615862070296604)) (node (node (lf 168228903354419) (lf 82467935780886) (lf 168228903354419) (lf 168228903354419)) (lf 122609976631447) (lf 68727732084845) (lf 8043699237328807100446))) (node (node (node (lf 113811198713999) (lf 765700457405693974) (lf 113811198713999) (lf 113811198713999)) (node (lf 138001394393243) (lf 945853783786012708) (lf 138001394393243) (lf 138001394393243)) (lf 6376054815) (lf 3391797)) (node (node (lf 33537051025421) (lf 1126030759531855982) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548473) (lf 108863060230186) (lf 1548473) (lf 1548473)) (lf 7315497005) (lf 3375485)) (node (node (lf 24741897609229) (lf 135249460641806) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092016033906830) (lf 130855440597066) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2023543) (lf 9297933718055750565916)) (node (node (lf 93091568025198314593222676) (lf 9224137731262988501014) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 8120901657) (lf 2089087) (lf 9371783754641110941742))) (node (node (node (lf 46732801155093) (lf 91270269943844) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227823600260169882) (lf 13288128548) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1056857) (lf 3260747)) (node (node (lf 105014032031887) (lf 294924) (lf 105014032031887) (lf 105014032031887)) (node (lf 126457663258823) (lf 1098976173398458418) (lf 126457663258823) (lf 126457663258823)) (lf 1648386740299874350) (lf 6862891436130552741904)) (node (node (lf 97318524477583) (lf 130849265975316) (lf 97318524477583) (lf 97318524477583)) (node (lf 185823505580115) (lf 137454926381166) (lf 185823505580115) (lf 185823505580115)) (lf 9372063017957968232630) (lf 9150422815860589019164)) (node (node (lf 93696104730989123407757334) (lf 134150485868566) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 67626341195803) (lf 1056889) (lf 9298140900131284402234))) (node (node (node (lf 118209782210711) (lf 1125991177113255974) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058205) (lf 15972810788) (lf 12685058205) (lf 12685058205)) (lf 1990891) (lf 3375457)) (node (node (lf 1319065) (lf 1126008766681628684) (lf 1319065) (lf 1319065)) (node (lf 128657491869899) (lf 1062958370958917700) (lf 128657491869899) (lf 128657491869899)) (lf 9372022478413690945710) (lf 5829873772398985314328)) (node (node (lf 3288719405) (lf 135247849619476) (lf 3288719405) (lf 3288719405)) (lf 134705007206611) (lf 69827243499579) (lf 6862999530218191224862)) (node (node (lf 9076626847213796245654) (lf 765696603612069914) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 120410684874907) (lf 3522833) (lf 108862456250380))))) (node (node (node (node (node (lf 319511) (lf 725164211931660302) (lf 319511) (lf 319511)) (node (lf 3825541145) (lf 1125984577425801242) (lf 3825541145) (lf 3825541145)) (lf 9224371956933029675162) (lf 3522841)) (node (node (lf 117659959279767) (lf 1071950180607967274) (lf 117659959279767) (lf 117659959279767)) (node (lf 4228341815) (lf 1108015258624950308) (lf 4228341815) (lf 4228341815)) (lf 958533) (lf 3514795)) (node (node (lf 1315079681447624741) (lf 15972810764) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 100344827939109294114947084) (lf 1098989367538040900) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507057660081) (lf 6862900447727854010392)) (node (node (lf 11879702701) (lf 1071967769371164692) (lf 11879702701) (lf 11879702701)) (lf 65426781003847) (lf 140204578791643) (lf 8043600158137004769310))) (node (node (node (lf 42334217707533) (lf 141298384551956) (lf 42334217707533) (lf 42334217707533)) (node (lf 67624193450011) (lf 801734195516096548) (lf 67624193450011) (lf 67624193450011)) (lf 14832804045) (lf 3244331)) (node (node (lf 1270064576834273307) (lf 909835987185123398) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819226783) (lf 9224317884044176670758) (lf 12819226783) (lf 12819226783)) (lf 16040943787) (lf 3424633)) (node (node (lf 1400875) (lf 1125977980355772430) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 1126030756914511940) (lf 113813078204559) (lf 113813078204559)) (lf 139104664576213) (lf 7526983236581629083676)) (node (node (lf 133603213631667) (lf 1062931982679572502) (lf 133603213631667) (lf 133603213631667)) (lf 135804116066455) (lf 114852675792889672121417788) (lf 9150566932148176764958))) (node (node (node (lf 927837191354318991) (lf 1125988427595989014) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 138001528610987) (lf 108856349327396) (lf 138001528610987) (lf 138001528610987)) (lf 17114587355) (lf 3375425)) (node (node (lf 120957017759898) (lf 135247849226252) (lf 120957017759898) (lf 120957017759898)) (node (lf 1450145) (lf 9224317886243199926314) (lf 1450145) (lf 1450145)) (lf 139104127393965) (lf 3539325)) (node (node (lf 130304812884139) (lf 10066509844) (lf 130304812884139) (lf 130304812884139)) (node (lf 14027448521) (lf 9076897073632771997770) (lf 14027448521) (lf 14027448521)) (lf 140204444672231) (lf 6862999529118679597084)) (node (node (lf 1098981675520925874) (lf 10066886678) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 14564368585) (lf 140204578889967) (lf 7822257255745224917044))) (node (node (node (lf 2080579607) (lf 1318948) (lf 2080579607) (lf 2080579607)) (node (lf 8389107771) (lf 945866977925742628) (lf 8389107771) (lf 8389107771)) (lf 1827025) (lf 3195219)) (node (node (lf 8191075032088930599054) (lf 11945787404) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 118761216090310) (lf 111062620389426) (lf 118761216090310) (lf 118761216090310)) (lf 132507191861423) (lf 6862900443329807499280)) (node (node (lf 105015105904783) (lf 1098969576328445972) (lf 105015105904783) (lf 105015105904783)) (lf 133055269994707) (lf 113643749955258445950812216) (lf 8043735265026314502172)) (node (node (lf 105015642841255) (lf 765696601867190298) (lf 105015642841255) (lf 105015642841255)) (lf 121510733439179) (lf 2105585) (lf 88520216551438)))) (node (node (node (node (lf 1384593) (lf 801729253887852558) (lf 1384593) (lf 1384593)) (node (lf 12416639129) (lf 129752707727386) (lf 12416639129) (lf 12416639129)) (lf 6241869909) (lf 3293467)) (node (node (lf 10330573028833030774804) (lf 97867339956274) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4228309023) (lf 1126034055449444388) (lf 4228309023) (lf 4228309023)) (lf 16040911047) (lf 3285391)) (node (node (lf 1324087980348211239) (lf 675618013994729486) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 120960239378634) (lf 1062964968028782660) (lf 120960239378634) (lf 120960239378634)) (lf 16577896691) (lf 6862963498122637312024)) (node (node (lf 11879686313) (lf 1062964968028782612) (lf 11879686313) (lf 11879686313)) (lf 103367511432038939215151126) (lf 9372081034555501134042) (lf 7896044219945569435678))) (node (node (node (lf 1207006484530167821) (lf 111061479538708) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 67623924883483) (lf 945849385739436068) (lf 67623924883483) (lf 67623924883483)) (lf 14832738461) (lf 3457325)) (node (node (lf 119857371906203) (lf 945866983227408458) (lf 119857371906203) (lf 119857371906203)) (node (lf 516145) (lf 891806189405896746) (lf 516145) (lf 516145)) (lf 9224444023324234301610) (lf 3539321)) (node (node (lf 129205167055019) (lf 9530015758) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405532684431) (lf 8707809067571555745862) (lf 131405532684431) (lf 131405532684431)) (lf 136905641074869) (lf 8043492070646436053020)) (node (node (lf 133053390700723) (lf 747680006079299606) (lf 133053390700723) (lf 133053390700723)) (lf 9076770979996205891734) (lf 139105067180221) (lf 7527055302971760164908))) (node (node (node (lf 10035389090458612408334) (lf 88521021358106) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 138001260109979) (lf 129749620391972) (lf 138001260109979) (lf 138001260109979)) (lf 14967038111) (lf 3506497)) (node (node (lf 34636696870935) (lf 801725399422943244) (lf 34636696870935) (lf 34636696870935)) (node (lf 1630279) (lf 135251339690026) (lf 1630279) (lf 1630279)) (lf 1135037413930401964) (lf 3506559)) (node (node (lf 129754989985965) (lf 91262015537172) (lf 129754989985965) (lf 129754989985965)) (node (lf 16174948557) (lf 134154512400466) (lf 16174948557) (lf 16174948557)) (lf 136905775440055) (lf 8043600157037493141532)) (node (node (lf 1499191) (lf 1125982378402545686) (lf 1499191) (lf 1499191)) (lf 14564270233) (lf 140204578824383) (lf 8043681238323460374586))) (node (node (node (lf 5838675991) (lf 801732003941990438) (lf 5838675991) (lf 5838675991)) (node (lf 8389107757) (lf 1098989367538040868) (lf 8389107757) (lf 8389107757)) (lf 1810593) (lf 3342675)) (node (node (lf 1318945) (lf 111055641018380) (lf 1318945) (lf 1318945)) (node (lf 181425459019851) (lf 115460666966066) (lf 181425459019851) (lf 181425459019851)) (lf 140203773452495) (lf 7600833256674315042832)) (node (node (lf 131403384938639) (lf 1071950177184858132) (lf 131403384938639) (lf 131403384938639)) (lf 64327135158341) (lf 9445854497302812229816) (lf 9298140883638609985564)) (node (node (lf 135801968418967) (lf 10335059994) (lf 135801968418967) (lf 135801968418967)) (lf 121510733373595) (lf 3514795) (lf 10804690956)))) (node (node (node (node (lf 1646761) (lf 945844441963970574) (lf 1646761) (lf 1646761)) (node (lf 16711622837) (lf 891803990382395428) (lf 16711622837) (lf 16711622837)) (lf 6241820749) (lf 3473695)) (node (node (lf 972878685320454294) (lf 108862456250436) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8523341855) (lf 891803990382641190) (lf 8523341855) (lf 8523341855)) (lf 15503777959) (lf 3482023)) (node (node (lf 100067236446375) (lf 78069889269774) (lf 100067236446375) (lf 100067236446375)) (node (lf 52232104534087) (lf 15972810820) (lf 52232104534087) (lf 52232104534087)) (lf 16846348531) (lf 8043699234030272217112)) (node (node (lf 16174686377) (lf 747680004066017302) (lf 16174686377) (lf 16174686377)) (lf 135804250415303) (lf 9298289549712696230074) (lf 9297996769550045495326))) (node (node (node (lf 43432789811215) (lf 135250735710228) (lf 43432789811215) (lf 43432789811215)) (node (lf 138001394393267) (lf 97861098684452) (lf 138001394393267) (lf 138001394393267)) (lf 8523604059) (lf 3277107)) (node (node (lf 15944730714125) (lf 16375881844) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564857) (lf 1098971775351947306) (lf 1564857) (lf 1564857)) (lf 7584194605) (lf 3277179)) (node (node (lf 128655344124075) (lf 9224281842053018107918) (lf 128655344124075) (lf 128655344124075)) (node (lf 8781587041621250719886) (lf 115462277578826) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1117027414004367540) (lf 9371657643955939688476)) (node (node (lf 64324987412501) (lf 93468555034646) (lf 64324987412501) (lf 64324987412501)) (lf 5973401625) (lf 9445872513900345000124) (lf 9371864818334892130348))) (node (node (node (lf 936845490254913678) (lf 1071945232335880218) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 9224227824150620029082) (lf 137447141310500) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 778329) (lf 3162443)) (node (node (lf 52231030431771) (lf 4563697676) (lf 52231030431771) (lf 52231030431771)) (node (lf 127007486189767) (lf 11945934898) (lf 127007486189767) (lf 127007486189767)) (lf 69826572574767) (lf 7526956208386795044880)) (node (node (lf 91277957943850287122137102) (lf 115454224138260) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16174948497) (lf 134156257230956) (lf 16174948497) (lf 16174948497)) (lf 140204310323383) (lf 7896044218846057807900)) (node (node (lf 65424633258007) (lf 115458787917846) (lf 65424633258007) (lf 65424633258007)) (lf 67626206978075) (lf 9445881518900173848766) (lf 8043744288718243676218))) (node (node (node (lf 47832447049751) (lf 945847192018108454) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107357) (lf 1098993765584617508) (lf 12685107357) (lf 12685107357)) (lf 9445732885817342951584) (lf 3424599)) (node (node (lf 270353) (lf 137447141310476) (lf 270353) (lf 270353)) (node (lf 119860593524939) (lf 9224443991430813040690) (lf 119860593524939) (lf 119860593524939)) (lf 9372026984762366017710) (lf 8043618164838932889616)) (node (node (lf 8781505959783715651726) (lf 1107983372787269652) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 102762974726248130400632852) (lf 69827377979483) (lf 7527046288075924013086)) (node (node (lf 7010591510958326464662) (lf 7453232287984164061210) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 138003676356811) (lf 3440913) (lf 93469293232140)))) (node (node (node (node (lf 13490266265) (lf 1098966829294845966) (lf 13490266265) (lf 13490266265)) (node (lf 9150418326558640242840) (lf 1062940778772611108) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 14832853205) (lf 3211559)) (node (node (lf 50031738724379) (lf 2105412) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325179) (lf 1098969576328691750) (lf 17114325179) (lf 17114325179)) (lf 15906726091) (lf 3252619)) (node (node (lf 1333096279248805926) (lf 9529753614) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 114912858300559) (lf 1071986461069115460) (lf 114912858300559) (lf 114912858300559)) (lf 16846315699) (lf 6420178592157042720796)) (node (node (lf 168229171789875) (lf 891795194289356822) (lf 168229171789875) (lf 168229171789875)) (lf 135804116164807) (lf 68727732084797) (lf 8043708244528061857822))) (node (node (node (lf 113811198828687) (lf 88520752922646) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015911276715) (lf 11945787428) (lf 105015911276715) (lf 105015911276715)) (lf 8523604047) (lf 3424565)) (node (node (lf 51129237069837) (lf 78067741605900) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548465) (lf 7748542331546732412970) (lf 1548465) (lf 1548465)) (lf 68726792233005) (lf 3391869)) (node (node (lf 59926403964965) (lf 137448483930126) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465169) (lf 134153975529546) (lf 5436465169) (lf 5436465169)) (lf 1684412239320891446) (lf 9371720694350722990108)) (node (node (lf 134702591025331) (lf 97866601611286) (lf 134702591025331) (lf 134702591025331)) (lf 14564384981) (lf 69827243729007) (lf 7600977388355065577518))) (node (node (node (lf 46732801187861) (lf 97867339808804) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548349) (lf 1062958370958917668) (lf 1548349) (lf 1548349)) (lf 729121) (lf 3293515)) (node (node (lf 122606218076303) (lf 129749620129804) (lf 122606218076303) (lf 122606218076303)) (node (lf 126458200129735) (lf 1107983372787417138) (lf 126458200129735) (lf 126458200129735)) (lf 140203907735783) (lf 7600761199080276983824)) (node (node (lf 131403519221927) (lf 134148203511828) (lf 131403519221927) (lf 131403519221927)) (node (lf 185823505596499) (lf 137455329034356) (lf 185823505596499) (lf 185823505596499)) (lf 9150697582724241866934) (lf 9297996768450533867548)) (node (node (lf 101717107957927) (lf 135249997512726) (lf 101717107957927) (lf 101717107957927)) (lf 67626072694859) (lf 1056881) (lf 9371927876426256826426))) (node (node (node (lf 100066162573463) (lf 93469293445162) (lf 100066162573463) (lf 100066162573463)) (node (lf 16980091061) (lf 16375513124) (lf 16980091061) (lf 16980091061)) (lf 16242262246) (lf 3408225)) (node (node (lf 1319057) (lf 13556596748) (lf 1319057) (lf 1319057)) (node (lf 1679437) (lf 1098987168514752580) (lf 1679437) (lf 1679437)) (lf 111225898279995991998988336) (lf 6346382606463792283672)) (node (node (lf 3288719377) (lf 137447141310484) (lf 3288719377) (lf 3288719377)) (lf 120960776315090) (lf 1702428837122097210) (lf 7822230222052832739358)) (node (node (lf 9076653869361651826838) (lf 801725400631099418) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 138003407855771) (lf 3178773) (lf 111061479538700))))))
set_option maxRecDepth 524288 in
private def p21275 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x291a622c2210159310e2428483149931060058a5c974b147c2518ba4987f047408c80dd187b08340fd4431847a10c261dc48309022c62218c24905910a16218828517e530e625184910d612ffe0e7811c97f70bbc1c2831505c12fd61f082dd05be0c541c28bef85de2eac3404bed87c22eb43404bb7805a17d4315489f82de0462434c373036e2f7a360c3e10d0208a43348b7b0c4e073c096815102391aa618a82dc8d4f07ac5ee469784521a12347c5ef0d9d1a1e28f824f03591a0e1f0822905de068431d86608d030f841af467f8d2a118233dc5db10d1030e07980c28c8b0ee45ff45c38bb62fba2e0c213176d15ae2ee856a8ad317742b445a38bb217022b3c5d90b8503de2ee856681eb176c2d1405181ee0142047c0f5011d022e07a808a811b03d404645a58bb616922d4c5db0b5116862ed85a08b4f176c2d344ff8bbe13fa30cc6870c3118ee322863a8c231914308460f8cf6183a300c67b0c0117d633d85f48c5f1a5c31746778d5219da339c6a90ce5198e36086628c1b1a3c30644618d06118233ec68108c1193e33f84608c9b19f423042b38c9e0aca325c64d0565013e07b804e81b303c406c45e18bc22fea2f1c5e317e9188607e8bec809b03dc02645e78bbe227a2f2c34d0d4d071610981c480af03fc02b40c781f6031a076c0f901d903a607c80e88a17179c28545098bce142204bc0fd012d16ee2f185ba8ae717942b945d78bc2175a2b8c5e50ae115be2f2856e81cf03e407340eb81f203aa2eac5e10ba9174e2f085d28ba317842e845b98bc616e22dbc5e30b6d16d62f185b4823f047c159864b0d521882342c1a10c6e04aa328c2b308c21a143284c37890a2cea323c6470565194e15986530ca120ae0d0812d0c6f20ac31b4c3581b6010a619c48f065e0b82618c387067b0f7c19bc2ef17560d7a0bdc33d08ce0cda0bac175057205ea617c51308fd30b6255851d08fd2e9e177865f8b022e9c32f4c2b801e0102614c045001e0462613c01300fd30960b186b29847058c08e4c2182c611fc0d3811c983f0f4c60ec22116f5306e1f1835c98330f8c1af4c1787fa0bf235bc68f0d6d305612581ae98270c540244c118b7e1602607c3e505dd30363458666981707ac0434c098b022e4c1af4c0781b6021a602c0db016918b631685810c8a1aea5c0c22b1701300e2df84dc8d67036c024468b8d661a2a5c7cb8f02551bce37986f900761ba237acc010dd600ec37a4c01806e00e43bd4bff81e6016c103808e8a4f149c23f4bfd85022fca064c47308d609f4064469189b60bac5b6869097f7111c2eb4bf983d206bc14e807e97ef0d3421084768a03177c2804bf58a6210a42db4bf381f603225f8c51b06d52fbe13885a692e7118c233831089fb126c27e45f988c217e406c41b9836a06e44b94bed878a025a5f5c163026d17ee34385fa809b06141a1804c8fbf0e84040473f8a1e11fa39bc73f0ee21d8405087368e7f1cfc3cc809d0fbd2e5624b81788f57127c189461b8a262d9a2f8c5f10c35140e5ca85028e7f027c04d87aa8de308bc09546e38e7e1b8c01486f08e7f0094013873e97d30c4c17b4be78a460732301c6a90c052f9632582b297c703d404780510d97180c35485f68c831b2c32046058d0e18122fcc6150cf917b62f685f88c2b1b2c30a4be18a8218cc34ec6b30d392f7e1ad8b7903392f6e1ef8bda8bfb17c42fe46958bda1a5244fc1850686140a434c271083a15ac2d486a50d7f1b0435f460790d2122c44f44fb8be2181a27cc4fb08f213e25eec51f049e06ba5edc22b16f52f6612780ac97af123c170473d81b602ba39cc3df06b909be137826704c61cf2137c73904de1d7a5eac0fb04ee0a6416445618ac210125e9c51108fd1fee3fc87fb05911a9e213830e8a1b179c28646498c920aca2b0c36506ce1474204455d8aba11ec2b0468984560682342c5f10d1117ae2f586a68ce31b0433845ef8bde1a1423046c98d961b225e8ca7907c229ca31ec6c10c792f3e1ae8bcd81521a7e334860b8d3e182a5e5c22d15552f2624e84ce978f090c0f38bc58a3e06ba3f9c49d09991fc63f987f105912f0e0c78bc184f6052231fc6a90c7d2efe28b847e977b12ac23f41c584f607125ddc49d1773125c23f4bb784f6063c1644bb5893a11fa413c825104e0b225d9c44908092ec65478481151120ae3478628905320a441582c8975f0bac5b7812a81cb03e414e80e4975b0bb45d5c65b0cd12ea63078ba78cf61ae25d2c48f08fd2e8e256847e9743129c23f4b9f895a0bf25cec48d08fd2e6e2558b9a8c871b2c3214b9b849a04da5ccc4a308fd184e2478a7c8b8b17642e240c38bb6107415980c30c921b043094b978bbe14045cac2b30d2a1a5c3264b938cd21ad634f86b49723146c23f4b8f96de0bb25c6c1cf010d17a62f4862c97170bbc5c4cb6f02592e1e1d080868cb71a7c32d4b8583aa0682358c51f08fd182630485ff8d6217fa5c1c0b7014d2e061c38b7a96ff067c5bc835c8cdb19ec336466b8d1e19aa5bec15302512dee1af81a116f319b433d863896ef02dc031461d8d6218725bac1b5033d17ce35885f296e71a3c31b4b7196da0bba5b7c62b16db19ec32f4b6b87420b82017c0b7005d195635986548c4f1a7c3134b6988fa2d9e1d0836a8c3f1acc30f4b6582a604b25b1c2d505cd) (ReplayFast.packedGroup 6 0x14243ec8d6502c612cc455800b10f1186603482030c3203622bcc0f901f615f42bc87bc8aef03e407d85770f771eec3cb4d9b8a3606ba625c1531895366610581fe8cbf08b41f28c0f0b7e197a6cbcd3d04b9365615484f102f212542eb4d93830e053a4afcd9312be0dc45294d9386de0dcc4a94d91846a06b2052c60b0149363e0b1811880fb01f422780e89b1b12b417c4d8b842e14bc2b94bd797ae34246344d8983ea34626c3c2df068e0b826c2c283030e05225e6cc1907c62f326c1c2fb068a0bf26c0c49d0a2216ac2cb44e189c20d242854d7f88aa174a6bec16702b6096a6bdc1ad041606ba66ec3450a3a2fdc28e8c4f19ba0da26bcc37106b92e4e1ae8b930afd35de28884ab0b56165c2c88bbd055213c42f04d7587163282656c2c501f20aec07e807f195a02026b9c125004135c61c58b7a9adf0e140404895912a121c4474d6d81f203f40fa807e9ad70b141638d69824a11cc07f847501fa0b9c0104d6781fe03e40214d6581fe03e46b1c32700852186245886090c7122c4314d618366067a6afc48b10e11f7e07c80fd0fbd219624588649abb03fc07c80409aaf355c4274d5b8c062f926acc2710b49355e24588489aab11cc2348495092e0ec26a9c515035516262c485d49aa3068c0e14d4f841e046a01ec34b00790256091809500413536109820b023532ce20f84431965352e12d823503f5352606d8c051a8f02b46a2c42517e5350e0d58273035d1b2e0c283430a010ece10483bd011a1b2c02743af876611941d74d41806a0a4c06c44178682105c33e4cfd841203da072c52119fa06bc072829d01d60e746a04cfd8a420a8c67e80eb1a8311241b54d3f88fa11e408e811b035606bc14d81890426070412d4d3d878e0efc16f4d3b854a11342ac85d68bc709fc2f14d39864e0be226dcd1b09b6142a69bc18d09ce346c670489f8922227a69ac495177d34ce0f8811c9a63108c2dc403d831600f402b4d2f888e162c2e94d2d895a0aa414f813699e312b41508cf099030aa464045998b26166428885ba9a571144694c2a50ba5349e25682f9173e0b741708d0988863422692c44f18f131361ef8c4c9a4732342d24d21895a33e4099829b0312096a217c42f17e5347e2158bf29a3b0efc1d84d1b86a6142a68cc49102de047268bc3df06bd32062288c809a2b086403f4d138246045a688c497023934060b184a7092234045f54d0f870e1652686c13704ea04ca685c36718fa0daa684c3c10b8108ee0a3823b0269341e210830e9a0b12b4681c497026e340608c81330532083467b4cff826e33dc0994cfd854601f422780ec99f70a8c229817b067203b424b834700fa0b7a67cc4ad026933de0c7827504b533d61f2858099e7046408b847919e30a6409b4825909602dc4124ca581f203f46524cef81f203ec12580ac99db03fc07c8ceb82c60102660c493198133a612a80ac90bf122c42f4ce78a420d9a672c4cb099a09fc21685b699c7139c1a4850b066605ec0cc84530081139e1a484e7031a142a670c49705b9337e23c84cf09960d3c2854cdd877e336e225825c99b3073c0424cd78916256266ac51f0359334e14e8449015603a2668c51f0355333e1e18570999b0efc1b083ac98e309ec13a82bd056a06b40fd445f88b6117422f8579051a31c2665c3a30a320d9a10dc21b0ae5332622682a50ab2174a663c4ad026e04cc13a8cc58322053a661cbd30b7533061d382e08a5314a413f847f094616e2635c3fb05f5314628b8b9c97ef108421383688c0f181c6354bd58c0e3142218c607086117063038bf688ef181c2e042c98c0e2f5212ec60708ed096e30382c88397096c15a825c8393072c15e81c8997f05140994cbd8c0e04cc08c811d028a083416447bd99561ea23ddc09d0ebd1ee63dd87bd0aee1ee265dc2f308fd32e619382fc996f073c1c28868996b145c5de47798e3a1de404f877499670d842024cb18956094409a44bf8d6a189c09584bf0afd32be117812c8f7f0c6c3df4c8989563222656c3a703f132ae3ee809b0edd32a6115882a994f0f941178b8a994b07ac03f4ca38bd619f2650c5bf1811327e1fe82fa993b1e3c3c180710e0d326e5c482ea8c2f17b430b4c99893611fa64bc521035d18b6316812c992b1adc3144c938022010a648c4a108fd323e5f980ae991b1afc3274c8b96e218aa644c251026d321e1258136975b0f7c5d64c85893a2f4a641c49b09ed320627a85d698ff08442b84c7d883e102263dc03f18f105d60ba81770312046a63cc2a701d531de28e83ff06d12ffe0a88bfe98eb001c4e34c7386320baa625c229189521164228843059112d618d8155096931c62d286bf0c9131be1ff8c4e98db075c0d04c6b84f6061c1644c69891e0b72633c5110a62165a632c1d5021d318e0ea819c98c30ea40404637833a18dc0944c5f80fe0f141d446938bd615aa26dc34905b912f6241892e896f08a441544b5896e12d425e84db025217a43494c5d82a204b262dc5970b220a942f04c59842215ba62bc12b040318dc0cf41fd84020adc0fe4c5584522e12629c51d173131461f483f308ed313e28e836a975b2eb41af4c4d85de2fbe5d5835c8b2b0f845f744b785d61a4433084b70bd204a22c9c59508fa164a169c31905a5312e0ea882a8c3318641594c49862a032c0244c478906)) (q (ReplayFast.packedGroup 6 0x1e942ef8343067e0a1c3c3814b0f4e11645f1805100b217dc3c085eb17ce15aa22cc0f901f60b041638023029e1de219fc20703060acc2ac85fb0ad1077607f80f90dd603bc23a82c70a12138c21e879f008e1dec19f8c0105121f9c0ee42ad8776081c07f80f901361bac0c1826501de11d416385d9051a156432982b3016e1b442fd805108b20d0c2b387a509a61422088c0f901ee026c07f86eb0776023407780fb058211bc2a18111055a080c10482050f0e1e9c3c082d50f4a0d0c0a58737056214f42a887a30876168c36785ef0bda12ce29685ba856311cc1628570829711cc162854b0ae1044607b809b01f2023407d814b05120a1c146877b0f0e1cdc088843d0f4a0ac43d4852509d612cc23482c50576174c0fc851f0b2d12ce2e384b31175149623482c705761492158c469058211bc15d85b90b76160c15885d70aae2f4a292c5d70baa05cc28b84e58956165a21ec475058e1394284414b81ee026c07f80f90dd6052c0e2c1850879052e07b809b0a8603e4132808d08e603bc32986c7038a1e040a587a70436148c29685ed097716943d4414b81ee026c07c80ef0a86099416a87a50c8e190c32986c70d5e0b04237814b0b7608c6291856a838b03bc07b809b0a8609945f2860307760164047414b81ee099404d808d01f203ec16082c70bda1ea42e185a50a4a12ec29187810ef207140cd814b024e08c22b4c0b700a1150e07c85df087b0b543d240f7877603fc07c80ef01f60b04237872f0dc20a2c07b876f0b7610f4296852b0e961d9c130820500ba0ee43f482d50ed606142a145598306150e6ad808e887b11bc16080fb01ee1dbc2dd80f90e5e0a2c1dd8475058e1db4286876b087a098c0a7873a887b03ec07f86e1030a0ef410485dd0a460e3e0778226856313c45e942278ca61abc2b540f781f203ec397828b0776099c07b876d0b3608241de82270b26176c07d80ff0dc211a40778475058e0aec286876b030a0d0c32986af0ad22e5c29e84d30bad089e04688b883b7146c0d7855917e103de2cd808d01ee047e2c988b881ef166c2398469058a0aec07b85d70ba615bc25185110b2d03de13385db0b3603e407d872f051603fc37083bb011a03bc23a82c701fa14f42a1854b0a921d3c04180690406211c2e385970a1212ac3b5883d030a08a4323864103b5023623480f901f60aec07e8575023e174c2ea848d01ee150c2a5854901060234113822f07760e3c04d87690e9e01dc158438f81f203f404187870f4601c4158cba11079089e07c80fd08de0b042ba85b901fe03bc07d8475058e1e4437b87dd0eb21c543eb87cb0bb6107413883b7087a080c147850d0fb206141a18650811b15d423482bb0ba614f42ea846f058216e407c80ef01fa0f5c1f183dd044e13fc34785db011a02742ce8c9d0f1e0edc33e8677071d023607c80fb0e4a1d343ab806904060edc1c7867909f60232113c0f901f60ac207bc11f08de0b042ba85b901f203ec11380f70563028404f857b0e6903de2ba84690576174c29e85d501fe03ec38382b101ee167404e86dd06860cfc3ad84e30ea503de27f83bd041211bc16085750b721a3c2ed83dd07ae03fc07780fb08ea0b1c2f786ad0a1a03dc2cf86510bfa027436e81850eb517f607f80f90dce06143c942b188de0b042ba85b90d1e13fc23482bb0baa134c2e9853d0bfa0ac2383c0f901f61e5404e875c8d1f03e407d87ba8bfb03fc07d859d013a0a4c36e8741068613943ad459d81fe03e43738343067e1e4c271878a89ff03e407d80fd0e02027438342b1855e0ab415883dd07ae03e407780fb08ea0b1c1de85ef0d5a1a6428680f70b3a13fc3c9809d0eb5089e2ba84690576047c2ea84d30ba614f423782c10b7203fc07c80ef08ea0b1c07e850d0e1a089c3c886f70fba1c543ed87d90bb609c410483bd030a0d0c34785fd09f6194c06980cf0d37013405b808a844f03fc07c80ef044a089c1dd809b0f4e1ea4375869b0f491c3607f80ef01f603f43ac876f0eda1b84382876b044a089c34dc5db04120ef40c283430ca61a3e357869b01ee167427f46198eda026c3d345ed813610743d443bb81f203ec07e870d01361c121dac5dd04120ef46518568823f11bc16085750b7203fc07c80fb08ea0b1c39b85790aee1bdc08f83b5030a11821dac0fb0eb211bc16085750b721f7420e827101f21e4422082970bb203bc23a82c7076a194c36885c50a7a0eec230c50d0fb10eee07780fd0e2a03fc37b8473058a0d0c32883bd0ae21f6a1dac0f90f22110414b80fd0e2a03fc37b85d908e60b140778203041208143e587db0f920b543ec83430ae2362c29e85510faa17143eb83b50d1d0b5623a82c70a19047e23782c10aea16e407c80fb0e6e15e42bb87590fba1074138879108820a5c07e871501fe1bdc2ec846901de11d416384d30a121f6426b8185068613543dc87d30c32047c199833900620b5423085ed009d0b561db83bb0fae0b543e7461981fa1c5407f86f701f21e4407782c7057605cc0bb80310c321f2c08887ad040e077602785ed0c95047e23782c10aea16e42bc857708ea0b1c26985090fb203fc37b81850b7e03e43c880fb0eb21f74138829701fa1c542ec80ef057621e40bc8109023e1eb408887cb00d2080c323864103b9047e0c28207023d21e62698475058e) (q (ReplayFast.packedGroup 6 0x14bc0c187210e6e081422f404d817a03ec0288077014203fc07c809f0db20b543988343030a177c07e86fd01de0b0423785b90a22013429685310e661cac23f8bbd04120ef420785830bde1cdc14682b304462212026c46f058216e405e80fb00a201dc05080ff01f2027c36c82d50e6206142ef80fd0dfa02340778475058e0aec3908261040a02fc39b8599051a12a425582b30ca617ec368856709ae1c7c0bb8031009a0c440a68727004e1de205fc46f058216e4288858308fd02f60288077014203ec07c809f08d20aec219843707b60f6421a872d0e6e1ca406180fb00a201dc04f80a101f210d439484370e6e0b0423784ef017a099c13087350e4214a42dd40bd80ee0144050809f01f203ec21b8737086a1ca427a871f0512134c07e86fd08661cb40c18733041203fc36c82d50e620d0c0c280ef172d01de07f80f908ea0b1c03b86e701a20b5402884ff017a1c1c1de80ef01f203ec03b8725082a033c05f8737086e17bc34c86ad041203fc37387930ad612042f340bf80a213fc05e870701f203ec03b8725082a11a407782bb017e034c2eb853d0769034e23a82c70a1a03e403b84d3019e014427f80bd0e0e0ef407d8725082a03bc05f85ef0d321e4c2fe8500817f014407c807708d20aec21983db07b210d43c7878b01a613a427780d5017e174c2a9847e817f171c05f40d5864a22c205fc47308d20b0423783a90a3a165c05f836881a711a415d80c38bae17542aa8553018612a423f40c388d211d4199839f115d02f606780f900ee014407d80d3018602f421984370f1e060c39b40cf81f201dc23a82c70bbe033a061c0f900ee03ec392805109fe11cc16283b9076e1e343c781830e6e0b542fe80d50ae215cc6c585510a561df43c1868f04d6016410282910185035607c80ff0dce03ec392847508de0094189878881a703e407f86e708ea0b1c068c343019d02f602880f901f601dc392841501de17bc32786c50ce202f2067c50d0f2502f602880f901f601dc392841509fe023423982c5017a148c2b940bd81f203ec39282c108de35643cb85bb0a561e3402d8379090620ca03bc05109fe03fc07c80ef01f60b04237809d08721b7403b87370bb20b543ad8343017a16e42dd85990a4612a406787070a5614b43aa8747081e0ee402e864f105e19c41f08376819f03ec028809d05aa1d6c21c80f900ee1cdc2ec80ff0dba0d0c23782c1017a16ec29185b90b3212a427f8209077a03bc458856b07aa328a05ec077011a047a05dc2c108de128c2cc407781f6014404e8475058e01dc286875a80ef03ec028809d09fe023423982c501f203f405d8077017a1c1c0a581830e9a020c03488470b8e15c205ec0ff01f6027436e8741006a0d0c2ef843909fe03bc1de80bd0c9a18540338d40817b03ec07f80f9058211bc209875f0b72160c06784ef008e206203bc051013a03ec05d874101fe1b7421c84ff08d20b0423782bb0bae1754068853d0e0e0ef406984130ebe16ec2c18523019e33f42aa85570d461d5c3a6861500ee350205dc0bb00a210e404e84ff08d203ec160846f058e0aec05e85d70baa14f40688707077a034c209875f0b76160c29180cf19fa15546ca85570d461d5c018874d0c2a01dc06c40d380a213fc07f80fb013a1b741a1843901de0ed2068c2bb01f6027427f82c501f20b0416380fd0296060c3a6808300d2211205ec0ff01f6027436e83430bbe10e427f80ef09a613ac27884f50ea600dc06780bd0e0e052c0c1874d0eae01a41db85f8817b0ef405e40cf81f60b042378413081e1d7c3aa80bf8a4e16ea05ec0ff01f61b741a181850bbe03bc2f786990a0102ee07f80fb00a2027436e84ff01f20abc14b80d3019e0a4c14787370e821d3421e814b0eb61c1c1a183b280a3014423a82c708c203f4028871501ee1f6c1de8209038a03ec3ac80ff0dee03e43c880ef030a0d0c05d808b017202f45f140bb81fa1c5407f86f701f21e4406980cf0765022e0688343030a194415980bb017e17ec302804d019a022a068c18501ae035406882b30bf6181434d40f7838a014407e871501f603fc37b80f90f220234239828701ee081c10182050f5a1f2c3e482d502961f6439b83430882086c07e871501f61d6407c879101de148c297852d0faa32ac20c83b91a45071602880f90f22023407d82c108ea11bc16385df0bb2176c3f587d90e6e32ac2c1850909be330a07bc051055a0a1c07b80fd0e2a03ec3ac80f90f22023423982c501de0acc32486050d7e07743d686450faa07142b941dd80a20ab414380f701fe1bdc04682d503ba0d0c3ec42ad81f21e4407d8297051e1cdc0a587ca850f03ec028875901f21e44160846f04d209c43e484b31955077607e871501f61d6407c879108e603bc15986490c0a1afc10d81c50faa10641dc805b0ca2034404541c58a4614ac655841d0b4903de07f86f7030a0b543ec4051811a03fc07c80ef01f60eec07b809b04ca1bac028845708ba116c1dc83b7077a1e843d187a70222060c39b81dd050e0714329428788e603e410382050ee61e04297821a83bb11cc16280f90da21b1c2d1853d0ade148c29584ba830711cc16285490ae1044607c80fb050e0a343c3814b0e6d014607c80f7013603fc37582650776023416280ef01f60b0408887730306081c156873703ba) (ReplayFast.packedGroup 6 0xb1c1dd809b04ca0824375806b0e6e0a3404f80f7014203542bc85ed1ab21af4363850b0d92194c269817f0ace1dec21f84e70f3d0286028805b01de0134258805901a2023c13283bb041203fc07c809b0dd603ec0698d8100d61cdc146809f01ee177426084c30f3a1de40128181100a192c117862f0285027e2ee81850686140a047c05900b603442ee804d01a63604291805101fe03e407780fb01fa1d6437087050e5e0ef4104806b0e6e1104047826304ce098439d876f0e96131c29887650ece1a4c20b408f813e03e407d805b0e5e014402680d31b0201ac39b84410eb20a2c02c80d101fa1c1410483bd01fe1b842ee8523096203bc0508181030a023c39d80f701aa131407a87650d7e0d0420d864e814317741c7409f81f203ec028804d01a6360402d806b0e6e1d64397828b00b2034407e870504120ef42ee852301de08942bc8227011f03ec07f86e10eb201440268181030a1cec26180f680d711a415d808e80b701340698d8100a211a407c80fb0576016c035857d0e6e023e2ea85d30107143c046406b809a034c6c088b880b7016402680d30a46014425880ff01f613fc38383bd0412016c36e806b01061d442b586a50d561afc34a85e70eb6130434784130b41020e07c80fb0e4a10e407f86dd09fe08241de85dd01de0d04208808280d703e407d805b0e4a10e407f86dd00a213fc02c870704120ef42ee80d30a4603bc1eb806b0ea20d04041c5ef0d5a15aa035c05107ae03e407d805b0e4a10e407f86dd09fe016438383bd0bba034c291804d096203bc03586a50d5a1afc2f783430eb61304262868f04de16a2035c05109fe01643838209077a08c4069405b80a213fc02c870704120ef42ee804d096203fc07c80ef013a1054373805b0d1e01ac1f283dd01061e242608793068619fc2f34083868200943278663060d01ae07c80ff0dce01340698d810a46014425880fb0ad61aac34a85e70f26130426187890ef2009c402405b80a213fc02c870704120ef402680d30a4612c433d4059809a034c6c0852300a212c407c80fb00d6020c27f809f013a105406b873700b61a3c2bb82710b421b0c31f805903061e3202cc52301f214bc3be8059040a06f424588a480b703e4028804d1b02020c04f809d082a13fc291852b0a5a1e343be83b900b60814047409f80a2020c27f804d1b02148c25880f901f6035c39b809f0a5614b43aa8747081e0ee4102805d011f20e41f183770cea13ec047409f81f203ec3928297087211cc162868f0aee104c08885a0810701346c0852300a212c423982c501f203ec04f80a101ae1cdc2be8437051a020c39a826701ea044635e86c90b4614f42b8408381f203f407d86fd0a5614b4395872100ba20e2035c473058a15c4028806b010603dc2ef83bb009a034c6c0852301fe03e407780fb0296026c13286eb0222061406b8737037615e4116852b0a5a1e843c0805b040a047a0ddc0f901f601440268d810136035c39b811104ca14f41dd8523096203bc0dd80d50bda16a435e86c70d92194c2d1820308761e1c2a887a2837703e429587a10307016c41c414b81a60144035808301ee177c0268d8101fe03ec3708185117203e407d8051009a360406b87370e5e0a2c1dd852301de08942bc822d0a5614b43b3874b040a017408fc6490c7a06ea041c04d0106034a07bc0f901f61dac04d87a4810703dc158406b81f203ec028804d01a6360406b87370562143c03580f7011a11fc3ec849f0942020a07bc475058e143c046850a810722e445a88b1110a135c26a8ca680d703f438a80f90f2215342a787d7010601ac42140d788d20aec2ea85d30a8e126c39f40d180a203443ed40d580a203e407d87bc81a722dc243889c81a303e407d8618819f03e407e80808187125423f40bf82a204da05ec0ff01f21e7c37d80350f8502ee2448848816314641cf836a811b126c5ce40778b7e1502026c04d00a303e407d80b110a5013623982c501fe03e407780fb058211bc07e808d00a201dc050809f0dfa1b6416a87310bbe0d0c05e804d09a602fc39b80bb051a16e42b387350d9a1b2420982670d7e19342d283bd0a4615cc39940bf809a134c05e80fb00a201dc05080ff01f2027c36c82d50e620d0c2ef80ef058211bc05f80c30d961a642f78413081e1cd439585b90b76160c29340c381f603fc07c86d9091e124427884ef0e3e011c3948039102601c6005880a809b03e407d805100ee028404f80fd0dfa11a415d804d0186175c2aa855701061cb439180711085030e0268479011a0b0423785991171013605e80fb00a201dc05080ff01f2027c36c82d50e620d0c0c285df01fa1bf40468473058a0b0423a846f009a16ec39a841304ce030c39b8593051a22ec45e84b909aa1c9c39480cf076e0ef439687330ade151465d830c819f03e407e80fb0dfa11cc077864d0ca21b2410182090b461c8c399853d18b1030e07d805100ee028407c809f08de0b042dd873504ce104c05e80ff0db20b5439883430bbe023423480ef08ea0aec2eb85d5017e145c2cb864f09521afc2d384b906221c9a05fc0fb01f203f437e83b7077a1cb40c18732809b02f407d805100ee028407f80f9013e1b6416a8731068606142ef80fd0dfa02340778523009a1cd420982670b4a1b142f783b9076e0ef4395872d0e66)))) (q (q (ReplayFast.packedGroup 6 0x167c2558648896733b425946499162000425989328b3f0264032819b0bce00042cf45e7892e058c6118d8f0bce083425081fb056a0a3c1518131198a33aa2cfc9350b3e24da323cb410b3e2d0a322c63f092e026403280011266190e1d28d8f03e603a40078cea84eb09d412946418b56163a275c63f0c8217ec000835900ca026427584970906121c49c893d1276127c1c581d7040e2f4c49f44eb892e105419382d30952127c67083c109d60eb4231844317d1190631f85fb0002019404c8641092a120c24389390aaa24ea320c495064e0e940f98ce101d218660088d6283cb12540b18ced03ca186231fc0070a91162e2c582068c7b0f84116843d0c2214ba317c4a117d518666c7816303e633fa101c32704050b4e19382e085970c6416982cb05d518562d58bc88c0b122c4d246038006244227dc4a909f517f62d584ca89f7144427d45fb891629722fcc3191a1d17de0f18d128be3073c08b457b8a2215ea21cc4a908710f7625483dc8bdf28442508a1e83e707cc0b5811c8bdb0e1c650445f96e61adc0cf845f0afd030e28780c28bcf058c68685e68a572dcc29545eb83ae35c22f3cbeb18460a6412b45df8b5613220ecc38b03b1177624589ee8bb7122c51f45d38942051c11c81348b8b0f8417745c3889a1742292c49f0a4907660ec84348b6311ec2d58d810b22337c2d4c2b90bc1169e2df862c8b4b08b42df83e5170a168e1d9858089f716ac27d45a18556175a27dc5390a6a08ec27d459f83ae0e2c103453b8b6214ea2cec487151916660aa8cae8b1701cc1ea45838d3e2e0a25dc5ab097636022bec2e505b515ee2d585388aef08b42bb457989522f4a2bbc3e3194110d61ef8077086a0d7a2b9c22d183615be5bc8b848ad3120c59d4565890627622acc497141e2cec22b8ac88aaf10140264555893e1cfa2a9c48b0a9d15462438acc8a9f121c53f454b89421cfa2a4c48b143915162438b3e8a870334054452f8c7614aa296c48b14e909a61f08bef04d114ae0d08073015114a60aa812c8a4b0c74191825d06160fbc17d4523860604f45c7450d89b21602284c59b099d140e2f4843c840b0aec23782c104ae0812280c48713b913fe1f08aa489f70f241bf44f5827e1a5a101c2dd04060b82278c4a905f913ae2368467069a101c17b42b187160ac4636416582ca129c0de44e78b8a03642f886d089c712a45df42039aca0c9c1018d3889c3144454644d7895604da26ac51f173113161f282ec89870e1403b44c189562f4a25dc58f09730a7c2eb442d885a0c4a259c1630379120629c8533042e333a133c4a504cd117e2cd845e88c308a41168a3488bf06c429c445d8aca14d222dc1b714c111661d38c3288af08a41f086c1070a0b8418a868317fe2e2a21dc315087509ae0f1826a86430cb4190825c874b0e9419682e08817102c0d0443d87c219bc3308bfb0d0110ee1f082ef175635e221cc40105f50a1e0ac8161050d10de197816f113e011400e82dc886b19b4350443384522d921cbc397083b0b9416f44159aca105220dc3271aca349a20cc2fd05f20bc46708d0901e9105e0eb8076882b34e41938ce1040603d2209c151189110461688680881f114c074440d850204d2205c0a90c1e18e21fdc009132d0f7620082fc87b7054404f43d99576281c1148ae087af0474106811887ab08b45e643bb845204aa0f2c1e502390ee60b1809e876f075c5f043b583ea046a1d9c63b0d750e3e126813486f3118c236833286ef07b46114341854e03a219fc3bf06fd0c462228c7c861b0e1407a430787420b7a16ac2fd05f2110c2108406859b0efc1c142b383de2f72158cb7906b50abe1508606855b11c41d842918532096a147c29905363442146c2fd1b06336a145c1e31a2a046a144c29b02390a1e12d81e504d509be2318465070509b62368471070509ae091811a812f083c04b426987c20bb2133c32505fa2f5c17c426583d606aa131c1ed035509861178b648477107c21382fa84630e541b3411f87f6047c66e82fc844f092c0d64225874e0b7a05fc221017d088e0d08581039e16f42b1421b8712081e11683e316f50816203804c8407342417e41dd894232f20e2c2991a9506f66818d108377128c628418382c233ca0c0cd051a2105fe290836a82bf340468c414b888633320a1c4ab0475047e2548c6a822312b417d4059853e016203ec2a300f903de1e48d8a81eb125c17040ef855635fa06bc29f1a5d0356256813681a714840d640d188562ff2060c2331af902e6206846308150286248815f0239027e24a81f50239023e28d81ef0355022e21185b680d7065c270405b85860afc6a840598b16111c2ea4051883a16a2026c051009a03fc07c80ef01f603f406985231b02016402d80d10bba023c04f87910e2a1bdc03583bd0e6e1104045826d04d2030405c82710f661f243ee8531098e1f543e882cd082e19cc1bc408b80b603e404f879101f6014402680d31b0201ac39b829700b2034407e871504120ef407f86f70bba148c077808b0f660604113408b80b6027c077805101f21e4407f86f7011e03f438a805901a2177410480fb009a034c6c0806b0e6e0a5c1de808b0fb2110429184b10986131406a87d1083a16a41a08c8c813f023c02c805b01a2177402680d31b02148c02884b101fe03e407780fb08ea) (q (ReplayFast.packedGroup 6 0xde07f80f901f600dc37980350f5e008c3a14035806a00e43cd4071813611a407c80fb08de01c42028bd9080501c604d8ca50fbe01c429082c7057635740b98d6709da13cc23f40718136027404d87df10263294038409d994a1f7c00287448137026c447885f0137027404d87df1151027604d87df05ce03fc07c80fd019e027403f836309c61c8c021804105ea045423f44e3800a20621c0c12f08fd0b9e04d82bb0582066c02680bb04ae147412987df08e603fc07c847501fa0b9c03f83730042044c5de40bb81f203ec057409d8136066c16280f9057603f4067807f074607e204dc8b3013a0e0404d80f901fa02ec03f81f5058a0b0416382bb0016209a04ec09d116d0dce16280ff058e03f46b9409d81360b3c36f809d1ada026c1b9800b10ed0dce07c80fd00fe02041c281cf06e50e0604d82cf0dbd027604d82cf0dbe03e407e819b040a01fc040855b09c603e407e819b040a01fc040855b0982155a04dc0f901fa01fc1c0809d01361ca40cd80f901fa073c36f8081070a156c1b985788dbf11cc23480f901fa31821c0c6df039e0e0236fc0f901fa01fa1c0c09d0e5203e407e8d6f114e11a4237837310a210141f08c1d0099027604d8729033603e407e8cad00fe02041c281cf01390dce07c80fb06e5027624b819b01f203ec04e8373815a307c057409d8dbe081204dc8310136027439480f901f603f403f8081039e0e140ce86390cda0d7c1e980ae817703e407e807f196e020204dc09b0176216204dc729013602760d981b710d5026e0cd82c1058a071c23784730702026c1b883731145026e07c80fb0e921dfc04e809b16fd1ca6432889a8af315e410246ef840a1bb607c80fb05820aec67446df97a613042548556840b11a4102458d88d203e407d846f091e1f7c36f80af0b1a2e6420146df8e762e942ab46db88d203e407d846f0e6e0132276c46901fe03e423a833509da010201dc0f901fa1d3201bc0ff01f21b7c01b86db00521b9401d86ec8db703fc07c80fb0db600ec36c403781f203ec0138037004a1c7236fc6df004a1ca236fc0ff01f61bbc01486de8e9f124464c474d83de01fa3a5c00710811d1600188728e5303e407d8745006a1ca239dc469058211bc15d873a8e8303fc07c832f0085155e23482c108de0aec2ab473b84b210240264737815a101237ac2bb08d203e407d82c108de100c02680af04b102f607f80f90dea02f239acc8b02511cce16382c102911cc623480f901f611bc05780ad04a2100a2abc2530aad1cbe16282c7091e35a2396c48b10cd1cae05684068e4b0cac0b9472388d203fc07c84750082010c0b783328b1b11a407c80fb08de1014201858d01591c8606580a28e3f11ec08981aa8ce7148414e86728e2b111c0bf45bb82fe1a541df844b076116d62da85bb07d210a434a470d8236062408e47078242057408c45b98b6a34c41be85b88bc3175c2f0844d02fd1c161e283cb06cd1bf614d8d3284c7146c13146fb87822d8a37bc3bf08520972375c2a105360adc15a81cd038614540d740e7854602140734237846e3352373c46317e51b7623c84c88da30d3c18746cf86a20c3a366c1910291029605286688d970e2c1ad46c784fa2fca1c7c27d1a3d0df61be864a8523082c1484201845208041dd42af84160e3c1578b9a8d8b16ac24e8d810b22111c20f84048d8708a43158639077604140cf4679980616fc33c416d82da34ca35ec51503591ab635683e107c62c2a356cb1307ca2c0a355c6ab13ea27b41ef89ea8d572f441f283e314cd05ee0bd8cfb08a631e468846a583ce07ac07446a183be344a34fc4ad18422faa34dcd9706751a66256823f02c204da34bc1e7022d13fe27f8aa713f20f9455144ff89fe0f8c1ef89f689ff13fc4fd46958a420da2321c23b0c8518265c1860916ed1a4e21082f108111a3e25681328d1b07bc04346798b021adc34646758cea02e2328c1df051619e4328467f8a3607b424a85628cfb325c6cc80d28cf719643458c02881b1034056467983c2085610a807e8cef0ebc1d683c105b919d620384211b1919ce15181ae881f010420780448ce314840d54663829e128409b435786ae142a328c47b0355193e0f581168c9b092c098464b8a260da2324c5110a7214cc1e682170ae1191e26684c9050610a42db464588f611e417d836906d6109c321c3bf051918fe20f83bf0886097231ec30305d9084610582110a6908761e8821d0ae1179e0d884fa8b3f0c9c1ee458b89262a02143c495050d047e254811e83e712540f94377892a0dda1cbc493072d156628c8262871f12ac1c74225892608920afcced02bd0ac600482b089d7308c6c78beb03ca0a6461e43a58906297a158c4eb0bf6156431f8483056212ac25983a5000224e21d2c63f05620dbc25584b30002121c49d42b18c7e125c158863d074a066c03280990bce162a1d2c3a50ab318fc24b82b10c7a115c5688099090e2b341b784830ab110de24b8436874b18fc24b8cb500ca026431f82b1074a125c31e858b800224fa1d2c4970c850dbe2888bba8563162c1d2859f0c7e2b045a0822905620dbc59f8511177615a22c5c647074b0e9431f8569092e127439f8544874b167c31f819b0132072c1ac80b9092e01945608b4304520f8c000858b12660e940f980e900ea1e422cfc63f0c8a) (ReplayFast.packedGroup 6 0x49c39d873306060c9419a82eb060a198416085e918b90cd607f80f9062a0cd405d804707a605445c4863c866b04f4404432585b203e407e871100ce1dda182c0ff01f61be43da80230ec50b06093873301fe03e418a8baf0282010423482c108ea11bc19a83391036123c24d85271931053616c800100ba01a40fb837308e60c1409686250d1605341928508829b208c18a812708d211d416382bb02ee0cec40e8c031042146c249814d094b127c23f414d824e0b04163814c860b049c16082c70576081417c84a5093e05dc0a6c14d1036050418287ae88e70dcc0fb812708d20b0416382bb08e6081417c84a5093e175440e814d1036050418287b509b21eda239c47305b20c9400085088a4f133c28a85b68a130dcc16c84e38012204a239c15106e607dc02e846908ea0aec2ea833b08e605540a98823101634440f688210b7e049c07f80fb05820b1c0a488090dc604f43db4473840a20721b9cd6510c20d8e00482d883ef01a416c82050fda0dcc09380ff01f2359439d87ff034f02ec021804107a60c540a88b8a82e301cc16c406988d211bc110804d01f203ec02e8069015a102416282c7034e363406a81f71ad20b1c15d8d6502e107de06a8c970a4204545d141a7844203e407d80ad08d211bc026840905b2069c004800110a2359440341a7844203e407d80ad08d211bc026840905b2069c1178001104635941b141a789c60b62039c001101901a6026846901f203ec237872a80bb03e407d8069188a017403481f700e6069c23944f3800e21d2239c2d901fe03e4003887519d6071e000881480e7017403481c701760f4c16c80ff01f213cc0398007000221bc675880e80e71cc416c85eb000e12b423982c5058211bc16382bb06fe01cc4138837092a1cfc243883480e70b6407c80fd1af20dc4337863b034201b4039870a89e7017416c80ff01f2001c43b8ceb0002205a0fbc05d03ee0e0e16c80ff01f2001c3fa8ceb00021fb20fbc05d038e0c0c0fb82d9000203fc07c8ceb10310bd616c80f901fa0e0a0fbc033058a0aec0fb82d901f203f417a838380da01cc38442f585b203e407e878500ce1c4a0e3c2d9038e026a102c00105b1071e16c80ff00ba03e467581c6813b02740e3c0011021027616c8d650a1101a602e82d908d203fc07c82c108de0aec12b804d081201a4000881119d6359404e887080d30aec160825700ba11a4237804d081203546c6820500d2144c2348475058e0aec0e38ba309e62e5419d41c785b203fc07c8ceb0916001c42e406980ba0b6407f80f9090e000440f800719d621ea02ec473058a03ec160846f058e0aec12a80690a56071c1c186ed0a4e14bc02e888d109a20a4444822d0a95017607d80fd05ea121c42c8835016e1d54380805d0e8d152e05b83750ea914be07d88a310fe213c41681b705ea02dc3a345278ff201a4239846f07060b0416281c70a560aec12a87ef1006201429387f68a5701a444a452784560dd40db87c680d301a437745098012225a034c2c10576095407c80fb015a200439d82c10576095416c80690002203c6b28009112101a639d82d900d2138e000880d1aca0b9e004888080d30b6439d851305820bd4034884f000e212c17385b9093e2ee4004885085cf0b64003884b0a260b0423a82c705ce05343a7849f0a161322173c4e310aa127c267406985ea1cec02683d305b20b9c45287330a4e01a42bf849f0a1113b63078b8285cf1cec17a82d9009a0f4c276849f0a5e04e461782e70de218ac314860f0a5514be17a804d07a60b64267859b0a5e0b9c617452f8afe149e35c86bb0c1e14ba276c2c1058e053427182d90002206c6b280091155138e18281410f6101a616c80f901fa22840a086850eea01a4387437380121ff2173c2d905ce125c1b1c00911590bd6114822b10b50b9e16c800710f90b6601982c505820b1c15d884485af04f40944253873e19fa0d3c3fd017505c61928178819f00cc4088001107d026e003887080e30b1407f80f9058e03f46758d6700e2026c16b8d72813b00cc005874a80e330b407f80f919d601c404d8d65013a00cc16282c1058e0aec0038844813b00cc41d887110ee0ac4398884a813703fc07c8ceb1ad501c607f80f919d60b141638d691aca1b6c12688928077124c2a540398a3e09340d74033806600e44544033813601c46778469058a03e4160846f058e03f43ef803b01020e1404e88190066013436d8cf9080e03540a78cd51aee0732019c09b00e233bc234846f04420934203872900e2026c6778d5700e2026c6778ca501fe03ec06783e3179a00cc00186e1104a1fd2067c8a5091621b204ec0f901fa026c03f80810fbe01c407f8d6700820b646b286db034e0e0201cc09b194a002c01c407180e20b1416082c705760272038c2e700e20134239846901fe03e4160846f058e0aec07e80cf010201fc05d82530e76329401d81a71ace010464081730e5e128c3a0858f07521a542938382819f206417380cf058e0aec652817108de11d4187873308d200dc19a858d06710b9e038804d019e03e407e80810576329407d82c1015e096425482fd08ea1bec1b940cf80e2013407c80fb05820aec057825280e303fc07c82c70576026c6528071019e01043928042819f026c65280390006206204ec7f109161fea01ccd5f10b9))) (q (ReplayFast.packedGroup 6 0x9cc14f80670a0a16c42db84ba8b6311942e645a98b52142a26fc273042e070a06bc49d0b56132c06b84df0b6116de2a3847e8ab311141f6831d00d101660f783a300b103de2ac81ed092a16da02cc6710a4205fc67380f700b1178622183b108d61022234c24b190e11a409a44e983de146c026849309d211fa152c1bf0382019a0edc3ff18ee1a1c1278bdd0a62319c2c982a50946076c2f045a38b4631b2322c51906d5160e1f185831835190e378822f05d5190624589ae8c7f125c08c40ed87fa327c17b847d06460c741b4836b01da0efc21580688683010c1a08044811b1464046428985320a222e6c5c90b9a15c4161850a8c5b002454b460784fa10ba0c2cac9090a06122afc07107ee25ca2aec52103d616dc0d543ab88ce11c41d5448d879203dc63f81aa80b3325c2af855d091a01622f5c445089201222eac511093a19022e0c5190aad16e633885b783ba325a2cdc3f108ce118c60b87ab05ed0e561f8846708c611cc0bf849f08962fa20eec70d023a35341b9405b80b60772079c39501260212078c73d180a09dc5f940a581e603c41f080a50d0116361c3835a8b1305ac69945798456315a286c51f0a19156e0058a148aaf124c1cf854b86d614be1b382e11b0e111420f8d3d00d113a623e849305c2158c228829f09d21622295c4a1197d077613981dc8a4f057408b45258cd2196c35482ee881b1234206450d849a13fe0d684ff035d0e4e28c836906ce0f9c1c980688a1302d40578277085d13fe10580d519f233c404e41a58346069462d44f3892e046a271c4a90a222ee223bcd3303e20a9c03f40ed815e03b405940d198ee0ffc658825101a202ca20ec399083911d60f1806688e705fc12d869488df07ac6884469835a35ec04e44318a3e2f740ff82268833065c1068066881b171c25184f6876f111419c427189923614266405184e201421c1c1971a3503b614e80ec8687109c1a68068809f0d0c02743758736186c224808086e709cc14d806686c70c640a98b8a838f08146c183a102f20c9c19183650476071a19dc3b718d90cd62c0812d0b7a054427e432587be08ac626835d0cd2189c35a850d02590c461888a408643122c51940e781ce03aa188c487146d0c164af8a4b14ee0dd44ab42fd860609a217ac48b15550bae315860f014d0b9e17388ed04522342173c22f0456233a0c2c4831451013e0c2804e85b3125c07a8d87088a01a2163c0db01010b16224844f02fd0b061608455055607940af85d68583115415584ab094e175215dc23908190abe18d867b05dd0a462df822f02a618b2146c22f0c59048e090812300cd0a1e1b3831106d5099e1df83a884bb12a4101402380461bda12dc0230c85094e011828c840b008c32241ff80460aba0fbc0230c7d07760118290838f008c34d4165804605920e2c0230a4906f60118418834f008c143418180460c8208fc023023d05e601182668183008c0604171804607120a6c0231af904be0118d3e81ff008c66e40fd804633fa07dc0231a4103e60118cf6819f008c69340cd8046060205ec023037902ee01181dc813b008c303409b80462f52039c023086101c601185c080df008c23b406980460972033c02304b5017601182db0c7e0bf2026c1ef1b3500de1508046806b12545c84033893a34d2013c319181d00961ef82ec8047008c0128d65040a2062012c3631151008e2378475061e1cb401982d901fe03f4102881100e21ccc01a87f900ce008c013802500521b52013c0ff01f603f401186ff004e1b4a01ac72d0ff200d40fb402381f603f438180ff01fa1c4401186d6806b03fc07c80fb006a1c9c01186e8806b03fc07c80fb0052009c36c403380d200cc1c187f6806700dc4298073006e1cec02e809b006a03fc07c8ceb08d211bc204804d013a00cc234846f08120b6407e800710ee13fc5f6806f0e2d00ce07f80f919d60b6401982c5057614841b580071ad60bd443e839f07ca07fc3e6409d80ba026c03980370e7600d407f80f919d613cc16c404d85b20c0c279403585b200d418181c6806b11a4237840905b200d406780fd040a2054411804d07ca1c5a026c2d9102a205c0378bec806b0b640e3846908de1024290836b0e760b6407c80fd006a0134102880707ca1e740338716809b208c2418005117622b42478c90806b11a423784090e760b6407c84750576175419c8035104622f442d831b019a1e6a01ac04d00660b1c15d8035025e05e46aa847e806b00d4403881d07ca1f943f084d90f8100d607f80f9017a1bcc1f280350f7e215a01bc073013601a402e846908ea0b1c15d8cef111a1ccc4418303013a05342ea80bb101a05dc19c8036817733bc443888308d203fc07c8475058e0aec05d8d6707a60c5419982ed0cb20104345815102e6300c129888a829b01cc0a687410e4635aa0a6c06900ba33bc0b8409d99de1bd2039c06900ba01cc677888480e701a40398d65013a0b6407f80f919d60b9a04ec09d00e5033e000880680e701a416c807305b20174234846f0222101c00084e305b2000425680cf000e202a067c5211771026e034809b10fd02766b28d6a81370b6407f80f9019e33ac04d4069829a049c03480ff01f2027439d8899040a069c40841f781fe03e407d87770e3a0094372409d85b202740a6c06900ba07dc0a6820510c6) (q (ReplayFast.packedGroup 6 0xb9414b82db05e2185426f86dc89f7001c4e14201827a06cc10040eb836213ec07547478b5607323a2c48b090a2bf234dc11f0e7d085e19382e306a20b6c6b18341008a01ec07082170041135e34d814d048e135a3a1c32307ee2e7a3a0cb4d16a2312c561473f89162c3239dc48b15f51cde245848915fd1cce2428af0841b363c611820d056a07ea371c1e7001e103a275cd8f09d6308c0b181e303e203f2229c09f03ea3304371845318f51cc628e871c817712840b18c231a1a0ad405d472f89162802396c51f1769111e1d184468e5707fc275472999d6003c6c741ff8942058c6998d0d017500e60ff80388e4f0c6461847138a2a3242385c51519311af62898c908b9f0e842974587844204b2126c5dd140107fe28f824d03fe06b216ec2dd05bd158e03f8d25010914ce5e3853283db146c0f6430d862a0c3228cc2a50d7913a61d384e88183030411f85ce888f125428c8ccb03ea19142b1844718fa161c23f44818a2612041b480570e2514be289852f0c350b7638582dc8e4b060416d47238a421c761d0852f16cd1c5e1378c7c8e27108c20440b18a3202c21c9c37b07250df61f4837c885b0bec6c1842c8e23122c56e470f891625f227bc29904a903be07784f684e709cc12a470b87220602384c48b14611c0e22885d08e03122c56a40e781ce020212dc51906d2096c32246df89221b7a37fc5d508a20a5a37dcbab0e711be6659841f1766021a37bc2e300d11b8e1d3808689df1b8c64f43938a320e4c1f88368863f08b40cf42f7863e13ba076c3fd193e0bdc5b480ec878f148416c43c1878e0f0467346e98dd234e237ac67301d11bce29084fe8ddf16fc2d146ed99721ba623c82d28c8702dc32146e586d60d94289826e8dc711f41b4455981fa04cc68682b9029d139622a806917ee0bda07cc52101f213fa076c32701d906e61a081b905b903ee65c85711ac503e62a68233047e03e407d43cd895613940c7858e861718ac2fa802e822336342ac811084a7127c1858309079a094a370cae10b7e2b6a36fc5131931108669c84211971026e28e806901360e741b546db96ce0e8423d82e08dab08bc36a439f81b6301405681a904fa351216cc49706ce0b641b540b1892a02c41cf82d906cd1b661fe82048daf120c4f846d587c63022369c48b135911561f884548d8b0c2c184806887b30f64362822f045627fa362cbcb13f905060a0813f11ad198e2458b12856b0a8414c82b9056a198c09844b3894212ca097c1eb025d1aee2428b4a870314846888381035d051e0a384d08d53056c0b3809d06e604d234dc067029a1a4e029840e8c93056411980668c7f112c0214607868a0c3a2e7c2330a56019a299c2a50a6516d628f81af0b2e164c2518d3a846f16d413f82368b9b093c34384390802181c05945cb8242149a2e4ccc91a560b821c7c69501a60e3c05945b7850a02ca2d0c48b11e115ee063842506f907760ee81aa8ae30d441e6456d803201fa263c283098e364a2a6c20d042619c225cc2b90971151e09181188a730c6c0aa8b8a8a6708dc66881df00cd142e6c182fb061601a2281c0b711b913be19480688993120c4d344bb94aa120c54344b9832a103a10cc2191a9d116e1f083e315d9115e28186f088ab0f9c034444d891e0f262888c9884c714d429c83c918fd07b613181ed03bb07740d7444183ea021a16cc41f1a7a0b62202c6c500ad0d5624b845680bb0c9c02e4297893a0d5206cc29701b10f46222869287570cbc6344343878e0d0a0b6c49102d90d5e22a85a086ab144425d42eb82b214aa155cd370c7d07de1d581f6854f0a9c150807e855308a4175812c81b3110406c41b987820d5403440eb81d62b940dc8a38853f120c53d427583320d5a121ca7d043b122c58b4217831205ca0e1c153143903ae07581b3036a260a075c45b12a9035e154829b0b21015e06b857b04f614442d58533042e015c0c98067093a070c2e780ea8387035c02b857b04f614442d58533042e064c033849d0a1611c42b885cb01d7164412181c28157112414e80ab01d5063e22684b8828b165c223859080af16ac24e84c90af6035c13d85110a66085c0a28571043a1924238818f07a209d42828057004201bc6968bc280af064402b80670556012213ac5ab028a15ec2888533042e15c424e84c904ea165c178850484eb063c28885ab0a6615ec10b81450ae2119414f85d709de32620c7c5110b5614cc06b81450c92087413a818f0322008213ac5110af616ac299821701ae12742c8827b080a019a0a2c5ab093a13242bd80d704f6144429982170ada09d40a280670b961644202c247029109d6184830b00d20fdc2e485d4828b14442d58533093a05142db8590828b144424e847f01ae14442d58533093a13242bd827b042e15340a2824f0385051606b8145057214442d58533093a09d46738b91080a151c2ea450588d611c418744df8326142a202c421080a119c18743d1855202721e6c421088601a206bc61501ae175421085ab093a132c1a783cd00d20fdc36843cd8a2216ac29983cd07a2035c24e8591099615ec26f8243054a065c0cc802089bf14442d5853301ae15ec24e84df0b21035e30a849d0b56132c1a785110a6615ec2828421088e01a42b680d708fd16c624589c28a0b185424e85ab09960d3c10b85111b02) (ReplayFast.packedGroup 6 0x2c42c3842e8b4309041524587892e157420284970aba15be245892f0002271a0c3c18717ee108c268456187060aaa0c3cc710292061c2a344238846008c34a40b1816210bc25bc3a1092e14bc25b85578a9e2932291c483151112de1d084970a5e050a1dbcd87076e1b9419c442f943a104e2458a9c816302c4202c91f00022692058c351080a02c41e68001127a24fc0eb822b0d0a04f446144059366000449443f38916122454f435186a228fa112c3a7044a0aee00a82c6846f1444083805d0b0a10141ae82210add041e1f981070e92001c11b82bb01a2056a15dcac313ae12ac12880db0576352211bc107046e002c126873f0a3a0cbc0d983f7082607540ce86390c021cec1d0836706da2ddc2d044138816155c39d440b89162c6a1f9c00b020e01741f98b370a3a08dc3a48b2b000e274c5b383a107fe30cc2ab824d167a312c5a043f38016041c3a483f707e60b8c39f43f387ee08dc083805d049a08a4244840b0a3a0fcc4c088c516ce0f4c291897887e7147411481b30e762d9c1d083d307d20fcc2b0836d0c121682205c127165a2d3c2428b4b190a1134249874087ef001c1e6432f891625e2185c053008108de003823685c70ffc2158c76846f002c11b82e307ee1cec217873b0e46123c10e42e3846e041c397423785c6093418582370baa31ba185c1070e7d0b8e205832f02b60c2c28e873b05c626fc5b383d311ce1d3456b42e3879a168428e8b6707d20f4c1d08153027a1cd418a82db07820b8c04d430b820e102c197815b02a62634482830b06062c32205c05d01fd0eae1f08229096e1a0c209840a820f002c2458afb0e92041c245805d06b231d40b484890ea62c6401d8210820f168400583ab02b6122c09e8afb09121d4c58c8c85089a124c58b8b1b02a62df431281070c3e040c63243ab800e0eaa1e6c48b138d0eae0058587065f00e41a842118a22015c2d580d7080a091c03180910422021437c83cc82d305a419783ab002201122c3c48b0c46122c56b805d15662c1439d851f0e92271c3a78c4309122c5458c849d174a015c2d58b1706da12340a9835d0a6a19a40d286270b0e2f123a7c3d307c209341278c048c472b5c39d84e9138d10ae39e842b01e1187655b8c851569109e213837e820f188c314861d16e6041c086819c84fb093c34380db1a9209f45ec430b827a0c2c16b418f8b1e063c2cb474d827a18f45b78b7c8e2312144c745d79a8e02d22d4c49d0b56360430a85fd0b220d3c2d445d595c60e844df414589121c4206bc5ab0a2212741288c89028a164406b85d68b6b36040c785d481af127428885ab01ad08de63783ff03b61a1c5ee824f0b6a082c0e685af046d0fde57183f715e91cbe5968b4d174a2bba2b8c3190b8914ae1c28594885f2e944ed43f7891e314a1f6c48912e10eb61c2854a842f122459f414d89162c220a1c48909162c6207fc48b160901ee2448b0680bb047c02e8a7500ba01ec20083dd087203fc0a1832700162cb20a1c05d091601ec1ee8439080203fc001892c80f7017403d811f14190496004899a822313244ce405d80160494088805d07ba10e42008327000e267c602873d047a10ba092c1110abd017602e89ef0223002c3a4811107ba0c9c20084390916001c4e180db0a110446397805d8016017207dc29f1499018e0a18067029a14aa02ec35902220fb403d84a900ba001c031899f02f203ac4d48c4b13550176031811107da01ec084809901f612a465c83f701d60c9c69c807105b60eb402e8a3081f7291c158899e80c701ec25480630a7a145c2c540eb8926080a031c111021212a404c806302f2080c69c8327084232e423d83d307ee01c416d8385073215c41af806901f60114334821701960d5c092860b0b220884054407185ca01c2031c3ed033601ec46c8a4712aa298c05b81d500c603ac0ce4063948e25541b886390c02018c075c48301d6297a088c00b02211d0e6238a5e82231d34088807b000624640bc8922822301ec1f684a90222312c001858b0a2e2492088c07b0eae0fb4158807b0132000c48c890d0e861d3c08886c50ea11d662c2895a8b1711fc2c58a5c8eaf000c48a458586da015c18243ed801601ec51f858507da01ec52643ed80f60fb452e850d82f229f21f6c07b09a6042404c8a5d090e29fc2548cb907ee108469c82030a1a085c1f683128ea3120c490474d80f6000c48b469b800624722c2c07b0abf000c48f44d7891624ba263c48b090a2b620fec48b03f90f16245848516410d462458ad6843f12145a941fd89122c4203dc00b00f507262448acc82b7122c5594125898e161467c407b8e761d343a1869b021212a404c87511a720c9c2108cb907a6017436280690abe0d4416d8d63008a0d041c280cb00f6056c0108125057a364c67c82210152182c334835e80bb12a4101850d092610841938d390e8611c4172831300ba0b6c0a1805707320f141e1834103fa135c0e4800f043d1d4639d874d0e861d4408886c50eab122c3a9c48516291d4639d874d09161d0c04c874f000e000c487474f8732024c073474d8e7605e408484a901321d2469c8327084232e41fb821700d20b9416d805d07320c4c02b874b800e140628089c68e93122c26fc003125d0fb6249817909be118c1f6829689bf16ac02b849302f20dfc19f847108ca))))) (q (q (q (ReplayFast.packedGroup 6 0x122c073814b8abe1522073c7170a9d02060408917036e14bc1b7809b80062852040c107153a1c5c0db407b803600de00a852c80372c3400ac1f901ce00dc3918479074205fc673841f078e14840c0809b00f630cc00a814b050e31f416d80e30bca2e1c04081e90036011c0b9818d04e215a201bc037030207e4372403783f201ec07383a10b82075c11a803683f3039c1d0807b064e1bb437c86e88303060407383a103f205fc673841f049a005607383a100f60b1c04980150e49060607381f90e4611e41d08ce702fe0ba429081810212026c03d8c3301320a1c63e814b05b6038c5c3808103d2006c2f2804702e60634138852e83f307e42a9807b01ce17041d08181021208d4107424382a632a20fcc07b01ce0e842e08181021208d417480378136144c30d8367050e31f416d80e306ea2e1c048801b006e07e2107c2e9041e06da11ac0db058e301c048800d03f20a84020420f81ce0e8404d85130c360d9c1438c7d05b600541ba4181830215240ebc4b701cd061e1638c07041e0ad40fc4181836e039c1d0851305b22a7204dc18701360d940c04187813606da0c0c0e70742147416c83f2813701ec07383a1189e14741f4836706f6060404d82db069a1cc423c83530bbe14ba076ca511452312c52a40e78b8212e40768187046a039c0a5c07b007214840bf8ce70a96107c23c8469050e052c20440e7830e08d40738391030e08d407380ed03ae152211ac2430625039e11a810900f603b40c380390a420f3c073817f19ce0a1c63e814b85b60b1464940e7846a17f41cd80ed030e08d4084807b079e093401c816901ce14bc0a18b1d162e23c458289790af612041f285bf016e052c3b8423581da08d41e38a9c846b03b40c38a9d03af148403d84970702363c39481d703ce048c11a807c86cb041c2a7423587d608d406280b2830f061c1b28391800e18121b2cc75030d090e24f8242830f14bc21780ed0a4201ec24b83c70b7210dc38384db03ae0e6c0f3846d030d0c4e03d8327095a34e465c842107e2305c1898055068103b62b2800701d906de0a18a4c81db03b42978365036d090e03d832704850d9603d84b30a9106de03d80ed0a5e12cc54e41b5836a06cc0db43438b861c0c17040ed81da0d0c28043098b7a13f2076c0ed0a26123c64c852e81db0c244df800701da2a54184c34313b60d0c4ef830906860d941c88500875b147463783ff18ee127416685ad031d0e460ea89b702a6139437786051952273a1b2c34301da26ca184c34313be03b44d989b718962652121c2f919720c24121434381da001c217432d8b7e33d2121c455072215f2076c0ed00f610dc12141b983f6037405a40ed8aca0d44076872b0b0e12e424b81b9090e122c5418a7f0456144c1d6833a8373134c24b807b163a16fc115833b0b460e141e982e105be0b641b2832d0ac211f428983430c8d03b60dc84af092e01ec101847d01d912be39584d3092e12bc617856e83af075c2a541b98372093216ec49f0405075e1cd839100f61bdc16e41b98372075c2b245c98da6273a2b2c605138d13962b289c68373026424b807b064e080c169847d07220e6c0dc846d09c915460a88ca683af075c25ccb1b0643122c54041d786421cac26981d70bb602641ec8a3715c22b5437088e507ca04f42c08c950de1075e190872b0132072c24b81d7045220ac0d081510c7234441eb8b6d0b9207ec1518551091612e22a8c715163912e65348a8309722372190c55106422ae22a8c55105ea289a2a8c72b0baa125c2a885130a960e142458461067628d22eac09907b22aec55585d515611cae28e871d8e2e2eec2b7471786de14ba38ac5bf067601d43cc433b8b7e0cea37cc2db07e201c2377cc6f07fe16d2372c545160915a62b48b04860f178c36e42f38002265a0e3c1c701f5039e2e187150ba102c61fe847280f701ec48f84d700f701ec00080b10006287424b80e7133a14042418513134e071e24f8bb8816302c4534407b8006104c03d8001092e0f34073c3a10e3a361c1838b6b08fa0c8c0e383fd01ce115203dc00101620bcc058849700f50bce2458a9881db03b41fe82d917720da41cd82f30686338236dc48b1615173e09e868480f7122c4e285cf00f518862418a6a84330864310467d88121a52324c1ab1a86073415b82588c4705fc38b8ce6836f06dc51041b5929e06d44b34601878a12ea1fbc3f7097917f6003899c8a5f310c3aa8a7a816302c426b891e8163000c05844bd800e2692188c1430aad05160a28310896b12142448b56879f14841258c15056a19f2073c3cf01cd02c621780b1096a12f424b851d176a24e225ac52f092e14745da87310ade13042fe8483162e12d455945fd800227622b7cc3b16ae121c58a452f892e314a111c3e5181e08b432e8b730d6e088a262c315181d12e618184c48313062425c41c7838e1b6a211c4630845142e250872a894f05843244381892e0e02202c49f0a150ede256847286c312742fe41f786c207da0f6c49503d90ed624a83b48163101405882e9074210bc24b83b701e902c624780b1094e0e8429783f302ca161a1f9c3f31439129e05884a702ca15ba253c48f01622a4c50e84a7091230bc55445d587ca1bba234cc1508d20a84643456f925600044db41c9839228c2202c56f0809161e0ad8a308163) (ReplayFast.packedGroup 6 0xe7c4a781cf035e19a405b84550442182c390435388b20e9c1a984870016234c4f2839f129e288433283710bfe120c5bb85e7143d117e22c85cd059e0e9c1a98375039e0bf21a9c00b073e2894333869d06a5116611b81eb059e172c22a80e1089f153c1eac2a51aa50bf606d8454852f0a5c0f6855a852f156c0db81eb059e354c00289170b96115407082a4828307ac0db8d530a2a06fc0e081af0482001409180670a4e245a062ca31018a29a41a8814100160a5c2a48487089d0a5e002891f0282335c167837107aa11640e78455150227bc17e852f0a9e032c0718a83052e0f4c5e74459834218e4336858d15010f5611485dc828328dc4f4855b000a245c0a084950a5e15540db414191ae254c05b8229059e0f3c0a081cf08aa032c1ea80a314ae182c334835b0b0a14ba22ac07f010e024c006863f07510506114820710d22dec3428a5714a60f4c0a084f10dfe293a062c0c514d228fc00584550a9205de0fa809f076a1254226870d002611dc0bb4455800a2a0448f80db08722a0c297822b093e17b41e9850905f505de06d8176889f125453f85550a5d031652480050016245c50a80db08720314226c1f5184e0ed221cc43908021422062ca55146e0b3c52b822b0bda0f4c60280f10e7a118c06284f707d110fe24f80fa8867189c32d82ef07a63014110824f025a054c50d83df1449107e0e78352881308ac19d43f383da09c21f4c0db18be301a1cfc94f14460dc42c642a181b6012461a818b02e60904150839e879f292c1c38a54878f17ac37a804887770e8c32241f783ee0ec422780ae87670c6468783a78016288a1c9c04d056608841c98363000a0f7c49343a18e4e249a1cdc22f174d0e4e4898a2507be14e21c8c1ed063225843938d0f12c61a9c1264381800a00244864375800a002c489436f845616fc5d34365801226821abc22907c22e2a1aac22d07c62e0a1a9c38700ed0d36167827085c3279450d82e114450c4e11785ec861b002c1fd42fd94ea29f451889ef05c30e1c16cc5bf0da90ad62908649192d0abe0058a12850b2a4411789f285032e0c46e42719882287211cc009133908de002891e844b324407d422387ce0fc424c820f08e20e4a107c49f05ee1b1417c41f98916069c54e41d3850a0d5c2c941b9980a06e20e8c3df0b7e32841868ba6834f1d540a1836f1639006e174819b0035067e11c8c8e82d3100c21280ac817b005439f403786a2007e00d8a6909162c1400dc037003602f400f8169033e0c0c245824d00060424541891f175a001c1c289a5044a08d20cfc1a7003505a600f80bd0036067c1268003020e247c297854f093a14442268c8502d229f424981d5000e054c41586050442036c6a485a9050202b20cfc0370036067c24581a715060f7c31e865d0cd635e44ac41a78916237201bc0370035067e05e801b003e0934083819f04a2322425581690a7a14bc6bb854e833f041c5184169859e121c2c5851709c104ae1b88758803702f4095819f02d2042458e822b0036069c526800318ea074411a838517b6075458d41d1926223040ea85ce82d304ac05e8169034f31d411284de82d304ac0cf80bd149a31d40848ab3163a2c6c4bc81d50366000c631892f0c6605a40c3869d09862c5a0cfc0bd020e2932095c01f049902f609580bd0a9104ae54e80bd80f602f424588dd12b20dc42a7812b15060f7c39c8181975618f20b2c37112c104ae621836f14f5035e18d8c4c817b01ec00f824d017a293406b8755028600cc2878083163a2c5c1ef822b064a0db422f8629025604f447840d781ae28a40c0852e81af1d540c08ab2817b01ec05e8a4d0eaa050c478897906de04f40d98579163902f600f824d149a125c05e8ab3041a036c39440bd956605943aa8143162e24bc58d84a101ae02f458e8151031b0f7c15741818ba612840d380bc8087005461a82e10086037c33b409986e200ee1168582803f00ec00f8a688077122c582801f86a201ec00f803b09a630cc0b48437070a02641588c33070a1a04337863b0cd2196c0b483e10c7a152424588d51192315422c88e281331a0433486270c160f840188bed153a02640838a2904520eec053802911ad02662ca86810cde18ec33486b507c2026458e83d9040e16041ea8b8503a2074c21f84e6807701ec01d814b8916335c46e837105f900ee03d801f0302052c01d8493153a06dc2978b17031a041c58d85a5163906361f08099002a29540ea8237163a08b40d083b3065900ee21e863b036e14bc54e84c100762c741168b851635060600f807b029606042498ab3162e2a746258b1a8303052c5598229087a17a431d83bb033e2c5c08284331429052e1aa8ab3096614ba073c52b0445007e1a88181003e122c0a540818d36286a00fc081030200dc24583e1092e2a0c1168bf5087a184431d80a90342032c0e784f3003e01fc0734181802a0204356818d06a206040ebc09b122d06060eb8181125e124c21e86110c762c74116831f0a862dd40d989c719820e9c18a897b0a1e088a0c0c92f03ae0604247843d0c762c7418f81b3000625920ebc015125a000c54d418d802a0204356801b031a0d4404c8453092e10f4308892f163a08b42a189c6831b020400d835103020d540b28ab283032c7458b8b1b125e0c6c32f40e786a20ac430240818102)) (q (ReplayFast.packedGroup 6 0x120c300872714d508e654183210e4e29a20a7c00900a6176c0298353009a12b402981e5064201340298605070e058c34784ad17d60884275847b1a1a0b3c118824700c6048c663814f0a4e33ac0e782c116f60f4c216858e846312b40b18d0d0d1e2fac1188cf103c6095c03380db032233aa118c4ad02c634345f581e50462095c14e845480a72944029804d149628dc11c82e1149200e452b872714aa0ddc2ad423984720b840268053146e0b3c13881ab8d321a7c0b181eb08f61a3c327806f0355090e00489a28427090c0ffc62f02c607fc060864f04261c7a121c1eb02c6308c32784790e3e084c2ac406389562fac0b182470bee018a073c31901cd014e0048053133a0b8402683b90ab5014e004804d00a612ac52583cf14aa26741218a490632343c4f48251001628545f582e084870b84255805d142a066c275847b17d6091c11081631a1a048c4a98117039e078c02d886916f6018c52983d3085a098a11ac9ab0bf22682029c04d14960f3c52a899d14ae002c50a80530aee27a2029ca5514961c9c52484ad059e001448b816301b62fac67582311a1a091402984748463309419483e882ff05fc49241cb87c608b42f6418f831e268a0e1c443080611ac1d4418f935626b439389a082ff0e8448d412b871a0cea078c6ef0759013653e804d1461031e28980c586f608c2026c237009a023a061c0c5133901360618319009a0b3c0bf80c7069a016429081eb0256325c6a185cb044205240788bc70246193c0a88c9b17160c0c18083d3031e237a078c52103d6350c64b855d08f20ba412c867305362fe434b8c0b00320e740238333068a0d24266852e818f05fc061804d018e03c415782e3049a08a40e5822906320ba462588d309060c0c50f8baf0272121c510837d0c2a1b441b040f1947e0ba4171824d0452111c18c852f031e0f4c177865d19ae183414040c7809a05fc06180c701e2093418c82970386329a078c2e9049a111c190831903de2a0a063c04d02fe030c063835101e20a5c11581cb874e0eec1e98363143903c606d831905d20b3c29e82350b86002c51288d30b7e0dbc18183d301e214241bc87e2818f01340618177018e0f4c1a88a8106320dbc541418f893a147462783690b6a063c21482cc82ff030c18c804d02fe016452a81cb049a002c0f78a1514ae07ac2e58533036d07be2df83e50735072e095855a82ff030c18c82e9009a28dc46b817f05c609340058229142a111c6218a4f03960f4c177865d0c1a2e0c4a941cb989e06fe2da81b682ff28dc18c82e914ae05fc50a81bf146e295c11580db089a29542df80f3174d06fe12684470cbe29520bfc22b04860d8c0ea83d307762952079c3d3018f301439e81b504ee095423d86fc818729a4079804d059e030c063839507e6047c1678249024a0f4c00488c9132626ac4a080b7045e16fc0538ba90b01049634a8d1d02fd031e21f80b08187013408f80f3018606fc0e58125018e096c4d5800b03de265a063c53d023e031a12dc007064215240f7c49503dd06fe07980c3009a0ff416781bf056610fc12d42b38566144c2ce41bf859e14f40df82b387fa0da41b583bf0762112c2cd4249801226b20fac4bd143906fe28980090a0106d621583688257036c29081eb0ca2099464b8d430b9616840e640f394d208dc061804d059e04ac13885210282047c2ae81eb04ca081464b80f30b960ad40df82a507ce0bdc1b98673009104ae0268141023e072c0fa82af052e04ac1158ccb07760db41e983e707e2002c46989e5129e120c3048a1f036a0dec107412b852e0e9c11585bf0256081400583d311a627944a7858117522e0a095c4870906002c510812b143d07d61248085874607d41da8013010909260a0811f06a2031e541822b03de08141f383f1018e174412485bf150109262ee8cd70a061d820f7c54f025603ea0a0c3fd01b6142421584ee8257144c25240c39492030c11c40c5800e2852061c0c3009a156c290855d03d61b6464b811f03d6350c12c829b0d2e004c5fc40c38ab6013408f804d05c228dc52b822b018a072c4a988d713d202dc52b81b70a5e144c2bd849f018611fc52a82050b7e0fc42e88760818b0ff4215864b036d01360268a7c811f022411c404d809a08e402680898012181201fc3dd007e10e2030c1ed03d6172c22a80e107a9013653a8a31049203140a0812b049a15c41f083b30cae197404781ef009a17fc30681b10442002c0548a15019601fc4a7808906e20182095c0c5049205042ad82b307260c64165865b05de0f7c14b812b1446000c49242b38632036c21982cb05661a341c2833d052d0b2e334800b073d050618c81ed028209346878a80828305040f6839106e20b2c5404249849228c2165c38705950926124834c86a7002c2a442498492031418c809f02a20d4c1268357147d0d4e0bb824885c3001448b4249818a09242ad83a70e4e04ac14bc00b14490926062831904920a5c190812b870e310c09582cb86b6199c33486550cb60b2a14bc29714862584548837106490a5e3938a82849328dc1e78595067a0cdc4f48a5707a6310c5278585067a295c1ad86690cde0014313863b122e3014110823d049204b40d0812302a217c2062ca691462031416783f3018a0a5c22f8459059e002c1ba88d313ca0b8451283530a3e) (q (ReplayFast.packedGroup 6 0x2892006c099011200ec00684e9135a25041ef899d119206046bc400d9506269403680990272054c1ef800d062a3134177867b016d04e60688c4d062a003204cc06d013204b60038a1c813302644d240f185ba044204cc08900da00ec5348327054101b6044809900da00ec0f680a301e228d448a8a3313320c6c1c5833c81e300ec05181ed01e2249400089aa81e300ec051849701e20e2c09681d1086a08840e781a91a221bac0ba412d831e03c648689ad02aa0632036c099011200ec03680f1146a125c0f68a33039214540ee81cf03d610d41c5899881e3022401d80f105d20934355849703da10f4308812d050a25845c188e2825b03e4094c14b14ad03e61178d7481e3093401d81ed01e226b44d5822f03a103c624b803b087a17a45fa81eb08de13cc0ee8151070611f428a8caf025a04a41108139035233945d8406d813200ec044849703da0d0c078806d152202dc1ef8739189a00462928315002101b607281ed092e0e2c54183df0b7e0cf421a831500da03d433b821908861c6a078c9a501cb07ac06d8c2709e5026604c80890076028c072891b00022682072c03b0112071c28a85568147125c0f5846f02ea0a3c37581a88133022401d809903da026c5398a2d14e20934355822f0b7e0a346ba815108de268204dc49704060b4c193847d19c2077403e8618813329a4021c1ed092e0c9c67080118022010a04ac27f0e8d020604a8c1a805f058c017847d190d017e01980f08077022401b803b00ba287402f803680e3125c155819709b5017e27185568077015401d8059802a297201dc35102d20164541803b0102028c02f809b0132039202fc917013222fa01dc16915060164044803700e2125c01d80cd019e054418a8a75045a0f8c33c80f90002017c0b9809902c905ce464845311c5017e52a8453133900ee0b48a8300b229d40b9895906e200ec46a805f117d05ce4a9891700be28a202cc089006e01c41938059095a03b65cf82d50cea030e16d84490c3101660448037064e05a402a805902e6030c0fa8cc10a5a2874076895118962582076c371007615cc47140c38186285466080ec82e7105423e81c680b300dc1938a3500b228946258007152233044d6405980b200da0b4c07113dd05964b08453128103e648b89250562114c48640a39216000c4a7405f87c616640aa862b0c520aa43368b7306ba017c18f40958cd21ad46084071814602245418071006e02fc01e852e80e300dc25683271a72105465c80eb07a60fe403882db06a20e1404a835f14e902561c286670d3a03ec5408253082e01dc1cc81d5132d00f62e984ad019a06f41758161007a071403382e50129039600188d281b3067c05a40a380aa028c174803712aa28e45328a5b14560c941b88a4681a3253c1b88a14816f059452a40ab82d206e2051c055014602dc05580bf923e000c50e40b7806e2962055c05514ba0d44518849715062934297849f037a07141cb841d05ca0b7c1c28a8108121812051c0a314d2022419381f5001b1acc61a818b001a0a9c0b940a394d2022424b82dd0a5d022602a8a5c80b3299452b849705ba148a02aca7d009f00ac0268039009e0e0402780530056013402c80e506ea14840f58651192e350c11f80550242019a02cc521182a07ac0eb852108d2128414f404f811e0134027802b00a601641098089014609342ad800b004e197435b86590d160c640938a2309060cb460185ef017d028e290824b044e036c60280ad07d61b1a044c213052d013e167804f04e101be15b8078809f013c5348053005601341db80f90de602ac1c080558c9e1944253404f805601340d58a68805f058c2348c15044e193423c81e700de363a007c0db19d6003c02a847b1b1d00ae53e8053009a293404481b501a2093418c84ab000a002c00481ff11a60c0c4a78c73016e196432b865d0d1617cc306802f005604e4099813502a2088434884dd0146013c30b80d883ff001448f8009134a018c14f41b58112014c08f8a68811308dc51f834d009a03ec25081ff05d2293405d81e508f62a0c0da824d009a014c52682cf00aa02220dac3190cbe0c8202acc2501b606d42228ceb00aa0cca0ffc1ff01f608d4534804d149a014c167854f0d7a088c1024235809a128402981630c5e02ec6868a69040a1b64669825719d6003c0c141ff949a153c026805301f629a428986bd040a0f9c1f880c5041d07a64d6818f8002249a0bfc0cb179d014e53e805314e901e616181e107a9014e03c804d0072014c11a807902fe07b4186417f8012063a029c23500f2014c02682cf07e600e40f4800502fd07a611c81e9049a07fc0058a191a1e288a0ffc03903fe09120f4c0390496036c60280ad084a121c201844503d229bc5468727151d08e601c8315063229cc5388387090e29bc28a81e9049a1aac60c8ca10cce088434e841f035d07a628a8c15044e30d435981e903160a9211ac005123e013403c82cf04e206ae25686990356058c3478c871a1a053e20781910d42019a03cc23714ea002403c8053009a053c1a94211801a0b1a0a7c1e5077212842644079829e014c026823900f2002c1868483143e121c1088a2080f3013425582cf02c62fac0998d0d1912091c126823500c6048c6628117008a33ac071807906660d1c0104239829e08e402942458a46) (ReplayFast.packedGroup 6 0x36240e7808f06ca0024076899a811f291453989ad07121b0200cc0191586004c01a801900f3093403c8b370cc626341f280bf1209020e18c81ee80f3004c01a80530d56255c68c81cf00f207ac121407993da29e41178a3d0d1218e427688da803300d4009801901060934047816f1a322b0456781cf09220e1c03c868103d6199c34e85410b7a025c618831509fa061204bc0091379023e5608acf1a1e0c645654079839e01e2041c019006a014c4f38a33146a34641c381cf040e289c0f580091331006600980350172020c04780ab0922346412681eb075e034400c8097014a00244a540a587c202fc00488cc812f00244f140199a32079c0f5889f02de343c0528315012e006423286a5008d034624282170e162cea052c3e1039e134c1c38d0f014a1a043e28719062a0c5c33386690d3a189c2a0853f091216f42ec8295077a082427c856b08321a8c357825f0d92194c2b3817d0de102ae00980350106023c055824d07c203445b080ef132202fc48440ef845e0f8418c802700120cf432e83850c1a02a44ef80cb181503461c38d0f0d020c64334862716ba1bc409e89068157282c0558b4913120f8c05f890281571b6c1f1822f0bda2cf2047c0ab02de124468c824d039e023c1f080c901de01e61f083871a1e1a0418a86670d3a15041848078811f1c0411481a1011e18e2055c0ab049a0f8406480d101df2be44bb80bf11d50346687831915e903263618b6d0cda10442e240ab941602ac22d8aeb15d20c4c57640ab8d86023e336814d070e306436d4083806a004c0298d19039e020c0f5808e8107093404183ab06a1020e51d8a7314e20e1c1034035806a056c055406d9b12002424484851376020c4dc4035815600d40368d89003901b601a84910e0e05bc68c83d70156004c03680c902e2079c28c8142806b00d439f80aa806b02ac01a8177003900d605580350039024600489d2806b024406d8013015603bc06882fd03c6045401a804103860842077c15d0615034606d828b0192054406883e9180e046c2b6863e8193036c145811901920472076c3df0d122f6c31c82d116e1035e00489c081a3073c01a83d3091603446548ad515be1c9c56d40d196162ca45938319070e0cda055ca75015628c2057c315008902ae02980ab1a3207ac0f381ed092205bc1eb889f0a5e155c24d8081032a065c07780408157014c00980ae80db12440b783d7113e346438380c900da07ec0b88331054602aa064c0db006a01040e18019058d02be057852f0106155a057cd19039e2a041c38a8306a22f6c534401380fe024c03f80550e7e01fc02a815b015e004c03f805503da122c58e8a0106a20f8c004822b0d86183c33680a91832032c1c28441079902fe09e8642815f01fc049807f015e1cfc02a40af80fe015410e807f00aa102c03f805502b60e1c03f80550026122c58e82d9140102b60d9831e813b08bc2d340998c02122c2428a031646072c263401380fe004c049c73b0111004e009809300fe007402a409383da02460f582fc810305c428c401380fe004c0408b3080ff124403f408180aa004c10e407f865605bc6144013801a004c39d404f8d9a052409080208073172c0334013801a004c00ec48b009d004e00684d301b600e41fc83ef02ee0bf40f181f1003a1d54107809300260b1c1338ccf0a76050a03cc485030a2d6c5798b8116b101b661f8048809f00244e3403b84f216da01cc0b50a1202bc17d827708f20a2412a4035816a0b24057401d84aa175a009c0c904e602b2006c00d002a134c0278a5c801b29d4269803b001a00e4269801d0abe134c00e80bf011200ec009824d00da052c24b82e9049a134c48b831b0b2a0e1407a8d8702f60ce46058451133a19fc1c58a54801b29d4006855f00f10036269803b001a01e401a8a69149a256446e800706e20c0c4d2826904fa093203cca1d09a6022401d800d0a3e1c7201ac4d3001a017450e84d30076022400684a90a3e2ee2009c01d017e0034044803b14d2004c0f4807f00f20f8c25680cd037a054418a8035013225044d5899d180630346bc407f895a25344f289e9132603340de837102a20c540f689f30d9630346014013943a03340f58563002613ca03cc2f31225007605f800d011200ec06b824d0d560074534812900f201fc2498a8103b2269203fc07f0a36089203fc0d10e261d2a03cc09d08f211ec0408221047e01e406080fa80f3078403c809100fe0c140bf409d8a5e052c38981b6810304dc09a81af035a059c0f0809c803b02fc01d8089001a035c126808101da287424b81631b1e308c5fa81e7003a103a076ca1d02c611ba040ca19092e020206bc4ad064e03b205fc03b001a14bc05f87130aad034608881d9097502fe23c847b08d102de12584ff08f6106a04cc001123d020652484830a8a1c4c535400d801a29d2036ca2501a2035c489400d80da02fc03680890076003404c8a3105d21aac12680f1016e08bc0408493087a18442f48261129e2e0c46940f1825203c4040c22f0272288c068808081e3124c274843d132e17a41304099801a01b4518812d011200ec04c849309d203c44d04099943a2a0c04c89ef02730a44540409987a61aac1f18cb913d2127c36b400d8132003451a83df12a228a46bc86690cb618f446a400d80da04b400640b7800e)))) (q (q (ReplayFast.packedGroup 6 0x3ec00980110aea026a009c0110026057c01f80750066005c0fe4033802600fc0af8032807f004c2978011007e005c028c73714b900fe009801102be015401f848b02c62e6c56b403f8022004c297801702be058c02a8c890912027c58c82b100c6277200bc4ab17d6058c5cd84eb08f6091c68681e50b56048c08b805b04c5004e009801700a600fc0084017802e01d40088053002601440fe405380a6004c61c801080a700cc00bc0110026005c029803f8922147c64c4017802600fc00b801100a6014439b4053807e1d1400b403f8026004402984910a3e326401f40538026005c008803f0286014624e81ed0a3e14cc02b85ab091a14d40d285ca807f005c25a801303da005c02883c5007e0044299815d0d4e193c1268195015e0e1c2ca8c3680a3004400985330b9a05745e380610d25005e52e80550922004400984d500a9004e02980510026122c6218b0f002e07f2029c01314e90146009807a80671aec03a401789220f24008401386a200d400b801300660934064815a806714bc00880330052004c29780170286004402b836d0b56144410e840b06320e1c2c68009066e199c33783cd07a61a7431d80db0b6a2e340284013802e004c07f4051833a14fc0d8845c807f1214028403b8166074c05a4017802614bc0298011146234640e784a3113e12440b780170a2e07cc6c4840d0b8e106427e85af062a164411e824d0d060d9200bcd19039e1244014824d0452068431c8b6d0c1e29a41f086c105da029c1c380170d0900a60b7889f185612440b780a4802f00a4471401380fe01ec1a880130e76004c245803b002600443aa84950952050c205897900ae0e1c0d9836d04760cfc1bf83cb17be336400b403b8076004401f8755002500ee01d801300221d542588c850912122c4bd861d040223ca01fcc85028900ee008801301561c1c2548401087200fc05480dd07ae151c28b80730076165a055c4890eaa321404f40a9887200fc052c0db187d027e2458a04802701fc0094099801a294204bc00d151502462628334811f0c0c5d6407b8e7e01d60298a5a8087087402a4041828615543aa401380a62972008c011005e004c0b180cd006d00be0b1802f0426010423c8beb0266343411f814e8083084c01781631846363c1eb81e7031203f4033847d046606b413d8130802700440af8089008201e4009824d0062142c10f850b0e22142c02187328063058c23c803117d5010e61181cf036606742428639165e2d5459c8b6d004d01060208013165a00244eb40138022057c044801302be0872020c01104620102009c00d0022004c03d808f0122004400680750086142c04c8744812302441dc816308f22fac68682570532038422a40918a161d52047c00d09162c7203dc0ff00f3058c25680d50063343412b8183053a30aa009c00d0022004c1748041006201d60f284a1090a1d14028c00913b100c6009803100220ba4020820d008711e45f5822100862ccc00489de80870f7c3938d7513a100c6008801305d2010459a800913c1004e00680110062004c0f284a1186d004e008801300620104006820d08f22fac110814d16562b9c09589d28083058c0af8c2501b60de4020834b0666111406c4031801a00441188017803a1cea009c00d0026172424580091601004e00882310db50046009807b002610dc03c808f00860044126801712da07b424b803107c202441178457087a04f430885e9015232bc065815108de231c0e889490716304c2ca40319312261c4c585bf07c60a3407c815108de251200bc013011e010c008807902b6042412681ed086e125c018801707c2026c1178457087a04fc09d86110bd202a40538caf02a20a4c2378489012e055c31886bf00a215fc5c986b906e219b44e480750d01025e24b843d0bd232bc0a880cb045e074404b80750daa13642ca4097809210ec4e6401783da1b6c1f180bf002e274c48180f91201005e11783e303da125c23781eb0b1205440ae83d5195e18a424486b7168e30445a240118026023c03c8017008607b424b898501220f7c04b870f0716004204bc0e5128d005e047801300f210dc04b81ed092e026c04f8017014a0e141c580f5164a0c541b88c4c814b0f7c008cd1700220cf200bc1ed012e102c1ef8497071610d468b81cf0a4a005c279409f81ca0f3204dc48b034d025e02180fe811f004c04780368123122c4bf408f802601e424b82dd0ea9010e021809a80f3004c21b806d801a29f2009c013006b1cec52e401984561a2431c863516da189c35a82ef05da0c5425f833514bd004e0098035003207b4126806d00f228bc55f896b158e2ab4056863916da002401389b51b122b1203cc01300da00d403c406d806a004c00c824d03da023c048806d092a2b44560809712de25a4073850f07d9025e04b8639015a0bd204bcb6d0cda1044607409180a628d45138d191b12073c10d8998811f00640f680350026093404780971b12027c04880c9014a00244a140a587c602fc00488ca813f027c06480d6813f00244ea4097802600d400c81ed011e093404b80a50192027c4ba83190012329c1ed8942813f0f8c0f680bf001223a446583190aa2027a052c98507c602fc47f40978db607b40648af70ae219842f4831907c2035c04f815117160b5c173408f83da125412680531a32) (q (ReplayFast.packedGroup 6 0x6403a805b02b50006248801b02de0f5c68c800101ee079c38380808033016c36f81848003005400c801b000201a44944019849a016c00a805f00761b7c2488d19002e003c0e781bb0032122c5698afd09ea2aba00cc05b002a28e452c8a2b0032299203ac05b002a01da01dc075091600ea03bca11001628aa01dc35900760fec009403b86b200ea03ac01500ea18b44d74075802a01d2038ca1500f628a2036c0150bc20162035c2c501d1018602d870880bf017c030804d00b6005403d8abc80c3017c005830d0012190202fcd19113e05bc371405b80b600b402ec01500c2310202bc4a100d50076036801d00be015c042802c80af00b4256805d002a03ac04b83510366122c25c821d0e7e23c458e81d518c618cc31c869d0c1e001c03b83550aca0e1402b8a0080bf1d24016405b801600b200ec32f0039013e0f381ae805f0d9c2f0864a805b10bc00d8011005e013c00a84a1011e00b43a140038a260dec29b83c306cd0006001800080af003c0c3404d802a2a8200cc3e5003100fe0cd800d02b5008e2f1808b0d29004e01f8015142d001601180050026167c01b40138142015a002c0130aea00140268aa0800b001402bc013085d00160838055000a321418840138022004c02f4023893a008c3438bdd041610c42e680a5012a029c13d8bc10326073402d807100ad029e26784cb069e341a052c49d0d0e2f74105851f049e36042cb85af0399008e28f824f03b60ffc011859681470fd406f80b4804f009c5b786f08143041c01e409f80fe006a04dc09b002212442ae409b8036362400740998416085204bc421064e32e405b82d50186101a035c0c1026e1aa40d6404f80360794017800e80471474011826d06d1008e28e8369189e09bc01140218022148400d847307ce0fc41078705078201fc178847f009e09d40358020809f1b742668283009d023e00b802f003501ee0cd800c800b00142478090809b29740838b34800b12442174001800a00044d8402d805a104c0088495009a005400b8744805b003c217402b82f22c5a006c00d09162b5c26f8091001a023c478802b020e1d5458e8b1700f6127c65c80eb07a625e425c80bf000e280401683cc80f72c1409e802b162e2df43158b6d020e2c741ef82ef062a19b44bc807b000e345c12683cd070a0aec16d402b891e00aa047c091017a003651f8091001a00960bc806c801b024404d808f06220264006801d11c229b40128483012e2a143098c84811f026c048809f091e023c2a2870b0c41023e01e8c33070a123c2a9870b0906237c26a808f1511027e048848f036e1c2c297409b8122005453a40918122122c620402d82a604f45be86250c561a2c2fa8c03062a30d417c804b05fe00b2043cd43035e021c60380e104b102460058afa811b083c1f38404810b002c39d407d8016291a03dc3e5017d00ee005803a80f3127c0584075801613ea039c073002a178431140738d2a09bc031402586060dc437d802480e3141421340698016001c3014063802a049202dc49d0bbd016600a85ba80a711b4211404d8176006a01fc0111435005e00b801a801f003c00d40118022006a01ec91f0006006c50e403b800e00ce4d18015133d006e01d8033003e006c0008a4d0c0a07ac0b680a1089d00ee00f891e8067007c53e801f001900c600a8b2a803f122c4978005125e007c248801b0057050c3858754803f1cec3aa802b024e007c00083cc8057006c0ad84970e26050a00fc0a30037006c48f848b125e006e002801b14ba006c006850d006d006e39d835109ae007c00d802b02f20872015c48b013608ac294862916e635844bc401b89ae00ac00d80fe8057056c00a873f090a05e403880310916125c0678323063a03340ac816102f22c7c000802b139100c62458497019e0c540668151021207e4020852f081600f4500822d07c619e2015c41d04d601a436280670b66051a014c6df07490076006895c802f0024008800f010a0f3402a800f00220234297400f8052003c00e815f005614bc00b8142803b0d4400e802980520184008402980b2004200ec011001e004c0078033003a0044014824d009a122c01886c302b500c618c8b6d05de0f4c62781bf0a5d00a600a8c6f18ee0ffc171803b077e0ec40fb823d0dcd007610e804c801f0d44008803f00c200a401f80330062057c008801505d2003c00e4031802200cc1748031041a1ca42758c2301c601f423e8d0a805300a40298011030a1b7c0e440298066014c68c81cf092200fc0088029049a1b0c11481a116da18d431386b50a5e1b7c02d848916bd014e01f801100a6018600a873a80a700fc0ad8033007e0044245821d163a102c18c808300120dbc12680f3079900fe008801500a6057c01f405381f600cc00880531a321b7c0e78029049a11840d086390c6a2db431386b503921244541805b87ca0242029c011002a00fa019c52f00a6004401986df0dc900ce29780530022005407f803280a7004408f805309120d4400880530816016c03c801100b6050c245849f00fe004400a851307b211fc1028afb163a2c5c1f383f10256083c06283cc80b7122c24f801502821b6423f85130e6e00244e540538022005403f803f80562972019c02b14b1004e2488c5280230044019849d0026125c35880130022125c12e80368067) (ReplayFast.packedGroup 5 0x1402d801b0a42127c00f8473005e001c01080c700060f1c0e08012807f0c4401d86df0086000201dc017006201ec2174033802e1484002806d050d00be15b82bd04b235ea011c0170a4236440074015802e1484002805b002a19c46a18c970b9616e40a4803304b20a6c23c8cdf0bc6008c0178021009100c603080308073005c290800500b607ac2ae82651a86172c0438149073a337c01d853100a619f2018c05b1565000602e80008033077c1ea4001809a000400c82e90062005c33880d3000a016c0f3825904f2148413280f704c600fa000c017002a00040e080508003013400c82e9002e005401c8001012500e6018801701ee001402d8023008a2f0c00d86cd029200e40ae82b90326193c03586dd008e0f4402c404580620064174803a807f005c0028072807700fc248803a807f006c0028017004614842ae81dd1a9a00e40f380130832019c03584d1032a011c5fb86068077001400b80230a4211e466f8ce5099e141c5fb830e8073006c08c8d4d002500c600b8521000a016c014801b00620b0c15e854d03be0f540a4889f0b7219c40118cde8063005c290801905d2003c6c881c1002a0142007c0170a42006c018802901ee019c009800f01a60c2c019c2c519a6018a007c0170036172c290803101ee068c1c780a307d600cc44f811908f2003c022819103321b3c266400f802e001400a8ce30666003c1a2830719cd00ce00280170036172c07b81a3014634a429080310052016c00a8113178610640ca80450066320c1994033802e001400a800f068a339c2f184d0806300a413281eb01b602646a18038805309040274019803200c400fc079002d006600c8015141100660188019003e00f400f801500fe022200fc017002a007c1ca808d006600a42d84033893e005c00f847307a6001404f839501ee005402d806500420f1c17c834102a20bfc0258033027a2edc16b403391fa23ec04e88f8802f005c00a8afb002e00542fd4029818e0c4200bc00b002d006602d80151579003e23382ac800b00540028019001e01f450a4019820e0014217400f8916003c00a8c40801f122c50e8005893a34d40078bc70032124401482bf0066048c0024033823e147413a81910fe62fdc3674005800a003c5e3801b00520574327840e8053003c299831080331cb40074017802e10ba009c15d02d6019a003c3f101190006000809b085e000404d800700b600fc038400780c2000403d809b085d0006003801900f600042174007802a0d6401d805f0066291c00380290025017e245803b002a270c242800715fa1b7c54b403b802e00ec004800b0c8100ee00b830c8033))) (q (ReplayFast.packedGroup 3 0x10bc0008010800b00040028011143900160488025000601ec01b4003800a161c016800b006a000c01b40058b0e00b4002847b062214bc003805700de0fda003c587005a1d2401e40058b0e0c44389852e800705e400e40018a5e0004188803b0dbe01542458017007603dc001800f049a00fc0188001000a001c47788f7010623d2003c01700760c44001800f049a00fc36f800100aa00c4002813d000e04bc00489cf004e2712003c007001f00ec18880170a4200a400782c30031003e001803b0622005c00781c10045001e1888c2f0076000c00b801b0dbe03dc01c80150066079c08a806b0091000e00b803b0622) (q (ReplayFast.packedGroup 2 0x2c0098034800b001c0028009000600040078015001600d40ce8105006e2df401540158006000400780090022002c01a86250c3e043c0a98013805600da008c001000a000c003810d021604040818636801f122c002400d80020024002800b006a124c02080368013000403d8002800f000400680028003) (ReplayFast.packedGroup 1 0xe0004006800303aa12e2001c001000600240078011000a18cc30f810f02a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21275 : (runProg 6 (evenMask 217) (s21275,get4 s21275 0) p21275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h52 h66 h68 h98 h116
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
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
  have u70 := (R u68 (R u66 (R u65 Z62 65) 66) 68)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have good : Claims4 f s21275 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R (R (R Z6078 u52 52) u70 70) u116 116),(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1412,(R (R (R Z7447 u52 52) u98 98) u116 116),Z1412,Z1412⟩,Z2341,Z3418⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z6458,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1559 96),(R (R (R Z7555 u52 52) u82 82) u116 116),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u50 (R u49 Z2527 49) 50),Z3760⟩,⟨⟨(R u50 Z896 50),(R Z7012 u70 70),(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1930,(R Z7740 u98 98),Z1930,Z1930⟩,(R Z2865 u52 52),Z4910⟩,⟨⟨(R u32 Z1215 32),(R (R (R Z7259 u52 52) u74 74) u116 116),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R Z2185 u74 74),(R (R Z3131 u53 53) u57 57),Z5242⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z6162,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨Z1466,(R Z7498 u82 82),Z1466,Z1466⟩,(R u112 Z2376 112),Z3510⟩,⟨⟨Z634,(R Z6550 u98 98),Z634,Z634⟩,⟨(R u96 Z1603 96),(R (R Z7599 u52 52) u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u113 Z2714 113),Z3856⟩,⟨⟨(R u68 Z1021 68),(R Z7090 u82 82),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z2010,(R Z7761 u98 98),Z2010,Z2010⟩,(R u113 Z2939 113),Z5060⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7312 u82 82),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,Z2230,Z3179,Z5293⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z6258,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1504,(R Z7519 u82 82),Z1504,Z1504⟩,(R u48 Z2411 48),Z3572⟩,⟨⟨Z681,(R (R Z6891 u70 70) u98 98),Z681,Z681⟩,⟨(R u96 Z1650 96),(R (R Z7661 u52 52) u116 116),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2774,Z3875⟩,⟨⟨Z1105,(R (R Z7174 u74 74) u82 82),Z1105,Z1105⟩,⟨(R u48 Z2045 48),(R (R Z7806 u52 52) u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R Z3025 u51 51) u57 57),Z5104⟩,⟨⟨Z1340,Z7352,Z1340,Z1340⟩,(R u112 Z2273 112),Z3234,Z5554⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),(R Z6366 u82 82),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1520 32),(R Z7536 u82 82),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2471 48),Z3670⟩,⟨⟨Z767,(R (R Z6955 u70 70) u82 82),Z767,Z767⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z7696 u98 98),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,Z2819,Z4763⟩,⟨⟨Z1185,(R (R Z7213 u74 74) u82 82),Z1185,Z1185⟩,⟨Z2110,(R (R Z7842 u52 52) u116 116),Z2110,Z2110⟩,Z3050,Z5147⟩,⟨⟨Z1389,(R (R Z7387 u52 52) u116 116),Z1389,Z1389⟩,Z2313,(R u112 (R u96 Z3300 96) 112),Z5791⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),(R Z6114 u82 82),(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u32 Z1432 32),(R (R Z7455 u52 52) u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2345,Z3441⟩,⟨⟨Z565,Z6482,Z565,Z565⟩,⟨(R u32 Z1574 32),(R Z7560 u82 82),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u50 (R u49 Z2531 49) 50),Z3764⟩,⟨⟨Z936,(R Z7032 u70 70),Z936,Z936⟩,⟨Z1953,(R Z7746 u98 98),Z1953,Z1953⟩,Z2890,Z4928⟩,⟨⟨(R u96 Z1232 96),(R Z7270 u74 74),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2204,Z3146,Z5259⟩⟩,⟨⟨⟨Z267,(R Z6186 u74 74),Z267,Z267⟩,⟨Z1483,(R (R Z7502 u82 82) u98 98),Z1483,Z1483⟩,(R u112 Z2386 112),Z3522⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z6578 u52 52) u116 116),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1607 96),(R (R Z7620 u52 52) u116 116),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u113 Z2724 113),Z3861⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R Z7101 u52 52) u116 116),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2018,(R Z7768 u98 98),Z2018,Z2018⟩,Z2979,Z5065⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R Z7316 u82 82),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,Z2236,Z3184,Z5305⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z6294 u82 82),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1508,(R (R Z7523 u82 82) u98 98),Z1508,Z1508⟩,(R u112 Z2431 112),Z3615⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R (R Z6918 u70 70) u82 82),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u96 Z1658 96),(R (R Z7673 u52 52) u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R Z2781 u114 114),Z3880⟩,⟨⟨(R (R Z1142 u70 70) u82 82),(R Z7184 u74 74),(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,⟨(R u112 Z2064 112),Z7817,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3031,Z5120⟩,⟨⟨(R (R Z1357 u74 74) u82 82),(R Z7358 u98 98),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,(R u112 Z2280 112),Z3249,Z5603⟩⟩,⟨⟨⟨Z518,(R (R (R Z6380 u52 52) u82 82) u116 116),Z518,Z518⟩,⟨(R u32 Z1531 32),(R (R (R Z7540 u52 52) u82 82) u116 116),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2476 112),Z3701⟩,⟨⟨Z773,(R Z6988 u70 70),Z773,Z773⟩,⟨Z1871,Z7708,Z1871,Z1871⟩,Z2827,Z4775⟩,⟨⟨Z1190,(R Z7227 u74 74),Z1190,Z1190⟩,(R (R Z2134 u73 73) u97 97),(R Z3077 u52 52),Z5178⟩,⟨⟨Z1398,(R (R Z7401 u82 82) u98 98),Z1398,Z1398⟩,Z2327,Z3328,(R Z5887 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z180 66) 68),(R Z6130 u98 98),(R u68 (R u66 Z180 66) 68),(R u68 (R u66 Z180 66) 68)⟩,⟨(R u96 Z1446 96),(R Z7489 u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2350 48),Z3449⟩,⟨⟨(R u68 Z599 68),Z6498,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u32 Z1579 32),(R Z7566 u82 82),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u113 Z2614 113),Z3824⟩,⟨⟨Z967,Z7059,Z967,Z967⟩,⟨(R Z1974 u70 70),(R Z7751 u98 98),(R Z1974 u70 70),(R Z1974 u70 70)⟩,(R u113 Z2924 113),Z4957⟩,⟨⟨(R u96 Z1241 96),(R Z7288 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2217,Z3153,Z5263⟩⟩,⟨⟨⟨Z300,(R (R (R Z6210 u52 52) u74 74) u116 116),Z300,Z300⟩,⟨Z1488,(R (R (R Z7506 u52 52) u82 82) u116 116),Z1488,Z1488⟩,(R u112 Z2390 112),Z3538⟩,⟨⟨(R Z668 u69 69),(R (R Z6606 u52 52) u116 116),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1631 32),(R Z7644 u98 98),(R u32 Z1631 32),(R u32 Z1631 32)⟩,Z2734,Z3866⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R Z7135 u98 98),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z2023,(R (R Z7783 u52 52) u116 116),Z2023,Z2023⟩,Z2991,Z5069⟩,⟨⟨Z1307,Z7323,Z1307,Z1307⟩,Z2240,Z3202,Z5455⟩⟩,⟨⟨⟨(R Z379 u4 4),Z6314,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1512,(R (R Z7527 u82 82) u98 98),Z1512,Z1512⟩,(R u112 Z2435 112),Z3619⟩,⟨⟨Z737,(R Z6945 u70 70),Z737,Z737⟩,⟨(R u3 Z1783 3),(R (R Z7677 u52 52) u116 116),(R u3 Z1783 3),(R u3 Z1783 3)⟩,(R Z2786 u114 114),Z3886⟩,⟨⟨Z1148,(R (R Z7203 u74 74) u82 82),Z1148,Z1148⟩,⟨(R u112 Z2071 112),(R (R Z7821 u52 52) u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3035,Z5139⟩,⟨⟨Z1371,(R (R Z7364 u52 52) u116 116),Z1371,Z1371⟩,(R u112 Z2287 112),Z3258,Z5720⟩⟩,⟨⟨⟨Z522,(R Z6410 u98 98),Z522,Z522⟩,⟨(R u32 Z1535 32),(R Z7544 u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2481 112),Z3708⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R (R Z6995 u52 52) u70 70) u98 98) u116 116),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1899,Z7713,Z1899,Z1899⟩,Z2831,Z4812⟩,⟨⟨Z1195,(R Z7235 u74 74),Z1195,Z1195⟩,Z2145,(R Z3103 u116 116),Z5186⟩,⟨⟨Z1403,(R Z7406 u82 82),Z1403,Z1403⟩,Z2332,Z3339,(R (R Z6046 u70 70) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),(R (R Z6146 u52 52) u116 116),(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R u96 Z1456 96),(R Z7493 u82 82),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2361 48),Z3465⟩,⟨⟨Z618,(R Z6538 u98 98),Z618,Z618⟩,⟨(R u96 Z1599 96),(R Z7589 u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R Z2626 u116 116),Z3831⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z7086 u82 82),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1989,(R (R (R Z7756 u52 52) u98 98) u116 116),Z1989,Z1989⟩,(R u113 Z2933 113),Z5042⟩,⟨⟨(R u96 Z1247 96),(R Z7308 u82 82),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2224,Z3157,Z5267⟩⟩,⟨⟨⟨Z310,(R Z6230 u74 74),Z310,Z310⟩,⟨Z1500,(R Z7513 u82 82),Z1500,Z1500⟩,(R u48 Z2405 48),Z3560⟩,⟨⟨Z677,(R (R Z6670 u52 52) u116 116),Z677,Z677⟩,⟨(R u96 Z1645 96),(R Z7650 u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2748,Z3871⟩,⟨⟨Z1095,(R (R Z7158 u52 52) u116 116),Z1095,Z1095⟩,⟨Z2027,Z7798,Z2027,Z2027⟩,(R Z2997 u114 114),Z5091⟩,⟨⟨Z1327,Z7338,Z1327,Z1327⟩,(R u48 Z2255 48),Z3208,Z5537⟩⟩,⟨⟨⟨Z471,Z6338,Z471,Z471⟩,⟨Z1516,(R Z7531 u82 82),Z1516,Z1516⟩,(R u48 Z2458 48),Z3663⟩,⟨⟨Z749,(R (R Z6950 u70 70) u82 82),Z749,Z749⟩,⟨Z1808,(R Z7692 u98 98),Z1808,Z1808⟩,Z2807,Z4751⟩,⟨⟨Z1175,(R (R (R (R Z7209 u52 52) u74 74) u82 82) u116 116),Z1175,Z1175⟩,⟨Z2083,(R (R Z7835 u52 52) u116 116),Z2083,Z2083⟩,Z3044,Z5143⟩,⟨⟨Z1380,(R (R Z7383 u52 52) u116 116),Z1380,Z1380⟩,Z2308,(R u48 (R u32 Z3274 32) 48),Z5743⟩⟩,⟨⟨⟨Z544,Z6430,Z544,Z544⟩,⟨(R u96 Z1549 96),(R Z7551 u82 82),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 Z2511 113),Z3724⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7005 u70 70),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1920 u69 69) u97 97),Z7732,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2837,Z4868⟩,⟨⟨Z1199,(R (R (R (R Z7251 u52 52) u74 74) u98 98) u116 116),Z1199,Z1199⟩,Z2162,Z3109,Z5217⟩,⟨⟨Z1408,Z7416,Z1408,Z1408⟩,Z2336,Z3395,(R (R Z6062 u70 70) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R Z6090 u70 70),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u32 Z1419 32),(R Z7448 u98 98),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2342,Z3434⟩,⟨⟨(R Z561 u73 73),Z6462,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1560 96),(R (R (R Z7556 u52 52) u82 82) u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u50 (R u49 Z2528 49) 50),Z3761⟩,⟨⟨(R u50 Z898 50),(R Z7014 u70 70),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1931,(R Z7741 u98 98),Z1931,Z1931⟩,(R Z2866 u52 52),Z4912⟩,⟨⟨(R u32 Z1218 32),(R Z7262 u74 74),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R (R Z2188 u74 74) u98 98),Z3133,Z5247⟩⟩,⟨⟨⟨Z261,Z6166,Z261,Z261⟩,⟨Z1474,(R Z7499 u82 82),Z1474,Z1474⟩,(R u112 Z2377 112),Z3517⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z6558 u98 98),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1604 96),Z7605,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2718 113),Z3858⟩,⟨⟨(R u68 Z1023 68),(R Z7091 u82 82),(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z2014,(R Z7762 u98 98),Z2014,Z2014⟩,Z2946,Z5061⟩,⟨⟨Z1281,(R Z7313 u82 82),Z1281,Z1281⟩,Z2231,Z3180,Z5298⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z6270 u52 52) u116 116),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1505,(R Z7520 u82 82),Z1505,Z1505⟩,(R u112 Z2428 112),Z3589⟩,⟨⟨Z697,(R (R (R Z6895 u52 52) u70 70) u116 116),Z697,Z697⟩,⟨(R u96 Z1652 96),(R (R Z7667 u52 52) u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2775,Z3876⟩,⟨⟨Z1119,(R Z7177 u74 74),Z1119,Z1119⟩,⟨(R u48 Z2050 48),(R (R Z7807 u52 52) u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3026,Z5106⟩,⟨⟨(R (R Z1354 u74 74) u82 82),(R Z7353 u98 98),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,(R u112 Z2274 112),Z3235,Z5561⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),(R Z6370 u82 82),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1521 32),(R Z7537 u82 82),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2472 112),Z3672⟩,⟨⟨Z768,(R (R Z6957 u70 70) u82 82),Z768,Z768⟩,⟨(R u68 Z1851 68),(R (R Z7699 u52 52) u116 116),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2821,Z4767⟩,⟨⟨Z1186,(R (R Z7214 u74 74) u82 82),Z1186,Z1186⟩,Z2121,Z3051,Z5157⟩,⟨⟨Z1394,Z7397,Z1394,Z1394⟩,Z2314,(R u112 (R u96 Z3306 96) 112),Z5795⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z6118,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u96 Z1440 96),(R (R Z7462 u52 52) u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2346,Z3445⟩,⟨⟨Z588,Z6486,Z588,Z588⟩,⟨(R u32 Z1575 32),(R Z7563 u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u50 (R u49 Z2532 49) 50),Z3820⟩,⟨⟨(R u3 Z942 3),(R (R Z7039 u74 74) u82 82),(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1958,(R Z7747 u98 98),Z1958,Z1958⟩,(R Z2891 u116 116),Z4930⟩,⟨⟨(R u96 Z1235 96),(R Z7271 u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2205,Z3147,Z5260⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R Z6188 u74 74),(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1484,(R Z7503 u82 82),Z1484,Z1484⟩,(R u112 Z2387 112),Z3524⟩,⟨⟨Z660,Z6582,Z660,Z660⟩,⟨(R u96 Z1608 96),(R Z7633 u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u113 Z2725 113),Z3862⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R Z7112 u52 52) u116 116),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z2019,(R (R Z7770 u52 52) u116 116),Z2019,Z2019⟩,Z2984,Z5066⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R Z7318 u82 82),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,Z2237,Z3189,Z5306⟩⟩,⟨⟨⟨Z353,Z6298,Z353,Z353⟩,⟨Z1509,(R (R Z7524 u82 82) u98 98),Z1509,Z1509⟩,(R u112 Z2432 112),Z3616⟩,⟨⟨Z724,(R Z6921 u70 70),Z724,Z724⟩,⟨(R u50 Z1724 50),(R (R Z7674 u52 52) u116 116),(R u50 Z1724 50),(R u50 Z1724 50)⟩,(R Z2782 u114 114),Z3881⟩,⟨⟨(R Z1143 u82 82),(R Z7186 u74 74),(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨(R u112 Z2065 112),(R (R Z7818 u52 52) u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3032,Z5122⟩,⟨⟨(R (R Z1358 u74 74) u82 82),(R Z7359 u98 98),(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,(R u112 Z2281 112),Z3250,Z5658⟩⟩,⟨⟨⟨Z519,(R Z6390 u82 82),Z519,Z519⟩,⟨(R u32 Z1532 32),(R Z7541 u82 82),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2477 112),Z3703⟩,⟨⟨Z774,(R Z6990 u70 70),Z774,Z774⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7710,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z2828,Z4779⟩,⟨⟨Z1191,(R Z7231 u74 74),Z1191,Z1191⟩,(R (R Z2135 u73 73) u97 97),(R Z3078 u52 52),Z5183⟩,⟨⟨Z1400,(R Z7403 u82 82),Z1400,Z1400⟩,Z2328,Z3333,Z5951⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z181 66) 68),Z6134,(R u68 (R u66 Z181 66) 68),(R u68 (R u66 Z181 66) 68)⟩,⟨(R u96 Z1450 96),(R Z7490 u82 82),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2351 48),Z3452⟩,⟨⟨(R u68 Z600 68),(R (R Z6510 u52 52) u116 116),(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u32 Z1580 32),(R (R Z7572 u52 52) u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u113 Z2615 113),Z3825⟩,⟨⟨Z971,(R Z7082 u82 82),Z971,Z971⟩,⟨(R (R Z1976 u70 70) u98 98),(R Z7753 u98 98),(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,(R u113 Z2927 113),Z4993⟩,⟨⟨(R u96 Z1242 96),(R Z7293 u82 82),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2218,Z3154,Z5264⟩⟩,⟨⟨⟨(R u3 Z305 3),(R Z6214 u74 74),(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1497,(R Z7510 u82 82),Z1497,Z1497⟩,(R u48 Z2402 48),Z3555⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z6630 u52 52) u116 116),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1642 32),(R (R (R Z7646 u52 52) u98 98) u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u50 Z2745 50),Z3868⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R (R Z7146 u52 52) u116 116),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z2024,(R (R Z7785 u52 52) u116 116),Z2024,Z2024⟩,(R Z2993 u114 114),Z5070⟩,⟨⟨Z1315,(R (R Z7326 u52 52) u116 116),Z1315,Z1315⟩,Z2241,Z3204,Z5459⟩⟩,⟨⟨⟨(R u68 Z385 68),(R (R Z6326 u52 52) u116 116),(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1513,(R (R Z7528 u82 82) u98 98),Z1513,Z1513⟩,(R u112 Z2436 112),Z3620⟩,⟨⟨Z738,(R (R Z6946 u70 70) u82 82),Z738,Z738⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7688 u98 98),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2787,Z4733⟩,⟨⟨Z1161,(R (R (R Z7205 u74 74) u82 82) u98 98),Z1161,Z1161⟩,⟨(R u112 Z2073 112),Z7823,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3037,Z5140⟩,⟨⟨Z1374,(R (R Z7371 u52 52) u116 116),Z1374,Z1374⟩,Z2295,Z3260,Z5727⟩⟩,⟨⟨⟨(R u3 Z529 3),Z6414,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u96 Z1546 96),(R Z7545 u82 82),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2483 112),Z3710⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6998 u70 70) u98 98),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1900,(R (R Z7718 u52 52) u116 116),Z1900,Z1900⟩,Z2832,Z4817⟩,⟨⟨Z1196,(R Z7239 u74 74),Z1196,Z1196⟩,Z2146,(R Z3104 u116 116),Z5203⟩,⟨⟨Z1404,(R Z7409 u82 82),Z1404,Z1404⟩,Z2333,Z3372,(R (R Z6048 u70 70) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z6150,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u96 Z1457 96),(R Z7494 u82 82),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2362 48),Z3467⟩,⟨⟨Z621,(R Z6542 u98 98),Z621,Z621⟩,⟨(R u96 Z1600 96),(R Z7590 u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2708 113),Z3832⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z7087 u82 82),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1993,(R (R (R Z7757 u52 52) u98 98) u116 116),Z1993,Z1993⟩,(R u113 Z2934 113),Z5050⟩,⟨⟨Z1254,(R Z7309 u82 82),Z1254,Z1254⟩,Z2226,Z3158,Z5277⟩⟩,⟨⟨⟨Z320,Z6242,Z320,Z320⟩,⟨Z1501,(R Z7514 u82 82),Z1501,Z1501⟩,(R u48 Z2407 48),Z3561⟩,⟨⟨Z678,Z6686,Z678,Z678⟩,⟨(R u96 Z1646 96),(R Z7651 u98 98),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2749,Z3872⟩,⟨⟨Z1096,(R (R Z7160 u52 52) u116 116),Z1096,Z1096⟩,⟨Z2028,(R (R Z7803 u52 52) u116 116),Z2028,Z2028⟩,(R Z2998 u114 114),Z5097⟩,⟨⟨Z1330,Z7340,Z1330,Z1330⟩,(R u48 Z2260 48),Z3210,Z5540⟩⟩,⟨⟨⟨Z472,Z6346,Z472,Z472⟩,⟨Z1517,(R Z7532 u82 82),Z1517,Z1517⟩,(R u48 Z2461 48),Z3665⟩,⟨⟨Z761,(R (R Z6952 u70 70) u82 82),Z761,Z761⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z7693 u98 98),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,(R (R Z2810 u51 51) u53 53),Z4754⟩,⟨⟨Z1177,(R (R Z7210 u74 74) u82 82),Z1177,Z1177⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7836 u52 52) u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3045,Z5144⟩,⟨⟨Z1383,(R (R Z7384 u52 52) u116 116),Z1383,Z1383⟩,Z2310,(R u48 (R u32 Z3280 32) 48),Z5744⟩⟩,⟨⟨⟨Z545,Z6438,Z545,Z545⟩,⟨(R u96 Z1556 96),(R (R (R Z7552 u52 52) u82 82) u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2512 113),Z3756⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7007 u70 70),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R (R Z7735 u52 52) u98 98) u116 116),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z2838,Z4878⟩,⟨⟨Z1200,(R (R Z7254 u74 74) u98 98),Z1200,Z1200⟩,Z2165,Z3115,Z5230⟩,⟨⟨Z1409,Z7422,Z1409,Z1409⟩,Z2338,Z3397,(R (R Z6064 u70 70) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R Z6098 u70 70),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u32 Z1425 32),(R Z7450 u98 98),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2343,Z3437⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z6470 u52 52) u116 116),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1561 96),(R Z7557 u82 82),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u50 (R u49 Z2529 49) 50),Z3762⟩,⟨⟨(R u50 Z901 50),(R (R (R Z7016 u52 52) u70 70) u116 116),(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1943,(R (R (R Z7742 u52 52) u98 98) u116 116),Z1943,Z1943⟩,Z2870,Z4916⟩,⟨⟨(R u32 Z1221 32),(R (R (R Z7266 u52 52) u74 74) u116 116),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2189,Z3141,Z5249⟩⟩,⟨⟨⟨Z262,(R Z6182 u74 74),Z262,Z262⟩,⟨Z1476,(R Z7500 u82 82),Z1476,Z1476⟩,(R u112 Z2378 112),Z3519⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z6566 u98 98),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1605 96),Z7611,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u113 Z2719 113),Z3859⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R Z7093 u82 82),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z2015,(R Z7764 u98 98),Z2015,Z2015⟩,Z2959,Z5062⟩,⟨⟨Z1284,(R (R (R Z7314 u52 52) u82 82) u116 116),Z1284,Z1284⟩,Z2232,Z3181,Z5303⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z6272 u52 52) u116 116),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1506,(R Z7521 u82 82),Z1506,Z1506⟩,(R u112 Z2429 112),Z3613⟩,⟨⟨Z707,(R (R (R (R Z6911 u52 52) u70 70) u74 74) u116 116),Z707,Z707⟩,⟨(R u96 Z1653 96),Z7669,(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2776,Z3878⟩,⟨⟨Z1125,(R Z7180 u74 74),Z1125,Z1125⟩,⟨(R u112 Z2058 112),Z7812,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3028,Z5107⟩,⟨⟨(R Z1355 u82 82),(R Z7354 u98 98),(R Z1355 u82 82),(R Z1355 u82 82)⟩,(R u112 Z2275 112),Z3236,Z5572⟩⟩,⟨⟨⟨Z512,(R Z6374 u82 82),Z512,Z512⟩,⟨(R u32 Z1522 32),(R Z7538 u82 82),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2473 112),Z3697⟩,⟨⟨Z771,(R (R Z6982 u70 70) u98 98),Z771,Z771⟩,⟨(R u68 Z1853 68),Z7702,(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2822,Z4769⟩,⟨⟨Z1187,(R (R Z7217 u74 74) u98 98),Z1187,Z1187⟩,(R (R Z2131 u73 73) u97 97),Z3052,Z5160⟩,⟨⟨Z1395,(R Z7398 u82 82),Z1395,Z1395⟩,Z2315,(R u112 (R u96 Z3309 96) 112),Z5810⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z178 66) 68),Z6122,(R u68 (R u66 Z178 66) 68),(R u68 (R u66 Z178 66) 68)⟩,⟨(R u96 Z1444 96),(R (R Z7468 u52 52) u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2347,Z3446⟩,⟨⟨(R Z590 u4 4),Z6490,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u32 Z1576 32),(R Z7564 u82 82),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u113 Z2612 113),Z3822⟩,⟨⟨(R u3 Z944 3),(R Z7054 u82 82),(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R Z1971 u98 98),(R (R (R Z7748 u52 52) u98 98) u116 116),(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R Z2892 u116 116),Z4932⟩,⟨⟨(R u96 Z1236 96),(R (R (R Z7272 u52 52) u74 74) u116 116),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2209,Z3150,Z5261⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z6194 u74 74) u98 98),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1485,(R Z7504 u82 82),Z1485,Z1485⟩,(R u112 Z2388 112),Z3525⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z6598,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1628 32),Z7636,(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u113 Z2726 113),Z3863⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z7130 u98 98),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z2021,(R (R Z7776 u52 52) u116 116),Z2021,Z2021⟩,Z2985,Z5067⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R Z7319 u82 82),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,Z2238,Z3192,Z5368⟩⟩,⟨⟨⟨Z377,Z6302,Z377,Z377⟩,⟨Z1510,(R (R (R (R Z7525 u52 52) u82 82) u98 98) u116 116),Z1510,Z1510⟩,(R u112 Z2433 112),Z3617⟩,⟨⟨Z735,(R Z6930 u70 70),Z735,Z735⟩,⟨(R u50 Z1729 50),(R (R Z7675 u52 52) u116 116),(R u50 Z1729 50),(R u50 Z1729 50)⟩,(R Z2783 u114 114),Z3882⟩,⟨⟨(R Z1145 u70 70),(R (R Z7188 u74 74) u82 82),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u112 Z2067 112),(R (R Z7819 u52 52) u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3033,Z5127⟩,⟨⟨(R (R Z1359 u74 74) u82 82),(R Z7360 u98 98),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,(R u112 Z2285 112),Z3251,Z5675⟩⟩,⟨⟨⟨(R u3 Z520 3),(R Z6398 u82 82),(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u32 Z1533 32),(R Z7542 u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2478 112),Z3704⟩,⟨⟨Z775,(R Z6991 u70 70),Z775,Z775⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7711,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z2829,Z4799⟩,⟨⟨Z1192,(R (R (R Z7232 u52 52) u74 74) u116 116),Z1192,Z1192⟩,Z2136,Z3081,Z5184⟩,⟨⟨Z1401,(R Z7404 u82 82),Z1401,Z1401⟩,Z2329,Z3335,(R Z6030 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z182 66) 68),Z6138,(R u68 (R u66 Z182 66) 68),(R u68 (R u66 Z182 66) 68)⟩,⟨(R u96 Z1451 96),(R (R Z7491 u82 82) u98 98),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2352 48),Z3460⟩,⟨⟨(R u68 Z611 68),Z6522,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u32 Z1581 32),(R (R Z7582 u52 52) u116 116),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u113 Z2616 113),Z3829⟩,⟨⟨Z980,(R Z7083 u82 82),Z980,Z980⟩,⟨Z1977,(R (R (R Z7754 u52 52) u98 98) u116 116),Z1977,Z1977⟩,(R u113 Z2928 113),Z5007⟩,⟨⟨(R u96 Z1244 96),(R (R Z7301 u52 52) u116 116),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2219,Z3155,Z5265⟩⟩,⟨⟨⟨Z308,(R Z6222 u74 74),Z308,Z308⟩,⟨Z1498,(R Z7511 u82 82),Z1498,Z1498⟩,(R u48 Z2403 48),Z3557⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z6658 u52 52) u116 116),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1643 96),(R Z7647 u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u50 Z2746 50),Z3869⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z7150,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z2025,(R (R Z7786 u52 52) u116 116),Z2025,Z2025⟩,(R Z2994 u114 114),Z5071⟩,⟨⟨Z1316,Z7336,Z1316,Z1316⟩,(R u48 Z2243 48),Z3206,Z5473⟩⟩,⟨⟨⟨(R u68 Z386 68),Z6330,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1514,(R (R Z7529 u82 82) u98 98),Z1514,Z1514⟩,(R u112 Z2437 112),Z3644⟩,⟨⟨Z739,(R (R Z6947 u70 70) u82 82),Z739,Z739⟩,⟨Z1796,(R Z7689 u98 98),Z1796,Z1796⟩,Z2795,Z4736⟩,⟨⟨Z1164,(R (R Z7206 u74 74) u82 82),Z1164,Z1164⟩,⟨(R u112 Z2074 112),Z7826,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3042,Z5141⟩,⟨⟨Z1375,Z7376,Z1375,Z1375⟩,Z2304,Z3261,Z5733⟩⟩,⟨⟨⟨(R u3 Z530 3),Z6418,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u96 Z1547 96),(R (R (R Z7546 u52 52) u82 82) u116 116),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2485 112),Z3715⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6999 u70 70) u98 98),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1911,(R (R Z7719 u52 52) u116 116),Z1911,Z1911⟩,Z2833,Z4821⟩,⟨⟨Z1197,(R Z7244 u74 74),Z1197,Z1197⟩,Z2156,Z3105,Z5211⟩,⟨⟨Z1406,(R Z7410 u82 82),Z1406,Z1406⟩,Z2334,Z3378,(R Z6050 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z6154,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R u96 Z1458 96),(R (R (R Z7495 u52 52) u82 82) u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2364 48),Z3488⟩,⟨⟨Z622,(R (R (R Z6546 u52 52) u98 98) u116 116),Z622,Z622⟩,⟨(R u96 Z1601 96),(R (R (R Z7591 u52 52) u98 98) u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u113 Z2712 113),Z3852⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R Z7088 u82 82),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z2004,(R (R (R Z7758 u52 52) u98 98) u116 116),Z2004,Z2004⟩,(R u113 Z2936 113),Z5058⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7310 u82 82) u98 98),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2228,Z3163,Z5280⟩⟩,⟨⟨⟨Z336,Z6246,Z336,Z336⟩,⟨Z1502,(R Z7515 u82 82),Z1502,Z1502⟩,(R u48 Z2408 48),Z3564⟩,⟨⟨Z679,Z6698,Z679,Z679⟩,⟨(R u96 Z1648 96),(R (R Z7654 u52 52) u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u50 Z2753 50),Z3873⟩,⟨⟨Z1101,(R (R Z7161 u52 52) u116 116),Z1101,Z1101⟩,⟨Z2029,(R (R Z7804 u52 52) u116 116),Z2029,Z2029⟩,Z2999,Z5100⟩,⟨⟨Z1333,Z7342,Z1333,Z1333⟩,(R u48 Z2261 48),Z3211,Z5541⟩⟩,⟨⟨⟨Z475,(R Z6350 u82 82),Z475,Z475⟩,⟨Z1518,(R (R (R Z7533 u52 52) u82 82) u116 116),Z1518,Z1518⟩,(R u48 Z2466 48),Z3666⟩,⟨⟨Z764,(R (R (R (R Z6953 u52 52) u70 70) u82 82) u116 116),Z764,Z764⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z7694 u98 98),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,(R (R Z2813 u51 51) u53 53),Z4757⟩,⟨⟨Z1180,(R (R Z7211 u74 74) u82 82),Z1180,Z1180⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7839 u52 52) u116 116),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3048,Z5145⟩,⟨⟨Z1385,(R (R Z7385 u52 52) u116 116),Z1385,Z1385⟩,Z2311,(R u48 (R u32 Z3283 32) 48),Z5745⟩⟩,⟨⟨⟨Z557,Z6446,Z557,Z557⟩,⟨(R u96 Z1557 96),(R (R (R Z7553 u52 52) u82 82) u116 116),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u113 Z2515 113),Z3758⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7008 u70 70),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7736 u98 98),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z2839,Z4904⟩,⟨⟨(R u32 Z1203 32),(R (R Z7255 u74 74) u98 98),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2168,Z3121,Z5236⟩,⟨⟨Z1410,(R Z7424 u98 98),Z1410,Z1410⟩,Z2339,Z3399,(R Z6066 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z6110,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u32 Z1430 32),(R Z7452 u98 98),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2344,Z3439⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z6478,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1573 32),(R Z7559 u82 82),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u50 (R u49 Z2530 49) 50),Z3763⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R (R (R Z7023 u52 52) u70 70) u116 116),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1948,(R Z7745 u98 98),Z1948,Z1948⟩,Z2882,Z4926⟩,⟨⟨(R u96 Z1229 96),(R Z7268 u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2203,Z3145,Z5253⟩⟩,⟨⟨⟨Z263,(R Z6184 u74 74),Z263,Z263⟩,⟨Z1482,(R Z7501 u82 82),Z1482,Z1482⟩,(R u112 Z2385 112),Z3521⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z6570,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1606 96),Z7617,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u113 Z2720 113),Z3860⟩,⟨⟨Z1042,(R Z7094 u82 82),Z1042,Z1042⟩,⟨Z2016,(R Z7765 u98 98),Z2016,Z2016⟩,Z2978,Z5064⟩,⟨⟨Z1293,(R Z7315 u82 82),Z1293,Z1293⟩,Z2235,Z3182,Z5304⟩⟩,⟨⟨⟨(R Z350 u69 69),Z6290,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1507,(R (R Z7522 u82 82) u98 98),Z1507,Z1507⟩,(R u112 Z2430 112),Z3614⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R (R Z6915 u70 70) u74 74),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R u96 Z1655 96),Z7672,(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2780,Z3879⟩,⟨⟨Z1130,(R (R (R Z7182 u52 52) u74 74) u116 116),Z1130,Z1130⟩,⟨(R u112 Z2061 112),Z7815,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3030,Z5116⟩,⟨⟨(R Z1356 u74 74),(R (R (R Z7356 u52 52) u98 98) u116 116),(R Z1356 u74 74),(R Z1356 u74 74)⟩,(R u112 Z2279 112),Z3248,Z5601⟩⟩,⟨⟨⟨(R u3 Z517 3),(R (R (R Z6378 u52 52) u82 82) u116 116),(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u32 Z1523 32),(R Z7539 u82 82),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2474 112),Z3699⟩,⟨⟨Z772,(R (R (R Z6986 u52 52) u70 70) u116 116),Z772,Z772⟩,⟨(R (R Z1865 u98 98) u116 116),(R (R Z7706 u52 52) u116 116),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,Z2823,Z4773⟩,⟨⟨Z1188,(R Z7224 u74 74),Z1188,Z1188⟩,(R (R Z2133 u73 73) u97 97),Z3075,Z5173⟩,⟨⟨Z1397,(R Z7399 u82 82),Z1397,Z1397⟩,Z2326,(R u112 (R u96 Z3310 96) 112),Z5883⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z179 66) 68),Z6126,(R u68 (R u66 Z179 66) 68),(R u68 (R u66 Z179 66) 68)⟩,⟨(R u96 Z1445 96),(R (R Z7474 u52 52) u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2349 48),Z3447⟩,⟨⟨(R Z591 u4 4),(R Z6494 u98 98),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1578 32),(R Z7565 u82 82),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u113 Z2613 113),Z3823⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z7058 u98 98),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1972 u70 70) u98 98),(R Z7749 u98 98),(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,(R u113 Z2921 113),Z4955⟩,⟨⟨(R u96 Z1238 96),(R Z7273 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2212,Z3152,Z5262⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z6202 u74 74),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1486,(R Z7505 u82 82),Z1486,Z1486⟩,(R u112 Z2389 112),Z3531⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z6602,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1629 32),(R Z7643 u98 98),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2731,Z3864⟩,⟨⟨Z1083,(R (R (R Z7131 u52 52) u98 98) u116 116),Z1083,Z1083⟩,⟨Z2022,Z7777,Z2022,Z2022⟩,Z2988,Z5068⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R Z7322 u98 98),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,Z2239,Z3193,Z5422⟩⟩,⟨⟨⟨(R Z378 u4 4),(R Z6310 u98 98),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1511,(R (R Z7526 u82 82) u98 98),Z1511,Z1511⟩,(R u112 Z2434 112),Z3618⟩,⟨⟨Z736,(R Z6935 u70 70),Z736,Z736⟩,⟨Z1765,(R (R Z7676 u52 52) u116 116),Z1765,Z1765⟩,(R Z2785 u114 114),Z3885⟩,⟨⟨(R (R Z1147 u70 70) u82 82),(R (R Z7202 u74 74) u82 82),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R u112 Z2070 112),(R (R Z7820 u52 52) u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3034,Z5133⟩,⟨⟨Z1360,(R Z7361 u98 98),Z1360,Z1360⟩,(R u112 Z2286 112),Z3252,Z5712⟩⟩,⟨⟨⟨(R u3 Z521 3),Z6406,(R u3 Z521 3),(R u3 Z521 3)⟩,⟨(R u32 Z1534 32),(R Z7543 u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2480 112),Z3706⟩,⟨⟨Z777,(R (R Z6993 u70 70) u98 98),Z777,Z777⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z7712 u52 52) u116 116),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2830,Z4805⟩,⟨⟨Z1193,(R Z7234 u74 74),Z1193,Z1193⟩,Z2144,Z3101,Z5185⟩,⟨⟨Z1402,(R (R (R Z7405 u52 52) u82 82) u116 116),Z1402,Z1402⟩,Z2330,Z3337,(R (R Z6034 u70 70) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z183 66) 68),Z6142,(R u68 (R u66 Z183 66) 68),(R u68 (R u66 Z183 66) 68)⟩,⟨(R u96 Z1452 96),(R Z7492 u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2359 48),Z3464⟩,⟨⟨(R Z614 u74 74),(R Z6534 u98 98),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1582 32),(R Z7588 u98 98),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u113 Z2617 113),Z3830⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R (R Z7085 u82 82) u98 98),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1988,(R (R (R Z7755 u52 52) u98 98) u116 116),Z1988,Z1988⟩,(R u113 Z2930 113),Z5024⟩,⟨⟨(R u96 Z1245 96),(R Z7307 u82 82),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2223,Z3156,Z5266⟩⟩,⟨⟨⟨Z309,(R Z6226 u74 74),Z309,Z309⟩,⟨Z1499,(R (R Z7512 u82 82) u98 98),Z1499,Z1499⟩,(R u48 Z2404 48),Z3559⟩,⟨⟨Z676,(R (R Z6662 u52 52) u116 116),Z676,Z676⟩,⟨(R u96 Z1644 96),(R Z7649 u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u50 Z2747 50),Z3870⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z7151,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z2026,(R (R Z7797 u52 52) u116 116),Z2026,Z2026⟩,(R Z2996 u114 114),Z5072⟩,⟨⟨Z1317,(R (R Z7337 u52 52) u116 116),Z1317,Z1317⟩,(R u48 Z2249 48),Z3207,Z5480⟩⟩,⟨⟨⟨(R Z403 u70 70),Z6334,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1515,(R (R Z7530 u82 82) u98 98),Z1515,Z1515⟩,(R u48 Z2457 48),Z3661⟩,⟨⟨Z740,(R (R (R Z6949 u70 70) u82 82) u98 98),Z740,Z740⟩,⟨Z1797,(R (R (R Z7691 u52 52) u98 98) u116 116),Z1797,Z1797⟩,Z2796,Z4742⟩,⟨⟨Z1173,(R (R Z7208 u74 74) u82 82),Z1173,Z1173⟩,⟨(R u112 Z2076 112),(R (R Z7834 u52 52) u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3043,Z5142⟩,⟨⟨Z1376,(R (R Z7377 u52 52) u116 116),Z1376,Z1376⟩,Z2305,Z3262,Z5738⟩⟩,⟨⟨⟨Z531,Z6422,Z531,Z531⟩,⟨(R u96 Z1548 96),(R Z7549 u82 82),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2487 112),Z3719⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7000 u70 70) u98 98),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1919 u69 69) u97 97),Z7729,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2835,Z4854⟩,⟨⟨Z1198,(R Z7246 u74 74),Z1198,Z1198⟩,Z2159,Z3108,Z5213⟩,⟨⟨Z1407,Z7415,Z1407,Z1407⟩,Z2335,Z3394,(R Z6054 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z6158,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1463,(R Z7496 u82 82),Z1463,Z1463⟩,(R u112 Z2375 112),Z3500⟩,⟨⟨Z628,(R (R (R Z6548 u52 52) u98 98) u116 116),Z628,Z628⟩,⟨(R u96 Z1602 96),(R Z7594 u98 98),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u113 Z2713 113),Z3854⟩,⟨⟨(R (R Z1014 u4 4) u52 52),(R (R (R Z7089 u52 52) u82 82) u116 116),(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨Z2007,(R Z7759 u98 98),Z2007,Z2007⟩,(R u113 Z2937 113),Z5059⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7311 u82 82),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,Z2229,Z3165,Z5287⟩⟩,⟨⟨⟨Z346,(R Z6254 u98 98),Z346,Z346⟩,⟨Z1503,(R (R (R Z7516 u52 52) u82 82) u116 116),Z1503,Z1503⟩,(R u48 Z2409 48),Z3566⟩,⟨⟨Z680,(R (R Z6887 u70 70) u82 82),Z680,Z680⟩,⟨(R u96 Z1649 96),Z7660,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2754,Z3874⟩,⟨⟨Z1102,(R (R Z7162 u52 52) u116 116),Z1102,Z1102⟩,⟨(R u48 Z2039 48),(R (R Z7805 u52 52) u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R (R Z3023 u51 51) u57 57),Z5101⟩,⟨⟨Z1337,(R (R Z7347 u52 52) u116 116),Z1337,Z1337⟩,(R u112 Z2269 112),Z3222,Z5551⟩⟩,⟨⟨⟨Z478,(R Z6358 u82 82),Z478,Z478⟩,⟨Z1519,(R Z7534 u82 82),Z1519,Z1519⟩,(R u48 Z2467 48),Z3668⟩,⟨⟨Z765,(R (R Z6954 u70 70) u82 82),Z765,Z765⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z7695 u98 98),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,Z2818,Z4760⟩,⟨⟨Z1181,(R (R Z7212 u74 74) u82 82),Z1181,Z1181⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7841 u52 52) u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3049,Z5146⟩,⟨⟨Z1388,(R (R Z7386 u52 52) u116 116),Z1388,Z1388⟩,Z2312,(R u48 (R u32 Z3284 32) 48),Z5746⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),(R Z6454 u98 98),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1558 96),(R (R (R Z7554 u52 52) u82 82) u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z3759⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z7010 u52 52) u70 70) u116 116),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1924,(R Z7738 u98 98),Z1924,Z1924⟩,Z2864,Z4906⟩,⟨⟨(R u32 Z1209 32),(R (R Z7256 u74 74) u98 98),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R (R Z2184 u74 74) u98 98),(R (R Z3130 u53 53) u57 57),Z5240⟩,⟨⟨Z1411,(R Z7434 u98 98),Z1411,Z1411⟩,Z2340,Z3412,(R Z6070 u70 70)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21275 ok21275)
