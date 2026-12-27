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
private def s37258 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 3375457) (lf 11141414950) (lf 1155209)) (node (lf 61026049810471) (lf 9298086840443081441308) (lf 61026049810471) (lf 61026049810471)) (node (lf 1495245659191222346) (lf 9371909862027747311674) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 139104396091597) (lf 1157562554597195818) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 927837191354318991) (lf 6346391609265000529936) (lf 7305712387385840779306) (lf 927837191354318991)) (node (lf 134702859460787) (lf 9298059819944828796958) (lf 134702859460787) (lf 134702859460787)) (node (lf 120410953392339) (lf 9372062999808240975958) (lf 120410953392339) (lf 120410953392339)) (node (lf 1117027414004367540) (lf 141303754948726) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 7969822190145161560200) (lf 7895909108658213191704) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 67624059232283) (lf 8043708250025619996712) (lf 67624059232283) (lf 67624059232283)) (node (lf 9150562459341049888920) (lf 1157522970298957838) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9372076526007534436538) (lf 738671712278839310) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 99517413531813) (lf 6420178592157042720796) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325175) (lf 8043744282121173909550) (lf 17114325175) (lf 17114325175)) (node (lf 14967070927) (lf 129753177866266) (lf 14967070927) (lf 14967070927)) (node (lf 3490073) (lf 97866467393556) (lf 3490073) (lf 3490073)))) (node (node (node (lf 581671) (lf 3211639) (lf 945853789289201714) (lf 581671)) (node (lf 131403384938639) (lf 9372080982320913285148) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197556295) (lf 9371873840927309676616) (lf 61028197556295) (lf 61028197556295)) (node (lf 1648386740299874350) (lf 17248600134) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 7674638256168252850312) (lf 7600833256674315042832) (lf 137450899849266) (lf 7674638256168252850312)) (node (lf 30239992635415) (lf 9298122870339612098590) (lf 30239992635415) (lf 30239992635415)) (node (lf 990910679573217428) (lf 1157502079175065608) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 136905775440087) (lf 738672811387830280) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 119859250970779) (lf 6862945483724127797272) (lf 119859250970779) (lf 119859250970779)) (node (lf 138001528610987) (lf 9150666016837537234984) (lf 138001528610987) (lf 138001528610987)) (node (lf 121510733373595) (lf 1125988427059118094) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872513900345000124) (lf 84671925010446) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 126456052433063) (lf 7822176177757792567324) (lf 126456052433063) (lf 126456052433063)) (node (lf 1548473) (lf 9372026952319524274228) (lf 1548473) (lf 1548473)) (node (lf 1827037) (lf 141300533067846) (lf 1827037) (lf 1827037)) (node (lf 3195179) (lf 945846091768283158) (lf 3195179) (lf 3195179)))) (node (node (node (lf 900812294652559497) (lf 3416479) (lf 129755660976198) (lf 900812294652559497)) (node (lf 11879702701) (lf 7600842271570151194654) (lf 11879702701) (lf 11879702701)) (node (lf 122609439694991) (lf 9372081006510169096264) (lf 122609439694991) (lf 122609439694991)) (node (lf 8855513644349823500462) (lf 1157540566243360838) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 954862087519273109) (lf 7822320286348798918672) (lf 130855977467986) (lf 954862087519273109)) (node (lf 135801968418967) (lf 8855220874082240544808) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441649815) (lf 945844441561317384) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775554777) (lf 1125990075923906568) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8117288054694580748428) (lf 7822239225953552613400) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4094074909) (lf 9371756733043346669614) (lf 4094074909) (lf 4094074909)) (node (lf 9224362949183415074970) (lf 747686058896179222) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445881521099197104318) (lf 7305658328797149446158) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 102816082665643) (lf 8855220867485170778140) (lf 102816082665643) (lf 102816082665643)) (node (lf 127007486189767) (lf 7896161326730020814902) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990887) (lf 891803996489564198) (lf 1990887) (lf 1990887)) (node (lf 3473719) (lf 15838920726) (lf 3473719) (lf 3473719)))) (node (node (node (lf 918828892453732493) (lf 6715299469142098378768) (lf 137455329378426) (lf 918828892453732493)) (node (lf 102816619602099) (lf 9371765731446508404766) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436416017) (lf 9372026966613175435342) (lf 5436416017) (lf 5436416017)) (node (lf 16443662515) (lf 1107996569813041226) (lf 16443662515) (lf 16443662515))) (node (node (lf 963870386419859607) (lf 8855391997673941401616) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 3825541145) (lf 7896044225443127574568) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 17248124940) (lf 5973401625) (lf 5973401625)) (node (lf 140204713140459) (lf 9224281838754483224584) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 122606218076303) (lf 8855364980474223640600) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341815) (lf 7600959373956556062766) (lf 4228341815) (lf 4228341815)) (node (lf 14832803997) (lf 141303619960854) (lf 14832803997) (lf 14832803997)) (node (lf 3416479) (lf 738672812193136660) (lf 3416479) (lf 3416479))) (node (node (lf 95119232770189) (lf 8043618171436002656284) (lf 95119232770189) (lf 95119232770189)) (node (lf 972891882211819656) (lf 8855337977568157040698) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8121098313) (lf 1157522972178006058) (lf 8121098313) (lf 8121098313)) (node (lf 3359055) (lf 1107975678622351386) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1351821) (lf 3490145) (lf 11409850410) (lf 1351821)) (node (lf 97318524510375) (lf 9371900838335818137628) (lf 97318524510375) (lf 97318524510375)) (node (lf 130305886871693) (lf 9371927876426256826426) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135039063399416012) (lf 1157533967831318578) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 44531361898505) (lf 7822131135164449013776) (lf 15839084586) (lf 44531361898505)) (node (lf 134702591025317) (lf 7896134291938117009438) (lf 134702591025317) (lf 134702591025317)) (node (lf 133055538430163) (lf 9372026973210245202010) (lf 133055538430163) (lf 133055538430163)) (node (lf 69827109511255) (lf 76974940848136) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 50031738724379) (lf 6420178589958019465240) (lf 50031738724379) (lf 50031738724379)) (node (lf 67623924949019) (lf 9371873823335123632168) (lf 67623924949019) (lf 67623924949019)) (node (lf 52232909840411) (lf 1157533965415399438) (lf 52232909840411) (lf 52232909840411)) (node (lf 1711438235534573628) (lf 5682272792713718054926) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 98967590600869) (lf 7379409283991684235292) (lf 98967590600869) (lf 98967590600869)) (node (lf 516153) (lf 9371909855430677545006) (lf 516153) (lf 516153)) (node (lf 17114587351) (lf 141303619993626) (lf 17114587351) (lf 17114587351)) (node (lf 3293467) (lf 15838904340) (lf 3293467) (lf 3293467)))) (node (node (node (lf 22541666230281) (lf 3408249) (lf 1107983375874834482) (lf 22541666230281)) (node (lf 8781505959783715651726) (lf 7379454321087469649950) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100948774286038799349235726) (lf 8043744296414825070664) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735759) (lf 17248698450) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46731190542357) (lf 7600842263873569800208) (lf 15839313990) (lf 46731190542357)) (node (lf 93694038668630720082395158) (lf 9298140884738121613342) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269854716052) (lf 1157507576733286408) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 135805995245751) (lf 738675010411118600) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 51129237069845) (lf 9371702677753190219800) (lf 51129237069845) (lf 51129237069845)) (node (lf 138001260109979) (lf 9372062974519473537064) (lf 138001260109979) (lf 138001260109979)) (node (lf 122610245066907) (lf 141298251235348) (lf 122610245066907) (lf 122610245066907)) (node (lf 69827243729007) (lf 747687707626749966) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 92919941079177) (lf 9371702679952213475356) (lf 92919941079177) (lf 92919941079177)) (node (lf 1515697) (lf 9150422830154240180278) (lf 1515697) (lf 1515697)) (node (lf 1826977) (lf 17248911524) (lf 1826977) (lf 1826977)) (node (lf 3326251) (lf 1107975678353915926) (lf 3326251) (lf 3326251)))) (node (node (node (lf 42334217707533) (lf 3539325) (lf 1126008769500627014) (lf 42334217707533)) (node (lf 11879686313) (lf 8855220868584682405918) (lf 11879686313) (lf 11879686313)) (node (lf 131405532684431) (lf 8855392031758801862734) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 1157555959406379078) (lf 1974385) (lf 1974385))) (node (node (lf 47830836387863) (lf 9150485859658302554128) (lf 1999084) (lf 47830836387863)) (node (lf 7010591510958326464662) (lf 7379508369780556333096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 1157560353292206088) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315055288) (lf 97865662087176) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1302559) (lf 7379535382582227583000) (lf 1302559) (lf 1302559)) (node (lf 8389107741) (lf 7896026214343152943150) (lf 8389107741) (lf 8389107741)) (node (lf 6241869853) (lf 801729254424723478) (lf 6241869853) (lf 6241869853)) (node (lf 1056893) (lf 93468018163726) (lf 1056893) (lf 1056893))) (node (node (lf 1053944579064430763) (lf 8043591149838238384156) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 117661570236615) (lf 8855401025763917086774) (lf 117661570236615) (lf 117661570236615)) (node (lf 16040911047) (lf 945847192018108454) (lf 16040911047) (lf 16040911047)) (node (lf 3408193) (lf 137449020801046) (lf 3408193) (lf 3408193)))) (node (node (node (lf 25840603766799) (lf 7822104113566684741648) (lf 97867675353126) (lf 25840603766799)) (node (lf 102266796671155) (lf 7822257243650597011486) (lf 102266796671155) (lf 102266796671155)) (node (lf 16174948559) (lf 9298122900026426048596) (lf 16174948559) (lf 16174948559)) (node (lf 16846315731) (lf 1157555960211685458) (lf 16846315731) (lf 16846315731))) (node (node (lf 31337759301641) (lf 9298239956233342550032) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416639129) (lf 9297996775047603634216) (lf 12416639129) (lf 12416639129)) (node (lf 5973286937) (lf 141303619878924) (lf 5973286937) (lf 5973286937)) (node (lf 140204578857179) (lf 8781289767206029213708) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 8191210140627843104918) (lf 8855392002071987912728) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228309039) (lf 9150485876150976970798) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 1157562553255018518) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 7453160227091591118868) (lf 3547567) (lf 3547567))) (node (node (lf 130303739125901) (lf 9371783744745506291740) (lf 130303739125901) (lf 130303739125901)) (node (lf 181424653697099) (lf 8043699252721969889338) (lf 181424653697099) (lf 181424653697099)) (node (lf 16040960235) (lf 1157533967294447658) (lf 16040960235) (lf 16040960235)) (node (lf 3277139) (lf 93468823470106) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 188425) (lf 3260783) (lf 129753781927978) (lf 188425)) (node (lf 131403519221927) (lf 9371909845535072895004) (lf 131403519221927) (lf 131403519221927)) (node (lf 990906280989769868) (lf 9298276008120105762874) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1135039063399170220) (lf 1071954578654478386) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 82209907429036952849072140) (lf 6420223621556246741008) (lf 137450362978346) (lf 82209907429036952849072140)) (node (lf 6936804533563976614036) (lf 9298086841542593069086) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 51132995624981) (lf 9372063014101892137072) (lf 51132995624981) (lf 51132995624981)) (node (lf 1684415537923154006) (lf 78074452492296) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1270064576834289691) (lf 7822131139562495524888) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 138001394393267) (lf 8855401018067335692328) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626072694811) (lf 1157540562485264398) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067245805) (lf 6567716508253387145230) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 100617059377319) (lf 7895918118056491204636) (lf 100617059377319) (lf 100617059377319)) (node (lf 1056825) (lf 9150666020136072118318) (lf 1056825) (lf 1056825)) (node (lf 17114587295) (lf 141298385584166) (lf 17114587295) (lf 17114587295)) (node (lf 3440925) (lf 6272586621870053474326) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10268844169) (lf 3539321) (lf 14094205010) (lf 10268844169)) (node (lf 3288719405) (lf 9150341752166807830558) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300559) (lf 9371909869724328706120) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773485231) (lf 1999009) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99516339658901) (lf 8855220860888101011472) (lf 137452242026566) (lf 99516339658901)) (node (lf 101717107957911) (lf 9372080983420424912926) (lf 101717107957911) (lf 101717107957911)) (node (lf 47834326425623) (lf 765700456466169864) (lf 47834326425623) (lf 47834326425623)) (node (lf 135805189939383) (lf 801730902752641032) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 85837127663781805736280084) (lf 7600842268271616311320) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227824150620029082) (lf 9297996777246626889772) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407855819) (lf 10805739540) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204578889967) (lf 891802895702867982) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 828759099802173604) (lf 9297933718055750565916) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 2105521) (lf 9298059833138968330294) (lf 2105521) (lf 2105521)) (node (lf 1810593) (lf 137449960644730) (lf 1810593) (lf 1810593)) (node (lf 3227955) (lf 7748380190965030502422) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11611021453) (lf 3441023) (lf 134153975922762) (lf 11611021453)) (node (lf 16174686377) (lf 8043591150937750011934) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125297806) (lf 9298122896727891165262) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057660081) (lf 1126008769299300422) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5838725143) (lf 9371864802941729341456) (lf 16510779510) (lf 5838725143)) (node (lf 9076653869361651826838) (lf 7896026211044618059816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 1157509776025010188) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827377979451) (lf 115457848393736) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 34636696870927) (lf 7822320290746845429784) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980091067) (lf 9371765740242601426990) (lf 16980091067) (lf 16980091067)) (node (lf 8389369933) (lf 1157533965952270358) (lf 8389369933) (lf 8389369933)) (node (lf 2105597) (lf 115458251046926) (lf 2105597) (lf 2105597))) (node (node (lf 1417261) (lf 8043600157037493141532) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 9150566945342316298294) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 1071947981584711718) (lf 15503777959) (lf 15503777959)) (node (lf 3522881) (lf 9076743922658138800150) (lf 3522881) (lf 3522881)))) (node (node (node (lf 43433863667727) (lf 6198808649475800924176) (lf 15839051814) (lf 43433863667727)) (node (lf 1482805) (lf 9150422816960100646942) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 9372081013107238862932) (lf 14027432081) (lf 14027432081)) (node (lf 139104664576213) (lf 141303218012270) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84122774184073) (lf 6346382606463792283672) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622837) (lf 8043681228427855724584) (lf 16711622837) (lf 16711622837)) (node (lf 16711885015) (lf 1157509776159227918) (lf 16711885015) (lf 16711885015)) (node (lf 140204578660539) (lf 1107975677682827276) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 270367) (lf 9298122867041077215256) (lf 270367) (lf 270367)) (node (lf 8523341871) (lf 8043708253324154880046) (lf 8523341871) (lf 8523341871)) (node (lf 6376087583) (lf 1157518573057687578) (lf 6376087583) (lf 6376087583)) (node (lf 3375377) (lf 747687708029403156) (lf 3375377) (lf 3375377))) (node (node (lf 130303739076749) (lf 8043681221830785957916) (lf 130303739076749) (lf 130303739076749)) (node (lf 129206509478091) (lf 9150512904345811009594) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846282987) (lf 1157540564364312618) (lf 16846282987) (lf 16846282987)) (node (lf 3391829) (lf 108861986488346) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 319503) (lf 3457393) (lf 1125993376337838122) (lf 319503)) (node (lf 105015105904783) (lf 9371927859933582409756) (lf 105015105904783) (lf 105015105904783)) (node (lf 1062970472298815628) (lf 7822347338732888768584) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 62129856700463) (lf 1157562555134066738) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 97316511015053) (lf 7895963147455695224848) (lf 115460666966066) (lf 97316511015053)) (node (lf 9002857884217955877012) (lf 8855392005370522796062) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307530389) (lf 88520619204628) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905775538359) (lf 738671711876186120) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 102265185861787) (lf 9297870665461944008728) (lf 102265185861787) (lf 102265185861787)) (node (lf 105015911276715) (lf 8855419032465845207080) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733439179) (lf 134151224279054) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664527069) (lf 7748308128972945932302) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 100067236446375) (lf 9297870667660967264284) (lf 100067236446375) (lf 100067236446375)) (node (lf 1564857) (lf 9372080992216517935150) (lf 1564857) (lf 1564857)) (node (lf 729169) (lf 1343649) (lf 729169) (lf 729169)) (node (lf 3440927) (lf 801730903692165142) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13490135177) (lf 3309947) (lf 16510124150) (lf 13490135177)) (node (lf 3288702993) (lf 8043555122140730982430) (lf 3288702993) (lf 3288702993)) (node (lf 122609439695047) (lf 9298239987019668127816) (lf 122609439695047) (lf 122609439695047)) (node (lf 131407143362735) (lf 17249026170) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 12147990677) (lf 7896044212248988041232) (lf 16376217674) (lf 12147990677)) (node (lf 105015642841255) (lf 7600842277067709333544) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215052822) (lf 891801246032773128) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9150697582724241866934) (lf 945846090828759048) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 103914386186389) (lf 9371729699350954491928) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094124085) (lf 9298122878036193493036) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029675210) (lf 141303619944468) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204578824383) (lf 134151425605646) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 32438747504683) (lf 7527055294175667142684) (lf 32438747504683) (lf 32438747504683)) (node (lf 47834058006599) (lf 8855364996966898057270) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105553) (lf 1157522971909570598) (lf 2105553) (lf 2105553)) (node (lf 3391797) (lf 97866601611286) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11611119757) (lf 5756068777307456864272) (lf 134154512793682) (lf 11611119757)) (node (lf 32439284441139) (lf 7822239229252087496734) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465225) (lf 9298140911126400680014) (lf 5436465225) (lf 5436465225)) (node (lf 1153054011597390000) (lf 141303083515978) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 118209782161559) (lf 8855364976076177129488) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655833) (lf 9297978760649094119464) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061472918) (lf 1157516373094875148) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1702429936701104186) (lf 135249057988616) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 86441664369572614550765582) (lf 9298059816646293913624) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12684992669) (lf 8855274920576303972398) (lf 12684992669) (lf 12684992669)) (node (lf 16980353243) (lf 129753177833494) (lf 16980353243) (lf 16980353243)) (node (lf 3252619) (lf 135249460641806) (lf 3252619) (lf 3252619))) (node (node (lf 1351112876781576204) (lf 7527109337371195686940) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 118761216090310) (lf 9372026953419035902006) (lf 118761216090310) (lf 118761216090310)) (node (lf 925737) (lf 1157560355305472038) (lf 925737) (lf 925737)) (node (lf 3260747) (lf 801730903960600602) (lf 3260747) (lf 3260747)))) (node (node (node (lf 113811198828687) (lf 7600761199080276983824) (lf 137450094542886) (lf 113811198828687)) (node (lf 101716973740181) (lf 7822320294045380313118) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 9371927891819419615318) (lf 1728595) (lf 1728595)) (node (lf 136905641074869) (lf 141304023318650) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 119309428007049) (lf 7379400274593406222360) (lf 119309428007049) (lf 119309428007049)) (node (lf 9150418326558640242840) (lf 9371846801737359360040) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564368537) (lf 1157516373229092878) (lf 14564368537) (lf 14564368537)) (node (lf 9372081034555501134010) (lf 111060070252556) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1319071) (lf 9372026936926361485336) (lf 1319071) (lf 1319071)) (node (lf 12819325087) (lf 9371873826633658515502) (lf 12819325087) (lf 12819325087)) (node (lf 8523604047) (lf 891801247240732698) (lf 8523604047) (lf 8523604047)) (node (lf 3522833) (lf 1107975678219698196) (lf 3522833) (lf 3522833))) (node (node (lf 8707709976289488486540) (lf 8043699236229295472668) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128656686547147) (lf 8043744288718243676218) (lf 128656686547147) (lf 128656686547147)) (node (lf 16846250155) (lf 1157555957527330858) (lf 16846250155) (lf 16846250155)) (node (lf 3359063) (lf 130852219371546) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 1220745) (lf 3408225) (lf 891803996690890790) (lf 1220745)) (node (lf 61026049810447) (lf 7896161312436369653788) (lf 61026049810447) (lf 61026049810447)) (node (lf 12249052440094493458444) (lf 8855419042361449857082) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 139104396091565) (lf 11946696754) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 113261375897743) (lf 6862900443329807499280) (lf 108863060230186) (lf 113261375897743)) (node (lf 99517816152213) (lf 7600977379558972555294) (lf 99517816152213) (lf 99517816152213)) (node (lf 133605361377491) (lf 9372081014206750490710) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135041812513849524) (lf 141304023384186) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1269787) (lf 8043483061248158040088) (lf 1269787) (lf 1269787)) (node (lf 67624193450011) (lf 8855364989270316662824) (lf 67624193450011) (lf 67624193450011)) (node (lf 1794139) (lf 10805690382) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 6272559595874242691086) (lf 2072701) (lf 2072701))) (node (node (lf 11611218085) (lf 6641539521041959993372) (lf 11611218085) (lf 11611218085)) (node (lf 12819226783) (lf 8855401021365870575662) (lf 12819226783) (lf 12819226783)) (node (lf 17114587355) (lf 141303083122714) (lf 17114587355) (lf 17114587355)) (node (lf 3522841) (lf 108861583835156) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9666409167489918418952) (lf 3252619) (lf 129754318798898) (lf 9666409167489918418952)) (node (lf 7010555477762724118670) (lf 6420223629252828135454) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 43435743043599) (lf 7896161336625625464904) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203907735783) (lf 13557309514) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7674638256168252833928) (lf 9371720687753653223440) (lf 9224263847445717893170) (lf 7674638256168252833928)) (node (lf 65424633258023) (lf 9371909846634584522782) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002018649834406036) (lf 725157614459142152) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905775440055) (lf 6124994647185017716744) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1286173) (lf 7379454317788934766616) (lf 1286173) (lf 1286173)) (node (lf 138001528610971) (lf 9298239969427482083368) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003542139035) (lf 1157562552718147598) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445872513899808129212) (lf 7305604285601620901902) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 2751782921) (lf 7895963154052764991516) (lf 2751782921) (lf 2751782921)) (node (lf 1548465) (lf 7896044233139708969014) (lf 1548465) (lf 1548465)) (node (lf 1827033) (lf 111061681578058) (lf 1827033) (lf 1827033)) (node (lf 3244331) (lf 129753379160086) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1155085) (lf 3441021) (lf 1071965573972082758) (lf 1155085)) (node (lf 11879702697) (lf 7822203200455068467230) (lf 11879702697) (lf 11879702697)) (node (lf 131405532717199) (lf 9372026965513663807564) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372026984762365821102) (lf 129755660951622) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1237015) (lf 7896107262643771342864) (lf 16376283218) (lf 1237015)) (node (lf 105015642742935) (lf 9150368779262130241576) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631495) (lf 1157555955245629448) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905641107641) (lf 6272640657369000624136) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8117414157133615939732) (lf 7896026202248525037592) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8389107765) (lf 6863008546213539004462) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956382669815962) (lf 1157516373765963798) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881518900173848766) (lf 7453232281387094294542) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 129205167038635) (lf 9297942725255005323292) (lf 129205167038635) (lf 129205167038635)) (node (lf 127008023060679) (lf 9298113876334496874550) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 1157533967026012198) (lf 1990891) (lf 1990891)) (node (lf 3522871) (lf 130851950936086) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1171471) (lf 7379382255796850196496) (lf 1126035157779693686) (lf 1171471)) (node (lf 133602945179827) (lf 7379535385880762466334) (lf 133602945179827) (lf 133602945179827)) (node (lf 7583965201) (lf 9372062995410194464846) (lf 7583965201) (lf 7583965201)) (node (lf 16846348531) (lf 1157560357721391178) (lf 16846348531) (lf 16846348531))) (node (node (lf 117659959230615) (lf 9298113855443775946768) (lf 117659959230615) (lf 117659959230615)) (node (lf 8120639513) (lf 8043618178033072422952) (lf 8120639513) (lf 8120639513)) (node (lf 5973385289) (lf 891801246301208588) (lf 5973385289) (lf 5973385289)) (node (lf 139105067229403) (lf 6272532573176966791180) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 105014031999119) (lf 9298086838244058185752) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228341807) (lf 7822320302841473335342) (lf 4228341807) (lf 4228341807)) (node (lf 16980353229) (lf 1107974029086474262) (lf 16980353229) (lf 16980353229)) (node (lf 3449251) (lf 6124994653782087483412) (lf 3449251) (lf 3449251))) (node (node (lf 130303739125925) (lf 8855274910680699322396) (lf 130303739125925) (lf 130303739125925)) (node (lf 118761216090248) (lf 9150485882748046737466) (lf 118761216090248) (lf 118761216090248)) (node (lf 8121098281) (lf 11409825834) (lf 8121098281) (lf 8121098281)) (node (lf 3457359) (lf 1125990077131866138) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1351829) (lf 3514795) (lf 891806195714146346) (lf 1351829)) (node (lf 97318524510351) (lf 8043744272225569259548) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323533) (lf 9150666026733141884986) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135039063399415980) (lf 1157536166854606898) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 26939175837705) (lf 7895918111459421437968) (lf 130853293113386) (lf 26939175837705)) (node (lf 134702859460773) (lf 8043708244528061857822) (lf 134702859460773) (lf 134702859460773)) (node (lf 133055538446547) (lf 9298276025712291807322) (lf 133055538446547) (lf 133055538446547)) (node (lf 69827109511223) (lf 5534662808028219293704) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 50031738740763) (lf 6862900447727854010392) (lf 50031738740763) (lf 50031738740763)) (node (lf 67623924883483) (lf 7896161319033439420456) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626341195803) (lf 909815644944941070) (lf 67626341195803) (lf 67626341195803)) (node (lf 14020102025499227422780) (lf 738672811790483470) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1368103) (lf 7526983236581629083676) (lf 1368103) (lf 1368103)) (node (lf 516145) (lf 8855419035764380090414) (lf 516145) (lf 516145)) (node (lf 14967038111) (lf 1157560354500165658) (lf 14967038111) (lf 14967038111)) (node (lf 3326235) (lf 7748524305053594992660) (lf 3326235) (lf 3326235)))) (node (node (node (lf 40133852274697) (lf 3424633) (lf 1125997774384349234) (lf 40133852274697)) (node (lf 8781505959783715618958) (lf 7822176178857304195102) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929432590) (lf 8855401035659521736776) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735727) (lf 2105580) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46732801155093) (lf 7822203192758487072784) (lf 130855172161606) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 9371927861033094037534) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 1157509775756574728) (lf 1761367) (lf 1761367)) (node (lf 140204310323415) (lf 84671522357256) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 33537051025421) (lf 7527046284777389129752) (lf 33537051025421) (lf 33537051025421)) (node (lf 138001260044443) (lf 9372080988917983051816) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003676356811) (lf 747686058761961492) (lf 138003676356811) (lf 138003676356811)) (node (lf 115457138711704186634616894) (lf 765702106136264718) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 97318121824393) (lf 6862963500321660567580) (lf 97318121824393) (lf 97318121824393)) (node (lf 1515681) (lf 9297996782744185028662) (lf 1515681) (lf 1515681)) (node (lf 1810649) (lf 141303217422446) (lf 1810649) (lf 1810649)) (node (lf 3457325) (lf 1125990076863430678) (lf 3457325) (lf 3457325)))) (node (node (node (lf 42334217805837) (lf 3359103) (lf 945866983428735050) (lf 42334217805837)) (node (lf 11879686289) (lf 9297942726354516951070) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125297862) (lf 8043744299713359953998) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577380161132323012656) (lf 141303620354118) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 3691192343) (lf 9298059812248247402512) (lf 16510713974) (lf 3691192343)) (node (lf 9076653869361651925158) (lf 6863008542915004121128) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164759) (lf 725157614727577612) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153058410180837560) (lf 9076599799773481287688) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 17044242358287) (lf 8043618169236979400728) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685107381) (lf 8855256906177794457646) (lf 12685107381) (lf 12685107381)) (node (lf 6241820749) (lf 1157522970835828758) (lf 6241820749) (lf 6241820749)) (node (lf 1056889) (lf 97866064740366) (lf 1056889) (lf 1056889))) (node (node (lf 128654538801323) (lf 6863008536317934354460) (lf 128654538801323) (lf 128654538801323)) (node (lf 126457663258823) (lf 9150548930943806783542) (lf 126457663258823) (lf 126457663258823)) (node (lf 16040911015) (lf 1157540564095877158) (lf 16040911015) (lf 16040911015)) (node (lf 3440961) (lf 7748524306153106620438) (lf 3440961) (lf 3440961)))) (node (node (node (lf 43432789811215) (lf 7895891089861657165840) (lf 108862791794726) (lf 43432789811215)) (node (lf 133053122248883) (lf 7896044219945569435678) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027448465) (lf 9371909876321398472788) (lf 14027448465) (lf 14027448465)) (node (lf 16846315699) (lf 141303620452434) (lf 16846315699) (lf 16846315699))) (node (node (lf 84628054252200188107210772) (lf 9372026932528314974224) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16711622839) (lf 9371783751342576058408) (lf 16711622839) (lf 16711622839)) (node (lf 8120901657) (lf 1125988426924900364) (lf 8120901657) (lf 8120901657)) (node (lf 140204578857147) (lf 6272568601973985820684) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 8191210140627843104910) (lf 9298113859841822457880) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228309023) (lf 9371846805035894243374) (lf 4228309023) (lf 4228309023)) (node (lf 6376087639) (lf 141298251284506) (lf 6376087639) (lf 6376087639)) (node (lf 3383707) (lf 7748308132271480815636) (lf 3383707) (lf 3383707))) (node (node (lf 130304007577765) (lf 7600959364060951412764) (lf 130304007577765) (lf 130304007577765)) (node (lf 181425459003467) (lf 7896134307331279798330) (lf 181425459003467) (lf 181425459003467)) (node (lf 16846266603) (lf 909820594022334506) (lf 16846266603) (lf 16846266603)) (node (lf 3293523) (lf 7305676349792728727578) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 319497) (lf 3285391) (lf 1071950180809293866) (lf 319497)) (node (lf 105015105904807) (lf 8855419025868775440412) (lf 105015105904807) (lf 105015105904807)) (node (lf 1062963875027697804) (lf 9372062984415078187066) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1957999) (lf 1157555958064201778) (lf 1957999) (lf 1957999))) (node (node (lf 82209907429036952849072136) (lf 6862945479326081286160) (lf 9224263843047671382058) (lf 82209907429036952849072136)) (node (lf 9002857885867424759972) (lf 9371873817837565493278) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544200349672429731860) (lf 9372081028500401651824) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1684415537923153974) (lf 7305550239107557474312) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 120407194837147) (lf 7895918115857467949080) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916399583387) (lf 9150548923247225389096) (lf 103916399583387) (lf 103916399583387)) (node (lf 67626072629275) (lf 141303083024398) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067245757) (lf 82472901722126) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 127005338443943) (lf 8043492070646436053020) (lf 127005338443943) (lf 127005338443943)) (node (lf 1056817) (lf 9298239972726016966702) (lf 1056817) (lf 1056817)) (node (lf 778329) (lf 141298654019626) (lf 778329) (lf 778329)) (node (lf 3473693) (lf 84672461881366) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11342585993) (lf 3219847) (lf 1933476) (lf 11342585993)) (node (lf 3288719401) (lf 9297915704756752678942) (lf 3288719401) (lf 3288719401)) (node (lf 131405666967751) (lf 8855419050058031251528) (lf 131405666967751) (lf 131405666967751)) (node (lf 131407411798191) (lf 2105588) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 12147957909) (lf 9371729694952907980816) (lf 115462277578826) (lf 12147957909)) (node (lf 135802102669491) (lf 6715398561528040243240) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426781003799) (lf 1157522969896304648) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372063017957968363734) (lf 11006967816) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 85837127663781805736280076) (lf 7822203197156533583896) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227824150619963546) (lf 9371783753541599313964) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 120410684874907) (lf 891801246838079508) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204578889951) (lf 909817294212382734) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 828759099802173576) (lf 9371720694350722990108) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 2105505) (lf 9371846809433940754486) (lf 2105505) (lf 2105505)) (node (lf 1777873) (lf 141304022728826) (lf 1777873) (lf 1777873)) (node (lf 3277107) (lf 9076545764274534137878) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13758505101) (lf 3473791) (lf 1107996570014367818) (lf 13758505101)) (node (lf 16174686353) (lf 6863008537417445982238) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092566125265038) (lf 9371909873022863589454) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011731837136) (lf 1157562556476244038) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 47832447049751) (lf 7822347307946563190800) (lf 16779214970) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 8043600163634562908200) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 90170759151628) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727731871803) (lf 15838806024) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 52228882915343) (lf 7896107267041817853976) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685058221) (lf 7600896323561772761134) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 909815645481811990) (lf 8389369885) (lf 8389369885)) (node (lf 2105593) (lf 15838855182) (lf 2105593) (lf 2105593))) (node (node (lf 26941055131661) (lf 9297978754052024352796) (lf 26941055131661) (lf 26941055131661)) (node (lf 4899528713) (lf 9298140897932261146678) (lf 4899528713) (lf 4899528713)) (node (lf 1108016365720617126) (lf 1157555957258895398) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3547567) (lf 1108019658819026966) (lf 3547567) (lf 3547567)))) (node (node (node (lf 96217938927759) (lf 6420169578360718196752) (lf 130853024677926) (lf 96217938927759)) (node (lf 11363464596172608782356) (lf 9297996769550045495326) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 16174948553) (lf 8855419057754612645974) (lf 16174948553) (lf 16174948553)) (node (lf 139104664576181) (lf 17248977132) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 101715094462601) (lf 6420169582758764707864) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416524441) (lf 8855337967672552390696) (lf 12416524441) (lf 12416524441)) (node (lf 14564384921) (lf 90170759168014) (lf 14564384921) (lf 14564384921)) (node (lf 138005018534075) (lf 91268860657676) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 270365) (lf 9371909843336049639448) (lf 270365) (lf 270365)) (node (lf 8523341855) (lf 8855364992568851546158) (lf 8523341855) (lf 8523341855)) (node (lf 6376054863) (lf 1157522971104264218) (lf 6376054863) (lf 6376054863)) (node (lf 3440913) (lf 11007066132) (lf 3440913) (lf 3440913))) (node (node (lf 130304812884109) (lf 8855337961075482624028) (lf 130304812884109) (lf 130304812884109)) (node (lf 129207314784459) (lf 9298086856935755857978) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943819) (lf 129753781903402) (lf 16040943819) (lf 16040943819)) (node (lf 3424597) (lf 111061009776666) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 581647) (lf 3482023) (lf 11946721330) (lf 581647)) (node (lf 131403384971407) (lf 9298239962830412316700) (lf 131403384971407) (lf 131403384971407)) (node (lf 1695823) (lf 8855365006862502707272) (lf 1695823) (lf 1695823)) (node (lf 69826438094895) (lf 13288128545) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 97316511015049) (lf 9150341744470226436112) (lf 15839150130) (lf 97316511015049)) (node (lf 9002857885867424645268) (lf 9298113863140357341214) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134705007206611) (lf 141303753916449) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204444672231) (lf 81372987424776) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 119857371906203) (lf 9371657641756916432920) (lf 119857371906203) (lf 119857371906203)) (node (lf 105015911276699) (lf 9150566937645734903848) (lf 105015911276699) (lf 105015911276699)) (node (lf 138003542139091) (lf 141303619895310) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104664527037) (lf 1062931984961159182) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1035927981531660455) (lf 9371657643955939688476) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1564849) (lf 8043618184630142189620) (lf 1564849) (lf 1564849)) (node (lf 1056857) (lf 1343617) (lf 1056857) (lf 1056857)) (node (lf 3490079) (lf 11007082518) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13490266249) (lf 3342715) (lf 16778559610) (lf 13490266249)) (node (lf 3288670225) (lf 9371720695450234617886) (lf 3288670225) (lf 3288670225)) (node (lf 131405532717255) (lf 9372026963314640552008) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773255855) (lf 909835987185123398) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14295474325) (lf 8043618164838932889616) (lf 135253487173706) (lf 14295474325)) (node (lf 105015642841239) (lf 7822203205952626606120) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441748167) (lf 1157533965012746248) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372063017957162926262) (lf 129753379045384) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 121506572230805) (lf 7379508360984463310872) (lf 121506572230805) (lf 121506572230805)) (node (lf 4094124077) (lf 9371927868729675431980) (lf 4094124077) (lf 4094124077)) (node (lf 8191345281055680184474) (lf 1125988427461771284) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445881521099734106334) (lf 1107975677817045006) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 163830319906859) (lf 7600842270470639566876) (lf 163830319906859) (lf 163830319906859)) (node (lf 5839069255) (lf 9150512902146787754038) (lf 5839069255) (lf 5839069255)) (node (lf 1712289) (lf 11140382753) (lf 1712289) (lf 1712289)) (node (lf 3424565) (lf 108861718052886) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13758603405) (lf 5829855753602429288464) (lf 1108000968060878930) (lf 13758603405)) (node (lf 168228903354419) (lf 7896026205547059920926) (lf 168228903354419) (lf 168228903354419)) (node (lf 7583965263) (lf 9371927887421373104206) (lf 7583965263) (lf 7583965263)) (node (lf 16577896691) (lf 1071967772794011722) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782210711) (lf 9150512881256066826256) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120639543) (lf 9371765736944066543656) (lf 8120639543) (lf 8120639543)) (node (lf 9076798001593970114710) (lf 765700456734605324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1702428837122097210) (lf 137448081276936) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 87421577519247) (lf 9371846792941266337816) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980091053) (lf 9150422825756193669166) (lf 16980091053) (lf 16980091053)) (node (lf 14832853149) (lf 141303083089942) (lf 14832853149) (lf 14832853149)) (node (lf 3285391) (lf 137448483930126) (lf 3285391) (lf 3285391))) (node (node (lf 97318390292645) (lf 7600896313666168111132) (lf 97318390292645) (lf 97318390292645)) (node (lf 972891882211819656) (lf 9372062982216054931510) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 991305) (lf 1125991177113255974) (lf 991305) (lf 991305)) (node (lf 3293515) (lf 11007115290) (lf 3293515) (lf 3293515)))) (node (node (node (lf 95668115996815) (lf 7822122127965194256400) (lf 7748524314949199642662) (lf 95668115996815)) (node (lf 134702591025331) (lf 7896107270340352737310) (lf 134702591025331) (lf 134702591025331)) (node (lf 185823237144659) (lf 9150666042126304673878) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104664330421) (lf 141303620681838) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6789122479188201341064) (lf 7526974227183351070744) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1531963) (lf 9371864816135868874792) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 765700456868823054) (lf 16711885001) (lf 16711885001)) (node (lf 9372081034555501002938) (lf 115458116829196) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1319069) (lf 9372062965723380514840) (lf 1319069) (lf 1319069)) (node (lf 17114325179) (lf 7896161322331974303790) (lf 17114325179) (lf 17114325179)) (node (lf 6375989279) (lf 1157533966220705818) (lf 6375989279) (lf 6375989279)) (node (lf 3375385) (lf 91269397528596) (lf 3375385) (lf 3375385))) (node (node (lf 8707709976289488437388) (lf 9371864809538799108124) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128657491853515) (lf 8855401027962940342330) (lf 128657491853515) (lf 128657491853515)) (node (lf 15772246187) (lf 141303620124714) (lf 15772246187) (lf 15772246187)) (node (lf 3424599) (lf 16375824410) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 1351817) (lf 3440993) (lf 1071947981786038310) (lf 1351817)) (node (lf 61026049777679) (lf 8043735265026314502172) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323595) (lf 9150566947541339553850) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057627309) (lf 17248436274) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1187857) (lf 7379409277394614468624) (lf 111062083518506) (lf 1187857)) (node (lf 134702322573477) (lf 8043699237328807100446) (lf 134702322573477) (lf 134702322573477)) (node (lf 119861130461395) (lf 9150666044325327929434) (lf 119861130461395) (lf 119861130461395)) (node (lf 1135043461982617780) (lf 1157562559697469558) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 32437673631771) (lf 9371648634557661675544) (lf 32437673631771) (lf 32437673631771)) (node (lf 32439015923739) (lf 9150512894450206359592) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626206978075) (lf 17248141326) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727731888189) (lf 7305577264003856629774) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 12148088997) (lf 6715326497336932417564) (lf 12148088997) (lf 12148088997)) (node (lf 17114325167) (lf 9150548926545760272430) (lf 17114325167) (lf 17114325167)) (node (lf 14967070879) (lf 1071945232335880218) (lf 14967070879) (lf 14967070879)) (node (lf 3244315) (lf 111060607123476) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1122313) (lf 3309943) (lf 1071954578855804978) (lf 1122313)) (node (lf 8781505959783715651750) (lf 6715371534432717832222) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 61028197556239) (lf 8855392028460266979400) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192058063) (lf 17248632906) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1220629) (lf 7379481334988652527632) (lf 111063962566726) (lf 1220629)) (node (lf 65424633258007) (lf 8855419026968287068190) (lf 65424633258007) (lf 65424633258007)) (node (lf 1098997070630109332) (lf 1157506477221642248) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 136905775308983) (lf 82472499068936) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 15944730714125) (lf 7895963151853741735960) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816351084699) (lf 9372026945722454507560) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066955) (lf 1157509776561881108) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445872510601273245884) (lf 7453178238191565750286) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 97318121824421) (lf 8043537106642709839900) (lf 97318121824421) (lf 97318121824421)) (node (lf 1548449) (lf 8043618185729653817398) (lf 1548449) (lf 1548449)) (node (lf 1827025) (lf 141300801503306) (lf 1827025) (lf 1827025)) (node (lf 3260715) (lf 1071946881334886422) (lf 3260715) (lf 3260715)))) (node (node (node (lf 24740957921293) (lf 3473789) (lf 134153707487302) (lf 24740957921293)) (node (lf 11879702673) (lf 7895990176750040891422) (lf 11879702673) (lf 11879702673)) (node (lf 131406606491847) (lf 9372062994310682837068) (lf 131406606491847) (lf 131406606491847)) (node (lf 9372026984762097385646) (lf 141303083483206) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2080579607) (lf 8043681215233716191248) (lf 137453047332946) (lf 2080579607)) (node (lf 135802505322663) (lf 9297942731852075089960) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631447) (lf 134151224229896) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153058410315284664) (lf 91268592222216) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8117414157133615939724) (lf 9297978751853001097240) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4094009373) (lf 7600878309163263246382) (lf 4094009373) (lf 4094009373)) (node (lf 6241869909) (lf 765700457405693974) (lf 6241869909) (lf 6241869909)) (node (lf 2105473) (lf 7748380186566983991310) (lf 2105473) (lf 2105473))) (node (node (lf 129205167055019) (lf 9371729701549977747484) (lf 129205167055019) (lf 129205167055019)) (node (lf 127008023109831) (lf 9371900852629469298742) (lf 127008023109831) (lf 127008023109831)) (node (lf 16242262246) (lf 909818394999078950) (lf 16242262246) (lf 16242262246)) (node (lf 3350935) (lf 16375791638) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2080514063) (lf 7526956208386795044880) (lf 93469628776486) (lf 2080514063)) (node (lf 133603213615283) (lf 7527109338470707314718) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027448525) (lf 9372081009808703979598) (lf 14027448525) (lf 14027448525)) (node (lf 16577880275) (lf 1157562556744679498) (lf 16577880275) (lf 16577880275))) (node (node (lf 117659959279767) (lf 9371900831738748370960) (lf 117659959279767) (lf 117659959279767)) (node (lf 12416639157) (lf 8855274917277769089064) (lf 12416639157) (lf 12416639157)) (node (lf 8120901717) (lf 141303083008012) (lf 8120901717) (lf 8120901717)) (node (lf 139105067229371) (lf 7305550241306580729868) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 122606218043535) (lf 9371873814539030609944) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341791) (lf 7896107279136445759534) (lf 4228341791) (lf 4228341791)) (node (lf 14832738461) (lf 1157560354231730198) (lf 14832738461) (lf 14832738461)) (node (lf 3482023) (lf 6272568606372032331796) (lf 3482023) (lf 3482023))) (node (node (lf 103915460059277) (lf 9150422815860589019164) (lf 103915460059277) (lf 103915460059277)) (node (lf 1663051) (lf 9298059835337991585850) (lf 1663051) (lf 1663051)) (node (lf 7583899689) (lf 17248370730) (lf 7583899689) (lf 7583899689)) (node (lf 3195219) (lf 91269800181786) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 90169886736520) (lf 3539297) (lf 909820594223661098) (lf 90169886736520)) (node (lf 131403519221931) (lf 8855401011470265925660) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306960629901) (lf 9298239979323086733370) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080994218401956012) (lf 1157540564901183538) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 44531361882121) (lf 8043492064049366286352) (lf 16375955498) (lf 44531361882121)) (node (lf 134702859460757) (lf 8855364983772758523934) (lf 134702859460757) (lf 134702859460757)) (node (lf 1744981) (lf 9372063002007264231514) (lf 1744981) (lf 1744981)) (node (lf 66528440148023) (lf 738668413341253640) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1270046982769180699) (lf 7379409281792660979736) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 103916399648939) (lf 9298113868637915480104) (lf 103916399648939) (lf 103916399648939)) (node (lf 67626072694859) (lf 1157536164438687758) (lf 67626072694859) (lf 67626072694859)) (node (lf 14020102025499227422780) (lf 6124994650483552600078) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 30239724216359) (lf 7600770212876601507868) (lf 30239724216359) (lf 30239724216359)) (node (lf 1056829) (lf 9298140893534214635566) (lf 1056829) (lf 1056829)) (node (lf 17114587343) (lf 1157562553523453978) (lf 17114587343) (lf 17114587343)) (node (lf 3375389) (lf 7748542319452104507412) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40134926016521) (lf 3449251) (lf 13288898630) (lf 40134926016521)) (node (lf 8781505959233624260750) (lf 7895963155152276619294) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858300615) (lf 9150548940839411433544) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507191861423) (lf 15973228654) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 46732801187861) (lf 7895990169053459496976) (lf 16376184902) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 9298239963929923944478) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65427317907539) (lf 747686057956655112) (lf 65427317907539) (lf 65427317907539)) (node (lf 140204310323383) (lf 747687707224096776) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 51129237069837) (lf 7895981166252251250712) (lf 51129237069837) (lf 51129237069837)) (node (lf 7010609527555859234970) (lf 7527055302971760164908) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 122610245001371) (lf 1157516373631746068) (lf 122610245001371) (lf 122610245001371)) (node (lf 115457138711704186097745982) (lf 801730903155294222) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 101716168335497) (lf 7895981168451274506268) (lf 101716168335497) (lf 101716168335497)) (node (lf 2105529) (lf 8855337975369133785142) (lf 2105529) (lf 2105529)) (node (lf 1810641) (lf 17248977060) (lf 1810641) (lf 1810641)) (node (lf 3457327) (lf 91269531746326) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1207006483456327693) (lf 3383707) (lf 129755929411658) (lf 1207006483456327693)) (node (lf 16174686381) (lf 9371729702649489375262) (lf 16174686381) (lf 16174686381)) (node (lf 8191291231262545068174) (lf 8855401038958056620110) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192107217) (lf 1107994370789785670) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 47832447000599) (lf 9371846788543219826704) (lf 16779149434) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 7379517376979811090472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 725160913262510092) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056315) (lf 108860778528776) (lf 2056315) (lf 2056315))) (node (node (lf 34636696870935) (lf 9371783742546483036184) (lf 34636696870935) (lf 34636696870935)) (node (lf 12685107373) (lf 9150404811357684154414) (lf 12685107373) (lf 12685107373)) (node (lf 8389369941) (lf 10805755926) (lf 8389369941) (lf 8389369941)) (node (lf 1056881) (lf 108861181181966) (lf 1056881) (lf 1056881))) (node (node (lf 128655344107691) (lf 7822239228152575868956) (lf 128655344107691) (lf 128655344107691)) (node (lf 126458200129735) (lf 9298122883533751631926) (lf 126458200129735) (lf 126458200129735)) (node (lf 16577781959) (lf 129753513467942) (lf 16577781959) (lf 16577781959)) (node (lf 3473729) (lf 1062958373777489942) (lf 3473729) (lf 3473729)))) (node (node (node (lf 43433863553039) (lf 9297843639466133225488) (lf 111061815083046) (lf 43433863553039)) (node (lf 133053390684339) (lf 8043618172535514284062) (lf 133053390684339) (lf 133053390684339)) (node (lf 14027432137) (lf 9298239993616737894484) (lf 14027432137) (lf 14027432137)) (node (lf 16309182643) (lf 1157560358258262098) (lf 16309182643) (lf 16309182643))) (node (node (lf 84628054252200188107210760) (lf 9372062961325334003728) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416622761) (lf 7600959370658021179432) (lf 12416622761) (lf 12416622761)) (node (lf 14564384981) (lf 725162012908371982) (lf 14564384981) (lf 14564384981)) (node (lf 140204578791643) (lf 11007000588) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 8191210140627843072142) (lf 9371900836136794882072) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523341879) (lf 7822347324439237607470) (lf 8523341879) (lf 8523341879)) (node (lf 6376087631) (lf 747686059164614682) (lf 6376087631) (lf 6376087631)) (node (lf 3424519) (lf 8781325800401094754324) (lf 3424519) (lf 3424519))) (node (node (lf 130304007577741) (lf 7822320292945868685340) (lf 130304007577741) (lf 130304007577741)) (node (lf 181425459019851) (lf 8043708259921224646714) (lf 181425459019851) (lf 181425459019851)) (node (lf 15906726091) (lf 1157536166317735978) (lf 15906726091) (lf 15906726091)) (node (lf 3342675) (lf 97866870046746) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 581641) (lf 3342703) (lf 134151828439082) (lf 581641)) (node (lf 96218744414351) (lf 9150566931048665137180) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132620) (lf 9372080998813587701818) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826572574799) (lf 141303620190258) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 82209907429036952849055752) (lf 7379454313390888255504) (lf 108863597101106) (lf 82209907429036952849055752)) (node (lf 9002857885867424759956) (lf 7896161313535881281566) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1531274456747122708) (lf 9372081032898448162936) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 1684415537855774774) (lf 7453124191697502322696) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 120409073885339) (lf 8043492068447412797464) (lf 120409073885339) (lf 120409073885339)) (node (lf 138001394393259) (lf 9298122875837170237480) (lf 138001394393259) (lf 138001394393259)) (node (lf 104576584825608357357895706) (lf 1071945231530573838) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067180253) (lf 7305586271203111387150) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 127005875314855) (lf 8855148809891132719132) (lf 127005875314855) (lf 127005875314855)) (node (lf 96718788214909369626001440) (lf 9372026949020989390894) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778321) (lf 141299190890546) (lf 778321) (lf 778321)) (node (lf 3490077) (lf 747687708163620886) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13490069641) (lf 3244411) (lf 15973253230) (lf 13490069641)) (node (lf 3288719377) (lf 6862963501421172195358) (lf 3288719377) (lf 3288719377)) (node (lf 114912858267791) (lf 9150566955237920948296) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773452495) (lf 17248993398) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14295441557) (lf 7822239221555506102288) (lf 15839346762) (lf 14295441557)) (node (lf 101717107859607) (lf 6862972514117985091624) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 10805641224) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372063017957968363702) (lf 891802895300214792) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 85837127663781805736230924) (lf 7895990173451506008088) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224218816401005428890) (lf 9371864818334892130348) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138003407855771) (lf 909815645347594260) (lf 138003407855771) (lf 138003407855771)) (node (lf 140204578889919) (lf 945846091231412238) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 828759099802157192) (lf 6715398554930970476572) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 9445588753034933305504) (lf 7822347328837284118582) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105561) (lf 765703206922960934) (lf 2105561) (lf 2105561)) (node (lf 3309875) (lf 93468555034646) (lf 3309875) (lf 3309875)))) (node (node (node (lf 112710479126669) (lf 3506559) (lf 1126010968523882570) (lf 112710479126669)) (node (lf 8855234388183685070992) (lf 7379517371482252951582) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8781650092016033906830) (lf 8855419053356566134862) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9445818464107209818288) (lf 945866983227408458) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 100615985504407) (lf 7896134284241535614992) (lf 1098989373040967750) (lf 100615985504407)) (node (lf 3825655861) (lf 8855256902879259574312) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571222) (lf 141298251169804) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827243499579) (lf 130851011411976) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 52231030431771) (lf 8043681219631762702360) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685058205) (lf 7896044228741662457902) (lf 12685058205) (lf 12685058205)) (node (lf 14832853205) (lf 1157536164975558678) (lf 14832853205) (lf 14832853205)) (node (lf 2105585) (lf 130851414065166) (lf 2105585) (lf 2105585))) (node (node (lf 33538124898317) (lf 9371765730346996776988) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912455614601) (lf 9150666024534118629430) (lf 114912455614601) (lf 114912455614601)) (node (lf 991345) (lf 134151559979046) (lf 991345) (lf 991345)) (node (lf 3195211) (lf 1126034057328541718) (lf 3195211) (lf 3195211)))) (node (node (node (lf 113810124972175) (lf 6862891436130552741904) (lf 16375922726) (lf 113810124972175)) (node (lf 1387141674337476628) (lf 9371783745845017919518) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 14027399313) (lf 9150566962934502342742) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028053) (lf 141303754883190) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 119307280507017) (lf 6715317487938654404632) (lf 119307280507017) (lf 119307280507017)) (node (lf 16711622825) (lf 9150485872852442087464) (lf 16711622825) (lf 16711622825)) (node (lf 14564368585) (lf 141298251186190) (lf 14564368585) (lf 14564368585)) (node (lf 138004481663163) (lf 97865930522636) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 270361) (lf 9371927857734559154200) (lf 270361) (lf 270361)) (node (lf 12819325111) (lf 9150512897748741242926) (lf 12819325111) (lf 12819325111)) (node (lf 8523604055) (lf 10805788698) (lf 8523604055) (lf 8523604055)) (node (lf 3457297) (lf 891802896105521172) (lf 3457297) (lf 3457297))) (node (node (lf 6936768500368374268044) (lf 9298059818845317169180) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129207314800843) (lf 9371873833230728282170) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 141303083253802) (lf 16040943787) (lf 16040943787)) (node (lf 3490133) (lf 115459056353306) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 319511) (lf 3506545) (lf 891810593760657458) (lf 319511)) (node (lf 105015105872015) (lf 9372026939125384740892) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028331806795) (lf 9150512912042392404040) (lf 61028331806795) (lf 61028331806795)) (node (lf 1648386740367253550) (lf 13288874054) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 114908697059465) (lf 9297915697060171284496) (lf 130853829984306) (lf 114908697059465)) (node (lf 1499191) (lf 8043744273325080887326) (lf 1499191) (lf 1499191)) (node (lf 134704470319253) (lf 137449759055994) (lf 134704470319253) (lf 134704470319253)) (node (lf 140204444672215) (lf 7305577260705321746440) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 981886983952629915) (lf 6420223625954293252120) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 138001528610995) (lf 9298140890235679752232) (lf 138001528610995) (lf 138001528610995)) (node (lf 121510733439131) (lf 1107974028549603342) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104127525053) (lf 8781325797102559870990) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 126455515512999) (lf 7379454319987958022172) (lf 126455515512999) (lf 126455515512999)) (node (lf 1564833) (lf 9371846808334429126708) (lf 1564833) (lf 1564833)) (node (lf 729121) (lf 2105508) (lf 729121) (lf 729121)) (node (lf 3522847) (lf 891802896239738902) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110511187435657) (lf 3375485) (lf 909835987386449990) (lf 110511187435657)) (node (lf 7583703081) (lf 6862972508620426952734) (lf 7583703081) (lf 7583703081)) (node (lf 113813078204559) (lf 9298276015816687157320) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372026984762366017742) (lf 1157536168196784198) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117110136348821) (lf 9371783738148436525072) (lf 137452510462026) (lf 117110136348821)) (node (lf 100617327796375) (lf 7895990182247599030312) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415315) (lf 909815644542287880) (lf 135804250415315) (lf 135804250415315)) (node (lf 9372058511608756486326) (lf 1071946880395362312) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 121506572230797) (lf 7379517368183718068248) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094124061) (lf 9372026947921477763116) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675162) (lf 1157509776696098838) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445881521099734106302) (lf 1125990076326559758) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 163831125213227) (lf 7822203199355556839452) (lf 163831125213227) (lf 163831125213227)) (node (lf 5839118407) (lf 9298086854736732602422) (lf 5839118407) (lf 5839118407)) (node (lf 9445732885817342951584) (lf 11141390374) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3359031) (lf 111060741341206) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13758734477) (lf 6346364587667236257808) (lf 1126015366570393682) (lf 13758734477)) (node (lf 168229171789875) (lf 8043600158137004769310) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436465169) (lf 9150666037728258162766) (lf 5436465169) (lf 5436465169)) (node (lf 16846332147) (lf 1157555959674814538) (lf 16846332147) (lf 16846332147))) (node (node (lf 100066162573463) (lf 9371873810140984098832) (lf 100066162573463) (lf 100066162573463)) (node (lf 3825639449) (lf 7379535391378320605224) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 801729253753634828) (lf 1777753) (lf 1777753)) (node (lf 1702429936633724986) (lf 7748524298456525225992) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 105014032031895) (lf 7822347312344609701912) (lf 105014032031895) (lf 105014032031895)) (node (lf 16980091037) (lf 9297996778346138517550) (lf 16980091037) (lf 16980091037)) (node (lf 14832804045) (lf 1071945232067444758) (lf 14832804045) (lf 14832804045)) (node (lf 3318163) (lf 7453376396575170412558) (lf 3318163) (lf 3318163))) (node (node (lf 130304007577771) (lf 7822257242551085383708) (lf 130304007577771) (lf 130304007577771)) (node (lf 114362699792520) (lf 9372080996614564446262) (lf 114362699792520) (lf 114362699792520)) (node (lf 991273) (lf 1157562554328760358) (lf 991273) (lf 991273)) (node (lf 3342667) (lf 909817295017689114) (lf 3342667) (lf 3342667)))) (node (node (node (lf 113260302041231) (lf 8043483056850111528976) (lf 8781596026274342125606) (lf 113260302041231)) (node (lf 103915996995749) (lf 8855337962174994251806) (lf 103915996995749) (lf 103915996995749)) (node (lf 185823505580115) (lf 9298239994716249522262) (lf 185823505580115) (lf 185823505580115)) (node (lf 1135043461982863572) (lf 1157560360137310318) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 7969822190145161576596) (lf 7600761203478323494936) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 67624059232307) (lf 7822347321140702724136) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564270233) (lf 1157518572252381198) (lf 14564270233) (lf 14564270233)) (node (lf 9372081034554964132026) (lf 15838838796) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1319065) (lf 9372080980121890029592) (lf 1319065) (lf 1319065)) (node (lf 12819292335) (lf 9298113871936450363438) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 1157536165243994138) (lf 8523603999) (lf 8523603999)) (node (lf 3408153) (lf 7748380189865518874644) (lf 3408153) (lf 3408153))) (node (node (lf 1433647) (lf 7896134290838605381660) (lf 1433647) (lf 1433647)) (node (lf 128657491869899) (lf 9150548933142830039098) (lf 128657491869899) (lf 128657491869899)) (node (lf 9224444023324234301610) (lf 1157560355573907498) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359067) (lf 137449289236506) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 1220749) (lf 3473761) (lf 801734203166572586) (lf 1220749)) (node (lf 91276186993368266130636814) (lf 8855392004271011168284) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306960629963) (lf 9298140900131284402234) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104127393965) (lf 891810593559330866) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9346855575561) (lf 7526983229984559317008) (lf 115460130095146) (lf 9346855575561)) (node (lf 134702322573461) (lf 7822347315643144585246) (lf 134702322573461) (lf 134702322573461)) (node (lf 133055269994707) (lf 9298239996915272777818) (lf 133055269994707) (lf 133055269994707)) (node (lf 2023543) (lf 5534653800828964536328) (lf 2023543) (lf 2023543))) (node (node (lf 50029859676187) (lf 6198817661073102192664) (lf 50029859676187) (lf 50029859676187)) (node (lf 67623924949035) (lf 9298086847040151207976) (lf 67623924949035) (lf 67623924949035)) (node (lf 52232909905947) (lf 891801246435426318) (lf 52232909905947) (lf 52232909905947)) (node (lf 1711438235534573660) (lf 7453151216593801478158) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 12148121765) (lf 6862900449926877265948) (lf 12148121765) (lf 12148121765)) (node (lf 17114325151) (lf 9298122879135705120814) (lf 17114325151) (lf 17114325151)) (node (lf 14967038159) (lf 1157555956453589018) (lf 14967038159) (lf 14967038159)) (node (lf 3277083) (lf 115458653700116) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1677860873) (lf 3375481) (lf 134152365310002) (lf 1677860873)) (node (lf 8781442908838841073806) (lf 6862945487022662680606) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028197523471) (lf 9298113886230101524552) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192058031) (lf 14094180434) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 29139004497941) (lf 7527055287578597376016) (lf 115462009143366) (lf 29139004497941)) (node (lf 65424633159703) (lf 9150566932148176764958) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653364884) (lf 725162012505718792) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310421719) (lf 7305586267904576503816) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 33537051025429) (lf 9297915701458217795608) (lf 33537051025429) (lf 33537051025429)) (node (lf 138001260109995) (lf 9298275998224501112872) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003676356819) (lf 90170759217172) (lf 138003676356819) (lf 138003676356819)) (node (lf 2089087) (lf 8781343811501069385742) (lf 2089087) (lf 2089087))) (node (node (lf 101716168335525) (lf 9297915703657241051164) (lf 101716168335525) (lf 101716168335525)) (node (lf 2105533) (lf 8855274924974350483510) (lf 2105533) (lf 2105533)) (node (lf 2105567) (lf 141301338374226) (lf 2105567) (lf 2105567)) (node (lf 3309867) (lf 134151425671190) (lf 3309867) (lf 3309867)))) (node (node (node (lf 42333143965709) (lf 3506557) (lf 1107994370991112262) (lf 42333143965709)) (node (lf 16174686383) (lf 8043564129339985739806) (lf 16174686383) (lf 16174686383)) (node (lf 122609439662223) (lf 7896161339924160348238) (lf 122609439662223) (lf 122609439662223)) (node (lf 9372022478413690945710) (lf 1071965573770756166) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 30238650343447) (lf 8855337954478412857360) (lf 15973843054) (lf 30238650343447)) (node (lf 135801968320663) (lf 9371729708147047514152) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164807) (lf 141303619846152) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812229816) (lf 93467615510536) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8117414157133615890572) (lf 9371765728147973521432) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8389107757) (lf 7822239238048180518958) (lf 8389107757) (lf 8389107757)) (node (lf 8389369947) (lf 1157518572789252118) (lf 8389369947) (lf 8389369947)) (node (lf 1056895) (lf 8781397854696597929998) (lf 1056895) (lf 1056895))) (node (node (lf 102266259734699) (lf 6862999529118679597084) (lf 102266259734699) (lf 102266259734699)) (node (lf 1035945575865450695) (lf 8043744286519220420662) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16577847527) (lf 1157536166049300518) (lf 16577847527) (lf 16577847527)) (node (lf 3375425) (lf 135249997512726) (lf 3375425) (lf 3375425)))) (node (node (node (lf 3154255887) (lf 7600743184681767469072) (lf 7748398214159633039398) (lf 3154255887)) (node (lf 133603213631667) (lf 7600896314765679738910) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027448521) (lf 8855401042256591503444) (lf 14027448521) (lf 14027448521)) (node (lf 16577880243) (lf 141303083581522) (lf 16577880243) (lf 16577880243))) (node (node (lf 13745439023113) (lf 9298122862643030704144) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639145) (lf 9150422822457658785832) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 1071945231396356108) (lf 5973385241) (lf 5973385241)) (node (lf 139105067032763) (lf 7453124193896525578252) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 7010483411371519295630) (lf 7896161310237346398232) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341883) (lf 8855337970971087274030) (lf 8523341883) (lf 8523341883)) (node (lf 16980353181) (lf 1125988427595989014) (lf 16980353181) (lf 16980353181)) (node (lf 3514795) (lf 7305586274501646270484) (lf 3514795) (lf 3514795))) (node (node (lf 130304812884139) (lf 9297996768450533867548) (lf 130304812884139) (lf 130304812884139)) (node (lf 50033081294923) (lf 9371846811632964010042) (lf 50033081294923) (lf 50033081294923)) (node (lf 8120770601) (lf 891806195512819754) (lf 8120770601) (lf 8120770601)) (node (lf 3227987) (lf 9224119719063502241818) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 122889) (lf 3211631) (lf 945849391242690602) (lf 122889)) (node (lf 97318524477583) (lf 9298122869240100470812) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062970472298815690) (lf 9372026955618059157562) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1135037413930401964) (lf 141303083319346) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 44533509398537) (lf 9297870661063897497616) (lf 135251339690026) (lf 44533509398537)) (node (lf 134702322458773) (lf 9150512888952648220702) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972369429) (lf 9298276037806919712880) (lf 48933972369429) (lf 48933972369429)) (node (lf 69826975031351) (lf 6124958618387998687240) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1270064576834273307) (lf 7600770210677578252312) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 103916399648923) (lf 9371900844932887904296) (lf 103916399648923) (lf 103916399648923)) (node (lf 50033349713947) (lf 945844441963970574) (lf 50033349713947) (lf 50033349713947)) (node (lf 1711438235534327868) (lf 6272568603073497448462) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 1324087980348211239) (lf 7822131141761518780444) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 466993) (lf 9371927869829187059758) (lf 466993) (lf 466993)) (node (lf 14966972575) (lf 91270472278054) (lf 14966972575) (lf 14966972575)) (node (lf 3391773) (lf 8781596016378737475604) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40134926082057) (lf 3506553) (lf 13557334090) (lf 40134926082057)) (node (lf 1450033) (lf 8043537107742221467678) (lf 1450033) (lf 1450033)) (node (lf 131405666967755) (lf 9298122893429356281928) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773485263) (lf 17248927854) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10537345173) (lf 8043564121643404345360) (lf 135253218738246) (lf 10537345173)) (node (lf 101717107957927) (lf 9372026940224896368670) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003847) (lf 1157516372826439688) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310192311) (lf 765702105733611528) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 51131384569883) (lf 6715398552731947221016) (lf 51131384569883) (lf 51131384569883)) (node (lf 9224227824150620029098) (lf 8043618180232095678508) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003676356763) (lf 801729254290505748) (lf 138003676356763) (lf 138003676356763)) (node (lf 115457138711701987074490430) (lf 11007016974) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 6789194545579406164104) (lf 8043555121041219354652) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1450145) (lf 9150485880549023481910) (lf 1450145) (lf 1450145)) (node (lf 2105565) (lf 141303754293366) (lf 2105565) (lf 2105565)) (node (lf 3195187) (lf 7305658333195195957270) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10537279629) (lf 3408255) (lf 1071967772995338314) (lf 10537279629)) (node (lf 11879653521) (lf 6862999530218191224862) (lf 11879653521) (lf 11879653521)) (node (lf 8781587041621250719886) (lf 9150548944137946316878) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507192107185) (lf 1157560357452955718) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3691241495) (lf 7600977371862391160848) (lf 16376512622) (lf 3691241495)) (node (lf 9076626847213796245654) (lf 7822239234749645635624) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 1157506477490077708) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827377979483) (lf 111059801817096) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 52228882915351) (lf 7600959361861928157208) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685107357) (lf 9297978763947629002798) (lf 12685107357) (lf 12685107357)) (node (lf 6241820701) (lf 891801246972297238) (lf 6241820701) (lf 6241820701)) (node (lf 2105599) (lf 111060204470286) (lf 2105599) (lf 2105599))) (node (node (lf 128655344124075) (lf 7896026204447548293148) (lf 128655344124075) (lf 128655344124075)) (node (lf 126458200178887) (lf 8855419040162426601526) (lf 126458200178887) (lf 126458200178887)) (node (lf 16577781927) (lf 141303083221030) (lf 16577781927) (lf 16577781927)) (node (lf 3506497) (lf 8781596017478249103382) (lf 3506497) (lf 3506497)))) (node (node (node (lf 5301854223) (lf 5829873768000938803216) (lf 115459861659686) (lf 5301854223)) (node (lf 133053390700723) (lf 8855274911780210950174) (lf 133053390700723) (lf 133053390700723)) (node (lf 16174948557) (lf 9372026969911710318676) (lf 16174948557) (lf 16174948557)) (node (lf 9224480056519836713138) (lf 1157562557281550418) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84628054252200188107194376) (lf 5829873772398985314328) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416622745) (lf 7896107275837910876200) (lf 12416622745) (lf 12416622745)) (node (lf 14564384969) (lf 1157507577135939598) (lf 14564384969) (lf 14564384969)) (node (lf 140204578791611) (lf 945846091097194508) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 1318945) (lf 8855401009271242670104) (lf 1318945) (lf 1318945)) (node (lf 4228243487) (lf 7896134300734210031662) (lf 4228243487) (lf 4228243487)) (node (lf 8523604059) (lf 1157516374034399258) (lf 8523604059) (lf 8523604059)) (node (lf 3260685) (lf 738675011216424980) (lf 3260685) (lf 3260685))) (node (node (lf 130304812884133) (lf 7896107269240841109532) (lf 130304812884133) (lf 130304812884133)) (node (lf 120410416455883) (lf 8855364999165921312826) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726059) (lf 945849391041364010) (lf 15906726059) (lf 15906726059)) (node (lf 3375445) (lf 7305712378589747757082) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 188431) (lf 3375473) (lf 1107978977828323370) (lf 188431)) (node (lf 131403384971431) (lf 9298140883638609985564) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062970472097464460) (lf 9371864833728054919240) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826572574767) (lf 1157560356110778418) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 79724190736521) (lf 7600815242275805528080) (lf 111062620389426) (lf 79724190736521)) (node (lf 9002839869819446395028) (lf 8043735266125826129950) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704738771155) (lf 88520216551438) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204444672243) (lf 5534689829625983565832) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 120409073901723) (lf 8855148807692109463576) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001394393243) (lf 9371909852132142661672) (lf 138001394393243) (lf 138001394393243)) (node (lf 104576584816600607743361050) (lf 1157555955648282638) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 139105067180221) (lf 7453160223793056235534) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 127005875364007) (lf 9150296715071022415900) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564861) (lf 9372062977818008420398) (lf 1564861) (lf 1564861)) (node (lf 761945) (lf 1343521) (lf 761945) (lf 761945)) (node (lf 3359007) (lf 765702106673135638) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11342651529) (lf 3277179) (lf 1999012) (lf 11342651529)) (node (lf 7583703087) (lf 7527046288075924013086) (lf 7583703087) (lf 7583703087)) (node (lf 131405666967695) (lf 9371927884122838220872) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773452463) (lf 16778535034) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136316053) (lf 7896026197850478526480) (lf 130855440597066) (lf 117110136316053)) (node (lf 135802102669479) (lf 7379481348182792060968) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 17248092168) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372063017957968232630) (lf 909817293809729544) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 86322065875085) (lf 8855220865286147522584) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227823600260169882) (lf 7896161321232462676012) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003407790235) (lf 141303083073556) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204578824415) (lf 1071946880798015502) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1400875) (lf 6862972507520915324956) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 7896134305132256542774) (lf 1630279) (lf 1630279)) (node (lf 1777825) (lf 1157518573862993958) (lf 1777825) (lf 1777825)) (node (lf 3326259) (lf 7748398205363540017174) (lf 3326259) (lf 3326259)))) (node (node (node (lf 112711552868493) (lf 3539327) (lf 129756466282578) (lf 112711552868493)) (node (lf 1466419) (lf 7600878300367170224158) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 9150566958536455831630) (lf 1712209) (lf 1712209)) (node (lf 1153054011731607728) (lf 1157540566511796298) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 118208171548823) (lf 8043708236831480463376) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655849) (lf 9150404808059149271080) (lf 3825655849) (lf 3825655849)) (node (lf 9076770979996205891734) (lf 747686058225090572) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1702429936701104218) (lf 16375676936) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 86441664369572614550798358) (lf 8855337958876459368472) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16980091061) (lf 8043618181331607306286) (lf 16980091061) (lf 16980091061)) (node (lf 14832853197) (lf 1157540563022135318) (lf 14832853197) (lf 14832853197)) (node (lf 3219847) (lf 16375726094) (lf 3219847) (lf 3219847))) (node (node (lf 11068316686594672508940) (lf 7379535384781250838556) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 119310502125705) (lf 9298239977124063477814) (lf 119310502125705) (lf 119310502125705)) (node (lf 925769) (lf 141303620091942) (lf 925769) (lf 925769)) (node (lf 3244363) (lf 765702106941571098) (lf 3244363) (lf 3244363)))) (node (node (node (lf 113811198713999) (lf 7379400270195359711248) (lf 135251071254566) (lf 113811198713999)) (node (lf 101716973740197) (lf 7600959365160463040542) (lf 101716973740197) (lf 101716973740197)) (node (lf 16174948497) (lf 9298140915524447191126) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028021) (lf 137454792482938) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 119309428007063) (lf 6862891440528599253016) (lf 119309428007063) (lf 119309428007063)) (node (lf 16711622809) (lf 9298059825442386935848) (lf 16711622809) (lf 16711622809)) (node (lf 16711885013) (lf 747686058359308302) (lf 16711885013) (lf 16711885013)) (node (lf 9372081034555501134042) (lf 108861046964236) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 270353) (lf 9298239960631389061144) (lf 270353) (lf 270353)) (node (lf 12819325103) (lf 9298086850338686091310) (lf 12819325103) (lf 12819325103)) (node (lf 6376054815) (lf 17248239642) (lf 6376054815) (lf 6376054815)) (node (lf 3490065) (lf 945846091634065428) (lf 3490065) (lf 3490065))) (node (node (lf 8707709976289488486564) (lf 9371846795140289593372) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119860593524939) (lf 8043735281518988918842) (lf 119860593524939) (lf 119860593524939)) (node (lf 16846250187) (lf 1071950180607967274) (lf 16846250187) (lf 16846250187)) (node (lf 3539285) (lf 15838953498) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 581655) (lf 3539313) (lf 909824992270172210) (lf 581655)) (node (lf 131404458746023) (lf 9372062967922403770396) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523106831) (lf 9298086864632337252424) (lf 44535523106831) (lf 44535523106831)) (node (lf 1648379043718479918) (lf 13288611910) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7674638256168252850316) (lf 6420241635954756255760) (lf 16376021042) (lf 7674638256168252850316)) (node (lf 31339772796967) (lf 8855401012569777553438) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269854716114) (lf 725156514947497992) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204444672183) (lf 5682272789415183171592) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 119859250954395) (lf 6715371531134182948888) (lf 119859250954395) (lf 119859250954395)) (node (lf 105015911211163) (lf 9371927866530652176424) (lf 105015911211163) (lf 105015911211163)) (node (lf 138003542139083) (lf 1157560353694859278) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513900345131196) (lf 738675010813771790) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 126456052383911) (lf 7600815248872875294748) (lf 126456052383911) (lf 126456052383911)) (node (lf 2105535) (lf 9371909858729212428340) (lf 2105535) (lf 2105535)) (node (lf 106390194915959185433296928) (lf 108862658322502) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3211559) (lf 909817294749253654) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110512261177481) (lf 3391869) (lf 945864784405479494) (lf 110512261177481)) (node (lf 7583703057) (lf 7379481342685233922078) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491851) (lf 9372062992111659581512) (lf 131406606491851) (lf 131406606491851)) (node (lf 9372026984762366017710) (lf 945864784204152902) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14295670933) (lf 7600959357463881646096) (lf 15839412306) (lf 14295670933)) (node (lf 135801968418983) (lf 8043564134837543878696) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441748119) (lf 1157536164036034568) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872528070710259286072) (lf 1107975677414391816) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 121508719730843) (lf 7600878297068635340824) (lf 121508719730843) (lf 121508719730843)) (node (lf 8389107771) (lf 9372080991117006307372) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029609626) (lf 90170759233558) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445881521099733975230) (lf 91268994875406) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 163831125229611) (lf 7895990175650529263644) (lf 163831125229611) (lf 163831125229611)) (node (lf 118211393167559) (lf 9371873831031705026614) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925351) (lf 17248337958) (lf 1925351) (lf 1925351)) (node (lf 3424567) (lf 115458787917846) (lf 3424567) (lf 3424567)))) (node (node (node (lf 112711552966797) (lf 6420151563962208682000) (lf 134156391841902) (lf 112711552966797)) (node (lf 168229171806259) (lf 9297978755151535980574) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436448785) (lf 9298239990318203011150) (lf 5436448785) (lf 5436448785)) (node (lf 16443662547) (lf 141303620386890) (lf 16443662547) (lf 16443662547))) (node (node (lf 117658348617879) (lf 7896161305839299887120) (lf 117658348617879) (lf 117658348617879)) (node (lf 8120639541) (lf 7600896320263237877800) (lf 8120639541) (lf 8120639541)) (node (lf 5973401685) (lf 10805673996) (lf 5973401685) (lf 5973401685)) (node (lf 140204713140467) (lf 8781559980984648679432) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 105014032031887) (lf 7896134288639582126104) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564735) (lf 9371783754641110941742) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 1157555956185153558) (lf 16980353237) (lf 16980353237)) (node (lf 3350935) (lf 9076743918260092289038) (lf 3350935) (lf 3350935))) (node (node (lf 103915460059301) (lf 7896044218846057807900) (lf 103915460059301) (lf 103915460059301)) (node (lf 118760746303624) (lf 8043681238323460374586) (lf 118760746303624) (lf 118760746303624)) (node (lf 598057) (lf 801734202965245994) (lf 598057) (lf 598057)) (node (lf 3391821) (lf 945846092036718618) (lf 3391821) (lf 3391821)))) (node (node (node (lf 113261375783055) (lf 9371648630159615164432) (lf 97867943788586) (lf 113261375783055)) (node (lf 103915996995733) (lf 9150485867354883948574) (lf 103915996995733) (lf 103915996995733)) (node (lf 185823505596499) (lf 9372026971011221946454) (lf 185823505596499) (lf 185823505596499)) (node (lf 1135043461982863540) (lf 1157562559160598638) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 7969822190145161576584) (lf 7822122132363240767512) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33539064422427) (lf 7896134297435675148328) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711884953) (lf 801729253887852558) (lf 16711884953) (lf 16711884953)) (node (lf 9298289549712696230074) (lf 16375709708) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319057) (lf 6346391615862070296604) (lf 1319057) (lf 1319057)) (node (lf 12819292319) (lf 9371900848231422787630) (lf 12819292319) (lf 12819292319)) (node (lf 14967070935) (lf 1157540563290570778) (lf 14967070935) (lf 14967070935)) (node (lf 3424537) (lf 7748398204264028389396) (lf 3424537) (lf 3424537))) (node (node (lf 25841409253391) (lf 8855364982673246896156) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 9298122885732774887482) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 1125993376136511530) (lf 130307900154029) (lf 130307900154029)) (node (lf 3318163) (lf 9224263834251578359834) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p37258 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14fa51fd1a500da01ac51f51a594ee01a45b05199a3320e5235dc65b0d691ade35b85c10d75468e183825ea3431da4406519f83220b228cec763105509661b08258a33705ec2b2805f02891fc642087f090131d9c404859ea3331f1c8cbc84d109546561f7853a8f734174287905484b30ce416a825904e70e5413987b910821f228c9c4fb0d91464623e918f822246363f3918b90461e126cccd9d1b320ed28c4c30920fd461e2398658a30b17ac3075183863a0ae4335826e99ab17ac3064cd399aa334c1da4db384920d4c0c081f49b6336c46d983b4a30305f48b385b5076945fe0c081b4a2fb20b43dd517b8cc617128bcc5f90b8945de2f591758ba217128b9c35304920ed207dc17d01f545c62f585c4a2df34ac69683b4a2db37846ef83b49b6b36d46db83b4a2d71e1c8b4c8130f491d5e1f487570379459e0be80fe82cf05e41bc8166a2cb0fac8b1c75b0fcd45863c4915f8ffe20e28aec5c90b89456e2fd85c4a2b317d42e251578692452a8aac5fb07f9454e2e385c4a2a317e419381cea29f17c42e2514d8e8e1cba8a5c7490aa60e5409a87c910821e3a8a4c7e7106b208c41a51478cce17123fcc84d0ff1451642687e0a2871d5c1f551418eaa1d443a78c650c2e317a89ec201040a33f289dc5b90b5e000420c51318b720ecc1d88057013d2b9e3aa875315ce2b742f08ae4a1e71994879475f8eaa1d4c89847598ebe1ea20c7c759031e19ac010913b0b9244f289fc00503e944f67258d611b4144ee0108759031e17c43a8874f0cd61be419382fb0dee140c0c5875507620e7c31e863f083607f41118443089238f46f4913987da44ae3ab81be8eb3063c2f8818b0eaa1d4c3a8874f074e0e7c3ac86630b8e1bdc37c90f30c7e1acc35a850305f60cb4255829d043644ac88880191a2144de26480e48eb30e7c0c785f10eaa1d443a783a70eb218f432185c10b921be419681c10c1644ba89ac1a3226733240028dae8eb30e7c0c785f10eaa1d443a783a70eb21bf437b832d0b82197431f821b0032346a3acc18f0be21d543a8875908760fbc304912f804239123acc503083644bc0c785f10ea21d3c2d785a70a7619a437c82fb0b8a17240108e4f1c7a1d743d887590fae0fb25eac7550ea617942f38bd4a25f063c2f88e150cba44ba898c5e50bce31ea897c5c50b920084704512b803234023adc8230fad063e3a8874f031e1d6c88dd11b0ded1d76151825e8eb71d6c3ae818f0b8a19743358e14a22719ac2e2475b8ea2170488985af0eb61d4c2da8e330cfa19fc14384a0a23b1d543a8911ca22738143aec5af0b4e1d6c29d8503031e1d443a791130b821be417d912b0eba38a2896c125021d2ee630d861717711d762e082570ea61d443ae847f08fa12ac246867d225e006468d912d03161d543a783ad073e0b2c74084af1c9610f488c86890baa2f62897c7530e9e0a7415186b71d011d762e087530ea21fac3ae87b504be097415182710cfe3a04896c5cd21d544ae3a987511cd239ec33e867f225312341389124a24f12bc888512584ba443c23e51238ffe1faa890c04919c9447e40987e8a23b078c3055113a226446e32e8e32a2331d543a9874f17b62f5430a8bbaa22f18545db5115840206ea889c18f0b89444623f825f221f1fac3ff87b4a21b39f42108e4ea1e71d4c3a783ad073e1acc35a84cb05911d6e0c787510e9e19a437c853121e60c9c3aa875b1c1e182c0f18d948eb7063c33485310ea21d3c37c90f3064e1d6a69cc0ab1a71442e2da85af001612a23adc5030eb5442600c80211a11441e1508d648eb71d543a8875b1cb2182c0f18da48eb70bec3aa87510eb60ffc3048e2aa2071d4c3a883ad074e19fc87f82908eb71d543a9875107d61f5c3ec87590eb61ec43c391030c1239cc33f910584e20972881c7550ea216e42d79103220216e42d780070829440e2dc85af081e1d543a98751075a0e9c30581e303d20a4433f8d6b021e34e40928ce8a203182c0f48410a1ff1d4c3a8849d0cf943e640987b2a1e70bec28187550ea243cc6fc90f90c1239c287cce5d0eaa1d441ff83eb0fb61d743d381bd03a2182c73850f3874e0e7c19687550ea243cc30482fb074e0e7c19690f90a060ffc86e87a70eba1f6c1f58e5f1ac2369287ec68f172d43e61d3839f21f20cb287dc68d18c543e66fd8d611b2543ce6d48e731ac31d4c3a882850cfd1e7e30f83ec8eaf1e9c30fc7ff0fb5063e3a8874f0b8617ac2fb85f91ac21bec72c85af0b4e14ec281818b073e0ec411285c30b7e360c6fa8e71040243e41f687d50fb61d5c3ae879f101e1e9c30f90f3060a383c137829d0bb2063a87cc18b0eaa1d3c1d6839f0836108472290f7079e39d42648d5b05a20a9c5a5861516a143de3a9874f098e1aca87ac09700fd43be26483ce9ac317e42fb85eb0dea396417d8d8321ea37ec73d818b073e0ec4112820121ba1e9c3ae87db003a00845c590ef1c9643946b04b8b8eaa1d3c5c58b8f0c2a0fb287ac5c3074e0e7c19687530ea219fc1428da8a1e737d486e8e70a1e3208c3d150ef8a1e39aa876cd871cba143c73450eb8042392a874cc5b0c2e3152873c6b30582134a872c5c321c7132424550e1803a00846a850df8eaa1d3c10b863ea1bb08040df50db8ea61d443a786b704c219fa86cce690402372a86bc3bf07b1) (ReplayFast.packedGroup 6 0x303c0a7814d02e61d443a98c910e8a16d41d6925d094631bc272808f01fa022c4bc8025018e02a49218d3915b61a1c34282610599023e3a787530eaa3244272923d01861d4464983490aa605cc92787450b720ecc1d883ad074e0e7c05280030146460493188eb12f21d84171877d0f92200c0778395011e167a251c74f0eaa0e7c2d380c3076605a455787530ea216d42d784a3016a02fc4bc80c918fe120429e84d5093e198c33f44a38e9e1d541cf85a701860ecc0b48aaf0ea61d442da85af075a0e9c07e8979019231fc240853d09aa128c3318327052219fa92ed23d01861d543a785b50b5e0ecc1d6800b000a03f44bc80c918fe022c6378ca589021282045c74f0ea61d5464883b3075a48f406185b501fa25e417185b90762493c05188eb0ea2324c1a481730e8a498c92e8761199e32943e4808b072949ae1d383b103ea1d543a892698c2236a2933c3a7073e17ec2fb8332a4cb1aa42e252618096339216fc2df04e947e62da85af23f148f63aa874f247a1d8493052638e9e1d54930c83f0ea2497e64983490aa61d14387525d8eaa1d3c2da83b3075a0294054810112f148f63a7875502e6493c3a98c910b7216d41d983b10efa48f44bc84eb05c603b401280a311d6496601583e3187548f63a78755247a2e84059874f0eaa1d4c64885b507660eb492c525b806e040291ec74f0ea61d54648877d24ae25e42da83b3075a48f492cc101007200dc57c523d87620eb41d3839f247a000c8c0523d8e9e1d4c3aa8c9107620eb407891c92479495e16f817309d6029c07551e7820e479a92ac7530e9e173c15f86670d6948ae0ba922aa4a7131c16646bb8ea61d3c35d477f905a1dfa927c009249d34e63a787550b6a16bc1d683a71a71493e1d883ad000206d492752518ea61d4433f47cb8f960e52927d1c7188934e6254829b18de34e45d0524d82ea03bc04a924b8efe20b43b952498b7216d41d883ad03660f8462247f58ece1fd23e1c7690f85491e1018dd28f7b21343de52458b6a0ecc1d6800700020402921c2e30d7e03bc417878190161e02714ce35095e38a2920cdc31bd20804724523f9bca38bc1008dbea47b485457c523b8eaa1d4c3a78c91187e318c6408b9707721864724523981b2459a91bc349026948d63a9874f0b7216d41ed8cb7246a30fa65bccb707a6388291ac3b1075a48542da85b907b62be290bc7550ea61d4433e85c30c152be63aa874f15f2178490b4af98eaa1d3c57c8c3aa4670ec41d6917ea4631d543a8860aa45f16fc305522d8f2e20023bac77f105a20123b2c7650ee91e5e4268796a45703bc9058134a4531a543d7882190662082913c7530ea21d3c32d86b30d6a19fc255829d04e211ec887825aa44b356c70783ad073e0b3473a82a515b5488e3a9874f0b9a1ad2910ce451cce12bc73a521f8ea61d4433082870cfd487628691d6a423383c73a83ad073e484290dc0a311d548369068e2aa43302cc3a98751016a1a1290bc5e71649485600581b4a41b1d543a883b1074e184490691bd051e001c0fa4af98bc62be2904c97b0d1a25ca883c3b1075a06c2622c7550ea61d3c6488b250bce30ea621ce17220e376260bc22b039d1de63b4877895f700040da48d191a21d3c3a98c450eaa310c1d883ad0bc2178c60b8afb21bf00ec0da48d18012234259ac7530ea216d42d7867f0d0a197c25048d18ea61d3c62287551886178c57d818311a127ee2fa90de91a31d3c3a98c450eaa310c2f08c170bc62bec90988d1241216bc1d983a7166a339402289fb0016051a909c5b907660ec401f80a2a423373c165920f85462b6a903c7510eaa481c308520d8eaa1d4c3a8867f0b861822905c78f10821df240cc765103148263a887550c2248243a9874f188a1d5462185e1238e305a904c7530e9e31143aa8c43240e060c2f18afaa40f0ec41d39205a37a07d2901c3b1074e061c00081faa4031d543a885bf0ba2182c73a82a71b9d47fe0f8860aa3fb0284000809ea3f70ec41d68bdb83622ece00281b295b71d543a9874f17b22f6c56d85e1176547e605284a895b716e42da83e30e9e1d545ec875317b6178c01d8adaa3ef144c72b51f586861c3a8f9c841107d47c605b81008f071da43c151ef8ea61d441d883ad0b8a19fc2e891ed830206c28f5c7550ea216e42d783b1074e07d42088610a3d304248f3c6d31b1947967418dfb060e3852322c7550ea216e42d7860b0c2217b420846438c8a16fc32151e3864a09a28f0c00b03f5477e1d3839f031e0cc28e1c66923854776335832904dd476e6fa8e710402373a8ecce53084239fa6b0c6611ac1475e1839110a3ab38bc71591d38eaa1d442f48608a3a30ca408c51cf8b920f3a8e6c15b0235472e87887e6a39316e42da83e2a38f16e42da800107c547162d783b3074e122408d804f0176051a8e1c7510e9e1bdc29a818ea383143423e51bf8ea61d4433f82711ac2384c183825ca37b1d543a885ef0c110b561b482d5072926c6124917e935726ac19f833b136126ae4d5834713cd46ee23683daa3730e7c2d3816aa36f167c3959197100146d61218191036546ce036806b121146c632e85c4a35f09040fc51878eaa461a8d6c663059934a62ae84108cb31d5432c4d279a52349c1da51ab921e01a449851a98f920e528d3c0d3127d469624284870cd2)) (q (ReplayFast.packedGroup 6 0x1d540458a1d028e0ec48f040b791a2493c3aa87510e9e2cf430891208117493c3a787550b720ecc1d883ad074e0e7c91e80c3016e028c8c088eb12f2022c46880471942039c667920d19d104ce8de81fa811716e4927808b024716bc20840b78116493c2dc85af016e104446840b782e61d443a787551926154c1a48025024631bc13287670266493c1d883a700962cf405b800503f502de927874f0eaa05cc3a88c930aa60d24012812318de09943b3813300962cf41ff80b712f21d4c64884eb05c60b7c0538ba1094648f40618745075a0e7c90386090e1e35840c085bf107e1d8441486bf0d0e0b3456d819f054a0a9c6dc44a38ea21d3c3aa8c930aa60d24012812318de099405b89790ea6324427582e323f20b7e0b98516816f099491e80c30ea21d3c3aa8c930692154c0b98753192216d41d983ad01fa02dc0528ba102621e443b187bb05bd0996045923d01861d543a785b50b5e169c1d983ad073e040c0b48aaf020a041c6078c890a7e14ec37a86f3248625e407e90ff1c65048e045923d01861d443a7875519260d242a9875319221d142da85af0b4e0ecc1d6839f09ca048c0818169155e041c644853f0a761b3423c870b10861d8c3f98493014a02a425141238e9e1d4c3aa8c9109ca1d44649923d01860d242a981730b6a0ecc1d6877112f203f40528131011e1e42045d23d01861d443a7875519260d242a98753192216d41d983ad0116040c1328025024631bc3b88979246a03f23b8c4e502e60b8c054851781de482c098412381161d543a78123191214cc081875119260d242a981730e8a16d42d79167094109963aa874f0116099463783b1075a048c64485330b6a16bc8e48c45036a145600584a084cb1d3c3a9875519220ec41cf83a7075a48f4061918112f20b8c27585b90766493c05188eb02e616d405492630ec21df492c80ee824748f4061874f0eaa16d42d383b3073e09942c985950ada15c42b58c61155e31fc0b6806300ea01e421e88eb172a136411a868702464954924923d018605cc3a787530eaa32443a285b507660eb40128003012603f43b989790ec60b8c41586be82471d543a782650ad631fc91e80c30b6a169c2b68c61073e0ecc2b88aaf02da10f426984790ea2324c2a9808b02060f942ca806300ea23ac03c8b95046a14543b587fd0a2e1b3426c86650a061224091811f0b5e0e9c19785fb0396497c0f19103243612a228ad23d01861d443a7875519260d242a9817307620eb41d3839f0ee21e340498131004a039c8c0897884cb140c0458123023e140c0458103247a030c091924f0eaa1d3c3a885b50b5e169c1d983b1075a0e9c1cf8515235a0c9408d816d246a03f43c78979014e02a45d08c6f04c2099456d80cd18fe499c92f84a91ac249b60fa860aa4cf1d4c3a785b90b6a16bc2d385bf0bda1ad426c843d24cb10641fb52358116040c3a8874f0eaa324c1a4855302e6029409887678f2a1d9c4239234a4bf493c2dc85af24bb10641fd52358ea21d3c3aa925ea35b022c081923d0186048c2d383b3074e0e7c19785fb22aa0fec8d6878f023605b421e921b800648d216dc2db06d20e523c7d23d0186493c3aa874f0b6a0ecc1d680fd199e1e3c4bc51ada47a030c92787550e9e16e42da85af07660eb41d380a501fa25e40538ba10522447420c42c9875a0e7c16485cf05991456281808b02060f9491e80c30ea21d3c3aa8c930692154c0b985b50b4e0ecc1d6839f0d9a0ca42fb85150dee1ff433186690ed60b3426a878d15b631fc09880cd014a128e07e897881170f9491e80c3249e1d543a8874f0b4e0ecc1d6839f02d22abc0458c89020e15c466884a312f2031c56d878f014e2e8490d8d8d0bee1bf437b82612359486e3a8874f0eaa324c1d3839f0d9a1b4c607826106611e3e3a787530eaa324417184eb0ea2324c1a4855302e6493c3a285b907660ec4098878f0ec21df440180ef0b3e0094046921a89471d3c3aa839f0b4e48f406183b302d22abc2b881070ea2324c1a4855302e616d41d683a701fa02940988d890f1a1dac3fe85150d9a1b4c607921f0661022e91e80c30ea21d3c3aa8c930692154c0b987450b6a0ecc1d6808b094625e407e9167814a34e60988d258f2a1d9c423870e8947022c3a78755073e169c91e80c3076605a4557875119261d4c64885b50b5e03240638c7f15b6128c6928c6f090214f426a85f70d521be2692c2e309d60d242a981730ea61d443a283ad073e12340548d890262349434282870f1e34e416644a3a47a1d3c3aa839f0b4e030c1d98169155e031c0648753192213ac04585030ea2324c1a4855302e60bec933924318de02a46c481311a4a1a1414387911ae61d8c88887f30925022e3a78755073e169c91e80c3076605a455783a7020a303c92e8c6f22ce25e405484a30d9a022c1995167a47a030c1d985b5075a459c00180fca4bb1d3c3aa839f0b4e48f406183b302d22abc0828c0f24ce16d41d6924312f203f43a78755073e169c91e80c3076605a45578105181e499c92180b512f1490e3a78755073e169c91e80c3076605a455785b50192031c63f8adb0902135435892649a731d8434388290d7d128e3a8874f0eaa324c1a485530ea632443a284e50e16210c047c7630fe61252045c74f0eaa0e7c2d3923d01860ecc0b48aaf020a) (q (ReplayFast.packedGroup 6 0x3f259ec6630df1145e2dc85af07620e9c0fc84150a2d2cee10a81ce966717345994b358bde4472599c66521ed2bae29984d09477000c254477790161dda50fc23f08c60242476c74f0ea21d4c64a808b0b7216d450f83e311d9287e3a787510ea6325404585e10bc6310401d8b2a943b197c8814a198cfe02fc33e49f7800e0b6a4bdc5531a4a48da4adc4c901bd0b6e16d87550ea223343088e2a919b16e42d78411083217b491842db87620e9c16d84e583ea002c27244a3a44e123433e42db816e040c2dc85b505b60294251800324320f8c04587530e9e23344bd85e112b5233604587530ea21d3c3a28175119a228c64a88ed8bc23102466c08b0ea61d3c50f85e113ed228e2a983491a711e5640587948f93196c2e247bb8b7216d43c7c3e307911c2e3a9874f0d1a033459488ed005232a22ffc7530e9e4822272c18716690b6e05b82db03c638aa16dc3a70b5e0ecc0a383b1075a1dc40fd85ff09ca17442e2866105b513961d883ad073e10a433083250b8a046413781cf0b9a1724168815b045510a61d683a705b70a4459a40b78ea61d442d783b307620eb41d3839f028a02dc45184e506660cc46b086610852174433f921f0362098456d870b03821e3c04587530ea21d3c3a28b2913522cac56381730aa60d2411b82db0e1e1e468f987c88f1f022c3a9874f0bc6287c5cb8ce1024a0634696470b8f2216bc1d383b3028a022c3a9874f0f761e3a214c7550ea210a4385926889cb02dc2dc85af031e197427288cd136617142fb85eb082926ce3aa87510b7e17444a6c60b1b9d233605b865d031e23342f585c5011602dc0c7865d119a17ac3a987510cfa19fc45185af074e0ecc0a2874f07620eb41cf85d123de336405f916f024a1e3a466c3b1074e07e421485d11b9d139632e83a7073e483427287711ac20cb421491bd0b9a174490844e5811623442d783a7076605143aa87530ea21d3c30887bb19ca287c272887f0bc617844d4921313ed228e451818f0cba35bc2e885c50bd6360a451c39f074e02dc19887e19ac235aa385c5b90b5e10a43c8915b082910a60e185c4816f16bc1d383b3028a1d443a780b7107e10a445185c3039a23343f087731b1a35ac0f1870b1442286436989e88ee71dcc50c89e90216266a3f0c5b90b5e0ecc3f0470b816e20fc21488a30b8623343a785b90b5e0ecc20a870b237223ae6c187738ee629d40838c08919b16bc1d383b3028a1d543a8920d0c121eec45ec7510e9e288450c89e90da639e2451c0b7107e10a42d783a7076605143a785b9114617bc2fd8415241a360c3dd8e791cb2144c50c48a3816e20fc21483b1073e07340e785c50b9a17442e4822b0e16228c6b081e32421228e2d785b908221dc241fc7510e9e19742fc86f8885302dc2d785a70a7e17ec29e865f039a073c21483a70766051404587530e9e16e41d883ad21fe171420c85d103c606c43c78ce11ad60ec41d683a7073e0494693442987620e7c1fc843d087617142e8822a816f16bc1d383b3028a1d4c3a885b90b4e0ec405b883f0a7e14f432f84290cfe00140c383f30146145a41fc0b70b5e0e9c1d981450ea61d443a785b90b4e0ec432e86f90b7e17dc2f5867d0a7610540fc84810a2e0f343b5c03501450fce2dc85af07e648c420c4429874e0ec40fa926b1b520fcc91840b78b5e0e9c1d981450e9e16d42d383b1073e10a405b8d6103ea35ac3b58c0913d2041c53a8da902d2485c41587fda43e12823b5c3a71ac216bc1d981450e9e16e43b58a190ee649ac3f0d1b90e1610423b5c3a707621d443a783ad073e042451086d31b6110a63a8874f0cba1bea05bc5af074e0ecc0a2874f0b720ec441f879d181202dc04f91b9117a29d40838cd119e2011404387fd227e32aa05bc74f0f3a30242d783a70766051441f85b50b4e0eb41cf84291b1a1c2c05b8d7d0a1a35fc41580fd02d234f44a68a75018e032456d925318011c2e2dc85af114510a6031874f0ea230541a4855318120edc04587450b4e0ecc1cf810714ea05a441588cd1cde1c2c2878507107a39943b5843d0fc22fd422d8428919b16e42d785130a22395c451c43d07ee0ff42f684189057197c871479d90561e74184830b1bc120fe3a8874f144228644f486d310561e7670083051c311da63b4879c905735c46c683071ae51ff63a8874f167e28ec59d91e71665145e3aa875111a2184428b47bb9b0633940928d368f231d543a885ef0c151e3e50f85e313511df604587530e9e304c2f18aea8ee704240828aaa8ee30ec41d3920703f51d8e3a7876313891d9e092916e8ec71d443a78b99171e47a45af47618212363228bc74f07620e9c67281f909ca21fc02588a289cb011c02489b284b3022c3a78745119a27dc4ad8be7173a05dc11f80a704b102de2dc85af08224832045c7550e9e16bc1d983a7249e022c50e81470006493c27280b719d11396927874f0eaa022c50e83a70b5e0ecc0a384a38ea61d4405c80bb0d0902de05b874f0eaa16e41d883b3249e028c47585af074e022c50e81450b6a331c0438d1b094625e40158c3b082210641ed85ed087a0ff4089807c8947493c3a787550116287416fc3a70b5e0ecc132c0af028d02de3a787550b720ec41d9924f014623ac05b83a70b5e022c50e814704ca002c90242658b5e493c1d383b30e9e) (ReplayFast.packedGroup 6 0x37648f08b4d1b060bec0df87a70ffe1f6c5c5850d1cda122c26491e7803a35925a6c5bf0eaa1d445a687db0ffe1e9c0dd8e2b03a2182a8f0c7550e9e0eb41d3839f065e0b2c70b830716be2d645a186152242440a419c6090c160174208480f9066203a8eac8bd247d2d362818b4b08360fb2559ce7f1bba08041d883ad074e0e7c5598e831ac236c2559d1fb15652d2e041811718c12ace7428ddd0eaa1d4c1d6839f1c320b2c1518b4d1696178c55951c98ea61d3c2dc85b507620e7c69190ff1a2e347c11487290116459c89e876319f2318c2e8916f8bc20f646105167811617042df87550ea61d443a78b9716f210846848d1b0bc6344c56391ef0c1522f645e8e249ae3178458948bd9ae218e40fe85c91a5a171c2e585bf0eaa1d4c3a888bd22de459c0df87a70ffe1f6c8e491fb228636a430483ff07d606e4367851715ee177461e51c98b7e1d543a883ad074e0e7c19782cb1756440c30483ff07d6143471a91ad1b9646be1518e0ca35b17042da85a7091604840ad84d898ef31dc3688c78a2df34b46b881fd0c7222f42e385cb0c26140c8b381bf0f4e1ffc3ed8d38a2cf0bec1838e0518c317041d985af075a0e9c1cf826d04de0b440ad8c6100f935c66b88e249b4b397c6b08da4a2b71a3c36e4cbf9b4a068c0028cbe98c304640278c609ae31d543a78643083617242e58d711661323e6478b230bce30e28a1c5b90b6a0f626d4ce731ac236a2890c5bf0eaa1d44304860b07fe07443ab51039b9e39d41518e0e97571d4456d8ba50d9e2eaa87ec4af1c19396636a86d311d9360e2e083ad073e09bc090815b05a135c62e585c90b7e1d543a88e2b0c12182c1ff81d10eae0c1c6928e091ad736846b08e4a9a4b00846df45178ea61d442ed85df164d06e63a9874f011617642ea8b2880eb16bc2d383b1074e0e7c199853f00ea145c7008ded1ae2144c0dc8df91a4a17442e682251cb237f2692cdf91bda1d443a785b90b4e37a4225842118b32fcc62d86d118b11d862ec8c848a2f16bc2d3853f074e0e7c19987511b06145c7328d7d06161d8487e8a488ec339741d8839f044a064c2e78d6b0ef9145e6c183a7073e0ccc2df87550ea20ec469285170c12182c1ff919b03a206ec3d387ff0fb60fa41f587611ae6144c11284210ba235ea28bcd251b0616bc2d3853f074e0e7c19983b10a2e17442e68225149246b43948e748a2f34946c185af0b4e14fc1d3839f066616e4225851717e639c42108e449cb31ca45244d259b060e9c1cf83330b7e1d543a883b11cf2182430583ff233607440dd87a70ffe1f6c1f487611a4a47626c1c5cb0b92459c2df87550ea222f46c186090c160ffc0e881bb0f4e1ffc3ed83eb0a2635da6c1c8bd0c26145c0df87a70ffe1f6c6c185131a730fac1ff91d4917b17242e58b3080eb16bc2d3853f074e0e7c19980751c0237b46b88513037237e43b18d39117a2fb269ccdf90ea61d3c2dc85a7089617341e08dfd0e5230dc2ed8c8c917b1d8c3a791410da2316a0dcc3b1075a0e9c1cf85cb0b9236d40108de880eb07f41d3839f066616fc3aa8751076201d445e81b90c12182c1ff919b03a21d843ed87ff0f4e06f43ce91031ac226ce02e81f4917b16bc2d3853f1cca35f472e830b04021d8c6e3918117e506e603a85af0b4e14fc1d3839f066616e40dc88bd0a2e39c4100876317e626cc2254bf38ea21d3c5f68bf50d9e2fca45ecd3903730e9c1d881b903f101d62df87550ea201d445e860900ba182a45ec5c9074e0e7c19988bc9663394c475c0211bb922f62d785a70a7e16e42da83d9228639e472c87550ea6360c2898c03180a17845ef45178616360a0dcc00903ed01d60fe87550e9e190c20d8d2d0b7e1d4403a86090c160ffc0e881b90eae45ba0dcc3b1074e16fc3aa87511a5a07f43a7864300ea182c89081f480eb16bc1d383b3028a169c29f839f066616e41d881f9082a01d428b81b9117a456c72c48bd93c249845f445178b5e169c29f875122862cbc598915b0d9e399203ac5af074e0ecc0a285a70a7e0e7c199874f0a2e22f403a88ea94931d3c4768b8f0da62d7a458c615116201ac52451ad8ea239fc46790fca30316e42d385cb0ba2112a8b7c5cb0b92459e6e380211c79456e6c185131cf1450e6c1830b1cf144863ce8d61220736241858e82a1ff16e42d38d2d08a143f65ab86cf16b943de6b08cf49383450c0de476187ca16bc2d3853f07d60fa46b987610ec7186c30c808a8ec31d543b1861516b2270436a87609ae7361c2898e7e919f361c1858e7e914f229c4678071110d35ae3948e62915f34f44468071115d34f6035806d148d34e62df87550ea2182c73c4d378eaa1d3c5498a8d0c2e2902696c5bf0b72169c67285c90899349e5b08c210c2e306a692c5d1044933a651f88be99cb1d543a783b1073e190c31e85cb044533860b980a905c203ba668c6710b89333e2c18742998f2d3487e8b8487bf0aec137837901b90f761ee85b307bd32ae23685570b7932a60be80d702d9328611b864a992b19ec2af8720992305ec0a34c7f838246ba630c0b9028d31161da827703e93106333848a98770d243864c158bd2191a5d0c59f245a05623c8c3430e9208c416ac2d50f222e8209ac173068a011409a4ba18e9215343874b9d8cbe127424447758b3e1dd40754b3f89e6)))) (q (q (ReplayFast.packedGroup 6 0x1d3c2dc85b50116304c2f083d917cd2fbe3b187550e9e2fbc30b8bf49663173459847a387620e7c3468225074e0ccc03a874f0ba632fc6918d170f4633c265fc5bf076616e42d785a707620e7c21e83fd07f201fc041853d02d213243b5c3c900a61daa3d4c7a90dba1f1441d4cb38b8209ba5a1c39f075a0b2c2df87550ea21d3c5af8b5d16861b3c5ab83ef0c12440a565c7550ea61d3c5a98b5f16b62d645a1868b0c2a39f23d1c30b19f2347c89e872916bd1a3603a85bf0b6a169c2e585c70b921e8c67e844307fa2b2c299868d09a231848fd8117242e32fa565cacb17ab37ec6b08d9295970e9c1cf83330b8e37f41d883ad0b9636d48b682cb0f3a0a8c56547a38b9617242e380750b7e16d42d3921308860ff43d18cb30a663184268811717aa370c90b9219803e350a90bc3b30b720ec406f807d1af7491465dc03101452f562da85a709a2450c8fd80211c9e2f5414e82a701ca35425eac3ad073e2b54168801301be01f40188cba95ab1d543a98ad517aa2eb42f18bae996717248a185cb23f61d543a983a7073e0ccc6598ddd1ade0c2c57385dd0bb2302a659c3a7073e0ccc2e480211ca635ec185923d15cd1e8e2df844307fa172c2e485c7075a0e9c1cf832f05961e8c29992172432350c6ee8dd91b8636e41528cb2a433172c2e385c9073e0eb41658d4b1596008472983071c1132ce2e385c90b6a169c26885cb073e0eb4165875115b62b2c18386d11c2e38342578bcc8f47172c1cf85c7075a0b2c1d3832f0eaa1d3c32181fd0b821d4c3a8879d159632cc6dc81bf0f46208c3d88d9584ba09c45d4c67f1bad2b2e2e587550ea62e9c5d485e323f62b2a659c5c90b8e172c8fd914315ce068c89982a31b2a00146594d4b98860a8c1538d4aa427172c2e49109a21233e256bc5d715e92b563aa875315aa2b5c2f08acca40b17248a1483387620eb40c281b080eb01d441951ef88421ca48b7c08b22de318a6fad143240a2d826a3cd470eaa0ec41d683a7073e45b416482a115b62ee45a248338b7e1d543a885b90b5e20cc6fa51e99bfa0ec41cf8225075a0e9c6da8df91bda16e42da85a71bd2112c2108b4d1a8e136416882a7096a2eda346cdfd07620e7c1d683a71b6a3804197916d05960a8c90b868ca37f17041d985b5075a09ac06e80b30062040265fcde91bfa0ec41cf83ad074e36d43aa87530b6a169c6a384d905a20a9c25a8ba397922b442f18bca917b056c909807a8d1b2b6c6f48dfd0ea216d42d38d4709b212d45d186d1179901d603a88bd0d1a34347328e5d197e17442e791811cc61ca48df8d55032606e26aace631c7a1d3c2da85a7169a355426c84b5171146fe7318e3d0e9e16d42d381fd0ec62d346aa84d9237d32fe45e8e5d0eaa1d4c1d8839f044a371c10091e90b9a47ec8a18cbf156e2b042f08ac2a3d322f472e8dc704020ec41cf82251cca1d4c3a791ef1cc531ce2dc85b50b4e0eb41cf844b169a13641688cc68d1b01d445e85b90b4e0ec41cf868d0b9e1734112844b18e62d3490c914323d248d490f923aa47b068c6d08005197548ee2e685cf2413482472452358ea21d3c5bc8b77245b1b443679138a43f10848708dc2a433173c2e687550ea649048fd914324321d8c902d2050c2e2c0c62e85e71835486e86d8e7aa433173c904c0211ba52c165818b050bc22bb2594c7530e9e2be459451c9834636ac0028cc2a2831d543a98dd31abe384c18382a1174e17545d44da99cfe08046ee4c7387620e7c11287510e9e348c68b8cf91a1244f42108b7916ee1b44559d1211a251a3603a88bd0b8216fc3aa875123922acc2e891810d1a4504639819703264824137826b05f648646d481b90c161ca40c38daa8c431ca43105219a3b2448473c52098e9e16d42d383a7073e0cbc90b84d92412481c394877d060e38246a58421237d48268ec92091c31485e0ad807d242716bc1d3811901ba013c0578c90a413394c2da85a709b235a48fcc4b5054a2eda639d1810ba216d42d383ad073e2d3404184d9198e0b340ca914323d231cc3949208a3d347645b04cc78ea61d3c66351418d1a17442e08e85221a47e48a18b61032e47a41374b618eaa1d4c5ba8b730bc22d82346c5d10ea61d3c2da85a703fa2d3404184d923c24504346914318e61d8c394920d98c6022c2f08c2098e717442e087550ea639246af84b5241a045c2458e690a1a30a463985e118e948362e885c10eaa1d4c13781952412482c3688bfb17fa178c573520b8ea22c543af8c2ea4132be491d468d8ea61d3c1d3839f065e0b2490387630e522b6c631868d18a5481e7248d5f1c2612d418382a5174545062e881fd169a47848868e7d23f2450c8a091e985f647a28a0d1410b821d541378195240a185c3688beea40b1d4c3a78af918c547e670b830723d3448473a51e18b4e16d426c87550e9e39fc7428e5323b235a425a91d598a6185c6264ab380ea22f455991c8998f331c8ea868b0d122d228eac74f0ea6331c56d868d171146fe25a8c52969b056c0414ab3917a0ec41cf8225156617048ea91e123d22d348fd8d8305f606fc3d188230f6206e43948e7b237e36aa8f4c3b1073e22f411287530e9e0eb41d3832f059647a48f7c72901162e5c2f191fb158d47a66e98e1305460c1c5a151e1917a0ec41cf8225156647542e985c11cfa) (ReplayFast.packedGroup 6 0x370c6398dc70a62372c257847f0fd2204c3d281bd03a22532639c421227244848ed4bb987620e7c11287550b72169c1d683a705960cb429b844b169a1a3456d8bb918e62d148868e6298870bec1d6839f1ba639f40c791c3065239a41658e130546444425584b316a6357a5aac76b0e9e17042df87510df20ca43d1c18f1b7d1dae2e4874f0b8216fc3a886f70df216d42d383ad074e0e7c165832d022e14d48a191fb09a22b54072868d9a96350c62182a51b7109963a785c10b7e1d4403a86f70a061be417d83b1075a0e7c1118cf91a3e063c8e185370652344468690ff1a5a0b2c6808d170546444410091670d12446203ac0751bc9096657c87550ea609643688ae71816179c5f042598eaa1d4c3a88c8e80eb1a3403a85b50b4e1e8c12c876b0ba2173c13282bd032a13645ac91431c722ca45aa4d779cda12c46b24b559c92007c6af4aeb96221d7c61542658ed6173c2e887a304b21a3403a85c104d62bac8a1826503262d545ac8b531c722fec594cd7715f21ca47368d650962393a57cc7530e9e022c57c8b290bca30fa6bbcab50e5235ae727801f1ac9304e36e914908fd2fee3a98e491cfa39a456a84af156a2c4e3458b130ebe30b25fac68b18f52d561d985b50b5e169c1d384d109b214cc0ad80dd023602cc922814684cb170413585cf0ba21d4c3a885b50b5e169c1d883ad074e09940cc84d9030a2d645a5c1b50006128433e829a95d71dac2e785d10f461a3403a85bf0e9e16e42da85a707620e7c6918d170452347c2298d090e520ff42998d1109a212bc663876318a51dae12c87a30d1a01d43a9874f07620e7c112876b0b9a2bac6918d1719f2347c1008729011617545cb4aeb8b9a16fc21e8b4b07f91dae1d8839f0d1a08943d1825900ea1dac88491fb16aa0b043588b5915d635ac55e90e1174f350c2588dca957b1d543a98abc95d749046d490d915d6450c8fd85c11abe12c455a920b0da2486c6c44b55a28647ec1d8839f044a1d543a9874f0b6a169c35b826509a614cc71c923f157e2e345aa8b90971b178c2f28b68957f1d443a78ac7158a1b3c55f4ac197222b045aac5e716cd1dae1d8839f0d1a08943d180750b820ecc2dc85b50b4e0eb43b582d116aa056c03d8b5b09a235ec06f4b5b8a6647125aac5bf0e9e16e42da85a71a46345c67c8d1f08a63424100872907fa14cc68884d1095e2e223b5c3b1073e1a3411287a304b201d42da85a70ed6099426c920916aa331c72780211bb12d662e0853309152d569208aeb840248623b5c5bf0b7216d42d38d1719f2347c2298201198e2bac1fe426582b646fc03d42598f461a3403a85bf076616e42da85a707620eb41cf82590ba2173411282cb04ca2b8421e83fd07f22d3403f853309aa1daa570c39f075a0b2c68b8cf91a3e340445ec729241d09962e685d10b7e16d42d38d231b523a1421e8cc707fa2d3429984d484b30e9c1cf832f0f461a3403a874f075a22f42e78e3904b2065c16682651a2e347c6808b5b0e520c1c5af42658b6a169c60984d104c9096603a868d0f460e9c1cf832f117a38e42e785b50b4e2d6412c8ba7182613445a98b5503262b84394877d156a0c1c87e8e0895c316d42d384d10eaa1d4c7278e171cda359418384b117fa2b842f18bfa96ab16d42d384d1198e2e347278e6d1aca12c45aa4ba787620e7c11491ad1a3d096603a868d0f460e9c1cf832f117a38e45ac85cf0eaa16d42d381fd16b6304c0cc84d116a6096439486171c9e385c7368d65060e12c45fd42598b9e16fc3aa8751076616e42da85af07620eb41d38adb244a1824305840907b207d46d9800b035203f464880a3196e09625adc5b90b4e114c680830717dd2d662e785b50b4e345c5988c1309a22d4e0ad80e4956b1d4c3a7808b1902178c58b48bd874e0e7c19787a30d1a1d543a785b90b4e0ec41128ba71c72487c45e86b10592099467c84531a0208041838b5f16b218545a94265876616bc1d38264917b01d434687a3074e0e7c19783b1044a2e9c71c87550ea622f45c68b5b16b2178c8fd8ab4971b16fc3aa87511cb20c1c5fa86d117262e3430a8b771c1e0fbc3044bf58ea61d3c2dc85b501162e5c2f08d76917b1d3c3a9921f0d6e01d434687a3074e0e7c19783b1044a2e9c71c87550ea216d42d3820119f236e41838bf50c2e30343678c030a6622f4269521f8d1a174a8d6c5b50b4e1ca46638aeb149145060ad81209aef0f645b54c138a6646b25d3c3b30b5e0e9c68b8e7f174e304c35882c904cb056c08c807b01be013c1324c13917a45025d3c3ad073e0b2c45e8b308f471a341d3839f06661e8c71c8ba7243e35dc18585cf1825487e2e785d10b821d4c2da85a71c9239f4467914304de0af40ca84d91abe1df457384b515ca178c5fe52138cfe39ea5d3c7a30b9e38e43ce83a7073e0ccc5d38c139826481e3948e3498271d4c3a7808b0baa304a5d3c68d1c5d2cc673e85b50b4e13649034ae58eaa1d4c2da85a718161a2c3448ba717f60af426c4abd970a2af42f18b828fc31d543a98c0b0d162e9c0ca85dd15c91e8e1d3839f06661a343aa875307620eb411287a31662487c3f092129b13374c8fd914323922b9a3f0c30b0fc2362290fc68d07620e7c11283a706661d543a983ad0f3a484e9098b5b16b2178c5ed8ab4a4271a3491f4bf58ea6)) (q (ReplayFast.packedGroup 6 0xe7c16883c5009a33c468f8d6518e62b540e0920099e31ca457c4c8d9a4a17341d6839f05a217246e98e7d1abe47ec642c2a715a930de0268d250b9217346c187530e9e32148aa83c1087a348c68b8d1f1a2233c43948511011632342f08c36990b013469285c90b9a360c2df83b1075a0e9c1cf8c851d0a36347378e6523f6143c58f8bcb15a636bc13081cd030e36c26d7c5c10ea61d4433f8e82990b013469285c90b9a360c6428e811ac236ba6c1c5bf07620e7c19281cf1b0608aa642cc850e5235fc8fd8b1e9aff33f48fb8d7e99fb14442868d7c990b34945e8c5c9179f39ec6b08daa95a71d543a98bd1179e178c5694b1f8ea61d3c0458c8d0bc62c7a5e5c7550ea61a3c3458c75190a2c6c1e185e518692b865708d2297572eac72c8bd28f0b0e7c1d682cb0d1a2b6c2d385b509aa1d4c8868e851cde35a425987851796178c67e8ad0a21b2b6c39491e6a1fb14446044bd38ea22b6c5d586d117a543de56d87530ea214345e98bd10da21a248884c878eaa1d440458c870da2300a86cc5bf0eaa1d4430585cd2402356a3f5c5c10ea61d443da87ff0fd611f4246867d1bad307e58385e5183d34960268d250b7e3906722911d1b412afe3a98abe9c1f16fc3aa87510c12182c1f781c1010538260e0860a95af2b5c12c4da98ea62b5c5754abf957e2e345604d898b7e1d543a885b90b5e169c1d883a7089601fc02881fb1a4f10443044c778eaa1d3c6934c4b8ea21d3c6288c530d9e312a614c7510e9e30c461486cf185d2ffe3a8874f18ee396460086cf17fd35ee73484b11abd35de2878c4a9a871d543a78e7d1cc639b4210850d1a8535be58c8c350bca2c6a6b5c3b1075a0e9c1cf8db09aaf1ca436e4ad78baa176456b4d4b8a260fb26a3c5e718b9350e8748b7098ef1d443a78c7717f132ee92283b30b720ec465d42dfa48a0b7a67ec5bf07620eb40d8911d1cf12c663aa8753186632142f38b1899eb17546024ac18eaa1d4c5604cd98bc62f8a5e6c39f075a0b2c3a88e7f1ba639f47098e69054612bc56d8bcd0da23206367911097f7287425448bd873e0eb41658e491ca6393c6e188bd1c112f5673e84b51abd2ea65d48bfb1c9d2ea65dc8d7695670ecc2dc83b102b603746bd807a8edf01342df876b99ea447468947678b7e140c28683fd1a190b266318b7504cb185c62e40758eaa1d3c8ea8b6e809b17042df87510e9e0e9c1cf80750df2013467e826517aa0cb2132c2650b9e37f42e88de90b9637e43a785c10b7e1d4437b86f90b6a169c29b81170a6a46046f884d1010612bc0cb8ba884cb1d3c2e085bf0ea21bdc37c83b1075a0e9c1cf8db5031e0ca408b916d04ca17242e6822523f637f4165808305460f0456a42658e9e17042df87510dee0ec41cf83ad074e36d40c785371bda1be419485b90b4e37a413285c7044a37e42258421169a351a132c74f0b8216fc3a886f907620e7c1d683a71b6a063c19486f70a6e1dac8f4404d80ea0134132874f0b8216fc3a886f90652063c2e685cf1b86005465780051b2109961d8839f009a173c2e382250b9a1d3c2e085bf0ea201d437c82fb0dee1d4c2dc85b50b4e0e9c19685370a6a112c1328b4d0592134c35b42659a2e342468684211565013603a804d04ca1dbc3b34c7b8ea61d3c0458c810bc230c25d4c7530106064c55a87850c2a2c4e5db868b189d1e163aa875318f61a2c5e4476f8ba216d42d3876f09a21d3c2e085bf0ea21be419485cb0dee140c17d875322861e145d48c8f032e064c57c8ad50d1e2c4a647c5d116960af40ca8bf518872ee45fdce41096635425facaf9157a185c5754bb9895e12d46ab4aeb8eaa2baa5a5c5c10ea61d442da85af07620eb41d3826b033206145a54ba98e9e17042df87510df21bdc194876f0b4e16bc29d875517520fbc3048e7497531d3c2e085bf0ea21be41948d8b0ede174472782fb0dee140c2da85a709a21fa40fe81bf0f4e1ffc3c48111003e052490b8d648f0b16d42d384d11cfa39247348d87095e11fc3f388230f0a044400f81491abe2d5615e80e48edf1d3c2e085bf0ea21be419485d10b961bdc28182fb0b72169c298844b0ede1fa40fe8e25037e1e9c3ff87db07da108471047e98b820ecc2d383b1075a0e7c041807f02d20af41358199030a00cc0da476f8b9638ba3b3d0f71a35099602685d10b961d3c2e085bf0ea201d437b85030df20bec3aa87530b7216d42d383a7073e0cb429b81170a6a112c26882652286485c04182c903262fec6b58ad515f21a3c3458c7b0c2a313a132c5b50b4e13442dc844b0ea61d3c68f8d171a1234046868d11084212bc6278c53010b1a2c888404d8e9e17042df875100ea1bdc28186f905f60ecc2dc85af0b4e0ec41d683a7073e09945aa822518861fa45dc8329031e35bc6ec8ba90a7610f41fc808300fe0ffc0a4808502221e1c029881319b2028c3b7804d00061d9a5d4c74f0b8216fc3a886f90652063c37b87530a62371c8fd8c7317ea09845d44c73876616e42da85a7073e020c03f816909920f2401a83e297eb1d3c2e085bf0ea21bdc28186f905f61d543a9841b07820f1489c8ad515f2185c3478bf497730ec41cf8225075a0e9c165832d022e020c8fd83c1078a2d4c4a6c68d15a91fa62df874f0b821d4437c86f70a062d5462182fb0eaa2ee4194818f1bb2) (q (ReplayFast.packedGroup 6 0x1d4c575875f1ae1081e3a980ff15f21a246148e8281ff29fc5b48069119102de8a885bf039e0c9405b81ca81ab108c72e40b78b6a169c26883b3009a018c8dc85af0a7a16fc3aa87530e9e16e41d883ad0ba606c4321844d07f644c48a180e501aa03fc65b80b7175a2ebc2f18acc81ab0ecc2da83ad000603f402040b78ea61d3c05b8c310e1617fa05bc68b0d1e30b2026c5c10b7e1d4c3a8874f009a02dc2e585d1040e1be437b82fb064e140c06a8d091a02345c14985311a1a10841f687d710461ec412e82710ed50a4e02682070e9e17042df87510df20c9c06a8d01065602dc2e78d1f0ba234241d991b90dee140c17d85b50b4e134468884af22220a7415280e519dd03563a785c10b7e1d4410386f7016e17442e5804d076616e41d882150396035429891811b1201fc00281e10145035605b85d1228601342df82150e9e17043a882070dee140c37c832705f6173c2e582a9053a065406a911d0ede1fa206ac7eb05520eb405b85cf073e0134103874f0b8216fc3a886f9064e0b3410a85d10b6a169c26887a301aa0cac3a983b30b5e0e9c50c80070526127c0a280c08fd71fac05b85cb0ba2173c3a785c10b7e1d4410386f905f6013419386f70a060aa414e87e9032a450c10a81cb001a07a43b747eb809a081c3a785c10b7e1d4437c80b70ba20c9c10a91430b9e0aa40ca85cb05f61bdc281829d0fd20eb43a983a700060a4433f85b50b4e13445fa8e291c951fa673e8e491c26449c73442a98b4e0134103874f0b8216fc3a886f9065616bc37b853b016e173c2e885b509a208540e583b307620eb41cf8199030606d401b82a901c605a23b7c5b50b4e13449108bf4855301342df80b7042a072c3a785c10ea2081c37b86f907620e9c03d8e0f012e07ea103c0b70b9e17442e5804d0b8216fc2dc85a7075a0e9c1cf82a90ede08540e581cf0662081c3f482cd02b62d3403d8b5b08951fa62e785d10b9616d42d381991566060c26c8b591b11081e15483a7073e16fc02680b70ede08540e783310b9e17442da85a7075a134410387c1859a1eb60ad87a381be32ec03d4207816e0aa43b7804d042a16fc0e585d12286073c17d83a7073e0cc43d185cf0b6a169c268818b036e0ec41d6819916a6060c0da8025006e000c1488d6b2266081c66347a38b9e17442da85a709a2172c73f8e7d1c92384c73484af18f61e8c14e819522221b3c90547a38b9617043a9875107620eb41d38199030606d4001829124251dae33f8d1a840f1ca463d8adb040e2ee41528d50855301342df876b055202dc2e785d10b9601342e085bf0ea61d441d985b90b6a169c1d883a7073e08540e581cf064a1fa422587a307de46f43d682bd04c213640b4867f090e01ec885805103f51eb62e083ad04d6066490189b08f4716e405b85cb0b4e174402682150b7e073c19287e90896072c2d783fb00ba10643b3d11d07620eb41d3839f1b310aa605b804d0b8216fc2d785a7055214f41928369839e065c13742a9816e173c2e885b50b4e13442e5874f0b720aa46918d091a2e114c68f8d110ece1ca42578c78855302dc2e785d10b6a169c26885cb009a17042df87530ea208540e78b4b22860af40ca82611c7219fc1548b291cf90aa62e785d10b6a169c26885cb191e39ea103c74f0e8a23b40458adb0bfe08dc1b4817505b2081c3d6881b0f9a1f041ca82a9068603345cf40b7809a17042df87510e9e02dc37c832b0f451eee28187eb1b9506e66dc82fb0b821d4c3a88d94816f34942e685c9009a17042d785a7075a0e7c05b82cb15c247ec0dc8a3b090e122c3dd83c9129a10f45a9853e929b0e7c1d682cb12991eee2da85af07821eec002800317f528ee2e6839f075a0b2c1e184c9129906e68fd85cd073e0eb416585bf0b5e169c0dc843d07fa0fe429e8a3b179237648f3815b17a52f262e6839f075a0b2c3aa87850e52377470c82a315aa44641e18689222e2f223c2c5cd073e0eb416585c90b7e16e42d78dd31c260a8c56a91c7083244746d541b9a3f617341cf83ad059617240dc8bcb1cfa37643c28b5302b60f145e9c07d197603725e5c1b9147616bc2d385390b9a0e7c1d682cb0b9220cc6ee8e7f1c320a8c3c28ad507862d4a419c729106528ee2e6839f075a0b2c57c8adb07862d4c34648339ba6384c7348e5d054643da0dcc5af0b4e14e42e68753074e0e7c19881b91d0a385c6c58d7f190e0c2460285e315c506e61d3839f066216bc2d385390b9a0eb416581b91bba36347378e651c32143c1518ad2837317341cf83ad059635fc5e98bcb163d02de0dc80b71c7106e669285cd1c6902de64288330b5e169c0268d25182e14fc61b85bf07620eb439480b71a2644740d881b8816f305c2e685c10b7e16d42d783ad073e10f465f83f918c20b4426484870792471c3dd80b7147531862e085bf0eaa1d44137826b15b607043058c7321b1305e2e485bf07620e7c1928c61182d321669285c91c5d31ce2e083b30b6a0eb426480e3227647c42434c618b9a17042df83ad073e0c940e7826f18c20b441e2807901be0b7c08c4c378b9a17242df85af0b4e0ec41cf853d0a720c940e7822b087a3182419cd250b9a172402685c1075a0e7c6c18c3709160f0c26482d104de09ac4198c731bba3a146428d6898e734942e0848b0786132464685cd075a) (ReplayFast.packedGroup 6 0x81e05b820716c1222e2df85a70b72013403185cb08a60fe456f888a915b39f470982a51abd222e02680630b7e072c456913111162a2403488d486d3169c2dc804d00c601bc2e584530b9e16fc1b481cf03262c4c24f82a922862afe12c8af90c2a2afa589c06f0b7e0da40e781930b6a169c582c5cf09a22b4a578c7550ea6313462785e315fd2b865898c5286d316d42d3806f0b9e13442dc804d00c6172c22985bf0eaa1d441b48ba922860aa451185bf0eaa1d4c0e58ae1032a2be442587630c2e31dc6a380b685530aa473e4ae187620eb40cc80e3030600dc0da43698b6a169c03785cf09a20da456fc19315a7450c6d44acd8ea61d3c6298c4f176e1a2c73a436986d20e9c1cf833105f616d42d3806f0b9e13442dc804d00c6172c22985bf03962b0c06a83f907fa44c408b88ad111701b4038888a95871d4c3a8874f18a6313c62880751cfa384c7348e7f0d1632021b4c06f0b8216fc1b4870b0b6a169c03785cf09a216e402680630b96114c2df87550ea216bc192853d22aa03544268ac30382182c91087d71cf12b0e2da85a709a21d443a7876b16f22ddc5b886cf093d21362d385af0a7a16d426887550ea61d3c0fe876b093e35fc62b8c5518b61a2430b8e7c8ed701d43eb8e7e80df01bc0268063073e0ec42e3822b228647ec425806f23f6450c02685c700321daa425c75315851dae031839f076208ac2d385b908a61d543a98dd3159a31dc57c80b7040f185c6a340b78eaa1d4c582406f8ba602dc1cf83ad059616d42d384d1009a018c2e085bf0ea21d3c1d8806f044634b4672829f0df2081c24f868d0e5e07fc6638b43060e385a397c76b1bf90bf63aa875317450a7e2e085bf0ea21d3c1d3839f065e0cb429b86f680df184c05b839f075a0b2c2e085bf0ea21d3c3a282070d1a01bc0e786f90c72127c8a191fb15f22b5412c868f0aea0db464d8e4f1c2e1cbc14f884b109a1f1c55f83b915820bf43688395047a2bda560c75319b22b9a55fc2590ea61d4460f86d10f472b7c2f18bf0893f394c24f8e8480df081c34680b700de0cac8ef468d8f463762037c20700de030c5698613016e0e7c1d682cb0b7e1d543a88745074e0cc4081914323f62be456a868f0aea0db464d8e850e5e2154405879b02ae1a34511c1c10c164882346c75315822afc5c681171445081e8a191fb040d01be56980b7073e0eb416585b50b4e1344026806307661a340b68ba9009a2d2452d863900de2eda569c0b7073e0eb416585bf03fa072c570914315a62be456a868f1c692bae00d8dc295c3450c1038ad387620eb451dc1830361081e2da85a709a236a205bc04d016e171c10391fb14762914566cdc3084e374a522c019009928ee026882300c60e7c1d8822b0b4e16e42298ab8915b018c3aa8753076616e41d88b6f17062e14522806b115a2af42f080a1007e2d92103c04d00c60e7c1d880b70b8e08ac2d385b908a616fc2d7870b039e0c9429e915501aa081c35891fb159a2ae2103c04d016e171c2d385b900c6114c2d7870b0b7e0e7c1d8822b039e0c9429e915501aa17043a9874f0d6e436c51d82c1040e2dc46bf8e82840f081c72482051b85081e5d382051af5035610380d51c912ae63aa875316e62dd42f18ab8959b169c2d7853d0b72018c22987550e9e2b346e18dd31b9637742138cfd21d12b362d385b900c6114c1028e4921da39745698423031a2c0251dc5a70b72018c22987530e9e1adc1608a3b040e01d251dc3b300c646e46c390ed1abe052c54e40b7816e28ec2e9804d1bb237f40ff83b1073e018c1118753240a47ec561cac1171a2b0c2f08ab6947702dc727804d00c616fc2dc85af0b4e0ec41cf870b1d0a28ec229822b039e0c9429e91551a8528ee05b870b1d0a37643a9920523f62b5c3858e851cda1d4c2d785a7064a14f46c591350a222c6450ccb1b0bc22bc23f5c32504dd1f5e3a8874f0b5e169c6298c5118961b4429e832517d502de2da85a709a2013403183b1073e02dc11187eb10461f5c2d385b9009a018c22987550e9e2dbc5c18b890c2a253600c8dd29047208c0ff82051bf1208e9238db68fd701342da85a709a248148fd8da90faf00643d1cdc3095e372a3b5cdf1095e37a23afc3b30b720ec402a809e8bff16fc3aa875107620e9c0fb81f50812182205bc0b70ba5081e21284271c7902de05b85bf0b6a169c26885c10bfe081c3af876b039a1dbe0c3826c8ed70ec41d681c104c22ecc0c4475f809a018c2e083b304de0c948dc80e4840f17fc31c870b016e16d42d384d1075a0e7c16882068e1717042df87510e9e0a4e19386f8840f310c2df911d196616bc2d383250a7a45541038bc71afe39e2103c5a70b5e14f43a78207052635fc63c45ff8b7e02dc88e804d00c61d543a785b90b5e169c0e581cf22a2190c0f08325089a14f492e42938b4e16bc29e8753040e1a2c6bf8c74816f0ec40268063073e02dc11585b50b4e134490285ff0e160ec41d681b1052517fe1d883ad036217fc385cda7095e36822ffc7550ea630ac61685e315dd127e2578e6e840f37741538d68816f16fc0e581cf22a20c9405b8261040d0aa672484af1cd1081e2e087510ea619fc1d683b3009a018c8dc85a70b5e14f42da84d10b7e1d543a785b90762174c0d88643240a11341fd9131040e0a4c7148da08527))))) (q (q (q (ReplayFast.packedGroup 6 0x174c696829f11aa17fc3ce8b590a660fec090811f228632a43af8af910962b5441b804103721a2c6e18caf07a623222ffc70b009a018c34385d31a5a235417e829f073e0eb416583b104461d4c3be914310962b5457381b90d1609642f28be285fb1a1c1d8839f0e160134031822300de17042df87550ea216e42da85af074e17fc67288230ba6212c55c83c305fa121c8e383e30006001425481f505b6182c3c28e708bff0ec41cf870b009a018c11190ff0bfe17241e08823109517fe46a806f0d0e0ec41cf870b009a018c11185c10b7e16d42d785a7074e03fc5ac853309b212241fd9143109606e42ff80db023602ec02d8c908bff01bc8a18af90b7e14cc1fd85c10e161d543a8826b15aa1a2c46485ff0c1644ec65b48c98ea61d4461e86cf186903fe1d8839f0e160134031822307660e9c8dc83332286212c0dc8a4501fd06e670081ff1bb903fe425875304b203fc2f085e5037103fe12c8af90ea61d4446480fe8bff061c2ff4a45876616e41d891fc8e171c2c2e885a70b72013403185cb08a6173c5228e4f1cfa109c51880b6948b1c2c2e885a70b72013403185cb08a6291457c80b701aa235453f8e490e52394a53fc4271c5d2916518870a947712d46ad4a318ba2450a2f3c25915f21d4c3a885e711932b042f186d115ed179e53f806b119102de3aa80b71462179c2f18c1a94631d543a98c5d0bca3072511c0d5143314cc1fe494d968a1d4c3a78b790d162dd246ac06f0b8216fc3a8874f113714c437b48378eaa1d4c3a88ad5031a0a8c3458b27164228643678e188e1729146e785bf223a36421b4c813106d081e05a80de837328c4034889a80df06e403785d123f506e63858369009a01bc2e885c90372208c031839f076208ac2e685bf0eaa1d442dc85b50b5e0e9c103884b1572109473183f9238e0f8c20c800524d9081e3858369009a01bc2e885c90372208c1038063073e0ec411587530e9e1cbc3c2808b172e1eee2f18ac68f0b1d543a986890c2a2e42397c7530e9e2de43448b748e17013403785d10b9206e44118063073e0ec411583c110950da6026806f0ba217244a641b9809a018c03785d1073e0ec42e4822b0b7e0eb40e58a3b0b7e0134031806f0ba20e7c1d885c90456073c2e087510e9e1c2c1b486f70656477c0dc436980de17341cf85d1075a1c2c16583690e5e013403183b10b9208ac10384ab0f0a331c00c8dd88f0b1d4c3a78763040a37646ee87290116318c2f18b088e170da439785bf009a018c03785d1073e0ec42e4822b039e17342d785a70e160c9429e91550f0a081455c84251cca398c3948d7f163d1e166ec8dcb1b8e37742868729163d0da6037872f0b7e013403185d1073e0ec42e4822b039e081c25585cd075a39f46e98e690966357c1b482cb1c26477c151832b15b639fc0728785022e0fe4419472f8b7e0134031806f0ba20e7c1d885c90456072c1d683c114761cba0dcc7bb03711cbe026806300de17441cf83b10b9208ac10385cd0e5e2354102884a91ab0eb41cf8dd915f21a3c3948ad51bba4544165472f8b7e0134031806f0ba20e7c1d885c90456073c10385cd0ea60eb473e8e6915f21a243478ad505961c2c19288d51cfe361c2888d6e840f01bc2e883b1075a2f6c026806f0ba21724103882300c60e7c1d8822b05fa0f0c42542fd809a018c2e8839f076217241158abc840f0134031806f0ba20e7c1d885c9045616fc1d681cb1476081c026806300de17441cf83b10b9208ac17e83c30e5e1d8c42548d580de17443858c368e5f01bc1e185cd0ba217241d6839f1cfa374c1b482cb1c260a8c56a436997a201ba17ec207009a018c03785d1073e0ec42e4822b0eaa1d3c17e8763170618545c442fd840e0134031806f0ba20e7c1d885c9045617341d68e7d1ba62af403883690596384c15182fc86d301bc2e48e690b7e013403185d1073e0ec411581cf076616bc2d3870b064a39fc29e91b91b0e144454e420780de17441d883ad17b60134031806f0ba20e7c1d885c904560da457883c30e5e31dc3aa8753040e2be2397c5d10b92374c8e480b686d30f041e28da880df013403185b50b4e0ec41cf806f0b96173c26883690452235439782a90406288c2138e4f198e0654569d1431095288e026806f0b96173c46a82a906d21cbc10183b1073e018c11485a70b72114c2da83d916c123561d8806f0b960e7c026806306d208a42da85a70b9e13442dc84530b8216fc3a8874f11aa03541fe850314461be4569819519662b7c582c763084e331c7274adf8ea61d3c73e8e691bf239fc7098307222230043458bfc95a7169c03785b51609288e026806f0b96169c2dc806308a616d42e784d107620e7c1b4822911aa035414f8ad3032a2d2a46ac5cf0b961d543a9874f189a314c62780751cfa1a2c2f18bb7032a2bfa1b4c5b50b4e01bc2e784d1009a018c2e085bf0eaa1d443a783b30b5e0da437c86f7065614ec8dc888b144601bc2e585cf0b6a169c268874f0b8216fc3a883690df20cac2d786f70a760ecc02680632372222c15485b908a60fe43aa81cb226223543b188b1116722cc0358a4c91ab16fc2d3804d00c601bc2e5874f0b821d441b486f9065616bc37b853b0b9e16d426883b32372222c5d482a911aa065407248d58b4e16e402680630b96114c3aa87531be9) (ReplayFast.packedGroup 6 0x39a47098e7d05521c2c04287d7039e08543fec01b1a2d1f5e0998e130b72169c1d683a7073e0bec19887d7053a0b34888850322aa114c10a87ac8faf0bec0998e13009a16e42d3883308a60ff428181172222039445640859cd21b343a9874f0b5e169c29c8e5d17fe143417d8c75010a31e216fc7d70bf61c2c16f88228faf01342e287fd10460b7c2da85a709a21b34099804d0b72198441b81cf039a085422987d717520af4071819f04d200dc91947d78d9a346c21387d6906f04cc02685b90b5e169c19282670a7a45542298833842a068216fc5b50b4e13443668133009a0ecc2dc85af089614e44198ba9057a068407280e3042a46e419282df023d20ce2d785a70d9a14e43a78c4b17fe10841928e631afe1ca463c48238b6a169c268814707620eb46ec868d0e522ad40d88d611bad1ff60998bce8f4708542e282670341051e0a387a30bf61dc23f0c7510e9e2cf23d1c0210f4617bc72247a380421e8c72247858b5e169c36685390b7204cc225878501aa10847058d0d228216bc2d386cd0a721d3c6bf8d7d190e0c2430a8c088f0b2fcc72c87848f4716e43aa87510b5e1e7688086088f0b1d443a78c58828f1e140a3804d0b8a197c3af47858bde44ba385c133031f17bc7384147831604cc2dc85b50b5e169c268818f0b8617e42f785fb0a72112c7228785028e2f343d1879d0e16127c73291d900e91c2e0c5839f075a0b2c5ff8d430e162eaa3cec18b073e0eb416585b90266169c2fd844b0bde17e42da84d105f61f8424f8e6523b22b320a3c3b30b5e0ec41d683a7073e0c94137826d0242047c168815b045602e40e38059028d1e160c785f90bde39142d785a70bf614e40c583ad073e23ac3c282cb23be440c5d547858b5e169c0c785fb0bf214e42f785b509a2062c475878524422ffa3c2c18f0bf604cc0c585f911d635fc2dc85a7089616bc29c85ef0b8616d426887530ea207143ce82610cfe48843b5878517011e762d785b50ea61d443ce87fd0cf91e8e0c5839f075a0b2c2da85a709a20ec4411418f8b6a169c268813303160ec41d6839f10661e8c165818f039e208e1158b5321c1063e0c58133031e208a419c7a3031604cc8ef832b1047008445e47e18b5e169c29c818b179a0e7c1d682cb1a8620cc6638adb0ec61c2c56147a3809a171433090ea8f3b169c2d7853d0b6a134409985b9089623ac6a18cc7109a1e163b18e7a8ee301342e2865b0ebf36b488e8e728e1712bc8d745ff8a060f0e17d911085fb144423e429f809a1712149c66d0b89064e33390e70d6904ce02689fb0e9e1d542fa863f0436442400c8aea81ff1d443a7866b052501be288847e809b0ec41d680ff009a17445ed404d81fe01bc02680630b7e1d543a885b90b4e1c2c2e5819308a604cc50c8a3101aa0a7c0d481830c1632dc63b8e70853f01bc14f8a1d1b5904ce1d3839f053e04cc17e832f0b4e16e402680630e16172c22980ff032a064c2e783b30b6a0ec41d691b90f3a2b2c5f78df91cfe2cc406e8037242a0402099c5a70b720134031870b0b96114c07f819300de16fc2d783b1075a0e9c0e581cf078628640c181b50002104409943c38b4e16e402680630e16172c22980ff03260a7c3aa875307660e9c1cf91b90662235406a8a31148a2d842ff83c28783296c03588b6853f03fc02680630b8216fc3aa87510b72169c1d883ad074e0f0438585d10b9e064c0ca845304d606140da803700021dc40fa860b119a0fe406a87850ebe36ac6f28203129a0a7a3c2c5a70b72018c22983b30b6a46e406e84d9159a1e140dc8e7c8ee317041d680ff0e1606541358185076206d4000803704de0f042d385b9009a018c2e884530326173c2df83b30b6a16bc0e583250ee246e420880dd1b5613644458b050f0b0ecc03191b91a6e06e46c5814b1ac91d7e2e085bf0ea21d3c19486f88e1747ec07f45ff8bfe01a445f85e111b117fe54685e114ed0fce549806911b90f0e547806911b50f0607f83b1075a172c5ed41b98ea61d3c0dc90fb15b506e6344868f177503fe026806307620e7c38580ff0b9608a40dc8a31109506e607f85d10b4e16e402680630b96114c03785bf0372286451883c083730e9c1cf81b90e160bf419780ff0ba2169c2dc804d00c6172c22985cf0ea60ecc8dc879d17de1df473e87e10f4601c453885e3144d06e607f85d10b4e16e402680630b96114c51881b911aa0f0606a80b6837303fc51883b10e160e7c02680630b9608a442580ff00de28c42e885a70b72013403185cb08a6173c38585bf07660e9c1cf8af9016e035403881b90ec628644678e7d23720ccc5728ae70bca298a17ec06f0b8216fc3a8874f074e0e7c37c86f70a6a0cb214fce631d0a48d46fe41b99bd2109c6fc40ff83720ec41cf870b009a018c111806f0b8216fc2dc85b5074e03fc2e485cd104639f442583c107862ae424591c7084a0f8c731800507f207d41f940ff80de0ec41cf870b009a018c11185bf0b72169c07f829f08a6208c5118ab8853f06e41d8839f0e16013403182230b8e37f46ec81ff15a503fe1d8839f0e160134031822301fe208c56940ff8e1601340318d2d11aa03fa0dcc3b1073e1c2c026806304460eb434382fd059606e42e4882310960f0c66341b98d0e0e7c1d682fd05960ec4385804d00c6088c03785bf0b4e)) (q (ReplayFast.packedGroup 6 0x16e42d38075010a199435984cb01fe17bc2fd844b04ca43cc06a804d076616e41d883ad042a067403f8033036a00240514265a4aa373a0c9c2150105063e33285c481ab007c00d8cee810b01d40a3804d0ea61d443a785b50b4e021406a85f90cc61f8437b86b50d660bec281829d0956134c1638db92222372a06ac075009a1d4c3a785b50b4e03fc2e185fb0d6a1acc26982c701a903fe3b8807481ab16bc2d385390b7204cc22581470eaa1d4c6e98ddd1b96371c286842118aa315c2f191fb1601021602687530e9e16d42d3819280eb1d443a780d50bf601d404286691135021603a80ff01aa17ec0428147074e0e7c6ee872f0662073c10a87e880eb04cc06a85fb093e063c04282a904ca1ff40268075084e46c468d40758266127c0c782a90ffa169c2da84d11046450c03a426584ca39fa0c7c0d50bf6127c1fe85b50b4e134407f8085028e013416f818f0d1a1bcc2e2418f81aa17ec0a3804d031d0b7e16f8ddc893f03542fd80ff0b6a169c26885b90266114c15482df0ed603542fd829e85bf08540e783a7073e1f0419842a981aa17ec0428147009a37740c7d1b11bad03fe06a85fb009a0a4c0a3808501fe37740998e7f01aa16e42d3818f08a609966918427093d063e07f85fb009a08540e788370b8903560428147026601342dc85a70896179c15480d50f0a0b7c3f44075831e1d543a980b71116064403a8b610d1209923f4c01b1a451e1602683a7073e1e14346833105bf17e40dc40d585521fa40a380850bce16e409985a708960b7c06a849f109a0cac41f801b1a35213604285b90266169c22581470bce1fa415482df01aa127c3a785f90ea216bc29d86f70ed719743af449f8b6a169c26887550ea63a1424f818f189e01d462685e303222bfa16fc5b90266169c225804d07660ec410a807f0f0a06743b585f905be072a3b5c5b90b4e112c73291d911710aa60a380850bce16e409985a7089616d407f8e851cca1dac8ec866d055209bc15e84d91ad2478425a88bd16dd1dae04280ff1d0a1fa40a385e70b7204cc2d3844b0b6a134442680d5093e1dac0c788bd83222bc207fc5f901fd22e62d385af0a7616d42688e651cde127c6bb8d8c909b16d42d384d10b7204cc225821522a2399424f91d90ed51fa60a380850bce04cc0268e7f0bf206e409985f901fe1ff42dc81330b4e112c026821510661e140e7829d21da0bec3f445e78b7204cc2d3844b009a16d41d6839f1ba637646e38ddd084217e407f82cb031e13440dcc6690b89063e0dc87530e9e2b82042c1330b72169c1d3839f0d9a02140c785e70bf6213445e872f0662073c10a84530b6a16e41ec88b8917b179c2fd8085009a0a4a45cc8b9084e341245cd20711171d4c3a7920c909b17ec0a385b90b6a0ec41d68dd90e52373c88e81b107b22be22f3c5a7109a16e4099844b031e051c2f3868d111521364268147031e16e409985a70896179c36683a7073e0cc43c2888b81aa222a45bc3ed0fb71b748af87da9117222c3a9874f0b7216d48b7484d828e02140c785b90266169c22585e70d9a0ecc2da85af074e0e7c33682a904da09bc15e84d90916121c29f868d02da046405e8c9101aa21344568a3b1ce922b62f781e90399035606a84211a1921363a8874f18a22fac3688c528bcf1d4c3a785b90b6a37648f78dc6831f02143668147026601342dc85a7074e0e7c6e9818f109a17ec3978331039e085422983fd0bce120c2e245e7828e04cc6e98085031e21342fd86cd074e0e7c3978331039e08540e685a70b72114c1fc9131076605ac68b8e131b0e0c244568bd501ca06448a18ae704b202dc2f285e6915b29ac5f5806b11711cbe2fd8133009a16e42d383b1075a0e7c50c8453042a20cc3e081cb033a0b3406d81830e5d21360998e130d9a1d4c2d785a7074e0e7c72e884d0a7e0cc46c38d73061233d4643484d826616e42d3844b0ffa1e1602683ad073e20cc3eb82cc8e5f06d4385c03300f5063e042866d0266063c14f468d809a0ecc2dc83b1042a01fc0e3819d05bf014401980a2855319b402683b30b6a16bc2d383ad073e0c9429f84890916136415e8833033e09ac0b580bf24b60372042c6cd028e04cc2dc85b50b5e169c26882df010a1a342f785fb089614e415492210e151a3604282df026616e42d3868d109a1cbc0e7821508a6450c4118729095e2be46888191084e06e2397c2df010a1a344268ba90f0a16d42d384d10d9a04cc2dc83a7073e0cc43e0845307fa29148a1811701ca208c3a78729095e2be46888191084e0fcc397484d85be021434687850b6a169c268884d039e085444585b90b6a0f6463d484d8b6a169c26886cd026616e41d3839f05f60cc43e0845307fa140c426888b8e52208a426c74f18a6109c6098d108f8301341d6839f042a1f04419468d8b6a169c268814707620eb46ec868d0e52484455a911d03611e1604282df0b6a169c26886cd028e04cc3a9874f0b7216bc1d883ad074e0e7c225853905521c2c5d4878506621f5c4118729095e022c72b84211cce318c88e85e30bc22c2486f8c209047006c68f47d7842a2d32385c5b90266169c22586cd074e0e7c6258bff01aa1d8c21083311a1a398c10a87291aa90aa62d785a70d9a14e42da84d10d1a371c2108c4a810b0b7c2da85a709a21b340a381331ba6) (q (ReplayFast.packedGroup 6 0x13c03d44a3894637943668807179e01342dc85af0b4e0eb41cf82d11b7e0804524853f0a7243bc26487ad08a1128e12d8bcf0d9a201c2d785a716660afc29c923f1491096e36684a304b6205c4fb8dfa84b70e7c1d383ad0762128c8b68ded0d9a0174403804d0ea61d443a78b3324461acc6f8829d09561434888847f0fda1edc12d827116c1128e5c58e350d9a201c2d785a7166614e42514b8b8e5238cc4fbc80705b600244fb842896c319fc8f244a380ba201c599804d0ea61d445b08e0b1cae128c72f4b6180ba201c911804d0e9e1d4c35984ab053a2ccc5e787550ea22d847348e0d060e0ecc16f825f0ec607443da86110c3e0ffc1f44b618a1a475c709847f0fce1d6c1f6876317150b265b087550ea61d3c1644bef96c21d4c2dc85a708a220745ba47618eaa1d4c2ee876080bb38cc5f788070eaa1d442e1860b0c122fc402e475f8ebe37ea5f8c65d0cb6481c71c405d80ba0b6a5edc32b039d2f4e1f78538903f01340d09106903b0ec41d683a7073e44f45e98db4902f38043948dfc90070c940e7470580ae104211bc2371006205c40e881f232e113c40487050e59048e30485b902452b962868ae497a7080c1008cf8972f0ffc3084b919032214a5b5c1a903392d863b187550ea61d3c5c88615172d201e7108bd317de38942108806904717ac8d848078b6a16e41ec8bcf0b4e2f4c2258bef16d632dc03a8bdb16c2208c5f885b50b72169c5f788070b5e080c5d64bf1835243d48f54bef979e38ba5f5c5ed08120fe25edc84b0ec602da5b5c7550e9e31dc3b18b670c2a2daa5e9c3a700ea1d543a885ed0c160ec4304840903ea060c5e94bd5860e0b7a5e9cbcf009a06742da85b907b2208c4254bd1809a06746c88dab1b2608044254bcf809a1d543a78bcd8bd218fa5e5c5e90c792f2631d873a978f0bac364438f82ee1f4c3e887650efe024c1c780ee97770d3c0a24bb98aaa14fa5dbc079175d0a0e3358282976703541148243033d2ebe1c1816a975b340c68285bc9757004c00e8ea4975319a429a8488974f020c03e8ba3848a028a5cfc0131db92e360098ed0970b004c00e8ea693f707f44fd4ac7860a2b1a5c1c65d16412e0606e8b7389e604025b7c70d16d347cc8d44283850609b25b2c53515cd2d6e152825e96b305a40414b4b86a609041da4b498b920f2a5a1c65d0cf61bfa59fc4d101bd298e335827d14c52cf606e84f309a12cc612984770cb12ca623483ca964f46643964b21850a09aa58cc473162700141f14b058596037237ec6fd0fb92c0618283b295c300545704aff86fa08a2169c6ff0df20e043e042cf85a60e641674af18cd2453a575c51b0a4e16f2573c66909152b968b2847e95c3003c7984adf87da2b568b1847c95a7003c7894acd823605ec09e85bc91bb143c46e46fd8eb206ea37dc6fd0b861bea565c0151d452b1e15183b295871e6c1ca4abd88362d3255cc41b0292020a55ac50307d92a3e17d8118951b19ac53fc5f122b929de0ad807a94c70c441364a5b834206740af8a3b85ce0b32518c31706460ed2513c56706ba3242511c5cb0422287e0d2819c943b12bc2598f9c93f70a740d0497b87da2536255841b079d23ae28783cb079a106c25588dd87da458c42648db8a1e459442648d9846e1f2a46ac2210339233e287884d060a1f9c88890f1053a06fc0fe81a0919b0af48ee48c9860a0b7a45ec5f10b9246c245cc80910a922c614288a38cd60ca4136489b8a1e0c141f6888b84be1edc3ee484d8a1e11fa420c64b10321f4a41fc353188920de30d88b0905b05cc4bd482380ea48fa40dc1732295204e0b988a2901b46cc8d5480b82e6455a403c0751bc920162738ce090071d3465048018e9230ea3ffc74b23e91ff60b992368ff70bb48b947c585ce467a098c17302611cae3a3872a8e5b1d1c39646bf8e961afa384c7490e1102560bb8094812305dc04840ef82ea03ba075c17501d503b60ba80ec8e1f1d2438747078e921c1a386c7490e19192e3a6864a8f37202c3cd47b78f8a1eda3c5c7c50f151e263ff87888fc7206c3f147ab90361eaa011c82d00451fce41687fa8fd320b43f947bf905a1efa3efc8410fbd1e1e40987868b3f20342cf47d3900e167a3e8c8050b3d1f3e401859e8f9b20042cf43958f9e0e523b6c7cd0729008e3b680228f8f1d54026874f0c79055e0b88156812705dc049415982e205623e0c74f199d1ece3a88c948f0b1d4c8c9477182fa2cfa3b5c34d18fd1d0e0bb8a1e8c8b0024322474189ea46ea39fc46d1a51028e0bf80a2814305fc050414382f6050a04fc17f013d05060bd8140828b05ec0a2473d809a43ca0b6c17902d905a60bc81688caf1d5432b46558eaa1952329c7550ca504060be810081fb05f407e47258ea21c92365c7530d951cee3a787428d931d4c36446c78ea61b1a362c7530d8905ae0bc816a8e5f1d3c3a047238e9e1cfa390c74f0e791c7e3a7873a8d771d44391468d8ea21c82344c7510e3d179e02686ba89a70d648cd42df84be0b7c0de449f872a167c8d087d088ab1f1c1ca444f872a1f4c3e843b384be06fc16fd1690f650aa60ad807c84cb172422483ce845b025c03d4227895e051e286813387da458c23f40ff88aa169422740d5844e0e6c11640858cbe171203ac0750bde38aa03ace41028e04cc02687530e9e) (ReplayFast.packedGroup 6 0x37ea359c29d076638022f3c5b50fc2028402687550ea61d443a786b50d6e1994255860907fe3a0c5728e6a8b4f022c05b82590b6a1f8412b80a123c9063e04580b704b216d43f0825b009a16bc2d3818e8b6b095c050804d0ea61d443a783a7073e0bec197832d0cc61bdc35986b50a0614d4255829d222239aa12cc08b016e028402685c50cce38520c7c18f0a7102de04580a104b6017402687530e9e16e42d785a707620e9c1cf85c30bd217ac35a8225032249541978e8305b614e4599844b22862afc7098abf04b237e41838ac08143096c02e804d0ea61d443a785b90b6a169c1d883a7073e196c2f386b30cfa123405085e90bd608940c89255065e1bf416d8e651c32489c7378b3307b2112c8ec80b68dfb16bc2d384810a71028632d829e8117096c02e87530ea21d3c2d785a701421bf423c808b0bd61d8c3af865d24621be437b867d0cfe0bec0e085030a7612341388329224a37823afc0a101161d8c2f5875e8ec717ac02e81fd0eaa1d443a7860b0c1207441ff81bb0f4e187c1f585032235022e0458e388dfb022c37e8e388ec301343aa874f17951bf605087611cd617ac02e81fd0eaa1d443a7865d2462182437c86f703a207041ff85031be21bf41f547618bd601340dc40a18116096c73285eb0142397a3a2c5e90b890fa637e83e8830319b4137408b83021d1404542db85b61d823a2c1b704b61d120c0c25b0eaa1d442dc85af030217bc31e88ad1a4d1d863be8e59163d18f62f7805d0eaa1d4470442db8eaa1d4c3a882db1cb21b3c6068c110bc62ba216dc751190e0b6c2f18b1d0da22b8a16dc7530ea2322c3688c048303022c3668dfb030237e440b9143238e0b6a0c0d1d307fe1d3c2f4804d0eaa18f420d923104b637b436687530ea216bc2d383a7073e17141f486610cbe1f6419785391be2447c286847d0ec2321c24685d50d0a364c0c08b1a875b1d543a891fe8247096c3aa87510245022e1d6804d0f7638d404587630cbe0fcc6f247639b5a2cd46fd408b81161ea402e81fd22561d8a3ddc08b0f521b3412d85af0b4e14e43e3850d0f7639aa3e3c7550ea630d42ea8c328f771b3402e81fd009a1d443a783a7073e369c59a8d61065e37c41e58be717ca106c91647a984b63892045c7530ea21d3c04585d5187a1b4461f408b8eaa1d4404586d118711d8e3aa87510f521754045876318711ea63a987510e9e30f461f87638d9e1ca469c43ad80ea379403a86cd0eaa1d4c1d883ad074e0e7c7198d991ac23814197830717c617545f044e5806a01f2251c43d17d510a63d481be84b7128c71985ed0eaa1d441d883a724621824204825b00ea139212dc5ed0ec61d443aa86090812096c32d865f0d9a01342da85a705b60f2c1e784d50f761ffc39484288f7716e42d785a707620ff429e815b059201f2214c5ed0f8e096c330805d07620e7c1148d17166a003c3dd84288fff096c32d86610bda1f1c02e83b1073e08a468f8b35001e201c21447638bda1d443aa86090812096c32d86610ec601d459a843b087a10a416d87ff0e52347c0078807800633223ffcd17001e1eee0018cc28ec701741d8839f0ec610ec21e82288ec717b43a887550c121b341d3839f04b61984197840924620ec40fa87530b7216d41ec818315ad128e2f68e33014238e212dc5ed053d028602691b080bb01742f6825a80bb017402680a107e717bc2e243e78bde07a40e5425b80ba0a7a050c0a100ba01342e280bf8bd638e2050cbcf1c5e201c02685b9179e169c05084510e8a0f2a050c25b00ba201c02687550ea61d443a785b90b5e02fc03f80a124461acc15f83bf07ce10448f586111ac2060c4258dd7040237ea1f3cbcf07620eb40048001035e2f42050d207014103660e88b96817f16e41d880be814316e41d880a1017f02fc8f58005014502fe3aa875115f50286366839f074e128c1998807179e017412d80d9014216d42d7807b00fe045c2458489077e02fc92884a92216001c8f540bf8b6a16bc13080bf0952358440f8af881432ccc1cf804d0b72169c22890ef02da028413081a115b629141f98cf91a3e0a9c67740a18b4e0e7c0b6804d0b720ec41d6826b05a206741e583e707e600fc05043f38e9e0fcc4598b7887e71d3c3b183f287cf16e42da85af0b4e2eb206cc6cd073e0e9c251833304b61eec13085af0b4e14e4403804d01b20f9c1e68745a38e16e42da8b1323d50f9e2d785a70a7216e41d883a707ce036c03d811b009e324400180a287cf201c2da85a707620eb426a82bf07ce0efc3a28009000206bc57c47458eaa1d442dc85af082247ac308818315f10f9e403804d0b720ec41e5807f238e0b2601a80a281b3201c5e7804d0e9e16e42da85af0b4e11441e583cf01b2135415f881d238e2e3c5bc841105b623441f38e5e81b30b24476808b0e9e1d1415e80d901b6207449c8a4d171e2d045bc817509d615ec2a387ff08b627de8f987ce8f771b342d3825b073e0e9c2518333011601744038bcf009a1d4c3a785b90b6a068435a826b13ee13545598451103a2fbc1e591c714921eea4fbc05d04b609ac02688070eaa1d442dc85af079a471c20891eb030e1842251c25b00ba09bc12d84a300ba27dc1364afb80a2014c3084a498eaa1d442dc85af082236cc30849f7809a06741d883ad030a2bec8f547ad8232)))) (q (q (ReplayFast.packedGroup 6 0xa840708cec99b333640204cf189664442677c4ab01bd33960bc817d058e0372670c4b10542444266cc005036132960bf817900f92eb60bf817912b710f403e495582f205f44ad478d82fe05e403d41318262055c3cb878c927716dc2d485bb0b622eb2462c17f02f205ec0be8cdf0012001c49d887710c622144aa80a911823384652811b19b22312670c17f02f222140be886301be230c0648d3e999f1dfc3e5495599be001c698493b99be001c6988cdf199e000400380091275252613080dc927732d44aa8949127600446a6493b82fa05ec47c83ab02f20e9406f80dd194a25440568cc7127525260be8179121a05ec47c8119129204146ba495582fa05e4486817b11f2046c4aa8cd9820e35d2667ccdf0002009c65a4cc98cc209aa652c5b70b623292377c6ef0e5d06be1d583af0016000c0d74cc784c20a42661c2e9033d01de235807681f306b407c8040997f0bb4172819e99770cd418782cc996f085410e832c9967056c8a08caf823232ae2ad8c9099533c040a58f6e994f37141538d52994309ac1a5826e99370b8c27580ed09b7492c04944d789b6168c26b4c9580d20dbc0ac454b88be152c3e84b5f85ce46d20b5c2e30d7d059e3368b5f04de059c1bc816b098a32525afc66d06fe2d7c0b58c958b0a122a647c4f509da0f32646c5a10b5a1142645c1ef03d60cd2643c3810b121abc39d47b386ae1eca642c43d07f132061e786410c8617c440e4b2997fe2ca432b4c7fa30e2ca432c4c7b8ba22afc1e784ef07c531e61238ac117fe2afa46ac5cb11a931de2e7917a98eb17cc22183f898e70b0c0d04c6387c60f32630c3870b2205aa62ec5590d75316e23580a298b306140ce4c57834e0bbc0c44c55839a073c0ef81db189f084c19a4c4d88d22b040e581db03c61962625c1e30c1901de1228077013d31162d084189887160c3788722987f17ec61ec38506f6073a58ec5fb06fa2c7261dc385179130de37d87010cba1c9261ac58d18670e043914c318bf60fe48aa83cb079e2f6e2bf8bda985b078c3074c298b162eba56fc50d15bd30864fb870c983f17d40e54c1d8bf62d040e5837704860cd260bc565192130462b08c90981b13b426c4c0b8f161f72600c5ed07f2182c202865697ff11cc32b4bfd8b9608840d04bfb8bde077c0e64bf58a1a11fa20bc46508a1104e20b85ad08252f262c68bc897e70bcc06e4bf1835a06625f7c5d103412dbe10a85f50b962dbc59d4be7895e23725f2c1cf069a072a5f1c21703952f862fa85cb0c8d2f6e277875e97a310941f64699978e1a642e24bcf83ce0c540e64bcb8aae10425cbc1e9115a01841a78115000e050a5c7c5fb171717440e78b6f833a072c1ba82e716692d860e78b3503952d7e1bf80db0b1605b25aec37f0b1e03fc228816d0ba2119c06d83cc9697163c2c88646968317ec0e64b3584920d3419a4b338a261b7258fc19d033216fc58ec375039d2c6e69f8005194d2c4e6b681251a55063e0bc817d031d2bee0bc817b064a046257cc17f02f22bae10a807a8f7717343dd4ae9865e0462572c17f02f205f44af886b00d6244a56dc66d090d2b5e305860d06ae158c3464acd958211a432b844b01fe094c2c7807a958311a431682470cad2afe2e883ca956716fc3078a498c1629162378656947313b451ac587066d28c6335826c92730de42c2811702d123d6335826a91db028c12281ca91a313c436448b389da120426a484b86a60d341d0839704da0b322cec5970b361674368836716dd20fe2658665090d207e17a86ca903b16241c086af0e45205e1ad86070d75201e27f82f702011ffe12980a28ff713bc27e80e28fc313fc07e47c7a3621c923e2c003000232423ddc4cf079d1ea629883fa8f3b198c8a9479383960ddc0e6477d8aae1574244404d809a2d2a3b3c04d15991d8e0268aea8ec30134518475f809a32aa2dec04d107d0ed602687fa866f01342de4335809a0ed214cc335072e0cda14bc29907420a5a329c6570ca6091c3aac1dd03951d4e02681cb033a06840ee82e707691d4614f8aa88e9f041c4f3473d8be61712359c6b316b91bf614e83b28d672d7c3678b568d2310f41fe46458afa0dcc8db463d86e61cb22f3c00903f116e62be8373093d16d64c880c7120116be4c280c911e9169e33191788a2f14d408d43d192fe28e40848a34876317e419581cc875b1d943c943a7861606fa1cfc5f917b50b6e26782ca853f301c0828a1684b70c1c1d940b5816a038a12cc513061644e20c7c2bd01b9048e287847c817f1ca460940b78a660fea050ca6b14a60334485408b8d9e29d203ac053014501360268e2a80bb1ca4348404d8eaa1d442dc85af04b601342f7879c809b096c026805d1cca01d432e8e5e80eb013412d805d1cca17ac14f405d8d9a096c0268ded01161d543a983a7073e36942ed85d71c160cbc1838c0a809b02846ce8645030602dc03a804d0836022c1e8805d03fa2be428b922d1bc902de05f83ad0245013604583d1009a0f2a03ac3b100ea022c1d380b7196e000489f40b784b61d543a885b90b5e1844208808b000232da050c5ef0ecd022e04580a1115a17bc09140a18c7a022e045825b0142397c04580b704b216d43f082570142096c02e81fd07620e7c0c785a70bce1acc16d81910f8a0894111873d0ec2450420d8d7f2272) (ReplayFast.packedGroup 6 0x2a2c0408a4708ba34f41b18c971ae512de35982e102fe05e4082888d047600a419e816f0b760ebc3a383670d5e113c1ca812510ae1ddc04a859508c61cb455286130ca90e260bc80e9020a05fc44686b3014205bc0bd83a50b62274425b838905b20b8c16e8a5d154e29442748aa508c61a5c3b9869f0d0e1a9454e85750e56215440487d3121719dc392469f8b6e0eac36446978b6e0eac34f86c8896f03a40828179014205ec25b836306c20d9c5238a5d0ee6064434b890b0c622aa42d483ab073a1c8c165866b0dfd2aa63988e76921716a41d7839d12151a5e2d483a50b620e7435d87250dc21a5c39d86ad2361242e39d872f044a198c2fc86fe8c5716ec1d7862b0ca912de074810502fe05e444684b70f9708fc48544b781d204144e88179067a02842db816f089e212425b8a510f962a9c40f86770fa628563868aa88f9703a4082817909d2175455244b782de03a408289d1067a1f2c3bf86b3014e12dc0774a0b824a02524e8c1790e9a242e2748aa4896f03a40bc81050d6605fc013888c81d31acc0bf817902de05ec1d285b102fa264c43e836501d2285c39284b70cee19d44e480c1140a0ce416e80ab193213a4509823f0f9645f413a46af805208ec66780ee8d2f18dc8d844b782f612da074c17b01d212de50a817b075e16ec32c85d514250c0e333826f0d5e3102074c703014203a4155c6fb1ced03a638185b70b520eac1ce80e90e761c8c36385f10cba1bfa074c33f0e921c0c0bc817b13260d940bf887d0d6602840b785bb075e05f434386970d3e1a744e880e1018e0b646b387310dfe19542fc8a131a8a08fc18284550f7a0aaa050c5a902f205ec1ce817d0d9a03a4391872f0b8e0c0c34b869f0d3a038405084b706161acc6b8810514162744069890a9ae305e40be80e114ba2a74066890ba2b2351225bc17902fa16c41d286cd0d7605fc0b7817b0b760ebc53688bb180e27844a58bf9174a1d242a9834909c215dc16c836b0cb2300c11f8463093d028636685a9073a1c8c343872f0b620e9435d817902de05f428285110a1635c447b874f0e9235ec083890b014229ac27087d10fe612da6bdc17902fa03840bd8987139635de0638d589ae305e40bd8d76860703a42d883a50d9a1aec0bc817b060635c46bbc10b02121b4c4cc4d718d9a16a41ce87230d0e1cbc0bf817b13ca35c4485810710ea118c22e89e30c52276a6b8c8f709d60b8c2d883a50d9a1aec3a787490a161414418c16f106129c60bf8179110608fc53749e582f205ec538810713c91d3e0bc817b0e9d242e0bf81791106118c22e8a6f0c52299a47bc17902f605f447b8107121520c6404882f0d7d0c0e36685a9073a03a439186870b620e9435d817f02f205bc2dd83af02fa19646b8830314da22ec603894b180a300c3a4834905c613ac11f88310ef21e0c2278151029a2b0e3a1812501d50c0e0bf817902de0c0418186b3020a2a9c554888d15862a926b8c17f02de05ec0be89e1142e285443e890314260c041818ac38e920b8c275823f089e20c641886be922b28540828aa68fa704142a98aa88d6705e40bd817d122a041448140e98b620e9436686bb02fe05e40bd85bb075e1dcc6b786cf117603a4359823f11711ace0bd89e10b620e9436686bb180e154c1a4817914da15f41b9874702de16ec1d786b3089e215c8a686870fa622e632c8c028fa705bc0be894b02fe22ec2db83ab08c6127c27586c918091ace0bc8a6d0afa0dcc0be894b02fe22ec3a385b7075605bc16c82e305ba2e946028b9b09d2300c23186c91aa21a1c3528bf7229a2fe426f88b889d316ec1d7865881d316c41d286cd0d7605e40bd87731ade1b3c4f08c070aa60d24536857d06e605f44a5817f11761d1c2d4816f0b760ebc30986551806185c11f84630c2a1acc5f68ac31ae2112c228806309d21f4c3e6849f0eca1e5c04980e902b113a627084e917f20efc5ef4ac382fa252c0bf88bb02f229b40b783af073a0894114806315862e940c88ae300520b846b9c0930eca1db26b8c5b1074a1b3435d8d6f0d9e16ec1d786130caa300c0bf88bb047e1ca40bc8a6d02f62784603855306920dcc0be894b0e8e05bc1ce8d710456062c6b98ae303222e9406382d908aa1ef41564d73847e0b8422788490e1d35c65d682151c8600846e64ac3818e0b6456181589adf05e40bd86d50da21d42367c17902f61b3c3a7c74f14e535ae333826e958f080456347db8612144c6a587290fb535a61c286370456173c39d4d65848207ea654cca91ec13586187826c98c734dc6314d5f842a06726adc5f50c8135562ad814481b7036c2c581689aa717ec1fc405f80be305a6a8c2f10cf21b2a6a3c24b0145350e2fa821b039d34fe8e78bdb169134e61638bfc9a6f0f3423383ce9a630d6c12081f49a5b01bc288918e9a570fec23283fc9a53101405b4d278bd6197438886fe9a4b1a341a8827d04d9103e0308557081d348e312846988d2195a68fc3251681346e2c887229a2f0a1433086829a2728642998d118b86122a686c21904160cd2684c26d05ca09ba3c7c5a30b4a1e3a51cc4650cd21df43348ae71472122224cc499097e1212682c5f307f9340632e85f90e221bfc37c9179070a18dc3e04cfd844a01ea67cc4b3017d0b6e1d58179073a05f406e82db01bd33d60bc817d053a)) (q (ReplayFast.packedGroup 6 0x1cec35586ad01c226444c280cd1ab105460a785bf01420e942d88c371ced053e05083a50b62053c39282ab02f603a4013810b02f204242d883a50e4a266419f8547025605fc43784e9132a118c3a680a102de05446104155a3e61c320a8c17b02f205f447784e109d626441b18996829f04ac0bd80e9004e042c0bf8179021221bc274899508c608fc3a6817d11de02840b7814f1332151c19f870d108e202427384e109d6263c4c889970cf20d8c4c1877305ba16720a7c12b02f603a4013810b02fe05e4084886f09d22654231823f0e9a05f4477816f074a16c435d865d029e19dc33d8997131e17148bc82e309d6151437088090ee60d9c1ca82ff1be5053e2d883a50d7604ac0bd80e9004e042c0bf8179021221bc2748995047e1d340be88ef014205bc2dd83af073a260c19c82dd029e1dcc61b83670bee17e41ca844f0eee215c3968617130208a40318743008610540fc898b00920f420a7c5b1074a1aec32e86e10b8904ae0748027021605ec0bc81090b520e742b5856f0a12141c2b689910ee626340a8802701d2042c084817902f615bc3b9856d131a18ec31a862f0ad626441b1899709d2265405085e113120efc095881d1ca206840108dda804f16ec1d7865902f2009c074814f13ca054e2ea8a6e82571cc42db85a9074a16c426886690dfe04ac24441518e761cbc35586a702a217dc2e241518b5216ec22584c71ca9053e0a88179004e03a40bd815302aa053c2b5856f14d60d8c3b9415182f2009c2dd83af0e9a05420aac179004e05ec4c380e911ee16dc1d584e709c229a453583630ee613a453881550d921b2c6a886a50cea293c529874f0686029c16e836d103505560bc817f110605ec4c385bb0b62010c023841914c9054e0bc817f110616ec1d7846302a1053e074817902f6009c4c3854902de20243e788470fe2053a0a8c65914dd053e074817902f6009c4c3854911ee02840bc817b130e0e942d8880114e61c9433a8a69029b02a424a402781d223dc0bf817902de05ec1d285b102fa041c2b88875004e1dcc3a384e913c6118c0a686bb0e4a30dc2fb814f13ca19d433b89dd138e03042a284e701561f3c69a87f10a1e124a0a7c17b01d2041c27485d513c5053601380a10555024e1d285b10be230da013c17b01d2041c2dd83af004e19644f1402782f603a408388f7014216dc1d5817902fa009c049814d13ca1a5c1b189cb01c2031c6b387310d9105360bf817b020e21d44db84630e9a15c447b816f09d605343e68797018a32520a6c17b0b6e0e942dd85b10a8e279c35d86e1029a17242f083d913ad024e074810702f6009c4db817f10ea15c447b85a9073a1cec397814f0d0e279427581510a8e279c370814d02d61aac356882713be272c3cb80d31929009e01380e90ae2041c47b85a902f60ebc1ce80930e761cbc343814f13ca13ac0a8854713ce1b840a6816b0d5635a4356882713be018c4e5879701a605620a8c0e911ee13ac171817f02f6041c43a84630e9a15c4418414f82f6041c47b817902fa1a5c1b189cb01c235da049c17f02f6041c43a84630e9a15c447b816f0c2618c431b863b13b601ac0a6809313ca1a5c1b189cb13be031c2708ba0812713ac049414d82f60e942d885470a8a279c4ee812b99a21c92049c17f02f621d4231823f0e9a16dc0b785bb0f9a167c8a287790856024c2f083b7004a0f844eb402782fe05ec074810710ea23dc0bc838b06e605440a6836f06d61dcc4db89cb0c561a5c4f189e508c6009c64d40e981d216ec1d7812b117104b62be863c825705f4074894b0476301427582e3071205ec4f0817f117605e453683ab02de0ebc11f8463025a04a41a08345024e04ac5cd8b2f249a0094014917f15c504b60be894b02fe22ec0bc8a6d02a205341b7836b19362d5c5d2802500522d7c5714129829e118c11f849f072a04a409687770f021d0c0a580ea829f08fc0aa8153029e0e543bb8781158508ee1c480e902fa252c0bd817f117605e453680a10b6e165411d82e105b20b745718ba5173613a434b8c030ee6118c2be881f02fa252c0bd89e102f229b40b786790cee2fdc14f854f09ce30821c4c0e902f229b4050817b074a16ec2d883af0e9a1d1c3a48c9d18061dcc14f86e10caa188c3e3423b81d2166c2ca823b02fa252c0bd89e102fe22ec0bc8a6d014216dc1d5816f072a46a43c091f3096e2b8c014880517ee0e2436544b781d2166c2ca823b02fe22ec05084e9096e118c601459b82f229b40bd837306d61dcc34b8ba48b2b05ec07489e102f229b41d285b106820d245cd890b053d12de0be894b02f627840bc8a6d0b6e05bc1ca91a90f0247cc40f838917ee153c27380a9093e053c07543898cea0a7c2a9870c847705fc45d823f09d2300a074c0a102fe05e40b7817b0d6603a4082833d111a08ec2c9859b0b2e139c27084eb152e2a74553836106c61dcc1c484b70f96113a25bc5b702f20b8416e8a2f14a219e440f43898b6e0eac0bc885710921cac34386c70cea28521b1c5b707561a74364436182f205ec1b0836714ba1a5c3b9423b82f203a4082817f111a0cf435980a102de05ec1c48a2f005208ec17084b70ee60d8c552874d08c616541b08a5d0d2e178c553459585c208ec01483950d5e1ddc505436382fe05e4446816f0b760ebc32a86290c56) (q (ReplayFast.packedGroup 6 0x1dcc2be8107068a0d04097812706922cbc5cd8c070cf6181c5fb8be9011e152a083c08b02f20414536817b02aa009c7188d27014e1dcc1b9808d093e05f44a582e302fe22ec055874b02de041c5978239008a1db43d581d8820f022c082816f02aa05e4536817f117602ac0be894b011a127c3a582e302f6009c7188d27014e1dcc1b984eb0252300c2be86030c0a12dc5f485530e1e117c4fb410581560234045849f0e96009c7188d2702aa05fc0bc816f02f616ec1d786b3020a0cf4171888d014e1dcc1b385d50ad6041c25b8d6f0fa6200441e88490cae465c2278613046a1cb4523857915822a2a083c155011605bc013808d093e02ac19e86b305c605fc0bc8105111a05ec7188d27014e1dcc1b385d50ad61d2c3008603150a0f440308047047233ac3b6830b0f56075a055c08d0116127c013815502f62784055833b067e26bc50b86030baa15aa055c0ab02f205ec045899302aa009c7188d27014e1dcc2be89e106ca023424f817d12060b8c275817f10fa1d2c0b78107047208fc08489af0ad612dc302870913f247cc22f85510f9d041e3a5816f0b760ebc22a91970e5a1754309810a815705e40bd8155004e38c4693808b014e1dcc4f0808d093e16ec1d783091ade02ac08385d50217195c2b5410982f605fc43e89e102aa009c11c823f135e180c2b540ab82fa05ec48186610ce219cc50289c9018202ac6974107804e17a4045817b011a127c1d583af0b8a172c2ee85db134a27c401d81b2814f16a41ce81068117009c7188d2702aa16a40bc817b073a022c05386d50ee6041e397872301d3196c1a1408b804e38c46938e3702f205ec04589870ae205fc43a815511ee02344f284eb0e9605bc289850501d2276422f87cf0fbe1002074c1550a0a05e40bd808b130e15c40bf887511ee02344f284eb0e96009c0b780e9105220bc8f9880908c6278c30086050e9e26ac38740e98116055447b808d13ca0b8c27580271c62349c2d4817902f60e7435f86870baa1c8c4f187730c021b3a045c15511ee02344f284eb0e96009c0bf817902de041c2a4888301161d3c05385130a1603a4532860102a503a622f80470f9e1f7c20140a7804e38c46938e36811705e40bf8155020e220c2a488f7011a279417184eb0e96009c7188d270b5205bc0bd85bb075e0e741a4870f107a210c42385d5232e467453786bf0cae1a1c30987230ee6022c2b7872d10120dc422e8a3d1582299a046c0271c62349c0aa817902f609cc08488f701d2041c2a484e90ee602343a786cf06921c1c421917d0fd2029c53484e70299029e0bc8679149e029c16e8274811b05e40bd8155004e349c08480e9020e13a43b9856f0e8e05fc441854911ee05bc0be86750cee03045348a4f09ce02a416e808c81d3055408488f7004e349c0bf817902de05ec0be8875130e13a42b887730e8e042c33a8677018227744e3854509ce0b74055808d9a76144c2888d35092617b407487f70fe233343c187cf011a03ba085c17902f6261c1b985710b6e0eac3a786cf0a8e0c043834109804e349c0aa85b7075605e40bd8109021613a43b986d50ade0d9c17f8999067e1c24180c83d232e1cac34386c885ff05e40be817b11de19d433b80c1131e260c0558d3a84e716dc1d586c902aa1424283856b0e9a1acc0138e311a4e05fc0bc816f02f60bfc082833d111a0d8411f84e90ee60c046b783090cea19dc54b8a5101520b74139430182f205ec0aa80271a4e0414274877306c20cf434386b302de0c0425b87d30e1e20f44249197089e1cac16c857514ba1a9454e430182f205ec0be86750cee030454b80a91a750bfe718868702aa1424283856b0e9a1acc0138d27075605fc0bc817b074a0ebc1ce887d132613a411f83650ee615f4180872b109e215c6d891f30ada0cec17f89af03c637fa2b6c16f02f61c242278a1705ba19dc4e4430182f205ec0aa80271a4e13a43b9899306ca1acc0b783011ade0c2433a8677140a272416e80ab04e5141e01385071c6115ae0bc817b142604145524509804e38c42848c030a0f141c34f45098b6e0eac364817f1176118c0bc8a6d02f605540138e311a4e13a43b9857d0b361a1c32d83430bb2175c5718bdf0a1216fc2f685ef0ad645345c882aa8ad705e40bd81550ee616a42dd83af073a185c30a8b5717da08942258191077e1af2284ce310cb605e4536817d129617142e785cd0d421a8c5fc80e10192353c0108d408a0f16ec1d7865b0686195a274c5a9073a1cbc391869b0bd21f2224fc155093e301225bc15502f205ec3a841c983c6072224fc17902f6245220ac17902fa037a1d6c5cf0b890e5637f86fb0cc62f221c5c1e303990e260bf81791516235c0348b7086c7110c68243438bd2454a19cc3af073a088c2e58228855708fc325429f9a46171211dc23f08c621020aac17902f604746ba414f8e521a52095c5ed01d310241fd40a1875a0252049c42504060fa2045c08b0da61b44555408b811629b2013c02702f205ec08e8d80804f05e40bd83a50b620284074802702160424095814f0c2608ec3b9809306ce1aec3968999109e151c19f8154847703a4013810b0212053c0bd817909d226540508aa902f605e42db83ab0d9217544cb416b9a0e05460108cf6829f05e40bd80e9004e042c084817d11de16a41ce814f02a2) (ReplayFast.packedGroup 6 0x3a725b8c00b00063ad240dc2210886206c04147778b9e085457c877716e1232615088c8971f31640c44b8b8bde2cea5b8cd5f042a2aa45b04b6f83c60734306860b080e041a2b8c43d0ae12dae21e83ce96af1c448c24b4b80323c524f1c5f713c52cbe0f18b218e22182a4f1c65d13c52b0e3818ac2963f0ad45f84ad5853a0662561c1d10c1d28f632e8a3c917717dc45d47d38bee1f4a55cc1e307612aae55590110bf64132555c5ef0bda4032554c2c5043a0682553c4af017d299e2fd81e914cd15be2d5856e954b12344c3d0f906d209744c386da875b196c1d640cfa1f2033a54ec2a519e1167e2cf839e952f1c4430446d78e521b5a153c4b3054d29462f78a5083cf17bc0f3831303992a2e28783ec950b162438f49fb8bda27ea153c2a7104922ce224826517fa088445983cb09de10cc1f14a738b821c4469386f915660e6c3e04a718e5210a2537c1fd074d29b623a83e294d71d2c36e4a6986a2182a4f1c71113c5299e204860e94cb07a4456812b08121b9c3074a5d85f61d72529c3870e75278e341867f0bb6278a528c1e908121832527c71b0d09291e10183a693571c444d58d26947b1c443414a35861228d251cc5f7236128d628880be904b14340a7882508fd28be887875c929b1f6c4a680be942f14ec0134a158bda1f22509c5ef0f91282e2f481e317c5052e0a581108c03143c56a8600819f097c0678110940b080c0df49fb885a10e419b84070a420fea4fcc61b0db927c628683072271279e3ac88d68b2b0e742d883a5066216524f2c7030c15278e27b84a08ae30f2c2b883ce93c317dc1fe49dfa1e207443bc49dd8b5a1694236853d07ed276e10b85f50a891da68a681590ed2215a4ecc5f722f515c65d6843d0ae232124ebc5f9039d2746335914e83cb07940e349cb8bee444a4e4c3071fcd271e2368c7a936f32fc02649af8bf246c24d5c6f7134b0dec39d49978ac610622a3c4490442151c5fe4995842a15124c9c2f111a1178e2f985e2930f1c0c4c34989860a0c2480c498784e21a0a2d3c5cd0b4d260e267826492970c1428788cf09560f3c20d889b13f644e2325c2b50c9524560fe8bee9217003c75046f5853a2fba205c40b0de9240e26383ce91ef111c21a833691db0fac60581108fef1fdc12f48d78a1e1fb43ee897b109922ee29b83fa8cef082433b459f987614dc2cf4677842619da45cc0111d191eae224822111aa22cc3d5807e9167112411088d500fe00fc1e54825a2462092446c30521b9220e1eb83cc904f2eb44134875887a2eb4618482d87fa20b41fc48418612424a418c939010520b61f78abf17b60d02414c2a5029d209e642843d157e15c41a0481b969605a240bc1fd1571204e18381be90030ef442647ff8b1e05a23fec35903991e0e3c188488fef04443c487b48fe3005400f8ea48fc30a745fe46fd96d606a40fe86fd033d1f7e00f8f948fa714dc1fe47cba1223ff418290a08f8f0684173819c8f57093c3a947a9861234b23cec1a911a91de618281bc8eef0adc0d047738962475a3b6c215025d1d4e0ce81a105ce06d23a8c2a524511d3e163819e8e971edc41d4743864e0732397c5a10b5a112a396c2bf10651c3e1c181688e1b085c0d0470989da128237ac40d066d1b862c08bb88dab12ac1a046d387fa0fe42bf85570a791b4627684a88d9f16b422946b386a60d2c5a0456b82e215aa357c37d00991aae2d984d88d2f045434b46a786ea0cd2352c43909861e3a34fc1a11476067234ec37506ee2fba34bc34f02851a5637383510d191a061fe8d2b146919e615a8bf3033d19de19a82b70c9519d62d085a3095119c62d685b30951195639886f68c9706b40cf46459e4a3c9c2108f228c7b3c4478783051e1118c62438631091518de1c1816c886710cc32685468c631554254462b870a1cba30ac1190a7d180e10b8be483e707cc0f683348c03143c1f545e388760ff469f83f88bc30af413545dd857e09aa2edc5550aba0fea2ecc2a32221175e25f8486880714c42018a3907f916e6192826c894f133c1e644a5894e16ac252459f86561c022cec4b10b370c2428891108b2b14f4013457197b60ff22b7c5a30a7915b62f787528ad71d1c2dc423b82ee08ea2a8c3751975152e0b886448a9319b469245478b9232022a2cb8b17dd150e1a4882c811f0d3404745418be21e72285c213163d14266a388ec8a0f2e3c5f745058e92204a0e4c5ef03910aae23182aa89d319b424544b78bda34a224fcb6f17f9117e2bf88b288ab17e45e744038bee1ea2200c21717c10f462a9880086cf154c3fe43658bf60fea053c37b014d036e1bf80da80bf0d6402f436189ee35421a0c5d1079d0cfe1c38d1a867b17441e6433b88ee1ffa180c2f70fc10bfe1bd8c4285bb158c40b42758bf6073a139c66d04d908d63308b2083b317bc0f18189000a072c5af826a83af067c0d081a7034a313a0e1c55f0d7505be145818882ab0c3468641538a8616842a0414d8b9608440d0412f8b9e0b1c0d041298cce0b0413541278cc21a02085c5590d1904261208222820f0d44372868c820b0ea41d18cc68157063407682ad0f7a1dea053c6f10b061cba047c6f503860cba046c5cd07b1022e2a9870e804f0554013817f02f205bc0bd817d1c62349c046808b093e1d2c055810514da252c45d80a709d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xebc57481f88543145c15043bf8b520e942d8839d065e14e401342a187122e0c0e88ca719f6342c6538d0f19fe33dc0bc817b1a420a8467a8a8f05bd0a8625583bf1a320a8c1508d1d094e33b2690c5c9079e12ac68c82a3054234743dd8cec9a33487469088bd1a31329e0bf8179089201f25c1c17f02f20ebc1ce822500f6345250bc5a9074a16c41ce8a1695d316a40bc817b0b62046c29c86f322e1240e2d485b10a7236c228bc17902f60e941ce851715d11b1e199853f004d0e261c483af073a184c112817f02f2371a1c4c3af03ee0e941c485cd0d8e199c345890296eb046429d4903871217342d485bb0c26018c228890316a30e742d4817902f60e942d88539004e046c19946c78d8e185241bd17103f11b1e1c485cd0cc607dc1d283af0d1717142f585e6871316ec30983af0712195c34546158b5205e40bd83a50b620e741978615004d0e262d485bb0c26018c22883af073a08944aa82db0d8e20dc520838916a20ca400c8dc51b9214346ed4b51803237146e4850f1ad929062d485b10a760ca429c48378b5216c40138a310a711b1e0c381f68d170e742d486130e7622bc2dd806308a20ebc11281f70b6e0eac0bc817d05a220dc4988a4116f22d140638d631a821a2c39482a316ea359c6a48b830d8d22be1d583a5075e0e74457483787560e74168817f02f2109441b8e61194e2d42457c203040a36d21c4c17f02f222bc1c44db78842109468341f7875e0e940fa81f703a2388c6f1817f02f205ec0008db7196a372c2f585e91b623734716850302320bec0de87a70c3e0fb420d842500fa340a6e5cdcb002a38726e6c5a90b6214fc6d84dcb82fe05e41d7839d22ea17146de85c9003208946e3c07b1a05285e1968a168cab198c32a4dc3801e00646564ce982fe05e46744dbf888608926d8c0270b6e16a40bc83a50b760e746d84ce9947e33a44528071110933a60bf817919d136e62d4817f02f216ec03d807d0442112a6dbcdb70b5205e40bd83a50b620e743b386f30cd20cbc30a46f38b5205e40bd85b10a7614e437981188ecf16dc2d48179074a16ec1ce80270ece0cb26dbc5b70b5205e41d285bb0b620e74335866d0a72009c6d8c767066536be6d78d1519ee080421083e89b5f108c04983e903fe37426d6c6f30b6e16a40bc817b074a0e740be9175031e0cb428b8ce5167d25ee4bd847e9b57199c13545dd834e09dc2ee4da98b0e13526d3c5c1032a09aa078c26f07360ddc1ef814301e206d26d2cd9d03420e0c19a4127850a049a64ec66d06f23272392c4e91a5e13b42c384d88d131a24392851b0abe34ba6d0c4d90c6136760cf8243034136662f582d29b2b06ac107819c9b271cec3e0858909d1215e27984f9090d177642b819e8acf0ddc639435d8cce17720a2c56706ba1a3400488a30289364627790d69b1b093c0514d8b9e863d1c2108f408cb3195c07486589b130c2c1838fd89b0f13b42af83369b070df41bb8399072e0a6c148866104dd36061ab868c8ac7038c0b4441388ca104420985630c1535fe1888a3088570ee42154d7d8b7e18226bdc46f082135de23884109ae7092c0fa4c7f86ea0b4202ac05518fd07860f081c6817b098469780bd023d35a61aa8c9098230d54608449b8936316250fc2e91ad11a9e17286a68e87083c50f46af85ca1d0c357915090231c442f58d270df2160c2aa853a8c4318843948810843f087c6394d718cc209b23b5cc8b0ed535be2e0819e9ad313cc91c4b5d96ba35666ac850f0a2242f26acd0c50a2642ca5aecffd1fea14347f947b98f723f8c7ef850d1fb91ee63dc85130a22412a07fc0ff16ba163c5d78bee9aa30ae415e81688f4717ec3d18b3a9a7f17ec18c8213039d34f63688d2e9a7717ec62a4d3585720662697c66d0911302e2ed8c0a985b17bc6164d298aae0fbc29f4d258bf6072a68dc2850311204636e83691021331e663815299a30abc33c8cd110ad2e3e1048b8e99e3199c15f85cf0d791f563ea8ceb901e18823fec7fd023133461588ccf85de0372666c4d709aa13bc1e54cc78a7a155c6a94cbb8cb2190a64ec37f04dd326e0ef827d039a170c1364b8f834a2e3a3ffc07b0ffe01fa64cc66d04d5325e0fd85ef039d325623b865690af170413547c38f86215a63fc56502892e3e0ed8c7f0b7e2e3a0a1c2bd033102c6058814299030c940e34c7f83b608240e54c598cbe1222627c37d048e0cd2621c65d0d0619f427d82f10d9131062608c3b8202037261bc60d0c120d6c2af868c984317042df83fb0912122c2ae8c0b89da1a0232ac5f10ca9301e2aa84ed0afe0cda602c4730c111b0e36184ff01c6037c1bf82ca85ef13fc17b86c897ef07fc101907c97c709045f1459f8b3e1f4a5f9c43d0fa52fb6695856508312fa602d80b9182d19de2e786768b3f17e42cf49dd88ce27723d5c5c90f5508ee3a6823a8a971d1c2a54a658bda2992201c5f70805150e3a485429553173c554472d8b9e1cb2386c5cb0e19180e2fa860295f319942ee47438bf21d0a253c5cd094d127e57c849e846f1d2411b4be382420e0c1154be1842e172c0ce4a3b9066357c59d877706ea28ea459cc4d0c7d151e2e8854711aa22cc1288c7e97b700cc3a94bcf8cba45da4cacaf913292f262d1853a974b0d341964b9b8e221bda5c8c03512b52dc65b88f75000a) (ReplayFast.packedGroup 6 0x6ec12b83ab02f20e740be841501ba132c16541f7802a006c65141bb83ee0edc2db85bb07b207dc0dd81ff19ca1a1c12b8dd5018616dc1d5817b074a0ebc0be86cb040a33140d983d3034626744918af509d60b8c35f882f0f02495c0758ac9014a0a52102c3ab02fe0ebc0be8cd8837707dc1db82db037633940fb820500423722102c17902fa037406f84ab053a08120ffc1f7076e0b6a0ddc1f7076e0b6c0bc817d04ae06ec06e80df0d6227640bc817d04ae06ec06e80df0d6226bc50b41f782f205f406e829303ee38c4713825702f205f414e82db01be12ac358820503fd0b6e2db85a902f205f459f429385b60a7414942db82f205f406e429383ee389c0bc817d19de38ec2d485b1040a35e429d850f0786009a0fbce311c4e095c0bc817d05b6037406f84ab053a07da102c17902f608120fbc5d104ae05e40bd81f7040b04642ff811a83ef07dc0dd41ff947206ea0fbd1b1135e17dc50b41bb8b5216520b5c5a902f205ec2d885c912aa05ac08d86f3229e14e20b5c6c7151a285a083c5a902f205ec2d88b75004d039e2d4817f02f216ec226863300f5023e0bc817d02d5021e0bf8179010e023c073804b110201c444f40e782fe05e40bd887300e221ba047c17902f60124035804712fd021e043804703fd021e0bf817b1142012c43c4067811e07dc03380870b9e041c2d485bb089632941d7839d0452060c0ce408f810e023c07380670b9e07dc1d283af151d041e0338087020e131c2e781f7000a16dc6314107810e023c07380670b9e0e941d781f70d160efa073c6650cc60efa047c067010e173c0fb82bf0375021e0fb8067000a05fc0bc817b010e023c363861500f601f408c811b031e07f420d82fb0a06039c89c8d45002232c2073c17902f6021c04786c70236140c08c82fb00ce05fc03d81fd1b72329c6f58e61217a29c472d408f811e19a40738066811f019c04381f707560e740838db9011e174416681ba820f019c5a8866b01cf07dc07380871b72019a073c3a5075e1744345408783ee019c00281d10b6e16a41d285bb0b620ebc043818f01ce174410284d50682106c2288339004e0bec4e8890303f2343c15085e917de1984083862d0c120ffc149875719f6003c65843398b5216c45468538840b019c07385d1010e07dc1d283af073a19b4102819d151e08a2102c18303ed039e0338087031e039c58d80151a9d039e0fb80870016019c0c782050b6e16a426c85bb089a001400f8cb91a0e39346998e3f01ce12cc572420583ee021c03385a90b761134336818f000a16dc1d285bb075e0e7400483db03f20a84114810919d20812084c1091c390a862e58744840b33b40088ca2810f07dc03380050b5205e41d285bb075e05f430a8087011e2554334844d01ba00240fc9171032e081465c800f1a0d0a4e685800f1979023e033861502f205ec1ce8a170232046c0478dac810f07dc03383ab073a0b3404385d10377060c0cf4087873a18540e883af010e07f411483390be206e40dd801f002a2c6a0ddc5b70b5213641ce83ab059a05fc0bc8e071a0e39346f38e3b1a9e38fc15284b3078206ea043c5b70b5216ec226839d07560b340fb8067000a06841f085cb010e0a4c0848ce8852716dc2d484d90b7611341ce83ab059a342c6768cff1a3a34546db91f8810f16a42dd844d073a0eac1668e071a0e39346f38d4f1c8e021c1528203168908162db85bb07c20424674893a83770b7c0dd82fb0f4e009c30f8ab482d70b0406e410987a632d2043c0871c7636dc72340878846109c72d4067854216dc2d4817f02f205f4043806702d601ec65286330c72042406e80df05820a4c2684109810e05fc0bc806700f6329431c8633083607f408482a1075605ec1d283af073a18540dc8a170232046c17d8503227236d40108de682d70a840b58dc1003e35020b5c2a102d600746a7416b80ce0424043817f02f205ec1d2839d00f601f40fe8639083618cc0b5802702360cb488986c682d716a42d8816b0d8e06e429d416b8a0605e40bd811905f644e46a2816b0526145a0b5c2fb0a0629046f78ce11bbd019e03381099b8a0a840108e3a80cf07dc150839d021216a42dd844d1bc605ac0338423012700646e0406783a2024c102806707d108160ff8009119107fe0bc817b137601a44c6409382fe22a40ff8dbc810f0a840fb85a9075605fc1d285bb075e0e742258225194a179c0f880931bd637dc6da8cfb19b636dc10288a9010e0014658409383ee179c0f885a90b760a842258ca5075e0e7411281d102fe05ec1c48093115e391c6e88d1519ce108c0ff8a7e915f024c1d7839d044a05fc0bd8db7115e33dc665820114ff26ec02388a8915f0ebc1ce822502fe05ec45789bb115223260238cd70042338a2f3c3af03ee0e942f340939b5e341c0498e468713371400c8d0a854305fc0bc83af073a0a846538cfc8543232415086c707122a3467a8d1491930a843638a170cd229fc1508a1712aa0e240e88df71ba238446c288c91ab91b1e2d483a50b620e7436342a187120e941d782a11a322e0c2e48d2103f21d143368ae89a4300240fb4d1985420e240fb83a5075e00646e885c90bce1d143308dd49a1f16a42d885c913a21d1429c8267004d2a3e3a285e685430e241508a8f19eb00646e84a8f8a2e07dc00485c9074a)) (q (ReplayFast.packedGroup 6 0x2e3c111831f0b291d5e210820122711d462358d8c8e831d445ad46f38dba06fc39381fd18291b86286830715be11f43f390f1106a27e40df46cb82b60372363c1a31ee11afe7d78fb3095e3ec2358c7a70f12043a357c2490c15025601680948d4f09340fa429587460ea414a40fb85de03ea345c53523ba02f445140b5858e132c05a883e8d0316043c744f98ba20d0469b858105b505ae06f80e509f205aa33bc15b01bd18ee08d834f065d18e62c2858b09d100ee16384cf0075039e18987fc807717341a0833d0342067c01d8c630b4613ec07386b70c7618aa319c4250faa0fb2214c729061608042144615861610a22ffc1ab035a088a2f3c4870dc2122a2f1c5f70ae1009e01389b68b7b009c6c345bb804e313a2dbc027181516c601386808b53009c6104595804e34ea2b6c0270d5d1546013876a8a8b009c3534517804e3692205c0270815141e01389da89d7009c4fd4483804e20b221dc0270ced108e01388f68807009c2014415804e178a0f9c02703e5075e01381d682ab009c0aa43f5804e15421f4c02718a90f4e0138c8a878b009c68643c3804e2d821e0c02718390efe0138b34876b009c61843af804e141a1d5c0270a890e96013856c809b009c026439d804e1d8a19cc0270ec10cde013875e866b009c2de42e3804e0ed216dc027066d088e01383348377009c1e48c0707f9063e1608d6a82ff015c6a3417d82c22e9a0bdc15b16a605e606f816b85d20402062c5eb18ed023e2da89ce80cf14341f540498cc245d2023c0070821009e02380270b7616c400f8011002e387465a8d03175a00042084047804e063c0b5802702fe05ec0be81bb1a06023c033806102f2337c06282db0092011c025885c809305fc0bd817d05b623c4024885882f305fc0bd806119be05e411142db82f605f447d817f02fa24ac022886482f305fc0bc817b05b6262c022888685b705fc0bc817b0096012443742938b9a45c2111c17f02f205ec51b897f008e22020ffc5ed0b8907de2f4915c8377005c013418f802e340a0b5c027175a007c70e41518bda183a084c7892259041e10b8c1e804f009c6a640e78cc61ae2049c1870521023e0bf817915d636f4013801d1a99021e2e68a1280cb19ac193826e804f009c00781ff031e009c04980650212004c6e0406583fe05ac013c027000232d2013c093004e32e404981f6804f07fc0438afb0b520eac0bc83a50b620ebc0be8955011e037c255810901ce0544001800500ca009c0838b410a7a09d40fd8a311a020a6a032c1ff010e2bec2d485b105f60c9c29e8e27010e07fc57d8d75010e07fc57d818f02fe05ec71b85111a5a019400c887d1626335a0a8c1ff031e370a084c17902fa07fc06e80df12aa021c0bf8ca500f60f145d6810704ce0712073cca3000a33ca049c01503fe063c04980211959024e0ff818f000a00846c740878376024c04380e70ece3372073c10902a2021c2db85bb01cd04260a8810902f205ec049811b031e021c16d806702fe05f44aa80df0956368c1118cd71b9201841ff8292844705fc0bd822300c20ffc149801319810a4e46d8d748447004c64f4151810e0b6c1d583a5075e0e740008cd2810f024c01383a5073a0a4c196818f05b6363c1d7839d02a2089404382db194e00846cf415182f20544043416b831e004c67b408785b633cc0848339075e0e740c782230b6216ec021841100ce16a4043844d02d6114216dc093004e05e40bd83a5073a0b6c0c782e285b700140bc817b0126046c084806707560ebc16d83898366062216dc3a50126009c1ce832d02f205f44a44205956e2244015891c835f2b145838071146504260498027067205e40be80dd04ce098406f808f075e0e7416d818f044616dc2d4817b074a046c19985f707f60ff41c4843b09a234bc1028b9d000606bc3a08109198a37540bf81790346008444a8ab7145201a468342058b6e0eac2dd85b109521b246c882050212231402184190e2219fa1c4c093004e0e741d2817902f60ce408d83330bee0ff40be80dd04ce037c16d85a90b76114c1e285c48673024c013817902f60e941ce82e382360cb216dc093004e05fc0bc817b074a0ebc1ce807b00fa110c112818f023632da049c17f02f20ebc1ce81ff031e024c16d807b1b7e01f216dc1ff031e0b6c0028d8f003233ca16dc1ff031e0b6c00c801319450b6e6e18cf6810f05fc0bc817b010e229c16d8b2d008a26e216dc06900da2a0a049c1ff0b5205e40bd85b1012614ec8e8853881cf0f6c08488c4812707fc0c78955012619b41d7839d0f1a089465280e70c7217120a8c17f00f5024e0ff809303fe2554683818f02a1024e0c789550036024a0ffc1bb1c0507de0028d9e837707fc00281f7037625546cf41ff83ee06ec4aa817902fa07fc06e829d05b6003c65c42db84ae05fc0bc83a5073a341c5758de70a2e35e41968305004e097c28187b50f12367c0048ce3225a002c69941f78376255416d817f02f205f420a81ff01ba120c0fb8db900fa01ec1fa81970b8907de0fb8005003633ca0e2c1c50b890b6e0dd839d074a095c0138293066219a419689550b6e05fc0bc85bb02fa0f6416d80dd040a01040ca917885b706ec1ce83a504ae009c1498331065a2b9c26581f704ae0eac0bf8179073a05f45758b04852705e40bd811a83ff) (q (ReplayFast.packedGroup 6 0x8bc128824704a602c43fa8095185e2ce44b88b1511ce283c170802f008a0d14054922a812b1d243838843108a21243f487650926025448089ad134626fc0ba834705c2113c1b88a10812b02a44a9892d10d624940228461012902c6634887b18d62cdc5858b7b12ce280c3a4834705c20dc45b483d081230bc42f5865d15ea349c1bd834b0446193c2e2808d8d361b242d189aa80ab17ac388865d0cfa28f417883c709ba015457a84c70d9101561e385970b26137451e828d014a2d5c2f587110c1611bc32e867d05e21b342ab82db0b0616142bf805518d22a546358707107a465c364868706e5015623784dd0aae0b6c295857f0b0a14bc4fc85990b2e0bc432e86cd09c6139c0508707108a211c3b287950822010c1b3808d01620154496891312be21ac0358239012102364f785c5011a1e12050c2f1185e2ce44b8878507c202c401e8025141e028447343c7947a0a1c14683c711c922d616b88b491cb28f41478287051a02945ab85eb0e22182c237865d0cfa0bc43668ae50aae0b6c27f84f10d82121c2e282ff0df2011c29d832d0812184c2e5864f0c4e3554472822306be0de42be87ef0feb153c2a68a0e8fdf04b4249457d96f62c6c6348a9518d62c2c4b38b3704660d1c2be82e1116904b63f787f5232e211c3838aa1025a320a196c6570736194c19640478aae14dc02342ff8bd61c4430582ff0c4629ca572ca3d051a17ac388860b0cba19f41788af51a4e0dec111864f0e76131e34d85c4878f2d5c2f587110c1611bc32e867d0b460f1c39b8af4878f168c2d08b570bd61c44305846f0cba19f451e82f10a5e160c29586f908221b2432c839b048e0f9c19642c18b9a131c1e340a78582132c053436195f20afc2e78ae4814f326433684e915b60d8405348d98afe13642d5853e8c5f0c9440188d90399063e1608667031e173431785c496870af40ad8cd101ba2d0c059831b044626e4107824f00f502ce0598268968704e41878118858b0b1415b82228cf709ec1408222860714d45d488a30652477433d8b430df60e042f883031b252b062c2856281830a1c6b8889f093a2e7406080071582156c5dd4b5194d62d6a502ca05040633ac3d04b458cca122a59fc32104452cd610d81cb105a01fa596c24306fa064411249478ba20672276c00700120a42216c533016e0fdc2e18439085a1224245886509da158416d470f80fa1c3c03f43438cca0d0a48dc94701a6246a593c5a30b562f4a58ec0c9019a296258dc17102ea244243dc17702e621ea56ec3170df11cde39987370d920ea432b492186de1da2472c2510361068e75981a3200122d63a38b2690d32d4c2b140c791ca222443488b506e2031c3b44893803e41aa14ac18900160a52015cadd124200ac44940eb815203aa03ac03500e92c4e3738c5c86e70dcc3954b0586aa2fa257dc66d057a2b9413546b789ee0d845e3826a814f060435c86b70b8e029a57ac65d0bd62e6a509c66514252ba664c8ae5958a0602568c5250b4a168447d84e90bda161c9324ac9846a2f1c0934ac59b3a068465f87609583120408a80c0956f13240b58ada814308e4050481b8be6206a55ac3090a26033e1f687d90f0e033a082c1050a892a3e15f91dc88cf119c23a807c87c3198c2e285cd07c12a3621883f895070f346d483ca94ff163c03c863694a347348a0834f1921201e07188070d7129062ae82da94730a1c664427984f2326251bc21d18e50546204815094630dd41bf81188337173c0d382b7033528b6238860c85a30b440d2822294530e6c15c81b28bbb0abc2ee49b78cd626da512c1490956039250bc0212001284e2e684c713f7122c377c487079e34dc2c08555191e0b6a317c5c30b9a0f3c35e858d06f618bc37740eb85b2033407547558bde1d522a2c34b0a8927e62c0846505b527de0ed8c3d0445276e24683ff0c0126e61078198918b171c46249b7864e24ee136893b04dd262e1f38a5115822faa4bfc6650912121c28c84bd05b5162e2c5858f1a252556090811b069e305a4a4c46b05b524ee172827516822c74026426384c2098c169492b8ba2067a491c5f70cba45d248fc7fb18c5247626282da8ea301ec3a8808290cb046c432811e920707340e5831f0626240a441c4c11105241e15a82229207082411148fb89d216dc69748f784de09a42e182e3039923c615e8bee91b309b4684804c919319ac8ee856d0b7121761c3885c8d1f15d4347413584a20b9c11140a1826a0114050481f84a2196440f48c58e6217c431f42ad85ae0634156477582ea153c05487748ed315f4038861b0ed122be1b5857b02b122a6198829906ee072a453c6091a621832450c5c10b8e1a0c33e82890d91136e27782da87270dd41df439186a2088a1c7c38f07220e4c077c4db01dd227e32f849d090d022e1a4808a912315e422c8808910f05cc2a989f707a122061288bfe8f1f42c4183908287b70f6c223878e90fb05c422e806b0ed715ec5d0417f8b6616ac0298d7702fe106419d876a90cb0de40b6485d8b2205a2417c55d08da0b6a416c47102fd1a3e347872a8ffb1ff4416892501a6247a416c0c701922b423feca2d120e0334512442b8ae610aa3c6c74d11b104c62bb80d302611e0601980a28ed717b43054767898620ac2c280de8ec73d145fb90668ec30d2c1bb82228ebf) (ReplayFast.packedGroup 6 0x2b642f28bd68263137c098834502e215dc0758bbd169e24845ee4345868a2612098c13102ae0db4347857509be213c42891f30fe612e41968a8107722a42196c54d0e0d055e5588505133504c626f81710aee0dac075815701221e5c2a78131071a1f3217fc2ff0aee0cb4069836b02ae1e643cd87bf10aa1a3c58782ad16fd0cb64e6850517850bfe4c78505153503ae3a4854d01d5063602281dd03da0e6c32e87110cfa17ac5d28adb228e063434d8af4851b16ac2d9841084730bc432e82230a8a0dec57a86bd0d9216ac5e442318bd61bfc37c85830a7616ac2d685570d921824398822f849a195a023c04708da30120c6c5570a761694208417f86a607c40f9831d052103ae3e791f30e0d028626f80ea812b0e14026408d8bd61c4432e824d0672088c37c87390e6a195c2d986c8811317ac388865d0df22bd42ab8585022e14ea02ac5570afe0b6a023c4fb07b101165ab805515ea155c2818a3d0e2217ac32e86f906960bec023860b08de19f417886cd1046023436489f905b61a1c1d685410cb2207c2e686a30d4215a429785850a5608bc1238253010202541438d17064e1a5c14680e5008a028405880cd025a05d42478491015202443a48707107a210c42391970efe2024044886f06e621fa044c08908ba03b4170899e825b031c0968a8700d22db2096c06b00da290a063c8d3018e22aa066c80d10ce216c038885e81633c5c78e8f0d1e2a1d5c78740a18162123c248808f015203344b9897112be21ac3a380a0819b246c3a380cd01a6152c430845d127d033642d8919121e028622e8886811f023c2d780d3019a23ba022c0810d9a03f40588045011e12c400b8f04808b11bc366854f025a166426f84e309ce0284496886b008a150a058c0b1163a24440698940825b0f6420883670086150c6548aa081fb3db47b28f631ece1d5c7b4409596ae015457a8557011a17ac388860b08de0b6c32e867d147a0bc4364852f0a821be41a5832c8123280451089991386274c1b68768811b1974388867d09f613fc2d18b5700aa2bd42ab85eb0df2011c23c860b147a02341438d1706520c7429d867b0812094412980410019023632e87110cfa13c427d84ff09ba208c5ab805515ea155c51e85eb0df20d2c023860b08de0bc413886cd09da2c1420880950a6e0fbc061832d169224e4309864f0b96189c2a2822306ce0d7c0478091011a0a3c0d8857d0fea04b424a4091814a0a440c280910af9025636084f109f62d5c2ab850305f611e42f587110c1611bc208853707de0cb45a4864f0b96189c11186c306f2020c7dc825d0f6a448c23f86bf0032008478a40918fea08e2046c01f1f0501565ab85eb0e22182c237865d0cfa28f402a85570b060b6c36082ff0b8901565ab85eb0e22182c23782f10cba349c1a5837b0446193c02a84c71355011e2f5865d008e171202ac5a30e6d011e2f587110cba19f402386ff0df21a6c17f40478cba1c4433e85eb0c162d5c2378a3d06960244143804709fe0bdc34d854115ea155c04a82da808f0154255865d0122121c51e828f06961c4433e85eb0c162d5c23782f10d9a011c1cd837b06460de432c8d2315ea1b242ab85a30a7610246aa8375095603841e38fa0808f28f4143834b0cba1c4433e85eb0c162d5c17882230c9e011c0468af4808f11bc2f580470659024651e834b05f61974388867d0bd6182c02a84ab16ae11bc17886cd0122155c378869701fa2b6c1308d1706520c9c18e82230c9e09441238253051a2b040708371010205fc7d084ab0ffa0f1c06980cd0d9224241d6818c82ff12ac5608adb0a061974388867d147a0bc42f586cd02fe16bc1e382db0d9215a429583ad0b9a08c4227891b1282218449f89450e8e117426f8886889f02a458e43c789ba13ec1b343718aae16048ca428d89fe0c04072858505b505fe56d8ac10102038478c8f6b1f9e3edc101892f168e02a44da40fd96ae28f432e87110cfa17ac30580910696015425582f1052203f427f86c1051a193c31285cb0b92088c2a2833906f203840bf436786ce034c066890f121a23bc16c891886cf16bc1a285770192246c49e893f128a1d1c1a3c459110d0d1652b8a5514be0b662b984590e92221a0bfc5a3095600140bf870f090e0b641a286bf00423f2a1a2c4b5173e41ea16ccf5f002e3f42146c55708de17ac00484110a6e0cb207ecb570aae28f41a587110bd6182c23782db11420256297832c80ab2d5c2f587110c1611bc32e867d147a0bc402a80910a06155c04a89f9073a0b6c29785830b0a15fc29586f906961a5c41186c90d0e0eb42a08659103e1734351822f048e094c196808105f61b3419380e501fa02c4118828d015228444df89fd139e26441b885b50ed10a3649a8943124a06360c6876284633df47bf8f8f1f161d5c7c6409596ae17ac388860b08de197451e809507460d2c32b86f90c46171204aca3d0cba1c4433e85eb0c16015404885c50cba1c4433e86c109e213ec27f84dd16ae155c2f5860b08de28f417886cd05fe1be434b80950446348c2a287610cae0de430982d918d231ac59b8b7b1846259c5018c4717822a541a482310aa60a3216cc7f50fde08e45078a1113de24044d689bf13fa273c4c8834704620a3622c82d90ad508e60b980a912a625cc4b8895f0e8e1c1c4488846812b)))) (q (q (ReplayFast.packedGroup 6 0x1b2426e85a30b6616ac62182f706a61b3437f80b1081209d40fa8db31ae60e6c02087c10c26172c0d180908117031c3a4808b0156028443140c792b202a461340ab908621143bf88190556255c61280291009024606180ab112a2bdc5778af315da154c04840ab818e02ac23087490116221c422881905562c442b98b02818f226444b82d91139030e4cf899d10e226844d189a70ae611640bb80ea81632b6c29d91dd070207cc20840ab961a2c545838b230a9e0242050c0a911be234c47188c10ae60d1a048c57304750226435885910ce218c16c886c80d3015c3888047147a197433e899305e21b242f58609008a01a437f83ef00d62b6c2e282310c6a0b4c8ee406b947a01141a9865d0e2219f417884ed051901a602b865d0e2219f451e82f1008e1b242d1837b0e7618d43a240578cba28f4388867d05e201142f58609008e264c36485ab0b461be457a8c4300d6015c17b8069073607ac0ee824904962e940208287001901a632e8a3d0e2219f417880450bd6182402389930d9216ac2d186f915ea01ac02b835304460c84034406b95ea1c442f5865d0df228f4022867d05e214dc19c81ed051901a60c381f480af1024243853a808f1c442f5860907fe28f402283530cba19f41788687075a1b04035808904461cd437c8af505f60c8c19085450ec20de4281855713f2134c46280470a760cdc20582db107e0b040fa883708e20a3c350830100d202c400b80fc808f28f432e87110cfa0bc402285eb075a1824360806b011247b41a982230e6a1be419184d315ea155c4fc83790ec21514190835f0d0e1b342b4857f008e02ac02b80ed0142024406180c68123137c04881730a9e034c0968ab11732324c038874d08b61daa096c7470e56214442a87f30f36202425c841f08b6056455640d3977a31945bb872b0f860ab2050c4df065a20f48cb87970f7a1fe4395812d014205c4069815901d612e4156841f16f102863a4899b155e0284549412d8e922efc4ea80a117b103b61a982f104460d7c07680c3025a0cb441e91970f2e1cac6298aa3171201c40ac412d970e2a84641892118a103b61a980c786020a3c4d9405786a60bc4111835f018e015c54a8c6918ce2f0450181710e92022c11e82d706922da2063c0c705ae03b43958a0916fe31c46378349055a1efc0b9878c81db213c42891f30f7e0ab44de83d116f9031e5e28a59168e24845da405786a60bc4111835f01860c04052828f03ea010c02b80c7139a150c5e140c781a60b5c444898f15362a6411f880a815702ac5858acf1456034c06340ab81561cac427885523e61e6c1968b1515b228cc0d78b0701a622ba055cb1716562c2459289a909be1d24050c45b110d011e51e865d0e2219f4022835305e217ac30486c100d60224111873515ea1be4191857f0ad216941d691ed09a6155c4fc83790ec215141af86870d9a011c05580c701421cac58b892916562c2459284e102ea04b2050c84f10a247cc3bf832d162a024449380a115b1031e5878a2b1576248457e40ab8d0e1b340c6817501560094017802907c220b446188bf1196231c0ab80c681570b840d8823301da1dec8cb872b14c202ac526423389c2139c54a41b185c206c4119837310a21dfc07684e109ce311a119c2e118a62de45df84e1015506c617081b1046601c40ac87990efe1efc07682ad09c2139c5e04233938a2e645bf8b950e92139c22d877483630dcc49088510efe03b427084e716f506360c688ef11e623f44908904831b08cc0c6893312da2484488418d82e6153c0c682370362137c4b98921126908ce0b9896312ca24c449f89610692185c11988b4846f116c4bc8921126d06c6075854b12f906360c68912808f28f432e87110cfa01141a982f10bd61824360806b0112088c39a8af50a4e1be4191857f047217342d28557075a1c14023418d9232245c487815788b60452096c45b01d5011e0228a3d06a61974388867d05e2088c2f586f906f215140c381b10ffa011c02081a28163020407082fb03a205fc0348f0713823c0a035c405080e0b6c295873315e901a6040818d0162033409680690152055c035418d8102023c11b818d0c8a362c0928ee91dce3b943ab8ee2846f08dc4af91a7121d08de22780a9188d01a6066812d0152263443c8069137501ae4c0806b10e5063606680a90259055e066812d00e201b4054886e82631b1c74c40898cba1c4433e85eb0112131c37c411589be03aa044c65d0bd617140988089008a092412081eb03da1974388867d0d821a1c2f58609147a0d4c17886cd0d36173435186a115ea011c0c68523022a27e4081832908220a4422b80a502ae31a46178c830fea138c2a5415782e214144d189ef13fa273c5018a0d137e284416b84e30af60dac30c82368263022402281ed0cba1c4433e86c10bd6182436688230d3617343508af5008e06342918117022a27e42088a9f151226445518a7b15422a5422b874d0af2138c44340898cba1c4433e85eb0c1212ac0c684c7147a01141a9865d0e2219f417881eb06520a440528ba90206092c12482410d8217ac34386090d9a2bd404485230a5e045416d89f9066e115c09886a30b8904c617f84df02620d9c0ab834506da1a3c427885323e61f8c1968a8114962a44447806d0c3610aa1b3c4df02e215dc06980eb1762) (ReplayFast.packedGroup 6 0x392293c3a30455131e26380b68a0b19944bf8525091113fe68880b683870d440e144fb86120972148c431052113e61fc85bf079510b629980b707ee439421644ed8cda05da217c5f307f20fec21781dc89bf137c642417982f20392029c24f08e2014c3c044e78cda24ea271c72916a1138634884df8b7e2daa266c4cd210221047f544cd89be133418590a289bf3fbc1838ffe89bb122c242865f0ce9134e1008a70899b0c241829092898f170c24444b98786072c5f2839b03f512560ee82db0efa0fda1dfc66d077e24ea249c2db0bb625fa216c43d085911de38780690795118e34882ff12b50efe16c830d06320efc1e044619a7e088a203c70f01462e8c1cd8b5880ab17b4203840500aa16c222ed0a10e52427222dc65f0e890b265a6807d048a0b2222ccc850aae1a4222bc4c105b50e7633482db073a1314245442b861610aa059c15b01ba450408c826901660d5465541778ba2121c0bb848a889f14cc2d4442b8a22304a20fc511061601bc60987e70e4e43c4537864683bb14940ee440b880e101416d43e18f960f6e1ed830b060e3fb21edd1891fd10f661be837507360e5c64b81c687a306940d38222878f17bc4ca43b986a21a0a1c9c2871ae10e4663a83630886155c5a6808302ca14f20e2c66d17de0714137438f807213f41f1438d80263b221c3d0790a1a41ba1c2c223078a026c3ff437b84120c3411143738b0e01f21b8c4cd0b020f3a1b7c46508210db6186875504450dae20d81fd16990d9e33d82ac86bf19ac13786ff0df617c4643435d8d120d5c6bf43498652228c45d8537160a047a1a3c1ab13710d161e1831916750cb640e8c35079d09fe13f8d60817b34bc0c08273023e02f4608431d8a6e04820a0c1410ab6126a0c6c18d04d50c061bb839085ff11c402a42f186b6181c6b242e1806a11d405142d985ce0bb464c423b873608ea16bc40918e90b4e2ff819c85a3035413542c1884a080c89c42ad9afe23d4155c2af04450a7e69583fb080e0b6a148c44105b50a3e1858a048477093c3ff42398476007411c423b84763c340098e8a8477006400b823a847f0bcc661423d83421f1c3a9839b059908ee0078ea28473005c0088e8e846f0e640da423380223eea118c6f52345087e1098222840b17ec8aa819312722cea0f6c8a90399077628c82da837717240d8c65d0e8906be33f868309ee2f1a0d1c35d057e0636562826e82ff3104072417582ea02a20bec2c701c905de2aa8c8f09f105d62d283da82e7204401440f1857603c20b8c5fb16dd05662e8894a82af17d459a413185ce0b42096c1df13ed045621e81ba81fb16940be40ef8bd62cba076c5cb103502462f5809081d70e6451440e186ee154206ac2ed136102ae59380aa80eb11b403a40d38bde312a066c5811a5103261868c9a818f0b9c1c940c388922d22058c351162502ae2ab89f8815313d441740a18ab21a5204fc5cb043d02562c88a52812717ac53940918cba26aa047c6b90b121ad2046c2090ea9022e63c8946811303541228793045501c61c1837d01b901b618286b1037d01ae23b8a2c80d313bc23a82da80bf094c64a4047a2d60442022c243044900a632e85eb008a00a4126829f0cba1c442f58a3d008a0d4c33e82f100520934111804700af0e141bb86f8808f011451e83530cba1c4433e82f10052093411185eb00ae1ce437c831d011a30542e386c90b562bd44c983210b46011a02bc045005228f41a9865d0e2219f4178824d044602342f585c50cae16b42d285b30d921cd435086f915ea0c74190804781260d4c147848703ea2fac29d402f8b122692016c6ff0b061be2015c26305a60dd416540298e2217ac3048a3d008a0d4c32e867d05e21b3402386c905ee264c62185b30b46137402b809500d200b403584090fa6134c02f8029005e010406180910c2626ac529873b0de202041cd8c3f070207d407087fd051e01b401582050c7a080c7b28eeb024a3e42036ce9f1d0e049474b402f85c630fc6d9402989a600a40388175005e1794044808f011615cc22c80eb00da23a2045c9ff0116317a036c1750ae603ac50d8b930a9e02a4036838e811f283463e808b900a1e0c1e8408991c2281c6368c67189211843a4808a80e30224230807111fe25a44b5896712ba1d34045c573110d01c623081770bca25dc4b7808f12c100a62698029011225444ac895312ae253c0bb80aa80bf092c04f8223070e020a014c17509a601c402f80290b8a172c529407182ea134c02f8029070e217463082cb10d100a60148c251182308c60c8c2716c629e43a6855300e100a62a780a90052231c6158c3918362d9c53e874900e30dbc064887c80531d3401488a5117e221422d836f00e2230c0ba857301922e82014c23d05c200a451f846301dd017e43b89f313d627bc4fa80ab13d900b60348a3d0cba1c4433e82f1008a015c04a80470d9213742d18c4313260bdc2f5860906a61b3456d82871a2e171402f80a106f60984194832702fe0b8c39d85631ae6184c2e585c900820244098802d011623e443b89f313d627bc4fa89ed02ea02ae231808f8ae60452016c0e1005a00bc055808f1d4102ae01780a90bca319c75f8a1d1d7100b60408089019a00b474640a18e2217ac3048045147a0a1c02f865d0b8a345c33e8047132601a41788057012a)) (q (ReplayFast.packedGroup 6 0x2a455f42379b3a24ac11b8bb28e6708fc3b8472b84d6328414d8399066504c6274813115b51c1e0088ed88e0b0c2428987f68b231c14383859100261c3e0028e908e13078c004841301a51bde00286f68e0f3cbc382c0190b211bde0088ec6855b004476d4263855e0ae4156822306ae098a37ac0111dad164e5c7822304fa0c3413942d39446164a108c22304220b4a2c8c6ed0dea3cbc7ab85d1000a164435e46f5801e1bb42e886f50dee16440028ed68def005c00285228deb1bbc2e88591206d1bbe00b8f9a8ddb3cfc800800f0dab001476242dd8836352a0fcc2dd03f108ee121823a81e3002c078437b84260dea0e2c5d103890a7e2f6829e855b460c156417589ea05d2340c57f0d010e2e2f7838a89ff14cc27f46cd8bd62c820d1c5cf03451b1e2e7874e80570b9401540518bea0142361c5ef07551b06184888b1a95138e28984e280bb3f1c7e1805d1f9118be3f5862f06fa200a2acc31b0cf50906120877d0ab2184235fc8810115090642581f303ea090416945598ab216f469746bd9e26004474846b980223afa12ccd4b04b21f640fe90f904611ade00b88b88a472b4c75243558a3a126a08ac0111f7102e62e684cf094e19dc69b838e80b319ac08a8fdb11460ca468486b502b645048e8852306aa02e45828c91053601645ab90328d6b00747cd4115802640c40208eb3000240cc08a903680a3172422480c30436356c03f81cb08e600d40288d4682e71974020869502e611f417d8a2e8d4314d45d480bb81761a82164c46705911ac628783051602226c40b87f68d4f0b2466646a3812a1be205dc0bb23991a868e6856114a10b260ad82c88d37423441190888d2f14bc0b0811a8c8b1574250402f8dee00bc37f451f8cc6147a2b2ccaf0241147e2e685c480af0cac1cf8be3076100b6388865d0bd60cac1cf802d0df2015c39d435f9a4e00bc57a40578bd61974388805686bb2d9429a830311464774194868b06be0b9414d871706b913c60b5848688c71724578445f8cd60a1c51c8711035d115614e8a24862317ac2784115820600a44ed81148527198c14942ff8cba05ca08ac66b02e6208c3888b57064e0c443538d7c8083100c020903081af005475c405b80b64732020c02109e601043e988bb0a6e10f400e8f9d2282473418b85650f8a1a22020cfdb004211e428f8115060a13cc020800700020bfc23c85f7081204ac34a8c850a06035c89241158082045422a8a652065055e221815718e9115600a8644822b13cc02081150082000417f41158bee10245328c85201501060108040813b115411183c50ea9010623c84f30a3e17dc04e801d00823e7420a82f11f4a2b1c7d44041813a13cc28f85f700821a2420a82f120722b1c0098ebc813b118c279818b020640b434785f70d2214ac1788459087a321419b870f0792027422f84d5083200a408a901488c7010434742ff80263aea020c4f30bee010481682f18b9a15c2020c4f3031617dc081902d082a15c4642843d08b21a442e085030a560cdc1e484ab09820bfc23f82db08c601fc3f3804102920254178918b0df20bec088433787ae0cda34ac48d005240da28fc021203613cc28f80010d1d147e0c58103205a147c347c0131d65147e20a851f206d1a260098eb48a3f17dc348852b08b232142b889b70082147c20c464580023aba279c0191e5d13c633d864f16410e1600c8e8c85f307f403f42f185e21b9c5a042cf8026006474842978b9a276208ac5f70ae226dc2e68459087a321432285b307ae106408a83c908aa00a426084f309e21c3c167838500060a5c01982f88d0700647a4451f8b9a170420a80290e221adc33f82870d06168428f80908d071c4401485cd082a128438485b30b460f5c04883c907de2d5c1178d7c8cfb004c7494659803a3eea323c0131d99035e13889e320890116388829a808310f41ea84710792256c387807f01ae058c0228040870b0e141e2832113ad191621c852b22a918fe10d8c1e893b1274014408f811e0bd40da422d9abe20cc10a82e7047a0b341bf822d07b118d631a8ea88c7b0ae411d8bdb0ffd18ee11f81b48b1f357c51d8833042a0ad416183c28a7704bc16387bb0a76163c5db4635801e3c7a2bcc6690af118ae2cc8bf48c4f19ac8b845838996160a312caeb042a357c1278bda874b17bc10a8c7317ca0e922b6c3df066501962b680648c37123489191c08c0f108411345e58cc20fca2edc6610e89171e32f83f28b2313242c8456d8cd60c9c2b6826c8b1316241e645b581ba30a407145af8bba0f4c68d408f8b9e1ad4047862b03410d9e8c183668347199c0d1459988361b521b6c67b1ae1063e267818e82ab055418c836c8b07173c332883f058e2d142c186bc8b2f19b4142823504e606bc1ba80b10dce1c6c0ec83328b07160c5dc86ed0b89164e53182228b23197c377882a8b1315441e5457d88460f222bdc66d0af3132437790e2826319d45dc40eb850a198411a81af01d60af4098835104d915de28d849a8aeb0fec69589968ae7119452044db8afe136a2b5c375065d15a631d81208ac70cfc31f455386960cba2a8c4bb08450e1e1c3906c88af163438f444d8b0e115c226454f860a272222dc5cb08b5153657a858d0121152e1bb82248a870f5416d435b845e183a0fcc35b03f231741b2453b899e) (q (ReplayFast.packedGroup 6 0x16941c78766840f056c1038ab682ef05dc1f2842320ea111e1ce805d0992164432f882b113e121c3408bb902b605aa1ecc67716a60ba41ec82ca8847017426485910ba20d0419e8c63088e16ac64784fd0cee46920bbc005206e0174264865f02ee40021eac00500263b3a1cec05d0b2211c42648669090e15e42df854304ca0e741ea800b0c6219c427a865307921c2486443d5a06e0e7602e8591099219a42438ae70a3615e42df8177092e0e7421183c907aa11cc2368a9720e211de0098ed288e311c481b8477097700140098ed688ef0174264866902ee41d4238c05d09922b9c28d8669090e125c1ce859108460f242388a1316ca165c2bc85bf08e611b454b909b00ba13245b2859115ce146c3348487092e0e7421183c904ca15e42df847308da2a5c0bb8a1320e242248658ff7158e431a238c59100ba132457386690a36121c24b8423073a0f2423685790b7e11cc54b9032865b40d48048ac720710176509805c858b0b142ff892a859b11c427c424189d2165c098405d88ee2eac02e41c58dea3f1202ec05d04820714002854f059a1d1a0e2c24100ba0cb425d81c50bba0ae42c944bb848200142a7432d848211dc25d805d07ca19b426181f7065a3eb42e8818d05721d247e2432d8482017423b84bb098619b40fb832d00ba09041f2866d0ba2063415c87490de9130e7e085910986151c19644c387ca19b42fe9175065912ee2c8805d0a9e298c2ee9183044617443a14477800a0902231c59100ca19b42748adb13f615542df862f0bce14fc1e4863909ca1a0222ec27b04d5090635a805d04821174273900088bb017412080650cda117423184e915b627ec3408bb90b7e18ba231c45d00ba090480085910ba208540e28d5f0c4a1d4c06d824919011176120805d200213b433685910ba207146af862508ba0ae42ff80db0a3a0c3c09f811e84830904216ceb307e300447cd42f9841e08ec4a342cd8b221a9421e85d109da0fc463d85ad08ed090635a90332002017433685910ba213b457487ab1b2a2ca422e84c3055e0ae42d6824083c3174410a88330f8e0f64166405d80ba0784216800505f1115e3db8a5d071510b67cd81e1803a01762c8805d03c210b47d641e188ae07844ca44578ba208b2216c59100ba115c1e3842c88af164402e903308ae41c40f0c5bf042a357c41980050f8e0b3434e837f03c21d4222bc99520e10be60098ea4854b2a1422b83ce80bb017484f84e300ba172432f874521350176271855108c60a9402e85891fa60a8c2c882650976030c2248fa71faa00141838a6d05f1162600e805d854a017483a42a580ba138c2a884630cbe17243a282a5003a3f02152c65f0b921d142c8826509760a941aa845d0a9f0cb47d642a59f5a41dc2a782650956030c22482a5076607f43a090330e4e2c64321446388c6138a2a8c4e3211a172432f87452111138e2718fb9003a017483484e389c63f0c2718fc70aa2138c2c482a30baa3ed41008fa71f82002c349825b1fa91a4e3348b650a6a2ea42f586d10e2a00ba2eac2a31f6a08047e0874d04b63f222c4c4e300ba3eb22a8c4e31f8e01747d68fb5158e3e4a2a1c591087a14c44f044e380ba0074216c085065b004476242598e522cca042c005200101a6002900880bb16442a3805d1f8601742c8854700d200140088ed480d301742c8854720690176042825900d20cb430985d10b223e4c7dc8fc91f8e1ca47cd80051f8a197c1aa89fb0aa2162425584bb14da01fc0fe88130f42203c410861d0baa0172196cfb5010b021480d800501530044764408584b2021400286f70e0e17441568729060e1d045a884ab0a0610b46314085810a096480490390c2617442c8903b0e520c1c3aa8b510956140c1e783cd02ee121422386bf0b86197c0548c36810b0cb404283f18ba216442b885c307e1021612c86130ba217f404290c888bb11744fd432d80d20cb224ac5ed0ae10cb67ed80050ec5096612c832c88bb130c25d85910a86162212cc66922ea17ac819800501a30044769406981a212540348fb51f723f1c2c883051f7a3f247cd82590a26001420d8a7106822afc0fe845c892b0344034832d8cd217448b88fc081a3040c2e88591087a15c45b585c30976130c23b85ad092901a606884e300d20cb400280111d95117603f84bb14d90cb618285d10dfa1c1a034c4e30b221744068874300d2040c14c832d0206184c1f090a1212e11742898615116e07f420d8005157e31ec23a807e865b184c2e882a5060a0ecc37e81fd17de2ca419682a504be1ebc41082ad0e521a4c2ea8c0e81a340e480d84e300d2040c14c85d1054a0c141d981fd17de1f1c19682cd06fe034481d44e3a11e01a408183e1212241fc271908480d31dac3b880050e0e174433491712192164433489fb098615dc2a8858900d2426c152830505f30be41d947718dee1dae3348769a2ee40ca3b2cbcf20651d8e0088eaa81a31ca43aa80d114e91d5639487408a4f17ec6928b4106ee149c454474f8792149419b46098c1a18240f7810a8e9b2d9429a835e846307f411842d38bba0b4a3a4c5dd0b26021400285fd01d616ba3a3cfbd00223b3a39dc7b31af91ce639a90328e6f14cc47d44e78cda17440c682af09ce0dec1d747358bda45d2216cc8f09090fc6216853302ee45d424484c307e2) (ReplayFast.packedGroup 6 0x90c26f81ad03fa03d4210901b13e240ec22e8fdb08f60ce40be447b80363cba0bec15b228205f42818132821b285c26f80f50842406c27188dd028e04cc7ed903b0a0640cc34a8147207611ec3f387ed003643c43db8f2f22820bec18b8323037e097c2ff81fd15a903d626f80f502190dce33d8cc881eb03d40d18a1681eb285c81b82bd076e332400d8f2f068e03d40b1867a84f70af481b8cc90cc209ec140826f0636006c2ff822313723cba086d0090a3640bc26f901b1fb6285c00d8f2f021a173c8198a15206d04360008eed00063dcc0928305076e138c29f829d01ea05243d4810d2076462c3f3847b0d2a40ca07ac0dd01ca03d4018837309a114fe182859b222240ec81b850313c21534819451b89be40bc000800300360084797900102b614fc28d854b858e1b1c2a1c03701b914fe45d853712a9146e81c901b076e40ec1838aa70a06450452891cd0b4204fc2b584ec82fb12ac0be84e289f32fac81944ed82b62cf45a940b382b6020c1548245044a0c6c1be80b289cf1d440ce44e582b6020c154804f0132152c08c44e3a06212bc81c44df802a3aca05ac0b509bd13862658b4489bf173c33282c70996201a264c30b116d130e5a182bd02b62d4c6688b80895b006c00f8f0a8923006c0108f28891f006c00a8e8c890f0c1c39488b688e7007c7cf4463801e3caa047c65b025e0b1c363820f011d1176182850f2271115e14889e0888f049403642fd954a0bf221dc72b04dd109e00a801f1d410a3e213828e886b00843ef442f8e5210aa211c4231159102e205842e8847102409581e90142183a20ed06306163f82159c2b308b90306060889f1472000c50f43f3a0020f66010902c878f2e8c15443b1803e3e6a1d5c0151d6d0e761f99032871f17b4148840b07f10ba62e684a7099e0b1c48f42c59d22005c29141e186122532011c3e504ae008c6af82151066078414e87510292056c3828fda837745040ad837103750aee183824082730ce41118139023109062868729017e166445b42318e5229aa116c00f1e6906ee29c855b023105ce2fc899482cb17444ca8d5f042a17e463987530746092412781c715d6056c198414b8ea2251a079c15b0ea1024e002901b000a0216011902e805b3e5c7d280511e15008e0118085005a024c0028039031640c4279903b003a3e6c05c80f3207212ac151921c812700140499033206e021c804409380460214016803d0316000481c903b20120a8c00e8f9b00323cbc02883d9206a12ac412402d805a008c00280930b9a198c2e285eb2065024e01c903120720a8c8199037104606ec0149035091a08041d982fb1a4e024c28181d108fa472c88a402d810a001480480010b4e40dc4d7865d0b9200b2042c14b000a3f6a016c32b073e0ec42fc802d1aca039c38986a28047008c04240d9935e41e2011c1650ba2052c0028fdb004605cc8199037018a196c074903b206a143418386e10582123479789871b2a2aa43ec87a516520b141f581bd0e360362108c7a70f6a081e118881282e7001480481732065008e0b285d1000a00941db8207000240e46cd8d9700063dcc81b9033179e40ec2868307153a3e6c441864b0d92084481a87290dc20b0405f88b7091e124401184ad083a1f42108c64b060e143404f82110e3608b40e88353037a1a1430d87a6845b17a4305860f0c9a0ffc20883eb0aba1f6434290f92209081e2e8814b000a3f6c81c90090a0e40d481b89af207608b41038f2e845b1434319903303fa1b0a103c22d02b618920bbc50d0c6505ce0f385ef08760eaa03ec03905520f3c03e81611999052e0a58005205d052e002901b000a05940a5817304ca0144255884d0fce43c48c5850f11b640241828779021e012c0008eec82e705940a5820702ee09042e69001206e40cc81a850f020600e481c82a302e640ec184825f0e960962120c8d70f6e40dc8199001135e021c81d83090eba40e2103c14b02ca05dc10385cd065a4002103c1772012235c3ac9035111a40020bbc159201205d61e3903282cb001401e414b800a052c02ec05d1e5d052e01c81651ab2040c2e8903b2062406c797830902b2235c804878b02963e6c29d8507207240d421287da82cb3cbc81b9033179e017600c9000807b40c401cc05d0992164401e8039087a2dac26f83c90b8205d42434039807200f422390b8807b001401c902f00ba13242c8843d09c21d3c26f4039873a017426483e505d213a456d8039007a1a045dc403d8072017426482e915b6081c2c84039807a017426482e909d22b6c2aa83e5073a284c01c8fdb0016090201cc05d0992164433b80f5007215f201ec05d05d215ec2df84c915b613a41f2866d02ee062c1ce859104ca040c2f38bb908c60f240b28681226e037c0008005057600f439f8081044a091c453903285d30ba40bb838f07190ba60bb818b071e0ba41f284471ff60e3c1f28447142643440bb838f07ca111c81b839d0b22017426482652192433c2118457071620ec17d825908e10ba62c8805d142613240ad867716a60ba4165839b06fa0dd4041807b0f5a10d4051447180263b6a1c7c59100ba284c2648177031603cc002838e88db080412d4423958e42321c7c3e5071e40da079c15b0cee2d4c079803105960df403d438f80ba13241ce865f1056121c2f38bb90792))))) (q (q (q (ReplayFast.packedGroup 6 0xc2428885fb075e120c0fe841b0c421adc22e800f08c73afc29d8ea088bb3ce41d68f3a88ab01540a786348883053c02a82250c6a11542204453801e114a220ceaf1d3201c4746414fa03640ec1908055029e3f6c01e836b061206dc2e8899510660a7412f87b711ae2aaa1ebc5d111ad0cde2fd843d0d221a04663414f864200f402a814f06420dac7ed902f02b240220a7c441064103e655f89dd18f502b689691611aad01de7ed83090ba214ec1528c090e52414c0ac901680e3144452382030f4e1e94036912321f211f405684fa80ab01c422e832120760154049805d2066262c03b4055812617ec21e8c85104e1a4417885030a5a0cdc1e4901b0956015423f903080ab12ac3f28821206640e402a8829029e13041518f9480ef079c2fd83af09060234109807709d6088c1eb80f888bb3acc190807108ba004c800445d82ea102222ac00f1e5d114e0098f28888310f427c800c81c7174411f84c1056a038a1c2c3851d59023e75b800f1e6501c606a8071011e0f94049902c811f023c1b5c68f20010aee2318eae811f406c0478071201200f481d82bb207200ec21642c180223e5a09ec55b0a71023e03880d5203a402c09e80d5208a3ad404780111f39023e06a9049060e40fc28682c11e62023c823848706d629c2038c0d500e2114c220805c88a740f47998093001e3ada220c0d5205a10242e88f2f002e3e6c81988830bda13ac24144239d62003c79644099e5e09160078eb2844b3cf40078ec080e310248178321087a108c07a8031969a0aa4122803100e20892211c321087a003427280f4881340bc19083c78ba21254819437b82b602bc233852109b50c8606a902c83570f1c5a6413d8d12400a06ac0d5095a03540828097014e0c840b384910cda0af4668818119420c6409e82230356123a190c66d0fd60af402e40d58762029c04b810501aa285a0c9c39903d104f60a18cd106f5035610a866d0bc22bec19081430b7e000406a81ca8257085431787eb0b7232042df82b905c6357a04bc0972069033e09b8533025502762f781e7143214cc05b84b7182e046c2c58452812f029c04b801f1f3611ec010801520023acc04e9032812f041404b83e50842064c80d903b027a3f6c2898309019e3e6c0108583200104f623d809707ca007c09e8f9a8327025c81d83b108f6406c1f2842120721f6c7ed813d82b6041405383b7004200548008eb303262bac00080030e5e11ac52885290895025e04b902f08f6029c08283b1027a40da1f3c5ef084504f632f85c70b521464292813d071d025e04b847a83f7005c79e41378a66286405b8d2b08a616842c585870236106409b84dc812f00840538105205e40042fd8b3b042a163c6928be5089e0cc41cc839b0a160de40da81fb012e2baa0f4c3a905620dca044c5fb025607a420483e701122e5a1b2c36522aa34ac6228452820b40d408280a72062406c220847b205e019481d860720721cb450b4441876211ec053810520360edc1f98d3f0f46085415e85c11a4a050c171826a874b007c7d0432186422e2c10a83a502aa050c1768da686430af410a8833028616fc6d382ed097102762fc8b3b042a0c8458f809c820b007c0828f9b08f6029c3b68a16885f16ac2d1853886bf367431d85b4869f1604367853c820b007c053834f0bf240c427190391f360414817842117ce3f6c195802120022cec23d410588f6137c2fc80412002095c2c785c116760c8417d821517ca000400185ff03320a7415a81052222027481b85030aea06ba1a7c0a72062138c81c8f9b20760084800834f146a3f6a1a7d0392062181c81785fb076e006c00a8f2f1d6608540ad8b3b15d60d3c5f2831f0136241a1a7c7d7088213b2148d0312076138c81c842f1fb504ee3a68692814f40d4053900880b7016c09d8290858f132c16386c708aa02d213dc65f027b125c2eb40a788f6029c1d840f5835a3e6a017c5eb0cd22b9c244835f005e157c36840af82b645048e6827b069e0cbc0068375015e0372053c13d084203d423680a72072137c22e8fdb0042131c800903b057a0d1c264c367206d131e39485130991117622e8a1688db04f421083e501ea406c26f80011dda11b43508fdb00420c1480085832066131c28183ed206e1f6424e8787225a3dca263cae706be40da236d01b08420f9481d846d2002138480d903b060e00040ad854b20721ca445b85032282131c8e644e19fb6160c3ed903888db0c1c23687570546140c2709038898f02ec1a7832f0b82159a24ccd2f181a13a2242c01f1f4d02ee05d848888bb000c0ad866d057a33442f0818119420d1c2ac829a88ab00dc07143df8b6e122a148c53302b6255405d84c684f7056c8a091cd069e013c197837700f504ee29980bb239a126424284890276170c2d8413da05e04f41d841ad803a400209ec13d09be03d450b866d15f60af4227818108060af4650833306ee34d401b83de827b285c07a840301ea137c000847b0006406c81d8307027a0a647b98eed1fb6049481d90372066197c0a085ed075a171481c85a90e52149438f89e8827b14cc05d8c59206d016e0ad85330236016c09e84ff07ee12fc14840f581ea40d2086c0011de103d61d8903109be03d40868a170842068c13d8fdb17ce40e2086c10d201105f622a8110821b285c086812f0d8e) (ReplayFast.packedGroup 6 0xabc5f882d1033108ee153812b042a20cc6af87c7057208ec1e182230b860c341368353038d0a9e10a82bd028620cc6d385bf05da0d12128c0d7093e0c8208ac51306161ca42638a71083618640fe8abf191222044a34075822a3b2201ac03500e9035e06b87ab046700c481a41e980de166c3f3829d21e229bc5f741e5887a2afc2e8837b16d5035e06b903f01ae402c0f280d720920c8481e850d0b962ff414e8109203a41142ed904082130c1c8d187b50f62187c878883507da106c379904081af042480780d7021307a40848fdb034608cc11fc1052032401c5fe8d39053a16747cb4233821207a40f281a30b9e3f6c0828bfd1a720a741198473003e08247cc4233a05641547d584b1119d0426119900f0466035e0f281e9020a1ee47bb8bfd053a035c08482bd074904267ef905d061640848d180010f6a04247774233846607a40828fd7202e40645fe84af053a166c80382bd003e3e5a11ec61f22462004545423383d207940828bfd053a08cc15e83b084673f6c10c86b12035086680f905520a612bc2cd42098a1a468c90e87b5077a1e7a0f4d031201204140f48bfd057a0ae40d185cb04421f1c46a9033206e17a40a3824f04a2158c03d41e9820a07940f441fb91aa172c1108753047a093c53b41e983d240cc074903683d32ff414e9039095e40ec80d921d205d07960298320835b005476b41778a220c2c538414787ea0db2029c5cb088608840298c74827b08cc76640ff868e088a065c0151d9d014e03f8053033901661e9860c80ab0cbc2b2404d8b4216ac2688178807f0bb40da82e305360944366403780720fca018c0310072184c1904031a062184c02a803100ca184c01f84f30c2600fc0a3832100aa00dc80085d107ca3f6c3098f2f084a237425583411a6e03fc2288b550b1a3e6c67884b3207100c601884f3019500c63098031009a032c817805900a9032e800861306420154018866b0ed101760078ebe809b184c01880412002184c02a8321006217dc3359174806f00fc0a3803106420154817803700ba3e6a01bd0010bf617441d78483057a16d421c892b006e0ebc15e85b5175e08fc0bf403f828e00c4190805502ee00fc817903b009a04f42e680ca827b032c333839c809b04f42df85c1009a0c640d68155206506b60f49036827b04f4819404d839e0734137826d04320ac4026403f828e0154190803102ee3f6c81781ad2002174410a82f91abe20cc47587c70572088c3ff830d08ea00fc0f28d8c835b400410a88f082ef0cdc2fd843d0659051e02a8031206602cc09ec5e5206d032e7cd82a7207102ce2df85c10c5d017600b8f2e809f013c2e883af0bf634fc68f83b50412009c53f91e301ce0aaa027c325057a23c4495821311ed00c6818804f00ba00c40279009035a0c8402a80b3200240ec0658fdb085240e2065c5111fb500c6804804f035a0c8402a80310167063c7cd4031a0763e6c190804f01664004100850d07ca032c018841b07da1f5481c40cb8402032c17d8a71078d032e0ad914102321a0409e40b3809e06b47cd8321009e0154817843d09ca02ca027c321009e032c02a81a307ee05dc80c8f2b202e3e5c21284b3028d05de02a83f7034605dc79d80171f5105de02a83f70ba205dc25981fb0482209417d829d04d22fbc6c18bb283f707ec0bbcf0b1f56043610181768197013c19080550196043480c85d10346405c80a8661031a0a7415e882509663e5a086c32100aa114c1f28fdb0f7217440d188d70f16115420e8f79225a043435c4455a0760c2c67c44539fb601540d184531f563ea4185824088a7174402a88d70eb20af4478818d03fa19841d390608197013c02a83210ba2068c15284552072114c0d185d1096640ec2868729028e209420d80cb06823334399857f12e911567cd845389860af40ad85431255013e027832100aa0fdc2298f33002e3e7a229c05506421ce4330903687f717b41fd43f78ba20af44788bb30d3a360c13442378ba20af411b88f0809f0c8402a804f0237068c03a9055201a414c7ed87b906161ca430a8cf903fa23c47cf4075834617442b88b6b087a170c55f818d09de0af406d84d505f2256c2bf807507ed013e8178035834617442b88b6b087a170c55f807d031a13bc01a82bd09aa14b40b080fd009e046a022c3570089111e7ce80111d6904ae10a812b0b86200a116c511015904ee062813a80ab0c84116809300aa010480084230125110628784468117174404582511651108e4919036878f004c75f4385a04e2f3c811436ba0222f3c80a422d86d60c8402a9033179e40da03cc07912a9053e2e885e3209a2f3c82840cf95c23ad204ec0390bf6033c04e813680ab035402a80f5807240b202ad01b01ea0174116903b01ea0c840a7809300aa17441c283af076a07f420d9031061214443108f2f002e40e429d8f9a870b08b481d80f520623dcc7978071201103d6190814f0126015421e80f50bf60cb68aa86d3198e0f242c28b9081eb0c840a78093087a08b41e380f520021eec196422d80aa3f6a0f0cc8f0ae5053e0a78423029e0c8402a822d0f7200f411283851fb61744220800f1d6e07842128ab508c511062e88fdb1e66078435b84531e7508b60a78441045a3ae2229c53b1e15110602a8321029e1104112845508ba0e16229838488bb)) (q (ReplayFast.packedGroup 6 0x3c61cc80f084cf00e4392411b803e046a11bc0d50295053e32d82b2829b00140134097812e009a019c033004d04561f280928047008c013410d9e5e00640139000819f15fc29c405d91920c9c17f403d887e4552013cf2f004e40c400d80f4804f00f40d18f2f08f2009c01e80171f36013e15e809f029a0dcc81b40279e5e40d408a80d5019e0a440a7805d007a099c0278027054e08dc00b8f9f1f5604347cb42a7806223341948393002e3e9a013c0272065013e01e8267009e1bbc11b803c8523003c75c42678ba200f413382bd11e20d7c4954267802e242a122c5a5083108fe326862d18f506ee0dd8fc8811b16140b640278bde174419281e7100607340468213004e088c15791e2807b00f479741b188b606c211dc65d0a6e1f4c11380c50a99089e2e5873c84230054745408f8a2644b201ec01b205a406c01e8003081102161128210807b00c401e8093082a40d201ec031011e00f411380850a0e08943d387b5040e0aea112c50d0c3e448c31583ec810b0214112408f84761054047423b8062089e0a78f36843314cc0fd417d8f0e43e40be40c78bea085c5f0870d020e031c0e74209801e3b320fdc65f07be31620bed11f00df0c24288806f02fa097a0f4c2c505d23b62042c085070a40720dacc8d089906c6062874c81db17ac0764085a05a02143b28f38810b108c042824482cb17dc29b88bb17da047a0a7c00f1d79046e00b80111d2503a600f8fc0812f03540198023068640ca019c03301ea008a019c033093e025a019c033004600d40744115800600c2074c03301d2008c01c9041208600c424e904481d3008c0198035014d00ce80d8023007200cc24f8114806740cc08d8023029e2ff422d829d00663f6c4c4825f0f6a1ec430f90f1106a40542e590610a2603a20a7c023007204520a5c0312085046e08d902e8273056c08c411b804600e40298115812e40b201ac5cb15e1008e01a803d004640cc2f580350ba2444c0119033018a00d40119033179e046c08a90268237008c01a817306d5045601a8023022a17442f1809302b23f6c08d80071d660a9c10e820f07e2056c33c8138823700d40119033179e1eac018905e822b008c0a78035841200d2082c6e70ae900d601a8023022a410408d88d5020a411208dd041208600c482281a308bd045606a85cb004600d44e880d4820b17c41b387110c9e1aba01ac115006a415c0829058822b00d40b241058b9606c40114035806a406a057c50f00521234300847d07fe1f9c4ef8b56806b00d4816403384422354057807b006607ea076c71715b900d601a9033020a008c8048bfd053a17c446a85cb044203b43318aa91a7223143988135182a1c5c20d86f9062e3f6c44d847281db2ff414e85cb022a046c7ed830504be1ed430f878910460004828850f119e0fac08784af01da0b7a08dc22111aa1c2c057c5cb044202ba08acbfd053a172c11087c70be223540da81fb0c9e3f6c320841b11360eaa076c04b1de1035e295845680c3017c03040af82b6296a01ac05301ad008e011803d015e008c01a8fdb02a640fc82e816520961ee424f85cb17fa403c14e830b01da068c15e905b09ae3e8425a8bf904ce1d1482b40eda0ba403c185902104be1ed43d890570c3e43c441a80e985ba1bca01ac02300a60592011c0af004603a401a815302563f6c0d185d10f560a940769039201240ec08a903481db008c07480350f5604ac057811b209d03a605780e9004604ac0d1903b1fb6035c11085cb205e40e48169009095e089c215841b0e4e305481940e9804604ac0d1823b201102fe00a8ec680ef3eec016c0151d49008e057802d017e001c2e880e90126054c3dc8077203640ec817842d0eda008a03bc7ab01260a6407690072032404c7578077058103b63d58fdb012603b46c481e90a7640bc0ac814a83d303b42e882a5181207a40ac9029022a40920f4d0530e52413a076d02b02b24152074c5d110ea2dac255901b1fb640240f4903a817f02bc104903b017e2aa406b8bfd1a7203b414e87b91fb603a411f900a81d3173c7ed8219055603a420d889b11ba12c47cc40e9852212c47d180e91f4d086681e901f0ee63e7a104c49f01ad02fe057903b053202fc803901720163f5c25781050fc2166a05fc0af2076362411d81530f7202fc2e58bfd1fb60a7410c82ab055a082481442ad97ce12bc20d82908557042480e42918b96233c20f85e92045086610c903c817f041480e9043208e1ca405f82ab181212ac19f87210586039211dc0af00a640b41489034815f02bc0168003168610b20f2c2ad1f9106ee7de8fc30c0e3f1a0bad0a7002a3b420b2c105207d02be0b28175015d052e7cc80111d6102be057802d000610b2057c02d02ca000c2e880070076056c057814b03ca140c1b881fd037614e417d85ad0356106c3d590352072188481d4165805a000c0b2823b084e111a11dc15b04750596016800702ca0ac482180d5056308842e582a7854e056c27342ab8c26041482490471f3a28743aa42a783421a7c1bf84e684a30bd417581988477173c09786c70cf2083c0da41658c26035e082902c805b00c406b825102ca04ac10a83af0126127c0db8063005a004475e416581ae04ac1288215075e024c0b2412b842a04ac153823b0b7e170459d81cb17ca0c643ff824b0446) (q (ReplayFast.packedGroup 6 0x2d4019427584ea009a173c4c3004d09d669c8032842f0b94667419b969a316c53b4107820e0b9c0cd412d971e03242ee8460820f04ac10b81070c060c9c13a8c3f025a177419843278256085c2e588b308010c365c78a0b03c634945a082970602069c0c4828905650a5e0f18a491859066e18685cb020e085c14b8c3f025a066c39141718312346c0b8412b804e1ddc0958032864b2e3c18a8594852f22cc14b426d8dd61ba436f826c8083007402040318062401218fc3e9062b0c5459f431d8cd20c743388488863b19a42448ae70cea16f2186c49f004d0b4e8c182d285fb0b0c1e942f380720bae002802285d3025c095802685cf10fc2968d04859f007481642ad855a00742e483d8855b172c80082ad059b005436a42c18a0644a2156c5c90b9641aa13bc00b2001086e10d8d4304ee110c1b1839110610a7e00e9074852f3494321824d058109de63a844306c6086c31f86f10c8601fc3028b3084db09d48aa85f70df630fc1ca42658fa60cac1cf8a7f063908e600d80171f5d08c600a8ec483cf079c659421980363cfa044c3e70946022438c8a66841b141424b849282ab064c0aa420b803a406c100c201003a082c001c01300063aca105c01d04650806043801d0b9208042ed90328403007481b4163994209bc0728b5302c60cca0fbc50d063d062e1c78519053d055e28180ba825317b439b408787b2007600481f702ae0074043818b025212ec00580b701de07b400282ce810f0014136801d02ae07dc0f184bb000a062c09480b7001603bc6928b4106ee021c10581e704460a240c482f305ce1b2c19b41ed83c600145a085ed0d2232140438117080a14244ad40ef83c62d0469280ef13c6091c1448760816f078c0028b410bda100c10c88a9074602da0d9c3090a22447c17e40878bf634940f6820b016d007625d812900160c9c1db80930402007404381b3001217bc0f1809d0462004c1568ee100a20e2c1068ede846304a41009096810f00741008327097606cc04390ba803b002400e420d8e52072c17d81fd0eba1edc40a883b0c3a1b6432489e4803b0c9c09480930039080600481b302520c9c04980390976002c00e85ef03c6021c0e6822f05f60804009801900723b447488edb1db20144286875d04623b52100c129071906ce00983270252024c76940b7874206ca04ec1e3005209940f180ef0aee35ec5ab40578656450402b407985e6062201ec1e3168234942fd8403007a01e410681ed189a29a203cc5fb00f2027201ec40303c617ec01e840b040216ac50c81e70d1a313430540798a6602dc03c8a18841b45540f18d251682149c050820b180108062fd81e31a4a07b4002820d07421acc1c4403d8a4a00f20dcc5eb037107de14b812980160ba409481570976076e14289e3001208ba02cc2230c9e0162082c1050cfd07661428d7082af001423b414f8a1e0442094c1570cc207dc14285b9031607640028d7106320c340e18129029e088c0ed8d1b0486093c10041c3850a35c411a8661035e070c35d85ab1591055e0fb818b2192078c2f782cd000a0c946928b410192055c0b8818907820bcc17385b5047105c613b82eb15ad055e06481e31a4a17bc0ab820b078a09dc0ec81710ca629145464325800a0b3c0fb90c903c617bc166800905d2002c1c581cb05f60554002821b04ee06241738dab16ba3fec77f80131d363b6c76a8321815a3b62166c325039908063ff823883ef0014166800904020ba40fb85ed1d8e0c848418683087a11643488681002214f41688fb48643080405f42cda11208060048201000a11c2100c32103ee0c9c0028bab059e063c10042a994a216ac0bd4201887a004c20a8bab1daa3b6410081771d5606ae0d582a902b6119c166433780422e120fbc1f7000a004c76341f787aa12ec0fb8320865b008432c41f7864e001423882851ae20bec00286610a1a004c5d5818f1db23b4c0fb84d31da90c9e00280210c8d0c86174800517190c7e2888ff286170ca429a80bc85f300e485642f584fa3582176c48d1a2d0bae123876085d3001401080390c8d06ce0d9816e82630b8c01c88d902610b8e6978675054d0b2e01c8da0854734f42744123a25a46340914297800a0072132c2dd16ad00760098ec900263b1c00982e304ca004c768800b00423b341658ecf082a0a5c76a8ed90402007400c8ac71d4a3a441518eaa8597002c74d8e8900423b341748ed50402007400c8ea51d220a8c2208eaa8547062c0ad80b91db20a8c1d982fb19660e5c1d082cb02fd0ba645e8ed684cb004c763826505c700e40108ecc84cb002c0108ecd1da23b6c00c8e91060e007475282651daa08041d981bf053a0a8c3d28ed902fa129c2678eab0ff605ea132ced1082a260c06182651db22d7425585d885931c0404a811c845f19742f585c50e2200a416e8b570522061c33f84f7094216b42aa822f0c462bd2061c15b0186112416442dd851a1912168c5ed07f210140d542c19aa632ec23786428577078c86442b395ae195c52285ad1b0230b20d4c3c50351073e041807b08d614220d4c1cf0352072a156c019055a024c7ae40d78b42168c06b42b1804200745a542ad8032004c74a426d80320ab2135c26b18fe09b2156c0210cf906a60ed831f044503ae0d480ea855700e454142a780721262148c5eb152d) (ReplayFast.packedGroup 6 0x1bc83c907507ca02bc005906500120272037c2cd20d2143c83581151d8a01bc83982ad13ce0a9441c800f1e7e0cac83284490de501be2878a9d1f5a096441c883b0f12448c3db806e8363003c195416d83c609d4069411b80c6006c08d800f1d4d03f62fd80fc81ef001407b811d8072042e00d820881ef0024002812d01ee174420a800b02160c9449182bb06e1042e0078edb1d923aac7688e891daa3a6c18480171d4a14ec288832081fb0d941a78d53198e155c12240f78036001410440618a2602b2021c7b3021634ba01ac039200500ae01a80f717e6018401580931d66004c02140f7862a010a030c01d008700d41db8042806b00d403082cf20d5018601a8061059a018401a900080c3007406a82ad104640da01ac061047600d2030c02b04aa002401a81b100c2098a070c16d0b42324202cc229033100d681b801d20ea031481b801d0056010c83a80fd00b20edc01a80e100363d5a070c0090bd645040ad85370272002c2b28a2703de03b2026cd6901c2062201ac00915720ce4191831700160ad40d3809f006a0664114800516a61b2c0ad80f7009a1344648869680b307ac02c40fda06e007402180fb803e3f1202cc1a50529010e2f580430a3e0162071c03900fa03f41e583cf08ea1a9a02cc04300b2038c021805904ee010c02c90010086172407d8039023a08bc3e985370a990476021805920e903ee0218059000e03ec2e48009006103ee021805901c7208c83a405980b200e4011800905e617ac1bd846501c60e8c0f78717062e182c5228629082a2f2c37d40e38072008c149800901f60bcc1bd85d107262f3c0158c17023a14dc24a841509d610e408f823f10ca038c0d28338823b0dec2328039004617441468bcb07c60aac631809f239a06d207dc0390016008a02cc0390046002c01c80230ba245c42f58009038a0dc43078cd50e2e289c37286e3023a022c07d8058838b04ec5e782f3038907c65e790b8827700e401181ef05e6174417e892b034e0daa021d06b008608ec8564043a14a00ac1f2804304aa42b4030c00b005609540d881f1045d00d601a813a8087010c85381b12159010e030804307ca11e401190ad04c700a45ab800b05b9018677b800700c210341318ba916ca06c436842638012008a030cb570056001c004802300662ea429a8b65097a0c7425486110caa15840304255818a00ca07dc39706fe145a015c02b0d160ca41418023008b095c1059000805717ac18188a323ba0b9446483490cd60ca407d835d008a1be41c0802b01da0d4c19a824d05360a4416e802881db183c305846f179500ae8ee85eb065219ac45182e501f6011437c83810606008c076802b0cd617ac15685c481db228c8ee82e503e603ec33582550e620c44076829a84ab0ca445191dd05ca17ac18180fb004619ac12a822306ae0d9c8a3425585ca17ac1d1829b0e220d9c3e440fb801222c400e836d0bd60c0c45884a514c6228c8ee82e50cd60ca41be838305a6460c13191751b321b1400283d307a2135c38a8a2701f60f7416485010b8a14bc16d81970ca201ac12a438391620a7a1bec8b1003a233483a436d951e41d21aec5eb11464774172866b0652349c37f87150e2e0a6c1ae800919210d76194811e860719ac19483030a6a0c7437f430b86ba0024185436780561ab437c4363860e06fc4c387a48683008400f8aca867b30ec26c430d84ba42520a6c14d214d0a9630f912312f5048629481610241023608f808d0231078606a9002829b449484a407380e618da093c1271e9a007c013814d068a3d5a0a6c0d31e35049e01380d32192068c2e885dd0cc20a140a681270cfe323c2af8514829b23443c2833c81c307bc1e98c91146206641c180e10ac9034e01383431ea20d9c7ad80271eae0e347a581e1029a0d9c1b180d3054a0d02069c08b004e17bc186836d01a50a967a4830705490d060a686bc854b07841b1837d004e3d54045834100160d9c1c78f57071a002401d82a51eb21ca41208f4f0bda0e44241860d05323c8405590fc8727078c2f7837112050e4639a85ed0906183430580ab12aa19cc38d815d07a206221c7c5d11e990e360d18389846a03ac15c85ae870b17b4186437d804e07ac0c1894715fe24aa11fc23f12550db62e8837b082e161c2d18c6286d7145c0bf423f804e251c1be822903d60a520f0c363004e002401384150bd245d401c83670b96001411f894717de10cc63d844503060dac14681e10d32318c35484d5057a027c337828b149d0dae2f4860f004e00141b5871b1ead08fe01380050bd20db41c2823f0c190e1620a837b0c5a104a1bdc9c7157d0dc60d38cbf03110db6013800503de0dae04f86bc86cf0d8c5e78f5686c73d341a0c341004d0d7e32f8235050a358415f82b9038603ac2d74345857a08d219fc343004e0cfa1a1c00500723d3400a8e908423046c1088f1486830054387433f9e7e0c5600e810c843f17ac0958b8f03c6087c0028275034e07340c485451256046a10fcb8f062a087a121c053004d087e5c781c917f6087a115c377048608aa19bc48d005241d2195d06b00a23cfa13ac21503950396004812a809f013c13a407981ba03945b982ef00f1027e511809f04460ad4195433196be1d4217ec2b505f90cae2e5809f07a2067a173c19b049629da05ac2e70046)))) (q (q (ReplayFast.packedGroup 6 0x18632f80c71d8e3a2474d8ed91daa095c7558141060a04940308503015a043c76d87870a621f641f68ece80c33b6476a80c7005e122c14c8a851db61ca44f44021818e029c01081050072174c83881b920f200b400480c720ca41dc8398ef320ea0c1c32f800b03fe3dec836806108423f940ab8486820b008401682c7020a08c2074c17902d616ac2d191a4805b00b400f80e88237083c10e8222822b19942e781fe81d303a407a4113821a0b5c05341098a4a062a082c00501a900b60828103000a00b2082c2570206025c0108fac820700e47dd403586aa197c13d8b4d14ee00d44a440f781ee00140aa80fd802a3b4a07bc45b009f007401c8136806b1314294848a8033006401a804e81b318e426284f0806b00741a280051d8a005401a404f8032013c0224035807208048354019803203641858201006a00141af854e806b036410080352001036606c80f7000a1fc207bc01d036600e422d90a881d3001401c813c81b300e406c902c81cf082c83440d9812e10d201ac5cb004e08843e388d517fa006422d80c106c20ae40a38d950492093c006807f00f610dc1338113081d006601a801908b603a200cc0350032027600e801f1f5900d600c801d007241ac01a80190072116c3ce8fcd00223b3201ac0190072001404e4019807200d4013801905623cfa01acfdb006a03642e58bfd012e00cc14e8541018e00e480e903d2016042482440d9807203644498fac81b300e419640c98c7205a201ac0c901b2080401a40d9886a03262e58bfd11aa088431e40c7807a00e404340b7857209ba059c1f70db5018e15a82c30445015e2d285b3059500f605b8057018e02cc5c7803d01b217bc0f1812700c6072c0e68301034e0dc462b8189032e0a24064821f005616d47e240c98166078c2f78057171e0aca05bc05701662e3c2ee80c90446084c18c850b0306071a01ec0b3000a015c073803d022a069c05b821502e6066415a8015027902de0598057022a02cc0028057002a003c0088f4d02fa148a01ec0e701de039c0088fc100ae085401e80b3171e031c05b800500121db40cd909b1fee43348658efd218e0c24030403d807a42d2077c00f1ea5039e05980e5800a3b4a05bcf89001602ce02b8023025600e42f782e92081015e02b9000814741a47f2811b20ed00f607e80a320e203f4051900101fa028c004800b0166039407380b70079039e2fd81e3039a072c1df817081cb03f4051906e816703f4051840320dd028e2fd812b01460e1406c802b01ed028e05180b301ce09b411340a38bf604ac072812d217e03bc1a1858f089e028a077c5fb0256018c07780f6814717ec0958005171e028a07ec133020611e40118b8f0bf60394082838501ce05b40e480fd04ea060c0ef850b044505b623c8023020a0e140c7816d171e17ec072812d034e3d4c2c78275042a06640c385c103f206bc864418f88f2008c08283850bf60eb4864416d88f2008c00281030215041623c80230bf604b419281050b1e46c40b6826501ee3d5a082c479004617ec63b80e50b82167c07b80d9219211e401185c10b3e03dc06c8f53064a0a242fd82151676094408240a384ea08540c181df0a16066411182b5040a1ffc21880a2820711e401185fb104e063c08180f701a63d4a0c7c4790046063c2fd882701ee3c820c7c00900160ebc2fd84830ba207241d0817d06e229fc0e0856482fb17440b6c3a1056a075a09bc2cd20d504ce0998057836e001402b823120d504ce23c81b7021a086c02b81e0824f17bc14b410797d60b42077c039026d039e2f9810681bf002c0ed40d98bde05b2059c5f5064d006600c8238813f027c0274089867e049a02ec00b0182008a02bd06500ae17ec02e85030d221bb202ec41500ba0224838405d80ba21d4376405da0023bcc02e8fe50072173483b841520e6002c7bd907501660bec056907901de41c202ed00100ba02ce5a081e320e10176059841520d240042e685c10b3e41e483b907305f641d46ab883b0f6e41c412e81e303da09c4692822b0311015e832803920de41b402b85bf0b921734839907700ba3f9405980931d8a4004004800f00223cfc7d6815b0016039c0e781a90aca085c0e0818900cb0cc403c4057a0da419401c906f076e08a47d6823b00ca41a40498ec520020364281850f070e3f940d8805681b33b1401c906f001e3cfc00580df0f7602e420d8fe515161f6483a817d01b1037e1db803920de3b14007832b20e63cfc83b805d1fca056c071841b026612ac06f83cd09fa05ea032c03900ca41b4837850f070e23247f24065a0da09dc01c906f031e41dc1db82a500ca003c108406590723cfc195806520e641e402e8d571fca41c417d81e684774194003800900a108a6832827700220846762800500a10826011900283931d7c1898594838b00ac7f241b5807242520d9c03920d50426289810882ab00e48544051821a0144119411b8cb606ca08acb8f0bf20c7a07cc5d1087a178c07c409d82360842037c34b0771017602e900120e21a1c037405da0e2017404e8fac80bb143c1f2847900ba41e467c82fb0716400204ec09d1e7e400483a81550715027628783e508f22f443ec836900ba41e412c863305f607f40e4900080bb017483a406fa0d20f9423c810300de0bec184907905fe41d2037d07720d2) (ReplayFast.packedGroup 6 0x1e0138021040241d40038089001640da016c39907420ccc6844007804219b401780c7057a17840038ca10302215c177833301e20402003c0210cda00bc06382bd194215b40c04001807e000400b8009000e02d42424027802e031c01380090225009e02d85ed0042009c10080170cda00bc2e290750b9600b4867803321a2434c7fd828f067d00fe0108039840241d2016c24301a9009e0638021004e41940168039020a01740028232805b031c0108027005a419201cc027018e00e4832845b211900e601380c700723b0c00a80168073005c06a802106c2031c1c4908c802f005c013c2010041001e0008007004e00841b0866d005e031c044843b05c60abc15c851903e60544010802f1b0202841394027804e0084336802f018e0af401c843a802f005c004803e807300841b0866d005e031c01c85e1057a03640b1827b03260a040c0833d193a0cca01fc1b30072005c0268007046d005e01081b3002e0f94035803f008601ec02e806480f7005c1f2806b00423264139802f018e0ae419983510cda17841b081af0111010e010866d0bc20d840058389011100fe0108039007e0a0413e9044807f06cc00b83e500420d8401c803f0712017400c814a807f01ac0108361005e031c021803f1b66020c0138d7303ea01ec107839b049a050c0648d7d010203341334083818e36cc010866d0bba0f4c05b83771a6900fe017802100860d84035801707ca020c005803f15f60226010802f026100fe010800b0cda16fc307877d007e0a8a041c0890b96020a044c027005e0084021866d15f6063465f807b0572046c09a82230192184412780810efa0dba041c02f0042010c33685bf15662b5c30786510efa104203dc027033a32fc08d406b802e0f94010866d005e031c0308057004e01ac1d483a105b20abc1b981f511aa2ba464c8043156501ae010866d002e0f9402b804f1ac20a04032c0392089013e010866d00ae009c032806106c200e4111811b009e09cc044808300f6099c125809b0a521d4401388d5033a16fc035844a811318e449c82a6809f008402b8027011219b4032836104c202f4090851d012a23540ce85bf009e01fc12582531aee1832027c021005e00e4566844b009e119439d8ada812b00bc0108057004e02241b08261024230cc336806500c2031c01c81951b6604d4127807f012a2f342254095804200bc01c804f08ca2b6c3d98610811319b4032836103020d1c4dc824f0ea201fc49c826680cb01842f082bd0986056c10b8ca101fd015e010866d00c200bc2ee82f506be0f4c1e8822300ae06240a18afb0086091c9174061863602da02bc02f00420d7c33682f5001617741b083d307a2062402182e300ae147407684110b7e18440c685bb0339005e010802f0072005c02d903d06be00e486a405b8252008200bc017007200841b0903d07124352026c021005b19b41504017804219b401c802d021a059c2ee800b022a001400b82bd01b22d5425f833c802f00840448017020500b62f680210072014c47d8109005a040c0198237014a00445b840338bda008447d8109005a16cc28c852500a60d840178389000a152420383ef06b61822016c5ed0042029c47d4021805a008401c8033008f00748354033804203d2016c0210072011c01982c7005a4072023c0c7007200848418047004206d2023c021005e00e48588039004201347f880390042016c8528039004200b4017804d018e133428980470b7e17040308065029223b408883ff0f0e1e243d28839037a2b0c36d40658a26002c002802d058e00e403c80dd03a2061c17b81bd0f4a0da436d87030cfe42b2030c513000a0a740cb86c10fee042c20d81490106034a023c51300120014023829d16021fdc08581fd0292139c06940478016067c0d0818303fa01e41d38149008d01360028039009a015608580d2809b002c0168009005e031c0ad805f00aa0bf415a82c3031215a42a9851d009a04e202ac15b0016066403c821d03de015202fc00b0306019202dc00500b60474069405b801217b40168021005e002c02d80530072031c266802d058e42c485590af1dee3e0c7f880ad0a0607ec8564021812a008404b801b01a6002c01680610bda017c00281ac80c300140d6802d058e001400480cb08b6005476a842100c1017e13d80988043025450b801d00be00740108218814f09ec05d4095812a029c84e845b213d029e01c808720d1026608481fa812b031c30980a7002a0014764404f8b4a1aaa01fc00901d900be01f85eb005619a40638099009e031407b812b093a00a43888389001200bc240853101da04b407480950df20de45d2412d807200b47dc801f212904ae07b8039024f06b48564105818e423207bc005007d013e027803e813300fc00e85eb0cd217142e5805f81ee41d201fc03907e617ac63b80332306009c08285cb024e0e8c02f812b1b4e17fc01f8287206d017e201866900be092c04c8cd50efa35da095c02b0066460c0138127041e050c3ff4127899200ca082c627006502ee81b8525021202ec25f805b0806031c14f909f0cda2d546a88162817702ec029829f206d02ee17c80c7014e002c0048005002a04140168ed51dae09ec030841b08423b3c2f6818b0a4a0ff2030c65f018e3b1c76c8ed5005a018402d86a101763b3c76d8503090d)) (q (ReplayFast.packedGroup 6 0x2a201dc003000a1fc4013803b0082021403a4041800200fe76880111f7d00ee00281e4806f0024002800b00620f442b2818903d60f4c01b8cb300760adc01f8947007900fe0b0819700e629fc03e803c807724ac01e4037806a00fc04f806300b100c61cb856502be057400b400780120f9401d803707ca002401d85dd00160f4c0c483d1061e0bd401885c3000e0234513813f0c1e35ec305400780020f94004803b0bba0f4c0c4800507a20c3c1348b5f05ea170c01881a50056001c3a881610082182c0a2871d0a72047a020c33b00fe11a42a3803d8fe2009a01dc0070bba002c0158187030a09f401d8223144600f415e8261007e1d0c10785bf0ba22b5c1298acd00fd00fe2b280e1011900f66ce81990b7e091c56b403b857235bc030402d821600b40078eda805b0004001800f1da20214764401d810a000a006c013007a0024002801d001a0bec01680e703b241d2016c003060e0c140e29078801b000400e800b1ef600348368ef320de00ec073802d00560cdc7f2850f024500b60008003003a002c7bd8ec520da3bcc8379079070e00b43d38839037e1b6c0fe8703007e1f9c8c5875b001e004404783ed1e7e3eb455e8fe4807f00748e082ed20e900b6000907920de3dec762906d1de61e24891800f0022023c5fa8f3f1f5a3f94255802c8077000c000801d00163b14006906d04ae00fc0de82df0f4e1e9400a8011001e448c83a80271f5a3cfc01d822f20f100ee000836920de00ec05180b920ed00fe00e8ec50022000c000801d001a3b148378015004e41b47d6803f04be1ec400788351e7e1ac47f2802b0172030c83c838720ee355c839403f8006000400e8fad03a2002c7bd8ec5001a41b47798dbb20de0a7403c8149001e3cfc0ad8fe50a1e04940a7919100da462c3c483370f6220e483c825d0f2202ca006c01d026e0014000801d0bda41bc01f9069001a3b140078f3f087a3214348845905e21014281868105b641dc54e8fad20ea130408383c90ade13d4014403f803a41d400085ed003a037c00282851d8a35c40078f3f004610f4642869108b210143408ba7022e14f2006c00305f60c1c182800d20f100f6009801d20e1008e00a80268027000400980232001004e001820b021a004c817804120760c1c81985ed010e10541788691206a40e428184d28027004c1f282011d66024c0434035836e000e01a803d003a000c0288086800700d401e801d000500ee5fa850d22b500d60009087006a009c03480be805f00bc07c4035a01200748328005006a421476385d1211200e624a800f01a500d680480090002402400e9065006a3d242a3908b0ba21d0c59480051d8e4224846869b071a42442868225002220e47da803b0016423c09d82410dae0bec1ed87032282038c0558610806b4024002800f1d8d00ce53187430bba460c1114031857a09f4134402f887a06aa016c00102f610bc154400d801a3f92013d02d004e002477b4027803a41ac0139095005e42b2013c02d214a00e40238257000a42548548035004e00ac85680af1fe1009e8569095215200d4013803f0f1e42c4286803123822b7c37087e7083642ac8788835055a1bca018d0b1004e42543c78ecd006a1234021825b06c60a742e0865b006600445fe81a1215e3eec01890aa808742c401390950f1e3b3401a81fd00862f548d1804b006600443da8fbb0f12187c08783ed157a3fc2021c29d03fa42c401390950f1e3b34004800b1f0600440198fbb033203cc5fe812f1fe242ac05690ae807f425401a80271c36387c3c790b10a1a019c4e087d90fba074c0ea90f9223e0da43ac91a3007e11f436d82d5102500fe01390950f1e0c3201ac027210500b60139083005a42b40238035212900e600090a6806f0ae418d8268806b0a146b88661046a00240d1838d01d6346c0d7834d0162070c2fb8574805f0e34854402d805a00740178ecd0067003c7a6402f805e3b34008906b0016002485490ad000217b41d6805304ae3e0c7dd90ab215e00cc06b89e3005600a404882711fe212342818305029900ce0008ef7214e095c01390b10f1e00c41168ff103360e6c0008a77169a056c173833b0ad202ac3064031800242c4853802703fa08740bb8a711fe2140c0ad8568805f0004104402d859e0004175906a804f0b3c01e40218a06056c4aa83fa8037006c1f98005003a3b1200dc0010046001400080231d923b5c1c68ed28033000484e8ff9216e05648604017858a0044291400d80560592003c001004608d41428661071a22c415f8d6103850006003800102a9001e0038005000203f2003d0330003008400b8001001a001c1b0845b07120352006c00101820082003c021008a006c01080070002005c3368005046a0a140048d1b04e6009c06c800d06ea031c000802100322cb4336802f006a1d4419980db00de2ee42744027800a0d0400b401b8042000400b866d003608d43b7837507a6064c04e401b800200840038019040200c2006c01b067d001e003833f0036005a003c5ed004223ec00385b30211001e0038037001a031c01780210cda016c01685ed00020a141358ad104190036000802104f60774274849b1239001e010800900890006010800106c200e2000c001000a40da000c001004e0084100800720ea00843368057001a09fc02782af04f1) (q (ReplayFast.packedGroup 5 0x16002909a8023005c00380111f81005e009800701c9001600c8005002e00f401a800f07ca17442a380330bfa01248644019868a4322007d0b50012000400280fd004e0064769800f005e3d4a00cc0d11f81005608d815b02de0d641a68118800f004c0068007002a0064011401580260014009800d000e006400d80030026001c76780091d1217b40068019004e005408580d300a6002c76a8e9b003a3b6c1838ed7075a3b64116801f154e3aac0108ea4803b000c0008053018a00ac06b8eab060a3b5c4f180290582024200cc003002a174400280191d9e17b420a84951daa034c0058e9b003a3aac01584831db6106c0168ec9060e28140f4402d871a3b5a00ec003082a3b5410185d1005a3b240d189cb003900b600184151daa01c476d89231dad007676c81771db500662e88019071a00e485c4019806a00142e880190016002400e802b0022003c7de80d3027628dc0ad804500be154c0c4401d8006005400c80091df2002c7c290971fe60c14007801101a63ef42a3853b216e42ec11681f12179005600090b3000a3b4400a80198ba200e200ac001000a05d2003c013001a000400383e5000a002c00480150bd60064117801d213e19ac0d69175004d00760018ffb02b2049a00cc0010016005400483e5045e430a00ac001000e00541c690c321a63fec0018009000a00643d383a703fa00740d281851b4e068415e82b901f6009c475801705c21ffa00ec1a307ca251c0ce8143004e0ab400f81ba803308f41128026802b00d40008005000e002c004803107ca2d741f0803700820a640a9802d003a052400c802707ba2f7c00a8ea500be177c5714019800200d4001829907c20f940a98b5d0a8e0894042808b00321e9c41c8fed18060e9c30b86dc806f000400190991fea3e1c7688efb011e462c3c380150f621e941038026803b00d4000800307c20f945ae801d21323fd47c38ed11df61fdc0928015053a01b448a8026803b00d401883e1003a3b2477a8fed1f02023c00a878b07ae009a00ec001006a00c414c83e107ca054c5ae801d004e0f745ef80151d560eec3d440318002000c86290a11ffa3b6c0ac8022805b001402340078012001401680070d3a0dd41bc837703321d4402a4007806a00ac003802d000a00242a9803b065d00b600580070056001400483e5006200dc01680d3008a0004002804b008600fa022c15b0089012e0c280051db6008c2e88947197e046c14590d2806f001c0158005001200dc01dc1ef031200ec023c02d01a5011601a80010ad20464217855b019e05e201dc0050076056c02f404380823ee400e80768083000c00f8027010a) (ReplayFast.packedGroup 1 0x130016000400390bf00260034003801101ca008c07280ef0006001400781591fee00242e880e5004a1d0c0ad819b0cf205fc0c880152191)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37258 : (runProg 6 (evenMask 217) (s37258,get4 s37258 0) p37258).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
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
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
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
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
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
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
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
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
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
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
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
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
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
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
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
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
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
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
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
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  intro h3 h9 h50 h52 h66 h98 h116
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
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
  have u54 := (R u52 (R u50 (R u49 Z2523 49) 50) 52)
  have u58 := (R u52 (R u50 (R u49 Z2524 49) 50) 52)
  have u34 := (R u52 (R u50 (R u49 Z2525 49) 50) 52)
  have u18 := (R u52 (R u50 (R u49 Z2526 49) 50) 52)
  have good : Claims4 f s37258 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3758,(R (R (R Z7491 u18 18) u34 34) u98 98),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1161,Z5170,Z1161,Z1161⟩,⟨(R (R Z1945 u34 34) u54 54),Z5742,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨Z2774,Z6492,Z2774,Z2774⟩⟩,⟨⟨(R Z350 u69 69),Z4769,Z7634,(R Z350 u69 69)⟩,⟨Z1340,Z5275,Z1340,Z1340⟩,⟨Z2110,Z5861,Z2110,Z2110⟩,⟨(R Z2996 u114 114),(R Z6704 u58 58),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z617,Z4915,Z617,Z617⟩,⟨Z1476,Z5392,Z1476,Z1476⟩,⟨Z2292,Z6128,Z2292,Z2292⟩,⟨Z3157,(R Z7039 u18 18),Z3157,Z3157⟩⟩,⟨⟨Z920,Z5059,Z920,Z920⟩,⟨(R u96 Z1605 96),Z5572,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2429 112),(R Z6330 u54 54),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3437,(R (R Z7238 u34 34) u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3852,(R Z7515 u18 18),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1193,Z5192,Z1193,Z1193⟩,⟨Z1989,Z5767,Z1989,Z1989⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z6536 u34 34) u98 98),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z404,Z4805,(R (R Z7696 u34 34) u98 98),Z404⟩,⟨Z1374,Z5301,Z1374,Z1374⟩,⟨(R Z2184 u98 98),Z5956,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3033,(R Z6765 u18 18),Z3033,Z3033⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4941,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1507,Z5412,Z1507,Z1507⟩,⟨Z2330,Z6166,Z2330,Z2330⟩,⟨Z3207,(R (R Z7072 u34 34) u98 98),Z3207,Z3207⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5081,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u96 Z1648 96),Z5649,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2472 112),(R Z6368 u18 18),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3519,(R Z7313 u18 18),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3875,(R (R Z7534 u18 18) u54 54),(R Z192 u67 67)⟩,⟨(R u96 Z1229 96),Z5227,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2018,Z5788,Z2018,Z2018⟩,⟨Z2836,Z6576,Z2836,Z2836⟩⟩,⟨⟨(R Z508 u73 73),Z4861,(R (R Z7750 u34 34) u98 98),(R Z508 u73 73)⟩,⟨Z1402,Z5336,Z1402,Z1402⟩,⟨Z2224,Z6002,Z2224,Z2224⟩,⟨Z3081,(R Z6805 u18 18),Z3081,Z3081⟩⟩,⟨⟨Z719,Z4995,Z719,Z719⟩,⟨(R u32 Z1531 32),Z5520,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2346,Z6242,Z2346,Z2346⟩,⟨Z3261,Z7098,Z3261,Z3261⟩⟩,⟨⟨Z1070,Z5111,Z1070,Z1070⟩,⟨Z1797,Z5687,Z1797,Z1797⟩,⟨(R u113 Z2512 113),Z6414,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3577,(R (R (R Z7357 u34 34) u54 54) u98 98),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4739,(R (R Z7565 u18 18) u58 58),(R Z297 u69 69)⟩,⟨Z1281,Z5257,Z1281,Z1281⟩,⟨(R u48 Z2048 48),Z5834,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2928 113),Z6622,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z561 u73 73),Z4885,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1430 32),Z5367,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),(R (R Z6064 u34 34) u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3133,Z6862,Z3133,Z3133⟩⟩,⟨⟨Z765,Z5032,Z765,Z765⟩,⟨(R u32 Z1573 32),Z5543,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2387 112),(R Z6284 u58 58),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3331,(R Z7174 u18 18),Z3331,Z3331⟩⟩,⟨⟨Z1127,Z5143,Z1127,Z1127⟩,⟨(R Z1869 u116 116),Z5713,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u52 Z2645 52),Z6452,(R u52 Z2645 52),(R u52 Z2645 52)⟩,⟨Z3680,(R Z7409 u18 18),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3762,(R (R (R Z7502 u18 18) u34 34) u98 98),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1175,Z5177,Z1175,Z1175⟩,⟨Z1960,Z5746,Z1960,Z1960⟩,⟨(R Z2781 u114 114),Z6500,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z360,Z4777,(R (R (R Z7647 u34 34) u54 54) u98 98),Z360⟩,⟨Z1348,Z5286,Z1348,Z1348⟩,⟨(R (R Z2134 u73 73) u97 97),Z5865,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3005,(R (R Z6721 u34 34) u98 98),Z3005,Z3005⟩⟩,⟨⟨Z628,Z4923,Z628,Z628⟩,⟨Z1485,Z5396,Z1485,Z1485⟩,⟨Z2310,Z6136,Z2310,Z2310⟩,⟨(R (R Z3180 u54 54) u58 58),Z7053,(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5063,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1628 32),Z5576,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2433 112),(R Z6340 u58 58),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3447,(R (R (R Z7252 u34 34) u54 54) u98 98),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z158,Z3859,(R Z7520 u18 18),Z158⟩,⟨Z1198,Z5198,Z1198,Z1198⟩,⟨Z1999,Z5774,Z1999,Z1999⟩,⟨Z2821,(R (R Z6544 u34 34) u98 98),Z2821,Z2821⟩⟩,⟨⟨Z472,Z4818,(R (R (R Z7736 u34 34) u54 54) u98 98),Z472⟩,⟨Z1381,Z5305,Z1381,Z1381⟩,⟨(R Z2188 u98 98),Z5968,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3041,(R Z6779 u18 18),Z3041,Z3041⟩⟩,⟨⟨Z678,Z4951,Z678,Z678⟩,⟨Z1511,Z5416,Z1511,Z1511⟩,⟨Z2334,(R Z6180 u18 18),Z2334,Z2334⟩,⟨Z3222,(R Z7082 u18 18),Z3222,Z3222⟩⟩,⟨⟨Z1018,Z5087,Z1018,Z1018⟩,⟨(R u96 Z1652 96),Z5660,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2476 112),(R (R Z6384 u18 18) u54 54),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3525,(R Z7318 u18 18),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z263,Z3879,(R Z7538 u18 18),Z263⟩,⟨(R u96 Z1238 96),Z5231,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2022,Z5819,Z2022,Z2022⟩,⟨Z2840,Z6588,Z2840,Z2840⟩⟩,⟨⟨Z519,Z4865,(R (R (R (R Z7760 u34 34) u54 54) u58 58) u98 98),Z519⟩,⟨Z1407,Z5342,Z1407,Z1407⟩,⟨Z2230,Z6024,Z2230,Z2230⟩,⟨(R Z3103 u116 116),(R (R Z6829 u34 34) u98 98),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z724,Z5002,Z724,Z724⟩,⟨(R u32 Z1535 32),Z5526,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2352 48),Z6250,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7108 u34 34) u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z1090 u81 81),Z5122,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5694,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2613 113),Z6422,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3615,(R (R Z7361 u34 34) u98 98),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z308,Z4744,(R (R Z7578 u34 34) u98 98),Z308⟩,⟨(R (R Z1301 u73 73) u81 81),Z5261,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2064 112),Z5841,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2936 113),Z6640,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z573,Z4899,Z573,Z573⟩,⟨(R u96 Z1445 96),Z5371,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2260 48),(R Z6092 u58 58),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3143,Z6897,Z3143,Z3143⟩⟩,⟨⟨Z773,Z5038,Z773,Z773⟩,⟨(R u32 Z1577 32),Z5548,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2401,Z6292,Z2401,Z2401⟩,⟨Z3339,Z7180,Z3339,Z3339⟩⟩,⟨⟨Z1131,Z5147,Z1131,Z1131⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5720,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2708 113),Z6460,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3703,(R (R Z7424 u34 34) u98 98),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3822,(R (R Z7507 u18 18) u54 54),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1181,Z5182,Z1181,Z1181⟩,⟨(R Z1972 u98 98),Z5750,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2786 u114 114),Z6518,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z377,Z4785,(R (R Z7651 u34 34) u98 98),Z377⟩,⟨Z1354,Z5290,Z1354,Z1354⟩,⟨Z2143,Z5870,Z2143,Z2143⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6738 u34 34) u98 98),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4930,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1499,Z5404,Z1499,Z1499⟩,⟨Z2314,Z6144,Z2314,Z2314⟩,⟨Z3189,Z7057,Z3189,Z3189⟩⟩,⟨⟨Z967,Z5067,Z967,Z967⟩,⟨(R u32 Z1638 32),Z5581,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2437 112),(R Z6352 u18 18),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3454,Z7295,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u66 Z178 66),Z3864,(R (R (R Z7524 u18 18) u34 34) u98 98),(R u66 Z178 66)⟩,⟨(R u32 Z1203 32),Z5205,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2007,Z5778,Z2007,Z2007⟩,⟨Z2828,(R (R (R Z6558 u34 34) u58 58) u98 98),Z2828,Z2828⟩⟩,⟨⟨Z497,Z4822,(R (R Z7740 u34 34) u98 98),Z497⟩,⟨Z1389,Z5312,Z1389,Z1389⟩,⟨Z2204,Z5982,Z2204,Z2204⟩,⟨Z3045,(R Z6795 u18 18),Z3045,Z3045⟩⟩,⟨⟨Z694,Z4971,Z694,Z694⟩,⟨Z1515,Z5462,Z1515,Z1515⟩,⟨Z2338,(R (R Z6194 u34 34) u98 98),Z2338,Z2338⟩,⟨Z3248,(R Z7086 u18 18),Z3248,Z3248⟩⟩,⟨⟨(R Z1037 u116 116),Z5100,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u96 Z1656 96),Z5670,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2480 112),(R Z6398 u18 18),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3557,Z7325,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3883,(R (R Z7543 u18 18) u58 58),(R u66 Z285 66)⟩,⟨(R u96 Z1245 96),Z5242,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2027,Z5826,Z2027,Z2027⟩,⟨Z2882,Z6598,Z2882,Z2882⟩⟩,⟨⟨(R u3 Z530 3),Z4875,(R (R (R Z7766 u34 34) u58 58) u98 98),(R u3 Z530 3)⟩,⟨Z1411,Z5357,Z1411,Z1411⟩,⟨Z2236,Z6044,Z2236,Z2236⟩,⟨Z3109,(R (R Z6841 u34 34) u98 98),Z3109,Z3109⟩⟩,⟨⟨Z738,Z5014,Z738,Z738⟩,⟨(R u96 Z1549 96),Z5531,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2362 48),Z6260,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7130 u34 34) u98 98),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1095,Z5133,Z1095,Z1095⟩,⟨Z1818,Z5699,Z1818,Z1818⟩,⟨(R u113 Z2617 113),Z6434,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3619,Z7381,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z320,Z4752,(R (R (R Z7592 u34 34) u54 54) u98 98),Z320⟩,⟨Z1307,Z5265,Z1307,Z1307⟩,⟨(R u112 Z2071 112),Z5852,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2978,(R Z6676 u54 54),Z2978,Z2978⟩⟩,⟨⟨Z593,Z4906,Z593,Z593⟩,⟨(R u96 Z1452 96),Z5377,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2274 112),Z6112,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3147,(R Z6957 u18 18),Z3147,Z3147⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5045,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1581 32),Z5561,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2405 48),Z6304,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3392,(R Z7202 u18 18),Z3392,Z3392⟩⟩,⟨⟨Z1140,Z5152,Z1140,Z1140⟩,⟨Z1900,Z5729,Z1900,Z1900⟩,⟨(R u113 Z2718 113),Z6468,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3708,(R (R Z7444 u34 34) u98 98),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3829,(R Z7511 u18 18),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1188,Z5186,Z1188,Z1188⟩,⟨(R Z1976 u98 98),Z5761,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2797,Z6532,Z2797,Z2797⟩⟩,⟨⟨Z382,Z4793,(R (R Z7690 u34 34) u98 98),Z382⟩,⟨Z1358,Z5294,Z1358,Z1358⟩,⟨Z2166,Z5887,Z2166,Z2166⟩,⟨Z3029,(R Z6750 u18 18),Z3029,Z3029⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4935,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1503,Z5408,Z1503,Z1503⟩,⟨Z2326,(R Z6158 u58 58),Z2326,Z2326⟩,⟨Z3201,Z7061,Z3201,Z3201⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5071,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1644 96),Z5586,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2465 48),(R (R (R Z6362 u18 18) u34 34) u98 98),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3463,(R Z7309 u18 18),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3871,(R (R (R Z7529 u18 18) u34 34) u98 98),(R u66 Z182 66)⟩,⟨(R u32 Z1215 32),Z5217,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2014,Z5784,Z2014,Z2014⟩,⟨Z2832,(R (R Z6568 u34 34) u98 98),Z2832,Z2832⟩⟩,⟨⟨(R u66 Z502 66),Z4853,(R (R (R Z7745 u34 34) u58 58) u98 98),(R u66 Z502 66)⟩,⟨Z1397,Z5332,Z1397,Z1397⟩,⟨Z2214,Z5994,Z2214,Z2214⟩,⟨Z3049,(R Z6799 u18 18),Z3049,Z3049⟩⟩,⟨⟨Z703,Z4978,Z703,Z703⟩,⟨(R u32 Z1520 32),Z5497,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2342,(R Z6224 u58 58),Z2342,Z2342⟩,⟨Z3252,(R (R Z7092 u18 18) u58 58),Z3252,Z3252⟩⟩,⟨⟨Z1044,Z5106,Z1044,Z1044⟩,⟨Z1770,Z5683,Z1770,Z1770⟩,⟨(R u112 Z2484 112),Z6408,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3564,(R (R Z7343 u34 34) u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),Z4733,(R (R Z7549 u18 18) u58 58),(R u66 Z290 66)⟩,⟨Z1255,Z5251,Z1255,Z1255⟩,⟨(R u48 Z2035 48),Z5830,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2892 u116 116),(R Z6612 u54 54),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z548,Z4879,Z548,Z548⟩,⟨(R u32 Z1419 32),Z5361,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2240,Z6052,Z2240,Z2240⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z6846 u34 34) u98 98),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z749,Z5019,Z749,Z749⟩,⟨(R u96 Z1559 96),Z5538,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2377 112),(R Z6274 u54 54),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3322,(R (R Z7135 u34 34) u98 98),Z3322,Z3322⟩⟩,⟨⟨(R (R Z1121 u18 18) u54 54),Z5139,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨(R (R Z1865 u98 98) u116 116),Z5704,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u52 (R u50 Z2641 50) 52),Z6444,(R u52 (R u50 Z2641 50) 52),(R u52 (R u50 Z2641 50) 52)⟩,⟨Z3666,(R Z7400 u18 18),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z346,Z4760,(R (R Z7596 u34 34) u98 98),Z346⟩,⟨Z1336,Z5270,Z1336,Z1336⟩,⟨Z2083,Z5856,Z2083,Z2083⟩,⟨Z2988,(R Z6688 u54 54),Z2988,Z2988⟩⟩,⟨⟨Z611,Z4911,Z611,Z611⟩,⟨Z1463,Z5381,Z1463,Z1463⟩,⟨(R u112 Z2281 112),Z6120,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3153,(R (R Z6993 u34 34) u98 98),Z3153,Z3153⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5053,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1601 96),Z5565,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2409 48),Z6314,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3399,(R Z7213 u18 18),Z3399,Z3399⟩⟩,⟨⟨Z1145,Z5160,Z1145,Z1145⟩,⟨(R (R Z1920 u69 69) u97 97),Z5738,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2725 113),Z6480,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3716,(R (R Z7449 u34 34) u98 98),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3759,(R Z7492 u18 18),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1164,Z5172,Z1164,Z1164⟩,⟨(R Z1948 u54 54),Z5743,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2775,(R (R Z6494 u34 34) u98 98),Z2775,Z2775⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4773,(R (R Z7643 u34 34) u98 98),(R (R Z352 u67 67) u69 69)⟩,⟨Z1341,Z5277,Z1341,Z1341⟩,⟨Z2121,Z5862,Z2121,Z2121⟩,⟨(R Z2997 u114 114),(R Z6708 u58 58),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z618,Z4916,Z618,Z618⟩,⟨Z1482,Z5393,Z1482,Z1482⟩,⟨Z2295,(R (R Z6130 u34 34) u98 98),Z2295,Z2295⟩,⟨Z3158,Z7041,Z3158,Z3158⟩⟩,⟨⟨(R u66 Z921 66),Z5060,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨(R u96 Z1606 96),Z5573,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2430 112),(R Z6332 u54 54),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3439,(R (R Z7248 u34 34) u98 98),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u3 Z113 3),Z3854,(R (R Z7517 u18 18) u54 54),(R u3 Z113 3)⟩,⟨Z1195,Z5194,Z1195,Z1195⟩,⟨Z1990,Z5768,Z1990,Z1990⟩,⟨Z2818,(R (R Z6538 u34 34) u98 98),Z2818,Z2818⟩⟩,⟨⟨Z405,Z4812,Z7704,Z405⟩,⟨Z1375,Z5302,Z1375,Z1375⟩,⟨Z2185,Z5958,Z2185,Z2185⟩,⟨Z3034,Z6766,Z3034,Z3034⟩⟩,⟨⟨Z671,Z4942,Z671,Z671⟩,⟨Z1508,Z5413,Z1508,Z1508⟩,⟨Z2331,Z6168,Z2331,Z2331⟩,⟨Z3208,Z7073,Z3208,Z3208⟩⟩,⟨⟨(R u52 Z999 52),Z5082,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u96 Z1649 96),Z5657,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2473 112),(R Z6370 u18 18),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3521,(R (R Z7315 u18 18) u54 54),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z247,Z3876,(R Z7535 u18 18),Z247⟩,⟨(R u96 Z1232 96),Z5228,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2019,Z5813,Z2019,Z2019⟩,⟨Z2837,(R Z6582 u54 54),Z2837,Z2837⟩⟩,⟨⟨Z512,Z4862,(R (R (R Z7751 u34 34) u58 58) u98 98),Z512⟩,⟨Z1403,Z5337,Z1403,Z1403⟩,⟨Z2226,Z6016,Z2226,Z2226⟩,⟨Z3094,Z6806,Z3094,Z3094⟩⟩,⟨⟨Z720,Z4996,Z720,Z720⟩,⟨(R u32 Z1532 32),Z5521,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2347,Z6244,Z2347,Z2347⟩,⟨Z3262,Z7099,Z3262,Z3262⟩⟩,⟨⟨Z1077,Z5113,Z1077,Z1077⟩,⟨Z1799,Z5691,Z1799,Z1799⟩,⟨(R u113 Z2515 113),Z6416,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3579,(R (R Z7358 u34 34) u98 98),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z300,Z4741,(R Z7566 u18 18),Z300⟩,⟨Z1284,Z5258,Z1284,Z1284⟩,⟨(R u48 Z2050 48),Z5836,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2930 113),Z6624,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4887,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1432 32),Z5368,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2253 48),Z6066,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3137,Z6889,Z3137,Z3137⟩⟩,⟨⟨Z767,Z5034,Z767,Z767⟩,⟨(R u32 Z1574 32),Z5544,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2388 112),Z6286,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3333,Z7175,Z3333,Z3333⟩⟩,⟨⟨Z1128,Z5144,Z1128,Z1128⟩,⟨(R (R Z1870 u98 98) u116 116),Z5714,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u52 Z2646 52),(R (R Z6454 u34 34) u98 98),(R u52 Z2646 52),(R u52 Z2646 52)⟩,⟨Z3684,(R Z7410 u18 18),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3763,(R Z7503 u18 18),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1177,Z5178,Z1177,Z1177⟩,⟨Z1966,Z5747,Z1966,Z1966⟩,⟨(R Z2782 u114 114),Z6504,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z365,Z4778,(R (R Z7648 u34 34) u98 98),Z365⟩,⟨Z1351,Z5287,Z1351,Z1351⟩,⟨(R (R Z2135 u73 73) u97 97),Z5866,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3006,Z6732,Z3006,Z3006⟩⟩,⟨⟨Z634,Z4926,Z634,Z634⟩,⟨Z1486,Z5397,Z1486,Z1486⟩,⟨Z2311,Z6138,Z2311,Z2311⟩,⟨(R Z3181 u58 58),(R Z7054 u18 18),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z936,Z5064,Z936,Z936⟩,⟨(R u32 Z1629 32),Z5577,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2434 112),Z6344,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3449,Z7258,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z159,Z3860,(R Z7521 u18 18),Z159⟩,⟨Z1199,Z5201,Z1199,Z1199⟩,⟨Z2002,Z5775,Z2002,Z2002⟩,⟨Z2822,(R (R (R Z6552 u34 34) u54 54) u98 98),Z2822,Z2822⟩⟩,⟨⟨Z475,Z4819,(R (R Z7737 u34 34) u98 98),Z475⟩,⟨Z1383,Z5306,Z1383,Z1383⟩,⟨Z2189,Z5972,Z2189,Z2189⟩,⟨Z3042,(R (R Z6783 u34 34) u98 98),Z3042,Z3042⟩⟩,⟨⟨Z679,Z4957,Z679,Z679⟩,⟨Z1512,Z5417,Z1512,Z1512⟩,⟨Z2335,Z6182,Z2335,Z2335⟩,⟨Z3234,(R Z7083 u18 18),Z3234,Z3234⟩⟩,⟨⟨Z1021,Z5091,Z1021,Z1021⟩,⟨(R u96 Z1653 96),Z5661,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2477 112),(R Z6388 u18 18),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3531,(R Z7319 u18 18),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z267,Z3880,(R Z7539 u18 18),Z267⟩,⟨(R u96 Z1241 96),Z5233,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2024,Z5823,Z2024,Z2024⟩,⟨(R Z2864 u54 54),(R Z6592 u58 58),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R u3 Z520 3),Z4866,(R (R (R Z7761 u34 34) u54 54) u98 98),(R u3 Z520 3)⟩,⟨Z1408,Z5352,Z1408,Z1408⟩,⟨Z2231,Z6030,Z2231,Z2231⟩,⟨(R Z3104 u116 116),Z6837,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z735,Z5007,Z735,Z735⟩,⟨(R u96 Z1546 96),Z5528,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2359 48),Z6252,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7118 u34 34) u98 98),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5127,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5695,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 Z2614 113),Z6424,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3616,Z7363,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z309,Z4745,(R (R Z7588 u34 34) u98 98),Z309⟩,⟨(R (R Z1304 u73 73) u81 81),Z5262,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2065 112),Z5842,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2937 113),(R Z6644 u58 58),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z588,Z4900,Z588,Z588⟩,⟨(R u96 Z1446 96),Z5372,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2261 48),Z6098,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3144,Z6920,Z3144,Z3144⟩⟩,⟨⟨Z774,Z5040,Z774,Z774⟩,⟨(R u32 Z1578 32),Z5550,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2402 48),(R Z6296 u18 18),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3341,Z7181,Z3341,Z3341⟩⟩,⟨⟨Z1134,Z5149,Z1134,Z1134⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5726,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2712 113),Z6462,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3704,Z7425,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3823,(R Z7508 u18 18),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1185,Z5183,Z1185,Z1185⟩,⟨(R Z1973 u98 98),Z5751,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2787,Z6520,Z2787,Z2787⟩⟩,⟨⟨Z378,Z4788,Z7659,Z378⟩,⟨Z1355,Z5291,Z1355,Z1355⟩,⟨(R Z2159 u58 58),Z5871,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6739,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z648,Z4931,Z648,Z648⟩,⟨Z1500,Z5405,Z1500,Z1500⟩,⟨Z2315,(R Z6152 u54 54),Z2315,Z2315⟩,⟨Z3191,(R (R Z7058 u34 34) u98 98),Z3191,Z3191⟩⟩,⟨⟨Z969,Z5068,Z969,Z969⟩,⟨(R u32 Z1640 32),Z5582,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2457 48),(R Z6356 u18 18),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3455,(R (R Z7297 u34 34) u98 98),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3868,(R (R (R (R Z7526 u18 18) u34 34) u54 54) u98 98),(R u66 Z179 66)⟩,⟨(R u32 Z1206 32),Z5206,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2009,Z5779,Z2009,Z2009⟩,⟨Z2829,(R (R (R Z6560 u34 34) u58 58) u98 98),Z2829,Z2829⟩⟩,⟨⟨(R u66 Z499 66),Z4825,(R (R Z7741 u34 34) u98 98),(R u66 Z499 66)⟩,⟨Z1390,Z5328,Z1390,Z1390⟩,⟨Z2205,Z5988,Z2205,Z2205⟩,⟨Z3046,(R (R (R Z6796 u18 18) u34 34) u98 98),Z3046,Z3046⟩⟩,⟨⟨Z695,Z4972,Z695,Z695⟩,⟨Z1516,Z5463,Z1516,Z1516⟩,⟨Z2339,Z6198,Z2339,Z2339⟩,⟨Z3249,(R Z7087 u18 18),Z3249,Z3249⟩⟩,⟨⟨(R Z1040 u116 116),Z5101,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u96 Z1657 96),Z5671,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2481 112),(R Z6400 u18 18),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3559,Z7330,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3884,(R Z7544 u18 18),(R u66 Z286 66)⟩,⟨(R u96 Z1247 96),Z5247,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2028,Z5827,Z2028,Z2028⟩,⟨(R Z2887 u116 116),Z6600,(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨Z531,Z4876,(R (R (R Z7767 u34 34) u58 58) u98 98),Z531⟩,⟨Z1412,Z5358,Z1412,Z1412⟩,⟨Z2237,(R Z6046 u18 18),Z2237,Z2237⟩,⟨Z3115,(R (R (R Z6843 u34 34) u54 54) u98 98),Z3115,Z3115⟩⟩,⟨⟨Z739,Z5015,Z739,Z739⟩,⟨(R u96 Z1556 96),Z5534,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2364 48),Z6262,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7132 u34 34) u54 54) u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1098,Z5136,Z1098,Z1098⟩,⟨(R u52 Z1828 52),Z5700,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2626 u116 116),Z6436,(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3620,(R Z7395 u58 58),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z334,Z4754,(R (R Z7593 u34 34) u98 98),Z334⟩,⟨(R Z1328 u18 18),Z5266,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R u112 Z2073 112),Z5853,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2979,(R (R Z6680 u54 54) u58 58),Z2979,Z2979⟩⟩,⟨⟨Z599,Z4907,Z599,Z599⟩,⟨(R u96 Z1456 96),Z5378,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2275 112),(R Z6114 u18 18),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3150,(R (R Z6961 u34 34) u98 98),Z3150,Z3150⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5046,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1582 32),Z5562,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2406 48),Z6308,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3394,(R (R (R Z7205 u18 18) u34 34) u98 98),Z3394,Z3394⟩⟩,⟨⟨Z1141,Z5153,Z1141,Z1141⟩,⟨Z1905,Z5730,Z1905,Z1905⟩,⟨(R u113 Z2719 113),(R Z6474 u54 54),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3710,(R (R Z7445 u34 34) u98 98),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3830,(R (R (R Z7512 u18 18) u34 34) u98 98),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1190,Z5188,Z1190,Z1190⟩,⟨Z1977,Z5764,Z1977,Z1977⟩,⟨Z2807,(R (R Z6533 u34 34) u98 98),Z2807,Z2807⟩⟩,⟨⟨Z385,Z4796,(R (R (R Z7692 u34 34) u54 54) u98 98),Z385⟩,⟨Z1359,Z5296,Z1359,Z1359⟩,⟨Z2168,Z5946,Z2168,Z2168⟩,⟨Z3030,(R (R Z6754 u34 34) u98 98),Z3030,Z3030⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4936,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1504,Z5409,Z1504,Z1504⟩,⟨Z2327,(R Z6160 u58 58),Z2327,Z2327⟩,⟨Z3202,(R Z7063 u54 54),Z3202,Z3202⟩⟩,⟨⟨(R Z984 u81 81),Z5072,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u96 Z1645 96),Z5603,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2466 48),(R (R (R Z6363 u18 18) u34 34) u98 98),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3465,(R (R (R Z7310 u18 18) u34 34) u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3872,(R (R (R Z7530 u18 18) u34 34) u98 98),(R u66 Z183 66)⟩,⟨(R u32 Z1218 32),Z5221,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2015,Z5785,Z2015,Z2015⟩,⟨Z2833,Z6570,Z2833,Z2833⟩⟩,⟨⟨(R u66 Z503 66),Z4854,(R (R Z7746 u34 34) u98 98),(R u66 Z503 66)⟩,⟨Z1398,Z5333,Z1398,Z1398⟩,⟨Z2217,Z5996,Z2217,Z2217⟩,⟨Z3050,(R (R Z6801 u18 18) u54 54),Z3050,Z3050⟩⟩,⟨⟨Z704,Z4981,Z704,Z704⟩,⟨(R u32 Z1521 32),Z5502,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2343,Z6230,Z2343,Z2343⟩,⟨Z3258,(R Z7093 u18 18),Z3258,Z3258⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5107,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u3 Z1774 3),Z5684,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2485 112),(R (R Z6409 u34 34) u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3566,(R (R Z7353 u34 34) u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),Z4734,(R Z7550 u18 18),(R u66 Z291 66)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5252,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2038 48),Z5831,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2921 113),Z6614,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z557,Z4880,Z557,Z557⟩,⟨(R u32 Z1420 32),Z5362,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2241,Z6054,Z2241,Z2241⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z6847 u34 34) u98 98),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z761,Z5020,Z761,Z761⟩,⟨(R u96 Z1560 96),Z5539,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2378 112),(R Z6276 u54 54),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3324,(R (R Z7136 u34 34) u98 98),Z3324,Z3324⟩⟩,⟨⟨Z1122,Z5140,Z1122,Z1122⟩,⟨(R Z1866 u98 98),Z5706,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u52 (R u50 Z2642 50) 52),Z6446,(R u52 (R u50 Z2642 50) 52),(R u52 (R u50 Z2642 50) 52)⟩,⟨Z3668,(R (R (R Z7401 u18 18) u34 34) u98 98),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4761,Z7598,(R (R Z347 u67 67) u69 69)⟩,⟨Z1337,Z5271,Z1337,Z1337⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5857,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2991,(R Z6692 u58 58),Z2991,Z2991⟩⟩,⟨⟨Z612,Z4912,Z612,Z612⟩,⟨Z1466,Z5389,Z1466,Z1466⟩,⟨(R u112 Z2285 112),Z6122,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3154,(R (R Z6994 u34 34) u98 98),Z3154,Z3154⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5055,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1602 96),Z5566,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2410 48),Z6316,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3432,(R (R Z7217 u34 34) u98 98),Z3432,Z3432⟩⟩,⟨⟨Z1147,Z5164,Z1147,Z1147⟩,⟨(R (R Z1922 u69 69) u97 97),Z5739,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2726 113),(R Z6484 u58 58),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3719,(R (R (R Z7450 u34 34) u58 58) u98 98),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3760,(R Z7497 u18 18),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1167,Z5173,Z1167,Z1167⟩,⟨Z1953,Z5744,Z1953,Z1953⟩,⟨Z2776,(R (R Z6496 u34 34) u98 98),Z2776,Z2776⟩⟩,⟨⟨Z353,Z4774,(R (R Z7644 u34 34) u98 98),Z353⟩,⟨Z1342,Z5280,Z1342,Z1342⟩,⟨(R (R Z2131 u73 73) u97 97),Z5863,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R Z2998 u114 114),Z6712,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z621,Z4920,Z621,Z621⟩,⟨Z1483,Z5394,Z1483,Z1483⟩,⟨Z2305,(R (R Z6132 u34 34) u98 98),Z2305,Z2305⟩,⟨Z3168,Z7044,Z3168,Z3168⟩⟩,⟨⟨(R u66 Z923 66),Z5061,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R u96 Z1607 96),Z5574,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2431 112),Z6334,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3445,(R (R Z7249 u34 34) u98 98),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z141,Z3856,(R Z7518 u18 18),Z141⟩,⟨Z1196,Z5196,Z1196,Z1196⟩,⟨Z1993,Z5770,Z1993,Z1993⟩,⟨Z2819,(R (R Z6540 u34 34) u98 98),Z2819,Z2819⟩⟩,⟨⟨Z459,Z4816,(R (R Z7733 u34 34) u98 98),Z459⟩,⟨Z1376,Z5303,Z1376,Z1376⟩,⟨(R Z2186 u98 98),Z5964,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3035,(R (R Z6769 u34 34) u98 98),Z3035,Z3035⟩⟩,⟨⟨Z676,Z4946,Z676,Z676⟩,⟨Z1509,Z5414,Z1509,Z1509⟩,⟨Z2332,Z6176,Z2332,Z2332⟩,⟨Z3210,Z7074,Z3210,Z3210⟩⟩,⟨⟨Z1016,Z5083,Z1016,Z1016⟩,⟨(R u96 Z1650 96),Z5658,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2474 112),(R Z6372 u18 18),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3522,(R Z7316 u18 18),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z261,Z3877,(R (R Z7536 u18 18) u58 58),Z261⟩,⟨(R u96 Z1235 96),Z5229,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2020,Z5815,Z2020,Z2020⟩,⟨Z2838,(R Z6584 u54 54),Z2838,Z2838⟩⟩,⟨⟨(R u3 Z517 3),Z4863,(R (R Z7753 u34 34) u98 98),(R u3 Z517 3)⟩,⟨Z1404,Z5338,Z1404,Z1404⟩,⟨Z2228,(R Z6018 u58 58),Z2228,Z2228⟩,⟨(R Z3100 u116 116),(R (R Z6808 u34 34) u98 98),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z721,Z5000,Z721,Z721⟩,⟨(R u32 Z1533 32),Z5524,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2349 48),Z6246,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3264,Z7100,Z3264,Z3264⟩⟩,⟨⟨Z1083,Z5114,Z1083,Z1083⟩,⟨Z1808,Z5692,Z1808,Z1808⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z6418,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3613,(R (R (R Z7359 u34 34) u58 58) u98 98),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4742,(R (R Z7568 u34 34) u98 98),(R u3 Z305 3)⟩,⟨Z1287,Z5259,Z1287,Z1287⟩,⟨(R u112 Z2058 112),Z5837,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2933 113),Z6628,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4888,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1440 96),Z5369,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2254 48),(R Z6084 u54 54),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3138,Z6892,Z3138,Z3138⟩⟩,⟨⟨Z768,Z5035,Z768,Z768⟩,⟨(R u32 Z1575 32),Z5545,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2389 112),Z6288,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3335,Z7176,Z3335,Z3335⟩⟩,⟨⟨Z1129,Z5145,Z1129,Z1129⟩,⟨Z1871,Z5715,Z1871,Z1871⟩,⟨(R u52 Z2647 52),(R (R Z6456 u34 34) u98 98),(R u52 Z2647 52),(R u52 Z2647 52)⟩,⟨Z3699,(R (R Z7413 u34 34) u98 98),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u98 98),Z3764,(R Z7504 u18 18),(R (R u66 Z87 66) u98 98)⟩,⟨Z1178,Z5179,Z1178,Z1178⟩,⟨Z1970,Z5748,Z1970,Z1970⟩,⟨(R Z2783 u114 114),Z6508,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z366,Z4779,(R (R (R Z7649 u34 34) u58 58) u98 98),Z366⟩,⟨Z1352,Z5288,Z1352,Z1352⟩,⟨Z2136,Z5867,Z2136,Z2136⟩,⟨Z3009,(R Z6734 u18 18),Z3009,Z3009⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4927,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1497,Z5401,Z1497,Z1497⟩,⟨Z2312,Z6140,Z2312,Z2312⟩,⟨(R Z3182 u54 54),Z7055,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z941,Z5065,Z941,Z941⟩,⟨(R u32 Z1635 32),Z5579,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2435 112),Z6348,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3451,Z7265,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z160,Z3861,(R (R (R Z7522 u18 18) u34 34) u98 98),Z160⟩,⟨Z1200,Z5202,Z1200,Z1200⟩,⟨Z2004,Z5776,Z2004,Z2004⟩,⟨Z2823,(R (R Z6554 u34 34) u98 98),Z2823,Z2823⟩⟩,⟨⟨Z478,Z4820,(R (R (R Z7738 u34 34) u58 58) u98 98),Z478⟩,⟨Z1385,Z5308,Z1385,Z1385⟩,⟨Z2201,Z5978,Z2201,Z2201⟩,⟨Z3043,(R Z6793 u18 18),Z3043,Z3043⟩⟩,⟨⟨Z680,Z4960,Z680,Z680⟩,⟨Z1513,Z5422,Z1513,Z1513⟩,⟨Z2336,Z6184,Z2336,Z2336⟩,⟨Z3235,(R Z7084 u18 18),Z3235,Z3235⟩⟩,⟨⟨Z1023,Z5096,Z1023,Z1023⟩,⟨(R u96 Z1654 96),Z5668,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2478 112),(R (R Z6392 u18 18) u58 58),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3540,(R (R Z7322 u34 34) u98 98),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3881,(R (R Z7541 u18 18) u54 54),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1242 96),Z5234,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2025,Z5824,Z2025,Z2025⟩,⟨Z2869,Z6594,Z2869,Z2869⟩⟩,⟨⟨Z522,Z4867,(R (R (R Z7762 u34 34) u54 54) u98 98),Z522⟩,⟨Z1409,Z5353,Z1409,Z1409⟩,⟨Z2233,Z6034,Z2233,Z2233⟩,⟨Z3105,(R (R Z6839 u34 34) u98 98),Z3105,Z3105⟩⟩,⟨⟨Z736,Z5011,Z736,Z736⟩,⟨(R u96 Z1547 96),Z5529,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2360 48),(R (R Z6254 u34 34) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7128 u34 34) u98 98),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5131,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5696,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2615 113),(R Z6430 u54 54),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3617,(R Z7365 u54 54),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z310,Z4749,(R (R Z7589 u34 34) u98 98),Z310⟩,⟨(R (R Z1305 u73 73) u81 81),Z5263,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2067 112),Z5848,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2939 113),Z6648,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z590,Z4902,Z590,Z590⟩,⟨(R u96 Z1450 96),Z5374,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2269 112),Z6106,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3145,(R (R (R Z6949 u18 18) u34 34) u98 98),Z3145,Z3145⟩⟩,⟨⟨Z775,Z5041,Z775,Z775⟩,⟨(R u32 Z1579 32),Z5559,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2403 48),Z6298,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3343,Z7184,Z3343,Z3343⟩⟩,⟨⟨Z1137,Z5150,Z1137,Z1137⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5727,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2713 113),Z6464,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3706,(R (R Z7434 u34 34) u98 98),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3825,(R (R Z7509 u18 18) u58 58),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1186,Z5184,Z1186,Z1186⟩,⟨Z1974,Z5752,Z1974,Z1974⟩,⟨Z2795,(R Z6524 u58 58),Z2795,Z2795⟩⟩,⟨⟨Z379,Z4789,(R (R Z7688 u34 34) u98 98),Z379⟩,⟨Z1356,Z5292,Z1356,Z1356⟩,⟨(R (R Z2162 u34 34) u58 58),Z5872,(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6740,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z654,Z4932,Z654,Z654⟩,⟨Z1501,Z5406,Z1501,Z1501⟩,⟨Z2319,Z6154,Z2319,Z2319⟩,⟨Z3192,Z7059,Z3192,Z3192⟩⟩,⟨⟨Z971,Z5069,Z971,Z971⟩,⟨(R u32 Z1642 32),Z5583,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2458 48),(R Z6360 u18 18),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3456,(R Z7307 u18 18),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3869,(R (R (R Z7527 u18 18) u34 34) u98 98),(R u66 Z180 66)⟩,⟨(R u32 Z1209 32),Z5211,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2010,Z5780,Z2010,Z2010⟩,⟨Z2830,(R (R Z6564 u34 34) u98 98),Z2830,Z2830⟩⟩,⟨⟨(R u66 Z500 66),Z4842,(R (R (R Z7743 u34 34) u54 54) u98 98),(R u66 Z500 66)⟩,⟨Z1394,Z5329,Z1394,Z1394⟩,⟨Z2209,(R (R Z5990 u34 34) u98 98),Z2209,Z2209⟩,⟨Z3047,(R Z6797 u18 18),Z3047,Z3047⟩⟩,⟨⟨Z697,Z4973,Z697,Z697⟩,⟨Z1517,Z5480,Z1517,Z1517⟩,⟨Z2340,Z6202,Z2340,Z2340⟩,⟨Z3250,(R Z7088 u18 18),Z3250,Z3250⟩⟩,⟨⟨(R Z1041 u116 116),Z5103,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u96 Z1658 96),Z5680,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2482 112),Z6402,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3560,(R (R Z7333 u34 34) u98 98),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z288,Z3885,(R Z7545 u18 18),Z288⟩,⟨Z1250,Z5248,Z1250,Z1250⟩,⟨Z2029,Z5828,Z2029,Z2029⟩,⟨Z2890,Z6602,Z2890,Z2890⟩⟩,⟨⟨Z544,Z4877,(R Z7773 u58 58),Z544⟩,⟨(R u32 Z1414 32),Z5359,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2238,(R Z6048 u18 18),Z2238,Z2238⟩,⟨Z3121,(R (R Z6844 u34 34) u98 98),Z3121,Z3121⟩⟩,⟨⟨Z740,Z5016,Z740,Z740⟩,⟨(R u96 Z1557 96),Z5536,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2375 112),Z6264,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7133 u34 34) u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1103,Z5137,Z1103,Z1103⟩,⟨Z1851,Z5702,Z1851,Z1851⟩,⟨(R u52 (R u50 Z2639 50) 52),(R Z6438 u58 58),(R u52 (R u50 Z2639 50) 52),(R u52 (R u50 Z2639 50) 52)⟩,⟨Z3663,(R Z7396 u58 58),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z335,Z4757,(R (R (R Z7594 u34 34) u58 58) u98 98),Z335⟩,⟨(R (R Z1333 u18 18) u58 58),Z5267,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨(R u112 Z2074 112),Z5854,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2984,(R Z6684 u54 54),Z2984,Z2984⟩⟩,⟨⟨Z600,Z4909,Z600,Z600⟩,⟨(R u96 Z1457 96),Z5379,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2279 112),(R Z6116 u18 18),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3151,(R (R Z6982 u34 34) u98 98),Z3151,Z3151⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5050,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1599 96),Z5563,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2407 48),(R (R Z6310 u34 34) u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3395,(R Z7206 u18 18),Z3395,Z3395⟩⟩,⟨⟨Z1142,Z5155,Z1142,Z1142⟩,⟨Z1911,Z5731,Z1911,Z1911⟩,⟨(R u113 Z2720 113),(R Z6476 u54 54),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3713,(R (R Z7446 u34 34) u98 98),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3831,(R Z7513 u18 18),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1191,Z5189,Z1191,Z1191⟩,⟨Z1980,Z5765,Z1980,Z1980⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z6534 u34 34) u98 98),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z386,Z4797,(R (R Z7693 u34 34) u98 98),Z386⟩,⟨Z1360,Z5298,Z1360,Z1360⟩,⟨Z2172,Z5951,Z2172,Z2172⟩,⟨Z3031,Z6755,Z3031,Z3031⟩⟩,⟨⟨(R Z668 u69 69),Z4938,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1505,Z5410,Z1505,Z1505⟩,⟨Z2328,Z6162,Z2328,Z2328⟩,⟨Z3204,Z7064,Z3204,Z3204⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5078,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u96 Z1646 96),Z5616,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2467 48),(R (R (R Z6364 u18 18) u34 34) u98 98),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3467,(R Z7311 u18 18),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z185,Z3873,(R Z7531 u18 18),Z185⟩,⟨(R u32 Z1219 32),Z5224,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2016,Z5786,Z2016,Z2016⟩,⟨Z2834,Z6572,Z2834,Z2834⟩⟩,⟨⟨Z504,Z4858,(R (R Z7747 u34 34) u98 98),Z504⟩,⟨Z1400,Z5334,Z1400,Z1400⟩,⟨Z2218,Z5998,Z2218,Z2218⟩,⟨Z3051,(R Z6802 u18 18),Z3051,Z3051⟩⟩,⟨⟨Z706,Z4992,Z706,Z706⟩,⟨(R u32 Z1522 32),Z5505,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2344,Z6236,Z2344,Z2344⟩,⟨Z3259,(R Z7094 u18 18),Z3259,Z3259⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5108,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u3 Z1783 3),Z5685,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2487 112),(R (R Z6410 u34 34) u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3572,(R (R Z7354 u34 34) u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),Z4736,(R Z7551 u18 18),(R u66 Z292 66)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5253,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2039 48),Z5832,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2924 113),Z6616,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4882,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1425 32),Z5363,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2242,Z6058,Z2242,Z2242⟩,⟨(R (R Z3131 u53 53) u57 57),Z6849,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z762,Z5029,Z762,Z762⟩,⟨(R u96 Z1561 96),Z5540,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2385 112),Z6278,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3326,Z7137,Z3326,Z3326⟩⟩,⟨⟨Z1125,Z5141,Z1125,Z1125⟩,⟨(R (R Z1867 u98 98) u116 116),Z5707,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u52 (R u50 Z2643 50) 52),Z6448,(R u52 (R u50 Z2643 50) 52),(R u52 (R u50 Z2643 50) 52)⟩,⟨Z3670,(R Z7403 u18 18),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4763,Z7614,(R (R Z348 u67 67) u69 69)⟩,⟨Z1338,Z5273,Z1338,Z1338⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5858,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2993 u114 114),Z6696,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z614,Z4913,Z614,Z614⟩,⟨Z1473,Z5390,Z1473,Z1473⟩,⟨(R u112 Z2286 112),Z6124,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3155,(R (R (R Z6996 u34 34) u54 54) u98 98),Z3155,Z3155⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5056,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1603 96),Z5570,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2411 48),Z6320,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3433,Z7220,Z3433,Z3433⟩⟩,⟨⟨Z1148,Z5166,Z1148,Z1148⟩,⟨(R (R Z1923 u69 69) u97 97),Z5740,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2731,Z6488,Z2731,Z2731⟩,⟨Z3733,(R (R Z7452 u34 34) u98 98),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3761,(R Z7501 u18 18),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1169,Z5174,Z1169,Z1169⟩,⟨Z1958,Z5745,Z1958,Z1958⟩,⟨Z2780,Z6498,Z2780,Z2780⟩⟩,⟨⟨Z354,Z4775,(R (R Z7645 u34 34) u98 98),Z354⟩,⟨Z1343,Z5285,Z1343,Z1343⟩,⟨(R (R Z2133 u73 73) u97 97),Z5864,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2999,Z6715,Z2999,Z2999⟩⟩,⟨⟨Z622,Z4921,Z622,Z622⟩,⟨Z1484,Z5395,Z1484,Z1484⟩,⟨Z2308,Z6134,Z2308,Z2308⟩,⟨(R (R Z3179 u54 54) u58 58),Z7045,(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨(R u66 Z926 66),Z5062,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R u96 Z1608 96),Z5575,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2432 112),Z6336,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3446,(R (R Z7250 u34 34) u98 98),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3858,(R (R Z7519 u18 18) u58 58),(R u3 Z146 3)⟩,⟨Z1197,Z5197,Z1197,Z1197⟩,⟨Z1996,Z5772,Z1996,Z1996⟩,⟨Z2820,(R (R Z6542 u34 34) u98 98),Z2820,Z2820⟩⟩,⟨⟨Z471,Z4817,(R (R Z7734 u34 34) u98 98),Z471⟩,⟨Z1380,Z5304,Z1380,Z1380⟩,⟨(R Z2187 u98 98),Z5966,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3037,Z6770,Z3037,Z3037⟩⟩,⟨⟨Z677,Z4950,Z677,Z677⟩,⟨Z1510,Z5415,Z1510,Z1510⟩,⟨Z2333,(R Z6178 u18 18),Z2333,Z2333⟩,⟨Z3211,Z7078,Z3211,Z3211⟩⟩,⟨⟨Z1017,Z5086,Z1017,Z1017⟩,⟨(R u96 Z1651 96),Z5659,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2475 112),(R Z6376 u18 18),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3524,(R (R Z7317 u18 18) u58 58),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z262,Z3878,(R Z7537 u18 18),Z262⟩,⟨(R u96 Z1236 96),Z5230,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2021,Z5817,Z2021,Z2021⟩,⟨Z2839,Z6586,Z2839,Z2839⟩⟩,⟨⟨Z518,Z4864,(R (R (R Z7759 u34 34) u54 54) u98 98),Z518⟩,⟨Z1406,Z5339,Z1406,Z1406⟩,⟨Z2229,(R Z6020 u58 58),Z2229,Z2229⟩,⟨Z3101,(R (R Z6819 u34 34) u98 98),Z3101,Z3101⟩⟩,⟨⟨Z723,Z5001,Z723,Z723⟩,⟨(R u32 Z1534 32),Z5525,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2351 48),Z6248,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7103,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5116,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R Z1812 u97 97),Z5693,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2612 113),Z6420,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3614,(R (R Z7360 u34 34) u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u3 Z306 3),Z4743,Z7571,(R u3 Z306 3)⟩,⟨Z1293,Z5260,Z1293,Z1293⟩,⟨(R u112 Z2061 112),Z5839,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2934 113),(R Z6636 u54 54),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z567,Z4892,Z567,Z567⟩,⟨(R u96 Z1444 96),Z5370,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2255 48),Z6086,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3141,Z6893,Z3141,Z3141⟩⟩,⟨⟨Z771,Z5036,Z771,Z771⟩,⟨(R u32 Z1576 32),Z5547,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2390 112),Z6290,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3337,Z7179,Z3337,Z3337⟩⟩,⟨⟨Z1130,Z5146,Z1130,Z1130⟩,⟨Z1873,Z5716,Z1873,Z1873⟩,⟨(R u52 Z2648 52),Z6458,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3701,Z7422,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3820,(R Z7505 u18 18),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1180,Z5181,Z1180,Z1180⟩,⟨(R Z1971 u98 98),Z5749,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R Z2785 u114 114),(R Z6516 u54 54),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z372,Z4782,(R (R Z7650 u34 34) u98 98),Z372⟩,⟨Z1353,Z5289,Z1353,Z1353⟩,⟨Z2140,Z5869,Z2140,Z2140⟩,⟨Z3018,Z6735,Z3018,Z3018⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4929,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1498,Z5402,Z1498,Z1498⟩,⟨Z2313,Z6142,Z2313,Z2313⟩,⟨(R (R Z3184 u54 54) u58 58),Z7056,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5066,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u32 Z1636 32),Z5580,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2436 112),(R Z6350 u18 18),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3452,Z7274,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z161,Z3863,(R (R (R Z7523 u18 18) u34 34) u98 98),Z161⟩,⟨Z1201,Z5203,Z1201,Z1201⟩,⟨Z2006,Z5777,Z2006,Z2006⟩,⟨Z2827,(R (R Z6556 u34 34) u98 98),Z2827,Z2827⟩⟩,⟨⟨(R u66 Z496 66),Z4821,(R (R Z7739 u34 34) u98 98),(R u66 Z496 66)⟩,⟨Z1388,Z5309,Z1388,Z1388⟩,⟨Z2203,Z5980,Z2203,Z2203⟩,⟨Z3044,(R Z6794 u18 18),Z3044,Z3044⟩⟩,⟨⟨Z681,Z4967,Z681,Z681⟩,⟨Z1514,Z5459,Z1514,Z1514⟩,⟨Z2337,Z6190,Z2337,Z2337⟩,⟨Z3236,(R (R (R Z7085 u18 18) u34 34) u98 98),Z3236,Z3236⟩⟩,⟨⟨Z1036,Z5097,Z1036,Z1036⟩,⟨(R u96 Z1655 96),Z5669,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2479 112),(R Z6396 u18 18),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3555,Z7323,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3882,(R Z7542 u18 18),(R u66 Z284 66)⟩,⟨(R u96 Z1244 96),Z5236,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2026,Z5825,Z2026,Z2026⟩,⟨Z2870,Z6596,Z2870,Z2870⟩⟩,⟨⟨(R u3 Z529 3),Z4868,(R (R (R Z7763 u34 34) u58 58) u98 98),(R u3 Z529 3)⟩,⟨Z1410,Z5356,Z1410,Z1410⟩,⟨Z2235,Z6036,Z2235,Z2235⟩,⟨Z3108,(R (R Z6840 u34 34) u98 98),Z3108,Z3108⟩⟩,⟨⟨Z737,Z5013,Z737,Z737⟩,⟨(R u96 Z1548 96),Z5530,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2361 48),Z6258,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7129 u34 34) u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5132,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5698,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2616 113),(R Z6432 u54 54),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3618,Z7379,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u3 Z318 3),Z4751,(R (R Z7590 u34 34) u98 98),(R u3 Z318 3)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5264,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2070 112),Z5849,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2942,Z6652,Z2942,Z2942⟩⟩,⟨⟨Z591,Z4904,Z591,Z591⟩,⟨(R u96 Z1451 96),Z5376,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2273 112),Z6108,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3146,(R Z6952 u18 18),Z3146,Z3146⟩⟩,⟨⟨Z777,Z5043,Z777,Z777⟩,⟨(R u32 Z1580 32),Z5560,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2404 48),Z6300,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3376,(R Z7188 u18 18),Z3376,Z3376⟩⟩,⟨⟨Z1139,Z5151,Z1139,Z1139⟩,⟨Z1899,Z5728,Z1899,Z1899⟩,⟨(R u113 Z2714 113),Z6466,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3707,Z7435,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3826,(R Z7510 u18 18),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1187,Z5185,Z1187,Z1187⟩,⟨(R Z1975 u98 98),Z5760,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2796,Z6528,Z2796,Z2796⟩⟩,⟨⟨Z380,Z4791,(R (R Z7689 u34 34) u98 98),Z380⟩,⟨Z1357,Z5293,Z1357,Z1357⟩,⟨Z2165,Z5883,Z2165,Z2165⟩,⟨Z3026,Z6748,Z3026,Z3026⟩⟩,⟨⟨Z660,Z4933,Z660,Z660⟩,⟨Z1502,Z5407,Z1502,Z1502⟩,⟨Z2320,Z6156,Z2320,Z2320⟩,⟨Z3193,Z7060,Z3193,Z3193⟩⟩,⟨⟨Z980,Z5070,Z980,Z980⟩,⟨(R u96 Z1643 96),Z5585,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2461 48),(R (R (R Z6361 u18 18) u34 34) u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3460,(R Z7308 u18 18),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3870,(R (R (R (R Z7528 u18 18) u34 34) u58 58) u98 98),(R u66 Z181 66)⟩,⟨(R u32 Z1210 32),Z5213,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2013,Z5782,Z2013,Z2013⟩,⟨Z2831,(R (R Z6566 u34 34) u98 98),Z2831,Z2831⟩⟩,⟨⟨Z501,Z4843,(R (R Z7744 u34 34) u98 98),Z501⟩,⟨Z1395,Z5330,Z1395,Z1395⟩,⟨Z2212,(R (R Z5992 u34 34) u98 98),Z2212,Z2212⟩,⟨Z3048,(R Z6798 u18 18),Z3048,Z3048⟩⟩,⟨⟨Z702,Z4975,Z702,Z702⟩,⟨Z1518,Z5488,Z1518,Z1518⟩,⟨Z2341,(R Z6216 u54 54),Z2341,Z2341⟩,⟨Z3251,(R Z7091 u18 18),Z3251,Z3251⟩⟩,⟨⟨Z1042,Z5104,Z1042,Z1042⟩,⟨Z1765,Z5681,Z1765,Z1765⟩,⟨(R u112 Z2483 112),Z6404,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3561,Z7336,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z289,Z3886,(R (R Z7547 u18 18) u54 54),Z289⟩,⟨Z1254,Z5250,Z1254,Z1254⟩,⟨Z2030,Z5829,Z2030,Z2030⟩,⟨(R Z2891 u116 116),Z6604,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z545,Z4878,Z545,Z545⟩,⟨(R u32 Z1418 32),Z5360,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2239,Z6050,Z2239,Z2239⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R (R Z6845 u34 34) u58 58) u98 98),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z747,Z5017,Z747,Z747⟩,⟨(R u96 Z1558 96),Z5537,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2376 112),Z6268,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3320,(R (R (R Z7134 u34 34) u58 58) u98 98),Z3320,Z3320⟩⟩,⟨⟨(R Z1119 u54 54),Z5138,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1853,Z5703,Z1853,Z1853⟩,⟨(R u52 (R u50 Z2640 50) 52),(R Z6440 u58 58),(R u52 (R u50 Z2640 50) 52),(R u52 (R u50 Z2640 50) 52)⟩,⟨Z3665,(R Z7399 u18 18),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z336,Z4758,(R (R Z7595 u34 34) u98 98),Z336⟩,⟨Z1335,Z5269,Z1335,Z1335⟩,⟨(R u112 Z2076 112),Z5855,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2985,(R Z6686 u54 54),Z2985,Z2985⟩⟩,⟨⟨Z601,Z4910,Z601,Z601⟩,⟨(R u96 Z1458 96),Z5380,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2280 112),Z6118,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3152,(R (R Z6992 u34 34) u98 98),Z3152,Z3152⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5052,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1600 96),Z5564,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2408 48),(R (R Z6312 u34 34) u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3397,(R Z7208 u18 18),Z3397,Z3397⟩⟩,⟨⟨Z1143,Z5156,Z1143,Z1143⟩,⟨(R (R Z1919 u69 69) u97 97),Z5733,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2724 113),Z6478,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3715,(R (R (R Z7448 u34 34) u54 54) u98 98),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3832,(R Z7514 u18 18),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1192,Z5191,Z1192,Z1192⟩,⟨Z1984,Z5766,Z1984,Z1984⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6535 u34 34) u98 98),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z403,Z4799,(R (R (R Z7694 u34 34) u58 58) u98 98),Z403⟩,⟨Z1362,Z5299,Z1362,Z1362⟩,⟨(R Z2183 u98 98),Z5954,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3032,Z6764,Z3032,Z3032⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4940,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1506,Z5411,Z1506,Z1506⟩,⟨Z2329,Z6164,Z2329,Z2329⟩,⟨Z3206,(R Z7068 u18 18),Z3206,Z3206⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5080,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u96 Z1647 96),Z5642,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2471 48),(R Z6366 u18 18),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3500,(R Z7312 u18 18),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z186,Z3874,(R Z7532 u18 18),Z186⟩,⟨(R u32 Z1221 32),Z5225,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2017,Z5787,Z2017,Z2017⟩,⟨Z2835,Z6574,Z2835,Z2835⟩⟩,⟨⟨(R u66 Z505 66),Z4860,(R (R (R Z7749 u34 34) u54 54) u98 98),(R u66 Z505 66)⟩,⟨Z1401,Z5335,Z1401,Z1401⟩,⟨Z2219,Z6000,Z2219,Z2219⟩,⟨(R Z3075 u58 58),(R Z6804 u18 18),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z707,Z4994,Z707,Z707⟩,⟨(R u32 Z1523 32),Z5508,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2345,(R Z6238 u18 18),Z2345,Z2345⟩,⟨Z3260,(R (R Z7097 u34 34) u98 98),Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5109,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1796,Z5686,Z1796,Z1796⟩,⟨(R u113 Z2511 113),(R (R Z6412 u34 34) u98 98),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3575,(R (R Z7355 u34 34) u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z293,Z4737,(R (R Z7561 u18 18) u58 58),Z293⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5256,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2045 48),Z5833,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2927 113),(R Z6620 u58 58),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4883,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1426 32),Z5365,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2243 48),(R (R Z6062 u34 34) u98 98),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3132,Z6859,Z3132,Z3132⟩⟩,⟨⟨Z764,Z5030,Z764,Z764⟩,⟨Z1572,Z5541,Z1572,Z1572⟩,⟨(R u112 Z2386 112),Z6280,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3328,Z7156,Z3328,Z3328⟩⟩,⟨⟨Z1126,Z5142,Z1126,Z1126⟩,⟨(R (R Z1868 u98 98) u116 116),Z5712,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u52 (R u50 Z2644 50) 52),Z6450,(R u52 (R u50 Z2644 50) 52),(R u52 (R u50 Z2644 50) 52)⟩,⟨Z3672,(R Z7404 u18 18),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4767,(R (R Z7633 u34 34) u98 98),(R (R Z349 u67 67) u69 69)⟩,⟨Z1339,Z5274,Z1339,Z1339⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5859,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2994 u114 114),Z6700,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z616,Z4914,Z616,Z616⟩,⟨Z1474,Z5391,Z1474,Z1474⟩,⟨(R u112 Z2287 112),Z6126,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3156,(R (R (R Z6998 u34 34) u58 58) u98 98),Z3156,Z3156⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5058,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1604 96),Z5571,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2428 112),Z6324,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3434,Z7231,Z3434,Z3434⟩⟩,⟨⟨Z1160,Z5168,Z1160,Z1160⟩,⟨Z1924,Z5741,Z1924,Z1924⟩,⟨Z2770,Z6490,Z2770,Z2770⟩,⟨Z3756,Z7460,Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37258 ok37258)
