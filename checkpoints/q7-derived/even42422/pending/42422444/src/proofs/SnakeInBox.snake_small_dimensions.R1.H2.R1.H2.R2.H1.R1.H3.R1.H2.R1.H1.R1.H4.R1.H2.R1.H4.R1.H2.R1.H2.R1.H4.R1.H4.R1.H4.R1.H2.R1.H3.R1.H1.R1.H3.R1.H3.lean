import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s36297 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473689) (lf 57349) (lf 57349)) (node (lf 26940786663461) (lf 1144013272338382900) (lf 26940786663461) (lf 26940786663461)) (node (lf 17114325167) (lf 7453376393276635529224) (lf 17114325167) (lf 17114325167)) (node (lf 6376087583) (lf 11946229810) (lf 6376087583) (lf 6376087583))) (node (node (lf 13624254603) (lf 3457357) (lf 13624254603) (lf 13624254603)) (node (lf 34637770743847) (lf 5756068777307456864272) (lf 34637770743847) (lf 34637770743847)) (node (lf 1053962173263995018) (lf 8781388846397831544844) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16846250187) (lf 9002920925262728740900) (lf 16846250187) (lf 16846250187))) (node (node (lf 114910844559503) (lf 3383707) (lf 114910844559503) (lf 114910844559503)) (node (lf 33538661834773) (lf 6641611579735509680158) (lf 33538661834773) (lf 33538661834773)) (node (lf 16174948557) (lf 738668411462385678) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028053) (lf 1098971775352274986) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10478020867438799912972) (lf 819744752982736926) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 16711622837) (lf 8781280757807751200776) (lf 16711622837) (lf 16711622837)) (node (lf 5973385289) (lf 738671709728833556) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792889672121417788) (lf 1126035154961088616) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1409392645) (lf 3260711) (lf 1409392645) (lf 1409392645)) (node (lf 101716168335497) (lf 963872585778118714) (lf 101716168335497) (lf 101716168335497)) (node (lf 1515697) (lf 1098953083654602760) (lf 1515697) (lf 1515697)) (node (lf 17114587295) (lf 130855440597066) (lf 17114587295) (lf 17114587295))) (node (node (lf 112709673787531) (lf 3473751) (lf 112709673787531) (lf 112709673787531)) (node (lf 131404458746023) (lf 7526983229984559317008) (lf 131404458746023) (lf 131404458746023)) (node (lf 1695823) (lf 801717706734059532) (lf 1695823) (lf 1695823)) (node (lf 69826572574767) (lf 801732000385220646) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1466515) (lf 918823943845543952) (lf 1466515) (lf 1466515)) (node (lf 103915996881045) (lf 9932382228) (lf 103915996881045) (lf 103915996881045)) (node (lf 1089990970819895442) (lf 9076563774274997141518) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 136905775538359) (lf 945853785262669874) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12819095695) (lf 837761900606865448) (lf 12819095695) (lf 12819095695)) (node (lf 138001528610995) (lf 666607518621007880) (lf 138001528610995) (lf 138001528610995)) (node (lf 9150562459341049888920) (lf 8781451901190661357588) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 140204578889919))) (node (node (node (lf 1368199) (lf 3227955) (lf 1368199) (lf 1368199)) (node (lf 96218878664843) (lf 981896879892283468) (lf 96218878664843) (lf 96218878664843)) (node (lf 113812943986823) (lf 9076437672385918910476) (lf 113812943986823) (lf 113812943986823)) (node (lf 1777873) (lf 16375513196) (lf 1777873) (lf 1777873))) (node (node (lf 43433863553039) (lf 3309935) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288670225) (lf 7600761203478323494936) (lf 3288670225) (lf 3288670225)) (node (lf 131405666967695) (lf 1107962482066817036) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372026984762365821102) (lf 1107976775717945382) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 117110136348821) (lf 837759151089598488) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639155) (lf 747687700647411745) (lf 12416639155) (lf 12416639155)) (node (lf 134704738771093) (lf 8781596013080202592270) (lf 134704738771093) (lf 134704738771093)) (node (lf 113643749955257345633878072) (lf 909835983628353606) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1400995) (lf 918828892922937388) (lf 1400995) (lf 1400995)) (node (lf 8389107765) (lf 137448081276936) (lf 8389107765) (lf 8389107765)) (node (lf 138003407855819) (lf 9076870022348193775636) (lf 138003407855819) (lf 138003407855819)) (lf 2105593))) (node (node (node (lf 110512261177481) (lf 3506497) (lf 110512261177481) (lf 110512261177481)) (node (lf 90673421238059478307602444) (lf 1144030864524427348) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027399305) (lf 90169349013516) (lf 14027399305) (lf 14027399305)) (node (lf 16040911047) (lf 6567806592340562624548) (lf 16040911047) (lf 16040911047))) (node (node (lf 7600770206283894702214) (lf 3449251) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11289668611578937106450) (lf 9297870665461944008728) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 8781650092016033906830) (lf 97866064740366) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 891806191687614506) (lf 16443662547) (lf 16443662547))) (node (node (lf 963870386419859602) (lf 819744752848519196) (lf 963870386419859602) (lf 963870386419859602)) (node (lf 3825655861) (lf 115455969345569) (lf 3825655861) (lf 3825655861)) (node (lf 14564384967) (lf 91269397528596) (lf 14564384967) (lf 14564384967)) (node (lf 140204713140443) (lf 1071967769371443274) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1324087979945549830) (lf 981880387217866798) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 4228341791) (lf 747672311913824264) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 134151559610406) (lf 8389369885) (lf 8389369885)) (lf 3211529)))) (node (node (node (node (lf 155655) (lf 3391773) (lf 155655) (lf 155655)) (node (lf 57727649128487) (lf 927841589735833654) (lf 57727649128487) (lf 57727649128487)) (node (lf 516129) (lf 9076689871766028861448) (lf 516129) (lf 516129)) (node (lf 8523604047) (lf 135251876560946) (lf 8523604047) (lf 8523604047))) (node (node (lf 909820592747806859) (lf 3457359) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 61026049777679) (lf 6862873421732043227152) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132458688525) (lf 747674510937079820) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584194637) (lf 1071946878650482724) (lf 7584194637) (lf 7584194637))) (node (node (lf 114910844559497) (lf 3506559) (lf 114910844559497) (lf 114910844559497)) (node (lf 64324987412501) (lf 9298239972726016966702) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948497) (lf 7748380186566983991310) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461982863572) (lf 9076870034442821681194) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 103914386137229) (lf 927831144039825438) (lf 103914386137229) (lf 103914386137229)) (node (lf 9150418326558640242840) (lf 78074452492296) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973286937) (lf 747678908983590932) (lf 5973286937) (lf 5973286937)) (lf 1153060609606975676))) (node (node (node (lf 2617319431) (lf 3506473) (lf 2617319431) (lf 2617319431)) (node (lf 828759099802173604) (lf 1135009371618508858) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1671368) (lf 5460875833932270125068) (lf 1671368) (lf 1671368)) (node (lf 1056863) (lf 14093713490) (lf 1056863) (lf 1056863))) (node (node (lf 95118293082253) (lf 3318163) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959783715651750) (lf 8043492064049366286352) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 43435743043599) (lf 891789699281633292) (lf 43435743043599) (lf 43435743043599)) (node (lf 1648386740299874350) (lf 891803992664358950) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 29139004497941) (lf 981874338628845584) (lf 29139004497941) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 11408850977) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632852) (lf 801718806245687310) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775308983) (lf 97863783481394) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 999903581619609742) (lf 954855490918711336) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 9224227824150620029098) (lf 9076464691784659927048) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 67626206978123) (lf 9224263830953043476500) (lf 67626206978123) (lf 67626206978123)) (lf 140204310388927))) (node (node (node (lf 22541666230281) (lf 3391797) (lf 22541666230281) (lf 22541666230281)) (node (lf 8633913991695816810658) (lf 1144026466477916236) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1035941177416278150) (lf 6124985642184786214924) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1892515) (lf 135255903092846) (lf 1892515) (lf 1892515))) (node (node (lf 81605370723245044522893318) (lf 3441009) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11879702697) (lf 9371648634557661675544) (lf 11879702697) (lf 11879702697)) (node (lf 131406606491851) (lf 9224443970540092112908) (lf 131406606491851) (lf 131406606491851)) (node (lf 62129856946281) (lf 1107976775717978150) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 954862087519248530) (lf 954852741401444376) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015642841255) (lf 1107975676205760545) (lf 105015642841255) (lf 105015642841255)) (node (lf 16443416725) (lf 1098956382189453326) (lf 16443416725) (lf 16443416725)) (node (lf 136905641107641) (lf 1071965570348154950) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3557105701) (lf 981879287706239020) (lf 3557105701) (lf 3557105701)) (node (lf 12685107381) (lf 7305649318299359805448) (lf 12685107381) (lf 12685107381)) (node (lf 1126020867820241098) (lf 111061680865316) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3219847))) (node (node (node (lf 900812294115631238) (lf 3227975) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 97318390243469) (lf 1135024764781297750) (lf 97318390243469) (lf 97318390243469)) (node (lf 50033081294923) (lf 108861046964236) (lf 50033081294923) (lf 50033081294923)) (node (lf 15503777959) (lf 8781415881189735350308) (lf 15503777959) (lf 15503777959))) (node (node (lf 7600842271574514024582) (lf 3187075) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1378133375436873746) (lf 6346391615862070296604) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 7583965263) (lf 9530310670) (lf 7583965263) (lf 7583965263)) (node (lf 16577880243) (lf 909820590197129258) (lf 16577880243) (lf 16577880243))) (node (node (lf 1253401) (lf 927831143905607708) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 130849266565153) (lf 3825639465) (lf 3825639465)) (node (lf 14430134471) (lf 115458653700116) (lf 14430134471) (lf 14430134471)) (node (lf 140204578791611) (lf 1071972167417921618) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 100616656707719) (lf 1144009973803499566) (lf 100616656707719) (lf 100616656707719)) (node (lf 8523341879) (lf 9076545756577952743432) (lf 8523341879) (lf 8523341879)) (node (lf 14832853149) (lf 108863060230186) (lf 14832853149) (lf 14832853149)) (lf 3211535)))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 1204359) (lf 1204359)) (node (lf 57727112224777) (lf 1080963977066709046) (lf 57727112224777) (lf 57727112224777)) (node (lf 401441) (lf 945830695518486536) (lf 401441) (lf 401441)) (node (lf 14967070927) (lf 13288407110) (lf 14967070927) (lf 14967070927))) (node (node (lf 42334217707533) (lf 3277139) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403519221927) (lf 8855121781696298680336) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027432139) (lf 7453250294686092181516) (lf 14027432139) (lf 14027432139)) (node (lf 62129722466349) (lf 9003083054849314373668) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7674638256168252850312) (lf 734173610343907344) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 93091568025198314593222676) (lf 74773770280968) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1522266157846528083) (lf 6567806580245934718990) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1135043461982617780) (lf 891810590002561074) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 990879889489035404) (lf 1080953531370700830) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 67624193450027) (lf 639585920856735752) (lf 67624193450027) (lf 67624193450027)) (node (lf 16711885015) (lf 765693307493105684) (lf 16711885015) (lf 16711885015)) (lf 2089087))) (node (node (node (lf 4765048839) (lf 3260715) (lf 4765048839) (lf 4765048839)) (node (lf 828759099802157192) (lf 963880282359513160) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 47834058006599) (lf 6272532573176966791180) (lf 47834058006599) (lf 47834058006599)) (node (lf 729121) (lf 135254024044626) (lf 729121) (lf 729121))) (node (node (lf 774704907479523466) (lf 3473761) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1450033) (lf 5829873772398985314328) (lf 1450033) (lf 1450033)) (node (lf 100948774286038799349235726) (lf 909804097791148044) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735727) (lf 909818391442309158) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46732801122309) (lf 1144003925214478352) (lf 46732801122309) (lf 46732801122309)) (node (lf 9002857884217955877012) (lf 13556596769) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832804051) (lf 8781541969884674048014) (lf 14832804051) (lf 14832804051)) (node (lf 9372063017957968363702) (lf 1125997771565629490) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 270361) (lf 1116985077504344104) (lf 270361) (lf 270361)) (node (lf 1126004372998078634) (lf 97865662087176) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12765696389844770185298) (lf 945837292856688660) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 9445881521099197104318))) (node (node (node (lf 79790579942186610048679940) (lf 3391803) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1417261) (lf 1117005968225271886) (lf 1417261) (lf 1417261)) (node (lf 57730333745223) (lf 7453151215494289850380) (lf 57730333745223) (lf 57730333745223)) (node (lf 133056612319394) (lf 137455463252086) (lf 133056612319394) (lf 133056612319394))) (node (node (lf 96217938927759) (lf 3539313) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879686289) (lf 6641539518842936737816) (lf 11879686289) (lf 11879686289)) (node (lf 122609439662223) (lf 7748299121773691174926) (lf 122609439662223) (lf 122609439662223)) (node (lf 111225898279994892218925104) (lf 7305712387385840779306) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14429708441) (lf 1116982327987077144) (lf 14429708441) (lf 14429708441)) (node (lf 135801968418983) (lf 909835981346619425) (lf 135801968418983) (lf 135801968418983)) (node (lf 52232641470535) (lf 1098956382189486094) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153058410180837560) (lf 1071965570348187718) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 810742502202319010) (lf 1144008874291871788) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12685058221) (lf 738665112927502344) (lf 12685058221) (lf 12685058221)) (node (lf 6241869901) (lf 134151425392676) (lf 6241869901) (lf 6241869901)) (lf 3318163))) (node (node (node (lf 1006739467) (lf 3424585) (lf 1006739467) (lf 1006739467)) (node (lf 792728653582860428) (lf 1135026963804553306) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1486237360290619402) (lf 130851279847436) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 7584161833) (lf 7305712384087305895972) (lf 7584161833) (lf 7584161833))) (node (node (lf 82209907429036952849072140) (lf 3375485) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 6863008549520194945170) (lf 7895918118056491204636) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7583965257) (lf 135249460641806) (lf 7583965257) (lf 7583965257)) (node (lf 9224480056519836713138) (lf 945849387216158762) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573028833030774792) (lf 1080953531236483100) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8120639529) (lf 6124949611188743929864) (lf 8120639529) (lf 8120639529)) (node (lf 16577716439) (lf 134150351650836) (lf 16577716439) (lf 16577716439)) (node (lf 9372081034555501002938) (lf 1071972167417954386) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 127005875364007) (lf 918833290969448500) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819325111) (lf 9002776794681489833992) (lf 12819325111) (lf 12819325111)) (node (lf 16980353229) (lf 11409391658) (lf 16980353229) (lf 16980353229)) (lf 3408145)))) (node (node (node (node (lf 1335443) (lf 3490079) (lf 1335443) (lf 1335443)) (node (lf 97318121824421) (lf 900822190994817082) (lf 97318121824421) (lf 97318121824421)) (node (lf 1564849) (lf 1071931485487693832) (lf 1564849) (lf 1564849)) (node (lf 17114587351) (lf 135253218738246) (lf 17114587351) (lf 17114587351))) (node (node (lf 81000834017446539126980612) (lf 3424597) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384971431) (lf 6346391609265000529936) (lf 131403384971431) (lf 131403384971431)) (node (lf 121509793849485) (lf 8781415867995595816972) (lf 121509793849485) (lf 121509793849485)) (node (lf 68726792233005) (lf 7748398214159633039398) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5570207763) (lf 810737552788455440) (lf 5570207763) (lf 5570207763)) (node (lf 134702322573477) (lf 738668406630522894) (lf 134702322573477) (lf 134702322573477)) (node (lf 120410953392339) (lf 765690008958222350) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440148023) (lf 909824988512075826) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1302559) (lf 774711505823563816) (lf 1302559) (lf 1302559)) (node (lf 11585104751533025091626) (lf 6051198663690790535176) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14564368537) (lf 7453286327881157722132) (lf 14564368537) (lf 14564368537)) (lf 115457138711704186097745982))) (node (node (node (lf 13355786375) (lf 3506477) (lf 13355786375) (lf 13355786375)) (node (lf 1342097980676988938) (lf 1135017068199903304) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1468220762355195910) (lf 639588119879991308) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1827033) (lf 16375513192) (lf 1827033) (lf 1827033))) (node (node (lf 918828892453732493) (lf 3342701) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7583703087) (lf 6641530511643681980440) (lf 7583703087) (lf 7583703087)) (node (lf 131405666967755) (lf 1107962482066784268) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773255855) (lf 8781596026274342125606) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 117108525670547) (lf 774708756306296856) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638307680295) (lf 1319020) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295916693) (lf 909805197302775822) (lf 14295916693) (lf 14295916693)) (node (lf 9372058511608756486326) (lf 1125997771565662258) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1319065) (lf 810742501865848876) (lf 1319065) (lf 1319065)) (node (lf 4094124061) (lf 9127690248) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139083) (lf 1107966880113295380) (lf 138003542139083) (lf 138003542139083)) (lf 1056889))) (node (node (node (lf 92918464454791) (lf 3375425) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926403964965) (lf 981901277938794580) (lf 59926403964965) (lf 59926403964965)) (node (lf 12101532535098593320968) (lf 8781316788803793485836) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 958573) (lf 747687705345048612) (lf 958573) (lf 958573))) (node (node (lf 113810124955787) (lf 3309943) (lf 113810124955787) (lf 113810124955787)) (node (lf 16174686353) (lf 7822131139562495524888) (lf 16174686353) (lf 16174686353)) (node (lf 8191291231262545068174) (lf 9224038647673139658766) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153054011731607728) (lf 8781451913285289263146) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14429905043) (lf 756694358065217564) (lf 14429905043) (lf 14429905043)) (node (lf 16577454263) (lf 111057922768929) (lf 16577454263) (lf 16577454263)) (node (lf 12618104422856315822150) (lf 9224443971639603740686) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 68727731871803) (lf 9076743951245441122378) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1368103) (lf 900815593925050414) (lf 1368103) (lf 1368103)) (node (lf 16980091053) (lf 6567788562548890320904) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 115459861659686) (lf 8389369941) (lf 8389369941)) (lf 3482023))) (node (node (node (lf 5033287691) (lf 3244363) (lf 5033287691) (lf 5033287691)) (node (lf 1433647) (lf 1144046257687216240) (lf 1433647) (lf 1433647)) (node (lf 129207314800843) (lf 6567779557548658819084) (lf 129207314800843) (lf 129207314800843)) (node (lf 66527500509225) (lf 801730900873592868) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 97316511015053) (lf 3473789) (lf 97316511015053) (lf 97316511015053)) (node (lf 8929061901273685835922) (lf 6862963500321660567580) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14027448521) (lf 6567779558648170446862) (lf 14027448521) (lf 14027448521)) (node (lf 66528305913909) (lf 1098971775352242218) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14563877013) (lf 756694358199435294) (lf 14563877013) (lf 14563877013)) (node (lf 12416639129) (lf 7453115184498247565320) (lf 12416639129) (lf 12416639129)) (node (lf 5973401685) (lf 6272631656766815633428) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 1099009158747635816) (lf 2072701) (lf 2072701))) (node (node (lf 8486285992611741450374) (lf 981883685752750132) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819292335) (lf 801715507442368520) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 137450362978346) (lf 1826911) (lf 1826911)) (lf 3522833))))) (node (node (node (node (node (lf 90117) (lf 3490073) (lf 90117) (lf 90117)) (node (lf 31338833174565) (lf 837769597188259894) (lf 31338833174565) (lf 31338833174565)) (node (lf 17114325151) (lf 7748524298456525225992) (lf 17114325151) (lf 17114325151)) (node (lf 6376054863) (lf 11946262578) (lf 6376054863) (lf 6376054863))) (node (node (lf 11476787339) (lf 3490125) (lf 11476787339) (lf 11476787339)) (node (lf 25841409253391) (lf 5829855753602429288464) (lf 25841409253391) (lf 25841409253391)) (node (lf 1053962173398212746) (lf 9002749775282748817420) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16846250155) (lf 9076707901557701165092) (lf 16846250155) (lf 16846250155))) (node (node (lf 97316510998665) (lf 3408255) (lf 97316510998665) (lf 97316510998665)) (node (lf 64325524299827) (lf 7527055295275178770462) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027432081) (lf 8781388847497343172622) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028021) (lf 1107978974741233706) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10478164998020239958036) (lf 837759151492251678) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 12416524441) (lf 9002641686692668473352) (lf 12416524441) (lf 12416524441)) (node (lf 8120901717) (lf 738671709997269012) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792886373586534460) (lf 1108016358136594540) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2483134469) (lf 3309863) (lf 2483134469) (lf 2483134469)) (node (lf 97318121808009) (lf 981886984287633466) (lf 97318121808009) (lf 97318121808009)) (node (lf 9445588753034933305504) (lf 1107960283043561480) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778333) (lf 134153975529546) (lf 778333) (lf 778333))) (node (node (lf 95118293049483) (lf 3539287) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384938639) (lf 7600770206279531741200) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523139655) (lf 8781451896792614846476) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129856700463) (lf 8781451911086266007590) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1728659) (lf 927831143100301328) (lf 1728659) (lf 1728659)) (node (lf 134702859460773) (lf 9933168660) (lf 134702859460773) (lf 134702859460773)) (node (lf 1089990970954113170) (lf 7305712371992677990414) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 140204444672231) (lf 945853785531105330) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14966579343) (lf 900812295390167080) (lf 14966579343) (lf 14966579343)) (node (lf 138001528610987) (lf 666607518889443336) (lf 138001528610987) (lf 138001528610987)) (node (lf 1794139) (lf 7748524305053594992660) (lf 1794139) (lf 1794139)) (lf 140204578824415))) (node (node (node (lf 1630343) (lf 3277107) (lf 1630343) (lf 1630343)) (node (lf 129204361732267) (lf 1080976071694614604) (lf 129204361732267) (lf 129204361732267)) (node (lf 118210990497927) (lf 9224011624975863758860) (lf 118210990497927) (lf 118210990497927)) (node (lf 9445732885817342951584) (lf 16509747308) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 43433863667727) (lf 3342703) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583703081) (lf 7895909108658213191704) (lf 7583703081) (lf 7583703081)) (node (lf 122609439695047) (lf 1125976880844734476) (lf 122609439695047) (lf 122609439695047)) (node (lf 9372026984762097385646) (lf 1125991174495862822) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 810733705035423890) (lf 900809545872900120) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12416639143) (lf 945846087204503585) (lf 12416639143) (lf 12416639143)) (node (lf 16443482325) (lf 9076743918260092289038) (lf 16443482325) (lf 16443482325)) (node (lf 136905775554777) (lf 945864780378947654) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1466531) (lf 927836092177694764) (lf 1466531) (lf 1466531)) (node (lf 4094009373) (lf 6125057697579801018376) (lf 4094009373) (lf 4094009373)) (node (lf 999920078253867210) (lf 9224443974938138624020) (lf 999920078253867210) (lf 999920078253867210)) (lf 2105585))) (node (node (node (lf 110512261243017) (lf 3522881) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390292645) (lf 981902377450422358) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270217) (lf 91268860657676) (lf 14564270217) (lf 14564270217)) (node (lf 16040911015) (lf 7305676355290286866468) (lf 16040911015) (lf 16040911015))) (node (node (lf 7600842263877932630150) (lf 3473785) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1378133375436881971) (lf 9371657641756916432920) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1712209) (lf 108861181181966) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 891806191956049962) (lf 16443662515) (lf 16443662515))) (node (node (lf 963870386017157254) (lf 837759151358033948) (lf 963870386017157254) (lf 963870386017157254)) (node (lf 3825655849) (lf 1098993765584617505) (lf 3825655849) (lf 3825655849)) (node (lf 16577667287) (lf 93468420816916) (lf 16577667287) (lf 16577667287)) (node (lf 140204713140411) (lf 1098989367538319434) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1324087980348203014) (lf 1080959579020197934) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 8523341883) (lf 747672312182259720) (lf 8523341883) (lf 8523341883)) (node (lf 14832853205) (lf 135251071254566) (lf 14832853205) (lf 14832853205)) (lf 3178765)))) (node (node (node (node (lf 155659) (lf 3473693) (lf 155659) (lf 155659)) (node (lf 31338833174537) (lf 954863187500105782) (lf 31338833174537) (lf 31338833174537)) (node (lf 499745) (lf 7748542312855034740744) (lf 499745) (lf 499745)) (node (lf 6375989279) (lf 137450899849266) (lf 6375989279) (lf 6375989279))) (node (node (lf 1155085) (lf 3539279) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122137102) (lf 7526956208386795044880) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59928551710733) (lf 747674511205515276) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584194605) (lf 1098968476817358884) (lf 7584194605) (lf 7584194605))) (node (node (lf 6493974569610265067656) (lf 3539327) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 64324987297813) (lf 630578723279699976) (lf 64324987297813) (lf 64324987297813)) (node (lf 8855378520966094717072) (lf 747675610448707598) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1135043461982863540) (lf 9076897056040585953322) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 121506572181645) (lf 954852741804097566) (lf 121506572181645) (lf 121506572181645)) (node (lf 1531963) (lf 6051171642093026263048) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 747678909252026388) (lf 8120901657) (lf 8120901657)) (lf 9445872513900345000124))) (node (node (node (lf 4764803079) (lf 3522857) (lf 4764803079) (lf 4764803079)) (node (lf 792726454291169416) (lf 1144016570873266234) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1736904) (lf 78074720927756) (lf 1736904) (lf 1736904)) (node (lf 778273) (lf 14093746258) (lf 778273) (lf 778273))) (node (node (lf 112710479126669) (lf 3375457) (lf 112710479126669) (lf 112710479126669)) (node (lf 8781442908838841073806) (lf 8855148803294062952464) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232104534031) (lf 8781541968785162420236) (lf 52232104534031) (lf 52232104534031)) (node (lf 132507192090831) (lf 891803992932794406) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46731190542357) (lf 1080953530431176720) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 11946434610) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262711230484) (lf 8781451897892126474254) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 140204310323383) (lf 1071954575231877170) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1318945) (lf 963862690173468712) (lf 1318945) (lf 1318945)) (node (lf 1126004373065261234) (lf 9224038644374604775432) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 52232909905995) (lf 7748542319452104507412) (lf 52232909905995) (lf 52232909905995)) (lf 140204310257855))) (node (node (node (lf 40133852274697) (lf 3424565) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633859947400709554314) (lf 963883580894396494) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035945575462789254) (lf 6272559594774731063308) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1990891) (lf 137454926381166) (lf 1990891) (lf 1990891))) (node (node (lf 87420906365067) (lf 3457393) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879702673) (lf 6198817661073102192664) (lf 11879702673) (lf 11879702673)) (node (lf 122609439694991) (lf 9224470992137856385036) (lf 122609439694991) (lf 122609439694991)) (node (lf 111225898279995991999184944) (lf 1125991174495895590) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 954862087519273109) (lf 963859940656201752) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12819292339) (lf 91266444738593) (lf 12819292339) (lf 12819292339)) (node (lf 9003002018649834406036) (lf 1107963581578412046) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153058410315284696) (lf 1098987168515031110) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3557138469) (lf 1080958479508570156) (lf 3557138469) (lf 3557138469)) (node (lf 12685107373) (lf 7453223270889304653832) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967331868874) (lf 115459727441956) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3227907))) (node (node (node (lf 900812294652502150) (lf 3260743) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 103915460010125) (lf 1144031964036055126) (lf 103915460010125) (lf 103915460010125)) (node (lf 1486237360290627659) (lf 115458116829196) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1108016365720617126) (lf 9002776810074652622884) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 102816619602099) (lf 6420178592157042720796) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436465169) (lf 9530343438) (lf 5436465169) (lf 5436465169)) (node (lf 16846315731) (lf 909820590465564714) (lf 16846315731) (lf 16846315731))) (node (node (lf 48929945329673) (lf 954852741669879836) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825639449) (lf 137447141638177) (lf 3825639449) (lf 3825639449)) (node (lf 16577650899) (lf 9932963860) (lf 16577650899) (lf 16577650899)) (node (lf 140204578660539) (lf 1098993765584797778) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 127005875314855) (lf 819754099167117364) (lf 127005875314855) (lf 127005875314855)) (node (lf 4228243487) (lf 765686710423339016) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 111062083518506) (lf 14832804045) (lf 14832804045)) (lf 3244303)))) (node (node (node (node (lf 1335431) (lf 3408159) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678582308) (lf 1116992774085738550) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 96718788214909369626001440) (lf 945830695786921992) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587355) (lf 13288439878) (lf 17114587355) (lf 17114587355))) (node (node (lf 42333143932933) (lf 3293523) (lf 42333143932933) (lf 42333143932933)) (node (lf 131403519221903) (lf 9297843639466133225488) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082829) (lf 7748398199865981878284) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501005) (lf 9076870031144286797860) (lf 8389501005) (lf 8389501005))) (node (node (lf 7674638256168252833928) (lf 756694357259911184) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101716973740197) (lf 639588115115261964) (lf 101716973740197) (lf 101716973740197)) (node (lf 1522263958689046546) (lf 7305676343195658960910) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 2023543) (lf 8781541989675883348018) (lf 2023543) (lf 2023543))) (node (node (lf 990895282853224596) (lf 1116982328389730334) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 67623924949035) (lf 639585921125171208) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564384921) (lf 765693307761541140) (lf 14564384921) (lf 14564384921)) (lf 69827243729007))) (node (node (node (lf 9597689991) (lf 3309867) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 981894680869027912) (lf 1400875) (lf 1400875)) (node (lf 47834057990151) (lf 6567680478356856487948) (lf 47834057990151) (lf 47834057990151)) (node (lf 663585) (lf 137453047332946) (lf 663585) (lf 663585))) (node (node (lf 918820095555379338) (lf 3490145) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3288719405) (lf 6198808653873847435288) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644900102929465358) (lf 945832894541742092) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507191861423) (lf 8781559997477323096102) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 86321931657363) (lf 734172511369134104) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424645268) (lf 852001) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134705007206611) (lf 9002902898769591320590) (lf 134705007206611) (lf 134705007206611)) (node (lf 9372063017957968232630) (lf 1071954575231909938) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 270353) (lf 1134999476013858856) (lf 270353) (lf 270353)) (node (lf 1548349) (lf 108860778528776) (lf 1548349) (lf 1548349)) (node (lf 12765696389844770185290) (lf 9002956945263654748180) (lf 12765696389844770185290) (lf 12765696389844770185290)) (lf 9445881518900173848766))) (node (node (node (lf 79791760605864921497911300) (lf 3506491) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131685) (lf 1135020366734786638) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166964745) (lf 7748299120674179547148) (lf 48933166964745) (lf 48933166964745)) (node (lf 893033) (lf 6272640672762163413028) (lf 893033) (lf 893033))) (node (node (lf 113810124972175) (lf 3211639) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686381) (lf 6862900447727854010392) (lf 16174686381) (lf 16174686381)) (node (lf 131405532684431) (lf 666610817155891214) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507191877809) (lf 7453286339975785627690) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14429905049) (lf 1134996726496591896) (lf 14429905049) (lf 14429905049)) (node (lf 16577388723) (lf 108858899480609) (lf 16577388723) (lf 16577388723)) (node (lf 65426781003847) (lf 1107963581578444814) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 9076870049835984470086) (lf 2056315) (lf 2056315))) (node (node (lf 94569275629730) (lf 810743601377476654) (lf 94569275629730) (lf 94569275629730)) (node (lf 12685058205) (lf 8781388844198808289288) (lf 12685058205) (lf 12685058205)) (node (lf 8389369947) (lf 137449960325156) (lf 8389369947) (lf 8389369947)) (lf 3326211))) (node (node (node (lf 2885787659) (lf 3490121) (lf 2885787659) (lf 2885787659)) (node (lf 846773498580123788) (lf 1144034163059310682) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 120410416455883) (lf 134149814779916) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642313) (lf 7453286336677250744356) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 82209907429036952849072136) (lf 3391869) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8929061901273753084066) (lf 8855148809891132719132) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5436416017) (lf 137448483930126) (lf 5436416017) (lf 5436416017)) (node (lf 2007157) (lf 945849387484594218) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252200188107194376) (lf 1116982328255512604) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8120639513) (lf 6272523563778688778248) (lf 8120639513) (lf 8120639513)) (node (lf 16577650887) (lf 135249863294996) (lf 16577650887) (lf 16577650887)) (node (lf 9372081034554964132026) (lf 1108000964973789266) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 127005875298439) (lf 927840490224205876) (lf 127005875298439) (lf 127005875298439)) (node (lf 12819325103) (lf 9076563770976462258184) (lf 12819325103) (lf 12819325103)) (node (lf 14832738461) (lf 130853293113386) (lf 14832738461) (lf 14832738461)) (lf 3440913)))) (node (node (node (node (lf 89070240874630) (lf 3522847) (lf 89070240874630) (lf 89070240874630)) (node (lf 101716168335525) (lf 918836589504331834) (lf 101716168335525) (lf 101716168335525)) (node (lf 1548473) (lf 1098953083654569992) (lf 1548473) (lf 1548473)) (node (lf 14967038111) (lf 137452242026566) (lf 14967038111) (lf 14967038111))) (node (node (lf 81000834017453136196747268) (lf 3359063) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 105015105904783) (lf 6420178585559972954128) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027432077) (lf 9002776796880513089548) (lf 14027432077) (lf 14027432077)) (node (lf 13429788193594314162220) (lf 765703203097755686) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 5570453523) (lf 819744752043212816) (lf 5570453523) (lf 5570453523)) (node (lf 101716973625493) (lf 78072305164302) (lf 101716973625493) (lf 101716973625493)) (node (lf 1089990970954121427) (lf 765690009226657806) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 69826975031351) (lf 8781560004074392862770) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1288063580436160526) (lf 783718705078321192) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 103916399648939) (lf 6124985639985762959368) (lf 103916399648939) (lf 103916399648939)) (node (lf 16711885001) (lf 7748434233061047418900) (lf 16711885001) (lf 16711885001)) (lf 115457138711701987074490430))) (node (node (node (lf 1171591) (lf 3457327) (lf 1171591) (lf 1171591)) (node (lf 1342104577746755594) (lf 1144024267454660680) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 1468220762757849094) (lf 639588120148426764) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1827025) (lf 16509747304) (lf 1827025) (lf 1827025))) (node (node (lf 1171471) (lf 3211631) (lf 1171471) (lf 1171471)) (node (lf 3288703017) (lf 6862891440528599253016) (lf 3288703017) (lf 3288703017)) (node (lf 114912858300559) (lf 1125976880844701708) (lf 114912858300559) (lf 114912858300559)) (node (lf 9372026984762366017742) (lf 91266713714726) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 99516339658901) (lf 783715955561054232) (lf 99516339658901) (lf 99516339658901)) (node (lf 65425170161715) (lf 2105452) (lf 65425170161715) (lf 65425170161715)) (node (lf 134704470319253) (lf 8781559984283183562766) (lf 134704470319253) (lf 134704470319253)) (node (lf 2039929) (lf 9003083062545895768114) (lf 2039929) (lf 2039929))) (node (node (lf 1319057) (lf 819749701120606252) (lf 1319057) (lf 1319057)) (node (lf 8389107771) (lf 130851011411976) (lf 8389107771) (lf 8389107771)) (node (lf 122610245066955) (lf 1098959680724369428) (lf 122610245066955) (lf 122610245066955)) (lf 1056881))) (node (node (node (lf 110511187370119) (lf 3408193) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403964941) (lf 1080980469741125716) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027399367) (lf 9002677717688710758412) (lf 14027399367) (lf 14027399367)) (node (lf 892965) (lf 8781397866791225835556) (lf 892965) (lf 892965))) (node (node (lf 113811198697611) (lf 3375481) (lf 113811198697611) (lf 113811198697611)) (node (lf 8855234388183685070992) (lf 8043492068447412797464) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8781587041621250719886) (lf 90169483231246) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140753663295664) (lf 9002812842170206535722) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 14429905055) (lf 774708756574732316) (lf 14429905055) (lf 14429905055)) (node (lf 16577388711) (lf 1071967769371164705) (lf 16577388711) (lf 16577388711)) (node (lf 119311441748167) (lf 9076897040647423164430) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827243499579) (lf 111057923014730) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 30239724216359) (lf 918829992434565166) (lf 30239724216359) (lf 30239724216359)) (node (lf 16980091037) (lf 7305658325498614562824) (lf 16980091037) (lf 16980091037)) (node (lf 6241820701) (lf 11140923430) (lf 6241820701) (lf 6241820701)) (lf 3514795))) (node (node (node (lf 5033517067) (lf 3260747) (lf 5033517067) (lf 5033517067)) (node (lf 26941189349415) (lf 1135043456478969976) (lf 26941189349415) (lf 26941189349415)) (node (lf 1053962173398221003) (lf 7305649320498383061004) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16846282987) (lf 9076599815166644076580) (lf 16846282987) (lf 16846282987))) (node (node (lf 114908697059469) (lf 3506557) (lf 114908697059469) (lf 114908697059469)) (node (lf 1482805) (lf 9297933718055750565916) (lf 1482805) (lf 1482805)) (node (lf 16174948559) (lf 7305649321597894688782) (lf 16174948559) (lf 16174948559)) (node (lf 8389566549) (lf 1107978974741200938) (lf 8389566549) (lf 8389566549))) (node (node (lf 14563877001) (lf 774708756708950046) (lf 14563877001) (lf 14563877001)) (node (lf 16711622839) (lf 7748263089678137262088) (lf 16711622839) (lf 16711622839)) (node (lf 5973401673) (lf 7305649324896429572116) (lf 5973401673) (lf 5973401673)) (node (lf 68727732084845) (lf 1108016358136594536) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8486322021408760414342) (lf 1080962877555081268) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819292319) (lf 801715507710803976) (lf 12819292319) (lf 12819292319)) (node (lf 6376087639) (lf 108863597101106) (lf 6376087639) (lf 6376087639)) (lf 3375385))))) (node (node (node (node (node (lf 155653) (lf 3522841) (lf 155653) (lf 155653)) (node (lf 22542605918217) (lf 900819991971561526) (lf 22542605918217) (lf 22542605918217)) (node (lf 9371806279240076607646) (lf 891787499989942280) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523604055) (lf 130853829984306) (lf 8523604055) (lf 8523604055))) (node (node (lf 13624270987) (lf 3359055) (lf 13624270987) (lf 13624270987)) (node (lf 61026049810471) (lf 6346364587667236257808) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 9224110704167666089996) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 9002956954059747770404) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697043081) (lf 3441023) (lf 114908697043081) (lf 114908697043081)) (node (lf 29140480991253) (lf 9297942726354516951070) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948553) (lf 6567788565847425204238) (lf 16174948553) (lf 16174948553)) (node (lf 136905641074869) (lf 1125993373519151146) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10478164998020239958028) (lf 900809546275553310) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 16711622825) (lf 9076428662987640897544) (lf 16711622825) (lf 16711622825)) (node (lf 5973385241) (lf 9002749779680795328532) (lf 5973385241) (lf 5973385241)) (node (lf 139105067245789) (lf 1126034055449444460) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1105927) (lf 3326247) (lf 1105927) (lf 1105927)) (node (lf 101716168319113) (lf 1080966176089964602) (lf 101716168319113) (lf 101716168319113)) (node (lf 14295867593) (lf 9003083039456151584776) (lf 14295867593) (lf 14295867593)) (node (lf 778329) (lf 135253487173706) (lf 778329) (lf 778329))) (node (node (lf 112710479093899) (lf 3391835) (lf 112710479093899) (lf 112710479093899)) (node (lf 131404458745999) (lf 7822131135164449013776) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232104534087) (lf 9002812825677532119052) (lf 52232104534087) (lf 52232104534087)) (node (lf 69826438094895) (lf 9002812839971183280166) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14161436819) (lf 954852740864573456) (lf 14161436819) (lf 14161436819)) (node (lf 134702859460757) (lf 11006148641) (lf 134702859460757) (lf 134702859460757)) (node (lf 1744981) (lf 7453286324582622838798) (lf 1744981) (lf 1744981)) (node (lf 140204444672215) (lf 8781596032871411892274) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14966841503) (lf 918826693899681832) (lf 14966841503) (lf 14966841503)) (node (lf 138001260109995) (lf 8781316786604770230280) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398278219) (lf 9002902902068126203924) (lf 51133398278219) (lf 51133398278219)) (lf 140204578824383))) (node (node (node (lf 13356032135) (lf 3309875) (lf 13356032135) (lf 13356032135)) (node (lf 129204361715851) (lf 1117004868713644108) (lf 129204361715851) (lf 129204361715851)) (node (lf 1035945575865450695) (lf 81373255860236) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1925351) (lf 16778215532) (lf 1925351) (lf 1925351))) (node (node (lf 81605370651179753903570950) (lf 3375473) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 7583703057) (lf 8043483061248158040088) (lf 7583703057) (lf 7583703057)) (node (lf 131405532717255) (lf 9003083041655174840332) (lf 131405532717255) (lf 131405532717255)) (node (lf 9372022478413690945710) (lf 1071947978162143270) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 954848893111279762) (lf 918823944382414872) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 135802102669479) (lf 90167201529889) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803989) (lf 78072574181390) (lf 14832803989) (lf 14832803989)) (node (lf 136905775554745) (lf 945864780647383110) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1351717) (lf 954857689941966892) (lf 1351717) (lf 1351717)) (node (lf 8389107757) (lf 6272631650169745866760) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967399051474) (lf 93469494558756) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3162371))) (node (node (node (lf 756688309946753158) (lf 3547567) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 103915460059301) (lf 1080981569252753494) (lf 103915460059301) (lf 103915460059301)) (node (lf 972891882211819656) (lf 93467883945996) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16577781959) (lf 7748398213060121411620) (lf 16577781959) (lf 16577781959))) (node (node (lf 7600842271574581174410) (lf 3506553) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1378131176279400466) (lf 7822176175558769311768) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 5436465229) (lf 111060204470286) (lf 5436465229) (lf 5436465229)) (node (lf 16846348531) (lf 8781541985277836836906) (lf 16846348531) (lf 16846348531))) (node (node (lf 963870386419859590) (lf 900809546141335580) (lf 963870386419859590) (lf 963870386419859590)) (node (lf 3825655833) (lf 1126015363751493665) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631495) (lf 97866467393556) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067032763) (lf 1107996566927278154) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 100617059377319) (lf 1116988376039227438) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228309039) (lf 8781397851398063046664) (lf 4228309039) (lf 4228309039)) (node (lf 14832853197) (lf 137450094542886) (lf 14832853197) (lf 14832853197)) (lf 3244301)))) (node (node (node (node (lf 1161938600137375748) (lf 3490077) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 57727112241161) (lf 963870386754863158) (lf 57727112241161) (lf 57727112241161)) (node (lf 466977) (lf 909801898499457032) (lf 466977) (lf 466977)) (node (lf 8523603999) (lf 111063962566726) (lf 8523603999) (lf 8523603999))) (node (node (lf 24740957921293) (lf 3195219) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318524510351) (lf 7600743184681767469072) (lf 97318524510351) (lf 97318524510351)) (node (lf 12249124504285802504266) (lf 8781397853597086302220) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 68727060930637) (lf 1107975676206317604) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7674566190327676371080) (lf 734170311808974864) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93091568025198314593337380) (lf 738665108095639560) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 747675610717143054) (lf 1728595) (lf 1728595)) (node (lf 1117027414004367540) (lf 7453376416366379712562) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 121508719730837) (lf 963859941058854942) (lf 121508719730837) (lf 121508719730837)) (node (lf 33539064487979) (lf 6124958618387998687240) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564384981) (lf 9002758786880050085908) (lf 14564384981) (lf 14564384981)) (lf 1153060609606779068))) (node (node (node (lf 2617368583) (lf 3195179) (lf 2617368583) (lf 2617368583)) (node (lf 828755251310133384) (lf 918844286085726280) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1736908) (lf 6051171644292049518604) (lf 1736908) (lf 1736908)) (node (lf 761945) (lf 130855977467986) (lf 761945) (lf 761945))) (node (node (lf 112711552868493) (lf 3408225) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651726) (lf 9297870661063897497616) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61028197556239) (lf 9224263826554996965388) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192058063) (lf 8781541983078813581350) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 46732801155093) (lf 1116982327450206224) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 13288128545) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564368595) (lf 891790798524825614) (lf 14564368595) (lf 14564368595)) (node (lf 140204310192311) (lf 1098976173398753330) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 270367) (lf 981877088682983464) (lf 270367) (lf 270367)) (node (lf 1126004373065261226) (lf 91268592222216) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 67626341195859) (lf 8781559987581718446100) (lf 67626341195859) (lf 67626341195859)) (lf 9445881521099734106334))) (node (node (node (lf 40134926016521) (lf 3359031) (lf 40134926016521) (lf 40134926016521)) (node (lf 8633913990596238000266) (lf 981897979403911246) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1035945575865442438) (lf 6567707499954620760076) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1925283) (lf 135256305746036) (lf 1925283) (lf 1925283))) (node (node (lf 96216999387275) (lf 3482023) (lf 96216999387275) (lf 96216999387275)) (node (lf 16174686383) (lf 6346391613663047041048) (lf 16174686383) (lf 16174686383)) (node (lf 131405532717199) (lf 81373390077966) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279995991998988336) (lf 9003083055948826001446) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12282175635) (lf 981874339165716504) (lf 12282175635) (lf 12282175635)) (node (lf 135802505322675) (lf 1107983372787269665) (lf 135802505322675) (lf 135802505322675)) (node (lf 1761367) (lf 1125977980356329486) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812229816) (lf 1107994367903989830) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3020201989) (lf 1116987276527599660) (lf 3020201989) (lf 3020201989)) (node (lf 12685107357) (lf 7748371176069194350600) (lf 12685107357) (lf 12685107357)) (node (lf 1810525) (lf 11006705700) (lf 1810525) (lf 1810525)) (lf 3260675))) (node (node (node (lf 900812294652559497) (lf 3293511) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 6936768500368374268044) (lf 1080983768276009050) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1486230763086635018) (lf 9396092940) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 8121098345) (lf 9076563786369625047076) (lf 8121098345) (lf 8121098345))) (node (node (lf 9346855575561) (lf 3244411) (lf 9346855575561) (lf 9346855575561)) (node (lf 133602810945683) (lf 7379409283991684235292) (lf 133602810945683) (lf 133602810945683)) (node (lf 7583965261) (lf 130851414065166) (lf 7583965261) (lf 7583965261)) (node (lf 16846315699) (lf 8781559999676346351658) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330428900450345582600) (lf 963859940924637212) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8120639541) (lf 1126030756914511905) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068487) (lf 9932996628) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372081034555501134042) (lf 1108000964973756498) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 127004935774343) (lf 837768497676632116) (lf 127004935774343) (lf 127004935774343)) (node (lf 8523341871) (lf 765686710691774472) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 115460130095146) (lf 16980353237) (lf 16980353237)) (lf 3293455)))) (node (node (node (node (lf 1204363) (lf 3440927) (lf 1204363) (lf 1204363)) (node (lf 89464347826477860678582280) (lf 1135007172595253302) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1564861) (lf 8781596009781667708936) (lf 1564861) (lf 1564861)) (node (lf 14967070879) (lf 130855172161606) (lf 14967070879) (lf 14967070879))) (node (node (lf 42334217805837) (lf 3342675) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015105904807) (lf 5829873768000938803216) (lf 105015105904807) (lf 105015105904807)) (node (lf 14832738507) (lf 765688909446594572) (lf 14832738507) (lf 14832738507)) (node (lf 8389500973) (lf 9224471005331995918372) (lf 8389500973) (lf 8389500973))) (node (node (lf 1204243) (lf 774708755769425936) (lf 1204243) (lf 1204243)) (node (lf 103915996995749) (lf 666609719321985036) (lf 103915996995749) (lf 103915996995749)) (node (lf 1522266157712302098) (lf 7453250295785603809294) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 69827109511255) (lf 7748542335944778924082) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 990895282853224588) (lf 1134996726899245086) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 94905178124558541550665770) (lf 9002650693891923230728) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564368585) (lf 9002776801278559600660) (lf 14564368585) (lf 14564368585)) (lf 115457138711704186634747998))) (node (node (node (lf 1122439) (lf 3326251) (lf 1122439) (lf 1122439)) (node (lf 32438747504683) (lf 1080973872671359048) (lf 32438747504683) (lf 32438747504683)) (node (lf 1468220762757857351) (lf 7305550241306580729868) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 106390194915959185433296928) (lf 884840) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 918828891648401546) (lf 3514795) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288719401) (lf 6346382606463792283672) (lf 3288719401) (lf 3288719401)) (node (lf 100949364644900102929432590) (lf 945832894810177548) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773485263) (lf 945847188192903206) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117108257235091) (lf 734173610880778264) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 1319016) (lf 1499191) (lf 1499191)) (node (lf 121510330785941) (lf 9076689875064563744782) (lf 121510330785941) (lf 121510330785941)) (node (lf 9150697582724241866934) (lf 1098976173398786098) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1319071) (lf 1144006675268616232) (lf 1319071) (lf 1319071)) (node (lf 4094124085) (lf 115457848393736) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439179) (lf 1071938082557460500) (lf 121510733439179) (lf 121510733439179)) (lf 1056895))) (node (node (node (lf 79791760605869319544422404) (lf 3522875) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 33538124898341) (lf 1144027565989544014) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729259986953) (lf 666609717644263436) (lf 57729259986953) (lf 57729259986953)) (node (lf 958569) (lf 6567788577942053109796) (lf 958569) (lf 958569))) (node (node (lf 113811198713999) (lf 3252619) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879653521) (lf 7526983234382605828120) (lf 11879653521) (lf 11879653521)) (node (lf 131406606491791) (lf 666610817424326670) (lf 131406606491791) (lf 131406606491791)) (node (lf 140753663541456) (lf 801734199140040746) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 12282224787) (lf 1144003925751349272) (lf 12282224787) (lf 12282224787)) (node (lf 12819292327) (lf 1071965570347876385) (lf 12819292327) (lf 12819292327)) (node (lf 12617996333166656897094) (lf 9003083042754686468110) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 69827377979483) (lf 9224480031222948347974) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 98967322140834) (lf 819750800632234030) (lf 98967322140834) (lf 98967322140834)) (node (lf 16980091061) (lf 9002749773083725561864) (lf 16980091061) (lf 16980091061)) (node (lf 6241869853) (lf 97867675353126) (lf 6241869853) (lf 6241869853)) (lf 3350935))) (node (node (node (lf 5033271307) (lf 3539273) (lf 5033271307) (lf 5033271307)) (node (lf 846771849111306380) (lf 1117024659922944112) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 113813212455051) (lf 135249326424076) (lf 113813212455051) (lf 113813212455051)) (node (lf 66528037642281) (lf 7748434241857140441124) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 82209907429036952849055752) (lf 3416479) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8929043885775664726162) (lf 9150296715071022415900) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7583965201) (lf 6125057700878335901710) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867093) (lf 93465736970282) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10268876937) (lf 1134996726765027356) (lf 10268876937) (lf 10268876937)) (node (lf 12416639157) (lf 6567671468958578475016) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571270) (lf 137448886583316) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298289549712696230074) (lf 9076870056433054236754) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6715398561535624495238) (lf 954862087988478004) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819325087) (lf 7305712368694143107080) (lf 12819325087) (lf 12819325087)) (node (lf 16980353181) (lf 134151828045866) (lf 16980353181) (lf 16980353181)) (lf 3457297)))) (node (node (node (node (lf 872488965) (lf 3211559) (lf 872488965) (lf 872488965)) (node (lf 92919941079177) (lf 927843788759089210) (lf 92919941079177) (lf 92919941079177)) (node (lf 1548465) (lf 1107960283043528712) (lf 1548465) (lf 1548465)) (node (lf 17114587343) (lf 13556842570) (lf 17114587343) (lf 17114587343))) (node (node (lf 86321394720907) (lf 3408215) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384971407) (lf 6641539514444890226704) (lf 131403384971407) (lf 131403384971407)) (node (lf 14832738445) (lf 9224137725765430362124) (lf 14832738445) (lf 14832738445)) (node (lf 1957999) (lf 7305712385186817523750) (lf 1957999) (lf 1957999))) (node (node (lf 1220755) (lf 837759150552727568) (lf 1220755) (lf 1220755)) (node (lf 134702591025317) (lf 78072573599758) (lf 134702591025317) (lf 134702591025317)) (node (lf 981902380739747986) (lf 8781415869095107444750) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1684412239320891446) (lf 9002920932959310135346) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1288081174635479071) (lf 810740302842593320) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 138001394393259) (lf 6567707497755597504520) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564270233) (lf 801722104512135188) (lf 14564270233) (lf 14564270233)) (lf 140204578889967))) (node (node (node (lf 11208351879) (lf 3522863) (lf 11208351879) (lf 11208351879)) (node (lf 1342104577880973322) (lf 927853684363739212) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 118211393167559) (lf 8781289767206029213708) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810649) (lf 16778215528) (lf 1810649) (lf 1810649))) (node (node (lf 25840603766799) (lf 3244399) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288702993) (lf 7379400274593406222360) (lf 3288702993) (lf 3288702993)) (node (lf 131405666967751) (lf 1071933684510982156) (lf 131405666967751) (lf 131405666967751)) (node (lf 9372026984762366017710) (lf 1071947978162110502) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117108525703317) (lf 810737553325326360) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424633258023) (lf 16778215457) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443449557) (lf 945833994053369870) (lf 16443449557) (lf 16443449557)) (node (lf 113643749955258445950812216) (lf 9076870038840868192306) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1351843) (lf 837764099630121004) (lf 1351843) (lf 1351843)) (node (lf 4094074925) (lf 134149546344456) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356819) (lf 1125981278891245588) (lf 138003676356819) (lf 138003676356819)) (lf 2105599))) (node (node (node (lf 92919001391241) (lf 3440961) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926403915789) (lf 1117009266760155220) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564270279) (lf 9076464693983683182604) (lf 14564270279) (lf 14564270279)) (node (lf 958501) (lf 9002758795676143108132) (lf 958501) (lf 958501))) (node (node (lf 113811198828687) (lf 3408249) (lf 113811198828687) (lf 113811198828687)) (node (lf 1466419) (lf 8855148807692109463576) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297806) (lf 91268994875406) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577896691) (lf 9076599818465178959914) (lf 16577896691) (lf 16577896691))) (node (node (lf 819742003801768070) (lf 783715955829489692) (lf 819742003801768070) (lf 819742003801768070)) (node (lf 9076653869361651925158) (lf 1098989367538040865) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384979) (lf 9224480000436622770190) (lf 14564384979) (lf 14564384979)) (node (lf 1702428837122097210) (lf 1071967769371410506) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1324087980348211239) (lf 927837191689322542) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1564735) (lf 7453232278088559411208) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 11140956198) (lf 8389369933) (lf 8389369933)) (lf 3547567))) (node (node (node (lf 9597722763) (lf 3293515) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349391) (lf 1144050655733727352) (lf 26941189349391) (lf 26941189349391)) (node (lf 981897982156300426) (lf 7453223273088327909388) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16040943819) (lf 891802893421166628) (lf 16040943819) (lf 16040943819))) (node (node (lf 97316511015049) (lf 3539325) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339638579237) (lf 9297996768450533867548) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448465) (lf 7453223274187839537166) (lf 14027448465) (lf 14027448465)) (node (lf 8389566517) (lf 1125993373519118378) (lf 8389566517) (lf 8389566517))) (node (node (lf 14564139161) (lf 783715955963707422) (lf 14564139161) (lf 14564139161)) (node (lf 12416622761) (lf 630578721601978376) (lf 12416622761) (lf 12416622761)) (node (lf 8120901719) (lf 7453223277486374420500) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658419772) (lf 1126030756914511976) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8486322024707295297670) (lf 1116991674574110772) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114325175) (lf 8781451894593591590920) (lf 17114325175) (lf 17114325175)) (node (lf 6376087631) (lf 111062620389426) (lf 6376087631) (lf 6376087631)) (lf 3408153))))) (node (node (node (node (node (lf 90119) (lf 3375389) (lf 90119) (lf 90119)) (node (lf 57727112241189) (lf 918834390481076278) (lf 57727112241189) (lf 57727112241189)) (node (lf 516145) (lf 891787500258377736) (lf 516145) (lf 516145)) (node (lf 6376054815) (lf 134152364916786) (lf 6376054815) (lf 6376054815))) (node (node (lf 13624500363) (lf 3440975) (lf 13624500363) (lf 13624500363)) (node (lf 61026049810447) (lf 6420151563962208682000) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535388921869) (lf 6567788564747913576460) (lf 44535388921869) (lf 44535388921869)) (node (lf 1126030764498567338) (lf 90167202086948) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 114910844559501) (lf 3473791) (lf 114910844559501) (lf 114910844559501)) (node (lf 64324987412517) (lf 9298239971626505338924) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027399313) (lf 7453232281387094294542) (lf 14027399313) (lf 14027399313)) (node (lf 139104664330421) (lf 9003083058147849257002) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 85837127663781805736230924) (lf 918823944785068062) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16711622809) (lf 9224002615577585745928) (lf 16711622809) (lf 16711622809)) (node (lf 8120901705) (lf 6567788569145960087572) (lf 8120901705) (lf 8120901705)) (lf 139105067245757))) (node (node (node (lf 1006706695) (lf 3424553) (lf 1006706695) (lf 1006706695)) (node (lf 6789194545579406164104) (lf 1116994973108994106) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14228750536) (lf 9076870015751124008968) (lf 14228750536) (lf 14228750536)) (node (lf 778321) (lf 137452510462026) (lf 778321) (lf 778321))) (node (node (lf 112711552835723) (lf 3539291) (lf 112711552835723) (lf 112711552835723)) (node (lf 7010555477762724118670) (lf 7895918111459421437968) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61028197556295) (lf 891789699013197836) (lf 61028197556295) (lf 61028197556295)) (node (lf 1648379043718479918) (lf 9076599816266155704358) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1220629) (lf 963859940119330832) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 11006910500) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135158293) (lf 801718805977251854) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204444672183) (lf 9002956961756329164850) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 122608365592719) (lf 927833893154439208) (lf 122608365592719) (lf 122608365592719)) (node (lf 855787295844221098) (lf 9002677715489687502856) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 67626206978131) (lf 9076689878363098628116) (lf 67626206978131) (lf 67626206978131)) (lf 140204310388959))) (node (node (node (lf 1122313) (lf 3326259) (lf 1122313) (lf 1122313)) (node (lf 6862972516324592599178) (lf 1135019267223158860) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 963883583378350214) (lf 6051198665889813790732) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1990887) (lf 134156391448686) (lf 1990887) (lf 1990887))) (node (node (lf 81605370723237347941498886) (lf 3408241) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879702701) (lf 8855139800492854706200) (lf 11879702701) (lf 11879702701)) (node (lf 113813078204559) (lf 9076870017950147264524) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 1098969576329019430) (lf 1974385) (lf 1974385))) (node (node (lf 954862087250813074) (lf 927831143637172248) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16577405111) (lf 1071946878649925665) (lf 16577405111) (lf 16577405111)) (node (lf 134705007206549) (lf 1071934784022577166) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905775325369) (lf 9076743949046417866822) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 29140078370853) (lf 963864889196724268) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389107741) (lf 6567779555349635563528) (lf 8389107741) (lf 8389107741)) (node (lf 1126021967399051466) (lf 97867541135396) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3195139))) (node (node (node (lf 900803498022609030) (lf 3211591) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 95119232770189) (lf 1117010366271782998) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 97865930522636) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 765702103586127908) (lf 16577781927) (lf 16577781927))) (node (node (lf 7600842271574581174406) (lf 3539321) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1378133375302656018) (lf 6198817663272125448220) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 5436465225) (lf 115458251046926) (lf 5436465225) (lf 5436465225)) (node (lf 16577880275) (lf 9002902914162754109482) (lf 16577880275) (lf 16577880275))) (node (node (lf 963870386419810438) (lf 918823944650850332) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 8120639543) (lf 135247849914401) (lf 8120639543) (lf 8120639543)) (node (lf 14967038163) (lf 108861583835156) (lf 14967038163) (lf 14967038163)) (node (lf 140204578857179) (lf 9076870052035007725642) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 127005338443943) (lf 1135002774548742190) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228309023) (lf 9002758780282980319240) (lf 4228309023) (lf 4228309023)) (node (lf 16980353243) (lf 97867943788586) (lf 16980353243) (lf 16980353243)) (lf 3293453)))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 1138823) (lf 1138823)) (node (lf 26940786647049) (lf 981884785264377910) (lf 26940786647049) (lf 26940786647049)) (node (lf 1056825) (lf 909801898767892488) (lf 1056825) (lf 1056825)) (node (lf 14967070935) (lf 115462009143366) (lf 14967070935) (lf 14967070935))) (node (node (lf 42333143965709) (lf 3227987) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318524477583) (lf 8043465042451602014224) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124504285802504204) (lf 7305676342096147333132) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 68727060930605) (lf 1098968476817391652) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7674638256168252850316) (lf 734172510832263184) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93091568025198314593337364) (lf 747672307484598280) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 50033618231379) (lf 9002758783581515202574) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135041812513849524) (lf 891810589734125618) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 846764701413179532) (lf 981874339568369694) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 34638576115755) (lf 7305550239107557474312) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564384969) (lf 6567806583544469602324) (lf 14564384969) (lf 14564384969)) (lf 1153060609204125884))) (node (node (node (lf 4764852231) (lf 3244331) (lf 4764852231) (lf 4764852231)) (node (lf 828759099802173576) (lf 927851485340483656) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1630279) (lf 6124958620587021942796) (lf 1630279) (lf 1630279)) (node (lf 761889) (lf 134154512400466) (lf 761889) (lf 761889))) (node (node (lf 112711552966797) (lf 3440993) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781505959233624260750) (lf 7895990169053459496976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028197523471) (lf 909804097522712588) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735759) (lf 909818391173873702) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46732801187861) (lf 1134996725959720976) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 13288611910) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704738771155) (lf 891790798793261070) (lf 134704738771155) (lf 134704738771155)) (node (lf 9372063017957968363734) (lf 1107983372787712050) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 270365) (lf 1080956280485314600) (lf 270365) (lf 270365)) (node (lf 1126003273486450858) (lf 93467615510536) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 67626072694859) (lf 945837292588253204) (lf 67626072694859) (lf 67626072694859)) (lf 9445881521099733975230))) (node (node (node (lf 40134926082057) (lf 3359035) (lf 40134926082057) (lf 40134926082057)) (node (lf 8633913991695749628042) (lf 1080977171206242382) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1646665) (lf 7305577262904345001996) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 137455329034356) (lf 1990819) (lf 1990819))) (node (node (lf 113809185431691) (lf 3506545) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879686313) (lf 6420178589958019465240) (lf 11879686313) (lf 11879686313)) (node (lf 131406606491847) (lf 7305577264003856629774) (lf 131406606491847) (lf 131406606491847)) (node (lf 111225898279995991730552880) (lf 9076870032243798425638) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12282224793) (lf 1080953530968047640) (lf 12282224793) (lf 12282224793)) (node (lf 12282388647) (lf 1125997771565187105) (lf 12282388647) (lf 12282388647)) (node (lf 48934106587207) (lf 1071934784022609934) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315055288) (lf 1126008766681907270) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 99517413531813) (lf 1135001675037114412) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980091067) (lf 738665112659066888) (lf 16980091067) (lf 16980091067)) (node (lf 6241869909) (lf 11006738468) (lf 6241869909) (lf 6241869909)) (lf 3293443))) (node (node (node (lf 1138699) (lf 3342663) (lf 1138699) (lf 1138699)) (node (lf 846773498580123812) (lf 1117012565295038554) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1486237360156401674) (lf 9396125708) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 7584161865) (lf 9224137738959569895460) (lf 7584161865) (lf 7584161865))) (node (node (lf 44531361898505) (lf 3277179) (lf 44531361898505) (lf 44531361898505)) (node (lf 102816619585683) (lf 7600770212876601507868) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436448785) (lf 134149948997646) (lf 5436448785) (lf 5436448785)) (node (lf 16309182643) (lf 9002920928561263624234) (lf 16309182643) (lf 16309182643))) (node (node (lf 10330573028833030774804) (lf 981874339434151964) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 3825541145) (lf 76974940848136) (lf 3825541145) (lf 3825541145)) (node (lf 14967038151) (lf 130851816718356) (lf 14967038151) (lf 14967038151)) (node (lf 9372081034555501134010) (lf 1126015363751673938) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 100617059360903) (lf 900818892459933748) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523341855) (lf 8781415865796572561416) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 11409358890) (lf 14832803997) (lf 14832803997)) (lf 3375377)))) (node (node (node (node (lf 1335435) (lf 3473695) (lf 1335435) (lf 1335435)) (node (lf 89464347826477860678565896) (lf 1144014371850010678) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1564857) (lf 74774039298056) (lf 1564857) (lf 1564857)) (node (lf 14967038159) (lf 134153707094086) (lf 14967038159) (lf 14967038159))) (node (node (lf 80999653353768227677749252) (lf 3391829) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96218744414351) (lf 6198817656675055681552) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758980237) (lf 765688909715030028) (lf 13758980237) (lf 13758980237)) (node (lf 7315497005) (lf 7453250308979743342630) (lf 7315497005) (lf 7315497005))) (node (node (lf 3422724115) (lf 783715955024183312) (lf 3422724115) (lf 3422724115)) (node (lf 99517816152213) (lf 9530515470) (lf 99517816152213) (lf 99517816152213)) (node (lf 1522266157846519826) (lf 7748398200965493506062) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 69827109511223) (lf 909824988243640370) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 8117414157133615890572) (lf 1144003926154002462) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11585104751533025091634) (lf 81372987424776) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16711885013) (lf 7305712375291212873748) (lf 16711885013) (lf 16711885013)) (lf 115457138711704186634616894))) (node (node (node (lf 11208302727) (lf 3457325) (lf 11208302727) (lf 11208302727)) (node (lf 1342104577880981547) (lf 1117002669690388552) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1468216364308684806) (lf 7748272099076415275020) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1827037) (lf 15972810856) (lf 1827037) (lf 1827037))) (node (node (lf 918828892453707914) (lf 3539297) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3288719377) (lf 6420169582758764707864) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300615) (lf 76973062553612) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203773452463) (lf 945847188461338662) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339626131) (lf 756694357796782104) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772796967) (lf 2105448) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443416787) (lf 909805197034340366) (lf 16443416787) (lf 16443416787)) (node (lf 9372063017957162926262) (lf 1107983372787744818) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1319069) (lf 783720904101576748) (lf 1319069) (lf 1319069)) (node (lf 4094124077) (lf 9127657480) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139091) (lf 1098959680724336660) (lf 138003542139091) (lf 138003542139091)) (lf 1056893))) (node (node (node (lf 84122371432583) (lf 3350935) (lf 84122371432583) (lf 84122371432583)) (node (lf 24741897609229) (lf 963886879429279828) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527527676485877768) (lf 666609717912698892) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 860197) (lf 747687705076613156) (lf 860197) (lf 860197))) (node (node (lf 96217938911371) (lf 3277175) (lf 96217938911371) (lf 96217938911371)) (node (lf 16174686377) (lf 7600770210677578252312) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125297862) (lf 9076464695083194810382) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140753663541424) (lf 801734199408476202) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 14429708435) (lf 734173611149213724) (lf 14429708435) (lf 14429708435)) (node (lf 135802505322663) (lf 945866977925742625) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104422856315822162) (lf 9076870019049658892302) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 69827377979451) (lf 8781596046065551425610) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 98967590576290) (lf 837765199141748782) (lf 98967590576290) (lf 98967590576290)) (node (lf 12684992669) (lf 9076536749378697986056) (lf 12684992669) (lf 12684992669)) (node (lf 6241820749) (lf 111061815083046) (lf 6241820749) (lf 6241820749)) (lf 3449251))) (node (node (node (lf 2885804043) (lf 3195211) (lf 2885804043) (lf 2885804043)) (node (lf 846773498580074636) (lf 1135039058432458864) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 129207314784459) (lf 137448349712396) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129453998121) (lf 801730900605157412) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 79724190736521) (lf 3441021) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929061900174174208146) (lf 9371657643955939688476) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14027448525) (lf 6272631653468280750094) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867061) (lf 1071950177185366058) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12416393365) (lf 1144003926019784732) (lf 12416393365) (lf 12416393365)) (node (lf 12416639145) (lf 7305541231908302716936) (lf 12416639145) (lf 12416639145)) (node (lf 1777753) (lf 6125057704176870785044) (lf 1777753) (lf 1777753)) (node (lf 9372076526007534436538) (lf 137447141638248) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 8486322024707362447522) (lf 963869287243235380) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 17114325179) (lf 7453286321284087955464) (lf 17114325179) (lf 17114325179)) (node (lf 9298154428528259072156) (lf 135251339690026) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3490065)))) (node (node (node (node (lf 1409359877) (lf 3227943) (lf 1409359877) (lf 1409359877)) (node (lf 97318121824393) (lf 954865386523361338) (lf 97318121824393) (lf 97318121824393)) (node (lf 1548449) (lf 1071931485487726600) (lf 1548449) (lf 1548449)) (node (lf 14966972575) (lf 13556875338) (lf 14966972575) (lf 14966972575))) (node (node (lf 95117487743115) (lf 3424599) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015105872015) (lf 6862900443329807499280) (lf 105015105872015) (lf 105015105872015)) (node (lf 990906280989769868) (lf 801717706465624076) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69826572574799) (lf 801732000116785190) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14161191059) (lf 900809545336029200) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 1071934784021995534) (lf 134702591025301) (lf 134702591025301)) (node (lf 1089988771796639890) (lf 9002776797980024717326) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1684415537855774774) (lf 9076707909254282559538) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 10551960982613844549646) (lf 819747502097350696) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 105015911276715) (lf 7748299118475156291592) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711884953) (lf 801722104780570644) (lf 16711884953) (lf 16711884953)) (lf 140204578889951))) (node (node (node (lf 13355835527) (lf 3195187) (lf 13355835527) (lf 13355835527)) (node (lf 102816082665643) (lf 963882481382768716) (lf 102816082665643) (lf 102816082665643)) (node (lf 127007486189767) (lf 9002650696090946486284) (lf 127007486189767) (lf 127007486189767)) (node (lf 1810641) (lf 15972810860) (lf 1810641) (lf 1810641))) (node (node (lf 43432789811215) (lf 3285391) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703085) (lf 7526974227183351070744) (lf 7583703085) (lf 7583703085)) (node (lf 114912858267791) (lf 1098955282677858316) (lf 114912858267791) (lf 114912858267791)) (node (lf 8855513644349823500462) (lf 1098969576328986662) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117110136316053) (lf 819744752580083736) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437512784544570728498) (lf 16778272890) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 14564368533) (lf 945833994321805326) (lf 14564368533) (lf 14564368533)) (node (lf 113643749955258445145505848) (lf 909835983359918150) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1368227) (lf 900814494413422636) (lf 1368227) (lf 1368227)) (node (lf 4094074909) (lf 135249057988616) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356811) (lf 9003083046053221351444) (lf 138003676356811) (lf 138003676356811)) (lf 2105597))) (node (node (node (lf 110511187435657) (lf 3473729) (lf 110511187435657) (lf 110511187435657)) (node (lf 90673421238059478307651596) (lf 1135023665269669972) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13490512009) (lf 9224038646573628030988) (lf 13490512009) (lf 13490512009)) (node (lf 16577847527) (lf 9076545771971115532324) (lf 16577847527) (lf 16577847527))) (node (node (lf 6420178585566483398790) (lf 3424633) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 32439284441139) (lf 9150296712871999160344) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092566125265038) (lf 93468018163726) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846332147) (lf 9224173771055123808298) (lf 16846332147) (lf 16846332147))) (node (node (lf 963857191877623942) (lf 810737553593761820) (lf 963857191877623942) (lf 963857191877623942)) (node (lf 1515577) (lf 1126010965704917025) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 90169885884436) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204713140459) (lf 1098989367538286666) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1324083581899038726) (lf 963865988708352046) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 4228341815) (lf 7748380183268449107976) (lf 4228341815) (lf 4228341815)) (node (lf 6241755165) (lf 130853024677926) (lf 6241755165) (lf 6241755165)) (lf 3178761))) (node (node (node (lf 11476770955) (lf 3342667) (lf 11476770955) (lf 11476770955)) (node (lf 26941189316623) (lf 1144052854756982908) (lf 26941189316623) (lf 26941189316623)) (node (lf 1053955576194228362) (lf 738667311950757900) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16040943787) (lf 9002902910864219226148) (lf 16040943787) (lf 16040943787))) (node (node (lf 114908697059465) (lf 3359103) (lf 114908697059465) (lf 114908697059465)) (node (lf 33538661834789) (lf 6420223629252828135454) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027432137) (lf 738668411193950222) (lf 14027432137) (lf 14027432137)) (node (lf 68727329169461) (lf 1071950177185398826) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7969822190145161560200) (lf 810737553727979550) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416622745) (lf 630578721870413832) (lf 12416622745) (lf 12416622745)) (node (lf 5973401625) (lf 7748371182666264117268) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658288700) (lf 1126034055449444456) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1384489) (lf 1135006073083625524) (lf 1384489) (lf 1384489)) (node (lf 12819226783) (lf 9002812823478508863496) (lf 12819226783) (lf 12819226783)) (node (lf 8523604059) (lf 115460666966066) (lf 8523604059) (lf 8523604059)) (lf 3424537))))))
set_option maxRecDepth 524288 in
private def p36297 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec7d451098cd2135a883c48b04b63fe67fc823aa20b11942145103835e04ac1b78172a2030b4408750ff8d4e11b443e88c0a1fb184c3d950fb8c3215d287ccf91046d43de1ed878ca0c713dc83150f589fe179432146cf8f761b3a879c507021d43c615c86cc832f06dc0cb423f847e41aa877c2d104e543b61e38780a1d718dc31d849ea1d3163c30b84f90c8542be01d80de8feb06b427280c30c6a1fd40cf481b8eb20b7c7054183835e0ee40c145b1833a16c4857881aa1cf15fc0b750e5835e0f0c0468186883f107c20e85030156044a871c7b70bb21bfc3c150e1810211f286fc2812005209641281e0a1bb152c21550db852e093a86cc07f00351fe63fc886510e9435e46787f7916a1fda86ac2c509ea03c2859c5e12166433c3c150d388be10a2868c5e1078e1e0c0c190cf91f6203645a880ca19b1b7432850cb82ae006a3eec7dd1035400633a837120021b42864c6610d75431e1e385e10efe424c39e47d791ee1f5c44c852aa18b00cc84850c3810e006a860c1af030542fe1b681af0b1604a40b7485d882605c442e87ff91c21ffa85ec155003542ee42e8412a107420c20950b9836205cc07a89018ffe23843f9484d92022132404c1af0c0220240c250b786e61cf40b990b591ca200e45a8802a143021485050b3878e061a84bc6f7212d42c631a80f10fb222c23fac81111551f663ec87f4a15f1f7445350ad918a20464808810900b201444c48d391d6234a425c21d03a90c3e425830ea15720847db82e483ab06f40ea50a982821c22853c5490859429618888490ff9428e19c900291971f6446550a1807a006a415c7dd1055427e0908fc8a13b049c295509b814e006a84cc2c509ea1b4284bc3c10f0542561e385e10e821e0c849c8dd11e723d4479484b9096201647088f68d871f7440246c18d86191436050918106006a847c07908d9423628b8891801a224445f87cca117197c35d4fe18cc21132474c00d00aa1f143efc8e90fbd20964128fe108714226021844ca10f16bc28a50858f7a18743214afd8bd2065257dc3f503512be657c83bb076e2bea57ccaf9078a2bf2841c8df10b942064048186a0f3163c83c507f8b1a10aa130c3b704c1225e31a88970a5541ee31a907b0f2d41f631a900920f723fc455419387a606dc09b8192a0f313e421e8464a0ef0b240f2822ea0eb0f34839c1b7032541c60db83cd07e2108a837d05d0b853e2e21084171f1541b636f8650a0d70b1c139506990ce10e2833c5950a951cde27c861120ca1cdc32184730b2a10b2822c7c320891b6e3e186daa0cb178c2f2842ca0c711cc26c50618c72119242dc85b0825417e639865518d91cde27c87370c85417628e851f0dd6171a82dc473093d41662cc842aa097412c2095057837a06fc113473788ba1362220c44100351cce39986470e6d4156372872ea0a71f7445b48df8fae237a404c635101223d44565051a0620602827c5ef209b17cc21648b3836e17cc0578194912f22b4441c8f5112d1f6e3ed88b30c69123e1e2848e84c3175c3488260907318e426c448f8bba1a64130c261091e20e445a8882a097216447fc90111fd212647a8848a0931c1c3c450478b361d3a822c5050db52b7e57086f715bd410e20c9041882a09ba81fc8e1109540f63728650a0771a0c3285039839e0f4419550378b3240ca81ac6690ca140ce2ce842aa063203420987db10c140be2f8878e9e3b3c6432c8f1ca05b0fc41d3502b808a006a814c1bd0636086c0ea501d8cf64072813c8bf10614096242846e9f5311b47d4823aa04721e444750218cb2328280fcf8f10ed40763308650a0371a143285007878e401a80cc67f2021405e064881f0fd723543f550158d0a120a809c68109051e6e3da86050f35404632f86508f93219c3e4887708d9403e3ce865f0e7140360e186832019213e480884ea01b0e94127500b8f6a18243cd50098f6a1e6a803c7b70bc2104c0c3885b200b23d440450038f761b3c800c4131196233442f4fff8a721482476c8d511d93ff603f826701613fee37486509137240444d4885920222127fccfa91f553fde040849701653fd67d6882c9fe70c9c0eb4ff18cbe1cd27eecfdd086d21b6454886c9fdf0cd40b34fed9f5208f27f5c077050608f27f4c465085520d60ba81448fab1f5441a4fe790661f4600687cf8fa21f3a7d0cfa1086d3f963ea88249fc7209421d8fe18faa21ba3f4c8eb0fd1207640e81e29fbf15a4021816696772cdc3298b3a9fbb21b445488229fb714942164fd9886e3f5e22784289fab145c7e9c43b1fa3219c475888c90f3235443c4fcf867a0ba27e6c6ed0ca13f2e24b842c9f870cf42a98fc29f9300d400d48939152224a7e3c8bf11213f1601881e09f87145c1748fc1912622a44224fbf805a0a240f1481d903a1f2441f82e89f7b078c7c7883e9f73047c7dc4fbb826e006a3f1c8e90fc53ee629c81489f6f22fc4214fb588de3ece006887911aa1f2a7d8c0f700663ebe03e80e29f5b3e3c0ef4fab80f611ba7d4c83310fb22a443e4fa781ee11927d2c4711f4710ec7d0cf9710ed3e7e2b4844c9f3b048401d801a9f3701f400d4f99906608f27cbc8eb10cd20be46a882e9f2b15a42914f9383c63e464168f8f91d620727c6c03103c53e2e0df81c1054d3e2627882c30cee1b3a7c3c1e50451) (ReplayFast.packedGroup 6 0x1d328d3c12505ed434625490d0a30308ec42182e68b7b1bac00c85bc8e3f1214216471d80623e340f082810e3e1c742c3879906e246028d2c51b0a9a10ac22791788b7b10ac21685210a3e163c2de50d1a1a210da2dec5bd21e9468e29b842a8b6318042d851a1824614822dbc5b70b7a190a8cfc7750f1e10543d9519d8a6e10b28cdc6eb0a45466607c80b0a32f13ec36c513f90ee21ec4698fb71f8e44fc38e502388e2408c28a51958cf641b28c9c3db0ee946468118470a31f1fb4419518d9122144a8c4c07b2311462e16582a8a31311b487f887f0d161f5411c518788be10aa3b9c45b08911dc63b9864b0ee146161438238a30713dc214512d894e10d245fc8190825209619e811b22f220944358fb71f8e22fc172912d0a2e1c7c38e83690b561e642c191818e82237c482517f9032214a8bec283005a078a8bdcf93047145e60188438a2ef2224456513f8e7644fa8bac42b085216342f58642a2e716443a6517186ba45be1bc815ea2db144c8b5c44f0a4a10aa8b4c71d0cf207828b3c6ed038640728b2c283047114462428469085a1494288516383fe074a8aac65322a9458634b8faaa2bf20cc11c4fa3805e12a47d1846ca2bb10a4216844f0a4a10e47e8912ca2ab455471b515b8fa221141725159803e1f4a8abc663216545568a6867b0cc606fc83651538dbe19ec3bb87750f4a1e1c2115151863a086c0ea514f85ca04b4896514d8cb238e28a5c5030221452619081d691bb2374479877ea28f198c1489145843207e28a1c49d085945060768098a27f046c89682e50a4a0bec386513d89f60b5c36d513b854607e289cc3d90f1d44de36f87850ee944d601380ed003a1f2c3f28098a207440c6ee513384a2075a898c67b0cc242ca763c6551d8d440e3298ddaa2030f2c13947f587d61fd287ec4a108d943c611d82e721db0944873c2fb03ad434623690c7889e12142145069a0d21f1a85bc6591d7d42ce0de906ca13f117c01c8066a12f122c23650958dda420609082f8a0c7017c08850518e3e145c3c885a30eed41262f285c48b6306b42d8500185864002803c1af210123d60d7905084c30afc13048eb8f6e431a470c1af216523563db909490131ee485b45d58baa2022466c1af21a122de0d79006916b161488148b18f7643c2457c1c3213d22a60d890e690e71edc87648658f72425a3a0c7b90e811cfe3dc873e830b06bc0c24181835e06020c3c1af030d1e5e3da87968f331ed43cc47958f6a1e5239ec7b90e791df63db877c81eb06cc07a40f1836603c2365c7bb0d951b463dd86d082e706c40b9416f836205ba0b6c1b102d905c60d881708eff1edc3bf47838f6e1e0a3c0c7b70f011b363dd86cc90ab219442a483d90ca20f2407c865101d215e45a8872903322d440c47d390ae1f4a423c857108d1f9e45487e6911323344444881919a220241dc8cd107520de4668836913f238444f489991c22262438c8e110e1229647a88a490a323d442847e591aa1f923f0c8eb0fc118d645b8634915b22c431a48ab915e18d2430c8ad0c69217e45586348827218420947c590be104a006c7c500191f4e3e9800c8f8f1f1c006419d835a06720cdc1ad033503ce0d980f2833f06b40cf50478c22418a3dec7bd21f91efe3df90488f831f0482350f78f7e43da879c1bb2201438e0dd90f2847f0f2c11f50d58782438a84cc1b321a9060e2ea8182a0731eec84c4f9f80863e7a57ec1b715f92bee0da8afaa05f1efc81747c386fa40e2089c1bb022504360dd810c821706ec085411183760442087c1bb021d06460db8190831f06dc0c74195836e0652124c1c10491091e0e082468db31f0c36c46d78f861b5a36ac7c30da93e263dd8f8882ff06e40bf41f5837e07d20fcc1bf03f11e3e3df878e8ea31f043a842f983860be20fdc1bf03f507f60df81fc83ef06fc0fb47b38f7a1eca3a7c7c10e9d1d363e0874c8e971f043a541d3837a074a0e8c1bd03a1075e0de81d685eb070c17a42f383860bca178c1c305e10bde0e182f6835306d40d4424d83820932127c1c1049d092e0e0824a8f631ef43d847af8f7a1eba3d6c7bd0f591e363df878c8f171efc3c547898f7e1e22459c3d7116540560439014904f2384413505385d2210c11d4863882618d4829886290b32164209512f9b9a373c32b8e34a04f104c43288629fb70ba411e8843a04e210a6e6c6531b993f5633084d31f8700fc2264fa580fa03dc05a4dcd8cb6373272cc4851fb5002e32b86531cb1001e2a985af0016001c00484e188e2408c28b400b8aa616bc270800b1fa913862a985af1f49136e08d8fc2855f138431d84da85570aac20c82aea18b0704862482580622092896c11b0a2544ae0418297007a03a286dc1c10106436a894c02f1f491f363e6800ca24f070414b803d03f9449604180e8a24703b40635017a02e078a3f6c8a90fd9448601c801aa23f010400d47cb8f96003288ec49708fd446e01b801a9143222446688a091af08340f048bf917e235a477c8bf11dd44661d3876ea22f3e5c41651158cde1a9a889c0311fba3e323c9c79308753f8e7d984708f9f00343e78822917b00c47f1479390d21e4c46a88bd0d514446324864702420be2887c43b10cf003443388eb0f8d41a64759068a21b192400d48bb91d622ea7f1cfe303c5442e01884369f53)) (q (ReplayFast.packedGroup 6 0x47f635c87b2a3f70dec3a751f9801e043c08682d500d547de0c8819507a6051a8fac63d0c7216642c9906ea3e717bc1e68194a3e3178c2e351ef81ba47828f6c085003547ae1eb8272a3d30b3436c51e7808a07f28f0c3ff0351477e031838302fd474e22e842aa387094482951a190ce10da8c4c3f9227f0de41ae510981d2038487ec2cb0225418609082f69f27129c2364b37894e4622004c0091f25026632980991c5110160e981d504a20bec8c04099813210143f3c1210d13194c700440581321f9c6e68653014e478410e8bb70432196471c915123ba33a459b8b35022a005434e807b08ce08cc389811d1ad6007c20283350d12075c1918423053e068407481fd094219a470891d30056443a344c219043a45448e1826b08460a7c0d080e901be07f427e80ad0cd2135c8308428880b08648eb915100f610140eb868905f60c8c1728423108a0a7c0d0887d21fa03a2202c21922a201ec233823304a2470c829826b0716108c14f81a106aa10140744b078c3a135a3f3cdcd0cb2194c71c80a723c245448ee8ce9166e2cd40e981d5227e0f441348423053e1a5e1aa81f4880b037c20281fd09fa1874884468983ae121434486930d2e10b43838b0683bb0a148ef40998ca638a46e681bd0036029c8ee86530cb21c4c0ee809923d2086c10c91e70466075c71c8ce900fa470a04ccdcd037a006c03d82330e26046c59a8b371c7233a48a8807d18da096c245913f043a08645db91c3003a075c7f982fb0646108c14f91a105ca21143f3887d013211b407584a10342039a8d0c3350342468289fcdcd18da122c71c86df014e01ec11981d303aa0f4483581f903ea19a419a8e1123a6129c89f846c83bb194c32c8dcd00f647848f481ff1bb60a140ee823904a2479c0eb41dd905a3e3c0ee8e391c020cd436f91c6a3d307548f3ce39063238028f0c07b0236376c14291e0a3bb12b41439188a3871b7c0e782730f0e1c3c385853d0e9d46860b3815d22c7164c0bf5157823647728a6c8f310b5442e7f3823a814f029c8e24fa987ea0e9a7b4c25122c512961d38776814f12940534f43859e09ca6d7c3c9074d12963298f431f5237340de867b0dd61944330914d1b9a06f4375807b08ce1c4c29b8f691b5e0c6418e842b085a0bec3e084ff090a1c243c2849f0116442c11c823d04a20e2c0e9877703fe168c23788771f1e077c0ee802d0949442e375882d106620c47cb887d1f6e3eac2d18777234a14841c58f0f022a0b9a7a1c6531e8637327d4cdcd00f609e432c86531e860a0c8ab8fa904a2096c11a869703a607fc8eb8e3905f606f433d86eb0ca219843898daf06321b0425284a108da21dc43d8f8f1f6e078417180311e1d3ea68e0807b1b9a06f433d86eb0ca2198438986531e860a0c8ab82fb04f2119c29b8daf06320c74215842d0f82113c8de848509fe1c2436087850942127c7d4846d01160e2c43b887b094a1ddc7cb8fb7208e3e6c08a82e522163c3a8abc6530cb21bac3898e391ed314dc21581d50e1a0e143e04f43837a19ec37586510cc6376a252c33d1a4e129464f4daf8dd614dc18e842b23421f043b08708894b048c7cd40a7814e12947b4481f87a20b1c21145118cc21122252c511014e12946e681bd00f6455c0ff86531ed644c47a1803103be207c410882f1f6e08e412881d71fe60bec18c8daf1e42045c8ee51579b9a144405384a500f6074c0ea8251047220b43298f6b1f1e44c418c8f431e420cf47c651558eee1dbc2f391aa8a23029c6e686530cf63dac8ab8eb4814f471425291c322aa194c32c80310aa619ec6e6807b014e07fc0ef8823103e21b443e8893105e474421d8239047a113c2888251071610ac7d581d70b4638e48f2c6df155f1c1c3ba40a7a386154c6e69155094a194c018842f037a01ec23382330e26074c0ea825107a208e441688331f2e3e3c44991d10876077c22784a1085610a429285eb0a26045400d80a704e641ac877849f05a61b04034864121f62abc0268bb6a3c73f9c11c51e1867a477c421c1ff1085477619e82e4a38747748e151df82360cf40ee881f104220bc7db823921da0b928eec66123b7194c7084f4b8cb2194c7a551d98ca63c3a8ebd1bd05ae10a48eac5010db5472622f822ea38737340de867b20da4702421c1d503a60bec12882e5108608e28aad155220545e608b8c52a1a30bec0ea48d986320752252d1c3094a20963298e288e3b00bc86844a5a2aa440c1408dcd0cb2194c8e98e11094a21b44499178894b475403d875310462364412844f085212142368e39094a1b7c38e8335067a472470048259066208c018807b0ea6209471c8e010dbe0c640eb81d504a207fc11d81e107160cd417951d590ee21ec7cb8fc722f345e42278e39085614942a48513023235aa8e9c5531c2147462a99178a39f04648ac51cd89f611228acc02922b13da63298f68a097412c3cc4f6b8cb2194c7b551cb86fa08ba8e1d1c32389472609091c786320bd28e2c6531c6d470e6e69131238319643298e38a37f19643298d48a37b411416b82d303a546ee35f82d901c546e618e81d4a36f140c8794d87823604646c351b5824a0be28c4c07b23121a2434b86a704721f5446147cd9f6e1f328d9c4bd0ee546c63ba876f07fa1ef28d7c7770eda46b61e7878ea3570f543c751a986f6) (q (ReplayFast.packedGroup 6 0x2d2e1bf813f162316640bf4b0f96962c441038b0e969708141088b4a969b0a5c0fc46a7850e1a9a5a4cb4d060e2d229aac06b02214ade34292b6a6a70e043828750a6a30b44089534f8a7a150c1d8534d9fc24a5c288534b80621f4a9a4c35b257d4d1e22584f908994d161e88328a6870f64163826ca683120427b8482a67f179424f510780e6441a908c45f24214cf601384ad1fc54cee0e0827113814ce631087aea66f0c64371870ea66b0a6c14683aea667125c23e53318d0246ba948c3f103ae4a440ea527989ee1bac8a986eb233649e4290532f8cfa120a996c5ed265717c421641bb8f3a422a0dac1bb036a4ca601f84c701c106de0dd81b701614c9e860819d1022201a992c3c70efd1da63b487b0a6470bac19452f189fa4bc2921c37d06ea07ea073c5e30c1e490a072c0e5001e039a13ac06500d6141c879427184e2107413a532186ea075298fc06b00ca163c28383b0a63b0b1427a86cea6370ffc31086b10f654c661b9858b120305c448080f2a62f163c2ba5315817a4c4e1f5819ea0ef0ddc83b531186e61cf2987c03502cd4c3624b8428a61716542c6844a85db0bb40eb530984d209ac1d7530787fa186439687b2a60712fc268930307621174225525fa4be11323dfc3d50f7d4c1604284c708fd4c0e21e92d9085217ac2155301889a1afc360867b24b9473682291cd0db544ee01e866322754bfe33e84cd08fd4bf6020835503f94bee16881d2a5f3198c01b821d242e480c8a381d505423c6c40f521d8a0e044278dc0371e360dfc0ea4f1b80ca438c90e47898f121e3c31b85e70f661dda692cd251e3612b42578f0c9e373c6c2548f12a5ef100c31081a8a27b198c89e52f58f1a1c3a979c24d049e099413192cd852a0eba692cd2b1a46129c692517584ce45d293fc4fb24fe092c13186daa2eb092c126917525994bc616580d5021d4bbe309876b0f5d4bb6342840107ee489a975c59b25d3165c21552e78d0a0fe41f89226a3fb10048fe5229810e1a1496581d703a609341e49228a5cb0ff43d752e3810e1a1496b92b6a5c31aec36292df859a1b6a96ec60f07624b6e2c7907ea5b31cdc30b842b0b1a0ec296bc42d090210a42ca86110bc613e41d852978c1e4a5a96ac50302254b4e08e925aa5a3186c8f052cd84ce487c96392cd03ad408e2d79022a59b0f2496652cf8cfe092a914c6852452092c1f992cd85920eba965c1d706fa074a964c22503a94b1e133921f06fa075a93ec04524f94b160768052a587141436c52c1843a4af295fc03d0cc60a8c0fe52bd83a60f440ea52bb8ae6058a95cc04508994ade043847ea56b16bc28b52b389ee13727fec2651ffa0f4c0eb52b180ba05fa957c7310e724ab62c88750a55718743d851fd8c3a47f2954c38302b94a9e01b822103e9479e33491e6a54b184430b8522a527020c14b803d0cfe198c94990daa5470f641d752a18b82466a94fc24f0796092a94ec67f0cc61b1294dc50925330b6436c52978b1e41c2390d1fb0e42194294ac49508ba0ec2949c1f904960fc4948c37725114a3e127928904954a3632281fca517187c31086c4a4531a149145289859e0f2c1d7528783f207d432283f1049d4a0e01e9282837306ec0dc8037043a0192942c1bb036a4a0e14b80dea4a71994929528180ee1f4a93fc4fb0d6647a293ec669089149ee28286d4a4f3163493bc617076149d632f879d0e5d44f635e86c5227a07e2939c5c1090149c618c82f2a4df1f3c0f0526d80fa03dc7d280b3245f0f5c839410d82260434165922ea3531ca48d4526b8d1e4982934c5910e9d1b9e091856b0dce147a933c3850ea1084e41590270672084a932c1291151216e1ef836110b5433e2f080950d3206148678780a4c70db437b873ca4c30afc366525d8c32497292fc15b01cd49761fe872d0f5d496e0de801aa4b30f643c652578b3e0e1c0bf52558b1e16740b15253808615cc22641658b3e1d420b0c16100220592808c6e5202145d603f824b07e609328a9c5e50bd6148259dc0b701660b44088481f9676207a2decb3b0b7943d659d9152a1d32cec8ba45b7967616da838cb3b21e91cde59d90e88c872cec39b4423967641c21d8cb3b0c850ebe59d842286630ebc20a83b0865f0cc420d832ea4a300bc21b524f8b461284241501b8382406a11bcf69046d42860df90a0a49b131c241524b84b647fa86cc1c121b149264d989af0d1e266283dc60d07de41ea923c3ef0f310bbe177902c90c718341f78862a48b1b9481d52438a32170a920c1c12233070c326864f223148fe07b80669017061484c87d9101548f61b9858b0e7e48ee36792399196238a91bc437218e482291ac6cf21ae03ca919c539085948c603f80b48ff31fe422b522f8106092a916c04503f5031e03b80c6a45701040fc5229810e0932913c087049d4476040911ca44b012c85c5223889e12a40178fa1211d4886022844aa43f099c0e9521d806e0874035503b838240ea90dc19d0fba18d27f6c07b1fda482290cc22900d1485e10e81d29ff7070c7fd50d183fe434290ac1ff00d1484e144802d03bd484601c844aa41f26bc4da86a1133548364f4869f13c5482e4798860a07340e486b9098a41301ec236514180e2450289ac0712269481e0399052a40b232c4835203843a00dc0fc52019112241a8ffc0730471) (ReplayFast.packedGroup 6 0x40a41d75469867a3efaa33c073188551961428d1891af00a446b48098b162022a31d3bd0659518644d8558a8bf01ec23844d38cca0044269533d80f24cf2a2ec4c724a5420e841873c89a70474269545b90460782a2cc6190f61515e0908de6a8ab11240da844ca7db01dc9f65415a82a1cbaa29c5eb28a317bc59d514984ca4522a27c63f0c7613fc2e2847c972f04745cb544d80ea318a901c1b92405512e8049449833e51163ee890aa7430a143e888231066511281ec681207906d60da84c727424c12174c2e904f20e2c8ef543784ce3fcaa18d431286d511e142944584723da40ef544384ce075aa20c683049d4e3e386938f0e153f363408fcca87f1bb481d5203a582480c10e921703f6075416383f924860ebaa1ec3931bc950ee921881ea8731a0c85950e7a1ce0b9aa1bc67f22e950d61fb87b2a86745d4a18c267036d50be19181d6a85b1c3c384942b870249a2269c4d3270e50ac929861f23c14d3633e934c9cff0c2473f542ba4a6134c06e9386a7db00b49f6542988021ae49555125824638b214ec0110539134e1ad857328524e9214ec4d3053a3f540ab9124a85307ec8da8160a84f0f24196540d84a25032a12d41f1c3d508e26884bf076150862b684d10899507e03d8df0a83b170c3ba53ed8fa24fb2a0dc50d013143fe25690fea3c70a1c8f15419854e1afaa0bc3f9054d0a8e00880151faa0a8c95f84d302b603a2a0ac73507fa4aaa2afc55f0895504e10681dea823170c3bb540f8a4e1452894c4a9225150362428fa4a8171e3c3b75409872608f2a03c1231c514ffe09193fe9f433e84236540590fe3e4aa01c07318cd500612d823aa7ff04746b453fd8f3a1dda9fdc30b1e694fa69f48738a7f30194871806aa7e3113c9f84d95860e0c146ca53f780e21f42855d0ab03c103163f480c4a47f16542cc923ea7eb08bc0e853f3860a364a9f8c0eb00d14fbe419823aa7db20cc8b253eb83fa0ddc0fc53e98f221aa29f3c0f700c94f9607b80b0a7c7087489d4fd39fa6144a9f0c34503f94f7e08e8d6ca7bb04746b553db823a35ba9ecc55308714f5e14b93869cab39dc1068e54a7ab0e9412653d38c6e18fc26b53d185960eba9e7c29903f910ee2a9843aa79b02c405a85f320e547c630891f0a79701ec66f53c98a9a4ae29e3c44f094249f29e2c56908954f0e16982d901694126241847f0c1e41228a5c0b1229602da1e8c3d104dd0a4619583d3028907de14881f6a77b0f4c1e893bd083a0f4c1e8811101614f061e4832a90c706b44314fc19f82144a0c5c18b016d4efe1e783a6a77b02dc28180b0a7770fc41d753a389264e8a917d22f016949de241934124ed4ee61f981fca76f0ff436253b599ca33b42538ce29a73129c69c53b39a560c1c6aa53b188021ec294fc299253d4ebe1c98cf2a75b1e74398534d898a120c9a6847ea7130d3c9c44d17850a345a9d5c5e30bd612029d4c5970e954e9e2c98146a49f10ec9278516a4f31704939927909054e962b9804308954e8e24c83b0a7434a5c241539f8b2611129cec2cd054d084e1b182128e3b01e438e48638f6a218a9aec1b126b921760d8885ca0f706b483d50018f724002130c4ed04c10d861ef8360a6e706cc9b9512d810244b278dc21d1e35497e01f925ea603198498052f983724be242dc3b510b54a5622d9294a5af4b5c23f4fa380f23e8a87acb3521e923861e388e0901306c4404539b89ee4e322e5c2c50b954df615c937ca6430ddc990533b837a4cea7fcc07b1ff13f2608e8fc8a28300748a050118cf64042932c36b24c94a1e14a9286821b4d4408650cf878a433a466c7b711994dd62c593748d9b13d436653258bc24c925a6c03d169908b62a4842a845708b4210822a837719ec0dd53118b164c42994c08526513e560918f94a66702049995293a5264afa939c68124e54a160419284a507020c94152758dca49d2938c6e324e14a7614c929ca73300c40ef48738bc221ca9c8c68527214e1e0209386a70b04849c253538b2e4d4a0dac08503694ae633492b8a673100c99c52218cd248829cbc59b24cd4bbe1c38164a35316448d4525987ee4bba913c5f124b1477e3429226a36b16748ef46ef8dde46d28d3c6ef234d43de2fa90f69fe706f47f952cd83f607f410d821925994e561cd831505e54e4e27e810ea723021c240538f87b217b43c65035837e40d29c6c4f908514e2e22c885710514e2609082f48b9713d407890d70d9917262e586370b914e1e333835b03f94e16374835305e94e0e2c386730e7d4e0616382a6a6ff0dfc09f832c86c30ed41b087c4a6fb1a8c3674d379a5a351c2538d36a6f70b241fc81e5054d4c8e210841d26454de63229377892210a427c847ea6eb0dcc39f5373876e0af4813485d8b160dcc42e53718102120242ac85511f94dbe32f90cca6db133499746cd858a1b3259cc5d30eb216ca59acb350ca62ce29b5c6f30ea1491e3069246a6d323743a053678e4a1d3a9b2c6830ee9213604580f4867f2164426833ea6c722ac44f8556a6c320440cf535f8fb21f129aec36526b722fc0cf500f8f3a1cc4956900ea25b125c88e8481260a190c21447c9894e10ac216844f090a1f2489651378bca44da9acc5e9245d4d5e1cd82f7002a09328b2c07722c92bb60d781b3035a2a5402f8aec812f06bc0d98073012d)))) (q (q (ReplayFast.packedGroup 6 0x438c13a841d159a2bf40ca8adb0be62b54234869116b12a4e58f8b290486020c03f8087002a003c02d81b103660fec97b81a90c6e18ec30a861f23ee06548f9841d07b6043c549877100ce2a3c5468a890eb210945af846915152c7e5948243010601fc043805b036206bc0d981ad15622a041fd92f703525334564863b0c3e2b1c08791f915821a7c16586c1163e2d6c254845f16a9090e5948243006a070485e4b4588d22d7a599c06506ee53e2592c035217909de8498740848706c402d81af035a2ac412183cd03662a0c59481ab04ee17d43c7819520e6040c054943708464eec566837715a22b2c571c1c7164909de0d8805b035e06b45588243079a2b84571827729a62b5213bc48500b6090c0d681b115c22b8c0d7827715612b8e0d881af035a2ac41e681b3150606ac08180ab0152108c9dd8ad5159a0ddc56881d10d322b2c0e38b4484ef47cc21642439652016c5b681b3035a06c454181af156206ac569951515c62ccc87b8ae104ee19fc12187b1159a18ec30991e915b62b743ac868f16d509de02d81ad036206bc5588b2916da06cc54181ab04ed2cce594805b16da06cc0d681b1150606bc55881ab0d0609da571c1b1035a016c57181ab165206bc55881b315062db4a8a8ad32a2e09de1268b3307ae544c13b5517836606b40d88a83059606bc55886830cfe090c87b8acd15c21d5c5b586990d1e2b5456e85030db1545612382d107ae09dc1d7951386ea4b225b6c1b1035e06b4558841907f20fc41fe8acf049e51045698ae30cfe43dc570875716da1a943508ad7232e2b72402c52b100a1dfa02dcb2902ea016aa88c50308512cce127824d05960f5c1d7405b829e07040d781ad00b600d40a6951300ba54445768ae7218a006c03f94cd15e619dc59954cd8a125332a88c1c12a21544e0e081af036606b454a9511803617bc03f8190aa1f053400d550d82a606442f4814d0a39542e2cf91faaa1301fc1338246aa0f098ca82c22303a5540e1e994ce80b70704215842d089e016c57685f3029a006c0528190a8b700b49fb945aa98f1b8c18c94c6a7ef00b49fb55018a92051aa7cc3d7075e0b3ca7c51eb859e47aaa7fc5ef0a9553f616882d503a153ee1e6902ca9f30b440324adf8cd2480a458c3d70146063a41bc1b1035a2b7c568425f8a6653120dbc2bf106e232c12f82851161062e04081b707624e8c0c553bb86ea4eeaa7bc28503bd45161479144a2d3234c7c78f970062154c19e916923a153d615092fca9e700d40ba8274a9e30d6c02081faa157075c0e982fb03fe42aaa77c143028e17bc0ca429d81060a7400d54ed8dc60bda9c4d389069e191c0fd54eb8d061dda6e4cdd31b9616bc6e454e980820572a73c0870d0a4bca6ebcdd91bca16bc6eb54bda75652f2239c5e508e6171aa6fd4df0b9153966e7877b1ba1538e83285c4a9c30dfc0ae54df8b8a179495b427785a202a413b54dd802a4032a6dc265062a075aa65c2192995235637b88d4a9a30ed4a6854d9807a07d2a6bc5090db10bb618a82eca72b1ba417c42ed873609949ca82ed05e153562fa8194a9a717cc0ca54d186d22162a67c13b20e520f641e890aa99b0b6408754cb84c6074aa64c0110dc60c6417a94c7a5220bdaa62c6e10a41530e1fc82cd075d5306021856102fe0572a5fc6e10a6e147aa5ec58d24ed52ee2f1858d0c1e0ec2a5cc70907aa0ca2a57d4af085552de1fd835ca96b4d0484284829d37167c1c3874e9ca706fc0de8e530cae3a6aa59d297092a1cdc24154b18c321ddaa57c42d252e1482a56c6130a4552ae30883b0a9530f541954eb985060a1c75c546d93c626dc34789e6a23706fc88d512380e251b276cc28305123b623f5c7eb2245513e19381d485d3353c0388cbc83c7208c42282e903c54d761f3935ca60700fc98147f58c161fd20dcc037037150ce27c944ea25301e4894507b8f6a41eaa10c07f2865480e01b9202836b02140da52798d0249e278dc4211e3523863db88e0969b020c5a653d5807e50829e7c663279d4a7e33f929ea79701e49e553a58d064f529bec4e926f94a4e33293a4a50b4a4c01e9284a94f03dc0198068a94b00fc8f6510d807e0214886539f8b3a4e7aa51c37f0655430e0e090c2a94300f4848549f806e4362a4ec8b30291526e14c866303f143360de90cca4ff49fc35e5455859e0f6413953e187960e9a5a6c667007a0a5c94293e1169944368869454a93313147f0517580fe45d2a18c07f2861521e041824c969b2d3414b9487251d40660e09018a8ab0214263803f28a93f0e2638fc2a92f04847015495867a45f2a49c11d188950ce3419432a9230c7496450f982d205827e7c86b10de3edc7f2915721f23f3aa47c0310a264a1e7e8843883734b040dc821d242e098c94352458cce49127e0c5531f82144c44688951f1e211c87c9156a14b42940b9548d80620a1411b50f985f60b7c0ea81ff1f893f062a98fc11f9d08de87c82fb05ce20fc4208f8f105e08dc0ef50f983aa075c0ff825121f2077aa45c58d0e6952260ea81d704364c22a43c357053e07f2943d287075d521616b86d8a90719f49b7548191e61e0a80cc6dd203151fe1a69270a8fb0b54088547b85063502a3cc37706b951de20187b2a8eb01ac033947385aa08a2a38c019232951be1fb83a6a8db1f3c7df546ba292) (ReplayFast.packedGroup 6 0x9d60c78423079a09d20c7c423079a10741778035026e027402b83fb00b608cc0d881b3031e4dec2f4418f826e02749fc4133826e02740c7862f006a0bbc09b805700b606c40d983cd04ea2434099840a84eb00d4177813700ae09d402d462f85de04dc04e805707f6016c11981b10366108c20e83cd282e17a6205848d821e18ec0d44423826e02740c7d4ef031d09d606880cb0362090c13a801a88172a1c542823515110bbe09b809d00ae0fec02d823303560f5c177830f806a53e2177c4212a2609b2130c2151056239a09bc14f00ad04ce06b801a813b015c0a7803500ae06c40d9809d01ee01f448690bc813b00d402b805b046606c409980a9013a040c09b815504862c9488d8939282e098213ac93904c308d449d42439282006a09bd4fb0682108a099c03500ae0fec02d8233036206ac0d98b3300ca2434542837726f62a1c11a8a89079a0bbc21192f70352006c16b86150c3e02940408a910d822a3c5468a8b0d4611a45ad405987f24f4202bc1b3035a015c019826100b204dc09980f701be2a6413c82c707ae2a5a099c05b0466015c019826100b204dc09981ad031e0f5c5554133835a04cc09d8add061e0f5c16880a900ba0754136413780b2098402b803300b608cc0d881b3035a2a0c56680a901fa0f5c0c78afd032a09b40938adb0bde17d4990925b15b22b84211813715a62014568405984c2015c01981b1036606b4128805907a6090c49a8a8301ee3eec0c7424387a604eca67818f0be63e9202cc26100ae00cc0d881b3035a016407b8a83029a0c3a02cc26100ae00cc121840b032204cc09e830f00be016413a430f836606b4187440b8be617bc121826100ae00cc0d981ad029a09d4187c911003509d602f84268487098402b805b046606c40d981ad15062b4407e827515a608d456783f925e2090c20585ef0be62b641878ad4881709840d681b1126a3f240c8430f835a06c41ed8ae10dfe18c4317869921aa23dc47c889911020c3c84e8190861f06b40d88ad70c6618bc2f48adb08d21232121c1ad03622b5c0d98a830356090c57e8195075e2b5423e8adb0bde17d41bd84690e2220dc5ae4275879a0bbc13a426180ae016c0d881ab036606b400a807d04c20c3c54180fd019a2b3c11a8ad3079a4eec13a430f80ae01f4187805f00b2102c0c885ef084d102e02b830f00fa017c02c813d084d0c3e02b807d036606b41878aa10be605d40c8430f835a06cc02b826100b601f418783cd153e08d454d80db154602140ba815303222a9c2f785e9154a5434554850f08d22d5a188c8f7207e0c42187c6310c5e06cc0d6818f032a049c09d813d0be617d454e8aa515422ab434c86ff05bb1f5c86a426180ae01f402d81b1036606b41308a8315320f5c16e426180ae021403e805b046606c40d581ad01fa033c13083d7116622c41368afd032a4c842fa8423075e0ff43b8830f15ae2b5456d8ae115a61d645a2430f80ba04ec0ea426180ae01f40d881ad159a017c21480598be6064409e842a80af01640ba805904c2015c187837900b606b4205809d0206108c549814d159608d456ec97b00352b2e4c1801a952709842058103013a016402b830f035a2a5c1e98a93155725eca874a9384c2102c02c8057013a040c5498a9786f206ac0d683af07f225f4a874a9380b2098402e840b0156040c04e808b00ae18cc20881ad082a0f6c5498b0315fe2c0458281c7091d2a4e02d8233054e06fca87443d82461472205c18f0322107431f810e84c30c3c02c837900b608cc0d981ad1532098421e8153031e06445538415083a0f341ed83d30bde17a454f8aad153a2a94a868aa9046a1bfc287875915362d945b190f50559098602c8175036606b41308aa1014a17cc1878a9900b2016c11993cd20ea105420e8a9f046a2a6c153814d223509860d981ad061e2a6402c805b0466121405a801504c22a7c1f883cd074e0bac54e843d02a641d455385ef0bd22a9428e8aa90816143c54b81d1038e2d0a21ec17500b1102e2428063084d09861878485016a005404581b3035a2a6402c837900b608cc0d5823515364dec54b840b027604f40c48a9d154a530c0e382611555102e0d681b304662a6411a8a9b26f62a5c1bc815308160f4c54e81d115c5102e0d681b3154e2a640d594c320e62aac2f785e90d222a9428e8aa90a1e2d82187c05900b606cc0d683d7087a244416e80a3006a543a16ec2330c5e103420581b3035a063c57e8195024e04ec09e8aa90bea2a745528aad0dfe201454f83f1075a0e9c3a982dd061e1dfa402c6ff0c6218bc2058759100901660d881b3035a2a0c02c843d87ae02a421e863f032901660d981ad03622a0c02d823303562b3402c8ad3046a2b3c9bd83f905960a9c5658add075e0f4c5494add835a06c456683751527485c5718ad080b306b40d88acd03662a0c49a805b04660fc41e682ef074e0bac5688275013a040c00d911b00b20a9c56581d1159e071c58c8283168110f605490f284eb063c8f98146848702aca69405b836206cc0d68b2900b6090c0078015010e01fc0418b1f15262a0c13a84fd272647e420e81950c6e136421e815e84eb06b40d881b31506533456e800f15ae09d48fc863f0a06065456a83d7159a1a4458e8b59095a12a45b4851116a509d60d681b103662a0ca668add00c2)) (q (ReplayFast.packedGroup 6 0x2c161148abc9607282400d4af195e2147a580c42d085612149114aff802a00440714af789f214140dd4a2d945a194257acb35298d2bce59a94c895e32cd4a574aef966a50ea02ccb3500b11c8659a8720891b2cd42464215966a0852576cb3529851f5e59a87d695d72cd4a5e4ae9966a52d2573cb3524ed2b8e59a94e695c32cd4a5d4add966a4eea56dcb352965088e59a822295b32cd4a444ad7966a51aa56acb3522e92b4e59a942295a32cd493c4acf966a4e8a566cb3526992b2659a934e958f2cd49664ac5966a44b2561cb3526052b0659a9308957f2cd49794abd966a4c7a55dcb3526692ae659a9296956f2cd49484ab5966a4a3a559cb3525112ac659a92dc955b2cd496c4aab966a48a2554cb3525c52a9e59a9294954b2cd496b481f966a207a2decb350b792a8e59a90e88b6f2cd42db4aa1966a41c239bcb350e6d190e59a8642953f2cd484243b1966a0ec21d7cb35075d2a7659a8a9b08fe120c21294bb08892a6e22d8a99892210a254bcb35007e021422394bb09052a561a99394952702149b64a918f6a0fa485d4867805e219c9284a8f82be2a361bc817e95172cd4091845f0ad2111c2258647087e10ac7ca915309ee14b4a55443f887e10a2237c5af08dd2a2604292fe950f1f447cc47eb8fd61f2a542c283136d2a0e14c92ce950345b49ec4935805e1f4247bc537298923263c7876c9163199481d48a580ea425a44cc6ed074a0be2415c82b00a5221e0e090909103070401d909090eb00c43e7939890e319f432f8ffa904f209c7f54857894e3e823e6c7cd05cd20de35a873890571f843e34829a2ca209e7c8917c900b06fc88f47f982f215040a247d78e42450c8e983b08e4314fc2a283b08d5b010c95d46ab8dd20bd2319c3850c630b3c117462f806647b22f4c6e3238d16ce2f5854a896b086c18981d4891b07540eb821925451166975874e88af191c0f582f4844710440fe83ff075d01b611192fb00d9108e0fe8037046110460fd82c903f910362c985990a3d10262c98166866701049c4430f85aa044a119c3931b8d08562c685ed076106ae1fc83f3082e105419983290dc60be20c7c3fb02c504e60d481378076058a099c7b11fe21eba07ec7632671033e01a815c814717bc1eb80a320e604e400d40cb8b0e013433c87f901e502767068e0f0b5e386a02dc4690ba2218445285b280af02740a780cb0066027402b81af036606b454a895700b60334a87405b835e015c0d6809d03662a5402e8ae7019603fc07e895715da00cc05d805b0c6618c4208840d0c56011c575813315e606ac4438137042a063c067421592ae02ec22b88751056085414284b5019d04de1bc813704661b645788aef0d3a085e21884b4819f2bbc067950e835706b40d78057008e016c04e80cb15da06cc54a80ff00ba2b9c0998af301fa18cc318840d11be21c41878aef042e06ac57b87130e4e2bd433c873e861f21c40d781ad0c6618c422c823392ae19e4187421790e2237c02b81af035a2bac04e81b3152a017457380cb15da02ec1bc86330c621034204862b008e1a940d587132012241c44484b508622bc409b87290e7e2bd20d5c18f08ae19e4a858af4826706bc0d68aeb0c6618c4208840d0cee04cc10a8285035504ce33b89571052209c42b88c908ae4df47c4842f15de1a743508af707fa18743d88b070f661cac81e40cb813a015c02d8633082206bc0d981ad008e032c0998a9515da0174a668ae715e619dc1198aef27264bc41688aeb15d2085c41388c91f121b44143825b1625085e208840d042a085c1418257162508ce33b81b3035a06bc54a82330c6618c42118af707fa12349be8f8915d61a7416582ac891b233c42b8457031f10c40c744238cee18cc31884110d3e06ae36781ab119d102e3198411081218ac34f86cf04eb48143cc40cb813a053c065809d00ae06bc0d981ad152a2bb44ab805d020a040c57382750cee19e4579830f95ea1b64356859f0d561c8213ac1af00ae06b404e81b3152a01740818aed00b608cc023827503b2505c575828316350bbe040801a84eb06bc0d68ae70c6618c4208840d271608520d5c85708b1032e06581af035a015c04e814f031f054c57841378cf22bd4394926881971534065809d00ae06bc0d6813315da2bbc2188b2c8267053c04e40cb813a015c01c8447089e053c576409d80ae02740d781b1035a2ac41fd893303662a0401a81550036032c55a82d1013e1232065c1b1035e015c0d68ab100b602740d98a810466032c0308507156604cca66810f158e10741658ab7046a2aec57d902d0c42187c1758ac90d822b0455c94fd0d3e071c5a34133835e06c40d98057150200d449981ad1562055404e801b07f6028404081a9157e185430f8ac5158211a459840cb806a06c40d78057126606b4558815500b602740ad8ac3003606cc5408233157a01ac16a937b156e08d455d8afb0c76185430f810f158a2b0422380a1010210c455f846916a102760d781b100ae24cc0d98a81035a2ac401980cb2179015e02b8155013a015c1fd81ab02660dd41e983af026e03f40d48637032904de09b805707a606c40d9805b0466063c1fd81ab06ea0ebc13a82c9006a019213ac30f0815063e17594fa826704dc02b805b036206cc1778035026606fc21183cd031e09d420580d72179) (q (ReplayFast.packedGroup 6 0x19340e181c1205617547d285e52122062a37dc9b3119a25622d6c9b30d1e26ba24cc11b05cd062e842818b064b022c0de81c10df6407412d8dc4831700645b48fa50bca425c842864f22a640ac5b685d50e1218dc2e6818b12ea297c5148a71078606148388325100e16b4287875b102229a453f87250f5e4ce41ee819d1329062e7d285e5212e2db445a818b143e126452c48b596d23e942f2909712c625bc24cc759064b3a54842418ba10a0f147d285e50c9e40ac5b685d50e120e0431b85cd038606f485d849903160ca420a83250eb21d5c4c78a7307c21ebc0c28725100e298c408860703390c960e181bd0c9e40ac5b685d50e120e0485d849903160ca420a9085078a3e942f290970c6e173451189830eaa180451581850f5e201c38987251136288428785790aad062e00c8b691f4a179484b90850c9e454c8158b6d0baa1c241c086f31fd618fc31e8637037a0704093832511c21a3c45a8a23190a062c6e48259197f37ac2d78dec916b004c00b81c10eb21d5c536898f14e6321405882d9075e1b6420086af13c203a452682350186337a24cd0bb002e3e942f290850c9e40ac5b685d50e120e04379863f0c6e004c24c8127064a23843478cbf0eb21d5c53688b514e532fe00b8fa50bca425c327902b16da175438483810c7e18dc0098a23144a1d5451588b5a5ee100c1d787b125be0b6435780e2893342ec84283c500322da47d285e5212e193c8a9902b16da175438483811fd618dc2e681bf038606f45b28329082a06a485e8c850932424c11388b50ffa40140c248b5916a1d644a690e9135922d600c8013002e288c12189a1197e22d2874c12b0b0a0dbc0b750bd8c6e2da40e181bd0c9e40ac5b685d50e120e041948415035242147f5863d02fe424c64250bba10a0f142ea86f30b9a4c9484ec8fb101a0612849c01727c942167d285e50c9e00648a98b690baa1bcc8158feb16da273c4e290932109425e0e181c10661424e8158fa50bca193c2ea864d03860704848d1370eda0f24a375085838607048428331137942164e4895b038607043ac93251c1638cc6fc88f111f60e3c2878811101a271c0c1812b127205444bd8601033940ee6f88e0319370e4c7224c6798ee0e4c6334c85837a070480e8c6096d32db482645d596da41340de81c3065e40ac5b6864f003219340a2837f06560f242ea90650ee917565b485d5038606f45b6832f003205141bf832b07920ecc20e812720563fac2e69065228629c44e48a23207624a404690e51996203464288fb193540ee31f81750225388e209880d2181326e3bd8c9a990b06f40e08c8504b2327264dc1c303821dfc64d83931949332e0e181c1198632841c98c9696d31754832896e8df706f40e0901d1b9d175600c81c3037a2db4197814506fe0cac1e485a30c9a193c81587751fd6175437d89c514be2da450f46fb8c7a0dfc3a6864d038606f419583c90c9e40ac2d1877516da00642908feb0df6273c51490711d2a143c3ad8a690e4a29fa37dc63d06fe1d3432681c3037a0cac1e4864f2056168c3ba8b6d003214847f586fb137a06f40e08e950eaa5394515903b0e4a1dec510850f1c551bee37d903e96d31d6474a45d58032070c0de8b6d065e05141bf832b024e40ac2ea8b6912e625d437a896a96d32db481583c91996193432785a30eea006429083b3083a3fac31f81af0306203471189cf14f6297c3dc8e950eb629fc838850f14d2497450a836707be104c15f8b68a0e3070c0e08b071bd93a560de81c11c8a374c12c8df89c4706f40e087591c8a374c6fc8259138a1bd44e64ccb9452289c37a8a1e8bab00640e181bd16da0cbc0a2837f06560f242d1864d0c9e40ac3ba85f70766107420a8feb0c7a18dc7118acf1d2a40fc4de8a29144e287c3db85830baa28ac3aa8cca8bab005c32685a3090618fc31b87b1099a1abc08781a9144a24744c184f5011a175281fc1c30382393c6fa83931c0d3a56326864f0b461dd40de895b12ea258c3ac8ccb9f0a3a5412e8cca9c4700642d1864d0c9e1dd42908e231c5e16bc727503b9c8209646fa502b96da4caa80ed01d04ba095c6f8501d98de09646324ffb80c6415a7f8c08d011e27027f5cb6d037a07047ddd14304e13e965b6842c9f4306f40e082709f33011c0b84e0d874e1dd265fc753037e06f43ac8dc91bae08144d04ba7837e070435982a896db18fc31b81c3037a2b24390832e96d7197465f4b698db629da5b2c1c3037a1074210832896c725d434c896696830fd46d74b0f97c2307419e8bf880af06fc0de8057161e2d041068b0c96c30dc433a873e96bf0b140794b5d883a10841964b59823e14e45784b578cd24ae49a38b558c220ec204fc00f02ea53cc04f806496a7005c80e4b518c22178c2968ad30762190c8c14b4d802a003c22686470a3d2a360af81670b322a325a3c04327892d165a1862108062d3494287b29687188420186830cfe1ec259ac1bf2055223608c883f111a453a599c11d02ea057a540c553022a20fc4228f9711262a02110c21f04420eba598c5f507b641ca596cb2d178e2f541848b98965b2cb45ff830b17392cb61838305174d2ca660d8bcf060e2fe2592c6e50cf64ff258fc617085213dc5514b1d8a3e47c42914b1b8dc214dc5784b1989362a8a589c58d0ae92c1e71983931bfd) (ReplayFast.packedGroup 6 0x62c2f188b50a650c963c1904d20ca1e0c0c58183037a07042fb849d04e226e41928c6091c3360c12d8c46919b08cc45bc1bd1ba51e0e0c1818b0c9e19340de85e3116a27b43c187750726374a45ac18b13fe062c2f7895f0bd627c40c18017037a0c2c4dc80b70d32025463f430b802e06f40e0827107960c2a432c64f0c9a06f43ba8dc88f0727b44ff864f0c9a070c4fc8775116d17d612e848b26750efe4e2812f12b5060e32d8182861702cc168826e830718fc31b83bf0e420efc0c181b7038218fc31b830b15923652185c3bf030606dc31f8637038607046c7830b15923b6a1dfc183036e0efc0e181c127e63b5a1dfc183036e062c3278019038607040a485f50e1e3b5c1838f00836f062c00c83bf036e1bee8268148836f062c1df864f0df606dc995870e8df70efc327801915e2062c1df89f503823bcc2938d92877f062c00b81c10bd617b42f785e313e2257c29983bf137202dc2e6c095192d14ce4fc89ff0c9e19340e089ed0eea1d646fc41b783823c020c1d04f037a07040db8fbb031614cc0c181b7836e4cb40c5853313fe005c2f585e30df60efc4dc80b704ae2dac1e385cd0de642743c146fb93f227fc327864d13da1dd43ac8e44830727d432781b7265a1c3c4ff81830c7a26e437d926704ae24f44fe812b0dea238237dc18b0a66060c00c8149236a27bc31e838302fe017448c84f3008e27d432781b7265a1c3c4ff83c70b9a26e4933825704a627f407a86f529021fc2299d32d031618fc31b864f116a4cb40c5863f0c6e070c299872103911b461c182288d971b2c182830b1e591b2e6db83071b3909de2c38276836f060c0db82d70c7e1b6a13bc36d10ca1bdc13b41b78316257c9968183037e06f429985eb036e175620e8547883608a2299c64f0032070c3878149039106de0c5895f265a25d41e089710306173400c81c30a66050c0a485470706178c4b781b7212e258c3ac8f39060e3e120dbc96709da25d432781bf002e19343a987750eda1e041fb81b711f114ce4b8896709da062c4af932d12ea0f040c185cd0c9e06fc00b864d03860724379870f0e161e0c2f1838511f214cc3ba876d07ee06de55983af016e256c164825712ba06dc6454533a12e23d46b64183a65a060a170c3d9037a0704169826e840713b436841c983920c149fd41c99b3e0c1c6dd41838316070c0e085d505c2178c0c181c913fe257c4ce83c7035e080410182070a660cc40c589ff0f6e173432781bf0c9a07043a9876d0f020fdc47c88fd1196409c14089d305521a7435886cb13f514ce0e181c10832222a0e4c18305c2178c2f5864d002e4eac2ea81c3038207241008203040e071c1df89cf12b627044e481af0df60fdc299888b883a0e9a37dc64f0c9a070c0e0876d066114ce1e087b70c7e17341fb85330d3a1bec4e586b10d5e26dc4e18283050217f42728469204e222c25946fb8d3a0f040e184ed0d96400c463828111e626dc3c186b9060e270c2348f188a6706fc0e086d90552272c4db84ed050a437a1dfc64f0c9a0e460e181c10a650726327864d038607040e48391077e14ce1e5909728de1db21dfc017038602dc65043918116095c7d0899883070b842f185d50316193c32681c30eea060c4ce89b3134226b43ac8e0b03930c1418386fa8307005c2f1864d0c9e1dd42f5818b038608041018183016e07240e389cf137a27244668390839327b44dc82571995060e10182010bc6062c2e683bf039227fc4af89ed078e14cc1c781828723178c326864f0eea17341da8183060e0e4c72785471ae9060e326864f0eea070c1c881830f6e14cc4b787590f022d3c8a645338f6e06bc7114183838625d453881af03062cac81843bf8bc6080410183bf002e193432787752756062c0e18ba713fe28a45388305061637f4705903f0b5e14cc6ff4ba7840608042f185eb031617340e187b711ea06bc1e38ba713da27e43ac88731c1623f41c79026974f1edc1038203040206fc0e181c1060a0c2c3c188f111f223f444288cb204e0a041c88a231436275c6429381058e1a7405d86cb144a2e9c50e85fd16d3139423484b287230e4470548f58bc6062c0e1895f12c625bc466c305116f1d6470543bf8c9a193c3ba818b0b9a070c1ee8fa1011622dc1df87b7119a257c4b1896f07820c141858759169e45343c148cd8f6e17340d783c711990efe0c585cd038627fc4ba83bf060a06bc59588cda062061245bc64d0c9e1dd40c581c3116e27fc4ba8a29077e23d459f8393165522de0c585cd0f6e22dc4af896312de0f043ac878111fa2cf481342e18cba17540c588cd05c226744ac812f13510b860c582010406081c5b482e113fe04bc52f42e1835e062c2e681bf03861edc1e3878311e223f444d902707ba0a046c68305022e0ce41c789f513d60b84095883f127a3e3c0a98379029e3e344fb835d12fe181c2bc87130ab13636327870f03863cb2642c1bf03822db616382a896d3081c0c5864f0e1e070c4af83051e5923360c580190292175437d818b0c9e1c3c1038db68bab19742ea863f0c6e06fc0e188cd16d20c145648ea496d3062c2e689ff12be0f1c3c188fb101a061404582571f4226e2466c18b0c9e06fc3878de08bab19740c5863f0c6e193c0df85d51b1a22d6564870e8bab062c31f863700321c840a4418b8c9e))))) (q (q (q (ReplayFast.packedGroup 6 0x41141378dd30c3624ac48a8f8b12221eec16183bd122e40c6061935c97bf24640df81c3037a07041368915038e395416f83a712392f368158de100320e041c3950110992f1e1038bca909b033c3a2874903860e141c0837b06be106c5e38701109a267c4ce89a91fd604b45ce484d837a2f644268feb17be282c0968ba1040e2e62426cbd9030606fc48c89f3206227d427582c117361614095817112be20040cb87d910992f1e327870f0a6e070c0de8bcd133e26745878feb0cae2f1a7f5c1bd17be0cf47f58bd697bf06fc0de8bc3060a2e6a5e6c1bf037a2f6481f8465179a18ec5f48bdb17862e6c5ef8575060a154c4fb503f8306004c324844d0ee615bc1d84bd9838606f45ec502b9bc2033c3a28013038606f4324838507020dec224842b0a92468c81f8a0513463d548158b0f179a081c5e3503fa07e013c0258912a07f19240098449038640ac5e68edb0cae2fe25e6c1bd20622f347f58305133e081c5d04bcd973222365e48bd7179e2f3419e855322d22232818c1bd13d62674587833d040e2f5a815c1bf037a2f0c32b8be09fd70c1419e8ba8961f06fc0e18b0e9f77081c5cd4bd997b22f1a7d2c1c303820e9a7aac049009e247a780c6190ed92f660df81c317b13b6e0e181bd178e39c422a8e769d4b2f5c19e8bc297b32f641038bf89d2b266c0e389b69bc3033c3a4801900260dec1c38421082e378428181111ba6058a740c431013939ce4cf804f1409374e0c183b1002606fc00b864d038219246e94e6f8032004c0b14de19bc210a2732c61b0ae9382e4e18431138d38264b2896d086225a24b5c12d025225aa6fec3b9264d378606787490306004c0df80170c9a07043248421082e141c1d8811108ca11346e9c61b0c3203a497082a89b77060c0de81c1011609b40cb8939012a24ca40dc9b3135a206c4d040cf8e920e1c1c2837b019d36de49b81db1275033e0c1801300d6019428383b10032004c0b1861b019d36361c7860d1b1923360df81c306ee2332368c2d7037e06f43684d8f837e070ca3c4d8d872636160ce94450f2d35f63dd82c310b1357e303860d14d534d637c836d0e79332e0e181bd02760ca25a7c01900262d3c30f861702ce2d3c69a84d50c2218ec0c18639153e187c30b8b6b116a332c6aec2851c9134d65a786110c76060c31c8a9f0c3e185c5b588b50032004c0b38ccb050633c2665c64f0032004c0df864d0386057c3bd837906ba0fc44eb877719070e4c7284ba787e244fa5a7c7830346004c5a78783002e1dec0744b4f8026005c3c1861b01d21864307864f0c9a070c0e08b4f0eee1db41f993be969f425c728860f116a2dac1c98567144616bc71847838f062d3c2b78e1896d7070c7044b4f8f0622d4327801900261934324844d1a6a0a0c5a789dd095a3d4c36287a30c263d5429189e10b5e3d1a3c1c78316d607040df82ab0c9e1934324854d0c1e186435d82cd054e0fcc3bb8cf1095244a452a8a1d0eb639425b5c783169f07040df82ab0c9a19245a78621034a2d8e9ce86ba8f0722d4326864916c60a0c1428d570d8a4a2c30c878296c7193c00c864d0c92277425484a71aae1b143d186190c26357429189e10b5e350a3f8c64f00321fc20d5cb65003206fc0de81c103560aa25a7c019002606fc32681c30c92057c3bd81670d8a23d61bc88cd87fa0d7245ac1c1037a39b432b8efa90cb0b2415347f18b2a163c28f45118306004c324844b0a22185c25e83b08f07006400981bf002e19340e1864902be059c3bd837901d20d749db8d568ef7006400981bf0386057c8c481668dfb193c00c851f0c1e1482011c257004617be7f391fe8bdb06fc0de804700921512277c4ef0bba03c43c088f30fe1178e0c18019002e02cc2dec13d20dd1516115899c8a6b04bc09689328a67193c0e181bd065e0dfca5c43bf837a06fc1154391935e26c433989a284bf0b3c82b41b78026019c3278019037e070c0de81c107a209bc0a1841b07b2089c4978a390e1627fc4d9804d1659063e5288431146d062e0c781a88307062c2f585ed04be0e440c183bf148e273c04a85328307062c2f685eb04be0e442f781b70306070c0de895b16c639e42a185451d1e0c246c143bf836e060c0de81c10a6a0efc37e8e6a877f14d429981b7030606f41df86fd1d1d0efe12f83910c9a005c0c593ab0bd606dc0c181c3037a096c4e0854509160efa29ac543031514ce00b818b0bd617bc12f8391016e060c0de85430a8a14ca1dfce731afa0c24740432594561a944eb425f8032062c2f1832504be14d40db8183038606f46e38dd10612357a1c8c64d031617b42f1864f07210c96326801703164eac2f685e30306193c0de81c10eea219451186fb1b89062e99581b70306062c3278019037a0704387904d029216f46c283251f760efa192c5bd0316193c3878183037a3a3c0de818b0c9e1c3c0c185bd064a096c8a18c828b7b450c2de46fb838606f446645bd864a062c00c904d029206dc2de86fd14bd17de1848e788b7b06dc0c181bd03821bfc4ba812f04e223844e74533990606dc0c181c3037a311c1848c78864b193c0c5870f036e060c00c81c3037a07047308e6b06121bec6bc41b7a09e4cb419281b7031627fc0c1864f003206f40e085330e1e27d40a48e6b1af21dec2938e6f0b7a3992299d32d064a) (ReplayFast.packedGroup 6 0x1e2e104838706f60e14107833f0c82033c0df81c3037a106c20b874b10c60b7c0e181c10f16013c7aa8a190a1206ec1d4478b8032004c00b81c30382250c121804d0752243428481ba84130e1c1bd8385041e0cfc06781bf037a0704210841705520824315878b1036213449d89430d4601344a78509121921360278f5513b214243518a349037251c0278a2e8f17070472981bd037e18ac00980170a0e038c3c5893b0092245a3c5c2870e8f33d432e8d0e8c573af41088e5a867f24fc73980490a0e246a104cdb703b6013c02489d90a0e245a0b6c01900260dec1c38163019e190419f820f06f605b4104433f8e4a1d2a104ca170386070420d841717b20b7c1d38a2a82db033c0de81c3165a049c320820f037e19340e0837b070e0d7c21084170e962ca45ec833f040e08245868bd5178a0c0c0b6862b0c52422a0b6c1bf03821a7415482851276275454887ff02d90cfe5f383071785083e067820f067e1d2a315cbd3109a2ff219fc37b070e1644737420f867e0e041c2899d070e24dc0678013038606f40e0837b06be106c21087470c56083c27e84f909f613dc27180651226268c4d783bb165a1624162826d024e022c85c462b8e8e0e041c2899d06f6267c06781830026070c0e083870836105c3158c2500d6141c1d88c470f3e184c3c583a91035311e3a381830c560e1c0098385184a01ac28383b106f6193c32485710e7130963158747067e0e041c2899d019e060c00c81c3037a0dec1c38421165a39bc0a18bcb0762044c2b680ab22092f2e2818b158a0e10a2426c307184918ae1c2874707022674067818306f60e1c21084171cde1c9431585fd0c361d261d886298a02189628284288bfb004c00c815c867f0e141c3893703620e044ce837b133e0d7c20d84170bfa189438986290a0e141448989af058a1eec7d289a105be0f7c1da833e8c5726bc48989a7002606fc00b864d038606f40e089b521161a7c154899b01c603049d98d028c5324dc4d1804b2a22244a312d2eb019e1d2a2fed2eb019e1d2c1c3837b070a4bac1078183076217e40238937133e004c0df80170382108420b87130bfa15b4392861b08ca26d44bc89a307d2012c4898111017603a40cf82a910321a7448490088bfb269c0c183b10c9e006400980170c9a19242268739135611943cf86131346120c4d685231d01161627e84f9122612ae02589a2877726944d78913002e02d44cc80910d222dfa0b9c305179d033e067874906f60e1c0b9820f8306006400983b10c3e05720b9d39b019f1d143a481830c9e004c32483850702105c2c285f90762033c4d386090c0617f44da89ab135a1ebc3b0870f0a321dcc2ba40cf8e92060c2c285f9076218ac31486230e8a1bcc32780130c920e041bd835f082e033c4f589f30c12180c2fe8a0113ee27e43d792590ec21d4c4f6870f13fe0f7c1dd85190efe15d447e8449204e141c1608918819f105c1af838706f60e041c286f30e8a033c2c2820f0e92060c2fc83b1083635dc255860902e512ae5ec81c30382282416f83a7143905ce067837b070a1d142c28749030617e41d8841706be0e1c1c086f3041e35dc5ec86270c4a005c32681bd0382106c21085fd188e141c27f8b15109a11fc1608127217205cc045880104da1f6407980bb095603047c58e951795311e2c285fd0c060dec1c287450e92060c2fc83b1082e0d7c1c383810de6033c1078d770032004c32484491b0254046234d818c9e283c50b8a0d0f5e15d43b085190e1d35de0df81c3037a013c024886312a618242fe8b150a0e39cc51d8a3305be496450c4b15923624c449482df24b224724a9ca2f0a0e248a431ce55040a084474f420f8c5618a431185f90032004c0df8017038606f449f893d126e251c30485fd12aa25343d792590ec21d4c121895305be0f7c1da8bd90efe395447e820f204d16160de81c1070e106c210858510c62c525e6c04d1285218e1c385851bc224344318945070a24dc1c0893d06f624fc06787450c9e004c0df81bd0c92071c5e6870f084a11244a1804d1d4a3b6a5e6c385070e161449b8381127a071c1288de1121a006400b841b0e02051c4a493cd1799311e7f58bd897bf35dc1068d80979b060c0de8197126614d40468c4690c70e1c1c28937070224f40c18019002e06f420d8421090a218c3808147129236ec5e68939016a071c0cb8535188d2f360de81c104dd218e48681bd0382106c210895310c62c56137893890c7121400b81bd04a2071c0488699016a31fa2c2cde1019e1d143a481bf038606f40e0838507020dec1c3835f083610848158bcd133e26744d3891309d62f7c1368999077a0af443189a50122161438089b30d32322c650833d198116164ce81830032051c4d481970b0a04b42eb8959162a401a431c1830026192427f83b108ca109422689a91572186c30c8585135a25e44da85cf10c52f7e1c28bcd134e37841c0899d06f6267c81580cf0e92060c00981bd0382192420d8421082e2f7c4d284ff07621194226904504de374c30d89af13323e2c4bc87bb057e0ef4818899a97bf005c0de81c108361084242904c979b2f348158de1019e1d2400b81bd03820e041bd841b0842105c024891b12322f7c81f904d84de02d281fc9231236060c00981bd0382192420d8421082e13fc1d88465089a)) (q (ReplayFast.packedGroup 6 0x1f427c8c6ed074a403400a82f6984b53dc7c88c2483c30cf40f0534d8f0a127a99acf8f24254cb66508c9f8ca6327a995c01516354c8e10282111b113a1674283091ce91b2e10886caa63f241444f8558a61306a40b0479b8e361e6a430c4f310c1108e2118228a6070f54381530189924b8297fc419074d4bee48188130f2a265c4f4931512614bce50089f312fe40cc4e952f19d2a071c4bd89d1138640ce1f590329eab06fc0de8f551f754b8e094812b13e94abe06781830c9e19243c592af0e860ec296fc2d70451412e326864925c21b527ddcba11f762e62572c7b5209516062c0858915c94b7638093a89cbb08141038bea97cf39745f382111d7d4b666cd862b17c9366e1028207183135fe6bf8db3060e366a3cdc3e90f3531f66488cb104b231f283ec7b50c0a1c6c83e470387021c0c19552d787de1e5a967c47f0b7e2c32966caa10b7e43aa58ccab90c1e2c6295dc50107614a8e39b8428a52f12fc01f845b088d3f662428fd8a48712441d851178d0244749868fcb09f2445a319c3271fe6513c319870c882310440fe92431aed2b460428ad0a52b1594948c53107614a3e059935901694a2627f849ea50b4c8c56e527d8c961c3293cc6470e1917b633285eca4ef116c1d8526789f2141c07052598c7e514a926c4bb08fd48d6814811d00820d3c18b8456979b02045e6522da7362ab258fd221163e49f2178c3ad05e1144e2a98512a45319ec0dd86c5059a505a911c64703f607540fc81ef03a52fb65f6865317d5487614f92fca40b183c2e34c1f9832194c60f513d854244f41fe81fca1cf099c00295090716439a7fecffd2799466603e9198824b04942f451ff99d647e63298ce8a3e337bc8f6c6531be147a6189881e9073190441c51c790da21f438e4bd5889a1dcc5ea5189858e09ba8bdc61523c10316038802701da03143e35175810a49323b4c64b0cca113439c861d07ee1ad43b4516d876a0b7c42d916990a20e5a86ac2bb077a104a5a2cb4525ed413e02f904e95bb0f2456e46ff8c2213dc1d843118dfe43540978310a2a7098c1d783f70802093a55ac2c9084210643418ab4a29f185c55151378b2e522a896c42524d9447e2b784c3088d445e3408ac9084a16fc2405105851e07d287bc415083a0a9a7ffc011001e14e47ff864b090210ac21285210a3a192c56d50e9a30a12bc88b9250984b0a148ff41f186ea0d7420a832a83df07bc0f88c24a1bf19a4916410b85aa042a864c1d725960b246bb50bd867a235a85dc383045d427e06783470e69372e08a811b022e372c6b447ed8fda031a717c42502ea427c03685030142043c390856f2175372e32a86571c5e372c2a483271fe6527421650bb807605d45998067034603fc39047678b721d9c1d88505219142b61ad938723c2059a0b6d0af02da03a284ed2fd06aa0ffca7442918522051a84bc41d08420caa849c0430891424607d80b2a11747dc0a24aeb95d61482842c0ff01c141862e08520a08f411c216505b8dc214ec28f504f859648726e7c6051b9d413616b904586ee0eba81fc79d0cf61af210bc4e7042d098633a826116c140ce30680c30d4a512a41ed009107a0a2a104d37d01860fac104503187ce182c0cf502ba0d60b1c20a82aca03b0eac19883f30495401e20087ae9ba30c141848dd09fd7319c6324fb38a6210b27d2cd711ef319646b64b53867a456a54ec4c50cfa2a6c33085310a5a2a741d8800f0aca5262566c6610ca22d4c0098acc95670fc455942338466371257ad31d21ae2d7a2f4caf50bd1103e3f987d90ffe22b420781709db70e141d74ecda41201ec7d94ea587960ebc1d182729d3306bc2f0920b10e53a0616b92c29cfb0db43a04e738e021d42731c3e1033d373e38a87968e9b1c043a64c61a03a31846e2825b1b9d3956830835c9c0f02f46f0c2b701e534d62c18d349ba7143c2fd93629b7713fc1d842178c06085a647c72522e52d7e27a8b5e98f731ec6dd8ee304ba323a63dce7d18f6096c7314dbb84b2095c6544db789ee416a6c0c4f306d64892684cd091d723a626bbc3c907e60eba22bc1d703aa0bc422b93b91565343e0228669260207f2623c0450cd207e491681d503a630961fc8aee97fb046c7034bd59f962b849994bcd8cfa27ae24b8aa486f701ec8bd430f8a5a40ca0b6c4fd061d033e1bd86490c9e033c0b689eb0c72187430b87390e952c362cd8a9189f20ec24f5c16d03064bac9cd83b0870f3d545e6890c82db060c00c801306f60e1c0b689eb076216440b149eb86f60e1c3c549019202081c7bc83071e55240676683071d45213616182bb1395206e4ee8a4f0d4229523c5c0190026057430d81628bdb15b4226420f8d620aa2104d0ad033d05b61078381070e05b4104893d0bda013c48c850713dd05b640d9511070e0e041c2833f02da24f440d89ef0b120dec4f584e3041e0d7c48c878b05823e2c05d890090370e1c1c08385067e05b41bd89eb0c82083c0678019002606fc32681c10c92108420b85070a0a1e2c15486bb0e961c940b1478b923227cc00981bf002e274c07181db01822e321d4c1bf0382108420b8f8b055202ec34e9234867f004c032850700d50826104878b0a0e0e1c1bd8385041e0cfc32080cf0032004c0df8017038606f40e0841b082e1d2c4318af705be0ea448e80490485) (q (ReplayFast.packedGroup 6 0x255c379852a8623006400980571d36057a16ccb0d085505960df81c1097212ec15540578c92415418880cf0032004c02b878702c9015e324864f0e72070c0e0902d0c92415402b81830c9e19343bb8611161a0b6437f842885b3060c3088181961a4ba2097c13d0a95015e0e186490622193c39c864d0382015c3bb83cf2059015e324864f0e720d6402b4093837e06f4114405786221d940e181bd0c92415498180cf0c9e1ce438981bf03821d4c0498057035a357c09781810f6a0fbc96b890911fe20640cf80bb24520aac9d992f307b60ebc15882d920662874a6889a685b3275ca68899a83031c4c0098017037a07045158a55140225dc4da83e1076a0f6c1b4818105c22bb44e889e901d24bc4061823519ed060652a81ad037e07040dd8a791afa20440cf80bb01860aac4f4412f80ae0c443249055019e193c39c8013002e07043a98181145629544bb83db075e413416782c90376206c4e889e901d2030c09741819abe192432787390e26004c0df81bd03820fbc96b89091032067c05d937b27662cc4599822a80af070c0de864920aa0c4498180cf0c9e1ce438980190026005c0e08753159626344cb8957131225fc1f1860507b61e5c1d788ff00ae25e482682cf05920b540dd897b01d2206c4be8911018204be11a8d1c80af0ac43da83e329a206cc02b840b12220b644c8409386221d9404987530e2628b43028627002600640af864920aa193c39c80170dae2b2c1dc83e30f2e240c48390050fb204bc09390c10bbe176c4c38425131504be4c48013037e005c0e0864924ae46d4023805f12f2244407084eb058248a415580f3018225f2049c71306221d943249055019e1d4c31380190026057c2cf8a6b132e295404985791ce62982049c76514560f843a983b90c92193c39c8a6b0c0e06744098851072e0e6440a889f1106401440881af066a1c4c0de85570ab2046c219812f1492177c2729327030a217c0498073164e0c148ad412f8c9241540e181bd03021c0c50086990de61c04530812f0a57176c2954699819e1d420c0c76514560ee40de878707aa4b34500808b1ba20602313c62714d6265c5158a551476181c1f084310af606742ac889f1029189e3138a2d0d321b5c4c24a2d8dae263234cc0190026005c2bd86d7159626241f18431263e1e5a188c64920aa193c39c871303060064009864d0ea61dbc3b683f102be167c34c86ff0622360c51686271b0a29fc51c8a69132a294c2bd8431263e4b5a6c2c95712da189c704896525ae15ec98f4d83838607049fc46278c46189a53fc3110c92004c0c1864d0c9e1db482a80190e721dbc1f8815f0b3e1a6437f87130ea617845168a7f0c4f189c302860920f628c253fc64920aa1934327876f0eda1ce41f880130032033c0af859f0d32060c37f8a2d0bc206bc18887b50e261d4c53f92d7120623cc9b5932494ff26344c4888b130928b6067864f038607041d383c90ea2109438743118c92004c0c1864d0c9e1db482a80190e72033c3b783f102be167c34c86ff0e26070c0e08a6b132e29fc52a8607035a1edc1d393e1083a0ecc1e483cd13a228044bb85e1111628ec7fd89b506d2071c5168311084a2982516c68f23aa29e2445c57b0862139ca30885e8d33192432787390c9a1dbc1f881c30382222c34c46d79abe0fbc6c24699945a1a74326864920aa193c3b7876d0e720fc40c181bf03820aa436b94371036184458684288bef1a4434c8a768393070c0de81c91b0617dc74746d78c92193c39c864d0ede0fc40e08a2d0d3a06fc1549055019e1db4009801902be167c0de85b70ea208a436b905b24ae206c27c84fd00d1206e40d920d0d4a1a8c53c507b9496262452a857b20f528b632490550c9a193c3b7873907e21db4009801902be167c0df80170386070451683a7083a508c36d84fb0a1203849144ae5838606f49e04a2d8c92415406780130032057c2cf8751085a10a43a9864920aa1934327876f0e720fc43b693fd1fae28b4009801902be167c3898183037e005c0e181c10de6152493d925720ea118402f93f3076217e430880e1074e0aac1d992fb11e61dfc4ba89cf14ee24bc52989e7012a1a4406085ca945b033c327864d038606f43248a2d130e270452383c527f61bcc9cb93c115c905960b2815ea86f060c00b864d0db2465c31d943588fe170aa11c183037e0704324903f03760a9c308941789820ec29fec1c303824f829fdc1c3038229245239247120623cc992896727f30f341d353f38bba177c4ba4ae5930e29244d289f1138206b46af83ef06d20aec57253e58f761ee453a53d188020fcc3b74afb8c2a2bea9e2c61928694eee3ba86130edd4ee61f8835ca6470fcc40f4fbb880603a2643cc33007a321a5efcfbb26462f7a4b8c9711c1225944ae89690d4619dc7a453b7817a351a9d9c97712ba40cc4b44861836615ec43053a98bca183c1d845b98c2216e425b83b0a6eb4dd42c590b5a16a05ba9d1c4630856166403347699552124424a8ab1155a40521a9c04303860d4c3748a950cca1da4328435780864d1a1a2c357068a0eba9cac6810b8211ea9c5cc2d04b634029c4c42d085213e4390537d8d0a2b529b6c3a3075d4c0631d867d260130960188c249feb0a0c8b2802d1fe94d7616483f903ca0aa29acc0450cd207e29a7c02b003a) (ReplayFast.packedGroup 6 0x37a42ac283050e3af2429c1bf037a33fc1028d0a8b0f06fc0de822b13be0c4493d83e38a0210a2188c9ab14ce06fc532867518320a145f0426189c60cd400981bf002e070413c82ab26ba0aa416582cd0176499c07089ab0562249c5328a3109420dc40658587009a22f4130427f90a606fc0e183e28277015c0df80190026059c0e183fd02be0de41ae879d0622277c09d827f0816214c1f1c3e31a09214e0df81c305060a1c751440b838607042058e5284ff004c00b88f08277015c00c801302ce0ff40df81c302be0de41ae879d0622277c599872714ce26343a9813b11fa28840e08e5307d6070c0de827f13ee0ca41e9832f07660f544b686f3073229a442a932484ff0fac3dc81ad06da0ed41cc8853109e206442c827f033523f6533864f037a07043b1928514d21c2c4fb86f71b2a39aa09dc98d00ae0064009816707fa06fc0e1815f06f20d743ce831113be0fac599872714ce06f43a988fd14421d8c3b5928514d2298c4fb85d307821bdc300836d027523f602384e314ce1ee44c681ad038606f41f0838d046a271c9a289f706da23f41d782b102121f1449387d91c0d23f64fb8a670c9e06f41ec8a690e161bdc6e88d70862306fc0e08311055123c607f80de88173b6468843e3850a34aa188c109002606fc00b81c105560b24933806884fb193c0e181bd07a60ca4854832a841f06fc0e082b50586277c1078a6482f7070c0e08dae82771edc0d681bf03821dfc47888fd1022409c0cf82b1017609f41d790f713bd015e0bd813b081629ac1f78d5f00ae193c00c80130c9a1d4c3bd816702be277c1bc83e30ede288411a819d138e2064170890914ca1a843cc417b8276102c53583ef062205ec6af80570c9e0064009864d03821d4c729833d141a057c1bc83e30ede28844bb8a0113ed25de0df81c306f20d7420a83e3144206f40f88ccb06521c1c4b6812714ae176c6fe440b8622015c3278019002619344bb843302be0de41f18777132e102a500c3b51459102e009801902be102c5004a4993d21c544f24a2d833a45fc1cc4a018382280250bca2b0e2a289a500cde90aa637b24e8c1830f1d265e02b80190c9e10cc00981c3037e057c1bc864d07c61dbc1ae841503061e3c00c94be92ef0c4402b8019002606fc0e181bd03821dec0b3815f06f20f8c1ae8415083209bc74d899712ee1c54515823513d125de513823513c916de2db8305060e36922dbce7f1af514ae0e181bd1afe3a140e181bd060a35fa0bdc1bf00ae070c00c801302ce057c1bc835d082a060c326864f07c61dbc3c78057062214ac0bd80130032057c0b3837907c606fc0e1835d082a10644bb864d0c9e1ddc2a981bd038209bc4cb85b71cc2196c76b45b7802600640af864f002e070c0de8a011cf23c8c12b851f081a16dc82d89d119412806009801902be193c00b81c3037a096412d8e7518f2147c20685b720b627469e681051519265e4e88715139925de326864f0ede154c00c81c3037a167c3a6851f1e46196c73a49038e2a1c6450b455594fa1c6c509417b8a5604ec6af80570c9e006400981bf0c9a070c0de81c10ef6059c0af837907c60d743bb83dd082a10642d1840b1da239c40bd8f1104de09644db417b837e070c74e81c11da2060c3268649050a0a0c789819f1a461b1426a88150982128426683b1113e3c342bb817902f6155403d84711b2e2fd48e7887e8e07006400987028a570064009852b0e0740dc0af452b80ae1dec3818a6b0276357c3a989df0a560fbc0df81c30382344468282852892491a295c0570276277c0c1864f0032004c32680c3017a292c29589268e07015c0c1864f0032004c00b864d0e0603a406f852b89fa0ec4308852a8e07015c3bd46d786fa2b92313c3f3074d0e5e28486ba8623015c5b580570032004c18883968817004c324840a872f015c31383971eca06f432d8e82872f015c1cb864d0c9e1ddc313801903061b5c381440b88961674205470380ae06fc0de8e5f0cb63b2236bcb4f20dd189e313813b00ae06fc3a98de30e060a0c36b877b13d11c0e02b81bf1bc6189c09d8d5f0026005c3a98cf10e06398c40c890925ae1dec07489e9099a3572381c6d71455189e02b88b4872f006400981670c9a193c1cb87770b461dbc31385250276015c00c8013037e070c3a9877b02be0de42cc835d0e9a0f746af81ad037e06f436b819d14d627a45158a7d1026205440887b90afa214446f889f0aae046c28a8895108e0b941da836d10b20e6439e827b060e397a1cbc057072d189e00c80131fdd177e0a0832e8817060c0098649268e2d54226413b8276262c4cb87b5131a181402b864f0032004c0df80170c9a070c0e086490ea61dec0b3815f12fa0cd41bc859907da0f8c3b7877715961d342d189930e2a15f46e789051216237c44f855708163a9c76e8285046a3cf44bd82e10d79102e0df81c3037a070408d8515112a211c172836d076a1cf45a48307204e397c13d8e6c8277015c327801900261934205813b0a570c443bb44338032004c0b3440b80ae193c32683970edd0f8e0df81c327710e5e00c8013062306fc0e18311174e059a188c0190026057a09dc019131a15e44cb8013002e1d4c3b28acb07c60c444c987151b9e240c482888311be34d44bf815f07aa14940e181bd0a660dfc093813b0656)))) (q (q (ReplayFast.packedGroup 6 0xb141db88eb13ee0c34506837706f226ac19f894b0cea071c0248bce861b0edc16281b307be0b7c1b0885b1196212442886cd061a09641ca48eb819e299c1af837506fa28344d583df11bb19d4801480f841e033c31d80570806193c00c870b06ea0dfc09c48078c9a192427e833b01a21afa3edc1bd038229dc4978a470fb6273a107c057041e4bda3edc0910d2231ec660855319690cee0df864d0382192427e88530d7d0c461ef9372841f19043a781bf0386015c201835d0c7651dc34e864900264d1c27181bd0176130431a8229075e0ecc373931b01a20c445068a67135629944938367041e19d440781b306750c469f284e3037e070c0de87db0622284c53a892d06c60b0c0d988070ce20cee8018af50676218a259c7d91112232c07884b309161b32403c1bf100e378c0d982c306c6070c0de8207041a39ec5af88ab86724d7a403c1bf037a201a188c4e311560c4450488dd149d22ae1b881bf0386246c49587190cea0b0c5b38ec121463cba188c4e3062213fc4558a05146a237638c880e91570b0421880ca901f06fc0de880e862306fc00b864d037a11fc1888a071156290a188c1b30c0615f431d84e303061d4c3fa88dd0ec2170c28688eb0e3228441888a1491d715f49b185570bba226c53b88db16c123760df81bd141e29b4455c719101f19d4403cec11d1a081457a47dba7ca138c3a9899f1362269c4d789130afa1c6430181b30fb613fc4d2831113661fd43b089ac8feb2da42e891768fb7268c1c884311e991b9e2608013002e193432480e30a121afa31ac4c10026005c149810101c50ee600981bf002e06f40e082c9044e4214153436d85920aa2188c5dd0f761a34905878082f705ec4be80c11221082627f847e82f7030c05f8916825f033c097413b802614242828068825f06fc0de92de8213004c32686490f4a0ebc36981090d7e13e4034405b8026005c06f84fd01d1015e478864900260c449a3864109c604ec02b81830c9e00640df864d03861d4c0b3815f07fa0de41ae879d0e4e0ee4291805b0eea1b9c0bd87b70e1608244c78a6f13f206b4303857d24c60db437b88e511d61f6c4b785d9025e2962104c64109c6004c0df8017038217ec2e982090c6a15f42bc896d0fea499c2838807055624b4408931513c918d60d685d30bf61edc0c186351156374c40788df0fea498c4fa854b024e04f44af83c721811fd62e9818314ba27f42a583c1024e04f486089728413264c4bf857d0782498c37b88dc80b70ff43a9876312ae4e344ab80170c9a4d0427180130c5603a410485090a0a0b8405a805b131e293451989291482272421880bf012230d202dc017002603a447a805b1326261c4c2898912221ee42e881b31115016e4b6805b0f72063c597420991ea005c326934109c61fd428382090afa29bc4f28a51148a29d423486a31c4108269f2897711fa263c5268a6d13c219b410448fd802e004c074805b130e26244c8891112fa11a435180c11a751fd69f28017002603a447a896d12ee1fd402d8987130a26244c8897d0ba211a43518b5b1115016e0d6805b143a28f41f085d12435016e0d688fd00b6276a4bbc017002603a44c989e511fa29424abc64d002e4d0427b84ff0a02140c315895692db15f42bd8a3692af005c00980e912da264c4ab8a5092db005c00980e912da26144c48991122225f43398431018234b24b6c957124627745278a2f017a19cc674495791fa245c05f93b491fb030c9da47f5931e29345198a6d11fa2782373c6410c76138c327864d0eea29c453d817b0bf61ee42be870b0dce13dc27f85010c56255a373c995035a060c52385d11ba6297c2a593890c56294c3fa89e687730c441dc86e692af265453d8a3914a629dc4f388fd8ce6082247ac6070c062622373c63b0306170c316c0170c9a4dda1dcc0570ed61d8400c801302ce06fc0e183fd02be0de41ae87270f3a23c4188813b0a1a4a8437383b90c5a23d44ab8975035a181c4b987b90c8218ec2718013037e06f42ab889b11b6498c42f895f0bba2d2c09f8b6512ce2a84281921891eb004c00c815f0306005c09e8a8d0322041424d928e8c5b060c00b857d0af625cc51b813d0a0e13fc947819087731924009934709c6006447a83b911fa181c1f0819d102a227c2ab862d0afa15ec9938a37024e118454648fd835e138c4c989950f7215f42f093630c06262427b84fb09f213f415789871322261448880bb0d1a19cc047903891eb06bc4c18a271452181c3dc857d0bc24d8a478c0570032004c0df81c30e26059c47a815e90a70b2c15347038dea4da2315c013037e005c0e082a905560b2c0704587802606fc0de9474862310cc00c801322de015c1fe81830032004c0df81c306ba057c3cf8261a06e0ec209dc0570306006400981bf0386059c0af83fd06f20d743cf813b0e060ec209dc0570032004c0b381bf03860ff40af837906ba1e7409d82610382394c0df81bd045626ac72e8bc5041a399a130c98d07fa06fc0e1835d0e261c9c533826113be0fac27187b9035a004c00b81bd0b0e0ebc11383b313560dc410787c5204e1f64473885314ca0c449c1862b24ce28c2429d4d72586249c518804d1c0d161e4ef8587077e26ac478862b837e06f41088283050e18aa108c1bf037a214c106821119e923c600980170202) (ReplayFast.packedGroup 6 0x294c63d85f71091177e2ef880a90b707040de8017016609c44908a43147a291c4b3933b0d1e3fc463d884998fa129c65e45d3859a015c00b81bd03821d4c2e984f709fa02cc13892f70176037442489211486291c50d896713b64cec3478ff1046a325a424c1c1037a005c05982710b9a21244ad8af912ea02444074849838206f4138880b18c2273a405c1c1037a09c47f893f3078e202c407c2bd0bee13ba2e6c1c1037a09c44958917125e24744878915046a1a342e6480b9396256c7f8880a900f245402589388ba71924327804d0e6a033c166871300ae100c31d85d30a061bdc98487db135e26ac4d289a7134625643dd860327e606bc44547db837e06f416a805d044d1bde3248013268e06f40e0810101fe03ec82b827101f9174e3248013268e015c201804d0f3a0e5400b83608b9703d416282b713c50eee4df860310c10ed60de81c112b6382463d4395837e070415482ab190a0b248cc80fc861b06f40e08a69139e0c3451c42cd809a1e7402b84030026005c27d850901960d82107c64f0c92427a07ec1bd038226ac4cc89a7061a268a065c1bf03820b34154404d80ae100c009863b002e51dc1da839500ae177c10780cf009a106c21081bd0382032c13789cc8197083c067804d14ea0eec02b84030c7651dc1da869d011e29142e984ff263a28dc3be8f890721023e04886910b9501361dd81b3041e033c9f28057080618eca3b83b50836108427181830032005c0de81c10196233c46587f7009a121440380bb0982203c047857d23361d8413780b5032a4fcc424408f841e0eec06588cf0fee013440380bb101e18ec02b94770982121446580cf27ca100c1da80fd083610843248013268e19042718017011e1f6c04580b52132094437b47db890a06cc0c181bd038209b43c787db0bba212645686031386293c0489098901f106c21081bd0382299484c808b012209b44e3408f830606f40e0857d0b16160c532894b14ae42642a5808b011e024409e826d12b5201e97b80568f030064009817702c60dd40a3404d81960eec1078057080618eca3b83b5083610840de81c10ba6013413789c08bbf02ec97b404d919e1fdc46288850d3a138c326864909ee13fc35f8f8b017601343be85df13551df600981bf037a1df2026c41b084206f40e082c101e203cc045804d04da26fa2e9c8c711e6233c3fb83bb00ae100c31d9477076a03f4107841b0c92138c0c181bf0c9a06f43a982bd0ba613dc27f86bf1f1602ec07880f301160234023822b032a256402689648bbf269c10b89a28ba709440c18017148602d43c78a470d1e0f14439878112ce174c57e8a4081970eec02b84030c7651dc1da80fd041e106c210869d030606f40e080cb14ca4c743668673146209bc3c784ff138e17dc51f40cb8776015c201863b28ee0ed407e820f0836108434e81bd0382177c065826f1396270498e84ff0ce626fa065c41b0d3a138c0c182bd01964c7493586730f1e291c27f8a388197138c00981bf0c9a06f43248a4309ee13fc35f8a4f146a3e2c21880bb019626bc3bec3830e83019c11545df8776083c02b84030c7651dc1da80fd0836108434e84e3030606fc00b81c10ea612143a08251057a02442ef80b511f21e3c3ec85f701e21b3464b8c8b01760a0c15389e28e83106c2108183037a070437b86cd0d1a09bc3c789ce8def106c21081bd038209bc4e545df890a060c00b81bd0382094404880b50f1e17dc3668c9718fe29dc12a85dd0f0116164e5868d139d0eee1078057080618eca3b83b501fa106c21081bd03821d4c1dd826f12290eee067892d1256106c34e84e303060eec3c7892e8777070c0de868f078a49ac46388f30efa21cc37b86f5121e24642ef8924876b142440340fd80ae004c00b80fd072b13ec98d836181c64bda188c1bd0382249c48a8923123e0c362188c7a81fb1bcc10780cf06be106c210863b00ae51dc34e801309c600640de81c104de03f4493892b125a24542be82bf061a19d448983770706058a186d23b0e8103f6407876100ae03f4379820f003218ec02b94770806004c186837506fe058a186c7530d3a06f420d8421038209bc1b081b30032193c29180cf27ca0d7c3248013268e015c1dd85850afa0e541868a11144a272c4fd8719076a0f7c15e9082861b0d841af80cf0b0a15f49f284e3058a212438c873d11c6239c46586cf0d9a19cc18689b9062227b2186c2c503660c344de83b507be409a186c30d0d22214650d84ff1431212631d8019133e0e0c09c4585a7ca284c53a8a27139a0c344fe4395838606f41ca8a11144a272c4fd82df0e32071c73d43bb837a106c21081c104de0ddc1bc833f077626bc4e589fb129e071c024885087770de41bb81bd083610840e0826f019e0d7c34e82c507760e544fe8a27139a0ed40e38848872b15f433a83950e810eee19f80cf0842138c0df864d038219244d889ad126e15f42fd858507764c6427b80bb283116160d980cf27ca1a74271864d0c921612424c37706f20cfc0d9864d019e4f941af869d09c6192442489b1135a24dc2be85fb10a216162c2804b0d7e269c4d18f8b09fe02ec3fa89a490a306f46e68bd0909306fc0de884912a215fc02490a517b222345e148498afa19d473e8395a4724c721b0c1b3019e4f941af84e3037a299c5328a21138e)) (q (ReplayFast.packedGroup 6 0xb1438a869f0f2a3d4c7b38907095212ca085c04d067e040427c81870c92193c39781bf037a080453c8a651256253c38a82c10092042c5eb820717d10806026833f020213e40c3864d0c921aec227864f0e5e0b0c33a85df0216255410085cd128d042e024810a8bbf24c449389530e2a173634f8f7a830f193432486bb14fa29d4496895113622944024869f0bc1040619f804d0202061c1d4c2cd14ea19dc51b42cd8cea19e451a4187809a0cfc08083870c92193c3978c1d030e08064a589550e2a25420c3c1bd179e06fc5f0820103822fac324864f009a1cbc60e8b0f09c6015c0e1810b14ea299c4968a1307f60d742e683a905062922085cc1d009a042c4988715124d042e0e08beb037e2f8460e8b0f09c6015c0e1810b14ca28341fd835d07524c6414189de8217013431d84e300ae240c1fd9319017606a2080c6490c9e1cbc4da89b1122626ac49b839113461c540258c1c809b1924009934700ae060c0df80170382100c02687130f3a0b34080872702164bdc0a7820f0bbe0cfc0c384a11796038c1548c85083a065483980b5024e13fc24985e3136224dc1c885f786e64dd22f1c1bf037a0e1c2f085e3094e2f6c60282071791178e0df81bd181a2f1c5ee45e1837e06f45e98d9b17c9177e0df81bd03824d74a398013037e005c0de80e309f21d020c3cbcb0bbe060c0df81c10552037420e8187024e41ca2efc013002e4e6c07145cd86de0b0407993190fe6299c3ff896d02e10d8633a923c830f29444a38a4f134e0dc433a93748217042c0de81c104e2042c5e58101059a013402b864900264d1c0df81bd030e13dc27f814f00ce08ac07e8387037a07046308bb305b7382c4df41878e4e1e7420184e3002606fc00b81c1085213e4230818705520d820c3c14f037e06f4115842d030607043a982b1083a0b6c15580bb030e1e3c38385490b9a291449089a5128a174e02493188b9b06fc0de822b012a31bc1ef8bdf0b0b16142dec95b137204a449c43df935e1a444cc41878c9a005c23f885b077602542ef83b5122502561e2809512b5042e5e5804d0f3a015c2018013002e02c40598c8509ee3ebc97b41019796015c201863b0032005c0858763020204e497b864f038606f4324804d0e6a4c0c06782cd0f3a19040098753035e32141ec80e3075e061c27c82cf029201a40bf41af8b7a272c4dd895b137a24544dc87bb058a0f7c0d7916c8b7b005c0588585837a070463043c788c201a21e2c3c7011a0f121e3c90f0122259a1cac8e104ae096462b410180ae040497b42af855e070c5278a11144a27ec16f8d248203013402b81010215061e06786411ce50406324864f0e6a033c20183db075e18ec00c94d502722cc409e8101116610b2080c101002e126c05a410b8c92193c0268735019e1e7402b84030c76006432681c30382042c97b8139030e0e549fc8774872b18ec0c18019002e19341ca850309fa03ec23f85bd03210e5631d81830032004c0df801703820c3405a81950322107409e82a920de12ec071430d8c76060c00c8013037e005c0e084f701c60aa420e819520e6124c2de418780ae4bdc026879d080618ec0c1864f0026005c32681c3038232141eb83af05a24f8483980e309761dd445985e31f41042e324864f009a1cd406782cd0f3a1c4c02b840300264d1c3208019002e06f40e0875302160c341ca8c8504e2022c059850709fa25c43a881af0de6061c5348a77148e294c51c87bb27e6174a1cac75300ae01343ce82cd0c92193c39a810b061a4e341ca43c5812a24821ddc5f70b090ed60df81bd191631fc1028b7e872b1d4c02b804d0f3a0b34324864f0e6a042c1868017016e004c9a3864d037a070423f83950a0e216c1da890f12b625a44ba8c7b01220f1463e84a9101d0ed6326801708fe216c05b81bd03820254405864d002e11fc42d8753219e193400b847f10b602dc3a985df122902567f8809512290e563a980570c92193c02687350f3a0b34085830d0851061e2f083c70efe23ec40684030c8218ec0c3812725ee04e407f817e861b07fc067864900264d1c32084e3002e13dc27f850300d21d443798395109a02c418883b5061a1edc2f0932511f223ec47987d9101a0eec04690e501ea049c0bf83868777271c1dd89c2872b100c0098017190a0d82085c0170b9a1dac324864f009a1cd4166879d00ae100c00993470ea6042c27b84ff0a060e541b045d38c06222a186c1c1037a09c41868a52821700643278523019e1924009934709c6005c0de81c1061602dc08585d31242290c51f8a4712ce290499d87bb0d1e3fc42fd8c7b196a153c74c45d3819e005c05b810b0c9a4d043248013268e174c42482af01760374430895b12ea0af42fb8091078a13ba430cff110c2272c4e782c50d1a0f1c2774861837e070415e85f7078632f464b8c8b09de0a144f34849819e005c05b810b0c9a4d040de81c10a1621244d38959133226b42348ff118f9212600c8013077e018c0b1410b8806192400993470c76141c27e86f701fa4c2402e810a8ba724bc48790cf12291736324864f009a1cd4166879d00ae100c0099347030606fc00b864d03821d4c3ba85d30a0e13e427f92cf0166216c2ef891306da17322efc1c1037a09c42ef895b12d231ec2fb80911091177e0e081bd04e23fc42ef880b939e) (q (ReplayFast.packedGroup 6 0x1b0c0278bdf165a1cfc094870b166225ca361c9b113561cfc025891301a6269c21886030ab2228c44d86c311b649949318959166226ca39fc36b038606f459681710de6200c47293108a8b015c3c186490c9e041c29f804d03060ec42ef801902721cd40a787130aee06fc0de87950f0216543f989fd127a27bc1b9880b02e2200c472873f0cf2161c2a2480b808e013c025899d12320b5482b47f3809a14fc0e181bd15920cba3c0c78113e91e5602b87830c92193c083853f009a060c1d885df003204e439a814f037e06f429285a10f2a118c1154795820e006402b853f009a060c1d885df0f0604e43c086490c9e1cd40a7893d0b422674231853f0306193c0df864d037a2f7c21692e312be41cc0c88b31079a125ca0e41398806167c39381388f07015c083853f009a060c1d885df0c924bac82a45df8032004c2e685de8f03193c0e181bd065e0ca43c387088eff24cc49c808d12191dae0d981b112191d06009801705a20b1c07147158026005c3268649052646ea381d0970db11bde0e08289050e394a36dc5cf1ba5178e29a92e31279177e0b1925520b117360df81c3296d14fe02b864f0c9a070c0e086150c421c0c3b683f5277d05f60df8ecf0f063d9a083c1070836013402b8183061a1c0c0be83b08a5f14bc255c387122612ac49b452f838606f459689fd133a27bc252c679176d0f7e4a489a9009224921dac1bf037a14d45ef89b11352244c4ac86f9011a316a18fc1c3037a36fc79d83051d210b0e5e7865d1835083e009806b038606f449b899d13460e44489804b1651041e107841b009a015c0c182c30f1e041c3109073076214fc3c042c3841e106c0c182c3063e41ca161c0cf041e193c385870d0a922cc2107c41b019e013402b81830c9e12941ba85e30c3e083c08382c30f1d083e2f184a506ea177c210804d00ae1d4c10783b50d5e465a1dac1830c3e0ec41da859508361e3c2bb8019028606f421081c104de033c1af83df137227f44af899d13fe27d44fd83c30cea1bda1efc41b03061e3c0de8421038209bc00981bf0392492429a8bdf00ca034c97b43b58836060c3c7861f076215dc00c8143037a10840e0826f0026070c03586db07be14bc1da8387165914be069935487bf033c1af89b1133a25644d9839124922352107c04d0306015c2f1861f076212941ba85df037a106c21081c104de033c20b864f0026005c386852f0b2a06a4035820f01a61b6c3d980b1099a173404a8c6f0e2a0e1c1ef89a48e2b004c0e08b7316f22e14a0d8b7a8bc712941ba841b019e013402b864f061a178c3868ac90e07193c32686150c421dda2f1c05708360c3425283750bbe06f421081c104de01340c1864f0c9a1e3c08393bb25ee0ec410791b10db6178a37bc5db0e05178e00c8143002606fc32681c3037a192435f80d100ca0ed40e48b2d24920e1c5ef85950a6b14d44b58948876b005c05889b912be26744fd89ff1232023434783b4894b106c20b80570c9e19340e181c1094a105c02b80190271129630a86210949177e00c801306ee058a2e6c0cf082e060c3278db7093e2a4c3d9933105872b2438641078836105c9204101838606f4a5140fd8c9e19343b783f50b99013631485e3009a015c08082010bbe0b0c27e881b0a0e033c3248013268e190432781bf037a1d3c3a887390f0e0fec0a783af0b0e0b4408382d50bc203f22f1c04d00ae040410085df058613f440d8507019e193c0df864d037a1dbc3b68afb0dee03fc2f0d2d90bc2396c1068e888bbf015c02681010402033c320864f0c921d3c39c83fb0bbe178c9c685cc8bc7177c02b804d0c82040406787510c92193c3a7873907f639cc3c3804d0c76015c0c1864f0032005c32681a9061a1ddc926906e8bbf015c02686410202033c324864f0e9e1ce41fd820109ee13fc2e68e73085517363278013037e005c32681c10ede1db457d830d01c61074154450b837a070482143c5837a07046408c9904b232f204ac3c5012a27021b6c1bd03820e54625430d838607047d44209837e07041b642018c9219349cd86ba82030134324863b00ae193408086bd0d7613048f04101809a015c324864f0e5e040419f8201037e005c32681c1179608249cd881b07fe0aa420e8421061a13fc23f84610a1515565288675149d142e02686410c76060c327864d038607040bf8b59074e5042186c057009a1924327872f02020cfc1008bcb04124e6c40d810b03820ffc0df82a9083a32141558013268e005c32681c30a1601a41d38777061a02c42aa85cd07220b3453e869f14e917360df81bd03823d347608efb1d1a307465c820504ae30922aac017016225a44918a2f14a2293c4e1808d0ce632e21b6c0dd055508261b6939b04110db60df8ecf037a3a4c0e083ff0556321408580bb1ef6081c48989af0722266427f808f13490826009801701c6082219fc1bf03860fec89f42098c92004c9a381bf002e19340e08d571e123d4c767828313be277421884a913b208247b3420184021554533410197960402161c1bf03820ffc8c541018c92193c026872f00ae00640098101030e058a100c90314d61c5c506418787f6363a085c1bf03820ffc1b641018c92193c026872f00264d1c27180170c9a1d4c19f810109f213fc35d847f030e042c4da8913135e26ac4d389a50c0a) (ReplayFast.packedGroup 6 0x14049a980fc825726644df81c3037a0cbc0d5812b138a1c1425289cc835706f40d541af803206f40a185bd03572e8c32d8b98825b02ac02b81bd038224fc0968271127104b64a1890d09e624cc00980670ed602341df8937070e0d8c58581bf03860f0c15e808d01ea2dc44558b7481fb06fc0098067037a08ac0e0827101fa268c49b899912260e444ac804b011a2df207ec1bd0026019c1c383a9182e196c5e740ab81fa02ac1b7804d0c36060c2c783b10a0a06ac0a8864d002e1cdc02b864f002606f40e08753025a0c343ba877725ee038c9a181ae825b00640a1861b0306163c1d884ff002606fc0de81c1083a106c582905704e202542c2812c81fb02ac1b7804d02a2060c327864d01fa06548f9919281fb060c00c91f681570dbc19481ab009a0544326801703061cdc30d858f076213fc23f864f003202ac3b0870b01fa039c8fb40fd830600640a1842d0a32419a055c36f065206ac026861b0306163c1d885050e6e015c327864d0c921cc435d80fd0eca02ac20c841d0f121c3428c845b1cc90f1615c82c5122d0dbe00b804d0c36060c2c783b109fe02d405983d70e6e06f40e0836e8653005c0c1804d0e6e186c2c783b109fe06f40e08329016602d41eb836f8a160dac1374329819e0134326801703061cdc30d858f076213fc23f864f065210741b7830d0eee170c2b5874e86df033c026858f26cd0ca6067804d0b1e4d9c055c1c1037a09c4026861b0306163c1d884ff0a0a1cdc00980170c9a192435d80ab01fa038c40d831f012a0f6c0ca431f838206f413881bf187a32641e28a85191906ae02681830c36163c1d884ff038606f419481ab065e1c1421641ab802e013430d81830b1e0ec427f87370a0a19341b780b502a211fc32481ab063e1e9435d436f837a07041b74329809a186c0c1858f076213fc39b8017037a070419480b506df142c1e8836b8e8206a2194c04d02a2193400b81830e6e186c2c783b109fe11fc282864f038606f40e0864903561aec201831f065e0ca438480e71b5e4792194c1bd009a186c0c1858f076213fc32680170e6e11fc0a886490a0a06ac35d8403063e070c197870708590c7e02681830c9e0064326908b07be039c8f291ab0ee906ae02681510c9a005c0c187370c36163c1d884ff08fe193c00c8013038606f418f80e3034202ac0d5909721160f7c0738aae863f01340a881830e6e186c00c81c3037a06a497b8415082e03f4195819506520b363838144831f06f463f8657196d05be29a85e312bd04b60df81bd17be0db44cc41078e4a1eca055c1bf03820ffc154405782b60132027c0130c9212fc224404d8306013429f83b125d6013c02681830a7e0ec4083805724ea173405590591cdd02ae02681830a7e0ec400c801324a9013e02681830a7e0ec43278019009e14b428f404f80ae041c29f804d03060ec42ef87130aee193c00c86490f06100c97b81390e6a053c0278127015604b42ca854102de063c18f8a36831f06fc0de85f70b0e08ac36a82cd072105be02b87830806192432781070a7e01340c183b10bbe006409c8735029e013c1ef80ab025a15042ca812725ee1c4c2bb81bf0c9a070c0de87750b86119c0c783730bee05bc4018587045623941b58a391346498c166870313dd0dae0e181bd0ce619e44d789b30db2498c84b899c831f049c05d8a67146e0dac0b787fb100222143ec818f0412034c4f2892d09e6012c6f0418f946e29440c784e70c0612c21b5c1bf038606f41b5836f13fa26c484b822887bf00640e181c1074e0f341e48142863f00640e181bd04be52a40a1425f824e060c1ed8141075e06544fe82b101f2022c6c0892c825b049c02b86490c9e041c29f804d03060ec42ef801902721cd40a787130aee070c0de82910de61c243b0817314de29742e78a670bf6143c096417386e642d498840ab824e015c324864f020e14fc02681830762177c00c81390e6a053c3898577038606f44a580ab0b2a0a444a486f30e121d844a685fb0a1e173c096c5570a52220c44e40ab829e060c1d887210b41013e02b87830c92193c083853f009a060c1d885df003204e439a814f25ee1c4c0df81c3037a15140278951015616844a18587077e24dc5ef8679025a218c182830915923a2a096c1bd02e62f62055c95105f602ec0c1864f003207042ca89490e1a34d437c88e3063e1f64055935d1d0224ec4a786a3128e034c4868b5f2132011c045825f23ee1dfa055c9510b2a252437c82fb0c9e1c340df81c3037a24dc2318b2d17ce1b2c1068e8a809f015c324864f020e14fc02681830762177c00c81390e6a053c02785a108c6041c02681830a7e0ec402b85df0e264bdc05d8019027219243278735029e013c2d0841f05f61c3400b864d038606f459686c30a6a04b4839819116620f341ef80ab0eea034ca1a46c386d615dc0df81bd02de200c47286c31a6a2f7c4d446c3837e06f45ef89b0883f06fc0de8e8104560dac2bb8183037e06f4023806102e208a43fe88011006107416790050fb223948398535083e34d452d8b5f1249107e52e8973125a27342ed90e4809f192432781830762177c00c81390e6a053c97b85770b2a013c094c587077d013e3898183002606fc0de806b009e28dc4d1873f17be0e1c094896520e6107c214404f85f6193c0df81c3037a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x438c1668095187903c602681830c9e19347d080f1015a02a4186858f0a0e0ec4307861906161dda1c3c9811412030c4ea430d9f4203c4056842885c3070c692810913b909fe4d380c312f109be5f58283172103c602692db01e1097e1d48390840733dc1428cf4827b278c48b89db078a080c86b85ca821309fc20540f182120f640de81c101e20b3c13740f18a1604f408480f104fa3e841ec804f0282004c034806505c201340c1864f0c9a070c0e0825f0762183c9f0877685c301340c180170c320ec427f80b302ea41ca13ec04d030609de39b861723060ec209ec0f102120f641708fa104a2013c02681830c9e006400981bf002e19340e086490a1608549c086bf0d7a40fc39b8761153e01a428884f721f602cc290907325ba04f41d4830d09562c3c5f5882917c1085607084d5282d03c608483d905c23e8404581bd0382244c8c489af09ea0b1402789790ea6266c05e80f10fde23fc40882150ec226b43009312842b483c92389b4828b06fc0e08d0b28ca351a084cfa10306005c0de81c105a60ec40848501278602cc1eb826e828306fc0e080170026038415581bd02e6085410881451716081c5c6410983060b4c1d8804f009a193c00981bf002e19340e181c10c92142c084820f09ee03849c086bf0282041c9f0876e828313dc324864d0d7e06fc0de836b059e1df411441099f420b4c28581830762138c045804f009a005c0de81c10ea602cc1eb826f0562108416782c7021205ec083827d028105ee327864d1b061dba0a0c3890026005c06f864f0e1605040bd838704ee29144f8867503210e1e9f2899114ea24ac4fd8a77035a0fac1b880f107824d7a13bc64f0e1609dc4ff89fd0d1a19d46a24277832219d4496838714f506460e181bd1a4e33fc1838d4882f7274c4f189e7122e0e1c4ed41418c9e1c2c0c1817b0282085437b873713a6278c4f389db13ca27641d485dd0d1a09da0a0c18302821cdc0c84109809e004c00b81bd1f420b4c0e080b307ae09bc16382cf0842142c0c183b1003206fc32681c30c921af481f810906ba05740bf813d08590e264bc8913133626cc4d289af133a02f41c3c3c10d1a13ba107c04d0b1e083a1b5c1410653004c034801701be0854186899b135e1a8c4d3430d87520512169c04d0c9e19343078f00841f01340c1864f0c9a13fc55c8f01076104ae0df81bd0456083c255812a859b05ec4c48923017a2772161c983123a02f44eb425f80260f1a10ac17b0dee27720dbcd550cba340a0c8c1bf038606f44f9855512023a220b9c1bf037a17820a2c211172105060098069037e06f40a083a925b23a220a0c013002e037c4bc891313360e449db412d837e0704429404f809a186c02786410b1e2a8a07ec41b084502ae32d8eba809f013c026861b03062f2c1d8404f809a054407e804f01560f4c0c1814120e502ae055842a82570ea41614057837e070c6178c33067a3102027c0fd025602ac026861b0c9e00643268b3102e6051c10a804f08060e543bb404f825603f41ed81830f1e013430d812b003203f45988147042a02ac0d4804f0b1a05cc009806700ae06fc0de86f30a761c042ba8713045600645988147024e004c0338389025a0e1c5ec8145127e250416f893c828b2cc40938809146e162412f412d926e04b44d8412b81fa02ac0a2812a82e7060c1fa83df20e90516026861b030616341d8864f0c9a05141ca876d0eea100c1ef4145809a060c327864d032241d43ba8b19085104ae0098067009a060c3278019037e19340de81470e1e41cc83a841d08361dbc1138c8f0a5d03f6055804d0c36193c00b80fd016602c4095814502e61c3c0db82d323a906de0b7801902860c320b9c04d0306163424d83b0828b04ac00b80fd016202cc04580ab00ae013430d81bd03820b841ec850b04de0ac41678145042a13dc1b541458032050c0098067037e06f40b78bdf126e267c4d789a3122616041b284f1244904ae00b80fd016202cc05581830032070c0de812b0ef24c0c0db9139059a2d92096c58b02e504ae026861b0306193c00c864d038606f4096876f0eea4bdc09583b115c216440a28709065d04ae0de81c109ee1d041e840fd8156013430d81830c9e006432681c3037a04ac09680fd065e422c2c683b106521dd41caca9901cd0ca60c1812b235603f609580ab01fa1c1c21540fd809a186c095812d0156193c00b864d0ede1dd420192f701fa0ca43848ae101ce0dbe27d850108fd0ca60c18591020e0ec435886e681fb03f4392942a825b070c0e08b40825704ac00c81bd0382050c096816f06da0e546c9825d1af10c360d582bd819e4ab2096c12d015601342c682bd0d3203f215ec04d0c36060c2c683b1025a02ac327864d01fa033c38092690e4a1db431680e6825b02ac026861b030604b42c683e3076104b600c814302560944026861b0306193c0b7812d0e1a0db42c892bb012904b60b78019028604ac128804d0c36060c09683b10a0202541b6412d809a04ac09680ab02de00640a1801300ce16447aa801300ce06fc0de822b0032050c0098067076a26720d7d07f076106ae0098067037e06f41df8bdf041d04ae0de81c104e204b400980ab00ce015c026861b030600644dd89bf122a256c40383650b1213cc0d783bf13320b040958127211642e42c680950762) (ReplayFast.packedGroup 6 0xfcc1ef408f80ba01340c1864d03860704324812b0e6e023c30c8191055e04ee31386c4811f0134095858f03061cdc02e869d01e2013c00981bf002e19340e181c10c920ec41c484e309fe499c2828af70d761afc3d290f71f161e3c1ae91730276023c0e489871382281c5228a43148e26940d683e7077a1a3c80041c98c9e0eec5ac81c8811f25fc4dc891913f627cc4f880bf011d04ee0c1804d0256163c1d8805d15ee004c32491b3262d04ae0c182b3083a04ac3c782d302760ec2170c6170c321aea09dd07f009904ae1598421083204ac02e804f009a193c00c80130c76190409d85110ea205741c8817f16b215d2159c12b00ba01340c1864f0566164c28882e1082a106c15783b125de0e442ba813b16b205fa09dc01300d204ec07f833a85c30134159859300ba060c3268649072a0ebc3d283b50762185c17043b580ba1e943268649044e0fcc1d4c6bd09f61b121cac12b0566017402685930a22193c32681c30382105c067817707220e542ba842b13a2146470642278306089a1cac1830ace43721c8c64f0c924eb2129c1c30382094a170c191057b0fcc36242b38256013c2fe42af85a60f3c0c8417b87b605ea095c05d009a193c326864902561e941fc83f10d7a1b143bb84fb15c210aa095c04d003204ac0a98147009a1634095801902a6050c026805d055e060c3278b5905661cb40bd83db0f1d0ace026864d0c9215d487d863b0c2e4b82095c04d2352060c009815300d610ac2c6854b0852159c1d885030a0204aa157c5610a21094e1d38190827b060c556405d827a106c0c1878f027a070420b804d00ba106c9839118827b013402e93070386070409e8419083a0e9c02e804d260e04f40c1841d044f193c326940a827b01740c1864f0c9a04f41d783f1281507c6306819e827b0174084804d2352060c3278019037e005c32681c3082a0d742b881530ac615ac1d8813d079e0f6c3bb81430b86152c0b781f108fe1cdc27e84fb035504f60df805d038610541ae804d0ae2060c2b183b10ad6054c08491a90c9e0064326817b0eda050c2a585c302de04f40f8c50309fe14040d5413d837e01740e1835d009a15c40c18563076215ac0a981092352005c326847f286e1cdc27e81aa8213013432781bf0c9a070c0de909706ea07c456e832b0e5a0f543b740fda8da042409e405d81fa013402e81832545080e0df81bd03820b241138417055106de73482831cb506be12e82571dfd02f64bd80bd122904264ec89e50ce6278a083c3b10e6e41fa07ec04d0306017439b861709ee06ba02ec04f0306193c326805d0c5610543c793d081cf06fc0de81c10406340a02ec04f00ba039c94d82cc81cf005c027801301d203c40e181bd038203f40738017009e004c07480f103820e440838109136e25f44ee89d50c16337c1f381ad076e06fc0de8cdd19b62c5c0cf833704a622fa084c1bf02120a1466e4109837a07040844107837a07044eb8107050a042668f865d19ed041e0df81bd0e8d03f667c81091a2226dc12c8d2880bb039c02e80fd002e013c00980e901e207046768107036e270c4ee823519bd06de9f281b7132229d44e58a1113c606b430583e706ce0edc159935a836f1a8c4db897d13ca27541db82bf035a182c1f3836726b5041e51289d70d46287207ec017009e004c074804d037a033c647881b036d017602682bd020e060c3c7804f009a03c4073818303220b341c4810701fa0b5432481bf037a08a41be830b00260064115805d0892005c074854d0c9e19343ba85a307522a8c2818105072a11fc0ca94ef055e0b8429a81c90d9216dc8948dac8753192400981830712112455181830a0604140ca83b481fb004c1c3801904be03f4185810102b9041e3248013030601340738191009e0b341c48449002e03a4078864f0c9a06f420a841d08360ea41ea83d30eea1dbc083842304be0ed428193a90b264d521dac017037a070405b8e370dee26dc4ee84af18f50ea60c1804d01ce064402782cd07120e1c078830b057a106c20e81bd0c92108c12f80fc8713163c28383b083230134327864d0c1e52c207ec1bf038203f437b88551ded03f60e181bd13ae3a5416f8e7681cf005c027801301d203c402681c3037a070432480e701fa0e241d4881b07ee1d8c08383a7083a106c1e483cd016e0ed4871842304be064418586f728da3a547434191832205144e943b5802e02dc00980e9059a025461543a9802e004c07481bd075202dca6682cd012a30fc32e8c2c8753060c00c8017038607041e69075074e065420b80b515ca14241d8858d274d0e26073804d0c761864194c6d510350c3600b801301d202dca6682cd012a015a07ec18301fa46b416940fd81ce013c026818301fa083e96d83b081fb070c0de81c10c92140c27f850110360fdc08383a70652107407e40e7841e004c0738017009e03a40268391059a140c18682d315450c360c191ac8617274c4f980c312fd083e21480e781e2013c073841d079e0f34107830a81cf013c07881c303820e9c20b841907ee2b941868389084a013400b81830c9e193423f80e711910e460de81b68713005c027801301d203c40c180190292051c0ca8389016a141c8314389a05e083a186c017002603a40c1801920e60c2c27f8ced059a044402f815c8617005c00980e9016e)) (q (ReplayFast.packedGroup 6 0x23c07881c10c9218ec0a1850109fe140c2248069028226644d389af02de04243518acf1879050e00b864d08fe050c58a80b48287039c13c81bf0286040c14281450257194c6864103837a070467b8d151a3617d461840bd84f2013c02681830c9a192405e80f5076204ac32686490d7e142416640f58c2e186436240bd8dee02ec078804d0306004c0df80170c9a03d414180bd0c2e183c5738eb3032e3b142b6856502fa506c75c40bd81ea0a0c0bd86f701e2013c0c181bf07623b1412c897b017a030c27e89c281eb05ec37b80bb04f2023c078804f0306005c0e080f50762040c27e84f7016a02f40d7831e82070704729817b0dee09fc1038ef681eb0704729817b0dee09e4078804f009a185c0c8827f03b608141c38bef01ea25ec06189c281eb0b3405d81c1035e0c7c0e3830b02062b72047c0f1009e01342a681830026005c32681c10c92023c07a8279031e18ec30b860f0c3203a45739485103603f416682d50222018422481971dda3bfc77284a9149e270c3488fa2832f05ec0df82831d8a3acc75682590952270a0c7c0f504f2023c0278183037e07041d8805b031e039c67681970cb6346a0cbc2850cb634320c7c1bf03821bdc6f982831bbd05ee37b81bf037a07040db416f84ae097468d41439a9e34ec2fa831e82770a146a74101883a41ca07ec0e70cb6353a07ac0f1009e01340c180170c9a03f407a8ae70b7e0ec4080836f13c504060c183b1002e193457389b70202277437f84fd13b6245c05a86910122063a080c183076225f400981bf002e19340de84a108fe13fc2818917059a08ac023806716be054c3f789d5102240c207ac04f01fa25f407889b7011e01343a981010c7617e430b861913ba27a41f7948513c6206c15f84e90f32241c3ec88cb01ea498434889da81eb06fc0de822b008e0abc169863b00ba4d3404580f5122e0b54114841704a5040607880fd136e023c0278183002619241d8805b0202141c281850909fa276c4f189dd08921a44094c12902763d442568f40827712bc2548f60825306f40e081091a01040602d89b7002606f40e0864902024acc27f89dd059a11240848d0319fa129c67d41098212344c12c8d2e8213042412c8d1d094e3452084cd391a9d04060df81bd0852118411540fd811e06fc0de81c105920aec154408f809e01340c18013037e005c32681bd0c92023c07e8617076208d427d86bd05923e2c11440fd811e013c326864925c2193432486bb0d8a060c00981bf002e06f411a819a811f013c02681830032004c30c87a50f3a23341d8808f23fa4aa41dc408f8306013430c83b1037e19340de8649011e1afc28285090efa4b7a047c183009a186409583b080bb01340c1864d0c92017404780fd021204a430c810107620b5c35f812b8e6e460a094c10901fa023c02e804f009a193432481ab0d8a185c107410981fa023c02e804f059204040d581c9041d0406047805d009e1e943ce810081fb004c00c804f009a164c02e80fd0f3a023c3d28d8f02b903f60e181bd01fa049c197804d0b1a164c0b78183025641ca07ec0fd021204ac047805d009e013432681c30382192409481ab041e185c09d412b882a05ea094c1830f1e01342c9858d021203f404781830c9e0064326876f20ea1b5c0a34109811e017402787a50f3a042421081008213013402e808f0c3203f407881090b26163c0944109830606fc00b864d037a19241d880930da608ac20e82c905aa1afc39b84f70b0e02d40ba819681fb023c02e804d037e070c0de81c10256050c11382b30f4a03f42c8858f074e04242a342b380ba0134027808f0256050c11381c9041e163c2c88109037e06f415982bb882e08a2159c08f009a013c02e812b0392083c2c782270286164408481bf037a08a40e181c108360e9a107c1830026005c3268649076208d41d481bf0382083a11ac4c1072e0852113c1430256023c02e804f009a060c00981bf002e19340e086490b260e0c07e92b1042a1b4435e820f87e621920e4c04d0c9a192430b82af057a094a0a1c08f02561b5c00c81c9028503f6047805d01e2013c02681830c321e943ce80fd0761072604781bf037a05d4115412b825606ae04781bf037a1754113419b9f164b7a095c04f0322023c02e80f1009a060c3d2879d01fa083a084c1c3037a0cbc16a82d7035503f60c181bf002e19340de864909c6040420e84210da618d416482d5191e1afc058822b0e6e13dc0238587012a1e3c0ba80fd18520db405e41019b1e006400992a90125023e02e80f1009e01340c1864f0032004c32681c3037a1d4c047832f212e0424093810102560cac572841507660f4c1ea876f0f3a323c0ae8593027e0ec40cd898b12f2264c4c089950b06176437a8363061a4da433a89908337138c34e81c9061a066c4cc89b1136616b44d486f51c81066e1f381ad046a0d8c159819b109a23744e5419b835a0aec3e288590826232c408884f101a066c33a86ce8337066c512430d8d5e1ac4280830c856706b411a8973139a297453d82bb0bb2388a11ac7b70f7229ea0cdc1bf038206740cd83990c4602ec11a90c1054e25720e4c1ad1376284c4cf8a0312c2282c15d87b906e20f842ed8e228257023c084804f0032004ca704101837a070c197805d009a193432486170c32064415786c50202) (q (ReplayFast.packedGroup 6 0x45d42d9c6451f8516c604a910c8b5b489c3c683d503ad16866f48dfb0726386a2c3c3d50f19147629c811f0a39161629b86e10a3516060eb92cb284d15962c692908ab715942ad852f0b0a15942ad852f252a10b2221ca9b06a611ea1e0c0810782160400d84432619161622d84288b070b3c8804581892e0204326818308fe1cdc986457187820bba2afc6e1285a17c48ce4555893610a22a3c41705591516298914289cf46bc9e2919e836b1a0498281b509cd118623083b08a8314bc2989395152210a229fd19d2512468a29ad32b233a2b6c8d1452f892a490a294d2b70b724e4228cc60f0c2e11ea288c0852499142e7d983b089df4c142f2917489cf010c26381b70922131422344e188b6117402183b115a615bc0d1809502bd13162b083b089633e542b4864721110ede257886d24a10dee016807905060dec8be8827202e0edc41183e110fa1f44a2f92090c0217440ce85b11026046c8b44445823613821a9c5bb06a5089e26286610cfa089c54d84b1001e4cbc23f85bb0b6a2a9c1d8855b088912c654e84c50cc21124a4c84e70859089e26286610962089c997800f08925264273c661154e186498042278962179411386610b8a184c98044b1898a19f423d822708fe003ca4c860f29c5089e02184c50cc2112433e8227096211ec27f92e10f462a9a258c4c50cc21124a4c858f0cfa16fc3b344a5809a3f320b7c02711d103f607e8c3102de33da23ed093211215bc6dd4479802a0ebc9de8ad888e7086410d83ae887f086410d8ad9083f0c8c1d7417186e605c2207c6df0f0e1c2a205c42b0b6610a21fbc2c91f0d0f8e1678eda87bf18ec31b849f0f1a16fc340877687b74e140a28313073e0eba1e3c08515122a4c26685e5078e068c2e241e3867a078a146c28d0536207c6bb9486859701e4615421f80ee24d2066c417035101ae007806b00ca033416590e28377087c0dd43d9867a0e4c41343d7809a4042195c32b05e90f461e482eb20590f3e2c993a8879b15ec83e43c7807603a2056c0ad236d0f16305819c878701dc1418fad0f8d0f060088015092e3f2c98683c121c2434c21f930b08b6131c261945107610f060088ac50c8a11e45ea43bf802a3f2c986911d077b4eac2ca83bb89960ec21dac011070e005422485ed154e0ec4832847c87531a04836439988ba156c2254397841a53da1cac07318d10e4626483b0818f463c063438788ba157a1b8d191281d0dbe7df8289066a4fa21a2c345158d0db603d9408829722cc0a54369841a484a126d01d04990d4e2da83b08677187c0c5432f80f20a2487f432b88220be2194c0432982059a18fc00f002a058a186c5e521d6171a13ac2750d990c2e17b8ab70d550b86022866905a7484422f82cd229e1122166d39b0ee50afe1f6883c82db00ec0b642bd808242b2011c07300450aee0d8840e856715e436d42af805a448a14ec081222d09fe331913c84fb0da486a40c5803a031213bc26522a509762638a9684a700fc14e422b82420d4a113c6811599083e03b90e8840b01145ab41f1823a1fe20e4d3e325f1071e1f781f0837700f488241b78086447a0d7c6eb20c106ae03b91848337165c3a6419780722a2a0c8c07b0471063e33091b282fb00f48a2408f8cc6023a0bdc377156505160908a948283198ca7a41298cca4f52084c11b1f8103d6a658ad681e31cd430c8730817b141c030947c812b004400a80e901c20254a8890fc816b1a1488e4095802200549339108811f004400a93cf05322a0c33f81f927d62acc127405f8052504a02ec48b00ea16bc7da40578c2211ca027c3ff07f20572026c04d25b6017402f862500ba09f402b80bb009e01340c1864d0c920ec40c8808f01ea4a64166408f837e070404a405f80ba09f402681830a020ec430c904a80bb09f402b80bb017a023c078804f009a060c0df864d038219243a9805d0762186417082ab133625f44ee89e3059a206c4f4884d09d2491c48388cb1f121b3c4ec867502e6279402f80cf24d21ca4957405d8026192413e863b0252013402e81bb016a13fc8d9919d262d02d613e863b025206ec324805d009a004c05a4057809a060c13b80bd01e2013c0268013002e015c08481290c3206440a080e907e618aa0a0c1bf037a070415589b71036340c6a782591a3904a605e808f01e2013c0c18013037e005c0e083b1025213fc281806901c20504155899a8253004c00b812924ce10a20a1c69f02e504a6326801708fe004c0df81c10c920aac4db89dd13b6278c3488773025104260c1874900ae070c0e0863b03220abc97f86d880af01340c18057021214041d8861903920642084c05700ba01340c180130c9a192417081bb076213fc05ac449234615d202bc04f009a060c00980170c9a192402b8215016a0b841c484288207033c93440b5802e013c009805701d20a940c182150386070428483b103220abc1d34057809a060c0df864d0382192402b83b103220b8407a809587e64e7202bc0f10c9a005c23f8183037e070c0de81c10c9218940dd86bb0d7e1e947c590f7025a0d7405a810301fa26ec02b8195012903f69c5825704b230ea05ec04d03061934324827904fa02f407a87490d7d02f613e80bd009a060c08483b10c32005c0278279002603a419480fc8213005c0278279002609f407480bd01ce) (ReplayFast.packedGroup 6 0x3e2c07386bb25be38f410389a681cf060c026808d0b8e006432785230ad6401a061c04d0032004c00b875b0eb22954529925d0f7e2c0c16f89f2811b013c00b864d037a070423f8483011a030c1b5849304e231844e140c3811a193400b8483017e188c0268013037e070c0e086490b76184c30a860f14aa26242268a4b0b4210cc36886c513ba1b2c2ed86f70aa6363466f408d8c9a005c241847f017e013c026801303860704324808d079e0dac22686130c2a168421986d10d8a1b2c40d927b0d221a94347408d8c9a005c241847f017e01340c18013037e070c0de81c10c9218ec24985010a0613fc2e282711fd611242d080c3055643dc35d8195200e15ac1888e09011a0b6a061c0c3038206f413880bf0c9a192435f89b70d9612bc07e40c3838206f413880bf0c9a192413c86bf0d9612bc35180fd139502fe027804d0382070c19880170c9a06f450e80e708fe120c05f89d70422030c1b58493025a1aaa061c04d0382070c198804f143a039c00b864d08fe120c05f89d7042228840098649089a00642dd86130c2a28ac36283251596030c6988d410aa640ca1b5c04d0306193c00c85c5081a0ec2096c2510026192422680170c9a11fc0de81c10926140c27f812d062108460de81c1079e124c2818271123a26f4096c0c101f902fe326801701ce120c23f804d0382070c1988a1d009e06fc0de8649055643dc8c489bd017e1aec1088501079d02fe00c8017009a07040e18331002645ec56581830c9e06f430984010b8a04b4206891d159e02fc07e42118032005c009864d01ce120c8bd836a81cf01340c180190026157410885c70d9a184c073836b8da2059a073c211030601342e386130d9a172400c80170382070c19880130aba2b2c50e864d0c92275c36283250186039c32e94bf1aa9084600c8017009a07040e18331002615745658a1d009e060c0de8649144611ec2c983c50c3249741d8821113ae030c1dc87ad0f621c9420b8419088611a450d85010a0613fc211836a888706fc0e084431a750ee60c185930762193432486290d7d084630c8019002e004c5658a1d009a06fc0e082ab1f161ac480384010d3a2894392812d0772289c108891c878b01340e081c30662287400c801700261574565860b037e28ac36783ef05563e2c368869d1406066c48488190789066e02681c103860cc451186230c9e00640df879920121d54389833d0e2e28a46eb8a27033614821e2c3ef078911ee00c8017009a07040e1833100261574565816708f61b44367447b8daa01340e081c30662287451080190c9e148c51180130c92113404e84311432013c2ae816706f2005c56581bf0e4e289c23d82ab21ee413c576937b0d3a24745128211934202fc108867515e911ee36a804f009a07040e18331143a288400c864f0a46288c0098649089a02742188a190b3a1b2436181830c9a275c14286d70d7e1e9c23d46d5809e00642ae801302ce0de400b804d0382070c1988acb037e1dec1ae83fd0d9d157602681c103860cc43698a23009e157497b8a2b143a193c009864902a2053c2268a210e72280c04e871b19e212a4712455d8c9e00640a88522809f01340e081c3066206fc32686490daa013c362855d143a275c1928ddf1be61b5e1418cec8da701340c186150b8d013e00c8013037e19340e086490556013c5b1455d8daa157432686490da61b1436546d5809a006400992f702be49740ae46d38daa07046f58cdf0dee1b4a36ac623009a06fc1c98e271bca33cc14286d3895a2772365c623009a1b2c1c98e4a8da306fc32681c10c920aac87b8f8b15da1aea367c04d0382070c1988a1d0c9a19244eb86c5064a030c67646cd809a060c90246cb838237ca364c04d038232fc6fc46c3809a172431181c103860cc40df8dd71ca650f4511455d809a060c00c8013002e1934241855d0b8a412430a815e8abb193400b848308fe16ec297864d002e120c2dd855c8d5709c44de45b78b6e147a34cc72f0ef51a46535843114751a3e4ee89df086227620e5c04d0c9e070c0de864914e61cbc3ab8a71244e4c0c4e481cb13f1096602681c30382096481d46798c9e006400b864d15d6148a32dc9e913c21d6c4eb4635809a060c30885c68c5b287452a875714a5189e0c1842b085a163c6dd46238c46070c32b8e008c4b068c10a4623838606f46e3455d8c9e0064009840d0aba062e0c5815e8bfb00c422a8fdd00bd17ee1438a86887700bc21d42c7858e410415444b18086048c2b48f9f088e12c4323845b0c2a4a4428f45f78ad2048c02185d48bb305fc1bc85d88beb133c7f045eda37a10a22f1c53d1f9517862b9816688f714141d843918cfa11ec25c8390877712ec1dd45df885210b4901859508c9110e2218289050e3a5a221cd07050a3452213c4270885176e34e85da8bbb037c30f84d68bb734241448d168bb3048c7ef454b8c6e18e42a5450b8c8e192c35f44278a5a117421344438bb22a6c22184c30a1517662ad86450c9610b429685310852116c2db83b10a46130c008844c8b6716cc98245d5951e059a28ec51d0a72047c2f2861120dd173e091803b15190e0632385870e9e106c1c092f48b0f191c93c85870e11172e1d885910b2e41722e1c03f088d16f606891e08b7300e422345b78a5a0d4a2d8cfc30b6a191430a85b08b6b)))) (q (q (ReplayFast.packedGroup 6 0x181c38990090d42465c51240c38026005c07483f90c55016602681c103860cc402c89d7018618ec30b861b0c3228743158a2b0832039c34f86d91449039e02681c103860cc402c89d70186185c30d862b07f2280c20b86191456006400b801315960fbc30786390c9a060c57385f9004602ec0cd89091032071a061c04d0382070c198805913ae008c0c193b1145601a41d880c3143a039c28480ff144a080c34f81731341039e02681c103860cc40618a1d00b2275c9d88a2b0046060c009801701c20684085815101962af44d081431449030e0c18069076201340e081c3066201644eb93b11456008c05d80190026005c27e84fb09ee082448e8a251596024484c87ef1022071a048ca1b037e06f40e08091058e26f202cc0590046004c13c801702b603a4033858d03061cdc215405984f2008c02681c103860cc402c89410b260544033c1830026005c074805b0c2e0ec202cc04d0382070c1988a0307ca09e401186230306193c00c8013037a19240b481b106ca05743c581a128b228ac3da80690762016403385c7067a076c51189a10bfe02342b587310d923724142827b2012242c81383b304aa0f8c4de408d9aba22d2034c58d0c4d019e02681c103860cc45158279037e377c19286a1143a13ec51240598026005c32685110976140c071405789e219cc91e404f8306193c324913705b21cd2011c04f00460064009805900ae008c0c1861700ce12dc2624067809e008c30b81830026019c55e87370a9a015c25081bf038201a427e84fb011a12ac2b5810304be2f84602826f161e22f2033c0230c2e004c027801900ce05740d48419082e024a033c02303061cdc2a68057009e128400980690c8213f427d84b7011a019c2b580c306ee415c20c8d8e8187004c0338335037e070425591fb04be2f84602826f117901a609e802280af013c01181830032004c0c7805700b30cec0af40578c2e131426c404f809e008c30f818327360982027c0230382016402b804f19be4e6c02681c11bf2394c0e183310306005c32680bf206e2ba41d884c91be60a2432d405780b2008c02681830c9e06fc0e08649055650a40b284c90762164c2cf8698809f01640118623009a060c3278019018601a40c280fd12fa039c206804f00ad039e311838f009a1bec23380170c9a023405f848104b227844db8601244e279c59c88a70fba0672034c04d0382070c1988183037e275c16182830dee13f46ef80bf099219e451183b11bb2164c2cc80688187008c311804d0382070c1988183037e33cc66e839313ae0a1467684c9097202fc1d886791446164c2cc8ce700d328842878a1e80b3008c02681c103860cc40c1864f0032004c0df80170c6a01640348acb1446275c0d6860107d6039c0e58ce519e6067c66e8b170b5e16a4408828519ce33b40278b1d025a030c39b8ce309c613f427d8a1910be2474512845308a22bd20e5c0e700b201340e081c3066201a44eb802305860a0c27e86c3009e030a073c04d0382070c19880230c6a01a4511805919be1b24161804f09fa030a034c0590046039c0c280230c6a01340e181c1009e01a42d084cf0d96072c66f86c9051227820e5c04d0046061431186170942006400983930df633cc7138167066a0dec0e6882880d3008c027861708660cd40e5844f00d1072e0c2803100461284311804d0382444c21b80fd10d237ac3648879279611c2034c1850062188c0268023009e41c408d861d0c2e18d425081bd038210a421585251fa6154c03480fd1b8a37e436481cb116903f61c9828319e501a631189e112fa27a46c686c880b3008c250804d0c9e006400981bf038607043248279055643dc7c5942901fa04b441c85a1030a063c061861708660cd49bd805922261dec227872f00d24bbc11685d4831f4e6c01141858c4601340df81c1287a394a096c4cf097a030a07ec1c1037e0aac34e80230d660134a1490f70c6a070c19881830032004c00b8acb144628ac51281ad0c020fbc0c785d109da04b40c2891d04ea1d5407e418f809a07040e18331004618d45118279094200640098a1b09ee030c30b804f0d861b240b38fed066a209c6724185809a50a451581c1037e0aac34e8f8b21ee13f48278059018628645018617079a2882096c04d03061a3407ec78d1451039e9cd80c280af0ec427c867900ae10a2061c183002619241d884d90b26167422540bf8c220daa046c04d0306005c326863b0b8a4d02027c64f00324a92011c04f0046023402680c3017e17243648a4c817f01340e08df9037a371431181c30662193c00c86fd017e27cc3df862d0ace52b205fc305060e358c29d8df4809f070405f81c3009a013c2d0808d0c46039c1c98cf30952389a073ccdf095237aa027c023002619242b7844c8047008c04680bf009e01340c180130386070432480c319be37ac25484ad0b421b2c9cf818f0761030e31180bf009a0e4c37d86571c79008e0c1804d011a171c05f804f0c4606fc0de81c1149a030c3618dc90d9241c41c7838d0726046c59e8cf31c4e2cfc141802d0b5616944ee80230556478434e8989033a204c40c9005121206143cc896914aa540c20089f3054e0bf415884128187060c026808d0b8e293405f86230c9e00640df864d037a070432485210a46030c45b8df919e6379414189dd0556) (ReplayFast.packedGroup 6 0x16e0258023009a07040e18331066a0124389869d0176006400980170e522884302805b03462b2c033c3ef2895016e3c8804b004601340c1864f0032005c326864900b6148c28f85c70b2e0eec23f83530a021aea02dc02300963f5402681c103860cc451080590f22060c0df85c514462a4c04e8dd71f1a20847db805b076213041008a1d0a0a10c450c405b819e0124311804d0382070c1988019037a167c2cb8743143e0a44287852b05c501663c8804b0046060c326864904f21b9c36284d507620604025802303061354024864f0c92041c39740498096008c311804d0382070c19881830c9e006432681bd0c92012499c8a2b00b2275c94586e70d8a0fb41d884cd01a615dc31a891d144606cc15b805b1406056c2e68a21163a0d7c06783751b92289c50b80e713d9016e02681c103860cc402493391456012c324864d00b21b1401184cd0c6a288c2ff89d701a6247415b81b303064a2c37383b10aee0fb435e87b50d3a188c0df81bd00b60cf419b81db20122684482890b025e0b5c46f9027144e1cf4181822906fa27b202dc04d0382070c1988049267228ac02586490c9a01643628023099a18d451185ff13ae034c48e82b70dce4a2c34e80bb0306006415f86c30e2e172c5134059809a07040e183310092008c06e8a1d01a2247427580bb0032004c00b8059067e17340c38243019e268451382c10ba5016602681c103860cc4024802301ba287499c8a2b00961a7405d81830032004c501805900b60ec492a8a1900d228843cd9201042d016e02681c103860cc4024933914560fa401180dd143a034448e84eb03661824025864d0c921aec3da869d0176005c2828501143211fc50d86d3144617443fa83cd0b1228840a8894080b301240d18022809301340e081c3066201245158059200e18643bd4059809a07040e18331009228ac00c801700262b2c02580230306275c07480df00b6133426a86af153e18d497287af144a15dc511841708320ae4300804f809a07040e183311406275c1f5804b0d3a008c05d86230032004c00b81bd033e205440b87ff10760a2c19b81db13421f6c1188f990485012600c8017009a07040e183310026012c01181830f22013c02480e900b613541d880591442057c2cf8a1680b3060c025802309aa041a024c019002e01340e081c30662004c5658023017606fc02780591406071c40a87ff10320fbc3da81ad009606f41fc877b05260d746c781530836033c1ba89a10486289c4f6858b02e209f485f8049137a258c48e80a904d9016600c8017009a07040e1833100262b2c1f7860d0f22012c34e80230176060c32686490e361c5c0e38a21144e20642c880cf1212019c10a823501aa0ec4307932f0335013e00c8017009a07040e1833100262b2c1f7860d00961a7401180bb2895012e011801900260164025804f0186059a027c04d0382070c198804f011a1eb451580591442024450b871b019e17345014091809e013404687ad009607040e18331143a008c0d08e4914560c9434f80cb1449023601181a300b2012c0468432809f012c02c80230c9e004c00b8649009e023439c86210f5618ac074408d8046068c061404f8e2601340e081c30662012c50e8059004602ec3278019002606fc00b81bd0c92013c51587390e5e030c1fd814f048602342de935d019624744d08065144a012434f8be517a6081c57a408d809a07040e183310046012c0278a2b00b2288450e86030176060c009801713ae038c19283ed2012241c44482171432141c2cd83b0809f013400980170f624ec47dd404b80b2008c02681830c9e1924025808d0e7250a430e92ab0806016c02783b0811b012c02c80190026023430f8166811b01340e081c306620164510804b140603f4515871b0c0a1ed407980bf004602ec0c18b0d143215ec08183bb076218d404684e309fa13ec27b8a2313ae24745128a1b012206cc16285d12161040e02c80190026167c0b140fd8c3a1eb2079c04d07ba0fa49558a2a817f01340e081c30662012c51380bf128201645108a030e320d9c2be80230c46060c00c801302ce037406989d7123a06cc079808d056e039c1dd80fd13d9023602c804d0c9e006458e808d0d8503f62cc81790a6503ce0df81bd0382397c74982851cd9039e3dc830705fe420a05fc0590032004c0b48162809701340e081c30662016451080230c46006400981bf002e06f405f80dd01a60fec4eb891d2556053c15b8a2b04861ed41f6804b06ba363c0678375134201945138a1713da012442e82ff17ad012e02681c103860cc402c8a210026005c00c80bf029e090c2bf802301ba275c1fd92ab14560fb430280d3123a0adc30f80bb0306193c3248713282a2c3450c84f3009603cc3f782bb11fe226c3cb85570a1a169c2e28a22817f0cd4250804d0382070c19880591442008c05d86230306193c00c8013002e19245658607017e4aac51583ef038e205440c889f1212039c38994152012057c2cf83bb15a618d458e86c314461b2404e8285222600c440e857b0236155a073c019002606fc0e19170817f01340e081c3066201645108019002e004c5658607004602ec32783dd08320ff41fc819f13ae016c40c890901ce057c05f8523144640dc011804d03060eec56986c30d92027404682850aa638b2073ca2b1442)) (q (ReplayFast.packedGroup 6 0x60e9a594048027004c2b8418180263e720b9c013075105c6009919482cb004ca41415b8026426a0a9c01304a50546009862e8147004c051414f802644820a5c0132941051e00994a48287004c9b7413d802640f209cc013088104ce0098f9a8037004c00d412f80261942096d2330ad214747cf4007894e001a085c03905a5041e03f88ae82073dac71540fd889e529a079c15d25a2058a073c6e906a20caa06fc4a12791022e0458e1c81bb06848574063864e3fcc11680630151034e00981751f9204742a4842d106a051c1e9804a819f199422f8039019d03463328011019f112c166856d1545032e2b9822a8187004c86991871c5e3f2205fc641093d028601a845f230e434c2058561274616642dc80a100da057c06c9392814b3f3c05240a98a92052c21640a58212024e8b591d0812346348b59068811b0cf48ad87d105f6208c0ea81ff03c1022e3298e1e80d7087401b9217264607d2034c01305dd019e08c940e80b7118c23040598a6e46742158485089e215a02bc029072d013e009803d1f3606ec110911b075e53641bf806a809b1bac24f85370a5a1a045749330809717cc0528194809315a421e40238026432c07040199a6e00647ae84a91e91006625784ad1e7d005e08d81171b65004e0098657002d004e009804d038606f40e08233116d005e0098623009a005c1c98e3c802f07046f74013804601340e081c30662060c32780190026005c025804900ae01643d387a900b61b9c1d8804f144a1abc0748563027204ca027c04d0382070c19880490c92193c02b8183009601643d3802300b61b9c1d89137143e15dc50189d707ca1c4c05d80190026005c32686c705721afc26686351446148436181db1342019c48e80d305aa2b2c300819f009e2054067837d11be289c69a89ec80cf01340e081c30662015c02580230c92016c32686c70d7e13343278049030601643d386e7076244dc31a8a230f76287c38981b309ea0acc2b18a2080b7012402580590f521e9c02681c103860cc402b8a030046188c0c1864f0032005c32686b90d620a4c51287bb00b604cc06783af076601a409c806701a20ec448e81b3011a024c4d083630f8a0ce40458677143213fc23f86d30a461b0a045c1c10c4601340e1833100ae280c02580230526012402c87a90f4e193c02d8133019e0ebc1d9808d0d6228943dd806900ce034448e81b301761a7404989a106c61f1419c8e53037a4c7446788d10fee084c84c808b04ae1aaa046c04d0382070c198802300d2034448e81830092012c02c87a70c9e015c3d4805b0266006409c83b100ce1ae450e8a210c061ac451284e90d3a02ec44484b3042e2142034c04d0382070c198804b00b21ae450e805b1442180c02487a70c9e015c3d4813314061a7401180bb03060064009801715960f9c0cf88171112085c50c859b24ce0ec202dc04d0382070c198804b00b21ae450e86b1144a01243d3805714061c4c01180bb0306006400980170e4a289c1b3805b1596038430583e7071228649c1936111b5016e02681c103860cc402480590e4a289c02586b9143a1ac451284e90e261a7400c8013002e019c0a882430cda48f202cc04d0382070c198805714060124389804b0d3a008c32780190026005c326864914561ce439887b500b20fa406789d705260a941d783b300b603440a880dd123a090c50e86bb201604bc4d0876b06ca242c160902680b701340e081c3066228ac02c89d700ae193c02486490e621ce42c88a0307d21c4c025869d004602ec0c180190026005c56582150c1a03548048a1d12122064818405780921c4c025869d004602ec02681c103860cc400c8013002e015c203805b144e01a492e815b14562b2c306944a80b7012402681c103860cc4393805b145501a602b8049009601340e081c30662193c324873b0e5e01a4a1486af13ae0ae45124069809a07040e18331143a012402586490c9e1cec39787a7144215f402b87130d3a008c05d81830032004c00b8347011a2864034806702be499c2ce83b080d30ac40df81bd13ae0ad411489a080cf012c011804d0382070c19886b101a22894162891c80af0124389804b0d3a01340e081c3066200640098017037a019c515925d0e4e28845138069029e090c1a380570d721ac450e8a2509d248f433a83f71341015e1b981b10f7215f4024804b0f521e9c389869d004602ec02681c103860cc40c189d70dce0ec402b8a1d0e2a180c1d783b3011a28643f885950b8a0f1c50f8a230d86143c36485570502409c451408d8c0610c410b88a10ab1015e0d887b900921c4c025869d004601340e081c30662133435780d30c6a289448e8a2309ea015c1598a190b2a287a034c04d0382070c198804900ce28ac3938a2724ba28842be802300961e9c0c18019002601a40af808d0dce0982046c0490e26012c34e8023009a07040e183310026005c35c86b1143a038451287db09d226845b08675247501a600c8017009a07040e1833100262b2c024806714561c9c51387b924ba2884389804b0d3a008c05d862306be0de41ba8377048627b44d0806907d6275c35c86b1143a2894274836080d3181c0d6819f102a20443ff8859060222a2033c0490e26012c34e8023017601340e081c30662193c00c8013002e19243c8805b0e5e056c565860d00cd) (q (ReplayFast.packedGroup 6 0x115c10340c3850a046c0ee4023a25e030c01191f08187002489780c3019a12aa0cbc39b1a31033608d810b0cc2191421780cd1be608246768d6f15aa0cf403c8c710042120a066c45f0852121408580cf085e065c10380cd19e1065e22f8429090a47fc2599468801344bc0858049019e12ac01c842f032e080c718833d001238cc04c8e2a83bb0cf442181dc8967407c16041978092042c22f8429090a033c21782031bda008c0cb8ce68963194c64544ab88be2c7c8814379864e0de2201c02d292a100c3e742df95760b7a06fc5af01bd127e77486531dd5028606180a08927194c78b4483805a516c868915a81ff0a5497e40238216191422f842b085217ac01c808315aa127c25f929701fe008a197cd3d0ca634fa0cbc2c1065e21dc7c79469242619c47b6412d9d6a194c75b40cd85820cbc43b8671266901260918569019a00fc02484c71f8616cc2238647084a147a024c0cd007e048c0cb812d0092006c2b480cd01b212c42968b4c8093048c2b480cd007e057c2fb85cf23ea0122004c285001104b61bd812c884f109c757447f8106099c07b8ffc88f7195463944758ca642da238c07518dd002603d839306da00247ed446980f6022a19cc3f71d3d02ae19c80ab1d7d119e72686551c750bbe01f82ee88c338ec22bc6531c85114e32a8e4086c32fe40cec65317f504e60ce83611de9033609c80cc88a3352c3298d52880f00b4203444b8d12380a224c07100ee3192221c4410caa19647ad44419ebe194c7b144278ca63ac209cc4270ab62a6c09181390c8e16dc7ca41398086048c2268b4708ea04e221ed2212572130c5534433842a4a82209c413003e00845c0443188b61552211c423003e00845ba4423973a0074626441398b200745d2440d989200745cd4407850608da201c33d000a0004414825121550d5e1c98236819b03341ab43f78ca63a821f7cbbd0caa2eda1f6cecb0ca63b0a1f5c3e5003e0fa65dc83e78ca62eda1f2cd6d07bb194c6b543cf803e0f365f083c58ca62f8a1e1c3bf170a00845d443bf803a007c62e43bd96fa19545c143b9803a007c62d865518a90ed619e90aa876746fc6a886551a890ea64118833288d0e6e3298d1a873334a43298d26872f099c85543919876196461f438983aa18c40eb43878ca63cca1b1c65306c10d5e02181230ad2065c1ab86470a460d8c578437b8c8e2d621bcc36b0291033633080cc83c32d4c86881e086e73cec32a8f2a84674fb47b4823286e3367c3298d9c86d707548f581d686a30d4432986591e590d461a88f2886af15a41ab8f9f09ba18e430f812d032e17da066c569008617d402181230ad2065c1cc818b025a1764066817e86cf532c1d783150736469a1b2c6531bb90d8e5ac8b510a5a12c42ea43618cb23be21afc6531a510d7630e86b509b90d4632a8f34868319647bf4053988e2c7c07681ff00a50cfe13392c728c6075a095c12b1a150cee04f81d28673194c7634331908a20cc19840ab8cb23aea005c00b01550cc61c990f08657192c56a43258a5a1502188c4b508ad0a9e03882a6814b046c052430b8a6e157a183c66507690c16374830a815302a47f94303892210b2180c5f10b59018e031944e85ff125421642cb80ea0b2a17ec665070d039e33380e685ef199ca7840ab8156395a17ac68720690ac637682b085df12fc3b942e38e8a1c3216fc08328810b6e03e818085b34e6c2ee426184c23cba16bc03f110d0b4e78b86531e310b1e2538fd91f250b1608d8090858704646cc40fd83fe03f2160c4ad211d0afe5ca865517210aee32a8d32857330343298c0e856f21a441781aa856b1e74372867b164a0ace3b785e70f1d0ac68aa82f680a7113c029404d8dd6170434085230a42163410b8531009a14641c8856b09cd085637585c10d020852153c02d003a03b422a820d10550a962a9948e8527190c98642919bf6089c702428b98ea0f5c63842818caa33ba13ec65318dd09d603b85fa84e301cc61541e384e2078a12bc22904ad09c6449886d0aa6493a137c0850301040659d8101022109b60188fd7234109861eb8f2a8127024c289404d892217ac2e08261002a0132130c5c111ee4a842b2825f8c324cc212cc6650279095e297852884ab00e400942539b26194c6c841b58d0245d42df84ef098e4c1401f81b5154e111a121c4970a220efa11ac029171d08c639582f2845708ac1184233805a0f0a118d30d092e44743219370845702049868fcb223a4de41de4229898616fc80a42218066006a10bc5350b09085600a927326821254026842b15b6146a109ce370cc23842108c34105e907360e68e490cc6378a104c2090cca197c70a42099c92198470c42079c22199471d42039c5a198470742018076006a0f8cddb0cc638da0e6c6670cbe377a0e5c5a323c9071e0418180838701d403d8c64835b046c0d641c1904a38aa0dfc4a71fa614943e440e78082048407341bd97722cdc5dd4179a70e0d6c02084d324a6178430f91ee81a711942cd8708809708b42a4811d0036034c21684ff08ca18f40bc81f1211606240254133807a04ca0ddc11906e106ce32a8d70835b372c71441a98b5e3f8a06fcfe301be42320cfce370caa391a0cec6551be9066e36e812f20aa1e7c3af819595921c220c7c6531c55061e08d81191ac9061603d8891210d) (ReplayFast.packedGroup 6 0x45458d8187830e10720b4c4650c72163c2e3858481d709e419a80ea8187104c1df80c318a503ae07581690bb9179e3e8833118ed17961c985798af21f322f0c7d106620ea472545dd95fe04da184cc4106120a141a945db809231aa2ebc11b22f115e6876910a89cb045c6b5441d9ad2045c6ff43cb883a0f2c9fa406583a64af48778064859315a4045424784c6074c164824685970b2c04542dd8b5e01ec1c9811b047646047fc88331062224c4778515256a1d742eb85790d260b72247c32104d6075a1b6c5af00f6046c1c982e723022114420887d105e23b42bd945f06da1d74272827b091d04be1678681025e09cca2a8583081e1c8c3b745d9859e09cc20d822e8ba71e9415945cf9582074a1b4cefb17e634841b48f0885bf3a9416f45cd8dca197c80742b385661dda28ac11b0a29172e01280291802301ca0d8c028b933f943ea94468b8b408465245c3805a00a45c945c1810216ea2dec28528f5136631c84d88b771a044f545b980fa126c84845b787ae067a2d4c6df0b5116c66a980a51a7d16b63298c128b5753cc0e945a98a92018c31945a78ca6140672180a51c5512ce72480a51c590a9e89783b30a020a9c141819f09660fba153c2a70caa2fc2153c4ab054e3262280c449006237bc71b8bb718da14041d443a387461a0c37287a1056653aa2d2cd5b0cb2354a2b6c56d19cd15de1a085768b3f48cc0eb88b31f7116466aa86551a8d161e2c88e16851b046c701424b851a092a17ecbff0cb22fea11ac02d046904a6094803f0cca0bf417783b08ae344bc2b885868b3735341c98d268b231954708458b80f6162601883a9094e21b443e9236841316bc198887d1126082215dc2bb1a59161e0ec856b08a515fe039807b196115f61c9811b080d04ee11b84070275070e0e1808a89070074241457b8b5e3eaa229c4531c6915de7c286551eed15c60ec912f0ad647022b6ccf119be030c676456b80c615aa11ac031046915ae7f9944f01520b3c85d42f183aa0e241bb841708360bc22b4c01d00b90d06329834083bf0a0c01684f31fca1f540ef8f6922c915960eb81d504a207fc7fa40c58d060312127c041049d10960248424861f020c18744d5810a1352066c0770199156e2248cde86cf00742ad4095802202520cac63903290c1e25a836685272a6c183424384860a4a298c03327cd1416019923e81530c9c05444f79e3644ba265c4cb0b61138622f84e0861719fc3708143061513d672c908689531f4c43f889504250d4e19e8fbd22ad0ac68e7889500cd076e0108564833301e425440c5874a0ac2028c33500e2007400687df01da139c06281db033243e40284303806a430a17fc0210121085e3708537042e04bc18182ff06a6161c2cd91a2897712ec9ec44ef805e13ba0d4c02f035110ce03c8432895312a427b44339602046c2548504864b12a4017855309ea3f4a12fc5310b8210cc12f83248acf00bc048456390de22542b142c385863c522b2c7c70f963e5c43c871c835301e425481a8818f00bc2578287018e06aa080c101245e2cea2b1d3d922d6144a13ac02f023601dc3e387e92502230c43784af050e09d421d86a91b1a0322115c6450455047e3258b58816b047c05a456199a6194c66a424fa70e0d6c07942098412421a0bdc67f0532526c9e78a8302f6093a2afc5371f9515765c886531725156e013807101da20aa240c6531e210a4e00a911d092e0a4c2404559822e046c6d145579dc6194c770451b8ca63252287ce110ca6384a02cc0591e650c2e185812e8703198ca38430b8dc214dc185851b085a17942e3863907010c2e29b830b0a1e0e0207cc0f92799155608d8e008a7714ec2164541a3620bca29dc543225914e625388a489b316fc26c45359de6194c77845338aa64142276c11509d914b63298f028a5718dc31e85750ba914a600f933c8a47009c13a4095898e097400980948a43048c58d451f95a21a0412182148a3b419c216451995921462212c0830d0a131c8ba93052092537c2e184251f9616c2273c02709cd146621591d3228604a493b425d88be042c8c38a9b0c8a097227ec42b09fe4cfa187c03b052e44ac941816d09fa07e4322810c816b021c29c801b05fe3ffc82385bb016a0c3a288c1150401143e2c885868a13048c10045078c72185c30f85d48a0b149481145038c7205fa273c07109cd065636e874303291406038934e83c700c40f144fb8082430a27bd02309eb149458042c58aa60b120f1c11b0d0a021c0f14201810a0802279c86f10fe1c72278c553037d13be25782870f2513b63e9886f10fe0b1a275d1c7106513a625384e289cf00743f544e380f63b3486391a0899b01cc266801d1fcd136604283bb2025135629e854315920eec2df901289a7007422b44cd80e65002264c02b003a02462a98090898b01cc12d8393269e4fba261c4971f96150c93644c1a866119202bcf8f00ad12fe43791a4887712bc21d44bd895e1a9a25dcfd10a2512e601093f6861f4adc845830f0a5d12de04388ae896712bc2fe44ab895e0a242fe445780561154834439b89a60d6c3564213a10e16bc104c525204a10b2101c16d26b10026004844a83bb194c70140cd805a1f3ca4a40238726101a004c08b085e12ac897810b0cc2002401180cd0426194c71f40cd821601ec067842f0186))))) (q (q (q (ReplayFast.packedGroup 6 0x31140ab81310347143404e93ff163504c600280030662224c43e8571011635a45908b23026235aa0abc00500060cc444980210346055c6368123163611ea0d1c1c50252022a0abccb30ca632d20a3c0970ae231a40108d66826300140984129804204a2098c5af0af6145c28a8655090e12242a78551112d04a61b685af0262145204bc571012e045408d8117083a2c6c04ec5711f49025e119809d012e01cc1ca8feb18de523432c8c7118e619f410b84da812f027428780310be6025a04ec1c300ce168404e81230251027604e8c6882532c6c2c3409d813a022c8838e12802f005c1f44095828e02540d1815729c616d2075c5ad1821030e0108b6e80cf00c42e3833680bf472c0e94055803e0074629405180ea060a026c2150099003601487d1104600343ef8f471eb2350c7b684e3041a115422b805f11ae128441580550a9a03aa00bc36f00ce0b2400b806700a204e411380290ae206bc0948259018601dc03985db185230f41848c3e818704a412c8227009200a42b880c3044e0d5a094c1af044e00a4094807700e6310c1c98340835f089c01481b5025201cc2f3401780ce01240288571002e04e41dc84a280cf019c1b740d39e1a024478f406781a601442b882c7035e019c00bc11b022e113400b406780a2034c1638067035e078409c41af8dd6085412f81ae83c309b40f0807700e617dc61a41e184da00a40f0857106d20efc19e83b5014a09444148cd0877f15c41e1823319ad0da62b88ccf0806369a0f0c26d0052007c3e8882303c20a9e1198cf084db0f5c153858680cf0b1c288805101a60b1c09c819b0a3e00a42b8806704da0da400e83bf189e029462943698ae2163a136c0290ae20f5c2ec87d107524f6c10040678a3e00a400f91590fa2225441183a903c2127c2db8e1909662a4c2d180671c61060e253826d03050b1e02880d30ae2120c0e18571077213fc01487d1104607841b482c68bbb1bac266c12315e10b1e3e9887f10de3b9c7778f0b07ae0b1c78343b98ae20ee4266458f8fa2208c1d481e10b6e35ca266c02903861f4441183a903c216dc233449f9c8e0f5c7264483822e3e92226c6591b61034e028835101a6014422640ed850a0ea425780ed0fd911362b881171ae2045c2b88f7881a7034c1b7c05106a109b6242826c81a7034c028813886d319646f840d380a2066c0694341846e0a1466286591979066e039905e825300a42f0801d0b1d034e0288571077200a404bc3370fa20cc41a040518ae2025c024818700a2379c028940300a2025c0699131005215c421187d107523812028c09701a6066c02881c3036a156a028c57109fe44c401487d1011a208c0288259036a0da2028c0290ae213fc0468df7005215c427f87d110461f4c46191310dbe1994094819700a2494c2b98c9909420dba094c6650fa621fc36f803f0252150c8328785085a1c3c384848505f61f341c587710e4a1134250846d093d066e0cd807700e6070c0da827b9872194c61d419b8ae2066c12c81b504f6007c00e83bf080630a20cdd131009200a42b8819b06ae030e00f801d01850d5e3e8808d075239220cdc0290ae217740ec86650086494c2b982cd0942066c3a2838926a610b42428ecd0115034e04b80d30ae201240c342c98ae20124149c11b0839084e3298ed681c73b7c1098ed281a7025c225835701a60b24241806f153600a40ec8293076a4d442ad8227007e131c99480e307fe2db2149c0710526065a241c0d3005215c427f808d05921f44411822705260da4028c02924a615cc0cb84a100a2120a149c4c7028e0a4c6fb42c9838615c427f8029059213322fdc6650dba43349298573106e1a1a164c049059237c2266c049193a324c2548c9086af00a42518227099a163c2f982330bce310c1ab8c3c8bcf01bc54d8227007e131c0a382930bce08dc1c98cc30ca632ea2f3c279050a038c66393510769163e0148571003e104c62f8357850a0d5a266c029003a01cc2f944a3894613342c7807b0ca632ba266c029099a0e4c2bf458f805215c42f3801f1889025e2c780968bf315c40c345f59e66194c795451b9dae194c76a4097812e112a069c51b192d025e06991f10ae2025c2eec01f0bb3007462b865318a9025e04b827b071f01cc1c6cc6f0517194c636427b80521f4404683a90136194c105ce3b02ca38da04dce4302ca38fa04bc6f3005211a43e8808d07520a2c01487d1075220cc411800d0fc61f4c45c887f0ea6176412d84cd2496025c1c7838d04f6194c0458e110416026a2ecce3f07ae390a27fc01f003a312a069c0d323e10b261648df885bb075c2ec81d485930b246f640d385ba1b8429b919d08560c0427f80d285bb00a42b882dd0bba007c00e8c5f189e0e4c203948d046e30a42098279078d17762ee8029046617cc03985f509b63faca468c7089b705942fb8a930b463fac63584db18e917de62080a5186d17d60398653194d17ce3e8808d06620ea472881651c95177601485dd003a01cc19b45dd996a32a466180a507263304a46816519790b7637980290ae2128c23485c7003e007462f8c5318a20cc416e85af10fa45822e3c7d1066215fe3298e3c894700a42b8857f066e007c00e8c56866f1f441988e4484170cdc1058fc48137122c452809b0946400c34d87b7229a4c922c7c5710b0b) (ReplayFast.packedGroup 6 0x75408781119e86160c20a8e5505e5041e08c805d22ce017c23480930dda04940ec810703ae07541c4825106ee0bcc1c5826d07dd041e0148106821f2b0413583a1017d024e9c2805f8886017437683150626024c02f8215074202fc09c81250ae2071c2c3858b033d032e1d0834b212902fe33d85d280bf04e402f8337012604942b880bf021d017e0e1805f066e032c2b88fa50b0e0464018905f0042044202fc05d062a0c4c02f9167066e043e2b88fa50b0e00c404e810e838f10c41b640938ae23e9404983ef066e04e40c9c01f023200a423481118fa20ea40cf409387de007c19b811900520c4c18a805d22ce017c049846904bd043e0e181190125041e01885cb1811017e15a82eb0b99015602a8363173d017602f805d020e0c643719507030a075c132938f075e043c1cf947f0e9d041e02e83190dc60764051c1d705b6075202ec05d014612dc02f40a380ba017c083805d00be028c1658571024a0444081905f1f4a04640108121115e02842c38031012504460c295070dd222bc00a8305062a0ebc1cf834c8147071c02f405d866e017402f8aab04c60444a6d85710146417c7d281190042048410083db2186010c04980710765044601281212185028e03f94db04ce2b54a2192c7243e192c9e682d5075e0e7ca84829b07f2452c08882f90c7e064a02ec33700be15c40ec805d0146510a158d39b09ad01762b883ef0052110c7d2905f0aee046400f80750b5e01741588e40857740dc0bf4237a62e2c4c215419ba2c6059a068c3af073e0d2c17c40a3862a487c036c26700fe472c16a93cc80bf0c3409c806d0dc60c640eb938f11b20e1416781d9045e017c03680d10632075c46c8af3014501b6068805f024a15c4115819b021601b20cdc081092e15c40928fcb261a1654a7f8aa5072a4ccc7fb90670c7e152c5e68fa709bd017e18680d1024a15c402f80390ae23e940688341033608dc0188586846f046411b826f013a060211bc11910e209bc04e82330fa60aec2b185a4813b008482f405f813a0d0408c80d100be049412e809505e208dc0168029057d0bc603b8270846f4e84113809501d906069d080ed8466164202fc12101a208d402f83410ae2060410082f1046e317c5d58dc31b5203b466c423785e2046411b93a104663562178c07728cd08de010801f170d017e090805e83670074627405f80be0764178405f8682034411a8181075a017c2b8823708ce161c0d9855319a613bc6da423782320974049823300e60e4202fc31503b2017c20c823702890eb613780d0872b11dc832851d0851060604e80d110e20d0408c825d046608d4049806f00e606041c84235840208d2049c7d310de22542c3809308cd0976010801f0779043e31e85970f1a4cda051cfcb261a028c0308ff680db02047e58a9b078208ac24b930d20ce3f0ca28403980722a6c22f825d230e102c9d1859900da043a1b7c07318d50d8e02a802116f5061618992c881a307640c2836306de155c46c831903ae0b3c37180d10bd10dbe09c8363861a0dba068c0d10e16489c869831906c60e221b7c44302420614092836f115e02842c3436f868202742bb81e107dd0db601c810b08be461c330840b0a9614142c684dd088d078601481e086d319543298c20817f117c8699187081617ac05f40d1870a4724068845886c7105c990823724e106161868139061a06121abc8d906321b8c0eb82dba71e0e141c44185830a0b6c221434d869a0be216dc1df05b60eca0f0c11900f6007c8e781e086830c3419bc125020506160c2830d824217a20c2c139024a15c4221803120be040c1868e451c8206146b6430d806219646b88e4f00420c320c2c0210a4e04640c2430d82320172184c1d70b060752092c2c7024a0b2671c86531c810b1e32c86551c690a9e00f8b7c84db007c885405f84e6017a12fc363284908de1d6841b075a0c541e540f980fa0ebc56080f8842b0ebc560950484170d440b285f483c3061443f85250e3e15ea0dbc085089506be02e86531e61068e58d919d0a6e0454215934b08c64b3425f4157a33a14dc18691a482a306dc56440cd885a10ac231852e815b3c143298efc810b47c400b80850092002401c80cf08be09748698227035a03340008151076a02b49d181b70a5d05460a8802118e905462b88d72819b01240d68151019a09ec039856c82a301240d682a6810b02142b8838d00420f9204bc00300021722042c0970ae205440268293071e005c04b8151009a021401887d1011a0ea40ab86590ca6082c24f41578a020f5c71f40858ae21564119868119c602147098aa50922125426c83b100b610ac29e8f4a82a3025c234815102ae068c2b88293028d055e2b88d6682a311a404b81170a1e00c43e8808d075204c41eb8460828f00c43e883a9011a04c41eb85a71c7504c68e28e3e812f04c404b80170ae205440ab8017012e04c40a8800500023fac6568407046e52346218279028e33220a8c00500020e4c203823704f20a140d7857103c214349ff81510ac107862b88ccd078e35ba0d7c00500020e4c11b828504f2000c198886d080e00840d781e120be085c8ce85370dc211dc8d241e1804200140008393046e0a1413c840718560f1c63841af986a32ac0a3c509078d04c604b8571028e04c463b8157804235d2098c57102ae)) (q (ReplayFast.packedGroup 6 0x352c0528d3c8197077c2d8400d80c2019c097807b022e00341eb80cb003e051a065c58b183d00360308067025e01ec01881170196007c0468233001a38ec32981568197162c06586531826029461140cb8196029460840678072019c07c40bf80f602fc416887703225034236406781fa00e4033811502322c6c6ff4067802e0184a10803900ce146c01c81df0731019e00b80fd00c2508401c857100ce0164071858b0be9038e03e9457044102b601980f700fa0b647d84067802e0184a1080390a3600e4018858b01c6138c25085f501c603f40ec857100ce074c0eb92cb064602b2033c0fd02e201ec01887d1106615c43e9887f0dbe09441358191221609e41c58067082e0c748dc83e323ae49e438586c10a8614f43d183b1166216e2071c039018b007c1b0406784d243d456085a30f4a3eac36084850bd901862878017018a019c07180fd022e00e40ec8129006203c40308079269613ca030c0fd28860c8c1cb83350ae2099c03f921f076a2b54322832b00c103c60188397066a03f490f81ff28860c8c13383b515aa1914195807f0ae201848e38823108a4e6413c90e680c34f34030810508564d4c56480f119e104a6a218323243e01fc8e584190756091a071c01700ce03f42b89443064611fc963921f03b202b607191ca80cf04e4062812f022e019c29a80ad0332065a033c11700f6077c0338cf300f6045c0e28331112604a41974139a3e201ec2b880fd002e04e403e80c5022e088402c858b00ce392c2c5807b022e071419888930252449209cc0c5027247c40a2801f022e01ec033414597da00c408b807b028a17945e0414580f6045c0e28bc10662224c09480ea8273005c07e919d0a6e151424d81690855031601c80c501f33c3c01c8480818b005c2b880c52862487c0ff80f908fe00e41cc91c71046484c2fa40f9802e031407e857103b201b690f9443064601b2071c41901f1031601c812f0bf2005c01c8145025e03140718571006203f401c87d3030621bc43f871d073201642fa40c580720314071c07b1bcd031601887d310fe225401c83610272038c06281e10ca63ce20a2c0170072000c00f8361028a17d42c48de6828b04bc0028571007203f409c80590732077c0cc8ede80b303dc01993a300b214ec214405980fa126c24e8625076101463a2938e802f022c0a28e13013a005c08c814500b231bc01080511c7e03f480c81578a1a140202cc031023203f401c8ca1004201d402880911e66406479b4017828a005c02c815701fa14847a241578062045c07e8c6f004201d40468051269621bc0ab8f7320323dc20abc0fd0dc2467429b84fd2349016600b814500723c4401c80fd194201d40188f23036a016200bc039010a051401c8f1101fa00e42b885850072005c0188145036e01d401087d310de03f401c8f230dc2068c0ab41b7807232820d7c083035d05160a291da836b14dc2ee830a835f06bc0c04145828a022a0d7c263156a074a0c0c0830d0606040c9c26505bd05161458031028a045c03a802101fa0234028809d0ca638ec80c8e368303092c0eb4145828a00e48ec4145828a04bc01c8493004200c401c80750ca63c8408c81af0122014413041458072327a09cc0391bfd04be29080fc824b01fc19f411180921a148ba84c7036a132ca6f41078706074207ec2c7059103b61db83a8818b2fe40628f20819730741eb8c18818b078479840bf9f1e3e5c018843701fa4e6204ec039036d017e00f802116ed017609083130421015e8328ab080730174376805f0d0200e41d28087094a03b48ef8247013a0acc062805723fa4ada04ed27111b24b9c82240578dda1a0407684a5074a02fc15980c5205e4bb43de93648073017402f803900ae0c6434086ed053a075c0ea830928aa04bc2a0405780ba017c01c81d90d02050c18c86ed053a075c0ea82dd044a044201cc13900ae041c02f805d024a15c40ec85c1094a027401c866a813b017c02e85c1020e15c406581b5066e3e9404e802907dd027608c819304660272065c5711f4a017c0a2833700ba1704083811904ba08cc0908201013b09c40c04057827215c47d2805f00ba015c0838571024a170401c8337023202740cf905f0b0e01cc01893a0813b017c04e805c80af15c47d2805f00ba09640a281070196015a0a2c1210469032e02f805d023217040c9823302420514100838b04e2032c5434193803e0fba0c2c01f00422e0a02bc05f024a01742e0836f04de16f402b838b0289015e11e8bb5105a38a402b8e2c821f00c40168d2e820f041c19b805f00ba21c42b88fa5027204642e0822708ce417c2c3807300620242083c05d00be15c47d2809d8b82027202fc05d0dda017c34183a501da041c18c94ed24e23e4400a83f9048e411446c410780ba1bb402f868301da0e941598107017e043c3d987892775043e02e805f018a50fa05fc0bf287d041e1fe840129ba226205fc683074a1bb407682b30d6e3e44124831304c602fa076c31504ca4d5a05fc0bf075d03161d286830dda031400a94db274a403415983a323d208c2062c0c50e562262065c28501d9024e6d5801f1815017e186813900ba017c04986ed03b2041c0c281d703aa04440658ac0820f041c2b883371f4a064c1f7410780ba017c049857103b20cdc08781071f49043e376818503ae) (q (ReplayFast.packedGroup 6 0xdd41bf816126122d14028409ba996064c14b9283043605540fa407d843a01f40dc81d5052e0dd49534097957e02361ce936c810b01f403f84f7043a00dca6592172582090434b83ae80fb06e4a1084f680f700f4184805907920f441d381f5034208740b6406da40644ba033c21d0b5605d41aa81a129d1018694392b480b705c401cc0130071016611f90c903a5014631b85bf266101362588c88807f01ec08d82088073198c6ed866306c900d675486531d5500ce9c781d680630c34055402d8ad602aa014cdd502363762011c07723c5005e2d7808a802744bc006c0fd001a005c9be80390046004c76a80310ae208ac2af80591dc200a41e08fc28027003407e80170ae200b4014800d002e004c016c067025e00b4011800d002e4df47e585250a6a04242ab402d801a005c9be8023006214b2011c033002e003407e8571004600a6115805a8047003400b85c1025e00a40288061006a159414182fb00460f647b7802d06a5008e0148051006215c46dc8f81022e008a01ac051005200cc01c85710b360a4c696948d1a8d00a60148017001a09540148017001a00cc07e8571006900a600680170b8200a4097803300a20184042804c802700fc0094061801a2f3400b40518062003400b80fd007215c414e822b1f964c342af8525089e01447978f211b3a04641528f0f0216025401a4051802e003411580fd0ae200cc028805b821600d2028c033001a03f400b930d089e157c01c8bcd00da0e1a019c00d002e125c01983c10b6500ce00b800d01fa178c2b8855f09864c3414e8081098100c601980cf001a005c9be85710062094c2b880311ad604bc018803300a201362b8800d002e03f414e84c30ca615c46d88dbd0afa3352018c00d002e4df4026807d1dc204bc006801726fa3bc401880fd001a005c9be80391daa00cc36e822b092e3f2c98680610a86457402d854d0f560d6439c407d801a005c2e0804d00fa045c00680fd02ca005c0198571261a130c227808d012e3d3c0118d2c812f00e4018948d0b3601dc076408d9efa008c6a3407d80723c3c00680fd02ca00e47958285002e3ca49be80330ae2076424b8fcb261a01842a184c30bda113c20a82ab1a4e083c3c686950d162c22026c04d001a005c9be91ec809b003400b85c1009a01f400680fd02ca021608b800d002e4df401c8653021e40ec09d407d80a2003400b937d0072084a028c04d025e00340288039002e4c34227806d890215c401c8187006201b404b928106bd01b643784370ca612bc69440518072082c006404d801a03f400b80330ae2130a019c00d01fa005c2b8803328ba00d604084971f962a6c2a181008067003400b85c10053005c006812f01fa020498685e30981005e00b85711ada15c41ee801781fa003400b809d006a003400b80fd0146005c0198029005a003404e84251722194c2e14033871a0084006809d0d0a021c019801700fa045c07e80a3154a1da4555848504a20444026805100da0cf41578cea80db308c89a8d5280a300340198017044e01f408b8f8305d20232026c07d022e02740068aab04a21a140438aa5090a005c07e876901460444036403584522a6c0524033801a005c03e80fd00721b74332901b0109005e03e800d01fa00cc04e8685002e143c00685010ca638ec0f18e28806701f408b800d01fa076438986dd013a2aa4555848504a200cc1c68035009a01440368bb91c26026c2558cea80db194c028cbb7226a33a201ac38d0042003404e8aa909222aac0ec80fd006643cc36e901b02ca1c4c03e811700a200d43298e13013633ac03884b9095e0a24460911510cd00d61038021022e33a471b8071095e0a2401a886710ea113c90a404d955609941318aa909221a14043949104ee3a943b783df009900ce555826504c62aa424a849100da01441809491032a0ebc019852e814b095c56491d281472a6c8c3845f02a101b636e8aa9092213540d7831d05c500ce04380330776069c55d80e880a32aa42488301032a2aac13282630ed21a14043805108ca0c742158277075e1c149738732809b2b240664017809a085a006c00d0ae235b42b883dd001b022c0518039001a002407e857103b2005c03d80a500da37ba052c017014600e4006800901fa15c40ec806d0ca6507a00bc0a300fa045c01c800d001202945db8029003e023471d81d90ae203f401c800900da02fc19a8347002d0296051807d022e00e4006800901fa15c40ec80a50052007c106808d24de0cd403686531c8602fe36e866524a64a4c2b990cd0bf613e439c879f0a320d72052c6531771028e051807518da01d413e40a380fa029400f8029001a00e4004811701fa15c40ec80850196028c08b8029003e023471d40a38dba22c405f833522b60bec05140cb8072021400f811700521f44411800d001203f42b888d70ca642f419a8e43017f1b7433292530ae6406445890cd282a1ce492b8b4302c10296006803900120fa203ec0391c02019e01c81dc80a31b740eb805107110186a488ac1285e0852006c00d0115005e1ac8ac1215500362878017001a0184a1091f080b33bec0528ef0801b0034033801700c25084097805900fa077c2c58cec80fb03f4a4881d900fa03dc01980ad04f202fc25080e107fe2b04a8282a880b315c407e867b00b2050c065865303be) (ReplayFast.packedGroup 6 0x31c41b38bba80b30144897801500be01840a68059082a106413981d323f20a7c0d0816c80b30144030805f000e01648ed814d002a479c0aa820323f10166091912f00a20184047869d023a048402c807d051e01c41d78179163e311c02b8105236a025627086370f66030c2468771012a1a1c81a86f10197150c38840c380ae05e4091912f02420c8c1ea80ad8ee21bc404a82f480fb0ab4815811080c3017c34e8007225e01848fc807d014602d405880ac816f119420540b1a25e2b6400880150cd22c7c6238aef08ba11cc1e980b70162127406a847c816b44bc56c80a3024200540568669188e479c23987c302b20f4c84480b7093a2b0a056c0070b0d01f608e8011002a105c1aa921d053e03740d08669045603ec07482b127a62ab431c817f02c10186091912f15be212c10e806119c6041c05685ce80bf001c897805f15be476a02fc05f017644bc08e8011002a01c43348b1f188e10c422e821b043246d403ac47906aa04e40b0856f076249648a14061802a16ec0a2405f80a2001c02f81ff00c2113c58f8071800e476a02fc449029a02ec34e912f002204740e981d5188e40ac17d81f5066a2ecc090811500be009c329915b1e1d0186028814d022a194c5db836718d9014603080071c22194c028406180a244bc3348c4700c247e4091912f002a311c10d80970afe19a40308075023a04d41f5811500e2022c16581c101be009c1f34075a25e04d408e812102e20492030d12f026a0a5c893921d02aa11cc187944307925422028d12f026a001c08a8e13177238d43348b1f188e113c0ff86551c8205c4637836719d60c3c0aa9126800f44bc2178051000e0184038868500ea01f486d8cea80c304842258123085e01440038145029a030c0308115016a37bc5db8e35098a31b205ac14d225e04548f683930ca62ee4637802b00e615e2047c421083609cc965407da25e01c4342807515c6436c8a891be80eb0054091912f0d0a4ddc5558265026a051455494cb25aa1da4047811d02420eac1fa841725ce03740b0850301690186028807c800f01d40288123225e022c03e8061240604d433186671bda37cc0038df680c30fa4028807d022a01849ee94071bde007c04781a91c6e33a400393d708c10186015812300a2048403e8011022a005422a80cb026205ec6f38ded0866018466f8553269237da065c455005604542538183086e16bc434886b10f23f1c27a846a80fb38f43298e4480eb022c0918051225e01d4a4b8e2b007e391203ac0750ca6501a03ac08b00a244bc3f3803f0afd0146091912f0022045400a818f00a2480c425821d00fa1914331814d048601d423480e1080a0e2c04580991c7e38ac71a84a70aa6195422287c90396390203ac051002a44bc03e91f080a344bc008801500ea022c2dd868100a247c400a8075011616ec0618183027a1184065802b07d1030e07b80c3172d03de00f801d2925032e08a838f0121025ea658683012d01d60c181150196129c070818127ba2edc00f802b01e2138c03a8def18da1a0c07b418181960384008818103222ebca0d8bb88323154c08a802b0ca6507c0df4181819603842a98115064a1a0c07b81810056194c23881be83031a0c07b912f29962e2432a818122a22ef2070c13d08c1032e09e80cb1c920e0423340cb8262063c08a832507020fbc89780cb257a050408a801500560ecc54092bf066a055417280e105f62b62056c29f015905368978011043a485c960806520d605340fa418f824238043299496827b4e1c13c912f0cce480c92283d7027a47c40458469037a04c40158b3709da007c9ef41838246063ca03417195aa028c0b4c64501fd04d600a813501350596191840e82a3187c30d92b880af2c7c22d845d20ca015a0a2d12f045605120a3c2650689051600a8497261a50cc2ef4135843a487a04ec4e51c0101c6038868515aa010402840718176021c342937715521da421e8071013a02d431c8aab04ca2b5404d94cb08ca04d48a8822d157e05fc1d783f525ce058209ac0870d0a4ddc5548769087a2b5404d80bb00e2027405a863908ca10ac205902901ea2afc97383f502c204d440240b5a9c6137c80a407195521da421e80870d0a02ec56a809b016a14840a381510d0a2b540388aab04a22aa4242814502af0fbc00f8fa482a304544024147804a048c861407180e2417a0a2c7cb0fca417c8a083ee822308640e940a5881a0294088405f80be06ca0a1c5630785034e78a82c30846034a09dc027003a4b1209cc41507f6088a094c521015504460108b70821f46742f8853e821b16a423a4109862e510a083c37f06fa14c2035c037043a488c25a8121069e0ccc03582f8820b49a43e0922080af015c102410180560b1207ec4f7065903e60f3824881ef2b5489740f18056024205fc0bf02fd03b60ae816722c60dfc08340e385e2156a065c041228e05041d783430195038683b816c81bb0a7c06e40cf802a003c204815c819b0ab4079841707fe066a065c663028211cc0fd40bf86fe0e0c0ea40a5808e007c206409da25e021c14c8a83253e02748ef92ed04ee12d41d540a3a2a210fc2e7409da25e0a64331927f2539026e10e81b903aa13dc1ba829729b10146a65808715562aa4248801b00fa043404d80511d4a2b8a028c769082e086c8a8922303aa)))) (q (q (ReplayFast.packedGroup 6 0x1340298e470a520fba024d28d0491002e89780090092212ca21800a8093002489794cb003601241d7847300a10126012912f0012105c1968349073e4444563400ba25e002402583b3009a0094005803b0886014c0c281a90091012e1d9804b0076005c014800b00a606ec32c84ad1c7d014e0128fa4809700ec221402da25e002402680250016508403a802d076601261f780271f4a007c3e387e120be014c2c3402d8012491403a802d00320134005846707de03c4081402da25e508400c802900120134012800b007600042098055248a0f0c2788442803300940258157225e002400d81210052012c03f8049009a0094005803b005a09941208057158e07d4323821b099a2c4418f854d20be0fbc2c384d3005600648874057801244bca65803586860d541d7402da25e0024016801b00960124026800b03ae0bec02b8645048a07f419a803507de00ac2c34057804a012c89792cb05760024016858103a6048412481e501e500a6004912f299619fc14c93cf0052075c56e824880530024331829927d644bca65826500520eba028d2cb06ea09040fa404d80a2013408b802500ad01360268025030e148402d4051809a00940c3401580a20054a17405b86a201360048041225e532c1a782ed158e191c02e404b804a44bc004806b022a025442592c101f900b61838349073e1bba012d12f0012532c012807f01aa099c084812122960624016831b012e0ebc0b4824c805b510c8974025804a44bc91a8008804b44bc8a4912f004a0134004804129960ebc14a835523ce012c89780250012532c02683af052a01041aa91e7019605d4028802d00160d4482f84670206161c1f781ad0991013620d817701950096026912f062e0c9c0168351035a44bc004809b29960c6c19083af052a0c9c17d800b004a01c432292fc804b0e2c17380ad108a009402187d0809b00b4004912f29960c6c19083af052a0c5c193800f00a20134322866906aa019c0fa81cf04920fd403e8085019e15d49bf863b1fd1013607f80088087417c00e83ee806b456c1a8402d805a0104004402d823e44bc016859f225e00240e7922316b100b6897800901ea0a540eb824907e20dec2084029801219fc13f400b801201bc020801a8013002c0558009025200ec2138029005a0fb48979421289a318c2b58135009a35840ed812a805b002c0948029006a00b45d640358106002401d8427012a0664095402d806a007c897802d1ac100d600581290052020c004803b084e06a409a812a801702ac186800a801344bc01a812900760024094812d006a010c6b0807900b604341f64079806a016c1f680790b5202aa03cc0431b15016e02d8035008600b46c5405b8076109c01a8043026204ac02d84750ea60d5c2b58d8717363124013856880b700ec2138131025601e4021812900fe099c90f843128424b1ca21947d07da0bec9188485025a11bc43d822f1f6e091c1c5849900b63a840848d8a80b7194c0168d88808700ec2138083023204c40958079008601fc0618125284200941f683cf0951010e04181310256016c094803b01420f34004c0430012006a050c03b084e01e408c801f004e1f4c43f80a11bba122c63140a18582377a004c0a1061a002202dc05b010704a46ec405b9bba049ca1880390216029408c803b084e054c0958079010612a41f6805b08e9020e0138bac809b0094017812b0106006a01dc04d025200ea003c0070a0d03b600380ec819b001c0664139800e0de209bc0070a55019e0038066826b001c4404133800e04da098c00705ad049600390d88247001c1274121800e052a08ec00702650456003949e8223001c0c5404f800e013a079c00701e5028600380a0820f001c2ea4069800e01a2082c007065103ee00382bc81ef001c84e40e9800e2cd2070c0070621037e0038a8c81bb001c0ad40d5800e446a068c00729d1032e00394ee8187001c0a740b5800e4282058c007261d02b6003925a812b001c862408f800e058a043c00702bd0216003815c80fb001c0b3407b800e052200dc007003500ee01d804d025900ee01d804d800e13ea01dc00b0156001c01d85e9067100ee01d8485155100ee0038303000e021c897801b023600ec0958aab04a21a1456a807b009a44d41e2407b991244d45f04075810a44ba00ac263002901c655f912e80c3105c09c405d800e0174068405fa4fa1c44859878c80b3087420240578a423e92028d4cb0cce0d1200ac667028d00460e781fb03de07e2003c0132206001c02c8e1300b20144091912f023a048400a81790cd22c7c6238057236a086c082807d00224874030847300be01ec27086370f66030c24680ac802301c48978c470432086c08e8b1f236a11740088669059a0b8400a807480e344bc6758c4703fe2c7c22782e100e22ee203ed12f188e086410d81ff163e113c1708141054611e45dc8ceb00e304541b38c6e80c3311c10d8b1f0cd2487423980a30646138424680ca80b301c4897811d002200541708669163e311c166845d236a086c10c805900ea017e334921d016202d202cc179024644bc623821b020a047458f91b500ae01640288121002a017c2398061054601ec04a4061a3f244bc62381ff163e113c08a806106ce0a2a030c2e107cd017e8978c4703fe2c7c227866905c204540a0921d19da) (ReplayFast.packedGroup 6 0x1fc2858032800f002c097807d06aa0d3c8978001023a00d4004818700c6009419a800700ca087410c847300fe05940eb801723850196097800b00fa00d48978001007a00a42878355069e04740048187004a02d419a81d903a6075491193e105f60044322840505ca0e4c41f884501160224469887d112600ec0328e450a66390a032c6530a7207c201dc12f0381001e005812f006a44bc00080290a1e0d3c08e8009030e009419a80470056001c01d81d4800f002c097807d006a44bc00080290a1e00ac1aa834f023a00240c38063004a4c8419a821908e601fc0b281d7091a0944388800720a614946418513160d015e0978035225e0d54000803d005204740048063264202d403292bd064607ac24680570e2208dc06f4065825e000401e8035225e00a408e8009026e0d54990801908e60ebc0e982d105760394916808680770bec0524017802e01f201ac03b0a1e2c7c8978001007a2b7c3348c4703ca05f408e82ef0226497c83c801b01b2117456984d1006a041c190818d00a71c8403d403b8076002c0298001023a0094032408980fa04bc6338c6f013231d2032c12f07de119c02181010205014e097807d001644bc000803d035a047499080b5066a087442593e300d60bec172808b033e2114253887d24121214216813f00c9005e1c98bc0800f01f44478895105e1f4c11d801d18cd00061a7812f0112005c8978001188e08640ff8b1f017a113c56f802906aa00d400383ef0206417c08d8366800f44bc623821b163e116c22e804515be19a40298ad915820f4c05c849d0762001c23e4089a25e000401483b280c34ebc03e40178002005c6938281005244ba00bc00b0002005c0748061011244bc56f866900a6025c5d882d31aca01f42568027050e44bc074806f188e07fc58f844f003e14a43e3816f10563b3429187e9036205ac07785d101922cac1f08601243501860308e0500022c7c8978c47008a19a402991b5043247340f28adf1a1e133c83c811080c3002c0008017011203a200bd12f188e07fc58f844f01d22b7c21780810732005c030812f17f63c8c650828d06cd018603e825b193d005e03e8291035620b43f0836102764cb2000c12f225e143c000801701aa480c01b821d1096485c03780390cce0dd4128807106aa027c560818719c200bc0268f3d19463c9417f8da0802f0d3c000912f002e01841a84067825e155479040178082006c037835b002e0004287804b825e012c03386531a4e3c842b38f2e80cf04bc6948f230ace3cda025c12f013a194c6cf81191e45005e000801700770d3c1a84021807644ba00bc001225e0c3404d80c506e10006897806700020d54051400180ce026c89780a10a1e0cd402581d303aa09440f782fb05ca20fc422884111a6224c41780ad000202a4915807d225e1914323866704f6018c903838b08a2144c2a9852520a2005a000d12f03aa0bec19a82e5108e074c12881ef0002000c2b1922b0cce07cc05280bf009a09ec0108cd6817f07640e640ad80fa04bc89781d304a202ac0d580a900aa072471640ab825e0cba054c21f00f9012e0f581e9225e0cd40508067003602a40eb82510096002c0f480890035029609780a4809701f403781730096414a054d12f0432019c1918034814b0b948ad884702860152033c0a10a1e44bc05282fb00ce0d5456c40678a1e028405282fb225e07540f4801b00de019c1ad884b076600bc021809108cd029619a82e5108e0ecc017812f0206158c1ad846681430284097811b02050286097811b022e35a404dc061225d025e097834f030d025603e8077126a457a046c12f030d021603e80730bdd01ae03592c1065a212a026c04d00f9020e03e82b7087501fe8a8841e80fb002c8f84079803207d2031c45925d645443a5406180c60022014cc47163e01e48da821b08b60114334806101ee1164239832303ae12340148ac902a215bc04340798cd2014c0044031804e00c203ac54d011d018e05490a7045a018c2ce849b08c900c608c801f2501004e8978075002601e401883f680f301f403a8079061a0da203ec075033a01e603881dc80eb2edc03a80711c0101d6897801300623a7a038c06b225d019e097810280c34a4c17b91b50735017633d90b280a30a84028405ba1be07fc8f3827909ce4f1c1b34057a25e18ec87585de801315c400485490271014e2478045188e10c423987d700c215bc1aa807c80a344bc331847303ee0eba026c0c727e2083a025c3930afe326a024c593017d00ee247902908e6173a016c02d054e3152016c021003a2e82012c06f003600f40714019851e0a7c1d740158282028a005c013001300240208009225e532c0059151002a012400c86832872023401280f903a5009601d8009001644bc00a8049003250e43349151012e532ca1086df004a0994120803503ea073c016870d0e162c4404780850c36043c5894049a25e0024a65821d2582074c06a8241006a07d200ac00b225e00540044019a25e00240059151004a532c00c8265075e0a5401a92fd03ea191c0e7938f005b495c934808e80531c24388864700210066004912f2996002c8a881d706460ebc14a8025006a01241fa80ec802f1c24180842c8017002c090800880170064081802d0aee00ec0258441225e002c00492c10076005c02583b30052)) (q (ReplayFast.packedGroup 5 0x9c214400f801604bc03e912f001e073c623850f000e45445608269023a0944004830d0002010400a80dd00d200440fa922308d2061c216864504f203341ff8707047202c49e8882d0a9a3e5c21a84391a4a00bc0308058801f44bc1358007023a00240ea80170a86009c21480bd001e41cc059400fa25e001c014812f00fa44bc003830d0012061c040806f001e009c214844f002e1494425915103aa00cc000811d04a2143c018820f005e008400c8833047209e40fe86470072199c3e0938f1ee23d5c0538f74804304bc03e850f023a44bc42581d503fe002400391510066003c0378081006200bc107830d030e000425d8043008a01240fe8279004213ac11c40498072199c6134045805e007c04a8867018220aa021c11d0012001c897801502463702018c12f225e001c1868009030e00045c4802b015612ec018801f0246335a018c07520d1009e02080dc804344bc42582b8803301f4097807700121f448e38092802f44bc425800703aa09ac216842b2286126c06e804503da1194975805e8013001c89790a70a923fcc1938009015e01ea003d12f0032005c06a821d0676001a00bc12f00fa008400c912f07660fbc0818fa5004e00c408c80430a1e005c2b1846701f60124091404380420064000912f008a437c8f3821b006b00cc079402180fa00641d98041006a008403481410886067c8ee8452806b04bc03e912f246a0d44081811b00320ecc1f7802700824b4c037800120be010c02d87d10a1e20cc13a8051033d00660058001225e00f408e801b006a143c86f91e7163e116c10d801901b64ae4027832106d615bc029404f806a143c00091e7225e00f400d80d721be086c56f8104806b00048978057006a04bc02b842f00024afc89780b5023a00f400b806700ca12d4073804f046e00cc0994067816a110c09781ad00fa000495f811d07de067c01584a70086138a02bd12f023a02d400092bf007a40a402b806700ca0fbc021802b025e01f40d6819f09d2022a033d12f062e0382032c07d025e0dcc2e28f1d05fa0074253802b09c6019c32a8bfd1e4d017603e8437089e10a424292091e2e11545fb4057a25e0874960807880a301f4897801b00de40a4000803903fa09e40288239064244ca027c001225e038425a81d303ea488c40f83f3210100d6960884b00d6105c0274033a36a2c442154017825e18ec31c80b6800f002c000912f2406212c038806b254e00e45ae854680030d6c005807d025e0d3c8978001023a009401e801b016a018c01a8009030e00a41aa850f000e004c023802b0846015c06984e301ae03642538e05007244ec8a3805d23ae) (q (ReplayFast.packedGroup 4 0xc340c3800b001e44bc000801500fa04bc009802f003201cc00180110072003c1288009000a012460a84130121004e00180110cce003c00080170aba04bc07580b5057201f40978013225e00f401f8bc1177e02645dc40198006003c0008b6f002f002c8978015806e0874960906b03e9001603e802f225e008c0d5820f105a22ec25e866f005a00dc10e804c800701f400886670072003c004912f000e0c340ec80470056000c002808d002a01bc0398077190e006a00ac12f085e00248978007061a1f2c3e9887910de0054069805d094e3c940488f3c802b00248978007061a02d40254005825e00248978007061a061c005800504a200ac0018011225e199c0318647001e001c000808504f20054a6c81cf28aa1c2a00ac07d000a01cc015800304a20044333803b0122114403e802b03b2008c0e64005825e003c00485d718d6000c01580110cce003c0058025012231d2001c12f0056011c00886670072003c12880090006001402a801d003e104c1e1808309e230a405a8c50802344bc003806d0012004405d9151000201040fd803503f900460368009225e001c8a88001002200f400d81fb03fa00cc06b80d0802304bc03e912f0002003c0048007061a061c03682510082006c0fe806f04f208e4419827b269e1572007c00f089e) (ReplayFast.packedGroup 2 0x112f0006194c00680011bb9000e0068ddb000344bc00181d3000e075c19184730012485c8a8803301ee199c0978005225e000c0e9800703ae0c8c2398009242e45440198001008203b404781a5046d000e001850f000b44bc0148006800704bc004912f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36297 : (runProg 6 (evenMask 217) (s36297,get4 s36297 0) p36297).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 12] [15] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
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
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h13 h50 h66 h75 h77 h98 h116 h118
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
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
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s36297 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3436,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z990,Z4466,Z990,Z990⟩,⟨(R u96 Z1607 96),Z6848,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2405 48),(R (R (R Z7438 u13 13) u77 77) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R u65 Z227 65),Z3675,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1159,Z4733,Z1159,Z1159⟩,⟨(R Z1922 u97 97),Z6955,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u113 Z2724 113),Z7543,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z389,Z3881,Z389,Z389⟩,⟨Z1313,Z5222,Z1313,Z1313⟩,⟨(R u112 Z2070 112),(R Z7090 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2984,(R Z7679 u118 118),Z2984,Z2984⟩⟩,⟨⟨(R Z692 u13 13),Z4206,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u96 Z1452 96),Z6727,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2253 48),(R Z7209 u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3182,(R Z7842 u116 116),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3503,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z4530,Z1023,Z1023⟩,⟨(R u96 Z1652 96),(R Z6875 u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2437 112),(R (R Z7464 u13 13) u77 77),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z277,Z3721,Z277,Z277⟩,⟨Z1192,Z4775,Z1192,Z1192⟩,⟨Z1977,(R Z6987 u118 118),Z1977,Z1977⟩,⟨Z2796,(R Z7583 u118 118),Z2796,Z2796⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4014,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨Z1350,(R (R Z6173 u13 13) u77 77),Z1350,Z1350⟩,⟨(R Z2134 u97 97),Z7116,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3029,(R Z7712 u116 116),Z3029,Z3029⟩⟩,⟨⟨(R u75 Z767 75),Z4270,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1505,(R Z6758 u116 116),Z1505,Z1505⟩,⟨Z2292,Z7244,Z2292,Z2292⟩,Z3250⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3557,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1071,Z4602,Z1071,Z1071⟩,⟨Z1798,Z6899,Z1798,Z1798⟩,⟨(R u112 Z2481 112),(R (R (R Z7480 u13 13) u77 77) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z310,Z3824,Z310,Z310⟩,⟨(R u32 Z1218 32),Z4913,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2013,(R Z7029 u118 118),Z2013,Z2013⟩,⟨Z2837,(R Z7621 u116 116),Z2837,Z2837⟩⟩,⟨⟨Z504,Z4078,Z504,Z504⟩,⟨(R u75 Z1389 75),Z6349,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2178,Z7154,Z2178,Z2178⟩,⟨Z3078,(R Z7771 u118 118),Z3078,Z3078⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4334,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u32 Z1532 32),(R (R Z6792 u13 13) u77 77),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2338,Z7288,Z2338,Z2338⟩,(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨⟨Z186,Z3618,Z186,Z186⟩,⟨Z1121,Z4670,Z1121,Z1121⟩,⟨(R u98 Z1857 98),(R (R Z6932 u13 13) u77 77),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2613 113),Z7501,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z348,Z3861,Z348,Z348⟩,⟨(R Z1275 u17 17),Z4935,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z2029,(R (R Z7071 u13 13) u77 77),Z2029,Z2029⟩,⟨(R u113 Z2927 113),(R Z7654 u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u75 Z561 75),Z4142,(R u75 Z561 75),(R u75 Z561 75)⟩,⟨(R u32 Z1414 32),(R Z6633 u118 118),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u75 Z2224 75),(R (R Z7189 u13 13) u77 77),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3134,(R Z7808 u118 118),Z3134,Z3134⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4402,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u32 Z1575 32),(R Z6812 u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),(R (R Z7420 u13 13) u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3452,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z996,Z4482,Z996,Z996⟩,⟨(R u32 Z1630 32),Z6854,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2409 48),(R (R Z7442 u13 13) u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨(R Z244 u77 77),Z3684,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1167,Z4740,Z1167,Z1167⟩,⟨Z1933,(R Z6965 u116 116),Z1933,Z1933⟩,⟨(R u50 Z2746 50),(R Z7553 u116 116),(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨Z398,Z3885,Z398,Z398⟩,⟨Z1317,Z5582,Z1317,Z1317⟩,⟨(R u112 Z2076 112),Z7100,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2993 u114 114),Z7683,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z714,Z4222,Z714,Z714⟩,⟨Z1463,(R (R Z6733 u13 13) u77 77),Z1463,Z1463⟩,⟨(R u48 Z2260 48),(R Z7221 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3206 u118 118)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3514,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1037 u116 116),Z4546,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z6884,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2459 48),(R (R (R Z7468 u13 13) u77 77) u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z287,Z3756,Z287,Z287⟩,⟨Z1196,Z4779,Z1196,Z1196⟩,⟨Z1990,(R Z7004 u118 118),Z1990,Z1990⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7599 u116 116),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z471,Z4030,Z471,Z471⟩,⟨Z1354,(R (R Z6301 u13 13) u77 77),Z1354,Z1354⟩,⟨Z2159,(R Z7123 u118 118),Z2159,Z2159⟩,⟨Z3035,(R (R Z7718 u116 116) u118 118),Z3035,Z3035⟩⟩,⟨⟨(R Z774 u77 77),Z4286,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1514,Z6762,Z1514,Z1514⟩,⟨Z2303,Z7264,Z2303,Z2303⟩,Z3255⟩⟩,⟨⟨⟨Z158,Z3564,Z158,Z158⟩,⟨Z1090,Z4618,Z1090,Z1090⟩,⟨(R Z1814 u97 97),Z6904,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2514 113),(R (R Z7484 u13 13) u77 77),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z326,Z3828,Z326,Z326⟩,⟨(R u96 Z1232 96),Z4920,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2017,Z7033,Z2017,Z2017⟩,⟨Z2841,(R Z7625 u118 118),Z2841,Z2841⟩⟩,⟨⟨(R Z510 u66 66),Z4094,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1397,Z6393,Z1397,Z1397⟩,⟨(R u98 Z2182 98),(R Z7160 u116 116),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3094,(R Z7783 u116 116),Z3094,Z3094⟩⟩,⟨⟨(R u50 Z898 50),Z4350,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1546 96),Z6797,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2346 u77 77),(R (R Z7403 u13 13) u77 77),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3320⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3645,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1133,Z4686,Z1133,Z1133⟩,⟨Z1873,(R (R Z6937 u13 13) u77 77),Z1873,Z1873⟩,⟨(R u113 Z2617 113),Z7508,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z352,Z3866,Z352,Z352⟩,⟨(R (R Z1280 u17 17) u57 57),Z5058,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u48 Z2038 48),(R (R (R Z7076 u13 13) u77 77) u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2934 113),(R Z7661 u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z565,Z4158,Z565,Z565⟩,⟨(R u32 Z1424 32),(R Z6673 u118 118),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u75 Z2230 75),(R (R Z7195 u13 13) u77 77),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3146,(R Z7819 u116 116),Z3146,Z3146⟩⟩,⟨⟨Z970,Z4418,Z970,Z970⟩,⟨(R u32 Z1579 32),Z6816,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2378 112),(R (R Z7425 u13 13) u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1005,Z4498,Z1005,Z1005⟩,⟨(R u32 Z1639 32),(R Z6863 u116 116),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2429 112),(R (R (R Z7455 u13 13) u77 77) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z263,Z3703,Z263,Z263⟩,⟨Z1181,Z4747,Z1181,Z1181⟩,⟨(R u98 Z1951 98),Z6974,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2750,Z7561,Z2750,Z2750⟩⟩,⟨⟨Z404,Z3982,Z404,Z404⟩,⟨Z1333,(R Z6005 u116 116),Z1333,Z1333⟩,⟨(R (R Z2104 u33 33) u57 57),Z7107,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z2998 u114 114),(R Z7700 u118 118),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z719 u77 77),Z4238,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1481,(R Z6742 u116 116),Z1481,Z1481⟩,⟨(R u112 Z2274 112),(R Z7232 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3522,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1041 u116 116),Z4566,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1770,Z6889,Z1770,Z1770⟩,⟨(R u48 Z2467 48),(R (R Z7472 u13 13) u77 77),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R Z294 u66 66),Z3761,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1201,Z4904,Z1201,Z1201⟩,⟨Z1999,(R Z7011 u118 118),Z1999,Z1999⟩,⟨Z2822,(R Z7607 u118 118),Z2822,Z2822⟩⟩,⟨⟨Z479,Z4046,Z479,Z479⟩,⟨Z1358,(R (R Z6317 u13 13) u77 77),Z1358,Z1358⟩,⟨(R u98 Z2167 98),Z7141,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3047,(R Z7722 u116 116),Z3047,Z3047⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4302,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1518 u77 77),(R (R Z6782 u13 13) u77 77),(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R Z2318 u13 13),(R Z7273 u118 118),(R Z2318 u13 13),(R Z2318 u13 13)⟩,Z3261⟩⟩,⟨⟨⟨Z162,Z3591,Z162,Z162⟩,⟨Z1095,Z4638,Z1095,Z1095⟩,⟨Z1826,Z6909,Z1826,Z1826⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R Z7488 u13 13) u77 77),(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩⟩,⟨⟨Z334,Z3832,Z334,Z334⟩,⟨(R u96 Z1241 96),Z4924,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2021,Z7046,Z2021,Z2021⟩,⟨Z2866,Z7634,Z2866,Z2866⟩⟩,⟨⟨(R u75 Z545 75),Z4110,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1401,Z6569,Z1401,Z1401⟩,⟨Z2200,(R Z7164 u118 118),Z2200,Z2200⟩,⟨(R Z3104 u116 116),(R Z7787 u118 118),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R Z931 u114 114),Z4366,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u96 Z1556 96),(R Z6801 u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2350 48),(R (R Z7408 u13 13) u77 77),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3654,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1144 u118 118),Z4702,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z6942 u13 13) u77 77),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u50 Z2641 50),Z7513,(R u50 Z2641 50),(R u50 Z2641 50)⟩⟩,⟨⟨Z377,Z3873,Z377,Z377⟩,⟨Z1301,Z5067,Z1301,Z1301⟩,⟨(R u48 Z2047 48),(R (R Z7080 u13 13) u77 77),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2942,(R Z7667 u116 116),Z2942,Z2942⟩⟩,⟨⟨(R Z590 u11 11),Z4174,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1431 32),Z6718,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2234 75),(R (R Z7199 u13 13) u77 77),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3154,(R Z7823 u118 118),Z3154,Z3154⟩⟩,⟨⟨Z980,Z4434,Z980,Z980⟩,⟨(R u96 Z1599 96),Z6826,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2388 112),(R (R (R Z7429 u13 13) u77 77) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3465,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1016,Z4514,Z1016,Z1016⟩,⟨(R u96 Z1645 96),(R Z6870 u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2433 112),(R (R Z7459 u13 13) u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z270,Z3710,Z270,Z270⟩,⟨Z1187,Z4769,Z1187,Z1187⟩,⟨Z1959,Z6978,Z1959,Z1959⟩,⟨Z2754,Z7571,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z415 1),Z3998,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1342,Z6113,Z1342,Z1342⟩,⟨Z2110,(R Z7112 u116 116),Z2110,Z2110⟩,⟨Z3009,(R Z7707 u118 118),Z3009,Z3009⟩⟩,⟨⟨Z724,Z4254,Z724,Z724⟩,⟨(R Z1490 u13 13),Z6750,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u112 Z2281 112),Z7240,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3235⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3533,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1065 u17 17) u53 53),Z4582,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z6895 u116 116),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2473 112),(R (R (R Z7476 u13 13) u77 77) u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z299 u66 66),Z3817,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1210 32),Z4908,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2006,(R Z7025 u116 116),Z2006,Z2006⟩,⟨Z2833,Z7614,Z2833,Z2833⟩⟩,⟨⟨Z492,Z4062,Z492,Z492⟩,⟨Z1371,(R (R (R Z6330 u13 13) u77 77) u118 118),Z1371,Z1371⟩,⟨(R u98 Z2171 98),(R Z7147 u118 118),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3051,(R Z7726 u118 118),Z3051,Z3051⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4318,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1522 32),(R (R (R Z6788 u13 13) u77 77) u118 118),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2329,(R Z7281 u116 116),Z2329,Z2329⟩,(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨⟨Z173,Z3614,Z173,Z173⟩,⟨Z1102,Z4654,Z1102,Z1102⟩,⟨(R Z1844 u34 34),Z6913,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7496 u118 118),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨Z341,Z3856,Z341,Z341⟩,⟨(R u96 Z1247 96),Z4930,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2025,Z7052,Z2025,Z2025⟩,⟨(R Z2890 u118 118),Z7639,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u75 Z554 75),Z4126,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u75 Z1405 75),(R Z6609 u118 118),(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R Z2214 u11 11),Z7169,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3115,Z7801,Z3115,Z3115⟩⟩,⟨⟨Z936,Z4382,Z936,Z936⟩,⟨(R u96 Z1560 96),Z6807,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2360 48),(R (R Z7416 u13 13) u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3665,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1148,Z4718,Z1148,Z1148⟩,⟨Z1911,Z6948,Z1911,Z1911⟩,⟨Z2648,(R Z7517 u118 118),Z2648,Z2648⟩⟩,⟨⟨Z382,Z3877,Z382,Z382⟩,⟨Z1306,Z5091,Z1306,Z1306⟩,⟨(R u112 Z2061 112),Z7084,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2962,(R Z7675 u116 116),Z2962,Z2962⟩⟩,⟨⟨(R u75 Z595 75),Z4190,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u96 Z1445 96),Z6723,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2243 48),Z7203,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3158,(R Z7837 u116 116),Z3158,Z3158⟩⟩,⟨⟨Z985,Z4450,Z985,Z985⟩,⟨(R u96 Z1603 96),(R Z6833 u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2401,(R (R Z7433 u13 13) u77 77),Z2401,Z2401⟩,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3437,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z991,Z4470,Z991,Z991⟩,⟨(R u96 Z1608 96),Z6849,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2406 48),(R (R (R Z7439 u13 13) u77 77) u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R u65 Z232 65),Z3677,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1160,Z4734,Z1160,Z1160⟩,⟨(R Z1923 u97 97),Z6956,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2725 113),Z7544,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z391,Z3882,Z391,Z391⟩,⟨Z1314,Z5226,Z1314,Z1314⟩,⟨(R u112 Z2071 112),Z7091,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2985,(R Z7680 u118 118),Z2985,Z2985⟩⟩,⟨⟨(R Z694 u13 13),Z4210,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1456 96),Z6728,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2254 48),(R Z7210 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3184,(R Z7844 u118 118),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3505,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1027,Z4534,Z1027,Z1027⟩,⟨(R u96 Z1658 96),(R Z6876 u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2456 48),(R (R Z7465 u13 13) u77 77),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z281,Z3724,Z281,Z281⟩,⟨Z1193,Z4776,Z1193,Z1193⟩,⟨Z1978,Z6988,Z1978,Z1978⟩,⟨Z2797,Z7584,Z2797,Z2797⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4018,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨Z1351,(R (R Z6175 u13 13) u77 77),Z1351,Z1351⟩,⟨(R Z2135 u97 97),Z7119,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3030,(R Z7713 u118 118),Z3030,Z3030⟩⟩,⟨⟨(R u75 Z768 75),Z4274,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1507,(R Z6759 u118 118),Z1507,Z1507⟩,⟨Z2295,Z7258,Z2295,Z2295⟩,Z3251⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3559,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1072,Z4606,Z1072,Z1072⟩,⟨Z1800,Z6900,Z1800,Z1800⟩,⟨(R u112 Z2487 112),(R (R (R Z7481 u13 13) u77 77) u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z320,Z3825,Z320,Z320⟩,⟨(R u32 Z1219 32),Z4915,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2014,(R Z7030 u118 118),Z2014,Z2014⟩,⟨Z2838,(R Z7622 u116 116),Z2838,Z2838⟩⟩,⟨⟨(R Z506 u66 66),Z4082,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u75 Z1394 75),Z6373,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u98 Z2179 98),Z7156,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3081,(R Z7776 u116 116),Z3081,Z3081⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4338,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u32 Z1533 32),Z6793,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2343 u77 77),Z7289,(R Z2343 u77 77),(R Z2343 u77 77)⟩,(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨⟨Z187,Z3619,Z187,Z187⟩,⟨Z1122,Z4674,Z1122,Z1122⟩,⟨(R u98 Z1859 98),(R (R Z6933 u13 13) u77 77),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2614 113),Z7503,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z349,Z3862,Z349,Z349⟩,⟨(R (R Z1276 u17 17) u57 57),Z4936,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2030,(R (R Z7073 u13 13) u77 77),Z2030,Z2030⟩,⟨(R u113 Z2928 113),(R Z7655 u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u75 Z562 75),Z4146,(R u75 Z562 75),(R u75 Z562 75)⟩,⟨(R u32 Z1418 32),Z6641,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u75 Z2225 75),(R (R Z7190 u13 13) u77 77),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3135,(R Z7809 u118 118),Z3135,Z3135⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4406,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u32 Z1576 32),(R Z6813 u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2375 112),(R (R Z7421 u13 13) u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3455,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z997,Z4486,Z997,Z997⟩,⟨(R u32 Z1634 32),Z6856,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2410 48),(R (R Z7443 u13 13) u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z247,Z3688,Z247,Z247⟩,⟨Z1173,Z4742,Z1173,Z1173⟩,⟨Z1934,(R Z6966 u118 118),Z1934,Z1934⟩,⟨(R u50 Z2747 50),(R Z7554 u116 116),(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨Z400,Z3886,Z400,Z400⟩,⟨Z1327,Z5955,Z1327,Z1327⟩,⟨Z2079,(R Z7101 u116 116),Z2079,Z2079⟩,⟨(R Z2994 u114 114),Z7685,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z715,Z4226,Z715,Z715⟩,⟨Z1466,Z6734,Z1466,Z1466⟩,⟨(R u48 Z2261 48),(R Z7222 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3207⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3515,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1038 u116 116),Z4550,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R Z6886 u13 13) u77 77),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2460 48),(R (R (R Z7469 u13 13) u77 77) u118 118),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z288,Z3758,Z288,Z288⟩,⟨Z1197,Z4780,Z1197,Z1197⟩,⟨Z1992,Z7005,Z1992,Z1992⟩,⟨Z2816,(R Z7600 u118 118),Z2816,Z2816⟩⟩,⟨⟨Z472,Z4034,Z472,Z472⟩,⟨Z1355,(R (R Z6307 u13 13) u77 77),Z1355,Z1355⟩,⟨(R Z2162 u34 34),Z7124,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3043,(R Z7719 u116 116),Z3043,Z3043⟩⟩,⟨⟨Z777,Z4290,Z777,Z777⟩,⟨(R Z1515 u77 77),Z6763,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2306,Z7265,Z2306,Z2306⟩,Z3256⟩⟩,⟨⟨⟨Z159,Z3566,Z159,Z159⟩,⟨Z1091,Z4626,Z1091,Z1091⟩,⟨(R Z1815 u97 97),Z6905,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2515 113),(R (R Z7485 u13 13) u77 77),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z328,Z3829,Z328,Z328⟩,⟨(R u96 Z1235 96),Z4921,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2018,Z7035,Z2018,Z2018⟩,⟨Z2862,(R Z7626 u118 118),Z2862,Z2862⟩⟩,⟨⟨(R Z511 u66 66),Z4098,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u75 Z1398 75),(R Z6425 u116 116),(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2185,(R Z7161 u116 116),Z2185,Z2185⟩,⟨(R Z3099 u116 116),(R Z7784 u116 116),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u50 Z901 50),Z4354,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u96 Z1547 96),Z6798,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2347 u77 77),(R (R Z7404 u13 13) u77 77),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3321⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3647,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1138,Z4690,Z1138,Z1138⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z6939 u13 13) u77 77),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R Z2626 u116 116),Z7509,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z353,Z3868,Z353,Z353⟩,⟨Z1281,Z5059,Z1281,Z1281⟩,⟨(R u48 Z2039 48),(R (R (R Z7077 u13 13) u77 77) u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2936 113),(R Z7662 u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z580,Z4162,Z580,Z580⟩,⟨(R u32 Z1425 32),(R Z6685 u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u75 Z2231 75),(R (R (R Z7196 u13 13) u77 77) u116 116),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3147,(R Z7820 u116 116),Z3147,Z3147⟩⟩,⟨⟨Z971,Z4422,Z971,Z971⟩,⟨(R u32 Z1580 32),(R Z6823 u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2385 112),(R (R Z7426 u13 13) u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3462,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1011,Z4502,Z1011,Z1011⟩,⟨(R u32 Z1642 32),(R Z6864 u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2430 112),(R (R (R Z7456 u13 13) u77 77) u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z265,Z3704,Z265,Z265⟩,⟨Z1184,Z4749,Z1184,Z1184⟩,⟨Z1954,Z6975,Z1954,Z1954⟩,⟨(R u50 Z2751 50),Z7562,(R u50 Z2751 50),(R u50 Z2751 50)⟩⟩,⟨⟨Z405,Z3986,Z405,Z405⟩,⟨Z1335,Z6029,Z1335,Z1335⟩,⟨(R (R Z2107 u33 33) u57 57),Z7109,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z2999,Z7701,Z2999,Z2999⟩⟩,⟨⟨(R Z720 u77 77),Z4242,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1484,(R Z6743 u118 118),Z1484,Z1484⟩,⟨(R u112 Z2275 112),(R Z7233 u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3222⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3524,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1042,Z4570,Z1042,Z1042⟩,⟨Z1783,Z6890,Z1783,Z1783⟩,⟨(R u48 Z2469 48),(R (R Z7473 u13 13) u77 77),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R Z295 u66 66),Z3762,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1203 32),Z4905,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2001,(R Z7016 u116 116),Z2001,Z2001⟩,⟨Z2823,Z7608,Z2823,Z2823⟩⟩,⟨⟨Z486,Z4050,Z486,Z486⟩,⟨Z1359,(R (R (R Z6325 u13 13) u77 77) u116 116),Z1359,Z1359⟩,⟨Z2168,Z7142,Z2168,Z2168⟩,⟨Z3048,(R Z7723 u118 118),Z3048,Z3048⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4306,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1519,(R (R Z6784 u13 13) u77 77),Z1519,Z1519⟩,⟨(R Z2319 u13 13),Z7275,(R Z2319 u13 13),(R Z2319 u13 13)⟩,Z3262⟩⟩,⟨⟨⟨Z164,Z3595,Z164,Z164⟩,⟨Z1096,Z4642,Z1096,Z1096⟩,⟨Z1827,Z6910,Z1827,Z1827⟩,⟨(R u50 (R u49 Z2523 49) 50),Z7489,(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩⟩,⟨⟨Z335,Z3852,Z335,Z335⟩,⟨(R u96 Z1242 96),Z4926,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2022,(R Z7047 u116 116),Z2022,Z2022⟩,⟨Z2876,Z7635,Z2876,Z2876⟩⟩,⟨⟨(R u75 Z548 75),Z4114,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u75 Z1402 75),(R Z6581 u118 118),(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2203,(R Z7165 u118 118),Z2203,Z2203⟩,⟨Z3105,Z7792,Z3105,Z3105⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4370,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u96 Z1557 96),Z6802,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2351 48),(R (R Z7410 u13 13) u77 77),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3658,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1145 u118 118),Z4706,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1899,(R (R Z6943 u13 13) u77 77),Z1899,Z1899⟩,⟨Z2645,Z7514,Z2645,Z2645⟩⟩,⟨⟨Z378,Z3874,Z378,Z378⟩,⟨Z1302,Z5069,Z1302,Z1302⟩,⟨(R u48 Z2048 48),(R (R Z7081 u13 13) u77 77),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2946,(R Z7668 u118 118),Z2946,Z2946⟩⟩,⟨⟨Z591,Z4178,Z591,Z591⟩,⟨(R u32 Z1432 32),Z6719,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2235 75),(R (R Z7200 u13 13) u77 77),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3155,(R Z7825 u118 118),Z3155,Z3155⟩⟩,⟨⟨Z982,Z4438,Z982,Z982⟩,⟨(R u96 Z1600 96),Z6827,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2389 112),(R (R Z7430 u13 13) u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3467,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1017,Z4518,Z1017,Z1017⟩,⟨(R u96 Z1648 96),(R Z6871 u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2434 112),(R (R Z7460 u13 13) u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z272,Z3716,Z272,Z272⟩,⟨Z1188,Z4770,Z1188,Z1188⟩,⟨(R u98 Z1963 98),Z6979,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R Z2758 u53 53),(R Z7572 u116 116),(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨(R u1 Z426 1),Z4002,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1347,(R Z6145 u116 116),Z1347,Z1347⟩,⟨(R Z2130 u97 97),(R Z7113 u118 118),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3018,Z7708,Z3018,Z3018⟩⟩,⟨⟨(R (R Z745 u11 11) u13 13),Z4258,(R (R Z745 u11 11) u13 13),(R (R Z745 u11 11) u13 13)⟩,⟨Z1497,Z6751,Z1497,Z1497⟩,⟨(R u112 Z2285 112),Z7241,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3236⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3540,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R (R Z1067 u17 17) u53 53),Z4586,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z6896 u118 118),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2474 112),(R (R (R Z7477 u13 13) u77 77) u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z300,Z3820,Z300,Z300⟩,⟨(R u32 Z1212 32),Z4910,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2007,(R Z7026 u116 116),Z2007,Z2007⟩,⟨Z2834,(R (R Z7618 u116 116) u118 118),Z2834,Z2834⟩⟩,⟨⟨Z497,Z4066,Z497,Z497⟩,⟨Z1373,(R (R (R Z6332 u13 13) u77 77) u118 118),Z1373,Z1373⟩,⟨Z2172,Z7148,Z2172,Z2172⟩,⟨Z3052,Z7727,Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4322,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1523 32),(R (R Z6789 u13 13) u77 77),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2332,(R Z7284 u118 118),Z2332,Z2332⟩,(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨⟨Z176,Z3615,Z176,Z176⟩,⟨Z1105,Z4658,Z1105,Z1105⟩,⟨(R u98 Z1845 98),Z6914,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z7497,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨Z342,Z3858,Z342,Z342⟩,⟨Z1250,Z4932,Z1250,Z1250⟩,⟨Z2026,(R (R Z7068 u13 13) u77 77),Z2026,Z2026⟩,⟨(R (R Z2892 u116 116) u118 118),Z7640,(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨(R u75 Z557 75),Z4130,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u75 Z1406 75),Z6613,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2217,Z7170,Z2217,Z2217⟩,⟨Z3121,(R (R Z7803 u116 116) u118 118),Z3121,Z3121⟩⟩,⟨⟨Z941,Z4386,Z941,Z941⟩,⟨(R u96 Z1561 96),Z6809,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2361 48),(R (R (R Z7417 u13 13) u77 77) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3666,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1149,Z4722,Z1149,Z1149⟩,⟨(R Z1918 u97 97),Z6950,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2718 113),Z7520,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z383,Z3878,Z383,Z383⟩,⟨Z1307,Z5100,Z1307,Z1307⟩,⟨(R u112 Z2064 112),Z7086,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u50 Z2963 50),(R Z7676 u116 116),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨(R u75 Z600 75),Z4194,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1446 96),Z6724,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2247 48),Z7206,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3163,(R Z7838 u116 116),Z3163,Z3163⟩⟩,⟨⟨Z986,Z4454,Z986,Z986⟩,⟨(R u96 Z1604 96),(R Z6834 u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2402 48),(R (R Z7435 u13 13) u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3439,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z992,Z4474,Z992,Z992⟩,⟨Z1624,(R Z6850 u116 116),Z1624,Z1624⟩,⟨(R u48 Z2407 48),(R (R Z7440 u13 13) u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R u65 Z233 65),Z3680,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1161,Z4736,Z1161,Z1161⟩,⟨Z1924,Z6958,Z1924,Z1924⟩,⟨(R u113 Z2726 113),Z7549,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z392,Z3883,Z392,Z392⟩,⟨Z1315,Z5233,Z1315,Z1315⟩,⟨(R u112 Z2073 112),Z7096,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2988,(R Z7681 u118 118),Z2988,Z2988⟩⟩,⟨⟨(R Z695 u13 13),Z4214,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1457 96),Z6729,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2255 48),Z7212,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3190,(R Z7847 u118 118),Z3190,Z3190⟩⟩⟩,⟨⟨⟨Z88,Z3506,Z88,Z88⟩,⟨Z1029,Z4538,Z1029,Z1029⟩,⟨(R u98 Z1749 98),Z6878,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2457 48),(R (R Z7466 u13 13) u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z282,Z3735,Z282,Z282⟩,⟨Z1194,Z4777,Z1194,Z1194⟩,⟨Z1988,Z6989,Z1988,Z1988⟩,⟨Z2807,Z7585,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z452 65),Z4022,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1352,(R (R Z6293 u13 13) u77 77),Z1352,Z1352⟩,⟨Z2136,Z7120,Z2136,Z2136⟩,⟨Z3031,Z7714,Z3031,Z3031⟩⟩,⟨⟨(R u75 Z769 75),Z4278,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨Z1510,Z6760,Z1510,Z1510⟩,⟨Z2300,Z7262,Z2300,Z2300⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3560,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1084,Z4610,Z1084,Z1084⟩,⟨(R Z1812 u97 97),(R (R Z6902 u13 13) u77 77),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2511 113),(R (R (R Z7482 u13 13) u77 77) u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z322,Z3826,Z322,Z322⟩,⟨(R u32 Z1221 32),Z4916,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2015,Z7031,Z2015,Z2015⟩,⟨Z2839,(R Z7623 u118 118),Z2839,Z2839⟩⟩,⟨⟨(R Z507 u66 66),Z4086,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1395,(R Z6381 u118 118),Z1395,Z1395⟩,⟨(R u98 Z2180 98),(R (R Z7158 u116 116) u118 118),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3082,(R Z7777 u118 118),Z3082,Z3082⟩⟩,⟨⟨Z883,Z4342,Z883,Z883⟩,⟨(R u32 Z1534 32),Z6794,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2344 u77 77),(R (R Z7399 u13 13) u77 77),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3317⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3620,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1126,Z4678,Z1126,Z1126⟩,⟨(R Z1869 u116 116),(R (R Z6934 u13 13) u77 77),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2615 113),Z7505,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z350,Z3863,Z350,Z350⟩,⟨(R (R Z1278 u17 17) u57 57),Z4945,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u48 Z2032 48),(R (R Z7074 u13 13) u77 77),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2930 113),Z7656,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u75 Z563 75),Z4150,(R u75 Z563 75),(R u75 Z563 75)⟩,⟨(R u32 Z1419 32),Z6649,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2226,(R (R Z7191 u13 13) u77 77),Z2226,Z2226⟩,⟨Z3141,(R Z7810 u118 118),Z3141,Z3141⟩⟩,⟨⟨Z967,Z4410,Z967,Z967⟩,⟨(R u32 Z1577 32),Z6814,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2376 112),(R (R Z7422 u13 13) u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3456,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z999,Z4490,Z999,Z999⟩,⟨(R u32 Z1637 32),(R Z6857 u116 116),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2411 48),(R (R Z7453 u13 13) u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z261,Z3699,Z261,Z261⟩,⟨Z1177,Z4743,Z1177,Z1177⟩,⟨(R Z1945 u34 34),Z6967,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2748,(R Z7555 u116 116),Z2748,Z2748⟩⟩,⟨⟨Z401,Z3974,Z401,Z401⟩,⟨Z1329,Z5973,Z1329,Z1329⟩,⟨Z2083,(R Z7102 u118 118),Z2083,Z2083⟩,⟨(R Z2996 u114 114),Z7697,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z716,Z4230,Z716,Z716⟩,⟨Z1471,Z6735,Z1471,Z1471⟩,⟨(R u112 Z2269 112),Z7224,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R Z3208 u118 118)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3519,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1039 u116 116),Z4554,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6887,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2461 48),(R (R Z7470 u13 13) u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z289,Z3759,Z289,Z289⟩,⟨Z1198,Z4782,Z1198,Z1198⟩,⟨Z1993,Z7008,Z1993,Z1993⟩,⟨Z2819,Z7601,Z2819,Z2819⟩⟩,⟨⟨Z475,Z4038,Z475,Z475⟩,⟨Z1356,(R (R Z6313 u13 13) u77 77),Z1356,Z1356⟩,⟨(R u98 Z2164 98),(R Z7139 u116 116),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3044,(R Z7720 u116 116),Z3044,Z3044⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4294,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1516 u77 77),(R (R Z6780 u13 13) u77 77),(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨Z2307,Z7268,Z2307,Z2307⟩,Z3258⟩⟩,⟨⟨⟨Z160,Z3572,Z160,Z160⟩,⟨Z1093,Z4630,Z1093,Z1093⟩,⟨(R Z1817 u97 97),Z6906,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2517 113),(R (R Z7486 u13 13) u77 77),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z329,Z3830,Z329,Z329⟩,⟨(R u96 Z1236 96),Z4922,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2019,(R (R Z7038 u13 13) u77 77),Z2019,Z2019⟩,⟨Z2864,Z7627,Z2864,Z2864⟩⟩,⟨⟨(R u75 Z541 75),Z4102,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨Z1399,Z6525,Z1399,Z1399⟩,⟨Z2189,(R Z7162 u116 116),Z2189,Z2189⟩,⟨Z3101,(R Z7785 u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u50 Z902 50),Z4358,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u96 Z1548 96),Z6799,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2348,(R (R (R Z7405 u13 13) u77 77) u116 116),Z2348,Z2348⟩,Z3323⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3649,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1142,Z4694,Z1142,Z1142⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R (R Z6940 u13 13) u77 77) u116 116),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u50 Z2639 50),Z7510,(R u50 Z2639 50),(R u50 Z2639 50)⟩⟩,⟨⟨Z354,Z3869,Z354,Z354⟩,⟨Z1290,Z5063,Z1290,Z1290⟩,⟨(R u48 Z2044 48),(R (R Z7078 u13 13) u77 77),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2937 113),Z7663,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z586 u11 11),Z4166,(R Z586 u11 11),(R Z586 u11 11)⟩,⟨(R u32 Z1426 32),Z6697,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2232,(R (R (R Z7197 u13 13) u77 77) u118 118),Z2232,Z2232⟩,⟨Z3152,(R Z7821 u116 116),Z3152,Z3152⟩⟩,⟨⟨Z972,Z4426,Z972,Z972⟩,⟨(R u32 Z1581 32),(R Z6824 u118 118),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2386 112),(R (R Z7427 u13 13) u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3463,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1014,Z4506,Z1014,Z1014⟩,⟨(R u96 Z1643 96),Z6865,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2431 112),(R (R Z7457 u13 13) u77 77),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z267,Z3706,Z267,Z267⟩,⟨Z1185,Z4751,Z1185,Z1185⟩,⟨(R u98 Z1955 98),(R Z6976 u116 116),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u50 Z2752 50),Z7565,(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨Z406,Z3990,Z406,Z406⟩,⟨Z1338,Z6035,Z1338,Z1338⟩,⟨(R (R Z2108 u33 33) u57 57),Z7110,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z3005,Z7705,Z3005,Z3005⟩⟩,⟨⟨(R Z721 u77 77),Z4246,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1488,Z6745,Z1488,Z1488⟩,⟨(R u112 Z2279 112),Z7235,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3232⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3525,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1044,Z4574,Z1044,Z1044⟩,⟨(R (R Z1786 u33 33) u51 51),Z6892,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2471 48),(R (R (R (R Z7474 u13 13) u77 77) u116 116) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z296 u66 66),Z3763,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1206 32),Z4906,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2002,(R Z7017 u118 118),Z2002,Z2002⟩,⟨Z2827,(R Z7612 u116 116),Z2827,Z2827⟩⟩,⟨⟨Z489,Z4054,Z489,Z489⟩,⟨Z1360,(R (R (R Z6326 u13 13) u77 77) u116 116),Z1360,Z1360⟩,⟨Z2169,Z7143,Z2169,Z2169⟩,⟨Z3049,(R Z7724 u118 118),Z3049,Z3049⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4310,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1520 32),(R (R Z6786 u13 13) u77 77),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2326,(R Z7279 u116 116),Z2326,Z2326⟩,(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨⟨Z165,Z3596,Z165,Z165⟩,⟨Z1100,Z4646,Z1100,Z1100⟩,⟨Z1828,(R Z6911 u116 116),Z1828,Z1828⟩,⟨(R u50 (R u49 Z2524 49) 50),Z7490,(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩⟩,⟨⟨Z336,Z3854,Z336,Z336⟩,⟨(R u96 Z1244 96),Z4928,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2023,(R Z7048 u118 118),Z2023,Z2023⟩,⟨(R (R Z2887 u116 116) u118 118),(R Z7637 u116 116),(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩⟩,⟨⟨(R u75 Z550 75),Z4118,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u75 Z1403 75),Z6585,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R Z2211 u11 11),Z7167,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3108,Z7796,Z3108,Z3108⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4374,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u96 Z1558 96),Z6803,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2352 48),(R (R Z7412 u13 13) u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3660,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1146 u118 118),Z4710,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1901,(R (R Z6944 u13 13) u77 77),Z1901,Z1901⟩,⟨Z2646,Z7515,Z2646,Z2646⟩⟩,⟨⟨Z379,Z3875,Z379,Z379⟩,⟨Z1304,Z5070,Z1304,Z1304⟩,⟨(R u48 Z2050 48),Z7082,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2958,(R (R Z7673 u116 116) u118 118),Z2958,Z2958⟩⟩,⟨⟨(R u75 Z593 75),Z4182,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u96 Z1440 96),Z6720,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2236,(R (R Z7201 u13 13) u77 77),Z2236,Z2236⟩,⟨Z3156,Z7828,Z3156,Z3156⟩⟩,⟨⟨Z983,Z4442,Z983,Z983⟩,⟨(R u96 Z1601 96),Z6830,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2390 112),(R (R Z7431 u13 13) u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3500,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1018,Z4522,Z1018,Z1018⟩,⟨(R u96 Z1649 96),(R Z6872 u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2435 112),(R (R (R Z7462 u13 13) u77 77) u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z275,Z3718,Z275,Z275⟩,⟨Z1190,Z4771,Z1190,Z1190⟩,⟨(R u98 Z1968 98),Z6981,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2787,Z7579,Z2787,Z2787⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4006,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨Z1348,(R Z6149 u118 118),Z1348,Z1348⟩,⟨(R Z2131 u97 97),Z7114,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7709,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z4262,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨Z1501,Z6753,Z1501,Z1501⟩,⟨(R u112 Z2286 112),(R Z7242 u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3248⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3543,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1068 u17 17) u53 53),Z4590,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1796,Z6897,Z1796,Z1796⟩,⟨(R u112 Z2477 112),(R (R (R Z7478 u13 13) u77 77) u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z308,Z3821,Z308,Z308⟩,⟨(R u32 Z1215 32),Z4911,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2009,(R Z7027 u118 118),Z2009,Z2009⟩,⟨Z2835,(R Z7619 u116 116),Z2835,Z2835⟩⟩,⟨⟨Z498,Z4070,Z498,Z498⟩,⟨Z1375,(R (R Z6345 u13 13) u77 77),Z1375,Z1375⟩,⟨(R u98 Z2176 98),(R Z7152 u116 116),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3075,Z7728,Z3075,Z3075⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4326,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1530 32),(R (R Z6790 u13 13) u77 77),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2333,(R Z7286 u118 118),Z2333,Z2333⟩,(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨⟨Z184,Z3616,Z184,Z184⟩,⟨Z1114,Z4662,Z1114,Z1114⟩,⟨(R u98 Z1846 98),Z6915,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7498,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z346,Z3859,Z346,Z346⟩,⟨Z1254,Z4933,Z1254,Z1254⟩,⟨Z2027,(R (R Z7069 u13 13) u77 77),Z2027,Z2027⟩,⟨(R u113 Z2921 113),Z7641,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u75 Z559 75),Z4134,(R u75 Z559 75),(R u75 Z559 75)⟩,⟨Z1408,Z6617,Z1408,Z1408⟩,⟨(R u75 Z2219 75),Z7172,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7804 u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4390,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1572,Z6810,Z1572,Z1572⟩,⟨(R u48 Z2362 48),(R (R (R Z7418 u13 13) u77 77) u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3668,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1151,Z4726,Z1151,Z1151⟩,⟨(R Z1919 u97 97),Z6951,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u113 Z2719 113),(R Z7534 u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z385,Z3879,Z385,Z385⟩,⟨Z1309,Z5146,Z1309,Z1309⟩,⟨(R u112 Z2065 112),Z7087,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u50 Z2964 50),(R Z7677 u116 116),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R u75 Z601 75),Z4198,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1450 96),(R Z6725 u116 116),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2248 48),Z7207,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3180,(R Z7839 u116 116),Z3180,Z3180⟩⟩,⟨⟨Z988,Z4458,Z988,Z988⟩,⟨(R u96 Z1605 96),Z6835,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2403 48),(R (R Z7436 u13 13) u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3451,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z993,Z4478,Z993,Z993⟩,⟨(R u32 Z1629 32),(R Z6851 u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2408 48),(R (R Z7441 u13 13) u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R u65 Z239 65),Z3683,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1164,Z4737,Z1164,Z1164⟩,⟨Z1928,Z6960,Z1928,Z1928⟩,⟨(R Z2731 u118 118),(R (R Z7552 u116 116) u118 118),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z395,Z3884,Z395,Z395⟩,⟨Z1316,Z5504,Z1316,Z1316⟩,⟨(R u112 Z2074 112),Z7099,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2991,Z7682,Z2991,Z2991⟩⟩,⟨⟨Z697,Z4218,Z697,Z697⟩,⟨(R u96 Z1458 96),Z6730,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2259 48),Z7216,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3191⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3510,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1036,Z4542,Z1036,Z1036⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6879,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u48 Z2458 48),(R (R Z7467 u13 13) u77 77),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z283,Z3741,Z283,Z283⟩,⟨Z1195,Z4778,Z1195,Z1195⟩,⟨Z1989,(R Z7003 u116 116),Z1989,Z1989⟩,⟨(R (R Z2810 u51 51) u53 53),Z7586,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z459,Z4026,Z459,Z459⟩,⟨Z1353,(R (R Z6295 u13 13) u77 77),Z1353,Z1353⟩,⟨Z2146,(R Z7122 u116 116),Z2146,Z2146⟩,⟨Z3032,Z7715,Z3032,Z3032⟩⟩,⟨⟨Z770,Z4282,Z770,Z770⟩,⟨(R Z1513 u77 77),Z6761,(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨Z2301,Z7263,Z2301,Z2301⟩,Z3254⟩⟩,⟨⟨⟨Z141,Z3561,Z141,Z141⟩,⟨Z1089,Z4614,Z1089,Z1089⟩,⟨(R Z1813 u97 97),Z6903,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2512 113),(R (R Z7483 u13 13) u77 77),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z323,Z3827,Z323,Z323⟩,⟨(R u96 Z1229 96),Z4917,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2016,Z7032,Z2016,Z2016⟩,⟨Z2840,(R Z7624 u118 118),Z2840,Z2840⟩⟩,⟨⟨(R Z509 u66 66),Z4090,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u75 Z1396 75),Z6385,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2181,(R Z7159 u116 116),Z2181,Z2181⟩,⟨Z3088,Z7780,Z3088,Z3088⟩⟩,⟨⟨Z894,Z4346,Z894,Z894⟩,⟨(R u32 Z1535 32),Z6795,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2345 u77 77),(R (R Z7400 u13 13) u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3319⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3644,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1127,Z4682,Z1127,Z1127⟩,⟨Z1871,(R (R Z6935 u13 13) u77 77),Z1871,Z1871⟩,⟨(R u113 Z2616 113),(R Z7506 u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z351,Z3864,Z351,Z351⟩,⟨(R (R Z1279 u17 17) u57 57),Z5057,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u48 Z2035 48),(R (R Z7075 u13 13) u77 77),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2933 113),Z7657,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u75 Z564 75),Z4154,(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R u32 Z1420 32),(R Z6665 u116 116),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u75 Z2228 75),(R (R Z7193 u13 13) u77 77),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3143,Z7813,Z3143,Z3143⟩⟩,⟨⟨Z969,Z4414,Z969,Z969⟩,⟨(R u32 Z1578 32),Z6815,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2377 112),(R (R Z7423 u13 13) u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1001,Z4494,Z1001,Z1001⟩,⟨(R u32 Z1638 32),(R Z6858 u118 118),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2428 112),(R (R Z7454 u13 13) u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z262,Z3701,Z262,Z262⟩,⟨Z1180,Z4746,Z1180,Z1180⟩,⟨(R Z1950 u34 34),Z6973,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2749,(R Z7558 u118 118),Z2749,Z2749⟩⟩,⟨⟨Z403,Z3978,Z403,Z403⟩,⟨Z1330,Z5977,Z1330,Z1330⟩,⟨Z2084,Z7104,Z2084,Z2084⟩,⟨(R Z2997 u114 114),(R Z7699 u116 116),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z718 u77 77),Z4234,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1477,Z6739,Z1477,Z1477⟩,⟨(R u112 Z2273 112),Z7227,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R Z3210 u118 118)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3521,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1040 u116 116),Z4558,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1765,Z6888,Z1765,Z1765⟩,⟨(R u48 Z2464 48),(R (R Z7471 u13 13) u77 77),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z293,Z3760,Z293,Z293⟩,⟨Z1200,Z4820,Z1200,Z1200⟩,⟨Z1996,(R Z7010 u116 116),Z1996,Z1996⟩,⟨Z2821,(R Z7606 u116 116),Z2821,Z2821⟩⟩,⟨⟨Z478,Z4042,Z478,Z478⟩,⟨Z1357,(R (R Z6315 u13 13) u77 77),Z1357,Z1357⟩,⟨Z2165,(R Z7140 u118 118),Z2165,Z2165⟩,⟨Z3046,(R Z7721 u116 116),Z3046,Z3046⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4298,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1517 u77 77),(R (R Z6781 u13 13) u77 77),(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨Z2312,(R Z7272 u116 116),Z2312,Z2312⟩,Z3260⟩⟩,⟨⟨⟨Z161,Z3589,Z161,Z161⟩,⟨Z1094,Z4634,Z1094,Z1094⟩,⟨Z1818,Z6908,Z1818,Z1818⟩,⟨(R u113 Z2519 113),(R (R Z7487 u13 13) u77 77),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z330,Z3831,Z330,Z330⟩,⟨(R u96 Z1238 96),Z4923,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2020,Z7044,Z2020,Z2020⟩,⟨Z2865,Z7628,Z2865,Z2865⟩⟩,⟨⟨(R u75 Z544 75),Z4106,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u75 Z1400 75),Z6529,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2191,(R Z7163 u118 118),Z2191,Z2191⟩,⟨(R Z3103 u116 116),(R Z7786 u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z920,Z4362,Z920,Z920⟩,⟨(R u96 Z1549 96),(R Z6800 u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2349 48),(R (R (R Z7406 u13 13) u77 77) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3325⟩⟩,⟨⟨⟨Z194,Z3651,Z194,Z194⟩,⟨(R Z1143 u118 118),Z4698,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R (R Z6941 u13 13) u77 77) u118 118),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u50 Z2640 50),Z7511,(R u50 Z2640 50),(R u50 Z2640 50)⟩⟩,⟨⟨Z360,Z3870,Z360,Z360⟩,⟨Z1292,Z5065,Z1292,Z1292⟩,⟨(R u48 Z2045 48),(R (R Z7079 u13 13) u77 77),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2939 113),Z7664,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z588 u11 11),Z4170,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1430 32),(R (R Z6716 u13 13) u77 77),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u75 Z2233 75),(R (R Z7198 u13 13) u77 77),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3153,(R Z7822 u116 116),Z3153,Z3153⟩⟩,⟨⟨Z979,Z4430,Z979,Z979⟩,⟨(R u32 Z1582 32),Z6825,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2387 112),(R (R (R Z7428 u13 13) u77 77) u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3464,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1015,Z4510,Z1015,Z1015⟩,⟨(R u96 Z1644 96),(R (R Z6869 u116 116) u118 118),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2432 112),(R (R Z7458 u13 13) u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z268,Z3708,Z268,Z268⟩,⟨Z1186,Z4768,Z1186,Z1186⟩,⟨(R u98 Z1957 98),(R Z6977 u118 118),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u50 Z2753 50),Z7570,(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨(R u1 Z414 1),Z3994,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,(R (R Z6111 u13 13) u77 77),Z1341,Z1341⟩,⟨(R (R Z2109 u33 33) u57 57),Z7111,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z3006,(R Z7706 u116 116),Z3006,Z3006⟩⟩,⟨⟨Z723,Z4250,Z723,Z723⟩,⟨(R Z1489 u13 13),(R (R Z6749 u13 13) u77 77),(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u112 Z2280 112),Z7239,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3531,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1064 u17 17) u53 53),Z4578,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R Z1788 u33 33) u51 51),Z6894,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2472 112),(R (R (R Z7475 u13 13) u77 77) u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z298 u66 66),Z3764,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1209 32),Z4907,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2004,(R (R Z7022 u116 116) u118 118),Z2004,Z2004⟩,⟨Z2831,(R Z7613 u118 118),Z2831,Z2831⟩⟩,⟨⟨Z491,Z4058,Z491,Z491⟩,⟨Z1362,(R (R (R Z6328 u13 13) u77 77) u116 116),Z1362,Z1362⟩,⟨(R u98 Z2170 98),(R Z7146 u116 116),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3050,(R Z7725 u118 118),Z3050,Z3050⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4314,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1521 32),(R (R (R Z6787 u13 13) u77 77) u116 116),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2327,(R Z7280 u116 116),Z2327,Z2327⟩,(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨⟨Z172,Z3613,Z172,Z172⟩,⟨Z1101,Z4650,Z1101,Z1101⟩,⟨Z1843,(R Z6912 u118 118),Z1843,Z1843⟩,⟨(R u50 (R u49 Z2526 49) 50),(R Z7495 u116 116),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩⟩,⟨⟨Z340,Z3855,Z340,Z340⟩,⟨(R u96 Z1245 96),Z4929,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2024,Z7051,Z2024,Z2024⟩,⟨(R (R Z2888 u116 116) u118 118),(R Z7638 u118 118),(R (R Z2888 u116 116) u118 118),(R (R Z2888 u116 116) u118 118)⟩⟩,⟨⟨(R u75 Z551 75),Z4122,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨Z1404,Z6601,Z1404,Z1404⟩,⟨(R Z2212 u11 11),Z7168,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3109,Z7799,Z3109,Z3109⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4378,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u96 Z1559 96),Z6804,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2359 48),(R (R Z7415 u13 13) u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3663,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1147 u118 118),Z4714,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1905,(R (R Z6945 u13 13) u77 77),Z1905,Z1905⟩,⟨Z2647,(R Z7516 u116 116),Z2647,Z2647⟩⟩,⟨⟨Z380,Z3876,Z380,Z380⟩,⟨Z1305,Z5072,Z1305,Z1305⟩,⟨(R u112 Z2058 112),Z7083,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2959,(R Z7674 u116 116),Z2959,Z2959⟩⟩,⟨⟨(R u75 Z594 75),Z4186,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u96 Z1444 96),Z6722,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2242,Z7202,Z2242,Z2242⟩,⟨Z3157,(R (R Z7836 u116 116) u118 118),Z3157,Z3157⟩⟩,⟨⟨Z984,Z4446,Z984,Z984⟩,⟨(R u96 Z1602 96),Z6831,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2399,(R (R Z7432 u13 13) u77 77),Z2399,Z2399⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3501,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1021,Z4526,Z1021,Z1021⟩,⟨(R u96 Z1650 96),(R Z6874 u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2436 112),(R (R (R Z7463 u13 13) u77 77) u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z276,Z3719,Z276,Z276⟩,⟨Z1191,Z4773,Z1191,Z1191⟩,⟨(R Z1974 u118 118),(R Z6986 u116 116),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2795,(R Z7582 u116 116),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z441 65),Z4010,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,Z6153,Z1349,Z1349⟩,⟨(R Z2133 u97 97),Z7115,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7710,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z749 u11 11),Z4266,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1503,Z6757,Z1503,Z1503⟩,⟨(R u112 Z2287 112),(R Z7243 u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3249⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3555,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1070,Z4598,Z1070,Z1070⟩,⟨Z1797,Z6898,Z1797,Z1797⟩,⟨(R u112 Z2478 112),(R (R (R Z7479 u13 13) u77 77) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z309,Z3823,Z309,Z309⟩,⟨(R u32 Z1216 32),Z4912,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2010,(R Z7028 u118 118),Z2010,Z2010⟩,⟨Z2836,(R Z7620 u116 116),Z2836,Z2836⟩⟩,⟨⟨Z501,Z4074,Z501,Z501⟩,⟨(R Z1383 u11 11),(R (R Z6347 u13 13) u77 77),(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u98 Z2177 98),(R Z7153 u118 118),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3077,(R Z7770 u116 116),Z3077,Z3077⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4330,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1531 32),(R (R Z6791 u13 13) u77 77),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2335,Z7287,Z2335,Z2335⟩,(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨⟨Z185,Z3617,Z185,Z185⟩,⟨Z1119,Z4666,Z1119,Z1119⟩,⟨(R u98 Z1848 98),Z6916,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2612 113),Z7499,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z347,Z3860,Z347,Z347⟩,⟨Z1255,Z4934,Z1255,Z1255⟩,⟨Z2028,(R (R Z7070 u13 13) u77 77),Z2028,Z2028⟩,⟨(R u113 Z2924 113),Z7642,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u75 Z560 75),Z4138,(R u75 Z560 75),(R u75 Z560 75)⟩,⟨Z1413,Z6625,Z1413,Z1413⟩,⟨Z2223,(R (R Z7188 u13 13) u77 77),Z2223,Z2223⟩,⟨Z3133,(R Z7805 u116 116),Z3133,Z3133⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4398,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u32 Z1573 32),Z6811,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2363 48),(R (R Z7419 u13 13) u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3670,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1154,Z4730,Z1154,Z1154⟩,⟨(R Z1920 u97 97),(R Z6954 u118 118),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u113 Z2720 113),Z7536,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z386,Z3880,Z386,Z386⟩,⟨Z1312,Z5194,Z1312,Z1312⟩,⟨(R u112 Z2067 112),(R Z7089 u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2965,(R Z7678 u118 118),Z2965,Z2965⟩⟩,⟨⟨Z617,Z4202,Z617,Z617⟩,⟨(R u96 Z1451 96),(R Z6726 u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2249 48),Z7208,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3181,(R Z7841 u116 116),Z3181,Z3181⟩⟩,⟨⟨Z989,Z4462,Z989,Z989⟩,⟨(R u96 Z1606 96),Z6836,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2404 48),(R (R Z7437 u13 13) u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3434⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36297 ok36297)
