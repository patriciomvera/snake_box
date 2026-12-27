import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s23405 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 8043600157037493141532) (lf 2113546) (lf 2113546)) (node (lf 97318524510351) (lf 13288874054) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125297806) (lf 1071947981786038310) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 14020102025499227422780)) (node (node (lf 113261375897743) (lf 9150512894450206359592) (lf 113261375897743) (lf 113261375897743)) (node (lf 65424633258023) (lf 7453376393276635529224) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901717) (lf 7305712387385840779306) (lf 8120901717) (lf 8120901717)) (lf 3490073)) (node (node (lf 32437673631771) (lf 9372081032898448162936) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227823600260169882) (lf 7305658328797149446158) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6376054863) (lf 9224281872839343685702) (lf 6376054863) (lf 6376054863)) (lf 3318163)) (node (node (lf 12148121765) (lf 1125988427461771284) (lf 12148121765) (lf 12148121765)) (node (lf 179226167279687) (lf 1125990076863430678) (lf 179226167279687) (lf 179226167279687)) (lf 69826572574799) (lf 8043492064049366286352))) (node (node (node (lf 11342585993) (lf 9371927859933582409756) (lf 11342585993) (lf 11342585993)) (node (lf 8781505959783715618958) (lf 17249026170) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 129754318798898) (lf 1728595) (lf 1728595)) (lf 9445881521099734106334)) (node (node (lf 29139004497941) (lf 7600959373956556062766) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802505322663) (lf 6272586616372495335436) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909905947) (lf 9224443987032766529578) (lf 52232909905947) (lf 52232909905947)) (lf 3309863)) (node (node (lf 119859250970779) (lf 909815644542287880) (lf 119859250970779) (lf 119859250970779)) (node (lf 12685058205) (lf 130851414065166) (lf 12685058205) (lf 12685058205)) (lf 778329) (lf 3211639)) (node (node (lf 2751782921) (lf 134151224377370) (lf 2751782921) (lf 2751782921)) (node (lf 118761216090248) (lf 130851950936086) (lf 118761216090248) (lf 118761216090248)) (lf 1153054011731837104) (lf 7600959357463881646096))) (node (node (node (lf 5033517067) (lf 7527109338470707314718) (lf 5033517067) (lf 5033517067)) (node (lf 1466419) (lf 5682236760618164142088) (lf 1466419) (lf 1466419)) (node (lf 134705007206611) (lf 1126008769500627014) (lf 134705007206611) (lf 134705007206611)) (lf 3219847)) (node (node (lf 30238650343447) (lf 9372026953419035902006) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622761) (lf 108861046964236) (lf 12416622761) (lf 12416622761)) (node (lf 122610245001371) (lf 1071986465632534578) (lf 122610245001371) (lf 122610245001371)) (lf 3359031)) (node (node (lf 8117414157133615939724) (lf 17248124940) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325111) (lf 11007066132) (lf 12819325111) (lf 12819325111)) (lf 2105561) (lf 3375485)) (node (node (lf 1342104577880973322) (lf 765703206922960934) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 114912724082829) (lf 11007115290) (lf 114912724082829) (lf 114912724082829)) (lf 1684415537923153974) (lf 7600842268271616311320))) (node (node (node (lf 1171471) (lf 8043744273325080887326) (lf 1171471) (lf 1171471)) (node (lf 101716973740181) (lf 91268592222216) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441649815) (lf 9224137740059081523238) (lf 119311441649815) (lf 119311441649815)) (lf 3178765)) (node (node (lf 13745439023113) (lf 8855365006862502707272) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916399648923) (lf 8781325797102559870990) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241820701) (lf 15839412306) (lf 6241820701) (lf 6241820701)) (lf 3260747)) (node (node (lf 8191075032088930599054) (lf 765700456868823054) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1548473) (lf 7453376399873705295892) (lf 1548473) (lf 1548473)) (lf 1941707) (lf 8043465042451602014224)) (node (node (lf 130304812884133) (lf 17248370730) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858300615) (lf 1062947378929483802) (lf 114912858300615) (lf 114912858300615)) (lf 2056315) (lf 8855148809891132719132)))) (node (node (node (node (lf 1220749) (lf 8043618171436002656284) (lf 1220749) (lf 1220749)) (node (lf 105015105904807) (lf 14094180434) (lf 105015105904807) (lf 105015105904807)) (node (lf 7583965263) (lf 11409850410) (lf 7583965263) (lf 7583965263)) (lf 139104664527037)) (node (node (lf 82209907429036952849072136) (lf 9372080988917983051816) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 93696104730989123407757334) (lf 5682236762817187397644) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384981) (lf 111062083518506) (lf 14564384981) (lf 14564384981)) (lf 3293467)) (node (node (lf 50029859659787) (lf 725156514947497992) (lf 50029859659787) (lf 50029859659787)) (node (lf 8389107771) (lf 93468018163726) (lf 8389107771) (lf 8389107771)) (node (lf 6375989279) (lf 9224480053213180903534) (lf 6375989279) (lf 6375989279)) (lf 3473761)) (node (node (lf 1324087980348211239) (lf 10805755926) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 13826064583) (lf 8781397859094644441110) (lf 13826064583) (lf 13826064583)) (lf 1648386740367253550) (lf 6420241635954756255760))) (node (node (node (lf 13490266249) (lf 6862963501421172195358) (lf 13490266249) (lf 13490266249)) (node (lf 3288703017) (lf 1071965573770756166) (lf 3288703017) (lf 3288703017)) (node (lf 120410953392339) (lf 14094205010) (lf 120410953392339) (lf 120410953392339)) (lf 9445881518900173848766)) (node (node (lf 1243039678521868309) (lf 8043708253324154880046) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 9076653869361651925142) (lf 891802895568650252) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 50033349713947) (lf 115460666966066) (lf 50033349713947) (lf 50033349713947)) (lf 3260715)) (node (node (lf 51129237069845) (lf 1157506477490077708) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980091037) (lf 7453376396575170412558) (lf 16980091037) (lf 16980091037)) (lf 729121) (lf 3342711)) (node (node (lf 97318121824393) (lf 91270472278054) (lf 97318121824393) (lf 97318121824393)) (node (lf 1486230763086635018) (lf 7453376400973216923670) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 139104933028053) (lf 9371873810140984098832))) (node (node (node (lf 42333143932939) (lf 8043618172535514284062) (lf 42333143932939) (lf 42333143932939)) (node (lf 168229171806259) (lf 81372987424776) (lf 168229171806259) (lf 168229171806259)) (node (lf 1098999269854716052) (lf 1107996570014367818) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 3318163)) (node (node (lf 1252030385236410391) (lf 9150485882748046737466) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16711622825) (lf 130851279847436) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029675210) (lf 115462009143366) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3440961)) (node (node (lf 34636696870935) (lf 1157540562351046668) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819292319) (lf 93468420816916) (lf 12819292319) (lf 12819292319)) (lf 9445732885817342951584) (lf 3506557)) (node (node (lf 102266259734699) (lf 11141390374) (lf 102266259734699) (lf 102266259734699)) (node (lf 1062963875027697804) (lf 6272640667264605274138) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 140204444672183) (lf 8043618169236979400728))) (node (node (node (lf 43433863667727) (lf 9371927861033094037534) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702859460787) (lf 8781415865796572561416) (lf 134702859460787) (lf 134702859460787)) (node (lf 122609976631447) (lf 115459861659686) (lf 122609976631447) (lf 122609976631447)) (lf 3375377)) (node (node (lf 84628054252200188107210772) (lf 9372062992111659581512) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 105015911276699) (lf 8781343811501069385742) (lf 105015911276699) (lf 105015911276699)) (node (lf 16980353243) (lf 137453047332946) (lf 16980353243) (lf 16980353243)) (lf 3539279)) (node (node (lf 1318945) (lf 891801246435426318) (lf 1318945) (lf 1318945)) (node (lf 1515697) (lf 84672461881366) (lf 1515697) (lf 1515697)) (lf 1958059) (lf 6420169578360718196752)) (node (node (lf 8707709976289488486564) (lf 945849391041364010) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405666967695) (lf 130852219371546) (lf 131405666967695) (lf 131405666967695)) (lf 69827243499579) (lf 6862945485923151052828)))) (node (node (node (node (lf 1122313) (lf 9371783744745506291740) (lf 1122313) (lf 1122313)) (node (lf 131403384971407) (lf 2105580) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027448525) (lf 129753781927978) (lf 14027448525) (lf 14027448525)) (lf 9445872513899808129212)) (node (node (lf 97316511015049) (lf 9371864818334892130348) (lf 97316511015049) (lf 97316511015049)) (node (lf 101717107859607) (lf 7305550241306580729868) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564368585) (lf 16375955498) (lf 14564368585) (lf 14564368585)) (lf 3440925)) (node (node (lf 10404369013426501148682) (lf 90170759118856) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4094009373) (lf 97866064740366) (lf 4094009373) (lf 4094009373)) (lf 17114587355) (lf 3211631)) (node (node (lf 100617059377319) (lf 1125988427595989014) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453641) (lf 1062942980614471702) (lf 44535120453641) (lf 44535120453641)) (lf 140203907735727) (lf 7379481334988652527632))) (node (node (node (lf 1812045835) (lf 7600842271570151194654) (lf 1812045835) (lf 1812045835)) (node (lf 11879702701) (lf 1071967772794011722) (lf 11879702701) (lf 11879702701)) (node (lf 14631469267) (lf 16510124150) (lf 14631469267) (lf 14631469267)) (lf 1056889)) (node (node (lf 14295441557) (lf 9371927869829187059758) (lf 14295441557) (lf 14295441557)) (node (lf 3825639449) (lf 6272640659568023879692) (lf 3825639449) (lf 3825639449)) (node (lf 104576584816600607743361050) (lf 135251876560946) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3506479)) (node (node (lf 85837127663781805736280084) (lf 90170759151628) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228341791) (lf 134156257443854) (lf 4228341791) (lf 4228341791)) (lf 1827025) (lf 3506553)) (node (node (lf 792726454291169416) (lf 2105508) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13893214411) (lf 1062964970847354902) (lf 13893214411) (lf 13893214411)) (lf 138555110105300) (lf 6862891440528599253016))) (node (node (node (lf 42334217805837) (lf 9371783745845017919518) (lf 42334217805837) (lf 42334217805837)) (node (lf 12483723443) (lf 7453160220494521352200) (lf 12483723443) (lf 12483723443)) (node (lf 65426781003847) (lf 1126015366570393682) (lf 65426781003847) (lf 65426781003847)) (lf 3449251)) (node (node (lf 118209782161559) (lf 8043744288718243676218) (lf 118209782161559) (lf 118209782161559)) (node (lf 67624059232283) (lf 7453376395475658784780) (lf 67624059232283) (lf 67624059232283)) (node (lf 9224362949183415074970) (lf 135253218738246) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3547567)) (node (node (lf 52231030431771) (lf 1107974028415385612) (lf 52231030431771) (lf 52231030431771)) (node (lf 516153) (lf 108861583835156) (lf 516153) (lf 516153)) (lf 991305) (lf 3408255)) (node (node (lf 11068316686594672508940) (lf 945847192018108454) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1695823) (lf 9224119719063502241818) (lf 1695823) (lf 1695823)) (lf 139654621749430) (lf 6420178592157042720796))) (node (node (node (lf 9961593105864873598986) (lf 9150368779262130241576) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 134702859460773) (lf 108860778528776) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116066455) (lf 135251071254566) (lf 135804116066455) (lf 135804116066455)) (lf 3522833)) (node (node (lf 101715094462601) (lf 9150666037728258162766) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001260109995) (lf 747687707626749966) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832803997) (lf 16779149434) (lf 14832803997) (lf 14832803997)) (lf 3293523)) (node (node (lf 270353) (lf 1157560353694859278) (lf 270353) (lf 270353)) (node (lf 2105521) (lf 11007082518) (lf 2105521) (lf 2105521)) (lf 1126030764565676202) (lf 7600761199080276983824)) (node (node (lf 26941189349415) (lf 1107978977626996778) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405532717199) (lf 9224263834251578359834) (lf 131405532717199) (lf 131405532717199)) (lf 17114833147) (lf 8043555121041219354652)))) (node (node (node (node (lf 40134926082057) (lf 8043744272225569259548) (lf 40134926082057) (lf 40134926082057)) (node (lf 7010555477762724118670) (lf 2105588) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432137) (lf 11946721330) (lf 14027432137) (lf 14027432137)) (lf 115457138711704186634616894)) (node (node (lf 7674638256168252850316) (lf 9371765740242601426990) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 100617327796375) (lf 82472767504396) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564270233) (lf 9224263843047671382058) (lf 14564270233) (lf 14564270233)) (lf 3522847)) (node (node (lf 102265185861787) (lf 10805641224) (lf 102265185861787) (lf 102265185861787)) (node (lf 12685107373) (lf 108861181181966) (lf 12685107373) (lf 12685107373)) (lf 14967038111) (lf 3309935)) (node (node (lf 12215238823) (lf 10805788698) (lf 12215238823) (lf 12215238823)) (node (lf 118761216090310) (lf 108861718052886) (lf 118761216090310) (lf 118761216090310)) (lf 16040714415) (lf 8855220860888101011472))) (node (node (node (lf 2885804043) (lf 6862999530218191224862) (lf 2885804043) (lf 2885804043)) (node (lf 11879686313) (lf 135255769227382) (lf 11879686313) (lf 11879686313)) (node (lf 51132995624981) (lf 129755660976198) (lf 51132995624981) (lf 51132995624981)) (lf 2105593)) (node (node (lf 117110136348821) (lf 8043618184630142189620) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639157) (lf 7305676342096147333132) (lf 12416639157) (lf 12416639157)) (node (lf 121510733373595) (lf 9224263847445717893170) (lf 121510733373595) (lf 121510733373595)) (lf 3309875)) (node (node (lf 121506572230805) (lf 801729253753634828) (lf 121506572230805) (lf 121506572230805)) (node (lf 8523341879) (lf 7305586274501646270484) (lf 8523341879) (lf 8523341879)) (lf 1810641) (lf 3244411)) (node (node (lf 1400875) (lf 115459728089170) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 9224443976037650251798) (lf 44535388921869) (lf 44535388921869)) (lf 1135043461982617780) (lf 6420178589958019465240))) (node (node (node (lf 11611021453) (lf 8043699237328807100446) (lf 11611021453) (lf 11611021453)) (node (lf 33538661834773) (lf 11006967816) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038939215151126) (lf 1126035157779693686) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3383707)) (node (node (lf 963870386419859607) (lf 9371927876426256826426) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 67623924949035) (lf 81373390077966) (lf 67623924949035) (lf 67623924949035)) (node (lf 8389369947) (lf 130855440597066) (lf 8389369947) (lf 8389369947)) (lf 3293511)) (node (node (lf 105014032031887) (lf 725164211931660302) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564857) (lf 130851816718356) (lf 1564857) (lf 1564857)) (lf 7583899689) (lf 5756068777307456864272)) (node (node (lf 95119232770189) (lf 1125991177113255974) (lf 95119232770189) (lf 95119232770189)) (node (lf 43435743043599) (lf 9076563780872066908186) (lf 43435743043599) (lf 43435743043599)) (lf 13872528070710259286072) (lf 7600770212876601507868))) (node (node (node (lf 95668115996815) (lf 7600959370658021179432) (lf 95668115996815) (lf 95668115996815)) (node (lf 1499191) (lf 130851011411976) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 8781559997477323096102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3277079)) (node (node (lf 7969822190145161576584) (lf 9372026971011221946454) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 9224227824150620029098) (lf 1071946880798015502) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6376087639) (lf 16510779510) (lf 6376087639) (lf 6376087639)) (lf 3359063)) (node (node (lf 1319057) (lf 10805739540) (lf 1319057) (lf 1319057)) (node (lf 47834058006599) (lf 129753379160086) (lf 47834058006599) (lf 47834058006599)) (lf 132507057627309) (lf 6346391609265000529936)) (node (node (lf 61026049810447) (lf 909824992068845618) (lf 61026049810447) (lf 61026049810447)) (node (lf 131406606491791) (lf 1126034057596977178) (lf 131406606491791) (lf 131406606491791)) (lf 1144052860663316666) (lf 7600842270470639566876))))) (node (node (node (node (node (lf 1155209) (lf 7527109337371195686940) (lf 1155209) (lf 1155209)) (node (lf 97318524477583) (lf 17248600134) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092566125265038) (lf 1107976778805067814) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 14020102025499227422780)) (node (node (lf 9346855575561) (lf 9372026945722454507560) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258007) (lf 1062958372837965832) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973385241) (lf 7453286339975785627690) (lf 5973385241) (lf 5973385241)) (lf 3522841)) (node (node (lf 50029859676187) (lf 88520216551438) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124085) (lf 7453232281387094294542) (lf 4094124085) (lf 4094124085)) (node (lf 8523604055) (lf 1108015264262176842) (lf 8523604055) (lf 8523604055)) (lf 3375457)) (node (node (lf 98967590600869) (lf 747686058896179222) (lf 98967590600869) (lf 98967590600869)) (node (lf 179226167328839) (lf 6272640665065582018582) (lf 179226167328839) (lf 179226167328839)) (lf 69826572574767) (lf 6862945479326081286160))) (node (node (node (lf 13490069641) (lf 9372026939125384740892) (lf 13490069641) (lf 13490069641)) (node (lf 8781505959233624260750) (lf 909835987185123398) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 185823237144659) (lf 1107983375874834482) (lf 185823237144659) (lf 185823237144659)) (lf 9445881521099734106302)) (node (node (lf 46731190542357) (lf 8855337970971087274030) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968320663) (lf 84671790792716) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909840411) (lf 9224480015829785559082) (lf 52232909840411) (lf 52232909840411)) (lf 3326247)) (node (node (lf 1286173) (lf 945844441561317384) (lf 1286173) (lf 1286173)) (node (lf 16980091061) (lf 16375726094) (lf 16980091061) (lf 16980091061)) (lf 778321) (lf 3252619)) (node (node (lf 97318121824421) (lf 141303619993626) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663051) (lf 16375791638) (lf 1663051) (lf 1663051)) (lf 9445818464107209818288) (lf 7600977371862391160848))) (node (node (node (lf 1155085) (lf 7600896314765679738910) (lf 1155085) (lf 1155085)) (node (lf 32439284441139) (lf 78074452492296) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510330785941) (lf 945866983428735050) (lf 121510330785941) (lf 121510330785941)) (lf 3227907)) (node (node (lf 47830836387863) (lf 9372062982216054931510) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416622745) (lf 111060070252556) (lf 12416622745) (lf 12416622745)) (node (lf 138003407855819) (lf 1108015262651564082) (lf 138003407855819) (lf 138003407855819)) (lf 3350935)) (node (node (lf 8117414157133615890572) (lf 891801246301208588) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819325103) (lf 1107975678219698196) (lf 12819325103) (lf 12819325103)) (lf 1777825) (lf 3391869)) (node (node (lf 102816082665643) (lf 1157518573862993958) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793849485) (lf 909817295017689114) (lf 121509793849485) (lf 121509793849485)) (lf 1684412239320891446) (lf 9371729699350954491928))) (node (node (node (lf 25840603766799) (lf 8855419026968287068190) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025331) (lf 9224119709167897591816) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804250415255) (lf 97867675353126) (lf 135804250415255) (lf 135804250415255)) (lf 3211535)) (node (node (lf 31337759301641) (lf 9150512912042392404040) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001394393267) (lf 738675010813771790) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369885) (lf 130855977467986) (lf 8389369885) (lf 8389369885)) (lf 3293515)) (node (node (lf 8191210140627843104918) (lf 1157518572252381198) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548465) (lf 9224263830953043476500) (lf 1548465) (lf 1548465)) (lf 1941675) (lf 9371630615761105649680)) (node (node (lf 130303739076749) (lf 891806195512819754) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858300559) (lf 111061009776666) (lf 114912858300559) (lf 114912858300559)) (lf 69827377979483) (lf 9150296715071022415900)))) (node (node (node (node (lf 1351821) (lf 8855274910680699322396) (lf 1351821) (lf 1351821)) (node (lf 96218744414351) (lf 1933345) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465169) (lf 891806195714146346) (lf 5436465169) (lf 5436465169)) (lf 139104664395965)) (node (node (lf 82209907429036952849055752) (lf 7527055302971760164908) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 101717107957927) (lf 738668413609689100) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384969) (lf 115460130095146) (lf 14564384969) (lf 14564384969)) (lf 3326235)) (node (node (lf 50031738740763) (lf 1157502079175065608) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074925) (lf 7453250295785603809294) (lf 4094074925) (lf 4094074925)) (node (lf 8523603999) (lf 1126035163148402806) (lf 8523603999) (lf 8523603999)) (lf 3490145)) (node (node (lf 161631296618535) (lf 909815645481811990) (lf 161631296618535) (lf 161631296618535)) (node (lf 14362935495) (lf 9224119716864478986262) (lf 14362935495) (lf 14362935495)) (lf 1648379043718479918) (lf 7379472327789397770256))) (node (node (node (lf 110512261177481) (lf 8043555122140730982430) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288702993) (lf 1107994370789785670) (lf 3288702993) (lf 3288702993)) (node (lf 119861130461395) (lf 1933476) (lf 119861130461395) (lf 119861130461395)) (lf 2105473)) (node (node (lf 1243039680132513813) (lf 8855364992568851546158) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 9076653869361651826838) (lf 909817294078165004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 67626072694811) (lf 15839150130) (lf 67626072694811) (lf 67626072694811)) (lf 3309867)) (node (node (lf 33537051025421) (lf 725162012774154252) (lf 33537051025421) (lf 33537051025421)) (node (lf 9298010295745849426076) (lf 8781541969884674048014) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 106390194915959185433296928) (lf 3408249)) (node (node (lf 101716168335497) (lf 141298385584166) (lf 101716168335497) (lf 101716168335497)) (node (lf 1486237360156401674) (lf 1062958373777489942) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 139104933028021) (lf 9372026932528314974224))) (node (node (node (lf 24740957921293) (lf 8855274911780210950174) (lf 24740957921293) (lf 24740957921293)) (node (lf 102816619602099) (lf 738672811387830280) (lf 102816619602099) (lf 102816619602099)) (node (lf 1761367) (lf 1126010968523882570) (lf 1761367) (lf 1761367)) (lf 3326211)) (node (node (lf 1252047977422454807) (lf 8043699252721969889338) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16711622809) (lf 16375709708) (lf 16711622809) (lf 16711622809)) (node (lf 8191345281055680184474) (lf 15839313990) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3473729)) (node (node (lf 52228882915351) (lf 141303083008012) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325175) (lf 7453250299084138692628) (lf 17114325175) (lf 17114325175)) (lf 991345) (lf 3539325)) (node (node (lf 1417261) (lf 17248337958) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 91269800181786) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 136905775308983) (lf 7896107267041817853976))) (node (node (node (lf 9961448981879765196810) (lf 9372026940224896368670) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 134702322573477) (lf 9076563770976462258184) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164807) (lf 15839051814) (lf 135804116164807) (lf 135804116164807)) (lf 3440913)) (node (node (lf 84628054252200188107210760) (lf 9372081006510169096264) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001528610995) (lf 1098962981003411470) (lf 138001528610995) (lf 138001528610995)) (node (lf 14832853149) (lf 15973843054) (lf 14832853149) (lf 14832853149)) (lf 3195219)) (node (node (lf 270367) (lf 909815644944941070) (lf 270367) (lf 270367)) (node (lf 1515681) (lf 8781343815899115896854) (lf 1515681) (lf 1515681)) (lf 2056395) (lf 6641530507245635469328)) (node (node (lf 8707709976289488486540) (lf 129753781903402) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609439695047) (lf 16375824410) (lf 122609439695047) (lf 122609439695047)) (lf 1702429936701104186) (lf 7379454319987958022172)))) (node (node (node (node (lf 22541666230281) (lf 7527172387765978988572) (lf 22541666230281) (lf 22541666230281)) (node (lf 105015105872015) (lf 15973228654) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448521) (lf 1071950180809293866) (lf 14027448521) (lf 14027448521)) (lf 9445872510601273245884)) (node (node (lf 114908697059465) (lf 9372026947921477763116) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802102669479) (lf 7453124193896525578252) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885013) (lf 135251339690026) (lf 16711885013) (lf 16711885013)) (lf 3490077)) (node (node (lf 120407194837147) (lf 747686057956655112) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107757) (lf 7305712371992677990414) (lf 8389107757) (lf 8389107757)) (lf 14967070879) (lf 3244399)) (node (node (lf 100067236446375) (lf 90170759266330) (lf 100067236446375) (lf 100067236446375)) (node (lf 48933166964745) (lf 8781415873493153955862) (lf 48933166964745) (lf 48933166964745)) (lf 132507191861423) (lf 7527055287578597376016))) (node (node (node (lf 2885787659) (lf 8043564129339985739806) (lf 2885787659) (lf 2885787659)) (node (lf 11879702697) (lf 141303620386890) (lf 11879702697) (lf 11879702697)) (node (lf 14631485651) (lf 16778559610) (lf 14631485651) (lf 14631485651)) (lf 1056881)) (node (node (lf 117110136316053) (lf 9150666020136072118318) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639541) (lf 91268860657676) (lf 8120639541) (lf 8120639541)) (node (lf 121510733439179) (lf 137450899849266) (lf 121510733439179) (lf 121510733439179)) (lf 3195187)) (node (node (lf 85837127663781805736280076) (lf 141298251169804) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341883) (lf 1108015260235644942) (lf 8523341883) (lf 8523341883)) (lf 2105567) (lf 3539321)) (node (node (lf 828755251310133384) (lf 108862658322502) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14698537163) (lf 134156257509398) (lf 14698537163) (lf 14698537163)) (lf 138555110105268) (lf 7379400274593406222360))) (node (node (node (lf 9887652997286160605194) (lf 7600959365160463040542) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 12483739827) (lf 84671522357256) (lf 12483739827) (lf 12483739827)) (node (lf 47834326425623) (lf 130857722740846) (lf 47834326425623) (lf 47834326425623)) (lf 3482023)) (node (node (lf 118209782210711) (lf 8855419042361449857082) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638576115755) (lf 1062960572129689612) (lf 34638576115755) (lf 34638576115755)) (node (lf 9224371956382669815962) (lf 137452242026566) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162439)) (node (node (lf 86441664369572614550798358) (lf 1125988426924900364) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516145) (lf 111060607123476) (lf 516145) (lf 516145)) (lf 598057) (lf 3473791)) (node (node (lf 1351112876781576204) (lf 129753513467942) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 44535523139655) (lf 93468823470106) (lf 44535523139655) (lf 44535523139655)) (lf 136356019486902) (lf 6641539521041959993372))) (node (node (node (lf 96217938927759) (lf 9371729708147047514152) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702322458773) (lf 111059801817096) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191327264458147414166) (lf 137450094542886) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3277077)) (node (node (lf 6789122479188201341064) (lf 9372026966613175435342) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001260109979) (lf 765702106136264718) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980353229) (lf 16376512622) (lf 16980353229) (lf 16980353229)) (lf 3342675)) (node (node (lf 1319071) (lf 1125988427059118094) (lf 1319071) (lf 1319071)) (node (lf 2105505) (lf 891802896239738902) (lf 2105505) (lf 2105505)) (lf 15906480301) (lf 8043483056850111528976)) (node (node (lf 34637770743847) (lf 1125993376136511530) (lf 34637770743847) (lf 34637770743847)) (node (lf 131406606491847) (lf 1071986464021921818) (lf 131406606491847) (lf 131406606491847)) (lf 16980598971) (lf 9297933718055750565916)))) (node (node (node (node (lf 1188989886728896521) (lf 8855419025868775440412) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 8781505959783715651750) (lf 16510099574) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948553) (lf 891810593760657458) (lf 16174948553) (lf 16174948553)) (lf 115457138711704186097745982)) (node (node (lf 7674638256168252850312) (lf 8043618181331607306286) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135801968418983) (lf 1062931984826941452) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711884953) (lf 9224281857446180896810) (lf 16711884953) (lf 16711884953)) (lf 3211559)) (node (node (lf 119857371906203) (lf 9127862280) (lf 119857371906203) (lf 119857371906203)) (node (lf 12685107357) (lf 111060204470286) (lf 12685107357) (lf 12685107357)) (lf 17114587343) (lf 3342703)) (node (node (lf 1384489) (lf 891801247240732698) (lf 1384489) (lf 1384489)) (node (lf 114362699792520) (lf 111060741341206) (lf 114362699792520) (lf 114362699792520)) (lf 1144046262788145326) (lf 9371729694952907980816))) (node (node (node (lf 5033287691) (lf 8043591150937750011934) (lf 5033287691) (lf 5033287691)) (node (lf 11879653521) (lf 137454792482938) (lf 11879653521) (lf 11879653521)) (node (lf 12544200349672429731860) (lf 1071965573972082758) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 2105585)) (node (node (lf 14295670933) (lf 9372026952319524274228) (lf 14295670933) (lf 14295670933)) (node (lf 12416639145) (lf 7453250294686092181516) (lf 12416639145) (lf 12416639145)) (node (lf 122610245066955) (lf 8781560004074392862770) (lf 122610245066955) (lf 122610245066955)) (lf 3326259)) (node (node (lf 121506572230797) (lf 9395511308) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228243487) (lf 84672327663636) (lf 4228243487) (lf 4228243487)) (lf 2105565) (lf 3277179)) (node (node (lf 10994520702001000833034) (lf 141303217422446) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 51132458688525) (lf 1126034057328541718) (lf 51132458688525) (lf 51132458688525)) (lf 2023543) (lf 6862900447727854010392))) (node (node (node (lf 13758505101) (lf 8043708244528061857822) (lf 13758505101) (lf 13758505101)) (node (lf 11363464596172608782356) (lf 945846090828759048) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 103367511432038939215052822) (lf 93469628776486) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3178761)) (node (node (lf 117659959230615) (lf 9150666026733141884986) (lf 117659959230615) (lf 117659959230615)) (node (lf 67623924949019) (lf 7748299121773691174926) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241869853) (lf 16376217674) (lf 6241869853) (lf 6241869853)) (lf 3342663)) (node (node (lf 122606218076303) (lf 90170759168014) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564849) (lf 16375775252) (lf 1564849) (lf 1564849)) (lf 8120770601) (lf 5829855753602429288464)) (node (node (lf 130303739125925) (lf 11408850977) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197556239) (lf 9224137733462011756570) (lf 61028197556239) (lf 61028197556239)) (lf 9445854497302812229816) (lf 7822131141761518780444))) (node (node (node (lf 113260302041231) (lf 9371846801737359360040) (lf 113260302041231) (lf 113260302041231)) (node (lf 31339772796967) (lf 16375676936) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 1071986464827228198) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293463)) (node (node (lf 7969822190145161560200) (lf 9372026973210245202010) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 9224227824150620029082) (lf 1125990076326559758) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087631) (lf 16779214970) (lf 6376087631) (lf 6376087631)) (lf 3424599)) (node (node (lf 99517413531813) (lf 891801246838079508) (lf 99517413531813) (lf 99517413531813)) (node (lf 1468220762757857351) (lf 1071946881334886422) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 139104127393965) (lf 6862900443329807499280)) (node (node (lf 61026049777679) (lf 1157536166854606898) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125297862) (lf 9224480007033692536858) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2072701) (lf 6862999529118679597084))))) (node (node (node (node (node (lf 1220745) (lf 7600896313666168111132) (lf 1220745) (lf 1220745)) (node (lf 131403519221927) (lf 13557309514) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092016033906830) (lf 1125991177314582566) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1711438235534327868)) (node (node (lf 44531361882121) (lf 9298275998224501112872) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633159703) (lf 9076707886164538376200) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973286937) (lf 8781451913285289263146) (lf 5973286937) (lf 5973286937)) (lf 3244315)) (node (node (lf 50029725442059) (lf 88520619204628) (lf 50029725442059) (lf 50029725442059)) (node (lf 4094124077) (lf 1062940781054312462) (lf 4094124077) (lf 4094124077)) (node (lf 6376054815) (lf 9076870052035007725642) (lf 6376054815) (lf 6376054815)) (lf 3408225)) (node (node (lf 1368103) (lf 765700457405693974) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 91269531746326) (lf 118211393167559) (lf 118211393167559)) (lf 62129856700463) (lf 7822176171160722800656))) (node (node (node (lf 11342651529) (lf 7379454321087469649950) (lf 11342651529) (lf 11342651529)) (node (lf 3288719405) (lf 945864784204152902) (lf 3288719405) (lf 3288719405)) (node (lf 185823505580115) (lf 13288898630) (lf 185823505580115) (lf 185823505580115)) (lf 9445881521099733975230)) (node (node (lf 46732801155093) (lf 9150485876150976970798) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 765702106002046988) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 67626341195803) (lf 108863597101106) (lf 67626341195803) (lf 67626341195803)) (lf 3195179)) (node (node (lf 15944730714125) (lf 1107974028146950152) (lf 15944730714125) (lf 15944730714125)) (node (lf 12684992669) (lf 135249460641806) (lf 12684992669) (lf 12684992669)) (lf 761945) (lf 3277175)) (node (node (lf 101716168335525) (lf 1107974029354909722) (lf 101716168335525) (lf 101716168335525)) (node (lf 50033081294923) (lf 135249997512726) (lf 50033081294923) (lf 50033081294923)) (lf 1153054011731607728) (lf 9371864802941729341456))) (node (node (node (lf 15944059559947) (lf 7822257243650597011486) (lf 15944059559947) (lf 15944059559947)) (node (lf 168228903354419) (lf 7748272096877392019464) (lf 168228903354419) (lf 168228903354419)) (node (lf 134704470319253) (lf 1071967772995338314) (lf 134704470319253) (lf 134704470319253)) (lf 3260675)) (node (node (lf 47832447000599) (lf 8043681238323460374586) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622837) (lf 115458116829196) (lf 16711622837) (lf 16711622837)) (node (lf 120410684874907) (lf 9224480020227832070194) (lf 120410684874907) (lf 120410684874907)) (lf 3375425)) (node (node (lf 1302559) (lf 909815644810723340) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 91269397528596) (lf 12819325087) (lf 12819325087)) (lf 2105553) (lf 3416479)) (node (node (lf 11745468587) (lf 1157522971909570598) (lf 11745468587) (lf 11745468587)) (node (lf 1062970472298815690) (lf 945846092036718618) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 1684415537855774774) (lf 8855247886883911794712))) (node (node (node (lf 43432789811215) (lf 9150566932148176764958) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915996995749) (lf 93467615510536) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609976631495) (lf 108862791794726) (lf 122609976631495) (lf 122609976631495)) (lf 3244303)) (node (node (lf 31337759285257) (lf 9371873840927309676616) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399583387) (lf 6272586617472006963214) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853205) (lf 16376283218) (lf 14832853205) (lf 14832853205)) (lf 3342667)) (node (node (lf 8191210140627843104910) (lf 10805690382) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548449) (lf 9076707892761608142868) (lf 1548449) (lf 1548449)) (lf 2056431) (lf 5829873768000938803216)) (node (node (lf 130304812884109) (lf 909820594022334506) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967751) (lf 115459056353306) (lf 131405666967751) (lf 131405666967751)) (lf 69827377979451) (lf 9297870667660967264284)))) (node (node (node (node (lf 1351829) (lf 9150422815860589019164) (lf 1351829) (lf 1351829)) (node (lf 131403384971431) (lf 1933473) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436448785) (lf 909820594223661098) (lf 5436448785) (lf 5436448785)) (lf 9445872513900345131196)) (node (node (lf 79724190736521) (lf 8043618180232095678508) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107957911) (lf 6272532573176966791180) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711885015) (lf 15839084586) (lf 16711885015) (lf 16711885015)) (lf 3375389)) (node (node (lf 10404368998033204142090) (lf 725157614459142152) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4094074909) (lf 8781415869095107444750) (lf 4094074909) (lf 4094074909)) (lf 14967070935) (lf 3514795)) (node (node (lf 161631833489447) (lf 129753177833494) (lf 161631833489447) (lf 161631833489447)) (node (lf 14362984647) (lf 93468555034646) (lf 14362984647) (lf 14362984647)) (lf 1648386740299874350) (lf 7600833256674315042832))) (node (node (node (lf 900812294652559497) (lf 6862972508620426952734) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3288670225) (lf 1126008769299300422) (lf 3288670225) (lf 3288670225)) (node (lf 119861130461395) (lf 15973253230) (lf 119861130461395) (lf 119861130461395)) (lf 1056895)) (node (node (lf 10537345173) (lf 9150512897748741242926) (lf 10537345173) (lf 10537345173)) (node (lf 3825655861) (lf 945846091097194508) (lf 3825655861) (lf 3825655861)) (node (lf 67626072629275) (lf 130853829984306) (lf 67626072629275) (lf 67626072629275)) (lf 3326251)) (node (node (lf 51129237069837) (lf 725164211797442572) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341815) (lf 1062960572263907342) (lf 4228341815) (lf 4228341815)) (lf 1827037) (lf 3424633)) (node (node (lf 6789194545579406164104) (lf 141298654019626) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1486237360290619402) (lf 8781541974282720559126) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 136905641074869) (lf 5829873772398985314328))) (node (node (node (lf 42333143965709) (lf 9150422816960100646942) (lf 42333143965709) (lf 42333143965709)) (node (lf 102266796671155) (lf 6272568599774962565128) (lf 102266796671155) (lf 102266796671155)) (node (lf 48934106587207) (lf 129756466282578) (lf 48934106587207) (lf 48934106587207)) (lf 3350935)) (node (node (lf 1252047979033067543) (lf 8043708259921224646714) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1531963) (lf 135249326424076) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 130855172161606) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3506497)) (node (node (lf 34636696870927) (lf 1071945231396356108) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819226783) (lf 97866467393556) (lf 12819226783) (lf 12819226783)) (lf 925769) (lf 3359103)) (node (node (lf 26941055131661) (lf 891803996489564198) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472097464460) (lf 1062940781859618842) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 140204310192311) (lf 9372026936926361485336))) (node (node (node (lf 9961593097067841052682) (lf 7379481348182792060968) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 134702322573461) (lf 97865662087176) (lf 134702322573461) (lf 134702322573461)) (node (lf 118211661586583) (lf 130853024677926) (lf 118211661586583) (lf 118211661586583)) (lf 3457297)) (node (node (lf 84628054252200188107194376) (lf 9372026965513663807564) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 105015911211163) (lf 9076491716680959082510) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832804045) (lf 1999084) (lf 14832804045) (lf 14832804045)) (lf 3227987)) (node (node (lf 270365) (lf 945844441963970574) (lf 270365) (lf 270365)) (node (lf 2105529) (lf 1098962981540282390) (lf 2105529) (lf 2105529)) (lf 2056363) (lf 6862891436130552741904)) (node (node (lf 8707709976289488437388) (lf 1071950180607967274) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 113813078204559) (lf 135250265948186) (lf 113813078204559) (lf 113813078204559)) (lf 1702428837122097210) (lf 6862963500321660567580)))) (node (node (node (node (lf 40133852274697) (lf 9371864809538799108124) (lf 40133852274697) (lf 40133852274697)) (node (lf 131404458746023) (lf 17248927854) (lf 131404458746023) (lf 131404458746023)) (node (lf 16174948559) (lf 1107978977828323370) (lf 16174948559) (lf 16174948559)) (lf 2089087)) (node (node (lf 114910844559503) (lf 9371756733043346669614) (lf 114910844559503) (lf 114910844559503)) (node (lf 105015642841255) (lf 81373255860236) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368537) (lf 137450362978346) (lf 14564368537) (lf 14564368537)) (lf 3359007)) (node (node (lf 120409073885339) (lf 765700456466169864) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107741) (lf 7453286324582622838798) (lf 8389107741) (lf 8389107741)) (lf 14967038159) (lf 3260783)) (node (node (lf 11678318759) (lf 747686059164614682) (lf 11678318759) (lf 11678318759)) (node (lf 4899528713) (lf 97866601611286) (lf 4899528713) (lf 4899528713)) (lf 17114718415) (lf 7600842263873569800208))) (node (node (node (lf 5033271307) (lf 8855220868584682405918) (lf 5033271307) (lf 5033271307)) (node (lf 11879702673) (lf 1107996569813041226) (lf 11879702673) (lf 11879702673)) (node (lf 1744981) (lf 909835987386449990) (lf 1744981) (lf 1744981)) (lf 2105599)) (node (node (lf 12147990677) (lf 9372026949020989390894) (lf 12147990677) (lf 12147990677)) (node (lf 3825541145) (lf 7453232280287582666764) (lf 3825541145) (lf 3825541145)) (node (lf 138003542139091) (lf 7453376416366379712562) (lf 138003542139091) (lf 138003542139091)) (lf 3227955)) (node (node (lf 85837127663781805736230924) (lf 747686058225090572) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228309039) (lf 1099009160492466190) (lf 4228309039) (lf 4228309039)) (lf 1826977) (lf 3187075)) (node (node (lf 828759099802173576) (lf 111061681578058) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 119860593524939) (lf 1108015260772515862) (lf 119860593524939) (lf 119860593524939)) (lf 136355885252788) (lf 8043483061248158040088))) (node (node (node (lf 9887797112474236461066) (lf 8043681222930297585694) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1482805) (lf 1062934183581794312) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 1108016361223667822) (lf 65426781003799) (lf 65426781003799)) (lf 3514795)) (node (node (lf 100066162573463) (lf 9150566947541339553850) (lf 100066162573463) (lf 100066162573463)) (node (lf 67624193450011) (lf 1108015260101427212) (lf 67624193450011) (lf 67624193450011)) (node (lf 6241869909) (lf 115462277578826) (lf 6241869909) (lf 6241869909)) (lf 3211591)) (node (node (lf 86441664369572614550765582) (lf 725160913396727822) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 96718788214909369626001440) (lf 115458653700116) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 8121098313) (lf 3506559)) (node (node (lf 97318390292645) (lf 1071947981584711718) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232104534087) (lf 7305676349792728727578) (lf 52232104534087) (lf 52232104534087)) (lf 139654554370230) (lf 6862900449926877265948))) (node (node (node (lf 113810124972175) (lf 9371765736944066543656) (lf 113810124972175) (lf 113810124972175)) (node (lf 6936804533563976614036) (lf 115457848393736) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571222) (lf 7453376409769309945894) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162391)) (node (node (lf 7969714099905612644488) (lf 9372062995410194464846) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 138001260044443) (lf 11007016974) (lf 138001260044443) (lf 138001260044443)) (node (lf 14832738461) (lf 135255903092846) (lf 14832738461) (lf 14832738461)) (lf 3391829)) (node (node (lf 1319069) (lf 1157509776561881108) (lf 1319069) (lf 1319069)) (node (lf 9445588753034933305504) (lf 909817294749253654) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 139104396091597) (lf 9371648630159615164432)) (node (node (lf 25841409253391) (lf 11946696754) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609439662223) (lf 134156257542170) (lf 122609439662223) (lf 122609439662223)) (lf 139105067032763) (lf 6862972507520915324956)))) (node (node (node (node (lf 1188989886728962057) (lf 9150566931048665137180) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 8781442908838841073806) (lf 17248993398) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027399313) (lf 909824992270172210) (lf 14027399313) (lf 14027399313)) (lf 115457138711701987074490430)) (node (node (lf 7674638256168252833928) (lf 9297996778346138517550) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135801968418967) (lf 9076473701182937939980) (lf 135801968418967) (lf 135801968418967)) (node (lf 1794139) (lf 1071986465095663658) (lf 1794139) (lf 1794139)) (lf 3227943)) (node (node (lf 981886983952629915) (lf 17248092168) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16980091067) (lf 115458251046926) (lf 16980091067) (lf 16980091067)) (lf 14966972575) (lf 3457393)) (node (node (lf 26940786663433) (lf 909815645750247450) (lf 26940786663433) (lf 26940786663433)) (node (lf 118760746303624) (lf 115458787917846) (lf 118760746303624) (lf 118760746303624)) (lf 13577380161132323012656) (lf 8043618164838932889616))) (node (node (node (lf 2885902347) (lf 6863008537417445982238) (lf 2885902347) (lf 2885902347)) (node (lf 16174686377) (lf 76974940848136) (lf 16174686377) (lf 16174686377)) (node (lf 1531274456747122708) (lf 134153707487302) (lf 1531274456747122708) (lf 1531274456747122708)) (lf 3162371)) (node (node (lf 954862087519273109) (lf 8043618185729653817398) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12416639129) (lf 1098971776962347020) (lf 12416639129) (lf 12416639129)) (node (lf 138003676356819) (lf 9076707909254282559538) (lf 138003676356819) (lf 138003676356819)) (lf 3391797)) (node (node (lf 121508719730843) (lf 10805673996) (lf 121508719730843) (lf 121508719730843)) (node (lf 8523341871) (lf 8781343814799604269076) (lf 8523341871) (lf 8523341871)) (lf 1810593) (lf 3309947)) (node (node (lf 1342097980676988938) (lf 137449960644730) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1495245659191222346) (lf 765702106941571098) (lf 1495245659191222346) (lf 1495245659191222346)) (lf 69827109511223) (lf 7600770210677578252312))) (node (node (node (lf 13758603405) (lf 9371873817837565493278) (lf 13758603405) (lf 13758603405)) (node (lf 1387141674337476628) (lf 1107975677414391816) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 119311441748167) (lf 1062942981688213542) (lf 119311441748167) (lf 119311441748167)) (lf 3211529)) (node (node (lf 117659959279767) (lf 9372026955618059157562) (lf 117659959279767) (lf 117659959279767)) (node (lf 67623924883483) (lf 738672811790483470) (lf 67623924883483) (lf 67623924883483)) (node (lf 6241820749) (lf 135253487173706) (lf 6241820749) (lf 6241820749)) (lf 3195211)) (node (node (lf 122606218043535) (lf 747686058359308302) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564833) (lf 135249863294996) (lf 1564833) (lf 1564833)) (lf 1958125) (lf 6198790635077291409424)) (node (node (lf 130304007577765) (lf 11409825834) (lf 130304007577765) (lf 130304007577765)) (node (lf 61028197523471) (lf 97866870046746) (lf 61028197523471) (lf 61028197523471)) (lf 1153058410315055288) (lf 7895918118056491204636))) (node (node (node (lf 113261375783055) (lf 9371864816135868874792) (lf 113261375783055) (lf 113261375783055)) (node (lf 34638307680295) (lf 135249057988616) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973401685) (lf 9224443984833743274022) (lf 5973401685) (lf 5973401685)) (lf 3408153)) (node (node (lf 1269787) (lf 9372063014101892137072) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 6272640660667535507470) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8523604059) (lf 137455463252086) (lf 8523604059) (lf 8523604059)) (lf 3539287)) (node (node (lf 11611218085) (lf 909815645347594260) (lf 11611218085) (lf 11611218085)) (node (lf 1468220762757857351) (lf 134151425671190) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1135039063399170220) (lf 7379409277394614468624)) (node (node (lf 91277957943850287122137102) (lf 129754318774322) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8191291231262545068174) (lf 11141414950) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1711438235534573660) (lf 8043591149838238384156))))) (node (node (node (node (node (lf 1351817) (lf 7822257242551085383708) (lf 1351817) (lf 1351817)) (node (lf 131403519221903) (lf 17248632906) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465229) (lf 801734203166572586) (lf 5436465229) (lf 5436465229)) (lf 139105067180221)) (node (node (lf 82209907429036952849072140) (lf 9372062974519473537064) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 93696104730989123407855638) (lf 1108015259832991752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901657) (lf 108863060230186) (lf 8120901657) (lf 8120901657)) (lf 3277083)) (node (node (lf 50031738724379) (lf 137449759055994) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124061) (lf 8781397854696597929998) (lf 4094124061) (lf 4094124061)) (node (lf 8523604047) (lf 9224444004624952574026) (lf 8523604047) (lf 8523604047)) (lf 3440993)) (node (node (lf 30239724216359) (lf 801729254424723478) (lf 30239724216359) (lf 30239724216359)) (node (lf 117661570236615) (lf 1062940781591183382) (lf 117661570236615) (lf 117661570236615)) (lf 69826438094895) (lf 8043537100045640073232))) (node (node (node (lf 13490135177) (lf 8043537107742221467678) (lf 13490135177) (lf 13490135177)) (node (lf 3288719377) (lf 129755660951622) (lf 3288719377) (lf 3288719377)) (node (lf 185823505596499) (lf 13557334090) (lf 185823505596499) (lf 185823505596499)) (lf 9445881521099197104318)) (node (node (lf 1243022086335823893) (lf 9371846805035894243374) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 9076653869361651925158) (lf 11007000588) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 67626072694859) (lf 111062620389426) (lf 67626072694859) (lf 67626072694859)) (lf 3244331)) (node (node (lf 33537051025429) (lf 725157614727577612) (lf 33537051025429) (lf 33537051025429)) (node (lf 16980091053) (lf 137448483930126) (lf 16980091053) (lf 16980091053)) (lf 1056857) (lf 3309943)) (node (node (lf 92919941079177) (lf 1157562553523453978) (lf 92919941079177) (lf 92919941079177)) (node (lf 12175256455500821782538) (lf 137449020801046) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 1153054011597390000) (lf 8043708236831480463376))) (node (node (node (lf 42332338626571) (lf 7896044219945569435678) (lf 42332338626571) (lf 42332338626571)) (node (lf 168229171789875) (lf 1062927586511929352) (lf 168229171789875) (lf 168229171789875)) (node (lf 990910679573217428) (lf 134153975922762) (lf 990910679573217428) (lf 990910679573217428)) (lf 3293443)) (node (node (lf 47832447049751) (lf 8855337977568157040698) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416524441) (lf 15838838796) (lf 12416524441) (lf 12416524441)) (node (lf 138003407855771) (lf 111063962566726) (lf 138003407855771) (lf 138003407855771)) (lf 3408193)) (node (node (lf 17044242358287) (lf 945844441829752844) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819292335) (lf 9224119715764967358484) (lf 12819292335) (lf 12819292335)) (lf 1712289) (lf 3441021)) (node (node (lf 12550791339) (lf 11140382753) (lf 12550791339) (lf 12550791339)) (node (lf 990906280989769868) (lf 1125990077131866138) (lf 990906280989769868) (lf 990906280989769868)) (lf 140204444672215) (lf 7379535382582227583000))) (node (node (node (lf 43433863553039) (lf 9298140884738121613342) (lf 43433863553039) (lf 43433863553039)) (node (lf 103915996995733) (lf 7453250292487068925960) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804653068499) (lf 111061815083046) (lf 135804653068499) (lf 135804653068499)) (lf 3293455)) (node (node (lf 48929945329673) (lf 9372026963314640552008) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015911276715) (lf 84671925010446) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853197) (lf 135254024044626) (lf 14832853197) (lf 14832853197)) (lf 3391821)) (node (node (lf 8191210140627843072142) (lf 17248141326) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 2105533) (lf 738675011350642710) (lf 2105533) (lf 2105533)) (lf 1958091) (lf 6198808649475800924176)) (node (node (lf 6936768500368374268044) (lf 1157536166317735978) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858267791) (lf 15838953498) (lf 114912858267791) (lf 114912858267791)) (lf 68727731871803) (lf 9371657643955939688476)))) (node (node (node (node (lf 90169886736520) (lf 9297996768450533867548) (lf 90169886736520) (lf 90169886736520)) (node (lf 105015105904783) (lf 1933441) (lf 105015105904783) (lf 105015105904783)) (node (lf 7583965201) (lf 945849391242690602) (lf 7583965201) (lf 7583965201)) (lf 9445872513900345000124)) (node (node (lf 114908697059469) (lf 7527172396562072010796) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802102669491) (lf 78074720927756) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564384921) (lf 130853293113386) (lf 14564384921) (lf 14564384921)) (lf 3391773)) (node (node (lf 10404369013426366930954) (lf 725164211529007112) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8389107765) (lf 1098971777096564750) (lf 8389107765) (lf 8389107765)) (lf 14967070927) (lf 3539297)) (node (node (lf 161631833538599) (lf 1107974029086474262) (lf 161631833538599) (lf 161631833538599)) (node (lf 1646665) (lf 7453250300183650320406) (lf 1646665) (lf 1646665)) (lf 140203907735759) (lf 8043555114444149587984))) (node (node (node (lf 1006739467) (lf 7379481342685233922078) (lf 1006739467) (lf 1006739467)) (node (lf 7583703057) (lf 945866983227408458) (lf 7583703057) (lf 7583703057)) (node (lf 14363033811) (lf 1999012) (lf 14363033811) (lf 14363033811)) (lf 1056893)) (node (node (lf 12147957909) (lf 9371873826633658515502) (lf 12147957909) (lf 12147957909)) (node (lf 3825655833) (lf 1071946880663797772) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825608357357895706) (lf 16376021042) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3457325)) (node (node (lf 51131384569883) (lf 1157509776025010188) (lf 51131384569883) (lf 51131384569883)) (node (lf 4228341807) (lf 9076743918260092289038) (lf 4228341807) (lf 4228341807)) (lf 1827033) (lf 3449251)) (node (node (lf 828759099802173604) (lf 1343649) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 120410416455883) (lf 1098989369819742230) (lf 120410416455883) (lf 120410416455883)) (lf 139104664330421) (lf 6198808653873847435288))) (node (node (node (lf 42334217707533) (lf 9297996769550045495326) (lf 42334217707533) (lf 42334217707533)) (node (lf 12215287987) (lf 82472499068936) (lf 12215287987) (lf 12215287987)) (node (lf 52232641470535) (lf 1071972171041849426) (lf 52232641470535) (lf 52232641470535)) (lf 3416479)) (node (node (lf 1252047979033116695) (lf 8043735281518988918842) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 33539064422427) (lf 137448349712396) (lf 33539064422427) (lf 33539064422427)) (node (lf 9224371956933029609626) (lf 16376184902) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3522881)) (node (node (lf 52228882915343) (lf 141303619878924) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325151) (lf 7453286327881157722132) (lf 17114325151) (lf 17114325151)) (lf 925737) (lf 3383707)) (node (node (lf 33538124898317) (lf 909818394999078950) (lf 33538124898317) (lf 33538124898317)) (node (lf 1062970472298815628) (lf 8781397861293667696666) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 139654621749462) (lf 6346391615862070296604))) (node (node (node (lf 9961593105863934074890) (lf 8855220874082240544808) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 134702591025317) (lf 7453286321284087955464) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164759) (lf 16375922726) (lf 135804116164759) (lf 135804116164759)) (lf 3490065)) (node (node (lf 84122774184073) (lf 9372062994310682837068) (lf 84122774184073) (lf 84122774184073)) (node (lf 102816351084699) (lf 9224065669270903930894) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353237) (lf 16510713974) (lf 16980353237) (lf 16980353237)) (lf 3277139)) (node (node (lf 270361) (lf 1071945231530573838) (lf 270361) (lf 270361)) (node (lf 1450145) (lf 765702106673135638) (lf 1450145) (lf 1450145)) (lf 1663147) (lf 7379400270195359711248)) (node (node (lf 1433647) (lf 141303620124714) (lf 1433647) (lf 1433647)) (node (lf 122609439694991) (lf 137449289236506) (lf 122609439694991) (lf 122609439694991)) (lf 1702429936633724986) (lf 7379472334386467536924)))) (node (node (node (node (lf 40134926016521) (lf 8043735265026314502172) (lf 40134926016521) (lf 40134926016521)) (node (lf 131403384938639) (lf 1999009) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448465) (lf 1125993376337838122) (lf 14027448465) (lf 14027448465)) (lf 69827243729007)) (node (node (lf 6493974569610265067656) (lf 7600878309163263246382) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 105015642841239) (lf 738672811656265740) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885001) (lf 7453376411968333201450) (lf 16711885001) (lf 16711885001)) (lf 3490079)) (node (node (lf 120409073901723) (lf 9127075848) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107381) (lf 8781451897892126474254) (lf 12685107381) (lf 12685107381)) (lf 17114587351) (lf 3285391)) (node (node (lf 12215189671) (lf 765700457674129434) (lf 12215189671) (lf 12215189671)) (node (lf 114912455614601) (lf 7453286328980669349910) (lf 114912455614601) (lf 114912455614601)) (lf 17114718383) (lf 8043564121643404345360))) (node (node (node (lf 1812062219) (lf 9371729702649489375262) (lf 1812062219) (lf 1812062219)) (node (lf 16174686383) (lf 1157562556744679498) (lf 16174686383) (lf 16174686383)) (node (lf 48933972369429) (lf 945864784405479494) (lf 48933972369429) (lf 48933972369429)) (lf 2105597)) (node (node (lf 14295474325) (lf 9372062977818008420398) (lf 14295474325) (lf 14295474325)) (node (lf 8120639513) (lf 93467883945996) (lf 8120639513) (lf 8120639513)) (node (lf 121510733439131) (lf 8781541989675883348018) (lf 121510733439131) (lf 121510733439131)) (lf 3277107)) (node (node (lf 103914386186389) (lf 765700456734605324) (lf 103914386186389) (lf 103914386186389)) (node (lf 4228309023) (lf 82473304375316) (lf 4228309023) (lf 4228309023)) (lf 1810649) (lf 3219847)) (node (node (lf 828759099802157192) (lf 141300801503306) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1679437) (lf 1126029659282030614) (lf 1679437) (lf 1679437)) (lf 138554908508340) (lf 6198817661073102192664))) (node (node (node (lf 10537279629) (lf 7600977379558972555294) (lf 10537279629) (lf 10537279629)) (node (lf 31339638579221) (lf 8781343808202534502408) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426780905495) (lf 1126030759733182574) (lf 65426780905495) (lf 65426780905495)) (lf 3547567)) (node (node (lf 117658348617879) (lf 9298140900131284402234) (lf 117658348617879) (lf 117658348617879)) (node (lf 32439015923739) (lf 5682263785514463297550) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869901) (lf 15839346762) (lf 6241869901) (lf 6241869901)) (lf 3227975)) (node (node (lf 87421577519247) (lf 1157507577135939598) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564861) (lf 15838904340) (lf 1564861) (lf 1564861)) (lf 8121098281) (lf 3539327)) (node (node (lf 103915460059301) (lf 141303620091942) (lf 103915460059301) (lf 103915460059301)) (node (lf 61028197556295) (lf 8781415875692177211418) (lf 61028197556295) (lf 61028197556295)) (lf 2039929) (lf 7526983236581629083676))) (node (node (node (lf 113811198828687) (lf 8043618178033072422952) (lf 113811198828687) (lf 113811198828687)) (node (lf 9002857885867424645268) (lf 15838806024) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076770979996205891734) (lf 8781541983078813581350) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211543)) (node (node (lf 7969822190145161576596) (lf 9372026969911710318676) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7010609527555859234970) (lf 909817294212382734) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980353181) (lf 137454926381166) (lf 16980353181) (lf 16980353181)) (lf 3424597)) (node (node (lf 1319065) (lf 747686058761961492) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 945846091768283158) (lf 1630279) (lf 1630279)) (lf 139104396091565) (lf 6198817656675055681552)) (node (node (lf 61026049810471) (lf 17248436274) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405532684431) (lf 9076870025646728658970) (lf 131405532684431) (lf 131405532684431)) (lf 16846119099) (lf 7527055294175667142684)))) (node (node (node (node (lf 10268844169) (lf 9298140883638609985564) (lf 10268844169) (lf 10268844169)) (node (lf 8781505959783715651726) (lf 16778535034) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8855378520966094717072) (lf 945853789289201714) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 140204578889967)) (node (node (lf 1220629) (lf 9371783754641110941742) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 738675010679554060) (lf 105015642742935) (lf 105015642742935)) (node (lf 67626206978075) (lf 9076870034442821681194) (lf 67626206978075) (lf 67626206978075)) (lf 3260711)) (node (node (lf 119859250954395) (lf 891801246032773128) (lf 119859250954395) (lf 119859250954395)) (node (lf 12685058221) (lf 15838855182) (lf 12685058221) (lf 12685058221)) (lf 17114587295) (lf 3482023)) (node (node (lf 31338833174537) (lf 945844442769276954) (lf 31338833174537) (lf 31338833174537)) (node (lf 972891882211819656) (lf 15838920726) (lf 972891882211819656) (lf 972891882211819656)) (lf 132507192107217) (lf 7527172381168909221904))) (node (node (node (lf 5033385995) (lf 8043600158137004769310) (lf 5033385995) (lf 5033385995)) (node (lf 16174686353) (lf 1062926487000285192) (lf 16174686353) (lf 16174686353)) (node (lf 134704738771155) (lf 1107994370991112262) (lf 134704738771155) (lf 134704738771155)) (lf 3195139)) (node (node (lf 1237015) (lf 9371846809433940754486) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 97865930522636) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066907) (lf 9224281861844227407922) (lf 122610245066907) (lf 122610245066907)) (lf 3424565)) (node (node (lf 8117288054694580748428) (lf 9396297740) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8523341855) (lf 1098962981406064660) (lf 8523341855) (lf 8523341855)) (lf 1777873) (lf 3342715)) (node (node (lf 1342104577746755594) (lf 141304022728826) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 12249052440094493458444) (lf 801730903960600602) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 1684415537923154006) (lf 8043492068447412797464))) (node (node (node (lf 918828892453732493) (lf 8043735266125826129950) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 101716973740197) (lf 1125990075923906568) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 8781415882289246978086) (lf 119311441748119) (lf 119311441748119)) (lf 3293449)) (node (node (lf 1253401) (lf 9371864833728054919240) (lf 1253401) (lf 1253401)) (node (lf 103916399648939) (lf 82472901722126) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369941) (lf 137452510462026) (lf 8389369941) (lf 8389369941)) (lf 3244363)) (node (node (lf 7010483411371519295630) (lf 1157516373229092878) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 2105535) (lf 137448886583316) (lf 2105535) (lf 2105535)) (lf 2056429) (lf 6862873421732043227152)) (node (node (lf 130304007577741) (lf 11409563690) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929465358) (lf 7305712378589747757082) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1153058410180837560) (lf 8043492070646436053020))) (node (node (node (lf 927837191354318991) (lf 8855364989270316662824) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 30239992635415) (lf 137448081276936) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401625) (lf 97867943788586) (lf 5973401625) (lf 5973401625)) (lf 3424537)) (node (node (lf 17044376608779) (lf 9372081028500401651824) (lf 17044376608779) (lf 17044376608779)) (node (lf 9224218816401005428890) (lf 91268994875406) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6376087583) (lf 1098989373040967750) (lf 6376087583) (lf 6376087583)) (lf 3359067)) (node (node (lf 12148088997) (lf 945844442366623764) (lf 12148088997) (lf 12148088997)) (node (lf 179225630408775) (lf 1107975678353915926) (lf 179225630408775) (lf 179225630408775)) (lf 1957999) (lf 7526983229984559317008)) (node (node (lf 97318524510375) (lf 13288128545) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781587041621250719886) (lf 891803996690890790) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1711438235534573628) (lf 6863008536317934354460))))))
set_option maxRecDepth 524288 in
private def p23405 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14ac008808511bd12be31a863b06be14cc46180bf06e6058c43584ff020618dc47f831509c605b42a0836d06ce03dc04f813113461a3432c86ff095e17842f388dd11de0bea4bac8c3017e18dc31a863b11fe0c54271816d0c5615041b9836d1bb625d43e680f71bbf027c09886930caa1d2430249759bb618d431d835f0a66230c05f837302c621ac31b88ff0c7223f429d80c3018223e443a897511ee10a42b584cc92eb0adc243831509c605b431c86370c560db41af84350146268c09889750b7209b43478ddf0551376e31a863b06be14cc46180bf06e6058c43581011bb623726efc64f0b761cac2ec4ddd8ca21bdc21e4ddb86ce0d7c2b78dd78ad60bf2159c2b304b9370e2a0853b1b85230e31d86351186193c6eb4dd98c6a18ec6ebc7430c6e375647f831509c618ac30248c38c6a18ec0b68dd10c7223f42a2854106e60dc433e88c30f9a121c15b80eb002202743d588e7802a0e8447348c38c6a18ec46188bb015e18d431d863911fa15041b9836d1bad230e31a86390c7623f433e8dd50f9a15041b9836d1186375e07d8027004a19b2461c37106da0d9c1af88c3000a3632461c6350c7218ec47e837106da03bc68f88c29bab0acc0b68487014203a26e9c6390c6a0a6c2e8467f8e5e19fa6e8c00b06e20db400181b71ba11b2636483549ba31cd443e4dcf82de03b40458dcd8cfe1cbc335474f8a8a15041b8836d036a0e7c43e46c18e9e1b026e5c54106e60db4004800301f51a063868680923b278450a81f71395230e461866c9107034407c487b923a0e54501466d8c7618d43368555110519b631d863510f6239a329c6530cd91a563a786949b93171435987218e6e1c824a5c6390c6a1742477c6390c6e09b42d948ed894e36d246fc09d0f5509ce1398a109107156c44148c3801a06da139c63b0c6e0dc41b3857d1b8e158c139800903cd21ee2ab887a91230dc41b681ae90fb18ec31c863511fa220c2ad88e68ce3195c3384815800606da3d2c7a50c6a18e4477863b11da0dc41b685550aae237c43e8029036d1e9600586390c6a23bc31d88ed0aae21f40be86350c7223bc31d88ed0aaa237c2ab887d1b921e94461853b06e60d9c448894b0096205400681429b9315141b9837100560272460c6370c7623042be4dc78c7218dc2d94dc58d1e1d1433e471d8ca61c72461c6370c7615f446186390c6a23bc31d88ed0aaa1cd446f48c38c7218d4477863b11da23040be855710f923061b88367117f158c0f340998136000c04c48758c7618e431a88c1118621d42aa88be9b87027c22448758a8a15041d086350c76230431c88c30aae00a443a4dc1861e18126dfc7450e851a0e32b86829b7b18ec31b85450a760dc41b381e7078e15f26ddc63b0c6e151429d857d0ac20f1a6dcc00d03d936de17982529b6b0b646a74db3884e1bbe00086ef0e2e19126d8c2f3023136be0ab811a9a3f15142a083a08e6b15142a080030741196e39a865a8fe7063c34dcd1f0d351fb613f8640866b129c21242ad866a0ab41aa431386260c2418287f286271fb4189880e9b5b08cc0c881b49b57019c03287b89b5308c40f546d58daa0e026c8c63b1b21250649e894106e9169e31d85a68f7b1ef403187c090a71b1c1aa482f90a6019c032882e90a7214c03188a09b4f0b641244da58cae1c3a6d1c19105493686328872c8deb1d1437a470b8caa1c2c295474d8e9e1d3233bc7370ced367662884a91895096e1aa8d9d04b51af63a286bc9b3f09741aa8d9d8d7a1d143634d9b892e1772342c7230d0936664d889af06e9365e16d8c7e9b2b14dc1d04d9385ba1eea6c8c41b0b4d363e1758933852a094a498c93312620dd24dfc239063e05ec0f349bd937a26fc1ba4d8d82ee03e42a083749b1705ec0db4d898e5e1afa6c3c31f04720dd2079c17701e5057e0b9815e9b0b12446c1c4190741270e4e089c306e91bae21386eb0ced1aa638b86a881f305dc07c4d8182e60d140af46df8dbe1bb26bfc6891afb1c0439e4d7b9a261b726bcc7230cc91876316861c826b18bc2718355026a1b1c3a2868e9aef1bb439cc7230e711be63a786f89aeb1a7c33cc7170cf1258e0fb81fb12c5358e6b1837e8db31c0436c4d3d875a34f40e04d73807207d40e04d559aaa000432186848c9b19343564d718d56192600086490c8d35be00381e69adb0eb469e8d248d4719343514d6b8d460e0c32686da8cc71cdc3314d6988da0372320c641031d359e2548d659a860eb26a4c2811a9235626b1c6d90e021a826b0c19b0319357e2288d5d8706109c6adc6d50dd71cdc37546df8e461b7a6acc2810491355e0188d55824a043a378c7010de1354e027894a9aa307dc0de4d4f884e092437887010d7135360fd818e8c831a6c32086b30491352e2a0853b001a11226a4c18f1a261aca330c7350cc1351e38b86b69a8b0eac6a1c0010dbe190e39186429a8301041d54d3f8c7218dc13585b29a7b1aac69dc7010dc534e601f83ac9a6f0f5c69ac3ad070634ce68e86dc9a6318e431a846b0b9d34be046807c9a5b09e40c74d2b88da0e32694c6430001349e68a81c09a4b00f40e04d238706348636a8d1f8c8218fe31f80009a3b1cdc36a46a78e461a9a68dc46d086534660fb8d179a1e063c68ac6a51a271cdc34d4d1187ae0e0a687c03d03ee0702686c1f7031d) (ReplayFast.packedGroup 6 0x221617782529103072c0c1487f87063474352487d830209423cbc15701ae1e5c03c46698c7618d433446d78dae0e0a43cc4a91abd21be30b85ee90d700fc3f3c4ad07591e5e6e583730a8a0dc43cb47238c7618e43f346d78dae1c4e30b87230e2616323ccc3730a8a0dc40ab80d50f3201e241ac8f5115a160c47846458c8a0002411c0411ad91d3e2298d228db31b641c1466d8c7218d403a866d0e9e156447448218bde35dc21348118aae156445247e7916621bc2ad88a28f9b055c06e47ab82ae04823d1c61714391ab635685ef0d861cfa3cccdcb0f2f007c04e46d58e6e1b523c9c5e50bc634f23bfc87f1102155443c474f8c7218d433688868e87185c2c6472d8c7618e445688ab0aaa2282388c15701011bfe6b881c08d8f1cdc38846bf9ad6063a34cca331a7e26da2a9c6390c6e15442a988848d27002c0f446918c6a180445885e7113d1a3e2c0879900ca20d2346c5870b0a01d233ec7930f4601a43bf466f8cd61e0403487968cd7019403388328cd32284472858311c119960a3864380e2000432186648cb305b405182b501d9195e28886288b8316242ab85c0873b0a5c129834501a90e6e1cd853f07391956194861089bf16bc277860e828705d40a14481838636a2156c3150c050896187862f044a0ab4240862f09be1812328c4450861193e386866e810f08bc20780868c0318d431b8639120201d42a285410c9e0e84300464f8c6a18dc31c890100ea15542ab88eb005222222b9c009013d05ee23680d6813f027c31d863702f615f4508417b8a8a05ea04fc37106ce027c2b981e68c03155447545f787420e1a2b9c1811b8d027e04f81db1421027e1b38371013e15cc0f644af86da0d9c13a8dc6890336fc363427384e62084408810b0fcd09ce139885102062362239c56f099d111e09883b48567195c34c4273820e0404434409f86e20d9c46081ec80eb18ec31a853b06e60d9c6e880751046050c002809f0a8a37440bdc53b02670f1c098c561079d027e31a863b0a8a0dc41b98dd1013a1eac04f83670a7601d441181430262003445f41318a7637441b383730c6a18ec03a882302860dc46dc409f8f4a374431d86370c6a224c2be8d5280eb374431a863b0a8a0dcc1b8836d06ce0d7c46180bf013e02746c687ab0f9a01d43d2804d121603844948273129d01d62a28dd100ea14ec1e3409f80ea37442a2853b013e0f1c3d2409f82da18dc31a863b11fe138c18a84810caa04cc6e8837106ce0144449809f000e07b204fcdd10c6a18ec0b6863711fe138c18a801108e623dc24086550266014444983b7013e1f3431c88fd090e0adc09880a111760acc46180bf0c560db41af88c10c0a34fc0bd87430c9e1cac2ec85bb055221d40cb8283050a2712159c6370c6a18ec47f84e3062a004423988f70902027c3e6863911fa121c15b8dc3026305b4223409f8902230c05f86370c6a18ec47f831509c605b431c88fd0a820dcc1b680f70166027c45d81310d22194435f82b2890301d446180bf0c7618d429d853306e60d7c07e816310d6040408188dd11f617dc267447380ea230c05f86370c6a18ec47f831509c618e447e862b0a8214ec299837306da0d7c240847301fa058c435810311f6133c26585e1084218043a386510dee10ec04f80a311bd11ce31a86390c7623f4240863711fe230c05f831509c605b42a0837306da19643e680f7013e04c46ee869080eb230c05f86370c6a18ec47f831509c618e447e854106e60db425780fd08e6004403a88f70cb21f3434980f68cb312040b682b70146111e0768dc5026101d6257863b0c6a01d447d84c501fa18dc47f831509c605b431585410a76377c22344738c7618d4257847311ee0dc41b6807511f613142a0853b1a3e21f40db84b1801a111a239c6350c7218ec47e837106be0d9c1b688c3017e36343e682b7090e15141b98dd1013a1eac0b6854101463764327867d11ce03b203ac8c3017e18d431d85410a660dcc1af868f0a42148c27d84ff09f223cc43588f902ce018403a807707da1eac45a8479044e16ec2398dd30e9e230c05f816d0c6a18e431d88fd0c5615041b9836d0022001404480f70cd61f3432882b70e5a1762239c63b0c6a1a3c27c88f9118602fc2a0853309f623cc1af837309fe21ac0b383ed08e6108431b88ff09c612bc07e83a30a46018403a87ab00ee22d411386690cb21bfc25885e1093a048c08f836711dd19a646180bf0c6e18d431d88ff062a138c0b6837106da0d9c1af86690d1a0224098801101c236343e6468f893a12bc091811f093a12bc07e88c3017e048c6e8863b0c6a1504299837306da0d7c2b5892f0236059c34980f70d1e1f3405088bb049621d406288f90c7218d42a285410a7614cc2b085d108f20fb44bac3cf07691a4e25780fd0c6e18d431d88ff062a138c0b6809f0262195634986550e9218dc31a863b1ba924be1b3835f11df15bc17c468f918602fc6e8863b0c6a15041b9836d01ee24a434787cc91bf03dc3e644af8746230c05f8dd10c7618d4299837306be058c435897511f6040c27f892f095e1f3406088750d1e028445d88df0ad6269a46fc6370c6a18ec47f836706be17842f388dd04960bea347c6350c7218ec47e82b7090e18dc47f831509c605b46e8862b0a8a0dcc1b881310d1e193c33e870501da)) (q (ReplayFast.packedGroup 6 0xd7c0b3854506e20db412782ab032a0e2406884090056026a204c63508121dfc45744098c6a1a3439140d18a8a150429d853312cd01d62f0835f06ce15cc17e84af0d22092c29d8533099205b403a80d107160e9639a85450a8226dc6de40d18a7614cc264854506e20d9c06880d300f2046c02b8143000a0272068c16d0a8214cc1b8836d08ea0a6c0688385074a002c00181ad0cd90e9631d86370a8a14ec1e38dbd0afa05f433640d182da15141b8838900fa1cd4011809c80eb05b42ae86350a8a150429d853308020e241c6807508ea0a6c3848735116222bc1e3809f0f4a0e9451940758ab2180403a86350c560a6406880d30e121f0c41b88b1112a22bc0b784870a12136438384090f2f36fc36646918bc214cc257835f06ce15cc17e807502da157431c86350a8a15040cc85d1049e1a4423a879908021c2444883890e6a1e5c3cd4691895e093c0b6863b0c6e151429d838b0e6a0f1c6de81810af915ce2578253095e15cc348825080b3016402d857c8f2f18ec31b85450a760f1c4df857c8d2306541b8836d02fe20546de45738ae627842f0816d0aba151429d853306da0d7c15589cb03ee1a4426784c91a5611b43cb84008ae712bc2ae85e102da14ec2998d310536132448e8690895f286404f800b0ae612ba2acc5590c7618e431a88349123156431c85450a66100438488ac8ea707dc3f9472d80820ea238ec19911211c261b8836d06ce0d7c4b189c303f207dc4af46698e3a1d4a2acc68d0c7618e431a88b30b0222da0b6ca030ac2228c50383d70a8215141cc855d0a6615841fd88a30cd221ec43985590e5a05b445385410a8a14cc45187090a7607e44b348a7834e34bc6de48a38aba28522acc5550d1a1562334c63b0c6a19a434688a30b02229a4d5c195135626ec4d681f70aa9376615f85dc82830c6c0a04dd589ca133a03bc0771b95374e10e8dd1843e08cc0cb4dcb869a05924b3c96512ce15226e2c4c70861370e690837e9a2f094412782cd04f2345a6e0c08100f608d404e4dbb83de22d26dcc3a10a6211d26d5c3d7075123c616b88f082b3056410980809b5311544724da581aa368e24780fa9b37180c6df88529b1b35c40df4d87995a354c6794d7d898e10ca6bbc2830491252618f823106e9251e4a4894706e935b66b881bc9ad709941714d5f8e4a1a7a6a9c26b04a1347e0a280ce943b10541c449c584d6093a4dbc007074124be22a892e934f0e3c225838a91eb23d437249a3833209e4124494f88962392497c28311c924a616b86a89217127421949019a8e191247fc2d71ab1110e221843091fb12742258432884b0eb436f842491f3046c0ba813b0a91199e33386aa91ef0a140c748f58c9a06f2479c6150bf10dee1eb837a91e30a0435446978d2e0d52477c1f5031d23ae16681188ab7170c2ad818c91d307d40de48e7872a0e02472c0e111c7033433c864491c3192435c824491bf055c03c42e385c6094246ec2bb05510ca627b83290285230e10288c18346065245fc34902cd22ee228845516e522d613c81989157112c1e8838c8f7b085c0ca4745808212a438782d70dda353c3538279038207bc0cc471780821c5a39bc70b0ea91cbe135871f85e6094236ac6d50c7d1c5e25482d7075a092435d86e48e1f12a4213468f87b20e0a2c3c5870d1d05b6439891c826b05b409a470d9b561ef2384c87313c119662418658855b18bc15647078c623702380c2c11b0d1b0e15d8da28c3318b430c461b8c5a186a2ecc6310bb117fe31785fe811705c404540ed82de03b2074c16f01d103ae0b780ea8c0b18bc30245fd8c5e17f2301c62f0c051676319859c8d2f1c3434b464b8d86192a35dc6c30d751a2e361868a8d131c04344467b8e0219ea32fc7010cbd1abe38f86ae8df71cbc37d46f78e5e1bda373c7450dcd1a1e38b86868ce71c5c339465d8e6e1972295c70f0a551c16384852a8e071c1c29546cd8e0a14aa365c7030a550d5636683548c7b1b2c1aa40018c7a0002325c64b0001054e0b58152811305c4044415582d6055232bc6350cad137e31b84de914b18e46cd46558c6e1952240c3190901021e0b880868da3002c6dd409d82f2027204bc179012d026e0bc809a827f05d409f414182ea05020b3c17302cd058e0b981628b4b18ec2d245a38c76168a2d0c63b0b4103ee0bb80fa81eb05dc07a40f782ee03da309c6370c25177e31c85de8c5318d431445dd8c7217722edc6390bb505860b9816082cb05cc0b246278c6a189a312c6350c49188e31a86228c4318d431046118c6e1842307c6370c1d183631b860c8d9f0d542958da50d9d1b1636283548d6f0d5436886ce8d5309240e086a90d6d22260ab807a8c8f1c04323888891430fdc1c6488980820002046c08d00f110161d686df084d0ffe22888888447101429883fe843b08741ad82228ccb00dc332489384160202444c4a71ab91b8e2f78d7d0dc5221e105819890e7158c508406f810601ba438c49d059a353a333c7010ccd217622b83828f5312ac213472390ba018c3d4437384f20b34129409986e615141b880988ab318ec39185590ab6155c47045598c7618e4478855911c521b60d0818c8e4b1c5c392473b8e2e1cea408c0b101ad1e6e2ab88728eff1e6c03288368aab18e42aa47238c7618e43bf45558e462044438855510d9) (q (ReplayFast.packedGroup 6 0x1a4a284c36b02e60d740bb80d50a12035a3f6c7ed005e00dc49647ed924e00c44ac469394661a4c4b3802f127906be0d7802c8d2715840058c2a875f1a4c02f42118896035a022c0490422150c0bc81730a8e20943f6802f128a27e4495839f008e248c1d780449247248c2628395121d011e49c8a24808b05e40ba80470f3e01144094923872a248a495c17902e624ac108882500921fb401789450f3227e41b5836f146d2096024892b04220dac0bc817306de00dc018892713f21e644128a37946e06be00381ae946f150c0bc854702ee0e640164825806224d44a1854306d605cc0ba854706de24240da839f03420e543f580ff104928ce0bc817300f527e60bc817313170fb403d494592da13144ac4939898a266a495c9dd006625023f6c36b06ca0dbc1ae8947098a24b21d7c3af00f51e8e3d18041007625823d1c9e5007225aa108ca05042200d401d89270016256a108c17902e6262c3d1821100f11e8e29a817902e6151c3d183fb00f51e8e4a2898b06d605e40b9817506ca0dbc1ae80790f4607bc3f68035007e27e449a8947125a05ec49581190f4a0b3449c49f982f205cc0ba805f038604644cc4945928a262a4ceca371465262e502804113b925162a3853d0ac60f123f6c1ef02e605d451789cf02f6262c58989450062267408c87a5059a1fb44fc4b13801626d20bdc17302ee05ea49cc7ed127128de0208033128928ce49b803513c928860bc817300f1259e2a185350a8e14f44b34a1d8cfe1b2250cc24b01a92856031895a942305e40bb819b002600b4484494186d60d941b7835d1282012600589ae808f05e40ba804700921dba503c2bd032d280e16082b9032d27ee18082e1055127de0ab87ab13df04644f3c4eb028527864e782851315275e127831704a511ee1ec8d2281d70adc24380eb1b9a022223bc47b0a5e11da4e5c0630676055226ec40d09ba1c0a4ddc2bb1b5926de4dd82531b020d140b28469136d26ee1a4882902ca26de289843293631244244838a935b14b429c840083bb07840ee830093570d2c28b85cd0c51137e19184de8c770e342cd85650c75268e44f8a1d0b4925de6c88a1d0b4d25c61c4838d09160e824b1c2370b26227c1c4495f8cb6006a4abc29f0331252e229842292930e841c541c5838a060a45bc8b712920f6c1ee8cb4929332ec1ec8cb6923b0d3c28f816491f313a430848f5882e027246dc17f0329232620c8d95079d231e1048300916f2c5c58983d7162922ce28c8dca884b129c21248b18f2e180a453c4f10285228e2448478913f106c2d2489d842e066244ac47101b522462538426879b104420043c9879a14e41e4487b891a177a43ac51b0c4d21ce16380d490a3038400e4405894e101241ac3db075920ae392871490530d24069851902cd205625685ee8fdf2654092897686e305cc0bb83708f4b05cc0ba82ef02311e8e0bc81730f311e6e17884cc8f33082c03c47938072192a3c5c19b071e00b23bfc4531ab91cd617c81188b2710542c982370b491c7628c81608e13347432e8d13070200740c6844b0e0f037c13c80da8e030d14289811702c51b4613f86ad8d36063234cc48d0bb91a4623a844501ed1a3618f831906c20d5c12882a88a53149429385290bca0ccc6cd466d88de10ba333c2c90bbd18ee28b834b0b9a1892165c49b059603ea31cc639009a01443c546398fde013c3b7463788e20e3231ac4e709da10c202cc059129118ae02c88f88a930164380437580b21522180c05906e90bfe17f83570601180625788668b7f040c4074573805e19222acc9010491155644e889f0bc6226a2a9c00b03d50326322867901911546285833f0d9d1516263811a8a831f3c4158107105114ee0f789a28a670b740e0450988e20a9a257c8d70202207a204c2d90d5102c605880da875312b416e882286e30a6406a43678c2e20821afc66700e106b6423883d018a1eea04fc5e310a1016e02d809c80b3016450840998c2e16fa02cc56300b215840d685e10ac201644f3809f0c7618e41b3835f0d3215442a689fb05f20b6446d40598ac601644d840758082239202cc6d102fa02641b883a907a2027c1c7805903de19b42a9807513c10ea604f838f07110dc61b88873013e0d9c1d4887b000635ba1d4c5610c7618dc2a2853b0afa0f1c04f800310f50e960208d3c86db0f4435f416d808205b204fc09f013106b62af8a3682db23d41d4409f813e05b40dc85610749027e2b1816d13de1cd404f416d90e6278443985e10c7618e41b8836d06ce0d7c50c8d991a7e27dc17c82d91192152c46340d1804601ea05dc6ad038101662b08058813707ec0c540598ac6016404cc55f144101662ae8059142901d6020879280b305b42a2855d0a66016420083a507110166257816d0c7618e431b86350a8a14ec02c807d00ea252c2e7829b070a02641e38dbd0afa34fc0be855513ae07dc4f740998aba0dc41b6800b000606b44d540758f4601d202cc54506e2016203ac54506e201d402cc0591b7a001c04e40598c7618dc02c40758bc20d7c1b3857305fa05b42ae84af00ea02642a0853b00f201f408b843308620e1404d8dc70892352c0048dbc8137150429d824b0176112469f871d0cd90266698835f0a8a14cc2008d2b02ce026c125819910ea0264204895f12e20a144ab409b8a66) (ReplayFast.packedGroup 6 0x4040bc8781060e0554044816902ea03b44138013045a0ad404582730512218c319840f065e0cb441f86fb0aae2192197c2b5045a004c1aa85050c9e1a0a144c17902e61e040b4854706de168c2c7859110b601fc419840b0cd60cbc48182888117055415a817902e604043c0822d00260c1c0b4854706de18b419985050d6e0d5409287570c9e022c291840f0c36218c2bf85a281db05cc063810102f21e040aa808902d205d41b2853d0bc203b41a882af056e0ac441f88651076038c431840f0df609cc38185bb0b96218428186190eaa1c2c11087058b56184a381c54306d6177237dc54306d617242ee40ed818e04040b9817501da0cbc1968333106620fc13985cd8322165c2e646c98c3e28ea2e6c53506de0d742e646c586ca14f4360c5f10c211736313856d043516462a3836f0b22168a076c0c7020205e40b9878101da0b5611785cc81db031c08085e102e60c1c044854302d21adc3a580ed10760b5443286670b56088433fc60310cd0b56063810102e6038c2a5886281db05a406381010bc20c1c364867f02aa028416a80ec8d07049404545e182e618cc2e6c0e310c50b560638173020205540bc8781002a215400885430a8e0e82063c15502f205cc0b4817506ca14f40bb87df0ee60cc4063881f0c260b542d585a90ffa02f440b83030562029448280e3103608bc6cf4505802608b450e80ec85ab05d416a40c782ea031c16ac81d02ea0dbc2a385a70a96206a143c2530b9a10ca063c5fb0112031c0d6c5f91475031e29a835d018e18a42b28624818f0c24317817302ea1f7c19881790ee6055404481690a8e0dbc0bb85bb0b92171c40080d901820abc4c8861f0b4615b440d8985045e0b5c36286c1050d022629a817302ea0d740bb85e10112189431382d50b92171c06c81ad0a0a0b740aa86fb0202206440080c70d051bee0b9817701b220fc43080c50d0715a44c2450582e605dc29e83650bc218440bc816902ea151c1b788490f3a235c40487c911a222f431784e3062a11fc28282af066e169c469822f081e1b3a0d6c5e10a6a0d7431285bb0c4e14f41b2861102e605a40bb849f0956129438286710b7e18bc39b81030d0606b4423847f0e061bec22c473782e605dc06c81750faa1ffc399c0c113191c160b981750e650b56044853d06ca1784308817302ea0b5438287338216041c2f387e48e0b178429a835d0c4a16ec313817902ea1a5c382868302061db4207840b1016163c40247058ce2121c15b853d06ca178430885bf0c5e129424f855582d2155235fc17902e61dec117884a8d2f05cc0ba884d020620322dfc17302ea16fa341c17902e61dec207840b1096163c421467182e605d40bb87b102061eea2aac70b0e62176216ac5e10a6a0d7404486250b7614f41b2861102f205cc0b4854706de05dc2d3869705aa21243ce88d70f922354469862f062a0adc243822f0aaa19c434186b7029a0524329c087024a03a216ac17902e605a416882d502aa040443288670f02194c431469782f205a40ba81771012207c40e87730f6a206c16882d50ca718bc15b8487045e1adc2aac7330bb1121640e810110c9088608084e310cd05560b9817502ee1efc08087b4811314f41b285e10c2205e40b981750a8e0dbc1398cbb0bc61e740448155045e11f20aac175101214f41b285e10c22235c271831502e62124285833f0c5a05a42a3836f02aa1adc3ab861d0b76088423ec5a711a508860b481770f9205e43ce854306d6103c36784870bba23520aac1731092142c19f81770f9205e43ce862d0a860dac0b482af056e0ac445e88d51172038c469840f0bba28dc2dd85cb119e1874468847d0e6d038e2a3836f0b4d022629e83650bc218440b9817504e632ec2f1880911ae138c18a88490a160cfc0bb87c902f21e74316853502d2151c1b7857f0b46234c2c1822f081e16042aa88cd0d2e08841fd840100c2121438286cb0d9e194c34a808901c60552242c47f090a23441c288c48d2f05dc3e481790f3a05cc424816906de0d7410d821f00c21a5c45e819110ee004c15a82898112194c31e42218a7a0d942f086111976178c2a3836f0afe168c469858102f21e7411785830c2e05cc42481751012235c27183150a160cfc0bb87c90c5a05a41ae86bf044206144e98877032222f406082af0d8a1b0414449d3845e0ad435b874b0c091afe2bf81790f3a151c1b785a311a608bc0ba8809062a05dc3e48173109205a403089f904161a5c45e8a271472274c32086bf13fa030c14e898c8d2f0304157869702a932ee0b981750bd2179430045e382e605d42f185bf8b7e213a478c1f711e132de15c82aa8fcf00fc16d84ad0fce185c3714cb585c2094220dc3a1083610642be494992ce2522474c03911d12c5e24a80fa962b082c0ca458b83f2162a589c0d30a32058a51bc2c50b5a177a512c0370c9526d601e864a933b0a8c44e4939807624e24b3c38b08260e321afc35f0381139e1328250878b017c27383c492730f6c6b2492d8dca0eb2495c51f0c49248e13585b6841f13142194201841e0804180469384a20ae412945f78a5e14c42fb40458a7a05d40b98535008a108434984cb099224ac491899c925705cc0ba89230016277402089b4875f05e40ba83650a8e14f41b783c5075d248e17a8118904b11541b346938766)))) (q (q (ReplayFast.packedGroup 6 0x544117833104e6142c11686190ea21d5c4de8dbf05120c1416787f103b627ca144c16902ea17fc35b881f056216ac3fe422d82e605d404480870abe054413987df066205540b482d119760b6c2d485ab102e1ff415880a504b506b60d6808683fb05cc0ba881b0202218a071c08701c606b446940e38a860dac2ee81790f3a103c0b9884902ea0224043855f02a209cc285832f0b7615742a7854d10ee23142b0856303fa187433480e283fb05cc0ba808904e614d42a3836f06ba160c2c0889b119a086c1fd8191070a17520d6c54706de15742d241518a6a0d740a7c55d0c4d0526044814911a90536044817302ea18020a5c4a91b6505260b98175090904d60b9817701ad04ae0bc81750f1e01343f8410982f205cc42d87a700c622a2071c22f0b39031e30b85c4813f0f6c0fc816c8117022c2f385e510d1022e04f8848810f021c044c17302ea04744cc408782e605d41b2853d0112022c063810b020e0424043857f01c609cc2b283330c22186c3f2875109b20c2409a40e38116031c0858107010e05d40b980e30fc20224364817502e6150c1b585dd0a961f8a043c08906ca14f40438613035a05d404580c7021605cc083853d06ca184c3f2830909b204240bc876501c61f842078633011205a409588b0826b36fc301412b82ea05cc0bb87ad08fe121c3ee822d0fc5021e08481750116031c085817902e6041c3b280e30fc2103c117863302ee1eb40448169010e1f9426c83090c061d24385848308fe121c3ed87dd0fc616b411687d304e60ac42944087821205d404580c7021605e40b981070eca038c3f0840f045e18cc0bb87ad02d20d9429e8611010e16ac2d787e30fb615b415b848709aa17c4385827306660d5416789ea810f14f41b28611021205d404580c7021605e40b981070eca038c3f0822f0c6605dc3d6808902d2151c1b7835d0fa60c0c15886c504e60ccc2b5856d06aa1adc32787570c36160c3e8821f00c2021c02183cb03d61f5c02785408213022c063810b02ea05cc083853506ba13e427e84a3094213ec3ee82730fb204ac063808b0216041c0b9817509fa09cc27d85950fb1031e2a3836f0b4e05cc063808b02121a5c096c54b109504ae31486270ad614d42a383fb08d628ba084c12b02e6031c0458175025a04d408484f909fa211c1168272825705cc063854706de18cc095413582e6031c0ba87d5011619c42a1836b090611fc4228847045a09cc07186bf029217742ef8a370b9616a441c883d0b7e0c3c05082b1067204d20a4c17302f21dec0ba87d50a8e14f4021804d079e2102096c17302f21dec2a3836f081e04aa084c08b02e605d406387d509b605a438586cd0e921bd4084412b8b4e212a084c08b02e605d406387d509b619c4044817302ea1f541b2853d055a213c30985a9108a03ae051843c818f022c338817902e605a40ba83650a7a05dc08184ff0eda031c139862d01c6202c20780eb0c22184c2b581090d2e16a42d588070ff602f426a8483014a1b344be86f5095210ea084c1750116040c071854b101503ae06380890359031e0ba808b0206151c1b780c70b4e202a063c0c702ea022c08186710112150c1b5817302ee04ac07581090d2e1bec11687ff01b203044c8861f0bb904262bf817902ea040c3b687f500c6103c1178633021213fc3388169090e04b438586cb0d621a540fe89cb0aae0304356412d82ea0d9429e84d90d82203a075c08b020605d429a835d01d504ae04581030a6a05d41ae859701d718a431385bb01d61a5c09584d90be2203a095c08b0ce2121c15b817902ea040c3b6840f0c6613fc2aa40eb82ea040c338817302ee1bec11687ff01b21cca063c17902ea022c081876d0ce205cc1a9833f029a052419d833704e61fd43ff85910df6202c34b840f01d6004c2e687e88117022c2a3836f08fa05dc04587c9018e235424382b7051205d440481790f3a05cc424836b02d20dbc117840f025a03a41868311024e04ac45c888d1b9e00440098d8b10ed04b60bb87c902f21e740b98849029a052419d833701d6226c45e8011002626ec43b40e98296103c11786cf06aa04a4096864f0d02021c0a380e8829708bc0a8814f02960d5432786810ca5031e144808b02ee1f240ba81790f3a05cc42480890a860cb406382b5055e0ac443b88bd1172038c37d88d304e6103c285866702ee1f240ba880902e621240b485ad0b56233c25784e1090622c2144c08b02e6212404481750c5a18bc48382730be212ba063c08b065e0cb406381770f9205d440481790f3a05cc42480890a860dac0b4835510a61a046df82d510ee004c32c88cf0512177a16ac08b065e0cb406381790f3a022407182d5081e234a197c173109205d419f833704e61bec45e432d82ea022c404817310920d9429e830d062a22e438284ae85ab05dc3e48175101205cc424854302d20d5442986811b7e199c14488cf09c2120c05186cf029603a2144c5a9095e138c30140c782f21e7411780e311a5022e044817902e605a40ba8155018e04041838781011614842938525090611fc243885f10c22194076822d04e60a2419682d50d6d0cb62a18173056a0ac4413883b0b5a199a144c54306d605cc3ab874b0c3216ec2ed85a90cfd08b62a1836b0b8e1772076c17302ea0cb4199883f0df609ca045c173018e) (q (ReplayFast.packedGroup 6 0x1fca2abc3db0aad160e01e8d711a1d160623888a08af70b5c254874508960e341e887171b76208a2bccd711ae515de13f88e08aeb07ec038455783f219921fac46b0719026e34d809a87cf0fd41f3837489a31344124455589521bcc372870f08960e341e88d388aa300c454944a58c9212922a0c3f7042e1ef4294849f893e01f2294c3f7042e1ef403e802b0711149e34381108a4b1bc4393452385ae343a290c27f1a99141e16d8c988a0b07dc32045038ba613fe1a5887489fb112c27dc283018d13e61ca80e10342007227bc1a103150c1e01f830689c700fc1ec8a25125913861ec8d3489bb0b640e04485807a121226dc6e51b55136628e816289ab00bc5714487890e17521e1c3c31ab6252a269c0310c9101b6331806c89a3044434486b8895f09e444e406b8cc601aa215c43f0855129635588e8894732545f782d7196512860cc82bb0329127e11d843c890f18542c6448585ae06fa241c293033111fe2298db488fb082c074443d832a066415d81b688770a0c6e4440f8546065a206c6bb0e7d102e0fb8d6c879f066c3de43cb869a058a1e1c45307010f062878dd4877f010401f8ae4877b0e3c1e8838886bf11b41c5422b891211220b5c16b04550d5614e8db686a714fc23c425b8782096a1a8c3eb08ca17da19ec19911ba065219dc3410686066219cc539135a25c219bc29110e6065a199c52d0a5e1122198c5390a7e1122197c1ab032d0cb62898160864f183c2be4315857a03da187c42f061e10ca189c3d70fcd0c461f2859f0c750c3e2728448861b046426741e587fa143c28a843283bf07940ef8300861318542e8430789520eaa182c20d03290c0e14c824e85ab0a6c12742d1859a0942167c03f0c950ade06f801c856b117c21742b1895200fc6a242af85de0942156c47107150a26229827385b612ac6a7425b87860dd2117c4cd010d08b60fb8d16845718b42a84227868227ea110c03b08f507f601c835e83a7123c34841d1807a23c20d9c209032906c60d98369036106b6177812082df0d1c361415586922c4a0a8c493146d053e1a7892a829b13dc32a4149832e06640d281a3118d04be193812d89de1842083c271030503ae269852d09a103a6151819881c70a7412740a189d2183a045c231043102260b782b110a5021e044808702f205cc0b4817502ee285c2af80a10116052431880e301d621243e4879d02a2121c139850b01d20c44186812f024e0c5444688b911ae16bc2bd88cf1196377426e40e9811605cc075884902ea0224043855f02a209cc19f80a1029205dc3e482b702f21e74071863102d203a4446822b009603b631e86af03a503a604580eb02d202240b9884902f21e7407181770f9202840a48631056e05d4043855f02a209cc19f848701d2234c28585770af2053446584e30c0a10343cb40eb81c6028404581490c62021c2af808902f205cc0b481750a8e0dbc0aa8101060e0adc3c0815104e60ccc2a581fd01d6053465d8221055a1d043a585a50e9a1adc2bf82270c3620cc283859310b503ae044808b02d2021c050814901c60c1c0aa82b702f205cc080878102ea157c0a882730666152c0fe86310aea15dc42c854100be013411589530c7a0b7435781d081c705d4044808b101202840a4854706de038c2a585a503f9038e2ae80868117021c2af80890a6a05cc0ba835d0116038c2f4814f04e5022e043855f143e05cc0ba808b0faa13fc0bc876d011219c40508697090e18c40b484ad093e03ac401840d0d9a1b9c1de40eb8112127c0b9817501161f5427f81790eda19c40508697090e18c4043816901d61cac3988dbf0e16103c40585750af216fc189860481d7022c044867101421a5c15b8487010e157c29a817302ea0d742ec85bb0a96189440582730aea178a045c0890ce2028434b84870c62021c0bc817302d2040c26d877b011616fc07184ad094a03ac4208575025903ae206804d0d9a1b9c1df40e3810e157c50f408b82e605e404481030ef6136c33880a10d2e0adc2438631010e157c29a816902ea151c1b7835d062a18143a087470e92152c3a68da1109617642d285bb0afe1894139808b09fa186c385833d081620b42c988428143021c50b855f011205cc0ba80e301da19c4083810309b6054413981ad0b7e178c18a85fd0e8e362437b80a1108a120c07540a182e616b441c80a1056209720d6c17302ea0224043855f01da041c081867102ee16a42d580bd108a028c0d64107811203b433880870abe05cc0ba817702a209cc08385a90b5602f440387fb014a06b64c084ad0ac225f2083c17302ea1f5419f84ff0a860dac2df85e309b206b42fe40ed810e157c044854306d605cc0ba81070216054413985e909fa0ccc07687e5061217fc0d6c7410e9a18642dd85dc81db05cc0bb81750f5a16a42d580bd0fb61f4c052898081c7150c1b585dd0112038c0d681fd0c6605540438a170abe05e40b9816902ea08b408083070f0203b4117815104e60a2465d82db0b5216ac42f883b01460ac412d428982e605d404480870abe04040a8827301da0c1c2dd815502d20a240a682210c0a1d043a5874d0d6e18641578503107e172c430428982e605d40bb85a90b5602f442f80a3130108b650b85bb0112038c0d681fd0c660554043855f06d605e40b9817506ca0dbc1ae87730fbe) (ReplayFast.packedGroup 6 0x14d42a380c107f628cc3d1836f06ba086c0e5817902ea169404f85db145227544b7894d07b207d431445db813e0dbc1ae821b02f205d43e485db12ba249c0fb86298ff201343ca45db86de0d7410d817902ea05dc33781bd0ff21f043ca86a5009a34746898935128605b60c58a11071e0dfa04fc16d12d2027c51445a5939e12944b541098a6a0d9429e835d02110306060836506de176c2d286290aba07aa314c00b03d1176e06081e906ca0dbc2ed855313a9176e06081cb0bb6179e2ae83ae8aa715742a943af86ca0dbc1d781ea8bb712944f645bd82f205cc1fb807a8b4b05e40b9836f06ba086c03c896e8a8b14d41b2853d06ba179a205c17302ea0d941ae85450e69042617e84cf010d03060e580c106de0d742bf821b02f205cc03c87a312c2102c4ae40c186de07a41b281090181161e08c84ca8183030429a85470afe018420083f50a130d7429a817302ea0d9429e84c9010e046c17e41bb83760c360f4836506de04262af85528183151c2bf836f0212169406041bb8a6a05cc0ba83650a7a0d7417c830d010d042633785350a8e15fc03084010f460dbc1ae821b039605cc0bb817b01aa142413c858701ae112c12882cd0b7a04242ed82f3037635344e789d1094e27620ddc69d0d3e1a9c39281bb13e2031c4f945db8cde01843d185db031e1a7435381bb13ca27a425489968bb7273c4e884a9132916f629a853d09960bcc2644587830207a2060c35d0a6a15fc314866f0a8e0184200836f043607a42a1836b02e605dc15585870f8220c445788970182263c4c185bd050222b44c389c50bb519be1b5836506de0d74337458786d60d74155817902e60f6c2c38a3513c22262337c1f903f6270a084c17902e619bc08447c987ae0f6c4b441e986de0d940f381e9039628144ee804102f205cc0ba855f0aba18ac3e48a13093a046416681bf0d5634ec1d683d107b601ec4b247d1859a36323e4c5350a7a133c31542f58a6a05cc0ba853d0236046417a84c88bcf0bdc2f347bf88a636ca3c8c3f1043518ae04385430a6a05cc1b2854706ba18aa3bec79100d21df23dac53502f205cc2a3807900f6085c1fd462b8c560bf20b6c7b512de25740fb83d702d91ed61ec809f02da07d44ea47b1834a065a3d6c51508e91b06129835b06860e7436080ef036d1e9e3bf8199069a0c023cec26b0b691b0e1a286c28f2f14442194613886610c4244851508f118363068613096a13bc218478f88f20c3a3c0c5dd05aa0544135887b085d17762ee8699092610ba3bfc1970466066231dc1a904060652102c205032a08f431d476d863a1d5e30688f90e82184232bc6290cae145c21947558586093a247c48f092a10ba059c4950165027611d809c8ea72c0c58383d716011d4616e82d9177d1d3624484ef06e909d61a3834306b20d5c129827482c30d2406d81608b370c8c3074235846a166a152c19505491d2e0ec81c88b5315cc2d440b9849610c405c811e8e930c840a147478642229a3a0c44108611cae15e872a8e7700cc31f473783ee062a399c20311811cc647f803d12011bde3a186170ded085610a895689030774240472b891e220a059c0b301ed1c5e01b81108e171c2c38ac715095212ac66f471599d212b466a470b97de2f942538be28e0b1c145e38bc5094e2f0a382cd9d095a12ac621422b845610c2381c2950325097e12f828f049d1bee13581828df311bc14e80dc8def17bc39d87148cff07fc33f46f585361752375c253196e0942373c6dd0dbf1b1c3a146cd8dd6033a364c47708ea122c1c446c582321b0e1a482528cff068c33f44d980f2136403e41ed8ac607b233fc1d50cfd1b0614c81928d7f0bbc0e446bb85ce0bc43124237868e08dc180446188c203ec06a46b1872a370a357c2b9057e16ca183c70f0dbe0c1a34bcc8f03f6316a34ac4ab0a4d1a466bc806e831306240e5819b03051a0e0178aa489c300ec27043bf80760efa038c071093a0b340a281208b2f127409043118b2e1ef4188823d12ed0086010843c8d0312ac6d9467f91b6060a338c03f125119ae1f6838c8cd30a044774667850a23ba32cc5630aba321232ac2a104260662329cc97006a2ae2317c62d0c5e17aa327c4a707ae1dfa2cac4351a8e1cec12385950bd918f622a85a68c6712a469c45298a2e1882188c3f71142227410b85290712122c18883a08c6312ac16e81f90c3f185c05d461d83de14ca30dc41d0741103620685ee8c2b24046ac460585b23522301c03d05ae1782300c1f90a6517fe01b85fd8d3635322f8c2811a99149625380c70a4a109a2f4c0e10199179e26580868bcb00cc54945e384fe1d4a088c1470221178613f85588bbf07e40e0450584fe14122ecc0410b9f0b642ac450585b214122e6c4a705b20e9222dc6f908b5171e02083ac8af30b6401c8578845f0d7429e836505f608ba2dfc4a7127116b66ec85b48b570fb431b45a98d420632299c03d0a65169e01b81470b3f167c32245a384f20362252c0390949149e01b81470a4e1912281c5030b9d167e33c80ce861309e418442ed808200ec57e42b385661d5a097c5b5025e16ca100c30104020bb40e4459d850a063202cca0300b113fe2e985cf09fe0e322cbc3f7042e18ec44e42c58b6e16c416286988b2b17ec12a85b68b270b5c13f8d188b2317ec491458f84fe))) (q (ReplayFast.packedGroup 6 0xdc402689a906de0d74032821b02e605dc02580d504f2035c225804d0b7a03044d9406582e60db4025c04d12b6019c032836f06ba0dc410c853d0a8e010c1e3808b0a6a012c1fe839f08010136023808702e605d41b2835d06fa0dc4026437d800e05cc0ba80470236019c045836b06de0df40da818286fb0d94023808706ba0bdc0b98177143107964bd81251285019e023808702e60d740ba83650236375a032c047010e05cc0ba836506ba013608d82f6808f05e40b9836f06ba06ec1b88065008e01e43c8807a808f06ec1b88065009a10840bd84c3098a0d741b282fd04a609e402381e9008a1274033894512c225cc16e8069121a001400189551aaa249a034c3950da9019e02681bb03ca07a41b88065084205ec26184c506ba0d9417e825304f2011c1be84c506ba0d9426182fd04a609e4022817902e605dc32486d51a461a840c7818d11de01a4033891500321d6a1bec1e503d206ec026837100ca10840bd84c3098a0d741b282fd04a609e4023836f008a0dac0038003126205e40bb85a90f161b520f2c1e9037601341b88065084205ec26184c506ba0d9417e825304f2011c022895d138226540f289d886f7244c00389a883cb0b740f2822f9ae214ca0f2c17902e607943bd80691a4507960338d22808f278c0238969145a0b74117404d82e605dc108804d0016161c4dc404d83760dc402681e5008a12746d989e883cb05cc0bb80d504f20dac1b2836f06ba161c4b6894703ea063c2b986a0809b011424e8db313a1012e0bc817302ea013433e81e51116012c3fb41e580c6019c42b4065837614d40b981750a7a01942658db109910196502817b011606ec1b88045093a05cc2a3836f06ba05dc03289e306f6079410c896106fa08441d3437d82f205d41db804d00be24da1bdc35d06d60d940dd837106de270c0bd89e302db05cc0bb80d504f2035c22580c182f205cc03c816d00f501960dd837102f603041b7835d1442086c0328a3286db05e403c40c182f606ec0458371093a151c1b7835d03ca08644b280c1139a07a427040c182f612740bc817503ea03041b68d41076e013402f894286db1b743728d130c9a0c1647783731ae50306022849d07b20eb406086dc845f273404fc09f1ae507a62258134837727d40dd822f02f605cc0bb85e701aa0a8c13c817302ea07a4182899b11d609e4182899b0482102c4cd80611456108429a817902e6151c1ae870d093a011c26383fd145a18942b48a2906da185c39186f6860b00dc2ac830513c6018416682db010e28b424e84c3144615a43144305806e0b5c2ac41e9848205e40b9836506ba25a43cc89e30816266c17b82d7010e092424e86b90d1226cc00589431aae00344bd41bb845e05ec396817902e6179c0dd87b5076601ea0ddc17302ee08bc06a82790e5a04d4225817b008a06ec26281e90b461b520f4c007120216620ddc22f0e5a04d4225804502f606ec0f485a31a420dea0f4c007075e256a0ddc22f02f606ec2d18007135d06ee2f3822f02f6151c2a18399048214f44a08043078e0df40f4817d060a06ea0f4c56903d10df60bc81750c72204c3cf804b111d0dee1be896b06f625ba396c35d06ca0904043870d05f615b417b437d86da0df2386c17302ea046a1d3c3d90d1e34cc1d345e7845e09041b5817306ba05dc09a80d508de0a9a2ccc249059a021c261836b06ca0dbc1ae89bd05b6264a1d7c36d1a4506be1b5817906de05dc0d7422f941205cc0bb80d501ae112c13c824102e605d4117811910e2046a117c3af045d161e24e80451b65154e48082468a8b09e406a450982f205d404181250ed50ebe2b6856b0a8908be29a822e873f14d40b981750a7a05ec1cf870d02350e7e2b28108861b14d40b981750a7a161c04340658a6a05e40b9854707fa166403c404f82e605dc1cf404d82f205cc186804d009e01443bc80690f11013e0bc817302ea1da40348764809b05cc0ba804f00ca01343e7430d861a01341d7430d82f205d43c680510ee1022e2f381e901160c3429a854707f628cc1b7835d043e05f40ca430d861a142423581e9000e150c4a4430d82f205cc0ba8553061a042403d811b07a212740228d6502e605d42a9830d0212046c022849d02320b34045817900f207bc3da85bd13ca28d466f861f1461142618685088e1b15942644553811607a41b2836f06ba1c340ca8553043d1c360be81e88cdf0f6c0fc87428b47168c500462992d224e451445db8cba18fa2d2c36b06de06d21cfc29d01a9004e2a1836b02f205d42a3836f02ee06d41cf891f0ede1ecc00987ea8b470e5448c436d86da288c3e48a2886db0f641ee8a30813f3454477408b8116027c0bc817300f2166403d416d83de0db2060c17302ee34746898383031e112c2d1408b811625ac4ee89cf03ea1e8c0e581bd011625ac4ee89cf03ea07a43528d130316001c0d089208117277406085350a8e0ff41ae808b0f4607a40b6896483c705cc0ba811882db072c0b683d9094a27320b6c1e302da350c396416d875e05dc0b9870d0396002c0268935128623a40fa86a51a3a344c0b643af82e605d43fc80630fb1078e0bc879503ea272204fc0c103d214d41b5817906ca151c1b7835d07f6086c51983af03c6027c4f289ed1386258449b87c903f61e5404180071229027e0f483af03c6) (q (ReplayFast.packedGroup 6 0xe92106c4170139080601884d483fb10ec6bb41e994da07961ca8ca482a70b4c28582d705b2054c159861883c70f94080416182c205920efc6ab0d12043a0eec6e907bd070e2638db701721c7a058c2a308de02c433641bb8a1e17da030c0d701ba125403041af82ae035a0d5c11b06360be20cfc04100662ad20cec5130a3210ca0c5c27f031e35d4067417b8a3e0d3c2b685690c4d00a61c581970052252424b85d282f30f6c37383ac82ef03bc06b40bb85ba02ea0bac1a9035603fa0b9c42f078210ca02cc1f503f9004e009805882db004c3a6416b802608da0b4c0130901052600987a6826b004c100413380260f9a095c01304b504a600981de824f004c0a441098026089a082c01303b9040e00985488203004c1ba40ff80260c02072c29d04a503060ad8dc08147055c3e6808781ae018615e80fa80bf192435c8d76809f11ac6be404d85b21bfa021c6450ce6029a009c53d0a8e004c4a0804302650126028810e8027004c2af8a0c808f160c0fb863f059a344c022cd2d04a50056256852680270054026801313ba1e94024893d0ade26640188a1f0a6a05e40b9853d140a133c2568087008e192c69486e50d0a0eb41d5810f07a2014403f81c302550056026817902ea06e400a893d00be18ac0e58044802b06e4026817902e600540848a0500c2013c4b2408b894e018e22a8db280c3013403040158026013400a896500c300cc37f81f9142615745064015806600544fc8a01037214d40bc817306de0d7403d807907a20fc40f78627043607043528d1d10ba0e0c50d844b0de901560198648809f1c3403d8079093a0f440f783a4808b01146c6404d8a6a14f4166808702e605d408c84cf1332287c16e856f13b9004e027801513ea004c4e4804d03c60b342f0404d82e605d4022811a80270154502804f009a004c0bc81730f3225941068a1307b600ec030401380aa28140bc804d02e61e644b2804f00260dac1ae806303320aa417a803b08d61c341c6849d00cf0f446b2406382f201340b9879912ca0154502803b009e28041ec80618e1a12746b240558ade0132029c6911a51013e026853506ca14f41ae82fb08e6021a026c36506ba0be40b98175023204242b08a0c8097192439e4047802626644b28527131100663508017806a192200ac989002706ec02781350896005c00a8013071e06ec02387a502f205cc0bb80d504f2012c4d28925005a000c0cd801912a1012e0258015009a24240058910809b004c1c781bb06e206ba025c17302ee06ec06a827900260e3c1b881af008e005c00a801303761e9448780310c921a84393855a803301340c6401783760dc41bd8015802606ec1b880470f4a00544ca80190096005a00cc1bb06e2006400a89a8809705ec1ca89cc803306ec1b880470f4a005400880130016003449a87ef00aa018200ac04703761e944cc8011002605cc0bb804b02f6035413c801700aa0184029801500321eda030c17902ea05dc3b380150f5d01560dd83710b49014e025817b002e05cc0bb81bb01aa09e4008837106d605e41b78019036a1dda00cc0ff0d59005e009804703761e9429a817902e605d429e8177002e00643ac875b020604043b0879b0ebd012e009804703761e9429a817902e605d429e81770096005c0cf8019033a1d643ad810302021d843af82f1099a1be435d87630a160cfc02989b3001600340f240538c5a004c0b483930722014c033897880a704a409386ce809700440dd837106d60dbc0da80130096014c32486a100aa0e544d940558a6a14f402381bb0f4a05e40b9877702ea1d9c080878305e2040c3c384cd02ee1d74006818d04f203642148785014625e2025c01302e605d40bb80150f5e1edc07f8055001600340f280ff009605b40318927024a255202ac9b3009605b450a4053808a05e40ba8767020a1e1a009c0130012030200dc5db0035013626986a0802706ec02387a502e605dc024801302f6035c225804d00a61fb44b689590c961bcc6d987a9093a25cc178808680a7022c009404d82e605dc0dd801301aa09e406b844b009e05ec02480470f4a01843f6804d133e26943258db30de61ca424e84230b86021c21a85d7049616d44d0404d8092011c0dd87a500c21fb40bb81730026035c225817b009a25fc6d9849d0956021c1788980809b012402381bb0f4a01843f6817302ee004c06b844b02f60dac1b2836f06ba01344a38db3095615b44a9404d831605cc0bb81bb01aa035c027817b008e1e9429a817902ea14f404181250eca1d643b7800101ca039c1c2865b0cc21dc400d805300aa101c114856f0996021c3b986bb0496135c3ba8509061605aa009c049009a06ec02387a51286266c4bd812503760dc40c58011009a004a0c5c0c10016000c48840c18182013450040c18376011c3d2817302ee05ec06b844b01161fb4060856f061903060dd804705e2282402381bb0f4a26643408a1e811705cc0bd804702f201e44fc81c70619019e00689ae809b06ec1b8804d00ce05cc0bb808b12ba00dc10886d48117019c0b981771466035c1e8844b1a4600c44a0404d83d20e0436d804d0376011c3d2808b12b6002c3f6864a81170e0436d8a2500cf06ec02387a51331019636d86a310d901360b981770a8a0302025c69b0315011e4a08047010e0d941ae870d05ee) (ReplayFast.packedGroup 6 0x3a415186370c72147403b475b889609e44724759894e35923aac03b0d471a8c6b2474d915622423a3c2d90e8701042ec8dbb0dfd1cde691873591fa3592010c79904162c5411d80208e5b0e3c36547238c120bf2221c4b508851c4e0f18204812b119422e81010d12080c04a807c8e1b023c1e546f994ae239459e46e38dc6171a026c1f7008201321cec39d05f91bde02086ef06690116166804489b7192c26d43ff87ae0ffa266c69b09991bd6389869c85a3095416846cb8d960e2a373c0d51166036a15bc0db03360ada36fc393020a1bea30cc619018d160e6c785828bd709441278493059a17ec2f545f5850e09422e0c19b032a065c0f782790b81126e23888951292126c2e9449584d627141288493068212542fa86090ac60bf2267c2c50862157c26746dd9ad603fa365c68907110dc623683711a351b161998dd48d8300cc47244cf89d2133a1ccc26b138a124c1cc8299073e0c7412846bb896a1d0233ec3d703ee19f2285c0410a161a8e4558db28cbf0634350865f0cf621444d385e88d2f0e54560469585b2154a288c5110ba90b4e28682d2835706ac0904317862e0be2348c0e1168d1a2622e81328b7316e4633451b8a361882340c515020105860b080d68cfb0e546b184f68ceb07e437f467180820702330c3970201195e6078b6f1a36302a07ac48f01e918e623880dc87df19ac1f68429076904b618e812c87c70f8c1f7415d88d2057403044d5898a0ed468d84d48c5b1244245842e810f021c06e462b950a03845b246298c2e1032283c6291902141c5ea46298c5618a416e8cb88c572f7c16c8bf082571174095462985b60b5c64c44bb8976040431a83b489ab0fb426a4625879610741c443c18bd20f0442846198e4e19ec2f4460d859a23ca18accb30c2e32b207bc3150eaa03da2fcc727018d12ae16e84ab104117de55981a1147914f616e8694897712ec29e44a3894617dc16e82d917b917de6cb8bd28bcf0a1447b8d5f0b89177e01c803d15c50d6e0fa84f683db0d1c1a0835b06ae07b40e441a38346069407f45d784da09422e1c199038e094a013c02709320e822decc6309ee29b22dccc73094e31a22dbc03f00762a220ffc1ff05be03fa2d7c411078d16a612882530dd60ae41ab82768b070a1c2c1432384a617e42b289aa85c7183419182e2835306a41b6426784ce32d205cc43104a6094408f80b90e8d16961ee887f06d5168e1ec83fe827f04fc27587408b3310bc12785b9057e172c2ee42c185760b04127455986b615622c3c17503290e961ed81f90749160e171824f051603fa1f7c3ef020115ce0d087368ab736ec6d34559847613622a4c2c7140d151e0cc84a1087a0d6c154454586b206da015c3cb0056186a2a1c8b51b4d121e13c848689db082407f429384fe13b2093c293024d137602084dc87f3150c1fc8afe8a871a5c0fa81f918d914f62598100892716cc2db84931bb1118623080dc819b03346ba818e892f0a8c06e43a786b60e9a14bc2970d810bde24b82f6873f0aec1cf40bb807a02ea0bcc03b02f1030629880c087330d641cc453585d21b12293c3930f0105a61a1816880b7106402d41bd808206f228fc2df09cd14661fb8388892b0c7424a4229892208a228bc5d30a2e1742285c0411ac914264b1819489db0a0c63841b1836e06c415d819883bf00f416b81df1a490fe61fc8b20883b122c20e810088b70a041418b8887f307dc584434580f60fe41a2434b88b61b2a1a2c3e9020105962898345022e05920a8c29d08de054210cc2d5053608620a8c24f085e05442e941378a1a11e429b84ce815f0a640ab833701aa04dc05782e901fe0db4101823b00f102be057824c826f04dc1708118854312a449c429385420a4c07f428784c609a407f4141898e371438f82f31b6e16bc2fc834b0aca0a1c32b411584da094415e84450ca202f4004811509d60502206c40d1aed13861b581f90dbe1a92059c2c30165135e11983470322086a021c0e10085135626283b507d60f842188433046e12242788100899b0a040c643cb80f60f2c03e44cb800e30ba261ca5903422ff202dc02300b512562fa88f889030a64239c24f043308641294447897614c42968446887712ec298852d0866158428a8974884727146ec879c84331dfc0cc8a030431045621481150179104e236840b80c210ba203c4ad075a0b3c37243fd8826107403d43f387161eb41c440ef81de03521f8cdaf0f560c6c0a143e781b60b2c2e941e387e6078a1f2c26d049d0f0632d8674876f09b404fc251049e0b3413c809e8767065c0ca827903de19c2130c261049d0ebe1a0834902310e9e10c834d02310e7e15581a301fd0e661ad829503690e4e14587b0872300ec3244385807620d2036c02f010601b431f4381806235521bec145089603721bdc46b06eb10cc1b8c42f071a259c28784e5136204021b7c39510a10db6101819286d700e42ef436587b20dfa1aec519041d0d3e140886c867f01e41068080846f046c11b811e861b11146e2430b80621912180c29903310bee11e82bb01fd0bde29f848d0716100a17ac35706c6087a178c50f08010b4e2458100857b1114217423f847a227a11ac23f04690ace66982d9190d096e2898164846f0d140b3422989da1064080422788ce10ca10cc317068603fa108c3d703ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1be1ed81fb0dea17c2016c03b0bfa32b2009c06f05da0dec1ba847308ba0a546ec8013005a09ac211800704a216cc1cc85f30dbe04b2016c06f05da004c0f183a303ce30ac1ba845d06e20dec13680f708e63764145829508ca158c09481d3099e1104080839707120f3420b84150afa00b4304817483a70dd4239882908ca11741b8837b0e82000c27881010712105c0e941e785da004c037837b04da078c239827906ea112c1b88c2b0abe158c0f38add174a2e3401d8749064e2e9a0f3c01305da30ac2af806f0ac60dec13681e315ea11cc13c837508960dc41bd803b0a8600ec1b88749040a0c9c0f34205992a299430c8b4883cf29fc4728b5e8027079c00380130abe0dc45d9806f05da079c0068473052a004c2af828b0a3e0b8c13c83750896139c1df8b3f11ca29520f3c0130abe004c03782ed05c61112009c06f05da11cc13c837508960dc410281e700260bb4037837117822bd42748ba2802708140f182ed00de11cc13c837508960dc41d1801303cf158c005800d000e2e8c11881b196b6239453d401386ea11cc414828b08ca0dc41bd814d036213c41c48401079a26b420a801283630dd4239882906f60a2c0a6829508ca11740d881e7071106c620083cd135a10540d8420583c60bb4037847305160a541d182050ae2147e33f851f01fd0816176806f040a11162738bc0846300d401d804115190816176806f03c60e8c1ba847310520dec145814d0ae1078e03782ed06ea1174239844503c6160c35d871283c715741bd847306ea11746ec828b052a078c134823083c71d5c07f85b1040a11040f1455991861b72222c55d00de0bb4239856904f20dd42258371088a0efc6158007001a2c8c5d18b5b09d2153e4728a5289cf0dc459884e91765111603782ed08e60dec1b88c2b05160a5446181090853139c07f42ed86e210a42af82ec8853111403782ed0646153c5c38c5d08522f322a7c56d05d90c8e191814085c705046be855f05c511162b282ec84db111415e845d07ca09b42d642ed86f6161c17686490e322bfc6358c5b0aba156224cc2ef055e07b437580b904ca279c29a41ed85de22140f686ea82c312640b0406f80de166c2a7858b8abe2c7a2a7c5650abe0dc4337856d000e2e7c01d80010cb60e4438c8ceb191a29dc1ed89390b1612742a6854f0ca221445ab466f8abe33b22cdc06f09fb157c615406f86f6166c0378b11164e2c7c2b18747161113ee297840080df0e4438c806f196232cc655855d0ac632b43378c7e80df00ec6948d7907221c9c2cd868d06e2001c27d84fd192a29fc678855d001633dc56783db03f201ba27ec3710e8e324c5c68c8d0aba0dd427e8c8e89f70e4439385630ad233c46778b9f09f633aa397c56319d91a36307862998661d1c604460f8ac630aa27dc4fb0b6f112c1ba459b86f6166c2d3c55f18d5166e6318371170a0a4c62d85878ac631aa191cd7d05c71cbc26382f305c60c8a193c32703f2112c48581788ab331cc638866f18d90a4e63982930bb113a61ba8473089609e42d3442998f6155c58243a7805e1dc21b9c2330ab10a5e1ac83a68413003414b416d8a5a05b20ffc20903fd0bde29782f6837714340dd42c9807e0b22190c0350b6d06b6256862881332e945d08099174d053617782af035a04642b18429029a0c8405a82c504ed0c9e1ed859b06e61382118c251063a124a0d8c1b105ea087c1188326836306540d8836304720c9a20dc1290c6a05b42be41e7883615c2094c68d0252079c118858682db13a40b6843088370e8429c860f032a06c411c83630835183e1d0853905ea087c118841b8c1e106a3c6cadf15b22394521474994f22d644728ba08b37031c415866e8a872dfc52e88e51685074e0e982510bae1d2408c41d3852a0a2c12582e10b6a05d40e9802c80270a542b8854304a2166c2be801302060652278c37508ca11742408397020212dc27884308a870a2c17081090c1e15f411c823103290ea643583a90dc207bc6a3854289e313c411b4741896e1d02156c2dd0029009e23882ad035e259c013478b807e359a024c049037d1e262ae8c2a8f0f15b460743f1898e371405bc0b707e11c26384863e8f0b12742548bc105e61eaa05bc0b71b5d0fc66d784f107e1197e13f865e8f07010402247818abe323234dc4710f99011634d80448ef700f40188aba8e3f11442298ba48cd300ec0178ac28c0f1a6c33442b9828a165a0e1c9ef024105066be84c702821c7c6db82f303860c8c15c82770c0e0b8a25ec3d70e6d096e68d846d097a10bc0b08061162e0d6412d47798d361672085c03702151dd66a68d7b0709042e0fa86430dfe042c6b2476587ae1dd43b2477787221a823bacd3b0c651dce1c883048aa300fc01b85508ee3020c1ca81a100351dbe2b08c2a80bb01746d7476b8ace2f5a36cc3dd0db20c12369c95f0da51da65c68521191d19d66db82f3117e0482321c03903ea190a1bec0390ce901661ee85a506fa01623b3c031006e2a2a022c1f7008a1bfa023c03d008d1d9635586a103ee0114687476383de01f23b0c649060b1a843558304813700dc04d475f806200f401b8a8c8ebb09e4436442b88ba10aa31cc1fb02f1151e02085e2859300d40208aa085770b240db408d962a221c10582bb0a8e0aa41a4808d03d914762a481b680ef) (ReplayFast.packedGroup 6 0x2e3430086a50d561c8406384d31539058617b801306be11b40b0841685ef0c9c2098ae7064e2c44009856b05ee0c9c1e683eb15be004c2b08013064e15bc16d875f00be2cca1fac61703f90fae009856b164d0f360058416872f15bc0094327802615bc193435f898a346a193c3cd064e0dc411b8b68864f03f41ae82f7079a004c2b3835f195a31fc1938cb286bf03f41e680130ace105c1cb846d02c3259c695835f000e0e841f58160872f2e341cb8ba0879b0dec1e6415f923a057c1a485d485ef11ac0098567082e0fd41c584ff12ce001c17b83a088330a1401c85fc87c3001c20b42378026083c00984d5098a1174232823709ea04041f0841907110f36009856708260f346498cf519620e5c5f643cd8026159c1ae8413079912d601780391541104e1d88012879b128c1e6803700be104a1e6cbd317de0f345ee4413882632b207cc54901f110b6017803915610d762b58013802610b207bc2db0c29004e00984b5002610ac1ae80f70026335c27085631911138620b8013013e09ac66d44d18072133e16c86490dfe1ae42ad435d86ba004c25ac37b19b912961c9855886bb0d74009842b8aba335a1aec01306ba03dc63380130b76105c239829519b60bc61c9851f000e15c41cc86de81ef105c178846d000e03da178c2f1085503de07b838c8857004c66d42f1882e004c00382f108962e6c005800d194e0a0c539866911ca2d4a178c38d1292259c178842a86bb004c2af8cd683f7068404d41e3806e078a061c9b70d860d742628d1b02cd02ce14280bf030a07ec30b8d4d0bce1a742258739086610bc24e85ef059a09442b780b3043a1f0c0618836882f1dbc20b449185ba0df2243c5290f2e1882224c1f5045d11160fc822e885b004c58d44178026309a20ac9b108590ec626a84c506ea10c423283b104520e22209cc7f09460df2193cb95094632c41938d2a879b0b6401c805e872f0b5c1be432787a21382175c2d906f909de3bf81970a8a374a12dc25b06820aac1b082fc84b7093c4eb827706b20bf20f5c4330d8a10ba07bc96709f62522027ca7d11ca2d72016c14705b612b42684013802600b41b88ade802700b405f80f704b6004c01f80410ada2b942638d7d08ca19d2009c25b0abe013c07b825b06f635ac05f8013030a15b419389c504d6002c12882eb05560e7c1b481eb0df50c9e009825b01ee0c9c2b6802d072d0c9e2b2825b809e03dc1bd825b0026061400680bf064e002c118432780161264190425b805a096c07b8013009e0c9c0b2c185017e2c8c4e2826b04f209441a082ab05821bec0ed8649030a05921cbcb35008a2c3a193c013030a013c07b80bf064733b4176c9c504d609441a082ab06c21d5c357425b86f6013c07b818903cf157467641898aba079a07bc02d009e03dc01a800b151d03de009802d009e03dc0168b1081ef02fc13f800d000e0dd4225878c80df00d4547402d86f601bc2af802d00de0c8c0c480f7009e004c193856d05da00ec12d4327936e11b468d80d7085e003425a8495060b123c22442ed8ada1dcc5c9425b808a2e420c4c06f0abe0622102c04517b1062601680f700de004c2b6820500760622102c01300de00b407b856d0409062664980450311081601d81e303130e441828c9c82cb1a841fc818e805b01bc2af80f7002600b40b28cf5040a2ed20b2c0f700260e443508cf50a4232c2016c0f700de004c0278165005a06242368d7d057a001c12d418987221a845ca85f1174100b607b806f00260a1405f8391005a1a84333856d0ed105960b280f70026062414082ed040a32b2176c281172905960098285031203de2b2806f86f603dc037804f00260034176826b000e09441938d1b02ca104a193c9c504d609441a0818505560d8435783270ead0bb6009804f00de003407b82ed072e0c9e1e68ba5174e2e84193856317190f3601d83cd19ea0f6c0fd80450bfa19946498279110a2fb21e6c28500760e442fe83050ac6323a1cbcba303120a14677418980760622176c46d085e0c3c248835e81ef0dec037804f0aba03dc0f3c9c504d6124c3b6825081ef01bc0098391060a15a4648406f802603dc0f3806f06e211ac5d081fb07b600ec1c885fd0e32121a037c37100dd081601d8d291af217f41768279028a35a2037c0f7172a079c07b801317422e940378ba683cf03dc1b88b9506e203dc0098569174e15e45c640f786f6004c07b81e700760e443508397040a0a146584397802603dc0f38397050a330a1cbc03b002617f466042058bfa23bc32c41e78076004c027827f0bfa1b4400381a114f106262fe8cf281ef0dec009804f01ee15a46588c7f0eee199a07bc56907221a8413f803b0aee095407b810b801a001c1ba8b49129e299207bc1f503121292027caf5040a30b407b804f03ce05044db8013178210841bb83db021615b45b786571ad2127413c877481ef004c0f3804f02822f040a3803b1a5235e41768391040a0c142b68c12809f00ec009820503ce03dc235804f06e22f041cb8b7b144a0f6c0fd85fd0e36121a1cbc04f178200ec0a38d291af230b4176c03b07b615d207bcc191862004c1408205007603da102c56503cf0dec57a801300761e2461881e7093a346c61681e316e1079e61686391865078e14285fc83a715746104129806a2a2a07bc5fd1859)) (q (ReplayFast.packedGroup 6 0x17c066416591ee191c35040cd83ee32c404d88f71a2603345f1803d0c7d0336020863e8167017c63f40998056318c02fc05f1742017c5d280b300be033404c8b8d03ee2e7c2af8605177502661408161171a07dc5cf855f173602645d340cd80be00ac5c240b380be2e940158b85171a07445b4405f8056017c6798c8f016633d40b0845b019a33642ec8cf6819b05840b240b399ea323c636873117d1017e015805f03fa03340598c6f0a0a151c685856b19b902ce009828318de14140fb8547031e190434f82cd1a8e1c94059822907da1354619820f0712001c22e8d82816715ac0598c4683fb017c01580cd03fa31bc2c9850517f107f62b58c6f0b260872066cc9100bf00ac02f81fd019a0584114c10b0a0a151c66f41618e82004c26284d5045e1b2c6c2843082170a4c63340cd81fa35f418681610ad6112c2af810b18e209fc0fb85470c560332085c283021501d66338a6100ea2d120fec1fd045231c42c9850517f508a611485930a0a2fba114cbcb05ae31ac6bb86b50e7215846338c730c2e20520fec1fd0b4d08762a38be283fb164c2af8be683f7001c5fe405f8056017c3a080cf00260dd4365844b08ba1194344841d07420ff403e814503de062c62d41618e8208ba067c0071811017e02f809b80260fb433584650c4a12cc22083b509e60b1202fc781192605845e9402b802600ac1f6866b0ac20ec41c484650c4a12cc1da822909e60b14676402b80260c4402f8cad00260c4402f8cf500be004c1888ba10056004c188805f19e607ec141809b00260c443a083750d121b2c11b844b12e20ff40a280cf0cf219dc32286b30082369c68341fb8506026c33781659afa03f42af8741046e042e10e8c2a8187336402087488057004c188805f1742004c188805f0186323c0858d0517ee34241d983a907a20e341c4845d08ca00aa085c05f00260c44647816517d1030e00983110abe026c67a8cd70082030c5f9409b80260c4464740998082102202fc05f03f6026c085857f00262da45ca8ba7174a0ec430b8b9b16e2001c5d1874106ea1a24365844b08ba186c03e81ef09ba1a9436387210b12152c04c410b971a017e08581fb00be07f41d880131966329c6588617008230640068007169a29b407086450c921c9431f87190b821974657801d0e821cb20fecc7f021707ec02f83b105ee0034003810b03fa33f43a38cdc83fb0ec414183050c2e0b640fe840d0896127420a8948860b337c5af8a7f008216dc472410b9926002c1d8828319122adc01a810a85ef07ec6048c3118660b642db83f4845f08dc1ba405f81362f74117809b0ac207ec5f68be309462f4c020805e845f026c5f341fb83f608bc2af8caa845f1e0404d822f0abe33ba11bc46508ba004c33086ca845f15ac141855f1856001c10eccd700822f9c6be800d03c7112c5ab88e514ed02ce6be84c7023e002c006844b065202ca04dc1e3043a026c5c68b95174a004c16b803d17362e9c5b883a9095a001c1e8861f071a0e240f78236843b078c04d81fb8abe2e7a0f1c0fd00260fb4335845d08ca189429c84ba835b0b7425683808137004c04d81fb035a00f40f1821d197a33142568007045e35940f783d1071a0e2411bc07d08ba186a10ec2d719fa1d0c66e404b8c2e0b7401e804a840b00345af41fb9862078e0d6809b0afe078c01e80fd094632cc6538315009712b402585ee83c705940d6cc930136058607e84a3192a31fc0d68c888137058404d4165807a030a0b0c55f19de157c676801306ea119435d86890d961074655803d05060b5c06bc7630d51026e27e809b06ea001c2258a651692324c63f8c8901c20a0c01f88e281870b5c02f40b3850635dc30685c4813703f4009844306ea1a243658465083a0f2a009c41700260584061837b013611b41af80d681370e5c059809b002605842b3823715d22dac3b5803902ca1d845e74165813605840098567082e0dd4239844b04f2003400386f88167004c2b78165013608dc1028aeb02ca08dc102809b16da0d740b0837b0136004c2b38487018607ec0f18039179202cc5ec420586f60d740b08013082e158417641e383f6121c0f141fb97f62f6c20c8bd083c72f2c059820482cb026c1bd835d0026058420b856f06ea11cc209800b089609e4006800716d205945768aef15ae18645204165896a153c59d409b86f6004c0b080c3082e03f404d846d01af346c06b842f001a1254259830481370dec0098567013607ec0b2856f16190596009816106f6026c2b381fb082e0d740f18b0715c200f40b2832283f7004c2b7803706ba0dec0f1809b0026159c0fd8b89177211245c941fb8026159c1ae837b0136078c1f080370c921a8410e81fb18be327c53481a10b3908766848c7d0cce32820fdc3f9045d078e1bd809b002605842b384170ade0dd4239800b089609e400680070ebe1d2204dc0130ade058417b809b1612011c57f409b802615bc01b835d02c20bdc04d83e103c612440228b8a83c729340fd8b828137004c2b382f7043a00dc1ae8161082e003406183e101ea078c2228c5b0bfe0a1404d81a114d5078e0a3803703c607e402287b90d22298a0f1cc6103c6328a17bc01302c2105c2b7837508e6002c3af844b04f20034003878d082e004c0b0856f06ea0dec005856b08e609e422584e9174e) (q (ReplayFast.packedGroup 6 0x2c006812b02120a140b988a1086613145618c89019a33620b9c44b02622b0c5398b530d823222098c46508ba004c1f6809b097613141988430825715a42b78375173629cc66f8b5319b2112c0954109818e0064046800b01020034023804b030a029c098844b1746336c2b381088263004c219842f03d612cc1f7833102610426142825b16b6042401e8bea814f09ac17689c504a2124c1a087228103031c023804b011a002c2b6856b19122b0c5cd8a73006606843bc40478096061400c808d0016029c0068047093205840408b8d008a2e840c48ba281030064046800b001a012c0c28047093205840638081089610cc24e84b70376359406183d1061e18b41c34161808200d455b40c3885e10cc009826b087e094409981010e020ff41c3408180960a1400c808d0026002c053800d030a011c24c80c702c2030c28c8189071e2d6c04083c1006a17da061c2850746030c12d4161814e0064046800b001a012c0c280470932031c1d18a6514f60624149404780320234053804b030a011c0a6872e82130a144728108829b158c176410994fe28f45298a7909a617e2023c019011a0e8c053800b001a0534225804702110536219849503d504265d38b8d16d22a640d68b36808f0064046800b0592031c053800d0746012c14280810312096c02380c38342030a053c019011a002c2b682e3059200340538433093a1254187862d00ce0e1a023ca65008e294a053c08d0032002c171800d0ada0b24063804b030a112c03a8ba301030a140d840758032004c171856d04d627142b286bb04a20d040aa8689055602041b4821a80970064046804b00ea0034003810918ce029c2b78c5a814f0064046800b009601d4006800702122acc01980a68213004c1ba831103a211cc2258cdf173633645a98a7304f2186203ac0130ad60504633404b811a006402580750167170c054c393052a147a03ac04b011a15b40058ab3006a029a025c3a300260064046800b00960b8c03a8c5b033e029e639808d0032192439e8c6f031209ac05985ea80eb0e4c239873302120a54214404b818e0064046800b059200340258bcb1676294c0a68b688097023406380a70032002c16483a3015215740258b8508e60a541788ba28097023400c80c700160b24053800d015215740b0807500320234006837508e6112c13c825b00961d220b0ca7f16be31cc0a6c3750eb611ca054cb9f0026002c054831100eb01d462d40a9874615c2053c0130032002c1648141170a316c5e5807594c22acc1d186450ce600345a280e1024a02a4053843504aa10bc127844b04f201d20a0cd6b0726363c39980fe818f001c046c08d0ade031a09ec263049d031e09e8019011a15b40638375030a130c0688bc1184e05845b840d185de1bac34986c30299031e09e818500260064046856d000607b40638433085e05cc6ea8387033a0342063c019011a04f40c2800303da2f042b68569089630cc6138b71185a0b3c1428729018d04f61ba813d003202345fe80218026082c2e18b15004210f40aa82390d7d04f6046801917fa0dd400985c3162a0084117829502ea04f40aa412b850a1862046c789011a0a0c11b818502820b8400c83510136003c114820f02561352170c23718120064154cc2d0f06309a061c2850b3a030c350869f0cf61c942f480c716bd0a4e539878314f1011e0238a78828308dc00c856b02823024616816500890a0e00c826d185d04f625b82e1027a047a12dcc951692323c5c6861914c908de5fe84fd011a30bc00c801308e609e41ba844b062209b452c8c2d18662dc430c8b408453096c2d440958032004c239829505160dd43a08095043b04242fa402b802611cc14a837503fa078c29c816d005507f6009845d08ca1a24386810083c7080c1b9819481af004c06b837483a3004c1a883ed06ea0ec44b885390c49035e35d80950b050236615808d0032000c6048aa7006615740228c2c819b00cc022408d98562ff400c801306ea11cc2a0863b134608bc232828b052a14e420d402b850e11042cc4019811a32c4015808d0ade329c009802b01ae0234066800b18c6001c5ca8abf14da0a1400c4161807e1de200cc01910d9035e60c808d8056035c0468161174a15bc2b18d030016001c56a803504fe18fc689886d150d058606b8c30811b035c009802b011a0334638408d81ae004c015808d1805035e01580d70ac62e7a06bc02b0ac6035a085caa7006a309a06bc0d7185633b40858cd70137058404d410b8502002c563800d000e00d40f18374811b033404640d78056158c009802b185631ac066c20b162a221c00384a105520cec1a4874b067d02ce636861718e5017e294851b071900ae02f802b0aba32aa015c05f01660334085802b03a22e942b38baf0502004c450845d0a320fdc0208b7d1776001c16c861b01ad074601580b30026017c450844b0ace0fdc0c580410855062e13f858f0c8a07bc33c8d1f01010596020803d17c500ae085802b18dd042e06680b30026017c4508465089614641fb802b0aba042c0b28741083a01f403d81ef028a062c5cf41658056017c05980cd0aba042c5cf860317cd042e2b3810b170903362b2805e8167017c04cc55d1919017e02f8b9500be32b402f80b3013231fc65781f702c2329c0b28cb08167017c65780b30132) (ReplayFast.packedGroup 6 0x7e4027426d811a0134136827f182e086460a847304f20a64292845516dd09fe0f683a30e0a142a0a5c455029509b6046804d043203dc1368c1716de305422a852504ef09e4239426d83da0104131c067186504ce1c680c10d9103de07b829902ae04cc0cb425b8bbe2e0456e8b670c622dfa0f1c2990602374c19d82750499055614c8277060102ee10c805b189630346248bc10e0a0b7430b80bb104a07bc1808b7480b7086433583ed071211cc245829902aa11d40f1898b0a1a016c1da423d843219ac1f68389008e11cc2458023053211d4260815b0182015c08d42378a62058a06bc4a901ad08be284823d134508a62548380844b19243508572809b13f4026421b80263092108cd571afe21ba026c60f00990806253875515e90136100808d183230cc604804d17f9083e253875484033064314808c83fb010403341fb82ae02b41fe84b905a507b60e88c2482e70d640b941038416221415786bf052a040c58a41df800611bc3368157001201820e8c60f00b106b639a8220825300ec094417594962a5c01a86b082e70da4146817481fb1d9c1008a9e80cb30b40328059185230640d68c2707ae15b4619864f07fe2dc4618829d110a03f204ac6b90e7a092418485ee80cb019402c8c290ade309c327856d186501960b9876f18522dc4613806515ea0254619856d00b1025601d83d70eb230a2032c0590ada016461383d71866129c6ae844b00ca2f0416d803f0c6610943708595185d019623e8bfd0f9a09e4032800303a2309a032ca5900ca02520e8c10b1ac906ee29b852f099106c63bf851d0dcd014e0178052835b15bc02c417380b215b402c8c33186230a41ff812b8ade309a068c3d70eb102de6148c33025630c40688bc080b330b402c8c0880bb017405b402588de0a8c20780250161039621f82b4815b055c3d58daf01ca0c6c17c800f068202b406a410f8c2e12b40874059811a05cc02c419f893a01b20b9c041097904ee21888a3086504c626284310866122423c8515088d009601280da81cb055c3d58daf0636015c17c834300f102de262806d816e10c202ec157098a046c02e813b041e0ed422f83e280b330b46148059011a2dc4327817880b330a4604819f011a01b40b9805917821d945fe405980da02340cf817301ca2bd402c813082e70f5c10c8173178221e46184173843204ac0b9419f981202340cf83d718322ff40fb81ac833f067c07481ef011a0f5c60c81ad8b9a05e20cfc08d07ae0104095840502f313f46194175850e093a0b9c299185e093c131826904a60b3417485a502ea03fc1b68af48267009406a406d985a3024046806d00820f5c614874f16e101b604683d7185201b407e413197fa04ac36c406d811a04c457a80410722192c31f86ab0dca198c036413194b20104098867d17f903965fe8c2902660d540728c33059a129c1084133985201041eb813302561e1469b413182ae0f5c098416d85460adc207414d80660f740fc805282672ff461981f7026504f619f8194826704ac36b8c308263348c2258497025730a42288c30816302c4084404989520104185864905621a1c3558048822b11bc219401980820f5c00c4109854611bc1f34059853a03941aa82cd0212084402c84a715f5043e16e86e281ef02bc07b410995e2301425383a481fb1e2c5e040f78532055c3e683371b4903c616c86170dc5035e09281de81a3185c25540c7851e04f2061c115057a0f94002872a814f00e43b0409b889601a204ac37f072a2962046c76f184d0206368834a80f708942f64077894e185c1b388ab0dc501c66718b9d19ce160458e406d80820e141ed81f900e20daa028c03500da0ae46b2404b82ae0cfa016c2e50391007e0038c19000e309c028802d00ee012c003804100260614614807b18660b642f08b71004e007c618844b050223b203dcc330af22bd203bc00709f900b601680071781014602881fa80eb1aac35c855b09b9019e25386a280a3001c0258c2b0abe1d1c619404b800e012a027c4a702f1011e0098889071a01ec0ad86c8805b00b40038c26805b001c60c8007008e00b402788a10ad2112c38786ed0d4e1a14254803f060e302416b8485021e01440018aa6809f183c023804f181215543268c2d0a462ff2027c57b0097183c6044047800e00aa016c007002613f438a8047005a2bd45128554805b00fc0098ce9163a32a463480f719ce00b45ce80670c6d00b601f827f0059011e00984fd0e2a03f46198c2918322bd416d857b0aaa3024345871716e201dc2b48c31185a0f6c3f3402b802630a200fc157035e1f34078801f054e0d1c03c40219baa055c03040199a86171a009c37106f6004c0238cf8802700641368075002615b41ba802b0042003c06881fd0a7211040b682c480570064009856d013602040a6401380ea026c00c826d008e004c015800b04d6271412882790682020402582ab0e820afc3ce843f02660304061844b19263374020804e810309ac12889c50682004c18880d705e100ae04d8019008e00ac6388c9319ba01040228cf50aba33ba015c075003209b4015800e809f013c5d2402b803202540154075800e011c618404b8032029c00980190282125403a8432808f012c0468047018e0204006812b021205cc5cd8131041d05ce00c804b008e031c040808d0026)))) (q (q (ReplayFast.packedGroup 6 0x192045c0070009016e04a80048047008c002403795ea00ac614805b006d018e28684c880b7016c0318c2480ef157c629406389fa183c617806300ee30cc6048579183101de03b804d014e304a03bc3b71811018e2b4856500ee159c6068c4b00c61d842bc8c1c80ef159c031826280770f6c0fa803b06fa151c1c886070c861c640a9858c80d71c740af405b805630a4046805b019230ca031c0390076303201bcbfd000b0014614802b821e086a002c02b04322bd46188421000a018c01b85651866168c61340378842018c00280370ad230cc6138c2503fa3022031c567000900de2b2800595ea30b40028c29185a00ac01b804d0012183c27e8155011500de01580370ade01ac0318c2880d705540154063985a30c42b7804d001201ac0318b7080d700e43414063809a018c324849d0d5630240fc81c1059a09d408f8279016a093201bc02b00d62f0403b8c4f188600dc2408b76806f0f6c01b84070aae1e1c6284077805601dc14c83010362065a03bc06b178200dc015807716f631540a58c4480ef2f04077827700ed03be1508c4880ef18f41508b7480d700ac035807701dd01ae616804d001203f42b78c0903f204ac5e28b77155a296c0a3808300d618fa095c12b0ad6096a095c56b178214f46194129897e22fa03bc299060201dc12986e70a9207fa091c51302cd03be015815506020a6419782f503c60524077402b983200ac57a410f8f120742015c4fd00560744619856909a23022086c3dd191d042e2b58ace82070f6401d81ac81f315bc2b08c8c81d300bc55d40c980760f643ac40438246010a05dc45300d101d62568d568057309460c807509fa05e4064802b001202ec2b480e915e62bdc056c2d9008202b2074c02b041e134460640bb809a02ec62240c980ea159c05ec00900ad01d60bc80bd0ace00ac2b48075041e2aac07c8c0c817b05e406480e880eb2bcc03a8af6815b02f40564075825202f403a40e981d22be45578c1301f300bc26740e995ea0bac60440c982f204ac100802a817b129c69d86f10e9a0eb205dcc57041e2be205bc0410bc902be0178083003502b635c86ab0a7619c204ec56903a10016002804c812b30ac2ae8023002607b2032c04d1875017e0ab8118804713f4011405b8aca074202bc04d1859008e011802b004602b42ae8c4c808f082c26c820d013a08dc44940238046011c143805b01d6040c5e08057001200fc10c854100be01946188c09186603246164065808e0a1c02d85410206008c05d8c44807f00fc3bd40478046015c0328009008e025461940478ade19ac2258c19178230240238c3280cb008c0578c3300ca04cc44e899d0ace09e43828bc1016e0a2460540b7978202dc14980e908a615745bc40b7986a307423f8b74815f15a40994065804630cc17f80af180e30546058bbd08a201942578272815f008c6198751015e03ac38280b7113a2f0413c80bd052603e43a38c2281f31144074c74503a502f61468c34816f019460d8c3b187e185c1b381fb11b2112c0a78623053e0372057c0230ace309405b8c2c804730a40118057050e016c00480af0432022e6138b71186230cc085808a8047008c015810f004600ac0118c1f00460a146288c0f0e8e310a056c065186d008e3078022812b309c0858066804702b4011809518fe32cc0fe8ca6812b008c3148c268047015c05680050012008c60c8c330ac23044335844b07da0e242b082d9017a12742138db50de209e404a81970efe0aea05ec8c9076902b660c860f00ae00140ac8057015a05d4004849d00ae0304074823d042e227409e8279028a044c05e8255048a1ae407c8c0b00aa2aa207cc10d036d02f62b384c90a6e139407c80bc836f2dbc5c08a970066173a074c15701d105d602b800902b205d461d81d102eb085c0db8157027902b614e80ad1882302c3a38c34815b0a7402b8009047e19540d5814500ae02b40048065042e227413c827f07a205d4229810b0b3d0a760ac826d8ace30ec2b381d0847f02b40ac81b7042e08f60e88c3a83f715fc0328c41187e2dcc45d83f48183143c06041b783320cf41a4813c81d303a42078337040606da0acc57f026701946124057809a015c2b1856918a5040e13681030416221c58a84a1052a0dcc07f82df04a20c7c0e4410f8ad207b2064c4ad05ba185c087861f07a216140f7838911f608fc0ca407381c2032202bc28700ae00aa02dc23d00b5015e1438541009a315c609805703fa311202bc5410ac2314a023c7a904e61bb413c86a70c3a0662011c66b07da0e24245804702b2008c0fd8133067a11d402b80730982046a0fdc3ed071207ec3354287850e07b4149c55d18710a3e01f86488513019460b8c07113a267413c828916dd0a3660e8c4b18921144139417582ea2dd2143c78900c90a162b381ec85071144473427f8caa120c0cc849f0549043622986cc809b0134009857f03d90136026856d0afe0432026c57f09fa013213ac4550b3e0ae4031426d84160c02086c60f009901de177829904a501360268c28809f0494086404d981202340f6804f0082013403380451809013e0f6808d04da013410c81e3009e305c5798c1516de00ec1ed84550809013e02682190082013c0338c58809f01340f1804f08aa30cc03b8525059a09e4126819904ea374a027cadd1702) (q (ReplayFast.packedGroup 6 0x13142198159034f271413585cb0b6505de0058177000e069c09980810d6229920d3c177013105e60208d8c82bf002c0a9815e82ef002c0a9815f03ce01d20aac3e902a905662b08cec80eb0114679403d84ca32d2018c031007a158c5f34031807a15b40188075007902ae21a892280eb002c009800d15822d446678cd304d60c2c1288687059a01d42b78cc6806300f42b68007007a0034018856316ad00c60bc8031048205dc185863f0ce61a1c68e80ab089605646888075059a15a46c3418784d62c8a0bcc00b0ac62b1a0bbc09b0ade05c61ca8a7282b301a453f41258d2e28f201ec007007a2f4c01e8013190e00f4005800d0249026e018830b01361b52092cab700762d24532830b00d2026e339844b015500f601e815900162a8c0198beb02ee15945f4403d807a002c0098ac114e2134c350886d04f22714667403d82b20034092803d16b609ac116856516b100f601e86490c8a1a843398171013602aa0b8c00b15961d744e24125807a057c53d40ab824a10bc2198435093a02ac168838082b305645e98159001606140bc803102e22af20bcc1590c921a8464889c504d609e4128818d06820bf40cd8319020d05de0fb89c504d609e41288d0d059a349a0acc15900162a8c019815f17d505c64e2826b04a20d0417e836306c20c640da810682b300f4005800d008a34a4342815f02b22d6a0afc6490d422714135827904a20634166819b110236320accacb19f633cc16e80750ace336a0aac207046a01fa09bc14b002604dc0f5414b88620ccc077413b80261e3a095c22b0865035e1c188e7148604ec539403b956e00c45e94027800e006e00d8a6d00362994095801b004e004c51e8a71006615ac53984bd0aca29e2013c12b003629d40aa800d149228f40a58a710066159453c81f70bc600ec5278a43004e035c5294027947a00cc0c28157004e29f414086a9059a27dc1ab8361054e11820a5c14b02ab15ac539414b80661924355873b1a26192c36d89171236159453c84db1aa2344468683b90776073c0e6844d089e09f413d86ce8257006c51e8a6514fe00cc16c86ff03ee29dc2ae8a7881db054c04040a581be2252044c03d00662a8a040c161191101c60198aca803701c42b2801b030a2afc63f8cad0e7607dc68985bc8037006c0388781010215ac0a940818c921a842b280810abe33ac0fb818f050233ba040c6490d4215940c2855f01020fe42c7818f173e09e424d408181022e7c2f18cea810319243558ceb004e148c5f34071803601c463f801b00e232cc55f8081014a04aa040c0330c961bcc39d8d13002632a444880a5089632b4450835b162101c60388080810b0f6c0294081801a2d24646801319160ddc2b089df192a2adc4ed8c8902c2129c3ac864b0c9236cc28086f30dca1a8419a83ab086e10e41dc81a1069e0202038c071010a159c0768acf15920b642bc81f70a0a35245478a990b562b32042c15300263384678806719ad01c62b0800d02a601c45678a95127624fc16c808880e3054c03882250aba33dc0338cd880e3192435c801319d20b642bc80a50bc23564038401b810a006c6468ac700661924350857301cf15946754085803632ac00d80e7191a021401e803301d2054c5518acf00ba159c54c85051591021667882d90bc202145cf40e78036323400d8ccb158e03b42b380e681db33c401982d90dfe07dc67540e780661924670873d02be335c0198cf11416283c37b875902b210dc21c83d507a614aa00dc01b18fe2afc0198ca5001a2d3400086490cb61a840f281a100d213e4436801d08961c1c5ca40a58066089200dc55f00362adc0068acf152a24ec49f82d9011215840a940898dfe154c6c681f103e6095c12c80ec8037006c6438089006a05d2044c39503421b443848b8c803700cc00d86490d4206842b986d1011202142ae8cf6810b1924350834f034202141ca8708811315745d040858296334200dc0330c921a84000865b0c961cfc05283a301ce06841d386b100d221b42b983950da214042258279003600740b8808501be0f7c0bb86e902b20222073c5730ace3332052c0330c921a84000865b0c961cfc0aa815f03420e9c3588069069e13e44368573072a112c13c801b003a05c406f80e702ee14040428159014a07720bbc0db174d0296325873f0de60b640ac85530dfa029419a845882ab1924350864b0e7e332466381550566334c4ff84f710da129c2a9807b1b1905d607c8c8882b3192435c82d91b4e1bfc317815882bf00cc325873f0de600345aa8b5316be22443ac8379011105662a9827d04f607c412c86b682ab332466386f719a5052e32486b9001a0b646d385e1048e363437f827904aa072c0fb8183029611bc33680db058e2c5a044c0330c7e197432486b905b2369c31785530dfe363413e827b03e2061c0e7825d003a1af4044414b8026052c5d64153808200cc561414f8b42088c20f414b802615745d5413b87b20f6c66641398aa20c845f140c18f56055c02f8139099214340bb80c0826732241eb8c8e8257329c2b38cac80df0e8c334806e81d303a401c8033151d03a655b802f1611029e05380e881070e5404186d306c900fe01f82c917c503a611880e91615043e0d3839881fb004c1f940ef802604ea05bc359041102d60098612814f00e405b409583a2) (ReplayFast.packedGroup 6 0xf741ec8c78803b0014006808b000a037c16a80e3148a031456d80e1017e0e4c079801d16322cbc22b8477072a0e6c3e540e3803a2c6406280df011602fc0028393000211dc591800d01e6291c1ca8453078610d42da88a50f96038456c40df830e0012062c00515be05dc591401d800a000400e8cec814f25246dc80fc803b08641c9826b00321e742d989b109de12c200cc699114a0e2a000c019011600140548561036e06e40d8855d0016029c071819b148604a458c8395000219240bd8dc30daa196c35c88b7089600746d380df018a2c8406d80d88253022c2ae80050ac206dc0dc800b014e290c0d8827916362c64054839502f6370c2ec88b681c7157459181b70372162c054800502e6038c2b0800b014e00343a08129030609540b481a1032505a60028b230b16003405481730e82002c2ae81b70372038c094818304aa15840538169034309e40d04169800a02a4591817300161d042c5800d0aba06dc0dc80e30252041c0a18183052e3742094c1e1020a050c1d78193069a05a40e140e3800a002c3a0800d06b20da41b081a504de087c17c81430306064c08c811f01c604a20dbc563161106c60098018819b0ce44b884010a5e1a044a44019800a157c00c800b0ac2033200ccb190abe00620d6c219034d00662b08b1d0aba158c58d8b2716422c242538018834f271408782950dbd06864708b10819b004c0668b1c831b06945018182819b2c9c58d84a700de1a8a054c18d15fe2c8c00280cd015227120c6c01b15e903362c580cd031700140bc89c504d6149c14a82510b6616d417e8609025905ce0038013163200340b98b11002605ec1cd80f50b162b645218adf15ce0e5407082db0f8e0bfc2b18b1e82e72c445738013163205ec00d8aff02e62c9458f855d164215841898b1a82f7162c5934179938a09ac65a829b052a01c408786de82ef0a644e24173800e02c2066c0cd15fd057e22b806881bb004c2b28d00813f035406e8da30586027a0acc8c3042a03fc148815882bb26ec19f40e38522038a0acc2150346065a0aacb1106ca329a098c71111ea237a095c395015d046e0268c00822f363c25240e3853e041206ccb9b171a293c05ec3d700821ac2052c01b1811007e00d8567006e312c28c856907ee22841c78c17089600d40208241003e297c31f81a10cba344c0c684cd0316007413c8c59014a2e0202bc01b1849012e617801b18dd00d600d8c19006300c400d8567017a006c2b3803500ae0f942eb8c2d154e09e4166804a80af159c02b40318062006c15440578036015a047c08f001d033600d8036817303ec16584630ba5024e0208176811f1d04049400380061d040ab840b08d2117c080808f0689024e0368157097e03940808093068902061ca809a806b006c61740318aba009a010c66d08de04540ae8020804f30ac00dc00b003615bc040401b801600c4066801f006a006c0068b568037006c2b1802719ad006e00580e30062007c00d40278016009c01880e3003e00d62b1801a804f002c0138035158d009e05c811b022e00c401386490d42038c00f800d10da0d3c13c8cef0c6e11c42b4856d0a061754165817b01b1046e0718031003e29da08bc0e30062007c05c8117006a28fc0d0865f1535045e0408a770ada004c0d086d11762019c5db40e380160332069c3d90db61b9434788fd0b8d03360668031004e03462b18cca819b033401880270ac6335a066c0cd0ac60202066c0cd0062009c0698ac7006a33ac068856d19e1034e0188569004d03366708ac70062009c01a8569018f12f467540b9806232aa04fc2c70305020601380318062157c018856b006215b4646815f19d901163e8887c806300c42b78045006209ac157800b0ac62714128827905ce0b7c03880e3018e03fc0ea86fb03360dcc09c86ac80e309ac12889c5092604b43088537084501163978031808a15840184045991a002c0388031000e271413c856700ea00cc39d80451a2621b453c40758ac22b1a038c08100e201d2040c5670061012e0fb8d0d0066349a018c04b192a002c6488c89010209ac0188c8b094e0944166864b0de61cfc04f83348097012c05c80cd00162b0a066c007138a29cc13c873b1a2621b205cc04b04d6094416689c504f2010431f8d8d1a26072c6b086fa813f10d42c885ec8097336c04f804b03fa33ea04fc04b19b601046678cfb01a2079c679404b99ca00c60058031013e012c157856304d633b204fc2f3098e02e2025c031007a002c009800d0256012c2628561086610c421d8757114e046c0698131034e0552025c12b0026045c643803102aa09ac12882e9000e00f40058013013e05640b9855d020a03fc37d823300962cac0668a9082b309ac018825105d20b3401e89c5002605641cf86fb039605e46634159806209ac12882e9138a09e4005825f020a1bec0cd818d1a2605620bbc03315a10566009873b1581045e0958031007a1d5c08b892302a9045e0958013022e321a0aac013199d045e018803d0016003445387570256004c67689c504d61d042d9843f04a2027c35784930ae2172c2e48535163210cc07f84bf022e0554080412b806200f40058013001a05dc26284310876229c08d80d302b204c2069c4c5086210cc2b3801300ba034c4e2812b066218d420183b482b300c401e85610eae))) (q (ReplayFast.packedGroup 6 0x45424e804718b6000c5e5802100160742010c2d717fa00340d04003802a11bc33681df00ba055c1f881af102200840c68007000500e601c8694802b012c02d800b0096017c00a8075008e15842af855d018e133c09987371911031e66f84bd19ed005603a801519ae011c646804b0ad603d200ac07500be031c1d1801519d903060238c8c80eb011c0768075006603e203ac075008e2ada03ac0750abe2b1a03ac0750096133c567407580ea054a02fc05f00262b04005805f00262aa400480950ace005461e40838406084c07f405f80be004c2af8cca80bf011c02f8013190d017e02580b10026334a025c05f00960304041856b0036011c0098c0b1882059c13640838182012c00d80828183012c2b08c6a814b01545594083808e159c02c404b8096050c00d821b0097020c0258015014a010404c84bd18d9029602380a5008e316a041c0a9184d017e02f8b9b008e2e34041805b001615ac5d38a9901630b6404ec0330165026600d81d081072e1400d8b7080bf2e8c5b8805f000e0e8c00a8ba1008e036202fc0131731000e0238059000600da01fc55d0016017c0408cab008e2f9c6468047007e006c16b80b318d5017e00680150aba002c06081590aca001c1b08271016217742da85b3025e0ca4096810700be066c66b8129158e29dc0418b1e811f363462d4081802a030c0a88099003605dc003800b168a2acc5308189011e0b8c0408bca8133016c035408f808e004c643803118c9000e001808e802b005406682e3013200c406b81790139035e06680990062035c5fe40cd885602643c480df019a001c0068041002618fc68e865d02022d345ca8a6d03d20dbc1e78154820310ac04c80cd0aba159402080f5899e33c206fc0130aba332a06ec03518c5035e002821709421ef444e80150aba030c10c8295043a18ec11c823b001e01f403c83e9016a044c1e240158856005404cc0470131005600a8789019a157444e87bd0aca09e406b8219021d035e65585d919e103363c480c1803602762ae8c6a802b1e2400d80470026030404e801518ce2f8c5948ba9192e03742b2814705ba001c0c582ff001a2a0407a80cd16c1005604e80c10f12011c00983bf01ae15742b2818b0a0e05cc08480df193200545ea40df800e00340098109008e141c17f80df01662f7a06fc0f50026040406f410980262eaa080c013028e1eec0708a8281bf2ce41568b6281af02743c4801301a7006c632409d8f12006c023809d01a6316c02385650316040c0b940d381821e2400d804718ce2c2c5f18b8f0aca051c003818b05fe003464d8a6701ea320c5a582db019b03843dd409d8f12006c0b2809d048205cc0668c6717c60b5c05940cd8c96034a059c6451a8e14ec37f409d8f12006c04e8bcb008e15742b2818b17c1027606087890036011c04e8c670aca001c0c582ff001a29bc07a8173172e32fc5a780e1028e364a04ec789008e02742b2818b02e6138c2568cb2813b1e2400d8aff136a034a04bc19d02c501be0188c0a80d72ff402380311811011e016801b013a00b400d821a805f004c066402d8e5e011c017802c808f06042c3806f0cfe061a017c1810b0e01bc33f88db04e213b2016c1b100de161c0c08563002602cc2b480070016053c33f802f0ade060c1cd81390bba04240938357020200b40e48199008e01ac0b982cd0b96025c1118121086612740098ccb00261914343864b0db6035c1bc873717c6044406f410180de161c0d881810272177409381930306158c0098569000e002c0a7867f0ade082c0e38191026a06dc08087410c1604fc19541b7844e119c2884139830201bc003814f0362064c07d85870cfe158c2b481830ada004c005802f0ade16d42d984410eae04b41ab81c90416064409a81390202070423480da830301bc0db81810371070632586db0252035c5cf845719dd06e60378587034a0714250413b8a6214fc09d41b78b0e01bc2b181a5030609bc67641b18166158c0d840b38b0e02cc03741b18ada07042b481b9036e06c46708cab039a161c105806f000e002c0178b9f125e33bc0938655162a00b402341cd8b0e082c0e0806f0cfe15a40d88007001611f40988cab17ce33c46778ac719d60b6c08f41c18ade335a0dccb1f19c233c42df8cea836f01bc0d9c00714ed0336066853f014d06c60a78b56831b123c187414f801a01ba09cc5170c4e174209ac3c9012e0e6c0a740c18e3a0cb4219406f80b6161a017c58700b6002c2c38007005e15bc09c820b0ac62c540be817f0392221c1a0804703460a8c18e80c0805f161c2b1806f026a15bc005802e826b19fc105802d031a04d2037c58700de05f458a406f83b2076c2b7802f80de2cb40178ad283432acc1c08b44832710fc2da848d085d061e0be81d7036603fa060c49319d902e605c80f281170024060408981161d4a01dc089007505ee2f1803481c70d64071416980362f020b3c505006905660ac805a8153006c633401d815200720aec00d0186008a04fc15d013d056e0118bfe8293004c652414380263192094c0131995049e33f8126805b075c01641238bb62142090c82f0efa1e8208fc4ad0421028626f80a1086103f60b3852d0285038e1ab83490291037e1ca8a50818b12fc0ad8120810b07e404240bf823e048c08c408b811631d41ed8c768117) (q (ReplayFast.packedGroup 6 0x72c0ca800f008207bc6b881bc80370d5c07181c2802f002c00b802b0016005c1c98105030600f40d1401787260034132805501fe1dfc14c824b0e66070c07e80be800b003c0018005003e1e4c36d80250192005a002c00f0082006c6598a7f159e238413c80048037003c001804100ce005e01c8ca8802b02b4007401380120054005800f0036004c166801701ba354c6374017801e0b642af8c728027003c2b0801301ba157c001800f0036319c559803318d231cc2dc80170e7a17b42fd86ef00360cd40558c6e802f02940074013801e008400d8ab30066023c00d8ab30ac2000c0078c670066271c63480170d721cf437f85530492157c63985b900f61bda004c003002602343c4800f006a074400f802305b200b403b8008805b003c1d1803500460b5c0b482d9059a074400f804102f60134018855f001e05ec0fb80350c7e344c0c78279050200b2018c003006e022c5c0402d806e2de434d8c308047003c020802303ee30b2011c6ff001f003c010c02d0036183a007c0031916003c00f8c090036316c01080cf14ca0e5405d8b8d0c7e1b5432e844b08a205b464940219812002c646856101d9003e0ba8c0900160584033800e803f000c02b815b0036319400f8ca50046333a00fc01f198e034c1208ccb0abe034465282b30042007c00580930dfe334c65280211b761762015c29505d20932013c26b04a208640d6810f0df60c642b58070804706b4665402181a2321a00fc5611995004e0118bfc801f1e0464a40098036007c62b4005832e066c0cc81ef00a60ef405740038006006c015400380060024635400380b6009c0018567007d000e00180090251000e0018021000a00240d980130012000c58f800f004200140a6800b158d009e0048cec8007003c01080030026016c0058031001233c42b58cd707ae1ac40d940038042009c02d800b0026003c0048cab158e000c16c803319de001c53b864900d21cf4225890b10dd009e010800f0056002c003800d043200245638a77004e2d5c1ca817701ee026c5fa4031808e00cc08580ec804f33bc53b8ac7173e00cc0af4021801200560138c6a80270024675400f8182002600a8009001e008400982190aba069c0e84021801e030c00a4013802a00ec00a800f138a011c2b08081008a1bec26b82c1000e00840188013036a08ec02583d100fa0222025c0150ac20024010803118ce010439b404580420054018856118ce01040e58045004200540188561001e020408d403b804200c45fe400f802a003c10c8058801f132c02e856100420054018805f18de0054025800f04ce00ec145826080bf15840108015006231bc02f806d001a30ba02fc0150abe011c14c830300be275c129848f05860bf405b80fa80bf00542af80470532275c1ce825280bb0174005805a80bb005402cc021006231ba010c55d00b2011c0108c5a80b300240e880150432011c0d38c908043006c0c2806b00290026004801b0026011c0378014801300840058013004215740048094804300540a180210746017402f806100ca057402c406580420e8c02e8015049e09442af8047052a0bf418e83030432124c0364061802a0c0c10c800d034e01b202fc0150026017c13482651879017e0a180210746005410c801300be069c0ae808100c9017e0238061137e017c02389bf002a0e4c082893306861c0a030c0150432017401083a300c20034240806d8abe04da030c0050abe0054050848108e6280c02f829501060bec07f80970afa08ec03f86350b5d017e00281951406020a02ec01500ba0a2c239405d802a00841d1804b007632d41348059802630f201dc0150096001407b8055043203fc041803b04a2016403c8091027901660ce870101dd00ee0ca80150096001402c82190496031407b8055008e004c4df82fb047601f401d855d07f500ee2af80130076104421784df0af9016607b821904a606a41b6823b067e01f438080b48097005402a84810095015617489328097157c00a8179007a00341c98219020a068c0c180a1029604ec25b83c70afa11cc0b58194804315840098015043230d40d38cfe802b008400a801301a6005410d402180b6011c0098015190e008400a81488043158400a800b00960084059404f801a05f404f4021802a004c2af8047056500562af804f0042016c00a800b00aa2b3c019855d0ac2031a02ac5610016054c267402594fe0e541b240158042016c02380150002002c074800714ca1ac42ae810c802b011c010805b0016001c5328395002a03b46e1855d02650056023804f0042016c0038a65001a159c647801500490086027802100b200dc00d800b15fe006c023842d0abe31cc62d8ab305b2015435586b9037e091c0e582550306066c003812b14c10086027805d0152006c637803f0042040c57f405d8aba074202cc5670041013e027855d1959013e2b08ca7008e15fc02c8007009e02f4536404f808e31fa025c0470026024c329403b8a620d4a012c0471921005600a800b008e009403684330076112c2b084bd02e21b52012c047093a158407684bd008e03b46948685002a03945618b5300d2112c2178061014605140278be28043011c02c8099000631ac2af8c73002a002c0238c5b18e231b455982d9001a15845a28c67023e0f5c5e5819f01e1000e04c8015004a) (ReplayFast.packedGroup 5 0x9001a000c0008ce100022d5c00780090026000400d8041002e001c0d98011000a007c0058cef081e0a8c05981a501720b5c06a80db17ce055c2258221163d002e00780410c961b6c1414005801e001c0d9801b002a33c40058ac7000a2c7c04280e6800b003c003801b0af62f9c00581b300221ccc0ab8131066e11840c8800519d9005e00480130002005c003c0071955005e00b800900260004007801b00822e7c0708645016619e416682d717ce00640cb819b02460e3c00e8db30bd2032c24e8243028a010c08e401d8896114c1c5801e8033003c00d804101c209e4471807308a6051400f85970d45005e00480010365001e0038a77001e009401180070432006c0208019003a005c00f401d8042006c1d18311028215c200cc00f0432006c020801d004e007c033800304320e4c00d83a30032029c01789b1022e1e7467d4027801e010438f847a804b000c670402382ee33b200dccd70036009c676401b9956335c007856b19e20b64005809d158d00160418157020e0c9418c81188003002400980010009005e38f8068800b00140d6856119b500160078561194e002c0a9855f099e337a000c0090026157c0018001000a06b46728cfb17d6000c00783a30e16010414786ab0a6607bc0cc8299005a003c02087bf174500160038001001a002c010800309460e8c385800517ca2d541c08ac4800b008400784a3000a2afc0248bdc800b000c010800505fe128c1d180eb0e16005400f839b118a04941ca8a490452294a002c0210006003c2518ce917de01245674001800a0cec010800f0abe005c00282cd0016010418b82f906c207840c18025000200ac01980b31965001600680170abe001c00583a30036008c12a8005000200a4001800f02fe1ef412a8007008200d40188695195100a60ab8028806b05fc0ca8a03010609c467d4023801e005c2af800700160104011836103c2060c0cd8025000200ac0198a7f159e014405783d107b20e3c1c4801e806703242538755003d00ae001800f1952133c67440298042000c0d58119037613ac0318086804b001c0128157009d009600780030336003400380f3005622740128ca919d202c45624025801e001c0208031196629fc1028ba7004a048c070801f0a9a08bc01480b304861f12014cda911ca33f42258028806300841d18031172a2e8400a80d9003d00c600784a700821efc016c067003d00ae0078007008209e40b7833f028a00ac00f802d001e000c02084cf00ce32a2016c00714fe08140398ba68057003c0018025099e32a453680bb172900960018ce914fe02ec5d340238016003400d81a30306))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23405 : (runProg 6 (evenMask 217) (s23405,get4 s23405 0) p23405).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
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
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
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
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h52 h66 h98 h116 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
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
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u54 := (R u52 (R u50 (R u49 Z2523 49) 50) 52)
  have u58 := (R u52 (R u50 (R u49 Z2524 49) 50) 52)
  have u34 := (R u52 (R u50 (R u49 Z2525 49) 50) 52)
  have u18 := (R u52 (R u50 (R u49 Z2526 49) 50) 52)
  have good : Claims4 f s23405 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z5133,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z1177,(R (R Z6534 u34 34) u98 98),Z1177,Z1177⟩,⟨Z2027,(R Z7497 u18 18),Z2027,Z2027⟩,(R Z3181 u58 58)⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5394,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1375,Z6848,Z1375,Z1375⟩,⟨(R u48 Z2254 48),Z7634,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3437⟩,⟨⟨Z621,Z5872,Z621,Z621⟩,⟨Z1518,Z7098,Z1518,Z1518⟩,⟨(R u48 Z2406 48),Z7775,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3756⟩,⟨⟨(R u66 Z926 66),Z6230,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7319 u18 18),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2795,Z4779⟩⟩,⟨⟨⟨(R u66 Z179 66),Z5186,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨Z1199,(R (R Z6568 u34 34) u98 98),Z1199,Z1199⟩,⟨Z2083,(R (R Z7517 u18 18) u54 54),Z2083,Z2083⟩,Z3258⟩,⟨⟨Z471,Z5543,Z471,Z471⟩,⟨Z1404,Z6934,Z1404,Z1404⟩,⟨Z2308,Z7684,Z2308,Z2308⟩,Z3505⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5998,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1557 96),(R (R Z7133 u34 34) u98 98),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2457 48),Z3852⟩,⟨⟨(R u52 Z999 52),(R Z6338 u58 58),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R Z1870 u98 98) u116 116),(R (R Z7358 u34 34) u98 98),(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,(R Z2888 u116 116),Z4860⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5259,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1254,Z6733,Z1254,Z1254⟩,⟨Z2168,(R Z7538 u18 18),Z2168,Z2168⟩,Z3320⟩,⟨⟨Z518,Z5704,Z518,Z518⟩,⟨(R u96 Z1450 96),(R (R Z6992 u34 34) u98 98),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2336,(R Z7723 u54 54),Z2336,Z2336⟩,Z3572⟩,⟨⟨Z721,(R (R Z6064 u34 34) u98 98),Z721,Z721⟩,⟨(R u96 Z1599 96),(R (R (R Z7205 u18 18) u34 34) u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2482 112),Z3873⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z6402,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1954,(R (R (R Z7401 u18 18) u34 34) u98 98),Z1954,Z1954⟩,(R (R Z3021 u51 51) u57 57),Z4971⟩⟩,⟨⟨⟨Z300,Z5298,Z300,Z300⟩,⟨Z1336,(R (R Z6808 u34 34) u98 98),Z1336,Z1336⟩,⟨Z2224,Z7577,Z2224,Z2224⟩,Z3372⟩,⟨⟨Z567,Z5764,Z567,Z567⟩,⟨Z1498,Z7064,Z1498,Z1498⟩,⟨(R u48 Z2361 48),(R (R (R Z7749 u34 34) u54 54) u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3666⟩,⟨⟨Z772,Z6122,Z772,Z772⟩,⟨(R u96 Z1648 96),Z7257,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u117 (R u113 Z2713 113) 117),Z4746⟩,⟨⟨Z1139,(R (R Z6456 u34 34) u98 98),Z1139,Z1139⟩,⟨Z2004,(R Z7439 u54 54),Z2004,Z2004⟩,Z3105,Z5069⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z5143,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1185,(R (R Z6542 u34 34) u98 98),Z1185,Z1185⟩,⟨(R u48 Z2038 48),(R (R (R Z7502 u18 18) u34 34) u98 98),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3202⟩,⟨⟨Z378,Z5417,Z378,Z378⟩,⟨Z1385,Z6886,Z1385,Z1385⟩,⟨(R u112 Z2269 112),(R (R Z7644 u34 34) u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3447⟩,⟨⟨Z633,Z5954,Z633,Z633⟩,⟨(R u32 Z1523 32),(R (R Z7108 u34 34) u98 98),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2410 48),Z7851,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3761⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R (R Z6254 u34 34) u98 98),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z7328,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R (R Z2809 u51 51) u53 53),Z4799⟩⟩,⟨⟨⟨(R u66 Z183 66),Z5211,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨(R u32 Z1212 32),Z6586,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2110,(R (R (R Z7524 u18 18) u34 34) u98 98),Z2110,Z2110⟩,Z3262⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5561,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1409,(R Z6950 u18 18),Z1409,Z1409⟩,⟨Z2313,(R (R Z7690 u34 34) u98 98),Z2313,Z2313⟩,Z3522⟩,⟨⟨Z678,Z6036,Z678,Z678⟩,⟨(R u96 Z1561 96),Z7137,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2467 48),Z3857⟩,⟨⟨Z1021,(R Z6350 u18 18),Z1021,Z1021⟩,⟨(R (R Z1894 u33 33) u53 53),Z7362,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z2984,Z4882⟩⟩,⟨⟨⟨Z256,Z5263,Z256,Z256⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6754 u34 34) u98 98),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2188 u98 98),(R Z7544 u18 18),(R Z2188 u98 98),(R Z2188 u98 98)⟩,Z3326⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5714,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1457 96),(R (R Z6997 u34 34) u98 98),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2342,(R (R Z7734 u34 34) u98 98),Z2342,Z2342⟩,Z3616⟩,⟨⟨Z736,Z6076,Z736,Z736⟩,⟨(R u96 Z1604 96),(R (R Z7228 u34 34) u98 98),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2487 112),Z3878⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R (R Z6410 u34 34) u98 98),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R Z1973 u98 98),Z7411,(R Z1973 u98 98),(R Z1973 u98 98)⟩,Z3032,Z5007⟩⟩,⟨⟨⟨Z320,Z5306,Z320,Z320⟩,⟨Z1340,Z6825,Z1340,Z1340⟩,⟨Z2228,(R (R Z7590 u34 34) u98 98),Z2228,Z2228⟩,Z3392⟩,⟨⟨Z588,Z5787,Z588,Z588⟩,⟨Z1504,Z7078,Z1504,Z1504⟩,⟨(R u112 Z2377 112),(R (R Z7753 u34 34) u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3688⟩,⟨⟨Z777,Z6134,Z777,Z777⟩,⟨(R u96 Z1652 96),(R (R Z7297 u34 34) u98 98),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u117 (R u113 Z2720 113) 117),Z4754⟩,⟨⟨Z1143,Z6466,Z1143,Z1143⟩,⟨Z2013,(R (R Z7449 u34 34) u98 98),Z2013,Z2013⟩,Z3121,Z5077⟩⟩⟩,⟨⟨⟨⟨Z141,Z5147,Z141,Z141⟩,⟨Z1190,(R (R (R Z6552 u34 34) u54 54) u98 98),Z1190,Z1190⟩,⟨(R u112 Z2058 112),(R (R Z7507 u18 18) u54 54),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3208⟩,⟨⟨Z385,Z5480,Z385,Z385⟩,⟨Z1394,Z6892,Z1394,Z1394⟩,⟨(R u112 Z2279 112),(R (R (R Z7649 u34 34) u58 58) u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3454⟩,⟨⟨(R Z644 u9 9),(R Z5974 u18 18),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1533 32),(R (R Z7118 u34 34) u98 98),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2430 112),Z3820⟩,⟨⟨Z967,Z6290,Z967,Z967⟩,⟨Z1825,(R Z7338 u54 54),Z1825,Z1825⟩,Z2822,Z4816⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5227,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1229 96),Z6614,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z7529 u18 18) u34 34) u98 98),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u66 Z500 66),Z5580,(R u66 Z500 66),(R u66 Z500 66)⟩,⟨(R u32 Z1425 32),Z6959,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2320,(R (R Z7695 u34 34) u98 98),Z2320,Z2320⟩,Z3542⟩,⟨⟨Z694,(R Z6046 u18 18),Z694,Z694⟩,⟨(R u32 Z1575 32),(R (R Z7164 u54 54) u58 58),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2474 112),Z3863⟩,⟨⟨(R Z1038 u116 116),(R (R (R Z6364 u18 18) u34 34) u98 98),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u117 Z1900 117),(R Z7378 u54 54),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R (R Z2993 u114 114) u121 121),Z4910⟩⟩,⟨⟨⟨Z267,Z5267,Z267,Z267⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z6771,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2203,(R Z7551 u18 18),Z2203,Z2203⟩,Z3333⟩,⟨⟨Z548,Z5738,Z548,Z548⟩,⟨Z1476,Z7001,Z1476,Z1476⟩,⟨Z2346,(R (R Z7739 u34 34) u98 98),Z2346,Z2346⟩,Z3620⟩,⟨⟨Z740,Z6094,Z740,Z740⟩,⟨(R u32 Z1628 32),(R (R Z7248 u34 34) u98 98),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u52 (R u50 Z2642 50) 52),Z3882⟩,⟨⟨(R Z1119 u54 54),Z6422,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1977,Z7422,Z1977,Z1977⟩,(R (R Z3047 u115 115) u121 121),Z5059⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5337,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1351,(R (R Z6839 u34 34) u98 98),Z1351,Z1351⟩,⟨Z2235,(R (R Z7595 u34 34) u98 98),Z2235,Z2235⟩,Z3399⟩,⟨⟨Z599,Z5832,Z599,Z599⟩,⟨Z1510,(R Z7082 u18 18),Z1510,Z1510⟩,⟨(R u112 Z2387 112),(R (R (R Z7762 u34 34) u54 54) u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3704⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6164,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1656 96),(R (R (R Z7310 u18 18) u34 34) u98 98),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u117 Z2731 117),Z4760⟩,⟨⟨Z1149,Z6486,Z1149,Z1149⟩,⟨Z2019,Z7460,Z2019,Z2019⟩,(R u117 Z3133 117),Z5097⟩⟩⟩,⟨⟨⟨⟨Z161,Z5178,Z161,Z161⟩,⟨Z1195,(R (R (R Z6560 u34 34) u58 58) u98 98),Z1195,Z1195⟩,⟨(R u112 Z2067 112),(R (R (R Z7512 u18 18) u34 34) u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3234⟩,⟨⟨Z403,Z5531,Z403,Z403⟩,⟨Z1400,(R (R Z6922 u34 34) u98 98),Z1400,Z1400⟩,⟨(R u112 Z2286 112),Z7659,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3467⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R Z5990 u34 34) u98 98),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1547 96),(R (R Z7128 u34 34) u98 98),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2434 112),Z3824⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z6310 u34 34) u98 98),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1865 u98 98) u116 116),(R (R Z7353 u34 34) u98 98),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,(R u117 Z2829 117),Z4822⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5236,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u96 Z1238 96),(R Z6682 u54 54),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2143,(R (R Z7534 u18 18) u54 54),Z2143,Z2143⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z504,Z5603,Z504,Z504⟩,⟨(R u96 Z1440 96),Z6973,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2330,Z7704,Z2330,Z2330⟩,Z3560⟩,⟨⟨Z704,Z6058,Z704,Z704⟩,⟨(R u32 Z1579 32),Z7179,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2478 112),Z3869⟩,⟨⟨Z1042,(R Z6374 u18 18),Z1042,Z1042⟩,⟨Z1928,Z7394,Z1928,Z1928⟩,(R Z2998 u114 114),Z4923⟩⟩,⟨⟨⟨(R u66 Z285 66),Z5280,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨Z1313,(R (R (R Z6796 u18 18) u34 34) u98 98),Z1313,Z1313⟩,⟨Z2212,(R Z7566 u18 18),Z2212,Z2212⟩,Z3341⟩,⟨⟨(R Z561 u73 73),Z5746,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1484,(R (R Z7043 u34 34) u98 98),Z1484,Z1484⟩,⟨(R u48 Z2351 48),(R (R Z7744 u34 34) u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3649⟩,⟨⟨Z764,Z6110,Z764,Z764⟩,⟨(R u96 Z1644 96),(R (R Z7253 u34 34) u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u52 Z2647 52),Z4733⟩,⟨⟨Z1127,Z6446,Z1127,Z1127⟩,⟨Z1990,Z7432,Z1990,Z1990⟩,(R Z3075 u58 58),Z5065⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5374,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1360,(R (R Z6844 u34 34) u98 98),Z1360,Z1360⟩,⟨Z2240,Z7608,Z2240,Z2240⟩,Z3427⟩,⟨⟨Z616,Z5859,Z616,Z616⟩,⟨Z1514,(R Z7091 u18 18),Z1514,Z1514⟩,⟨(R u48 Z2402 48),(R (R (R Z7766 u34 34) u58 58) u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3716⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6194 u34 34) u98 98),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1770,(R (R Z7315 u18 18) u54 54),Z1770,Z1770⟩,Z2776,Z4769⟩,⟨⟨Z1164,Z6502,Z1164,Z1164⟩,⟨Z2023,(R Z7487 u58 58),Z2023,Z2023⟩,(R Z3154 u121 121),Z5107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z5139,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1180,(R (R Z6536 u34 34) u98 98),Z1180,Z1180⟩,⟨Z2028,(R Z7499 u18 18),Z2028,Z2028⟩,(R Z3182 u54 54)⟩,⟨⟨Z354,Z5414,Z354,Z354⟩,⟨Z1376,(R Z6851 u54 54),Z1376,Z1376⟩,⟨(R u48 Z2255 48),Z7635,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3439⟩,⟨⟨Z622,Z5883,Z622,Z622⟩,⟨(R u32 Z1520 32),Z7099,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2407 48),(R Z7810 u54 54),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3758⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6242,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7320,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2796,Z4788⟩⟩,⟨⟨⟨(R u66 Z180 66),Z5189,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨Z1200,Z6570,Z1200,Z1200⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7520 u18 18),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3259⟩,⟨⟨Z472,Z5547,Z472,Z472⟩,⟨Z1406,(R (R Z6936 u34 34) u98 98),Z1406,Z1406⟩,⟨Z2310,Z7687,Z2310,Z2310⟩,Z3506⟩,⟨⟨Z671,Z6002,Z671,Z671⟩,⟨(R u96 Z1558 96),(R (R (R Z7134 u34 34) u58 58) u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2458 48),Z3854⟩,⟨⟨Z1016,(R Z6340 u58 58),Z1016,Z1016⟩,⟨Z1871,(R (R (R Z7359 u34 34) u58 58) u98 98),Z1871,Z1871⟩,Z2890,Z4868⟩⟩,⟨⟨⟨Z247,Z5260,Z247,Z247⟩,⟨Z1255,(R (R Z6738 u34 34) u98 98),Z1255,Z1255⟩,⟨Z2169,(R Z7539 u18 18),Z2169,Z2169⟩,Z3321⟩,⟨⟨Z519,Z5706,Z519,Z519⟩,⟨(R u96 Z1451 96),(R (R Z6993 u34 34) u98 98),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2338,(R Z7725 u54 54),Z2338,Z2338⟩,Z3613⟩,⟨⟨Z723,Z6066,Z723,Z723⟩,⟨(R u96 Z1600 96),(R Z7213 u18 18),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2483 112),Z3874⟩,⟨⟨Z1070,Z6404,Z1070,Z1070⟩,⟨Z1959,(R Z7403 u18 18),Z1959,Z1959⟩,(R (R Z3023 u51 51) u57 57),Z4978⟩⟩,⟨⟨⟨Z308,Z5303,Z308,Z308⟩,⟨Z1337,Z6817,Z1337,Z1337⟩,⟨Z2225,(R (R Z7578 u34 34) u98 98),Z2225,Z2225⟩,Z3384⟩,⟨⟨Z573,Z5765,Z573,Z573⟩,⟨Z1499,(R Z7068 u18 18),Z1499,Z1499⟩,⟨(R u48 Z2364 48),(R (R Z7750 u34 34) u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3668⟩,⟨⟨Z773,Z6124,Z773,Z773⟩,⟨(R u96 Z1649 96),Z7264,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u117 (R u113 Z2714 113) 117),Z4750⟩,⟨⟨Z1140,Z6458,Z1140,Z1140⟩,⟨Z2007,(R (R Z7445 u34 34) u98 98),Z2007,Z2007⟩,Z3108,Z5070⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z5144,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1186,(R (R (R Z6549 u34 34) u54 54) u98 98),Z1186,Z1186⟩,⟨(R u48 Z2039 48),(R Z7503 u18 18),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3203⟩,⟨⟨Z379,Z5422,Z379,Z379⟩,⟨Z1388,(R Z6887 u18 18),Z1388,Z1388⟩,⟨(R u112 Z2273 112),(R (R Z7645 u34 34) u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3449⟩,⟨⟨Z634,Z5956,Z634,Z634⟩,⟨(R u32 Z1530 32),Z7110,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2411 48),(R Z7852 u58 58),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3762⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6262,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z7331,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R (R Z2810 u51 51) u53 53),Z4803⟩⟩,⟨⟨⟨Z186,Z5217,Z186,Z186⟩,⟨(R u32 Z1215 32),Z6594,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R (R (R Z7526 u18 18) u34 34) u54 54) u98 98),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3264⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5562,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1411,(R Z6951 u18 18),Z1411,Z1411⟩,⟨Z2314,(R (R (R Z7692 u34 34) u54 54) u98 98),Z2314,Z2314⟩,Z3524⟩,⟨⟨Z679,Z6038,Z679,Z679⟩,⟨Z1570,Z7141,Z1570,Z1570⟩,(R u48 Z2471 48),Z3859⟩,⟨⟨Z1023,(R Z6352 u18 18),Z1023,Z1023⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z7365 u54 54),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z2985,Z4900⟩⟩,⟨⟨⟨Z261,Z5264,Z261,Z261⟩,⟨Z1281,(R Z6765 u18 18),Z1281,Z1281⟩,⟨Z2189,(R Z7545 u18 18),Z2189,Z2189⟩,Z3327⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5720,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1458 96),(R (R (R Z6998 u34 34) u58 58) u98 98),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2343,(R (R (R Z7736 u34 34) u54 54) u98 98),Z2343,Z2343⟩,Z3617⟩,⟨⟨Z737,(R Z6084 u54 54),Z737,Z737⟩,⟨(R u96 Z1605 96),Z7230,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u52 (R u50 Z2639 50) 52),Z3879⟩,⟨⟨Z1095,(R (R Z6412 u34 34) u98 98),Z1095,Z1095⟩,⟨Z1974,(R (R Z7413 u34 34) u98 98),Z1974,Z1974⟩,Z3035,Z5015⟩⟩,⟨⟨⟨(R Z321 u3 3),Z5309,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1342,Z6827,Z1342,Z1342⟩,⟨Z2229,(R (R (R Z7592 u34 34) u54 54) u98 98),Z2229,Z2229⟩,Z3394⟩,⟨⟨Z590,Z5788,Z590,Z590⟩,⟨Z1505,(R Z7079 u58 58),Z1505,Z1505⟩,⟨(R u112 Z2378 112),(R (R (R Z7759 u34 34) u54 54) u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3699⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6138,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1653 96),Z7303,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u117 (R u113 Z2724 113) 117),Z4755⟩,⟨⟨Z1145,(R Z6474 u54 54),Z1145,Z1145⟩,⟨Z2014,(R (R (R Z7450 u34 34) u58 58) u98 98),Z2014,Z2014⟩,(R (R Z3127 u53 53) u57 57),Z5078⟩⟩⟩,⟨⟨⟨⟨Z158,Z5148,Z158,Z158⟩,⟨Z1191,(R (R Z6554 u34 34) u98 98),Z1191,Z1191⟩,⟨(R u112 Z2061 112),(R Z7508 u18 18),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3210⟩,⟨⟨Z386,Z5505,Z386,Z386⟩,⟨Z1395,Z6893,Z1395,Z1395⟩,⟨(R u112 Z2280 112),(R (R Z7650 u34 34) u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3456⟩,⟨⟨Z648,Z5978,Z648,Z648⟩,⟨(R u32 Z1534 32),Z7119,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2431 112),Z3821⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R Z6294 u18 18),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1827,Z7339,Z1827,Z1827⟩,Z2823,Z4817⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5230,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u96 Z1232 96),(R Z6620 u58 58),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z7530 u18 18) u34 34) u98 98),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z501,Z5581,Z501,Z501⟩,⟨(R u32 Z1426 32),(R (R Z6961 u34 34) u98 98),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2326,(R (R Z7696 u34 34) u98 98),Z2326,Z2326⟩,Z3555⟩,⟨⟨Z695,(R Z6048 u18 18),Z695,Z695⟩,⟨(R u32 Z1576 32),(R Z7165 u54 54),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2475 112),Z3864⟩,⟨⟨(R Z1039 u116 116),(R Z6366 u18 18),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u117 Z1911 117),(R (R Z7389 u54 54) u58 58),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R (R Z2994 u114 114) u121 121),Z4911⟩⟩,⟨⟨⟨(R Z268 u2 2),Z5269,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R Z6783 u34 34) u98 98),(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2204,(R (R Z7557 u18 18) u54 54),Z2204,Z2204⟩,Z3335⟩,⟨⟨Z557,Z5743,Z557,Z557⟩,⟨Z1477,(R Z7011 u54 54),Z1477,Z1477⟩,⟨Z2347,(R (R Z7740 u34 34) u98 98),Z2347,Z2347⟩,Z3642⟩,⟨⟨Z747,Z6098,Z747,Z747⟩,⟨(R u32 Z1629 32),(R (R Z7249 u34 34) u98 98),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u52 (R u50 Z2644 50) 52),Z3884⟩,⟨⟨(R (R Z1121 u18 18) u54 54),(R Z6430 u54 54),(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨Z1978,(R (R Z7424 u34 34) u98 98),Z1978,Z1978⟩,(R (R Z3049 u115 115) u121 121),Z5060⟩⟩,⟨⟨⟨Z334,Z5339,Z334,Z334⟩,⟨Z1353,(R (R Z6840 u34 34) u98 98),Z1353,Z1353⟩,⟨Z2237,(R (R Z7596 u34 34) u98 98),Z2237,Z2237⟩,Z3417⟩,⟨⟨Z612,Z5834,Z612,Z612⟩,⟨Z1511,(R Z7083 u18 18),Z1511,Z1511⟩,⟨(R u112 Z2388 112),(R (R (R Z7763 u34 34) u58 58) u98 98),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3706⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6166,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1657 96),(R Z7311 u18 18),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u117 Z2770 117),Z4763⟩,⟨⟨Z1159,Z6490,Z1159,Z1159⟩,⟨Z2020,(R Z7479 u54 54),Z2020,Z2020⟩,(R u117 Z3140 117),Z5100⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5183,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1196,(R (R Z6562 u34 34) u98 98),Z1196,Z1196⟩,⟨(R u112 Z2073 112),(R Z7513 u18 18),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3235⟩,⟨⟨Z404,Z5537,Z404,Z404⟩,⟨Z1401,(R Z6927 u54 54),Z1401,Z1401⟩,⟨(R u112 Z2287 112),Z7666,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3500⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z5991 u34 34) u98 98),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1548 96),(R (R Z7129 u34 34) u98 98),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2435 112),Z3825⟩,⟨⟨Z989,Z6314,Z989,Z989⟩,⟨(R (R Z1867 u98 98) u116 116),(R (R Z7354 u34 34) u98 98),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,(R Z2838 u115 115),Z4825⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5242,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1244 96),(R Z6686 u54 54),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2159 u58 58),(R Z7535 u18 18),(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u66 Z505 66),Z5649,(R u66 Z505 66),(R u66 Z505 66)⟩,⟨(R u96 Z1444 96),Z6974,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2332,Z7708,Z2332,Z2332⟩,Z3561⟩,⟨⟨Z706,(R (R Z6061 u34 34) u98 98),Z706,Z706⟩,⟨(R u32 Z1580 32),(R (R Z7192 u34 34) u98 98),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2479 112),Z3870⟩,⟨⟨(R Z1063 u17 17),(R Z6388 u18 18),(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z1933,(R Z7396 u58 58),Z1933,Z1933⟩,Z2999,Z4926⟩⟩,⟨⟨⟨(R u66 Z286 66),Z5287,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨(R Z1328 u18 18),(R Z6799 u18 18),(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2214,(R (R Z7568 u34 34) u98 98),Z2214,Z2214⟩,Z3351⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5747,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1485,Z7046,Z1485,Z1485⟩,⟨(R u48 Z2352 48),(R (R (R Z7745 u34 34) u58 58) u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3651⟩,⟨⟨Z765,(R Z6114 u18 18),Z765,Z765⟩,⟨(R u96 Z1645 96),(R (R (R Z7254 u34 34) u58 58) u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u52 Z2648 52),Z4734⟩,⟨⟨Z1128,(R (R Z6453 u34 34) u98 98),Z1128,Z1128⟩,⟨Z1993,Z7433,Z1993,Z1993⟩,Z3101,Z5066⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5381,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1362,(R (R (R Z6845 u34 34) u58 58) u98 98),Z1362,Z1362⟩,⟨Z2241,(R Z7623 u54 54),Z2241,Z2241⟩,Z3428⟩,⟨⟨Z617,Z5865,Z617,Z617⟩,⟨Z1515,(R Z7094 u18 18),Z1515,Z1515⟩,⟨(R u48 Z2403 48),(R (R (R Z7767 u34 34) u58 58) u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3719⟩,⟨⟨Z920,Z6198,Z920,Z920⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7316 u18 18),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2780,Z4773⟩,⟨⟨Z1167,Z6504,Z1167,Z1167⟩,⟨Z2024,Z7488,Z2024,Z2024⟩,Z3158,Z5116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z5140,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1181,(R (R Z6538 u34 34) u98 98),Z1181,Z1181⟩,⟨Z2029,(R Z7500 u18 18),Z2029,Z2029⟩,(R (R Z3184 u54 54) u58 58)⟩,⟨⟨Z366,Z5415,Z366,Z366⟩,⟨Z1380,Z6861,Z1380,Z1380⟩,⟨(R u48 Z2260 48),Z7639,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3445⟩,⟨⟨Z627,Z5887,Z627,Z627⟩,⟨(R u32 Z1521 32),(R Z7102 u54 54),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2408 48),Z7813,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3759⟩,⟨⟨Z936,Z6246,Z936,Z936⟩,⟨Z1796,(R (R Z7322 u34 34) u98 98),Z1796,Z1796⟩,Z2797,Z4792⟩⟩,⟨⟨⟨(R u66 Z181 66),Z5198,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨(R u32 Z1203 32),Z6574,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z7522 u18 18) u34 34) u98 98),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3260⟩,⟨⟨Z475,Z5548,Z475,Z475⟩,⟨Z1407,(R Z6947 u18 18),Z1407,Z1407⟩,⟨Z2311,(R (R Z7688 u34 34) u98 98),Z2311,Z2311⟩,Z3519⟩,⟨⟨Z676,Z6022,Z676,Z676⟩,⟨(R u96 Z1559 96),(R (R Z7135 u34 34) u98 98),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2461 48),Z3855⟩,⟨⟨Z1017,Z6342,Z1017,Z1017⟩,⟨Z1873,(R (R Z7360 u34 34) u98 98),Z1873,Z1873⟩,(R Z2891 u116 116),Z4875⟩⟩,⟨⟨⟨Z249,Z5261,Z249,Z249⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6741,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2172,(R Z7542 u18 18),Z2172,Z2172⟩,Z3323⟩,⟨⟨Z522,Z5712,Z522,Z522⟩,⟨(R u96 Z1452 96),(R (R Z6994 u34 34) u98 98),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2339,Z7732,Z2339,Z2339⟩,Z3614⟩,⟨⟨Z724,Z6070,Z724,Z724⟩,⟨(R u96 Z1601 96),(R (R Z7217 u34 34) u98 98),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2484 112),Z3875⟩,⟨⟨(R u117 Z1072 117),Z6408,(R u117 Z1072 117),(R u117 Z1072 117)⟩,⟨(R Z1971 u98 98),(R Z7404 u18 18),(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R (R Z3025 u51 51) u57 57),Z4987⟩⟩,⟨⟨⟨Z309,Z5304,Z309,Z309⟩,⟨Z1338,(R (R Z6819 u34 34) u98 98),Z1338,Z1338⟩,⟨Z2226,(R (R Z7588 u34 34) u98 98),Z2226,Z2226⟩,Z3385⟩,⟨⟨Z579,Z5767,Z579,Z579⟩,⟨Z1500,Z7070,Z1500,Z1500⟩,⟨(R u112 Z2375 112),(R (R (R Z7751 u34 34) u58 58) u98 98),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3670⟩,⟨⟨Z774,(R (R Z6130 u34 34) u98 98),Z774,Z774⟩,⟨(R u96 Z1650 96),Z7270,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u117 (R u113 Z2718 113) 117),Z4751⟩,⟨⟨Z1141,Z6462,Z1141,Z1141⟩,⟨Z2009,(R (R Z7446 u34 34) u98 98),Z2009,Z2009⟩,Z3109,Z5071⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z5145,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1187,(R (R (R Z6550 u34 34) u54 54) u98 98),Z1187,Z1187⟩,⟨(R u48 Z2045 48),(R Z7504 u18 18),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3206⟩,⟨⟨Z380,Z5459,Z380,Z380⟩,⟨Z1389,Z6889,Z1389,Z1389⟩,⟨(R u112 Z2274 112),(R (R (R Z7647 u34 34) u54 54) u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3451⟩,⟨⟨(R Z640 u9 9),Z5958,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1531 32),Z7114,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2428 112),Z3763⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6274 u54 54),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z7333 u34 34) u98 98),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R (R Z2813 u51 51) u53 53),Z4805⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5224,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1218 32),Z6598,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R (R Z7527 u18 18) u34 34) u98 98),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u66 Z496 66),Z5563,(R u66 Z496 66),(R u66 Z496 66)⟩,⟨(R u32 Z1414 32),(R Z6952 u18 18),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2315,(R (R Z7693 u34 34) u98 98),Z2315,Z2315⟩,Z3525⟩,⟨⟨Z680,Z6042,Z680,Z680⟩,⟨(R u32 Z1573 32),(R Z7147 u54 54),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2472 112),Z3860⟩,⟨⟨Z1036,(R Z6356 u18 18),Z1036,Z1036⟩,⟨(R (R Z1897 u33 33) u53 53),Z7366,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z2988,Z4904⟩⟩,⟨⟨⟨Z262,Z5265,Z262,Z262⟩,⟨(R (R Z1301 u73 73) u81 81),Z6767,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2191,(R (R Z7547 u18 18) u54 54),Z2191,Z2191⟩,Z3328⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5727,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1466,(R (R Z6999 u34 34) u98 98),Z1466,Z1466⟩,⟨Z2344,(R (R Z7737 u34 34) u98 98),Z2344,Z2344⟩,Z3618⟩,⟨⟨Z738,Z6086,Z738,Z738⟩,⟨(R u96 Z1606 96),(R (R Z7238 u34 34) u98 98),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u52 (R u50 Z2640 50) 52),Z3880⟩,⟨⟨Z1098,Z6414,Z1098,Z1098⟩,⟨(R Z1975 u98 98),(R Z7418 u54 54),(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z3044,Z5053⟩⟩,⟨⟨⟨(R Z322 u3 3),Z5330,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1343,(R (R Z6829 u34 34) u98 98),Z1343,Z1343⟩,⟨Z2230,(R (R Z7593 u34 34) u98 98),Z2230,Z2230⟩,Z3395⟩,⟨⟨Z591,Z5813,Z591,Z591⟩,⟨Z1506,Z7080,Z1506,Z1506⟩,⟨(R u112 Z2385 112),(R (R (R (R Z7760 u34 34) u54 54) u58 58) u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3701⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6142,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1654 96),(R Z7304 u58 58),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u117 (R u113 Z2725 113) 117),Z4757⟩,⟨⟨Z1147,Z6478,Z1147,Z1147⟩,⟨Z2016,(R (R Z7451 u34 34) u98 98),Z2016,Z2016⟩,(R (R Z3130 u53 53) u57 57),Z5091⟩⟩⟩,⟨⟨⟨⟨Z159,Z5164,Z159,Z159⟩,⟨Z1192,(R (R Z6556 u34 34) u98 98),Z1192,Z1192⟩,⟨(R u112 Z2064 112),(R Z7510 u18 18),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3211⟩,⟨⟨Z389,Z5520,Z389,Z389⟩,⟨Z1397,(R (R Z6907 u34 34) u98 98),Z1397,Z1397⟩,⟨(R u112 Z2281 112),(R (R Z7651 u34 34) u98 98),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3460⟩,⟨⟨Z654,Z5982,Z654,Z654⟩,⟨(R u32 Z1535 32),Z7120,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2432 112),Z3822⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6298,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u52 Z1828 52),(R (R Z7343 u34 34) u98 98),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u117 Z2827 117),Z4818⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5231,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1235 96),Z6622,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2136,(R Z7531 u18 18),Z2136,Z2136⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u66 Z502 66),Z5583,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨(R u32 Z1430 32),Z6963,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2327,Z7697,Z2327,Z2327⟩,Z3557⟩,⟨⟨Z697,Z6050,Z697,Z697⟩,⟨(R u32 Z1577 32),(R Z7167 u58 58),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2476 112),Z3866⟩,⟨⟨(R Z1040 u116 116),(R Z6370 u18 18),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7390 u54 54),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R (R Z2996 u114 114) u121 121),Z4916⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5272,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1307,(R Z6788 u54 54),Z1307,Z1307⟩,⟨Z2205,(R Z7562 u18 18),Z2205,Z2205⟩,Z3337⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5744,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1482,(R Z7029 u54 54),Z1482,Z1482⟩,⟨(R u48 Z2349 48),(R (R Z7741 u34 34) u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3644⟩,⟨⟨Z749,Z6102,Z749,Z749⟩,⟨(R u32 Z1642 32),(R (R Z7250 u34 34) u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u52 Z2645 52),Z3885⟩,⟨⟨Z1122,Z6434,Z1122,Z1122⟩,⟨Z1988,Z7425,Z1988,Z1988⟩,(R (R Z3051 u115 115) u121 121),Z5062⟩⟩,⟨⟨⟨Z335,Z5362,Z335,Z335⟩,⟨Z1354,(R (R Z6841 u34 34) u98 98),Z1354,Z1354⟩,⟨Z2238,Z7597,Z2238,Z2238⟩,Z3422⟩,⟨⟨Z613,Z5836,Z613,Z613⟩,⟨Z1512,(R (R (R Z7085 u18 18) u34 34) u98 98),Z1512,Z1512⟩,⟨(R u112 Z2389 112),(R (R Z7764 u34 34) u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3708⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6176,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1658 96),(R Z7312 u18 18),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2774,Z4767⟩,⟨⟨Z1160,(R (R Z6494 u34 34) u98 98),Z1160,Z1160⟩,⟨Z2021,(R (R Z7480 u54 54) u58 58),Z2021,Z2021⟩,Z3141,Z5104⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5184,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1197,(R (R Z6564 u34 34) u98 98),Z1197,Z1197⟩,⟨(R u112 Z2074 112),(R Z7514 u18 18),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3236⟩,⟨⟨Z405,Z5540,Z405,Z405⟩,⟨Z1402,Z6930,Z1402,Z1402⟩,⟨Z2295,(R Z7678 u54 54),Z2295,Z2295⟩,Z3501⟩,⟨⟨(R Z668 u69 69),(R (R Z5992 u34 34) u98 98),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1549 96),(R (R Z7130 u34 34) u98 98),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2436 112),Z3829⟩,⟨⟨Z995,Z6318,Z995,Z995⟩,⟨(R (R Z1868 u98 98) u116 116),(R (R Z7355 u34 34) u98 98),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,(R Z2864 u54 54),Z4854⟩⟩,⟨⟨⟨(R u1 Z211 1),Z5247,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u96 Z1245 96),(R (R Z6721 u34 34) u98 98),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2162 u34 34) u58 58),(R (R Z7536 u18 18) u58 58),(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,Z3317⟩,⟨⟨(R Z508 u73 73),Z5658,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1445 96),(R Z6979 u58 58),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2333,Z7710,Z2333,Z2333⟩,Z3564⟩,⟨⟨Z707,(R (R Z6062 u34 34) u98 98),Z707,Z707⟩,⟨(R u32 Z1581 32),Z7198,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2480 112),Z3871⟩,⟨⟨(R (R Z1065 u17 17) u53 53),(R Z6398 u18 18),(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R (R Z1945 u34 34) u54 54),(R Z7399 u18 18),(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,Z3006,Z4929⟩⟩,⟨⟨⟨(R u66 Z291 66),Z5291,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨(R (R Z1333 u18 18) u58 58),(R Z6804 u18 18),(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨Z2217,(R Z7573 u54 54),Z2217,Z2217⟩,Z3352⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5749,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1486,(R Z7054 u18 18),Z1486,Z1486⟩,⟨(R u48 Z2359 48),(R (R Z7746 u34 34) u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3663⟩,⟨⟨Z768,Z6118,Z768,Z768⟩,⟨(R u96 Z1646 96),(R (R Z7255 u34 34) u98 98),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u117 (R u113 Z2708 113) 117),Z4735⟩,⟨⟨Z1134,(R (R Z6454 u34 34) u98 98),Z1134,Z1134⟩,⟨Z1996,(R (R Z7434 u34 34) u98 98),Z1996,Z1996⟩,(R Z3103 u116 116),Z5067⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5389,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1371,(R (R Z6846 u34 34) u98 98),Z1371,Z1371⟩,⟨(R u48 Z2243 48),Z7629,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3433⟩,⟨⟨Z618,Z5870,Z618,Z618⟩,⟨Z1516,Z7095,Z1516,Z1516⟩,⟨(R u48 Z2404 48),(R (R Z7768 u34 34) u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3724⟩,⟨⟨(R u66 Z921 66),Z6202,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z7317 u18 18) u58 58),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,(R Z2786 u114 114),Z4774⟩,⟨⟨Z1173,(R Z6514 u54 54),Z1173,Z1173⟩,⟨Z2025,(R (R (R Z7491 u18 18) u34 34) u98 98),Z2025,Z2025⟩,(R (R Z3179 u54 54) u58 58),Z5122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z5141,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1184,(R (R Z6540 u34 34) u98 98),Z1184,Z1184⟩,⟨(R u48 Z2032 48),(R Z7501 u18 18),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3193⟩,⟨⟨Z377,Z5416,Z377,Z377⟩,⟨Z1383,(R Z6876 u54 54),Z1383,Z1383⟩,⟨(R u48 Z2261 48),(R (R Z7643 u34 34) u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3446⟩,⟨⟨Z628,Z5951,Z628,Z628⟩,⟨(R u32 Z1522 32),Z7103,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2409 48),Z7814,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3760⟩,⟨⟨Z941,Z6250,Z941,Z941⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z7327 u54 54),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,Z2807,Z4794⟩⟩,⟨⟨⟨(R u66 Z182 66),Z5203,(R u66 Z182 66),(R u66 Z182 66)⟩,⟨(R u32 Z1209 32),(R Z6582 u54 54),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z7523 u18 18) u34 34) u98 98),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3261⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5550,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1408,(R (R (R Z6949 u18 18) u34 34) u98 98),Z1408,Z1408⟩,⟨Z2312,(R (R Z7689 u34 34) u98 98),Z2312,Z2312⟩,Z3521⟩,⟨⟨Z677,Z6030,Z677,Z677⟩,⟨(R u96 Z1560 96),(R (R Z7136 u34 34) u98 98),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u48 Z2466 48),Z3856⟩,⟨⟨Z1018,Z6348,Z1018,Z1018⟩,⟨(R Z1893 u33 33),(R (R Z7361 u34 34) u98 98),(R Z1893 u33 33),(R Z1893 u33 33)⟩,(R Z2892 u116 116),Z4878⟩⟩,⟨⟨⟨Z251,Z5262,Z251,Z251⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6743 u54 54),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2184 u98 98),(R (R Z7543 u18 18) u58 58),(R Z2184 u98 98),(R Z2184 u98 98)⟩,Z3325⟩,⟨⟨Z531,Z5713,Z531,Z531⟩,⟨(R u96 Z1456 96),(R (R (R Z6996 u34 34) u54 54) u98 98),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2340,(R (R Z7733 u34 34) u98 98),Z2340,Z2340⟩,Z3615⟩,⟨⟨Z735,Z6074,Z735,Z735⟩,⟨(R u96 Z1603 96),Z7226,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2485 112),Z3876⟩,⟨⟨(R u117 Z1083 117),(R (R Z6409 u34 34) u98 98),(R u117 Z1083 117),(R u117 Z1083 117)⟩,⟨(R Z1972 u98 98),(R Z7410 u18 18),(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z3031,Z5002⟩⟩,⟨⟨⟨Z310,Z5305,Z310,Z310⟩,⟨Z1339,Z6821,Z1339,Z1339⟩,⟨Z2227,(R (R Z7589 u34 34) u98 98),Z2227,Z2227⟩,Z3388⟩,⟨⟨Z580,Z5785,Z580,Z580⟩,⟨Z1503,(R (R Z7072 u34 34) u98 98),Z1503,Z1503⟩,⟨(R u112 Z2376 112),(R (R Z7752 u34 34) u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3672⟩,⟨⟨Z775,(R (R Z6132 u34 34) u98 98),Z775,Z775⟩,⟨(R u96 Z1651 96),(R Z7293 u18 18),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u117 (R u113 Z2719 113) 117),Z4752⟩,⟨⟨Z1142,Z6464,Z1142,Z1142⟩,⟨Z2010,(R (R (R Z7448 u34 34) u54 54) u98 98),Z2010,Z2010⟩,Z3115,Z5072⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u98 98),Z5146,(R (R u66 Z87 66) u98 98),(R (R u66 Z87 66) u98 98)⟩,⟨Z1188,(R (R (R Z6551 u34 34) u54 54) u98 98),Z1188,Z1188⟩,⟨(R u48 Z2050 48),(R Z7505 u18 18),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3207⟩,⟨⟨Z383,Z5464,Z383,Z383⟩,⟨Z1390,(R (R Z6891 u34 34) u98 98),Z1390,Z1390⟩,⟨(R u112 Z2275 112),(R (R Z7648 u34 34) u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3452⟩,⟨⟨(R Z643 u9 9),Z5970,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1532 32),(R Z7115 u58 58),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2429 112),Z3764⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6286,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1818,Z7335,Z1818,Z1818⟩,Z2821,Z4808⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5225,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1221 32),Z6602,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R (R Z7528 u18 18) u34 34) u58 58) u98 98),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u66 Z499 66),Z5565,(R u66 Z499 66),(R u66 Z499 66)⟩,⟨(R u32 Z1419 32),(R Z6955 u18 18),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2319,(R (R (R Z7694 u34 34) u58 58) u98 98),Z2319,Z2319⟩,Z3531⟩,⟨⟨Z681,Z6044,Z681,Z681⟩,⟨(R u32 Z1574 32),Z7156,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2473 112),Z3861⟩,⟨⟨(R Z1037 u116 116),(R (R (R Z6362 u18 18) u34 34) u98 98),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1899,(R Z7374 u58 58),Z1899,Z1899⟩,Z2991,Z4905⟩⟩,⟨⟨⟨Z263,Z5266,Z263,Z263⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R Z6769 u34 34) u98 98),(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z2200,(R Z7548 u18 18),Z2200,Z2200⟩,Z3331⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5733,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1474,(R (R Z7000 u34 34) u98 98),Z1474,Z1474⟩,⟨Z2345,(R (R (R Z7738 u34 34) u58 58) u98 98),Z2345,Z2345⟩,Z3619⟩,⟨⟨Z739,(R Z6092 u58 58),Z739,Z739⟩,⟨(R u96 Z1608 96),Z7240,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u52 (R u50 Z2641 50) 52),Z3881⟩,⟨⟨Z1103,Z6418,Z1103,Z1103⟩,⟨(R Z1976 u98 98),Z7419,(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R (R Z3046 u115 115) u121 121),Z5058⟩⟩,⟨⟨⟨(R Z323 u3 3),Z5336,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1348,Z6831,Z1348,Z1348⟩,⟨Z2231,(R (R (R Z7594 u34 34) u58 58) u98 98),Z2231,Z2231⟩,Z3397⟩,⟨⟨Z593,Z5815,Z593,Z593⟩,⟨Z1509,Z7081,Z1509,Z1509⟩,⟨(R u112 Z2386 112),(R (R (R Z7761 u34 34) u54 54) u98 98),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3703⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6154,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1655 96),(R Z7308 u18 18),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u117 (R u113 Z2726 113) 117),Z4758⟩,⟨⟨Z1148,(R Z6484 u58 58),Z1148,Z1148⟩,⟨Z2018,(R (R Z7452 u34 34) u98 98),Z2018,Z2018⟩,(R (R Z3131 u53 53) u57 57),Z5092⟩⟩⟩,⟨⟨⟨⟨Z160,Z5173,Z160,Z160⟩,⟨Z1193,(R (R (R Z6558 u34 34) u58 58) u98 98),Z1193,Z1193⟩,⟨(R u112 Z2065 112),(R Z7511 u18 18),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3222⟩,⟨⟨Z400,Z5524,Z400,Z400⟩,⟨Z1398,(R Z6918 u18 18),Z1398,Z1398⟩,⟨(R u112 Z2285 112),Z7652,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3465⟩,⟨⟨Z660,(R (R Z5989 u34 34) u98 98),Z660,Z660⟩,⟨(R u96 Z1546 96),Z7124,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2433 112),Z3823⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6302,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1851,Z7345,Z1851,Z1851⟩,(R u117 Z2828 117),Z4821⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5234,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1236 96),Z6628,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2140,(R Z7532 u18 18),Z2140,Z2140⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u66 Z503 66),Z5585,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨(R u32 Z1432 32),(R (R Z6972 u34 34) u98 98),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2328,Z7701,Z2328,Z2328⟩,Z3559⟩,⟨⟨Z703,Z6054,Z703,Z703⟩,⟨(R u32 Z1578 32),(R (R Z7178 u34 34) u98 98),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2477 112),Z3868⟩,⟨⟨(R Z1041 u116 116),(R Z6372 u18 18),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1924,(R Z7391 u54 54),Z1924,Z1924⟩,(R (R Z2997 u114 114) u121 121),Z4921⟩⟩,⟨⟨⟨(R u66 Z284 66),Z5277,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨Z1310,Z6789,Z1310,Z1310⟩,⟨Z2209,(R Z7563 u18 18),Z2209,Z2209⟩,Z3339⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5745,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1483,Z7038,Z1483,Z1483⟩,⟨(R u48 Z2350 48),(R (R (R Z7743 u34 34) u54 54) u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3645⟩,⟨⟨Z761,Z6108,Z761,Z761⟩,⟨(R u96 Z1643 96),(R (R (R Z7252 u34 34) u54 54) u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u52 Z2646 52),Z3886⟩,⟨⟨Z1126,(R Z6440 u58 58),Z1126,Z1126⟩,⟨Z1989,Z7430,Z1989,Z1989⟩,Z3052,Z5064⟩⟩,⟨⟨⟨Z346,Z5368,Z346,Z346⟩,⟨Z1359,(R (R (R Z6843 u34 34) u54 54) u98 98),Z1359,Z1359⟩,⟨Z2239,Z7601,Z2239,Z2239⟩,Z3424⟩,⟨⟨Z614,Z5849,Z614,Z614⟩,⟨Z1513,(R Z7087 u18 18),Z1513,Z1513⟩,⟨(R u112 Z2390 112),(R (R Z7765 u34 34) u98 98),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3710⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6182,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1765,(R Z7313 u18 18),Z1765,Z1765⟩,Z2775,Z4768⟩,⟨⟨Z1161,(R (R Z6496 u34 34) u98 98),Z1161,Z1161⟩,⟨Z2022,Z7484,Z2022,Z2022⟩,(R u117 Z3151 117),Z5106⟩⟩⟩,⟨⟨⟨⟨(R u66 Z178 66),Z5185,(R u66 Z178 66),(R u66 Z178 66)⟩,⟨Z1198,(R (R Z6566 u34 34) u98 98),Z1198,Z1198⟩,⟨Z2079,(R Z7515 u18 18),Z2079,Z2079⟩,Z3248⟩,⟨⟨Z459,Z5541,Z459,Z459⟩,⟨Z1403,(R Z6932 u18 18),Z1403,Z1403⟩,⟨Z2305,Z7683,Z2305,Z2305⟩,Z3503⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5994,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1556 96),(R (R (R Z7132 u34 34) u54 54) u98 98),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2437 112),Z3830⟩,⟨⟨Z997,Z6322,Z997,Z997⟩,⟨(R Z1869 u116 116),(R (R (R Z7357 u34 34) u54 54) u98 98),(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z2869,Z4859⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5253,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1247 96),(R Z6726 u54 54),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2165,(R Z7537 u18 18),Z2165,Z2165⟩,Z3319⟩,⟨⟨Z512,Z5671,Z512,Z512⟩,⟨(R u96 Z1446 96),(R (R Z6982 u34 34) u98 98),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2334,Z7711,Z2334,Z2334⟩,Z3566⟩,⟨⟨Z719,(R (R Z6063 u34 34) u98 98),Z719,Z719⟩,⟨(R u32 Z1582 32),(R Z7199 u58 58),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2481 112),Z3872⟩,⟨⟨(R (R Z1067 u17 17) u53 53),(R Z6400 u18 18),(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R Z1948 u54 54),(R Z7400 u18 18),(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R (R Z3020 u51 51) u57 57),Z4932⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5293,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1335,(R Z6805 u18 18),Z1335,Z1335⟩,⟨Z2219,Z7574,Z2219,Z2219⟩,Z3357⟩,⟨⟨Z565,Z5760,Z565,Z565⟩,⟨Z1497,(R (R Z7058 u34 34) u98 98),Z1497,Z1497⟩,⟨(R u48 Z2360 48),(R (R Z7747 u34 34) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3665⟩,⟨⟨Z771,Z6120,Z771,Z771⟩,⟨(R u96 Z1647 96),(R (R Z7256 u34 34) u98 98),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u117 (R u113 Z2712 113) 117),Z4740⟩,⟨⟨Z1137,(R (R Z6455 u34 34) u98 98),Z1137,Z1137⟩,⟨Z2001,Z7435,Z2001,Z2001⟩,(R Z3104 u116 116),Z5068⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5393,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1374,(R (R Z6847 u34 34) u98 98),Z1374,Z1374⟩,⟨(R u48 Z2249 48),(R (R Z7633 u34 34) u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3434⟩,⟨⟨Z620,Z5871,Z620,Z620⟩,⟨Z1517,(R (R Z7097 u34 34) u98 98),Z1517,Z1517⟩,⟨(R u48 Z2405 48),(R Z7773 u58 58),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3733⟩,⟨⟨(R u66 Z923 66),Z6206,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7318 u18 18),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2787,Z4775⟩,⟨⟨Z1175,(R (R Z6533 u34 34) u98 98),Z1175,Z1175⟩,⟨Z2026,(R Z7492 u18 18),Z2026,Z2026⟩,(R (R Z3180 u54 54) u58 58),Z5127⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23405 ok23405)
