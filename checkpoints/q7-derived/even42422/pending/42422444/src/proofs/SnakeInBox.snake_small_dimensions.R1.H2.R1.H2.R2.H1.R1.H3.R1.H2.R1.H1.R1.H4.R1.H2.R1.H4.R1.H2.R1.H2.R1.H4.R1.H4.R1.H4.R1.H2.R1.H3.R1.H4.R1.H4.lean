import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1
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
private def s28375 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 7600896307069098344464) (lf 22541666230281) (lf 22541666230281)) (node (lf 101717107957911) (lf 7895990182247599030312) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164759) (lf 9371909871923351961676) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204713140411) (lf 10334978060) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 118209782210711) (lf 7379508360984463310872) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124085) (lf 9298239969427482083368) (lf 4094124085) (lf 4094124085)) (node (lf 6241755165) (lf 97867339808780) (lf 6241755165) (lf 6241755165)) (node (lf 3457297) (lf 129753512460308) (lf 3457297) (lf 3457297))) (node (node (lf 8191210140627843072142) (lf 9371729701549977747484) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 47834058006599) (lf 9150422825756193669166) (lf 47834058006599) (lf 47834058006599)) (node (lf 991273) (lf 1157562553255018518) (lf 991273) (lf 991273)) (node (lf 3391829) (lf 115460130095146) (lf 3391829) (lf 3391829))) (node (node (lf 105015105904807) (lf 7379481342685233922078) (lf 105015105904807) (lf 105015105904807)) (node (lf 122609439662223) (lf 9371900852629469298742) (lf 122609439662223) (lf 122609439662223)) (node (lf 16577896691) (lf 1157560355573907498) (lf 16577896691) (lf 16577896691)) (lf 9297843639466133225488))) (node (node (node (lf 1216014783430656015) (lf 9298113855443775946768) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 9076653868811560468630) (lf 7822239234749645635624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901657) (lf 9150666037728258162766) (lf 8120901657) (lf 8120901657)) (node (lf 1711438235534327868) (lf 6272568603073497448462) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 1269787) (lf 7896134288639582126104) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 7822230229749414133804) (lf 12684992669) (lf 12684992669)) (node (lf 6376054863) (lf 1157522970298957838) (lf 6376054863) (lf 6376054863)) (node (lf 3408159) (lf 93468555034646) (lf 3408159) (lf 3408159))) (node (node (lf 127005338443943) (lf 7600896313666168111132) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270279) (lf 7896161322331974303790) (lf 14564270279) (lf 14564270279)) (node (lf 9224444023324234301610) (lf 141303619993626) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211631) (lf 15839313990) (lf 3211631) (lf 3211631))) (node (node (lf 3288719401) (lf 9150404802561591132190) (lf 3288719401) (lf 3288719401)) (node (lf 14027448525) (lf 7822338323837052616762) (lf 14027448525) (lf 14027448525)) (node (lf 136905641074869) (lf 141303620354118) (lf 136905641074869) (lf 136905641074869)) (lf 9371648630159615164432))) (node (node (node (lf 82209907429036952849072136) (lf 9371648634557661675544) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622825) (lf 7600959370658021179432) (lf 16711622825) (lf 16711622825)) (node (lf 67626072694811) (lf 9372062999808240975958) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578824415) (lf 130851414065166) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 981886983952629915) (lf 7600770212876601507868) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819292335) (lf 9371846803936382615596) (lf 12819292335) (lf 12819292335)) (node (lf 729169) (lf 91270269943828) (lf 729169) (lf 729169)) (node (lf 3522863) (lf 7748398205363540017174) (lf 3522863) (lf 3522863))) (node (node (lf 32438747504683) (lf 9371864809538799108124) (lf 32438747504683) (lf 32438747504683)) (node (lf 128657491869899) (lf 7600896326860307644468) (lf 128657491869899) (lf 128657491869899)) (node (lf 62129856700463) (lf 2105580) (lf 62129856700463) (lf 62129856700463)) (node (lf 3187075) (lf 15973843054) (lf 3187075) (lf 3187075))) (node (node (lf 16174686353) (lf 7896134291938117009438) (lf 16174686353) (lf 16174686353)) (node (lf 119861130461395) (lf 8855419042361449857082) (lf 119861130461395) (lf 119861130461395)) (node (lf 140204444672231) (lf 141303218012270) (lf 140204444672231) (lf 140204444672231)) (lf 7822176171160722800656))) (node (node (node (lf 679987) (lf 7600815246673852039192) (lf 679987) (lf 679987)) (node (lf 138001394393243) (lf 9298086847040151207976) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003407790235) (lf 270344) (lf 138003407790235) (lf 138003407790235)) (node (lf 3219847) (lf 10334978068) (lf 3219847) (lf 3219847))) (node (node (lf 34636696870935) (lf 6641602571436743295004) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548465) (lf 9371927868729675431980) (lf 1548465) (lf 1548465)) (node (lf 9445732885817342951584) (lf 1157509776696098838) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3211591) (lf 137449289236506) (lf 3211591) (lf 3211591))) (node (node (lf 103365905588394) (lf 9371927859933582409756) (lf 103365905588394) (lf 103365905588394)) (node (lf 61028197556239) (lf 8043618185729653817398) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773255855) (lf 141303083221030) (lf 140203773255855) (lf 140203773255855)) (lf 3441023)) (node (node (lf 1387141674337476628) (lf 6641602578033813061672) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 1761367) (lf 8855401035659521736776) (lf 1761367) (lf 1761367)) (node (lf 136905775554777) (lf 10066509832) (lf 136905775554777) (lf 136905775554777)) (lf 6641611572038928285712)))) (node (node (node (node (lf 1188989886728896521) (lf 7600959357463881646096) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 105015642841239) (lf 9297942731852075089960) (lf 105015642841239) (lf 105015642841239)) (node (lf 8191327264458147414166) (lf 7896161339924160348238) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204578660539) (lf 1933324) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 117659959230615) (lf 7379517368183718068248) (lf 117659959230615) (lf 117659959230615)) (node (lf 4094074925) (lf 9372080988917983051816) (lf 4094074925) (lf 4094074925)) (node (lf 16980353243) (lf 141301337702412) (lf 16980353243) (lf 16980353243)) (node (lf 3375385) (lf 945849385739436052) (lf 3375385) (lf 3375385))) (node (node (lf 270361) (lf 7527082315773431414812) (lf 270361) (lf 270361)) (node (lf 118211393167559) (lf 8855337970971087274030) (lf 118211393167559) (lf 118211393167559)) (node (lf 7583899689) (lf 1157516374034399258) (lf 7583899689) (lf 7583899689)) (node (lf 3424599) (lf 135251339690026) (lf 3424599) (lf 3424599))) (node (node (lf 131403384971407) (lf 8043564129339985739806) (lf 131403384971407) (lf 131403384971407)) (node (lf 8191291231262545068174) (lf 9298122883533751631926) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846348531) (lf 1157540564901183538) (lf 16846348531) (lf 16846348531)) (lf 6346382602065745772560))) (node (node (node (lf 113811198713999) (lf 9372026932528314974224) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825639465) (lf 9150404808059149271080) (lf 3825639465) (lf 3825639465)) (node (lf 14564384921) (lf 9372081009808703979598) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513900345131196) (lf 8781325797102559870990) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3959660571) (lf 8855392002071987912728) (lf 3959660571) (lf 3959660571)) (node (lf 4228341807) (lf 6863008545114027376684) (lf 4228341807) (lf 4228341807)) (node (lf 8523603999) (lf 1157536164438687758) (lf 8523603999) (lf 8523603999)) (node (lf 3211559) (lf 115458787917846) (lf 3211559) (lf 3211559))) (node (node (lf 1035927981531660455) (lf 9150422815860589019164) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1486237360290627659) (lf 9371909855430677545006) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 139104396091597) (lf 11141390374) (lf 139104396091597) (lf 139104396091597)) (node (lf 3309935) (lf 137452242026566) (lf 3309935) (lf 3309935))) (node (node (lf 3288670225) (lf 7600896314765679738910) (lf 3288670225) (lf 3288670225)) (node (lf 16174948557) (lf 7896134307331279798330) (lf 16174948557) (lf 16174948557)) (node (lf 1117027414004367540) (lf 945866981079924810) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 6862900443329807499280))) (node (node (node (lf 936845490254913678) (lf 7379409281792660979736) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 67624059232307) (lf 8855337967672552390696) (lf 67624059232307) (lf 67624059232307)) (node (lf 121510733439179) (lf 9298276025712291807322) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445881521099733975230) (lf 7748380186566983991310) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 33537051025429) (lf 9297870667660967264284) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325167) (lf 8043699245025388494892) (lf 17114325167) (lf 17114325167)) (node (lf 1827025) (lf 97867339808788) (lf 1827025) (lf 1827025)) (node (lf 3359031) (lf 8781596017478249103382) (lf 3359031) (lf 3359031))) (node (node (lf 163831125229611) (lf 9298086840443081441308) (lf 163831125229611) (lf 163831125229611)) (node (lf 1495245659191222284) (lf 7600977391653600460852) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1648386740299874350) (lf 17248993398) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3309947) (lf 16376512622) (lf 3309947) (lf 3309947))) (node (node (lf 3691421747) (lf 7896161313535881281566) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 9150666026733141884986) (lf 1744981) (lf 1744981)) (node (lf 136905775440055) (lf 141304023318650) (lf 136905775440055) (lf 136905775440055)) (lf 9297915697060171284496))) (node (node (node (lf 29139004497941) (lf 8855193843688383250456) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001528610987) (lf 9298113868637915480104) (lf 138001528610987) (lf 138001528610987)) (node (lf 9224371956933029609626) (lf 111061479538696) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3416479) (lf 11408850964) (lf 3416479) (lf 3416479))) (node (node (lf 52231030431771) (lf 7600833263271384809500) (lf 52231030431771) (lf 52231030431771)) (node (lf 1515681) (lf 9371756733043346669614) (lf 1515681) (lf 1515681)) (node (lf 16242262246) (lf 765700457405693974) (lf 16242262246) (lf 16242262246)) (node (lf 3342663) (lf 97867675353126) (lf 3342663) (lf 3342663))) (node (node (lf 129754989985965) (lf 6420223629252828135454) (lf 129754989985965) (lf 129754989985965)) (node (lf 114912858300615) (lf 9371783759039157452854) (lf 114912858300615) (lf 114912858300615)) (node (lf 9372026984762365821102) (lf 1125991177113255974) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 5756068777307456864272)) (node (node (lf 134152768102578) (lf 7527046293573482151976) (lf 134152768102578) (lf 134152768102578)) (node (lf 65426780905495) (lf 8855419050058031251528) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153058410315055288) (lf 13288128520) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 7895990169053459496976)))) (node (node (node (node (lf 42334217707533) (lf 8043699229632225706000) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015642742935) (lf 7527082322370501181480) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798001593970114710) (lf 8855401038958056620110) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372081034554964132026) (lf 801734195516096524) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 84628054252200188107210772) (lf 9297978751853001097240) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107741) (lf 7527055302971760164908) (lf 8389107741) (lf 8389107741)) (node (lf 14832803997) (lf 725164211931660302) (lf 14832803997) (lf 14832803997)) (node (lf 3490073) (lf 945864778902454292) (lf 3490073) (lf 3490073))) (node (node (lf 1319065) (lf 9371756723147742019612) (lf 1319065) (lf 1319065)) (node (lf 117661570236615) (lf 9371864819434403758126) (lf 117661570236615) (lf 117661570236615)) (node (lf 15906726091) (lf 891801247240732698) (lf 15906726091) (lf 15906726091)) (node (lf 3318163) (lf 115460666966066) (lf 3318163) (lf 3318163))) (node (node (lf 7010555477762724118670) (lf 8043591150937750011934) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781650092016033906830) (lf 9371927874227233570870) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 1157560356110778418) (lf 16846315699) (lf 16846315699)) (lf 7379400270195359711248))) (node (node (node (lf 113261375783055) (lf 6641530511643681980440) (lf 113261375783055) (lf 113261375783055)) (node (lf 12416639157) (lf 7822257249148155150376) (lf 12416639157) (lf 12416639157)) (node (lf 16711885001) (lf 9371927890719907987540) (lf 16711885001) (lf 16711885001)) (node (lf 2089087) (lf 8781343811501069385742) (lf 2089087) (lf 2089087))) (node (node (lf 50031738740763) (lf 9371909843336049639448) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341879) (lf 8043600165833586163756) (lf 8523341879) (lf 8523341879)) (node (lf 14967070879) (lf 1157555955648282638) (lf 14967070879) (lf 14967070879)) (node (lf 3195179) (lf 135249997512726) (lf 3195179) (lf 3195179))) (node (node (lf 2751782921) (lf 7822320292945868685340) (lf 2751782921) (lf 2751782921)) (node (lf 181425459019851) (lf 9371927869829187059758) (lf 181425459019851) (lf 181425459019851)) (node (lf 1135039063399416012) (lf 11946696754) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3482023) (lf 16376217674) (lf 3482023) (lf 3482023))) (node (node (lf 11879702697) (lf 8855274911780210950174) (lf 11879702697) (lf 11879702697)) (node (lf 16174948497) (lf 9298086856935755857978) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511255) (lf 141303620386890) (lf 69827109511255) (lf 69827109511255)) (lf 8043492064049366286352))) (node (node (node (lf 221205) (lf 9297870665461944008728) (lf 221205) (lf 221205)) (node (lf 67623924949035) (lf 7822338313941447966760) (lf 67623924949035) (lf 67623924949035)) (node (lf 122610245066955) (lf 9372081028500401651824) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056895) (lf 765694402843820052) (lf 1056895) (lf 1056895))) (node (node (lf 51131384569883) (lf 7379454319987958022172) (lf 51131384569883) (lf 51131384569883)) (node (lf 499761) (lf 8043708252224643252268) (lf 499761) (lf 499761)) (node (lf 1810641) (lf 115459526115348) (lf 1810641) (lf 1810641)) (node (lf 3350935) (lf 97866870046746) (lf 3350935) (lf 3350935))) (node (node (lf 102266259734699) (lf 9371900838335818137628) (lf 102266259734699) (lf 102266259734699)) (node (lf 15906480331) (lf 9371864822732938641460) (lf 15906480331) (lf 15906480331)) (node (lf 132507192058063) (lf 1157518573862993958) (lf 132507192058063) (lf 132507192058063)) (node (lf 3416479) (lf 137455463252086) (lf 3416479) (lf 3416479))) (node (node (lf 102266796671155) (lf 9371909846634584522782) (lf 102266796671155) (lf 102266796671155)) (node (lf 1531274456747122708) (lf 8855365006862502707272) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 135805189939383) (lf 141303754948726) (lf 135805189939383) (lf 135805189939383)) (lf 6862963493724590800912))) (node (node (node (lf 1237015) (lf 7822194189957278826520) (lf 1237015) (lf 1237015)) (node (lf 138001260109979) (lf 9150548923247225389096) (lf 138001260109979) (lf 138001260109979)) (node (lf 6241869909) (lf 141303753916424) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 14093533204) (lf 3547567) (lf 3547567))) (node (node (lf 87421577519247) (lf 9297933718055750565916) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105505) (lf 7822239238048180518958) (lf 2105505) (lf 2105505)) (node (lf 16577781959) (lf 1157536164975558678) (lf 16577781959) (lf 16577781959)) (node (lf 3260747) (lf 15839051814) (lf 3260747) (lf 3260747))) (node (node (lf 61026049810447) (lf 7822176178857304195102) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858267791) (lf 7896125297933001785398) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192107185) (lf 891806195512819754) (lf 132507192107185) (lf 132507192107185)) (lf 6420151563962208682000)) (node (node (lf 31339772796967) (lf 8043555127638289121320) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415315) (lf 9298239987019668127816) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827377979451) (lf 1998856) (lf 69827377979451) (lf 69827377979451)) (lf 7527082309176361648144)))) (node (node (node (node (lf 43432789811215) (lf 8043708236831480463376) (lf 43432789811215) (lf 43432789811215)) (node (lf 9076653869361651925158) (lf 9371756729744811786280) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401625) (lf 8855419053356566134862) (lf 5973401625) (lf 5973401625)) (node (lf 1711438235534573660) (lf 9529622542) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 118757994471574) (lf 7822320290746845429784) (lf 118757994471574) (lf 118757994471574)) (node (lf 16980091067) (lf 6862999537914772619308) (lf 16980091067) (lf 16980091067)) (node (lf 1826911) (lf 747686058359308302) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 84672461881366) (lf 3440925) (lf 3440925))) (node (node (lf 161631296618535) (lf 8043600157037493141532) (lf 161631296618535) (lf 161631296618535)) (node (lf 1646665) (lf 8855364992568851546158) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 1157540563290570778) (lf 16040943787) (lf 16040943787)) (node (lf 3473761) (lf 135251876560946) (lf 3473761) (lf 3473761))) (node (node (lf 8781505959783715618958) (lf 7822239229252087496734) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436448841) (lf 9298276005921082507318) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576213) (lf 945864784204152902) (lf 139104664576213) (lf 139104664576213)) (lf 7895909104260166680592))) (node (node (node (lf 9346855575561) (lf 7526974227183351070744) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622761) (lf 9150422822457658785832) (lf 12416622761) (lf 12416622761)) (node (lf 67626206978075) (lf 9150566962934502342742) (lf 67626206978075) (lf 67626206978075)) (node (lf 115457138711701987074490430) (lf 108861181181966) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 120409073885339) (lf 6420178592157042720796) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325111) (lf 7896044227642150830124) (lf 12819325111) (lf 12819325111)) (node (lf 17114587343) (lf 88521021014036) (lf 17114587343) (lf 17114587343)) (node (lf 3326251) (lf 8781397859094644441110) (lf 3326251) (lf 3326251))) (node (node (lf 12349415590) (lf 7600977378459460927516) (lf 12349415590) (lf 12349415590)) (node (lf 1053962173398221003) (lf 6863008549512073887796) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1135039063399170220) (lf 17248600134) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3424633) (lf 130855977467986) (lf 3424633) (lf 3424633))) (node (node (lf 11879686289) (lf 7600959365160463040542) (lf 11879686289) (lf 11879686289)) (node (lf 1522266157846528083) (lf 8855401027962940342330) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1684415537855774774) (lf 1157555960211685458) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 6641584550441164013584))) (node (node (node (lf 417815) (lf 6641584554839210524696) (lf 417815) (lf 417815)) (node (lf 103916399648939) (lf 7896134297435675148328) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003676356763) (lf 137449759055994) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105599) (lf 945838390622994452) (lf 2105599) (lf 2105599))) (node (node (lf 990895282853224602) (lf 7895963154052764991516) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564849) (lf 9371900847131911159852) (lf 1564849) (lf 1564849)) (node (lf 2105561) (lf 141303216979988) (lf 2105561) (lf 2105561)) (node (lf 3473729) (lf 15838953498) (lf 3473729) (lf 3473729))) (node (node (lf 1417261) (lf 9371909845535072895004) (lf 1417261) (lf 1417261)) (node (lf 1062970472298815690) (lf 9371900851529957670964) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 140203773485263) (lf 909818394999078950) (lf 140203773485263) (lf 140203773485263)) (node (lf 3539325) (lf 8781596026274342125606) (lf 3539325) (lf 3539325))) (node (node (lf 133053390700723) (lf 9371927861033094037534) (lf 133053390700723) (lf 133053390700723)) (node (lf 134705007206611) (lf 7896161336625625464904) (lf 134705007206611) (lf 134705007206611)) (node (lf 9150697582724241866934) (lf 747675606019325960) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 7822194185559232315408))) (node (node (node (lf 47830836387863) (lf 7379481339386699038744) (lf 47830836387863) (lf 47830836387863)) (node (lf 9224227824150620029082) (lf 9150566937645734903848) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241820749) (lf 88521021014028) (lf 6241820749) (lf 6241820749)) (node (lf 3211535) (lf 16509747220) (lf 3211535) (lf 3211535))) (node (node (lf 7010483411371519295630) (lf 7600842270470639566876) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1745097) (lf 9371765740242601426990) (lf 1745097) (lf 1745097)) (node (lf 991345) (lf 1157555956185153558) (lf 991345) (lf 991345)) (node (lf 3457357) (lf 137450094542886) (lf 3457357) (lf 3457357))) (node (node (lf 97318524510351) (lf 6862963501421172195358) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813078204559) (lf 8855364996966898057270) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731837104) (lf 1157540564364312618) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 7526956208386795044880)) (node (node (lf 65424633159703) (lf 7379481348182792060968) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068499) (lf 7896161338824648720460) (lf 135804653068499) (lf 135804653068499)) (node (lf 1702428837122097210) (lf 1071947978161569800) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 9371756716550672252944))))) (node (node (node (node (node (lf 40133852274697) (lf 7822257235954015617040) (lf 40133852274697) (lf 40133852274697)) (node (lf 101717107859607) (lf 8043564134837543878696) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 9371927886321861476428) (lf 122609976533143) (lf 122609976533143)) (node (lf 139105067032763) (lf 11140382732) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 100066162573463) (lf 7527082313574408159256) (lf 100066162573463) (lf 100066162573463)) (node (lf 4094124077) (lf 9372026945722454507560) (lf 4094124077) (lf 4094124077)) (node (lf 8389369885) (lf 108862456250380) (lf 8389369885) (lf 8389369885)) (node (lf 3490065) (lf 1071947978161569812) (lf 3490065) (lf 3490065))) (node (node (lf 1318945) (lf 6715425576528734748700) (lf 1318945) (lf 1318945)) (node (lf 179225630408775) (lf 9297996778346138517550) (lf 179225630408775) (lf 179225630408775)) (node (lf 598057) (lf 10805788698) (lf 598057) (lf 598057)) (node (lf 3424597) (lf 15839084586) (lf 3424597) (lf 3424597))) (node (node (lf 96218744414351) (lf 7600842271570151194654) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532684431) (lf 8043744286519220420662) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846332147) (lf 1157562554597195818) (lf 16846332147) (lf 16846332147)) (lf 9371630615761105649680))) (node (node (node (lf 1216014783430770703) (lf 9371900831738748370960) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1515577) (lf 7896026211044618059816) (lf 1515577) (lf 1515577)) (node (lf 14564384981) (lf 9298239990318203011150) (lf 14564384981) (lf 14564384981)) (node (lf 139105067245805) (lf 7305586271203111387150) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 2080612379) (lf 8855364980474223640600) (lf 2080612379) (lf 2080612379)) (node (lf 16980091053) (lf 7896017206044386557996) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 891801246435426318) (lf 8523604055) (lf 8523604055)) (node (lf 3490079) (lf 97866601611286) (lf 3490079) (lf 3490079))) (node (node (lf 127005875314855) (lf 7822257242551085383708) (lf 127005875314855) (lf 127005875314855)) (node (lf 118761216090310) (lf 9371900848231422787630) (lf 118761216090310) (lf 118761216090310)) (node (lf 139104396091627) (lf 1157560354500165658) (lf 139104396091627) (lf 139104396091627)) (node (lf 3244399) (lf 130855172161606) (lf 3244399) (lf 3244399))) (node (node (lf 3288719377) (lf 9297978755151535980574) (lf 3288719377) (lf 3288719377)) (node (lf 14027448521) (lf 8043699252721969889338) (lf 14027448521) (lf 14027448521)) (node (lf 139104664330421) (lf 1157560357452955718) (lf 139104664330421) (lf 139104664330421)) (lf 6198817656675055681552))) (node (node (node (lf 82209907429036952849055752) (lf 6198817661073102192664) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622809) (lf 7822320299542938452008) (lf 16711622809) (lf 16711622809)) (node (lf 67626072629275) (lf 9372081014206750490710) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578824383) (lf 16375726094) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 119859250954395) (lf 7822131141761518780444) (lf 119859250954395) (lf 119859250954395)) (node (lf 12819292319) (lf 7600977387255553949740) (lf 12819292319) (lf 12819292319)) (node (lf 106390194915959185433296928) (lf 141298384551956) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391797) (lf 7305712376390724501526) (lf 3391797) (lf 3391797))) (node (node (lf 1342104577880981547) (lf 7896134290838605381660) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1679437) (lf 8043618184630142189620) (lf 1679437) (lf 1679437)) (node (lf 69826438094895) (lf 17248927854) (lf 69826438094895) (lf 69826438094895)) (node (lf 3219847) (lf 1999084) (lf 3219847) (lf 3219847))) (node (node (lf 8855234388183685070992) (lf 8043708244528061857822) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 133055269994707) (lf 9150566947541339553850) (lf 133055269994707) (lf 133055269994707)) (node (lf 140204444672215) (lf 17248977132) (lf 140204444672215) (lf 140204444672215)) (lf 7895963147455695224848))) (node (node (node (lf 10109185075051814371348) (lf 7822176175558769311768) (lf 10109185075051814371348) (lf 10109185075051814371348)) (node (lf 105015911276715) (lf 9371873823335123632168) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956933029675210) (lf 1318920) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3252619) (lf 747682203089190932) (lf 3252619) (lf 3252619))) (node (node (lf 52228882915351) (lf 6862963500321660567580) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548449) (lf 7527082325669036064814) (lf 1548449) (lf 1548449)) (node (lf 1925351) (lf 10805755926) (lf 1925351) (lf 1925351)) (node (lf 3227975) (lf 1062940781859618842) (lf 3227975) (lf 3227975))) (node (node (lf 129754184655018) (lf 9372026939125384740892) (lf 129754184655018) (lf 129754184655018)) (node (lf 61028197523471) (lf 8855274924974350483510) (lf 61028197523471) (lf 61028197523471)) (node (lf 9372026984762366017742) (lf 1157555957258895398) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3473791)) (node (node (lf 134702591025331) (lf 6715389554328785485864) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426781003847) (lf 9150548940839411433544) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410315284696) (lf 10334978056) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 6862972500923845558288)))) (node (node (node (node (lf 1188989886728962057) (lf 7822320286348798918672) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 100617327796375) (lf 9371729708147047514152) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 8043735292514105196622) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372081034555501134042) (lf 16509747212) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 117659959279767) (lf 7600878297068635340824) (lf 117659959279767) (lf 117659959279767)) (node (lf 4094074909) (lf 6641611587432091074604) (lf 4094074909) (lf 4094074909)) (node (lf 14832853149) (lf 17248911372) (lf 14832853149) (lf 14832853149)) (node (lf 3408153) (lf 891810587452260372) (lf 3408153) (lf 3408153))) (node (node (lf 270353) (lf 7822230220953321111580) (lf 270353) (lf 270353)) (node (lf 127007486189767) (lf 9150485876150976970798) (lf 127007486189767) (lf 127007486189767)) (node (lf 8120770601) (lf 765700457674129434) (lf 8120770601) (lf 8120770601)) (node (lf 3473751) (lf 137450362978346) (lf 3473751) (lf 3473751))) (node (node (lf 105015105872015) (lf 8855220868584682405918) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781587041621250719886) (lf 8855419040162426601526) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16577880275) (lf 141303083319346) (lf 16577880275) (lf 16577880275)) (lf 6420169578360718196752))) (node (node (node (lf 113811198828687) (lf 5829873772398985314328) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825639449) (lf 7379535391378320605224) (lf 3825639449) (lf 3825639449)) (node (lf 14564368585) (lf 8855401042256591503444) (lf 14564368585) (lf 14564368585)) (node (lf 9445872513900345000124) (lf 84671925010446) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 50031738724379) (lf 9371900836136794882072) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341791) (lf 7600878308063751618604) (lf 4228341791) (lf 4228341791)) (node (lf 14967070935) (lf 945844441963970574) (lf 14967070935) (lf 14967070935)) (node (lf 3227943) (lf 15838920726) (lf 3227943) (lf 3227943))) (node (node (lf 126455515512999) (lf 9297996768450533867548) (lf 126455515512999) (lf 126455515512999)) (node (lf 1486237360290627659) (lf 8855419035764380090414) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 139104396091565) (lf 17248337958) (lf 139104396091565) (lf 139104396091565)) (node (lf 3342703) (lf 115462277578826) (lf 3342703) (lf 3342703))) (node (node (lf 7583703081) (lf 7822257243650597011486) (lf 7583703081) (lf 7583703081)) (node (lf 14027432081) (lf 8043708259921224646714) (lf 14027432081) (lf 14027432081)) (node (lf 1135041812513849524) (lf 1157540566511796298) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 7379409277394614468624))) (node (node (node (lf 936845490254913678) (lf 7600770210677578252312) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 67624059232283) (lf 9150485872852442087464) (lf 67624059232283) (lf 67624059232283)) (node (lf 138003542139091) (lf 9372063002007264231514) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445881521099197104318) (lf 693636807732150292) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 51129237069845) (lf 9371657643955939688476) (lf 51129237069845) (lf 51129237069845)) (node (lf 516157) (lf 9371864818334892130348) (lf 516157) (lf 516157)) (node (lf 2105567) (lf 108862456250388) (lf 2105567) (lf 2105567)) (node (lf 3424567) (lf 134156257509398) (lf 3424567) (lf 3424567))) (node (node (lf 102816082665643) (lf 9371873816738053865500) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027432139) (lf 7822338320538517733428) (lf 14027432139) (lf 14027432139)) (node (lf 140203907735787) (lf 16778535034) (lf 140203907735787) (lf 140203907735787)) (node (lf 3342715) (lf 137454926381166) (lf 3342715) (lf 3342715))) (node (node (lf 102816619602099) (lf 8043735266125826129950) (lf 102816619602099) (lf 102816619602099)) (node (lf 48933972369429) (lf 9298239979323086733370) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905775308983) (lf 141303620681838) (lf 136905775308983) (lf 136905775308983)) (lf 9371702673355143708688))) (node (node (node (lf 46731190542357) (lf 9371702677753190219800) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001528610971) (lf 9371900844932887904296) (lf 138001528610971) (lf 138001528610971)) (node (lf 9224362949183415074970) (lf 115459526115336) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3449251) (lf 11945787412) (lf 3449251) (lf 3449251))) (node (node (lf 86441664369572614550798358) (lf 7822194192156302082076) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105529) (lf 6863008546213539004462) (lf 2105529) (lf 2105529)) (node (lf 16577847527) (lf 1157518572789252118) (lf 16577847527) (lf 16577847527)) (node (lf 3457353) (lf 108862791794726) (lf 3457353) (lf 3457353))) (node (node (lf 1433647) (lf 6715371534432717832222) (lf 1433647) (lf 1433647)) (node (lf 131405666967755) (lf 8855337975369133785142) (lf 131405666967755) (lf 131405666967755)) (node (lf 9372026984762097385646) (lf 1157562554328760358) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 5829855753602429288464)) (node (node (lf 134153036538034) (lf 7600833269868454576168) (lf 134153036538034) (lf 134153036538034)) (node (lf 103366625961301253300994070) (lf 9150566955237920948296) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153058410180837560) (lf 13556596744) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 8855220860888101011472)))) (node (node (node (node (lf 42334217805837) (lf 9371864802941729341456) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802505322663) (lf 7600869298665473605672) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 9150548944137946316878) (lf 1777753) (lf 1777753)) (node (lf 9298289549712696230074) (lf 909820588183601164) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054252200188107210760) (lf 9371765728147973521432) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107381) (lf 7600842279266732589100) (lf 12685107381) (lf 12685107381)) (node (lf 16980353229) (lf 1157509776159227918) (lf 16980353229) (lf 16980353229)) (node (lf 3522841) (lf 945866977925742612) (lf 3522841) (lf 3522841))) (node (node (lf 1319057) (lf 6863008536317934354460) (lf 1319057) (lf 1319057)) (node (lf 126457663258823) (lf 7822347324439237607470) (lf 126457663258823) (lf 126457663258823)) (node (lf 15906726059) (lf 1157533966220705818) (lf 15906726059) (lf 15906726059)) (node (lf 3375457) (lf 15839150130) (lf 3375457) (lf 3375457))) (node (node (lf 8781505959783715651750) (lf 6863008537417445982238) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465229) (lf 9150666024534118629430) (lf 5436465229) (lf 5436465229)) (node (lf 16309182643) (lf 1157562555134066738) (lf 16309182643) (lf 16309182643)) (lf 7526974222785304559632))) (node (node (node (lf 927837191354318991) (lf 6715317487938654404632) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639145) (lf 7896044225443127574568) (lf 12416639145) (lf 12416639145)) (node (lf 14564270233) (lf 9298239993616737894484) (lf 14564270233) (lf 14564270233)) (node (lf 69827243729007) (lf 91268994875406) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 6107389979) (lf 9298239960631389061144) (lf 6107389979) (lf 6107389979)) (node (lf 4228243487) (lf 9371765739143089799212) (lf 4228243487) (lf 4228243487)) (node (lf 14967038159) (lf 141303619895310) (lf 14967038159) (lf 14967038159)) (node (lf 3244331) (lf 137449020801046) (lf 3244331) (lf 3244331))) (node (node (lf 101166882300070) (lf 7896107269240841109532) (lf 101166882300070) (lf 101166882300070)) (node (lf 120410416455883) (lf 9150666020136072118318) (lf 120410416455883) (lf 120410416455883)) (node (lf 1135039063399415980) (lf 17248436274) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3252619) (lf 135253487173706) (lf 3252619) (lf 3252619))) (node (node (lf 11879702673) (lf 9150422816960100646942) (lf 11879702673) (lf 11879702673)) (node (lf 8855378520966094717072) (lf 9371873833230728282170) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69827109511223) (lf 1157560357721391178) (lf 69827109511223) (lf 69827109511223)) (lf 8855148803294062952464))) (node (node (node (lf 417813) (lf 9371657641756916432920) (lf 417813) (lf 417813)) (node (lf 67623924949019) (lf 7896125290236420390952) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003676356819) (lf 9372081032898448162936) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056893) (lf 801723200399654932) (lf 1056893) (lf 1056893))) (node (node (lf 85837127663781805736280084) (lf 7527028272577902870556) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788214909369626001440) (lf 9371873825534146887724) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105565) (lf 115457378631700) (lf 2105565) (lf 2105565)) (node (lf 3375425) (lf 108861986488346) (lf 3375425) (lf 3375425))) (node (node (lf 128654538801323) (lf 8043744272225569259548) (lf 128654538801323) (lf 128654538801323)) (node (lf 130306960629963) (lf 8043708256622689763380) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507192058031) (lf 1157522971909570598) (lf 132507192058031) (lf 132507192058031)) (node (lf 3441021) (lf 7748398214159633039398) (lf 3441021) (lf 3441021))) (node (node (lf 1089973376620331187) (lf 8855419026968287068190) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14564368595) (lf 9150512912042392404040) (lf 14564368595) (lf 14564368595)) (node (lf 9372063017957968363734) (lf 141304023384186) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 7379472327789397770256))) (node (node (node (lf 2080579607) (lf 7895981166252251250712) (lf 2080579607) (lf 2080579607)) (node (lf 138001260044443) (lf 9298122875837170237480) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241869901) (lf 137449758998536) (lf 6241869901) (lf 6241869901)) (node (lf 3178761) (lf 1933332) (lf 3178761) (lf 3178761))) (node (node (lf 122606218076303) (lf 9371720694350722990108) (lf 122606218076303) (lf 122606218076303)) (node (lf 9445588753034933305504) (lf 7896026214343152943150) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16577781927) (lf 1157540563022135318) (lf 16577781927) (lf 16577781927)) (node (lf 3293515) (lf 130853024677926) (lf 3293515) (lf 3293515))) (node (node (lf 61026049777679) (lf 7895963155152276619294) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967695) (lf 8043699250522946633782) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507191877809) (lf 1157533967294447658) (lf 132507191877809) (lf 132507191877809)) (lf 6641512492847125954576)) (node (node (lf 30239992635415) (lf 9371720700947792756776) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 9372026963314640552008) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727731871803) (lf 16509747208) (lf 68727731871803) (lf 68727731871803)) (lf 7822230214356251344912)))) (node (node (node (node (lf 43433863553039) (lf 9371873810140984098832) (lf 43433863553039) (lf 43433863553039)) (node (lf 9076653869361651925142) (lf 6863008542915004121128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385289) (lf 9150566958536455831630) (lf 5973385289) (lf 5973385289)) (node (lf 1711438235534573628) (lf 747675606019375118) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 972878685320454294) (lf 7896107267041817853976) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685058221) (lf 7379508371979579588652) (lf 12685058221) (lf 12685058221)) (node (lf 6376087639) (lf 1157516373229092878) (lf 6376087639) (lf 6376087639)) (node (lf 3473693) (lf 6125012669280108625942) (lf 3473693) (lf 3473693))) (node (node (lf 161631833489447) (lf 9150404801462079504412) (lf 161631833489447) (lf 161631833489447)) (node (lf 4899528713) (lf 9150512897748741242926) (lf 4899528713) (lf 4899528713)) (node (lf 16846250187) (lf 129753177866266) (lf 16846250187) (lf 16846250187)) (node (lf 3490145) (lf 137450899849266) (lf 3490145) (lf 3490145))) (node (node (lf 8781505959233624260750) (lf 7896026205547059920926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436448785) (lf 9372062982216054931510) (lf 5436448785) (lf 5436448785)) (node (lf 139104664576181) (lf 1157540566243360838) (lf 139104664576181) (lf 139104664576181)) (lf 8043483056850111528976))) (node (node (node (lf 44531361898505) (lf 7895909108658213191704) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416622745) (lf 9297996775047603634216) (lf 12416622745) (lf 12416622745)) (node (lf 67626341195803) (lf 9298140915524447191126) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578889967) (lf 111060204470286) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 120409073901723) (lf 6641539521041959993372) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325103) (lf 8043618180232095678508) (lf 12819325103) (lf 12819325103)) (node (lf 14966972575) (lf 141297579147284) (lf 14966972575) (lf 14966972575)) (node (lf 3391789) (lf 1098969578610147350) (lf 3391789) (lf 3391789))) (node (node (lf 101166882300070) (lf 7822338307344378200092) (lf 101166882300070) (lf 101166882300070)) (node (lf 119860593524939) (lf 7527091336166825705524) (lf 119860593524939) (lf 119860593524939)) (node (lf 1957999) (lf 17248632906) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 16376283218) (lf 3449251) (lf 3449251))) (node (node (lf 16174686381) (lf 9150485867354883948574) (lf 16174686381) (lf 16174686381)) (node (lf 120410953392339) (lf 9150548933142830039098) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204444672243) (lf 141303620452434) (lf 140204444672243) (lf 140204444672243)) (lf 7379454313390888255504))) (node (node (node (lf 679959) (lf 6715371531134182948888) (lf 679959) (lf 679959)) (node (lf 103916399648923) (lf 8043708250025619996712) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407855819) (lf 88520215609352) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105597) (lf 1071939182068416532) (lf 2105597) (lf 2105597))) (node (node (lf 120958896832669) (lf 8043537106642709839900) (lf 120958896832669) (lf 120958896832669)) (node (lf 1564833) (lf 8043744281021662281772) (lf 1564833) (lf 1564833)) (node (lf 1777825) (lf 141303753916436) (lf 1777825) (lf 1777825)) (node (lf 3506497) (lf 130852219371546) (lf 3506497) (lf 3506497))) (node (node (lf 11068316686594672508940) (lf 8855419025868775440412) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1695823) (lf 9371909858729212428340) (lf 1695823) (lf 1695823)) (node (lf 131407411798191) (lf 1157536166049300518) (lf 131407411798191) (lf 131407411798191)) (node (lf 3359103) (lf 134156257640486) (lf 3359103) (lf 3359103))) (node (node (lf 11363464596172608782356) (lf 9372026940224896368670) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 16443416787) (lf 8855392028460266979400) (lf 16443416787) (lf 16443416787)) (node (lf 9372063017957162926262) (lf 1071934784021839880) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 7895981161854204739600))) (node (node (node (lf 47832447000599) (lf 7600842268271616311320) (lf 47832447000599) (lf 47832447000599)) (node (lf 9224227824150619963546) (lf 9298140890235679752232) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389369941) (lf 91270269943820) (lf 8389369941) (lf 8389369941)) (node (lf 3244303) (lf 16778215444) (lf 3244303) (lf 3244303))) (node (node (lf 8191075032088930599054) (lf 7895990175650529263644) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1745101) (lf 7896044228741662457902) (lf 1745101) (lf 1745101)) (node (lf 925769) (lf 141303619960854) (lf 925769) (lf 925769)) (node (lf 3457359) (lf 97867943788586) (lf 3457359) (lf 3457359))) (node (node (lf 97318524477583) (lf 7600833264370896437278) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439694991) (lf 9150512902146787754038) (lf 122609439694991) (lf 122609439694991)) (node (lf 9445818464107209818288) (lf 141303083253802) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 7600743184681767469072)) (node (node (lf 93696104730989123407855654) (lf 7527055300772736909352) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609976631447) (lf 8043735291414593568844) (lf 122609976631447) (lf 122609976631447)) (node (lf 1702429936633724986) (lf 129755660206088) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 7822239221555506102288))))) (node (node (node (node (node (lf 40134926016521) (lf 7896044212248988041232) (lf 40134926016521) (lf 40134926016521)) (node (lf 135802102669479) (lf 8855220874082240544808) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 9372026965513663807564) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204578791643) (lf 13288128524) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 117658348617879) (lf 8043591147639215128600) (lf 117658348617879) (lf 117658348617879)) (node (lf 4094124061) (lf 9298275998224501112872) (lf 4094124061) (lf 4094124061)) (node (lf 14832853205) (lf 111061479538700) (lf 14832853205) (lf 14832853205)) (node (lf 3522833) (lf 1107976775717404692) (lf 3522833) (lf 3522833))) (node (node (lf 270367) (lf 6862999529118679597084) (lf 270367) (lf 270367)) (node (lf 179226167279687) (lf 9371783754641110941742) (lf 179226167279687) (lf 179226167279687)) (node (lf 8121098313) (lf 17248239642) (lf 8121098313) (lf 8121098313)) (node (lf 3490133) (lf 130853293113386) (lf 3490133) (lf 3490133))) (node (node (lf 131403384971431) (lf 7822203200455068467230) (lf 131403384971431) (lf 131403384971431)) (node (lf 131406606491791) (lf 8855401025763917086774) (lf 131406606491791) (lf 131406606491791)) (node (lf 16443662547) (lf 1157533967831318578) (lf 16443662547) (lf 16443662547)) (lf 5829873768000938803216))) (node (node (node (lf 96217938927759) (lf 9298122862643030704144) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825655861) (lf 8043600163634562908200) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 9298276019115222040654) (lf 14564384969) (lf 14564384969)) (node (lf 139105067245757) (lf 7453160223793056235534) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 32437673631771) (lf 9371873814539030609944) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091037) (lf 8043591158634331406380) (lf 16980091037) (lf 16980091037)) (node (lf 6376054815) (lf 1157533965415399438) (lf 6376054815) (lf 6376054815)) (node (lf 3522847) (lf 108861718052886) (lf 3522847) (lf 3522847))) (node (node (lf 127005875364007) (lf 8043618171436002656284) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 8855401021365870575662) (lf 1663051) (lf 1663051)) (node (lf 139104127639757) (lf 1157562553523453978) (lf 139104127639757) (lf 139104127639757)) (node (lf 3260783) (lf 16376184902) (lf 3260783) (lf 3260783))) (node (node (lf 3288703017) (lf 7379535385880762466334) (lf 3288703017) (lf 3288703017)) (node (lf 16174948559) (lf 9371864826031473524794) (lf 16174948559) (lf 16174948559)) (node (lf 1135043461982863572) (lf 1126008769299300422) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 6346391609265000529936))) (node (node (node (lf 114910844559503) (lf 6420178589958019465240) (lf 114910844559503) (lf 114910844559503)) (node (lf 9150418326558640242840) (lf 7896107275837910876200) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 104576584825608357357961242) (lf 9150666044325327929434) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445881521099734106334) (lf 135249460641806) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 119859250970779) (lf 7895918118056491204636) (lf 119859250970779) (lf 119859250970779)) (node (lf 17114325175) (lf 7822338316140471222316) (lf 17114325175) (lf 17114325175)) (node (lf 1827037) (lf 93469293232148) (lf 1827037) (lf 1827037)) (node (lf 3424565) (lf 1098976175680012310) (lf 3424565) (lf 3424565))) (node (node (lf 163830319906859) (lf 8043708243428550230044) (lf 163830319906859) (lf 163830319906859)) (node (lf 1495245659191222346) (lf 9371783757939645825076) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 1648386740367253582) (lf 1999009) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3244411) (lf 16510713974) (lf 3244411) (lf 3244411))) (node (node (lf 1466419) (lf 8855364983772758523934) (lf 1466419) (lf 1466419)) (node (lf 133055538430163) (lf 9298140900131284402234) (lf 133055538430163) (lf 133055538430163)) (node (lf 140204444672183) (lf 141303754883190) (lf 140204444672183) (lf 140204444672183)) (lf 8043537100045640073232))) (node (node (node (lf 1946361877) (lf 7895963151853741735960) (lf 1946361877) (lf 1946361877)) (node (lf 105015911276699) (lf 7896161319033439420456) (lf 105015911276699) (lf 105015911276699)) (node (lf 8191345281055680184474) (lf 91270269943816) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3318163) (lf 801725399422943252) (lf 3318163) (lf 3318163))) (node (node (lf 34636696870927) (lf 7379472334386467536924) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105533) (lf 7600869301964008489006) (lf 2105533) (lf 2105533)) (node (lf 1990887) (lf 17248206870) (lf 1990887) (lf 1990887)) (node (lf 3260743) (lf 1098969578878582810) (lf 3260743) (lf 3260743))) (node (node (lf 1062952877965025450) (lf 9372062967922403770396) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 100949364644900102929465414) (lf 9150422830154240180278) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9372026984762366017710) (lf 141303620091942) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3506559)) (node (node (lf 134702859460787) (lf 6862963506918730334248) (lf 134702859460787) (lf 134702859460787)) (node (lf 47834326425623) (lf 9298122893429356281928) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315284664) (lf 11408850952) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 7379481334988652527632)))) (node (node (node (node (lf 24740957921293) (lf 9150485859658302554128) (lf 24740957921293) (lf 24740957921293)) (node (lf 135801968418983) (lf 6715425583125804515368) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076770979996205891734) (lf 9371900865823608832078) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9372081034555501134010) (lf 16778215436) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1253401) (lf 7822239225953552613400) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 6862972516317008347180) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 137449758998540) (lf 14832804045) (lf 14832804045)) (node (lf 3424537) (lf 134152364376084) (lf 3424537) (lf 3424537))) (node (node (lf 1319071) (lf 7896017197248293535772) (lf 1319071) (lf 1319071)) (node (lf 127008023060679) (lf 9371846805035894243374) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040960235) (lf 1157518573057687578) (lf 16040960235) (lf 16040960235)) (node (lf 3391835) (lf 108863597101106) (lf 3391835) (lf 3391835))) (node (node (lf 131404458746023) (lf 9371729702649489375262) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092566125297806) (lf 9150566945342316298294) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880243) (lf 1157555958064201778) (lf 16577880243) (lf 16577880243)) (lf 6641530507245635469328))) (node (node (node (lf 95668115996815) (lf 6198808653873847435288) (lf 95668115996815) (lf 95668115996815)) (node (lf 3825541145) (lf 7527109343968265453608) (lf 3825541145) (lf 3825541145)) (node (lf 16711885013) (lf 9298122900026426048596) (lf 16711885013) (lf 16711885013)) (node (lf 9445872513899808129212) (lf 7305604285601620901902) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3959676955) (lf 8855401009271242670104) (lf 3959676955) (lf 3959676955)) (node (lf 8523341883) (lf 7822239236948668891180) (lf 8523341883) (lf 8523341883)) (node (lf 14967070927) (lf 1157540562485264398) (lf 14967070927) (lf 14967070927)) (node (lf 3309863) (lf 130851950936086) (lf 3309863) (lf 3309863))) (node (node (lf 126456052383911) (lf 9371783744745506291740) (lf 126456052383911) (lf 126456052383911)) (node (lf 181424653697099) (lf 9150566940944269787182) (lf 181424653697099) (lf 181424653697099)) (node (lf 132507057627309) (lf 11409825834) (lf 132507057627309) (lf 132507057627309)) (node (lf 3375473) (lf 15839346762) (lf 3375473) (lf 3375473))) (node (node (lf 7583703057) (lf 7896044219945569435678) (lf 7583703057) (lf 7583703057)) (node (lf 16174948553) (lf 8855364999165921312826) (lf 16174948553) (lf 16174948553)) (node (lf 1135043461982617780) (lf 141303083515978) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 7822131135164449013776))) (node (node (node (lf 114361021759633) (lf 7822131139562495524888) (lf 114361021759633) (lf 114361021759633)) (node (lf 67624193450011) (lf 9298059825442386935848) (lf 67624193450011) (lf 67624193450011)) (node (lf 121510733439131) (lf 9298276037806919712880) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445881518900173848766) (lf 10066509844) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 33537051025421) (lf 6346436651858344083484) (lf 33537051025421) (lf 33537051025421)) (node (lf 516153) (lf 7822347323339725979692) (lf 516153) (lf 516153)) (node (lf 1826977) (lf 141300532297748) (lf 1826977) (lf 1826977)) (node (lf 3359035) (lf 91269800181786) (lf 3359035) (lf 3359035))) (node (node (lf 129205167038635) (lf 7896161312436369653788) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323595) (lf 7896125296833490157620) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507192090831) (lf 17249026170) (lf 132507192090831) (lf 132507192090831)) (node (lf 3375485) (lf 16510779510) (lf 3375485) (lf 3375485))) (node (node (lf 133602945179827) (lf 8043744273325080887326) (lf 133602945179827) (lf 133602945179827)) (node (lf 51132995624981) (lf 9298276008120105762874) (lf 51132995624981) (lf 51132995624981)) (node (lf 135805995245751) (lf 1157560360137310318) (lf 135805995245751) (lf 135805995245751)) (lf 6420241635954756255760))) (node (node (node (lf 46732801155093) (lf 6641602569237720039448) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816351084699) (lf 8043744278822639026216) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 141303216979976) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3482023) (lf 13288128532) (lf 3482023) (lf 3482023))) (node (node (lf 86441664369572614550798350) (lf 7895981168451274506268) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1450145) (lf 7379517380278345973806) (lf 1450145) (lf 1450145)) (node (lf 16040911047) (lf 1157522970835828758) (lf 16040911047) (lf 16040911047)) (node (lf 3195211) (lf 111061815083046) (lf 3195211) (lf 3195211))) (node (node (lf 25841409253391) (lf 6862945487022662680606) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858300559) (lf 9150485880549023481910) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 801734202965245994) (lf 1974385) (lf 1974385)) (lf 6198790635077291409424)) (node (node (lf 134153036562613) (lf 7822194198753371848744) (lf 134153036562613) (lf 134153036562613)) (node (lf 103367511432038939215151126) (lf 9371927884122838220872) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056315) (lf 14093533192) (lf 2056315) (lf 2056315)) (lf 9371729694952907980816)))) (node (node (node (node (lf 1171471) (lf 7822347307946563190800) (lf 1171471) (lf 1171471)) (node (lf 135801968320663) (lf 7822230227550390878248) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401685) (lf 9298122896727891165262) (lf 5973401685) (lf 5973401685)) (node (lf 9372076526007534436538) (lf 945866977925742604) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 84628054252200188107194376) (lf 7379535382582227583000) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107373) (lf 7822203208151649861676) (lf 12685107373) (lf 12685107373)) (node (lf 14832738461) (lf 10805690382) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 1071972167417741332) (lf 3375389) (lf 3375389))) (node (node (lf 1368103) (lf 7527091322972686172188) (lf 1368103) (lf 1368103)) (node (lf 126458200129735) (lf 7896134300734210031662) (lf 126458200129735) (lf 126458200129735)) (node (lf 16846282987) (lf 1157536165243994138) (lf 16846282987) (lf 16846282987)) (node (lf 3408225) (lf 130853829984306) (lf 3408225) (lf 3408225))) (node (node (lf 8781442908838841073806) (lf 7379517371482252951582) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436465225) (lf 9298239977124063477814) (lf 5436465225) (lf 5436465225)) (node (lf 9224480056519836713138) (lf 909835987185123398) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 7600761199080276983824))) (node (node (node (lf 113261375897743) (lf 6862891440528599253016) (lf 113261375897743) (lf 113261375897743)) (node (lf 12416639129) (lf 8043618178033072422952) (lf 12416639129) (lf 12416639129)) (node (lf 16711884953) (lf 9372026969911710318676) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711704186634616894) (lf 93468018163726) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 102815008792731) (lf 9372026936926361485336) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341871) (lf 7600896322462261133356) (lf 8523341871) (lf 8523341871)) (node (lf 17114587351) (lf 1157560353694859278) (lf 17114587351) (lf 17114587351)) (node (lf 3260715) (lf 6272640665065582018582) (lf 3260715) (lf 3260715))) (node (node (lf 101166882300070) (lf 8855337961075482624028) (lf 101166882300070) (lf 101166882300070)) (node (lf 129207314784459) (lf 9372062977818008420398) (lf 129207314784459) (lf 129207314784459)) (node (lf 1080994218401956012) (lf 13288128545) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3277175) (lf 137452510462026) (lf 3277175) (lf 3277175))) (node (node (lf 16174686383) (lf 9297996769550045495326) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 8043735281518988918842) (lf 1728595) (lf 1728595)) (node (lf 66528440148023) (lf 1157562556744679498) (lf 66528440148023) (lf 66528440148023)) (lf 6346436645261274316816))) (node (node (node (lf 679957) (lf 6346436649659320827928) (lf 679957) (lf 679957)) (node (lf 67623924883483) (lf 8043699242826365239336) (lf 67623924883483) (lf 67623924883483)) (node (lf 122610245066907) (lf 10805583892) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056889) (lf 891795194289242132) (lf 1056889) (lf 1056889))) (node (node (lf 85837127663781805736280076) (lf 7600815248872875294748) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564861) (lf 7896161321232462676012) (lf 1564861) (lf 1564861)) (node (lf 1810593) (lf 141301337702420) (lf 1810593) (lf 1810593)) (node (lf 3408193) (lf 111061009776666) (lf 3408193) (lf 3408193))) (node (node (lf 128655344107691) (lf 8855401011470265925660) (lf 128655344107691) (lf 128655344107691)) (node (lf 15906513101) (lf 9371873829932193398836) (lf 15906513101) (lf 15906513101)) (node (lf 140203907735759) (lf 891803996489564198) (lf 140203907735759) (lf 140203907735759)) (node (lf 3473789) (lf 1098976176753754150) (lf 3473789) (lf 3473789))) (node (node (lf 133053122248883) (lf 9150566932148176764958) (lf 133053122248883) (lf 133053122248883)) (node (lf 134704738771155) (lf 9298086864632337252424) (lf 134704738771155) (lf 134704738771155)) (node (lf 9372063017957968363702) (lf 1157562559697469558) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 7527046280379342618640))) (node (node (node (lf 3691192343) (lf 8043555118842196099096) (lf 3691192343) (lf 3691192343)) (node (lf 7010609527555859234970) (lf 9371909852132142661672) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389369947) (lf 88520215609356) (lf 8389369947) (lf 8389369947)) (node (lf 3293449) (lf 15972810772) (lf 3293449) (lf 3293449))) (node (node (lf 105014031999119) (lf 6715398554930970476572) (lf 105014031999119) (lf 105014031999119)) (node (lf 14295867593) (lf 8855256906177794457646) (lf 14295867593) (lf 14295867593)) (node (lf 15503777959) (lf 129753177833494) (lf 15503777959) (lf 15503777959)) (node (lf 3342667) (lf 16375922726) (lf 3342667) (lf 3342667))) (node (node (lf 91277957943850287122137102) (lf 9150341752166807830558) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609439695047) (lf 9371864823832450269238) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507057660081) (lf 1157536166317735978) (lf 132507057660081) (lf 132507057660081)) (lf 6715299469142098378768)) (node (node (lf 65424633258023) (lf 6641611585233067819048) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415255) (lf 9298276015816687157320) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827243499579) (lf 16778215432) (lf 69827243499579) (lf 69827243499579)) (lf 7896017190651223769104)))) (node (node (node (node (lf 43433863667727) (lf 7896161305839299887120) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076626847213796245654) (lf 7379517376979811090472) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385241) (lf 9298140911126400680014) (lf 5973385241) (lf 5973385241)) (node (lf 14020102025499227422780) (lf 82472901722126) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 972878685320454294) (lf 8855337958876459368472) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685058205) (lf 7527082324569524437036) (lf 12685058205) (lf 12685058205)) (node (lf 8523604059) (lf 765700456868823054) (lf 8523604059) (lf 8523604059)) (node (lf 3490077) (lf 6567734527049943171094) (lf 3490077) (lf 3490077))) (node (node (lf 161631833538599) (lf 9297978754052024352796) (lf 161631833538599) (lf 161631833538599)) (node (lf 12101460473106039095304) (lf 9298086850338686091310) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16846250155) (lf 141303083122714) (lf 16846250155) (lf 16846250155)) (node (lf 3514795) (lf 111063962566726) (lf 3514795) (lf 3514795))) (node (node (lf 1450033) (lf 8043600158137004769310) (lf 1450033) (lf 1450033)) (node (lf 5436416017) (lf 8855337977568157040698) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028053) (lf 141303083483206) (lf 139104933028053) (lf 139104933028053)) (lf 8855139796094808195088))) (node (node (node (lf 44531361882121) (lf 8043483061248158040088) (lf 44531361882121) (lf 44531361882121)) (node (lf 16711622837) (lf 9371783751342576058408) (lf 16711622837) (lf 16711622837)) (node (lf 67626072694859) (lf 9371927891819419615318) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578889951) (lf 115458251046926) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 102265185861787) (lf 6715326497336932417564) (lf 102265185861787) (lf 102265185861787)) (node (lf 12819325087) (lf 9297996777246626889772) (lf 12819325087) (lf 12819325087)) (node (lf 761937) (lf 1318932) (lf 761937) (lf 761937)) (node (lf 3457325) (lf 9076545764274534137878) (lf 3457325) (lf 3457325))) (node (node (lf 12349472937) (lf 7896125283639350624284) (lf 12349472937) (lf 12349472937)) (node (lf 128656686547147) (lf 9371765743541136310324) (lf 128656686547147) (lf 128656686547147)) (node (lf 69826572574799) (lf 17248698450) (lf 69826572574799) (lf 69826572574799)) (node (lf 3506553) (lf 135254024044626) (lf 3506553) (lf 3506553))) (node (node (lf 11879653521) (lf 8043699237328807100446) (lf 11879653521) (lf 11879653521)) (node (lf 133605361377491) (lf 9298122885732774887482) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775538391) (lf 1157560358258262098) (lf 136905775538391) (lf 136905775538391)) (lf 7527028265980833103888))) (node (node (node (lf 417819) (lf 7379454317788934766616) (lf 417819) (lf 417819)) (node (lf 138001394393267) (lf 8855364989270316662824) (lf 138001394393267) (lf 138001394393267)) (node (lf 120410684874907) (lf 10804690952) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105593) (lf 134150485098516) (lf 2105593) (lf 2105593))) (node (node (lf 1302559) (lf 9297915703657241051164) (lf 1302559) (lf 1302559)) (node (lf 2105535) (lf 9298122878036193493036) (lf 2105535) (lf 2105535)) (node (lf 2105553) (lf 137449758998548) (lf 2105553) (lf 2105553)) (node (lf 3522881) (lf 16375824410) (lf 3522881) (lf 3522881))) (node (node (lf 1351112876781576204) (lf 9150566931048665137180) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 61028197556295) (lf 9371927873127721943092) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203773452495) (lf 945847192018108454) (lf 140203773452495) (lf 140203773452495)) (node (lf 3383707) (lf 7453376411968333201450) (lf 3383707) (lf 3383707))) (node (node (lf 1387141674337476658) (lf 9372062969021915398174) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 16443449557) (lf 9298113886230101524552) (lf 16443449557) (lf 16443449557)) (node (lf 9372058511608756486326) (lf 163848) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 8043555114444149587984))) (node (node (node (lf 5838725143) (lf 7895990173451506008088) (lf 5838725143) (lf 5838725143)) (node (lf 9224218816401005428890) (lf 9371927866530652176424) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241820701) (lf 141298384551948) (lf 6241820701) (lf 6241820701)) (node (lf 3293455) (lf 765703198936973332) (lf 3293455) (lf 3293455))) (node (node (lf 8191210140627843104918) (lf 8855220867485170778140) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14228750536) (lf 8043618181331607306286) (lf 14228750536) (lf 14228750536)) (node (lf 925737) (lf 1157560354231730198) (lf 925737) (lf 925737)) (node (lf 3293523) (lf 108863060230186) (lf 3293523) (lf 3293523))) (node (node (lf 131403519221927) (lf 8043555122140730982430) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405532717199) (lf 9371873831031705026614) (lf 131405532717199) (lf 131405532717199)) (node (lf 1153054011731607728) (lf 1157555957527330858) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 7822104113566684741648)) (node (node (lf 93696104730989123407855638) (lf 7600842277067709333544) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 9371900864724097204300) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204713140459) (lf 9529573388) (lf 140204713140459) (lf 140204713140459)) (lf 7896026197850478526480))))) (node (node (node (node (node (lf 40134926082057) (lf 8043618164838932889616) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015642841255) (lf 9150368779262130241576) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061571270) (lf 9372062994310682837068) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204578791611) (lf 14093533196) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 963870386419859607) (lf 9371756720948718764056) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107771) (lf 9372062974519473537064) (lf 8389107771) (lf 8389107771)) (node (lf 14832853197) (lf 115459526115340) (lf 14832853197) (lf 14832853197)) (node (lf 3391763) (lf 1125991174495322132) (lf 3391763) (lf 3391763))) (node (node (lf 270365) (lf 7379508363183486566428) (lf 270365) (lf 270365)) (node (lf 179226167328839) (lf 7600959373956556062766) (lf 179226167328839) (lf 179226167328839)) (node (lf 8121098281) (lf 747686059164614682) (lf 8121098281) (lf 8121098281)) (node (lf 3539285) (lf 16375955498) (lf 3539285) (lf 3539285))) (node (node (lf 105015105904783) (lf 7895990176750040891422) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092566125297862) (lf 9150548930943806783542) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662515) (lf 1157536166854606898) (lf 16443662515) (lf 16443662515)) (lf 6198808649475800924176))) (node (node (node (lf 113810124972175) (lf 9371927853336512643088) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825655833) (lf 8855256902879259574312) (lf 3825655833) (lf 3825655833)) (node (lf 16711885015) (lf 9372062995410194464846) (lf 16711885015) (lf 16711885015)) (node (lf 139105067180221) (lf 7748308128972945932302) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 50029859676187) (lf 7896161310237346398232) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341815) (lf 9371756731943835041836) (lf 4228341815) (lf 4228341815)) (node (lf 8523604047) (lf 909815644944941070) (lf 8523604047) (lf 8523604047)) (node (lf 3162407) (lf 111060741341206) (lf 3162407) (lf 3162407))) (node (node (lf 100067236446375) (lf 8855274910680699322396) (lf 100067236446375) (lf 100067236446375)) (node (lf 50033081294923) (lf 9150548926545760272430) (lf 50033081294923) (lf 50033081294923)) (node (lf 130307900154029) (lf 11140382753) (lf 130307900154029) (lf 130307900154029)) (node (lf 3285391) (lf 135253218738246) (lf 3285391) (lf 3285391))) (node (node (lf 3288702993) (lf 7527109338470707314718) (lf 3288702993) (lf 3288702993)) (node (lf 14027432137) (lf 7822347331036307374138) (lf 14027432137) (lf 14027432137)) (node (lf 1135043461982863540) (lf 1157562556476244038) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 6420178585559972954128))) (node (node (node (lf 114359947894926) (lf 6862900447727854010392) (lf 114359947894926) (lf 114359947894926)) (node (lf 1531963) (lf 8043681228427855724584) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 9298239996915272777818) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445881521099734106302) (lf 137448483930126) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 15944730714125) (lf 8043492070646436053020) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819226783) (lf 7896125292435443646508) (lf 12819226783) (lf 12819226783)) (node (lf 1827033) (lf 141298653020180) (lf 1827033) (lf 1827033)) (node (lf 3506485) (lf 9224173760060007530518) (lf 3506485) (lf 3506485))) (node (node (lf 163831125213227) (lf 8855364982673246896156) (lf 163831125213227) (lf 163831125213227)) (node (lf 12249052440094493458444) (lf 7822320306140008218676) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1648379043718479918) (lf 2105588) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3277179) (lf 16779149434) (lf 3277179) (lf 3277179))) (node (node (lf 32439284441139) (lf 9371873817837565493278) (lf 32439284441139) (lf 32439284441139)) (node (lf 133055538446547) (lf 9371927876426256826426) (lf 133055538446547) (lf 133055538446547)) (node (lf 136905775440087) (lf 137454792482938) (lf 136905775440087) (lf 136905775440087)) (lf 9150341744470226436112))) (node (node (node (lf 5704458261) (lf 8043537104443686584344) (lf 5704458261) (lf 5704458261)) (node (lf 138001528610995) (lf 8043735271623384268840) (lf 138001528610995) (lf 138001528610995)) (node (lf 9224371956933029675162) (lf 108862456250376) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3350935) (lf 11140382740) (lf 3350935) (lf 3350935))) (node (node (lf 52228882915343) (lf 7527046286976412385308) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515697) (lf 8043591159733843034158) (lf 1515697) (lf 1515697)) (node (lf 1990891) (lf 1157516373765963798) (lf 1990891) (lf 1990891)) (node (lf 3293511) (lf 93469628776486) (lf 3293511) (lf 3293511))) (node (node (lf 129754989961386) (lf 9372080982320913285148) (lf 129754989961386) (lf 129754989961386)) (node (lf 100949364644900102929432590) (lf 9297996782744185028662) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855513644349823500462) (lf 1157560355305472038) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539327)) (node (node (lf 103366442524850) (lf 7379472340983537303592) (lf 103366442524850) (lf 103366442524850)) (node (lf 65426781003799) (lf 9371909869724328706120) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445854497302812229816) (lf 11945787400) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 7822203192758487072784)))) (node (node (node (node (lf 42333143965709) (lf 9371846788543219826704) (lf 42333143965709) (lf 42333143965709)) (node (lf 135801968418967) (lf 7379508369780556333096) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061472918) (lf 8043744299713359953998) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9372081034555501002938) (lf 909818389160312844) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 13745439023113) (lf 7896026202248525037592) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107757) (lf 7379481350381815316524) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 88520215658510) (lf 16980353237) (lf 16980353237)) (node (lf 3473689) (lf 1125997771565187092) (lf 3473689) (lf 3473689))) (node (node (lf 1319069) (lf 8043591149838238384156) (lf 1319069) (lf 1319069)) (node (lf 127008023109831) (lf 7822338317239982850094) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 1157522971104264218) (lf 16846266603) (lf 16846266603)) (node (lf 3539291) (lf 111062620389426) (lf 3539291) (lf 3539291))) (node (node (lf 131403384938639) (lf 6862999530218191224862) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125265038) (lf 9298140897932261146678) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846315731) (lf 141303620190258) (lf 16846315731) (lf 16846315731)) (lf 6862891436130552741904))) (node (node (node (lf 113260302041231) (lf 6346382606463792283672) (lf 113260302041231) (lf 113260302041231)) (node (lf 8120639513) (lf 7600896320263237877800) (lf 8120639513) (lf 8120639513)) (node (lf 14564368537) (lf 9371909876321398472788) (lf 14564368537) (lf 14564368537)) (node (lf 9445872510601273245884) (lf 7453178238191565750286) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6107160603) (lf 9298122867041077215256) (lf 6107160603) (lf 6107160603)) (node (lf 4228309023) (lf 7896026213243641315372) (lf 4228309023) (lf 4228309023)) (node (lf 17114587355) (lf 141303083024398) (lf 17114587355) (lf 17114587355)) (node (lf 3326247) (lf 16375791638) (lf 3326247) (lf 3326247))) (node (node (lf 126456052433063) (lf 7600959364060951412764) (lf 126456052433063) (lf 126456052433063)) (node (lf 181425459003467) (lf 9298140893534214635566) (lf 181425459003467) (lf 181425459003467)) (node (lf 139104127393965) (lf 17248370730) (lf 139104127393965) (lf 139104127393965)) (node (lf 3457393) (lf 130855440597066) (lf 3457393) (lf 3457393))) (node (node (lf 11879702701) (lf 8043618172535514284062) (lf 11879702701) (lf 11879702701)) (node (lf 14027399313) (lf 9150512904345811009594) (lf 14027399313) (lf 14027399313)) (node (lf 2023543) (lf 1157555959674814538) (lf 2023543) (lf 2023543)) (lf 7895918111459421437968))) (node (node (node (lf 188437) (lf 8043492068447412797464) (lf 188437) (lf 188437)) (node (lf 32439015923739) (lf 9371846801737359360040) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733373595) (lf 9372063014101892137072) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105473) (lf 747680004065902612) (lf 2105473) (lf 2105473))) (node (node (lf 51129237069837) (lf 6641584557038233780252) (lf 51129237069837) (lf 51129237069837)) (node (lf 516145) (lf 7896134299634698403884) (lf 516145) (lf 516145)) (node (lf 1810649) (lf 111061479538708) (lf 1810649) (lf 1810649)) (node (lf 3391803) (lf 93468823470106) (lf 3391803) (lf 3391803))) (node (node (lf 129205167055019) (lf 8043735265026314502172) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832738507) (lf 8043699249423435006004) (lf 14832738507) (lf 14832738507)) (node (lf 140203907735783) (lf 765703206922960934) (lf 140203907735783) (lf 140203907735783)) (node (lf 3391869) (lf 16779214970) (lf 3391869) (lf 3391869))) (node (node (lf 133603213631667) (lf 9298122870339612098590) (lf 133603213631667) (lf 133603213631667)) (node (lf 12544200349672429731860) (lf 9372062984415078187066) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140204310192311) (lf 1157562559160598638) (lf 140204310192311) (lf 140204310192311)) (lf 6641602564839673528336))) (node (node (node (lf 46732801187861) (lf 7379472332187444281368) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001260109995) (lf 8855401018067335692328) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 17248976904) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 13556596756) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572614550765582) (lf 8043555121041219354652) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105521) (lf 7600878309163263246382) (lf 2105521) (lf 2105521)) (node (lf 16040911015) (lf 1157533965952270358) (lf 16040911015) (lf 16040911015)) (node (lf 3244363) (lf 115459861659686) (lf 3244363) (lf 3244363))) (node (node (lf 61026049810471) (lf 7527028273677414498334) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967751) (lf 7822338321638029361206) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577380161132323012656) (lf 1157522972178006058) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 6346364587667236257808)) (node (node (lf 1499191) (lf 7895981175048344272936) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 9150666034429723279432) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827377979483) (lf 1933320) (lf 69827377979483) (lf 69827377979483)) (lf 7379508356586416799760)))) (node (node (node (node (lf 25840603766799) (lf 7896134284241535614992) (lf 25840603766799) (lf 25840603766799)) (node (lf 7010591510958326464662) (lf 7896017203845363302440) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401673) (lf 9371909873022863589454) (lf 5973401673) (lf 5973401673)) (node (lf 2072701) (lf 129755928674316) (lf 2072701) (lf 2072701))) (node (node (lf 101165808427158) (lf 8043618169236979400728) (lf 101165808427158) (lf 101165808427158)) (node (lf 12685107357) (lf 6715425585324827770924) (lf 12685107357) (lf 12685107357)) (node (lf 16980353181) (lf 17248141326) (lf 16980353181) (lf 16980353181)) (node (lf 3391773) (lf 1126015363751493652) (lf 3391773) (lf 3391773))) (node (node (lf 30239724216359) (lf 7896026204447548293148) (lf 30239724216359) (lf 30239724216359)) (node (lf 126458200178887) (lf 8043708253324154880046) (lf 126458200178887) (lf 126458200178887)) (node (lf 16040943819) (lf 945844442769276954) (lf 16040943819) (lf 16040943819)) (node (lf 3440993) (lf 16376021042) (lf 3440993) (lf 3440993))) (node (node (lf 8781505959783715651726) (lf 7600878300367170224158) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436465169) (lf 9372026953419035902006) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028083) (lf 1157536168196784198) (lf 139104933028083) (lf 139104933028083)) (lf 7822122127965194256400))) (node (node (node (lf 1187857) (lf 7379400274593406222360) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 8855274917277769089064) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 8855419057754612645974) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186097745982) (lf 97866064740366) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 120407194837147) (lf 6346391615862070296604) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341855) (lf 7822257251347178405932) (lf 8523341855) (lf 8523341855)) (node (lf 14967038111) (lf 1157562552718147598) (lf 14967038111) (lf 14967038111)) (node (lf 3309867) (lf 1062940781591183382) (lf 3309867) (lf 3309867))) (node (node (lf 11812544678) (lf 9298059818845317169180) (lf 11812544678) (lf 11812544678)) (node (lf 129207314800843) (lf 9372080992216517935150) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135037413930401964) (lf 13288874054) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3408249) (lf 15839412306) (lf 3408249) (lf 3408249))) (node (node (lf 11879686313) (lf 9371783745845017919518) (lf 11879686313) (lf 11879686313)) (node (lf 50033618231379) (lf 8043744288718243676218) (lf 50033618231379) (lf 50033618231379)) (node (lf 69826975031351) (lf 141303083581522) (lf 69826975031351) (lf 69826975031351)) (lf 6420223621556246741008))) (node (node (node (lf 221207) (lf 6420223625954293252120) (lf 221207) (lf 221207)) (node (lf 94905178124558541550665754) (lf 9371864816135868874792) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003676356811) (lf 141303753916449) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056881) (lf 909809593067159572) (lf 1056881) (lf 1056881))) (node (node (lf 85837127663781805736230924) (lf 7822176177757792567324) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564857) (lf 8043735273822407524396) (lf 1564857) (lf 1564857)) (node (lf 1777873) (lf 17248911380) (lf 1777873) (lf 1777873)) (node (lf 3440961) (lf 115459056353306) (lf 3440961) (lf 3440961))) (node (node (lf 128655344124075) (lf 9298122869240100470812) (lf 128655344124075) (lf 128655344124075)) (node (lf 15906611405) (lf 8043735278220454035508) (lf 15906611405) (lf 15906611405)) (node (lf 132507191861423) (lf 1157533967026012198) (lf 132507191861423) (lf 132507191861423)) (node (lf 3506557) (lf 1062964971921096742) (lf 3506557) (lf 3506557))) (node (node (lf 133053390684339) (lf 9298140884738121613342) (lf 133053390684339) (lf 133053390684339)) (node (lf 14832804051) (lf 9371873840927309676616) (lf 14832804051) (lf 14832804051)) (node (lf 9372063017957968232630) (lf 9529573384) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 7600833256674315042832))) (node (node (node (lf 30238650343447) (lf 6715398552731947221016) (lf 30238650343447) (lf 30238650343447)) (node (lf 9224227824150620029098) (lf 8855419032465845207080) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241869853) (lf 10804690956) (lf 6241869853) (lf 6241869853)) (node (lf 3326217) (lf 1998868) (lf 3326217) (lf 3326217))) (node (node (lf 122606218043535) (lf 7527055294175667142684) (lf 122606218043535) (lf 122606218043535)) (node (lf 1679561) (lf 9150404811357684154414) (lf 1679561) (lf 1679561)) (node (lf 1108016365720617126) (lf 141303083089942) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391821) (lf 135251071254566) (lf 3391821) (lf 3391821))) (node (node (lf 97318524510375) (lf 6420241643651337650206) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405532717255) (lf 7896134305132256542774) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011731837136) (lf 945849391041364010) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 7379382255796850196496)) (node (node (lf 65424633258007) (lf 6862972514117985091624) (lf 65424633258007) (lf 65424633258007)) (node (lf 122609976631495) (lf 9372062992111659581512) (lf 122609976631495) (lf 122609976631495)) (node (lf 1702429936701104218) (lf 891803990382395400) (lf 1702429936701104218) (lf 1702429936701104218)) (lf 8043591143241168617488)))) (node (node (node (node (lf 1215997190170869775) (lf 8855391997673941401616) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 9076653869361651826838) (lf 7527091329569755938856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973286937) (lf 9371927887421373104206) (lf 5973286937) (lf 5973286937)) (node (lf 14020102025499227422780) (lf 6124994650483552600078) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 118759605141657) (lf 9298059816646293913624) (lf 118759605141657) (lf 118759605141657)) (node (lf 16980091061) (lf 7600869300864496861228) (lf 16980091061) (lf 16980091061)) (node (lf 6376087583) (lf 1157518572252381198) (lf 6376087583) (lf 6376087583)) (node (lf 3359007) (lf 91269531746326) (lf 3359007) (lf 3359007))) (node (node (lf 100617059377319) (lf 7527109337371195686940) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027399367) (lf 9371873826633658515502) (lf 14027399367) (lf 14027399367)) (node (lf 15772246187) (lf 1157555956453589018) (lf 15772246187) (lf 15772246187)) (node (lf 3539297) (lf 115462009143366) (lf 3539297) (lf 3539297))) (node (node (lf 3288719405) (lf 8855256897381701435422) (lf 3288719405) (lf 3288719405)) (node (lf 7583965201) (lf 9150485882748046737466) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028021) (lf 1157555959406379078) (lf 139104933028021) (lf 139104933028021)) (lf 9297861653864642740240))) (node (node (node (lf 82209907429036952849072140) (lf 8855139800492854706200) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416524441) (lf 7527172394363048755240) (lf 12416524441) (lf 12416524441)) (node (lf 50033349713947) (lf 9150666042126304673878) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578889919) (lf 15838855182) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 119857371906203) (lf 6862900449926877265948) (lf 119857371906203) (lf 119857371906203)) (node (lf 17114325179) (lf 9371783753541599313964) (lf 17114325179) (lf 17114325179)) (node (lf 1056861) (lf 2105364) (lf 1056861) (lf 1056861)) (node (lf 3506477) (lf 9224119716864478986262) (lf 3506477) (lf 3506477))) (node (node (lf 1400875) (lf 8043699236229295472668) (lf 1400875) (lf 1400875)) (node (lf 128657491853515) (lf 7527109350565335220276) (lf 128657491853515) (lf 128657491853515)) (node (lf 69826572574767) (lf 1933345) (lf 69826572574767) (lf 69826572574767)) (node (lf 3539321) (lf 137453047332946) (lf 3539321) (lf 3539321))) (node (node (lf 16174686377) (lf 7822347315643144585246) (lf 16174686377) (lf 16174686377)) (node (lf 1089990970954121427) (lf 9371909862027747311674) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 136905775538359) (lf 1157562557281550418) (lf 136905775538359) (lf 136905775538359)) (lf 7600815242275805528080))) (node (node (node (lf 679963) (lf 7527028270378879615000) (lf 679963) (lf 679963)) (node (lf 103916399583387) (lf 9150512894450206359592) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003407855771) (lf 88521021014024) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105585) (lf 1125982378402168852) (lf 2105585) (lf 2105585))) (node (node (lf 17044242358287) (lf 9371702679952213475356) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548473) (lf 9371909854331165917228) (lf 1548473) (lf 1548473)) (node (lf 1712289) (lf 141304022384660) (lf 1712289) (lf 1712289)) (node (lf 3547567) (lf 135250265948186) (lf 3547567) (lf 3547567))) (node (node (lf 130304007577771) (lf 9298140883638609985564) (lf 130304007577771) (lf 130304007577771)) (node (lf 43435743043599) (lf 7896044233139708969014) (lf 43435743043599) (lf 43435743043599)) (node (lf 131407143362735) (lf 1157540564095877158) (lf 131407143362735) (lf 131407143362735)) (lf 3408255)) (node (node (lf 11363464596172608782356) (lf 6420241649148895789096) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 16443482325) (lf 8043744296414825070664) (lf 16443482325) (lf 16443482325)) (node (lf 13872528070710259286072) (lf 108856348934152) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 9371720687753653223440))) (node (node (node (lf 47832447049751) (lf 6862999526919656341528) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227823600260169882) (lf 9150666016837537234984) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369933) (lf 93469293232140) (lf 8389369933) (lf 8389369933)) (node (lf 3440913) (lf 945847186716147732) (lf 3440913) (lf 3440913))) (node (node (lf 8191210140627843104910) (lf 9297942725255005323292) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630279) (lf 8855274920576303972398) (lf 1630279) (lf 1630279)) (node (lf 991305) (lf 1125988427595989014) (lf 991305) (lf 991305)) (node (lf 3375445) (lf 111062083518506) (lf 3375445) (lf 3375445))) (node (node (lf 131403519221903) (lf 6862972508620426952734) (lf 131403519221903) (lf 131403519221903)) (node (lf 131406606491847) (lf 7896161326730020814902) (lf 131406606491847) (lf 131406606491847)) (node (lf 1153054011597390000) (lf 141303620124714) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 7895891089861657165840)) (node (node (lf 101717107957927) (lf 7822203205952626606120) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 8043744298613848326220) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204713140443) (lf 163852) (lf 140204713140443) (lf 140204713140443)) (lf 7527109330774125920272))))))
set_option maxRecDepth 524288 in
private def p28375 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x417e17282dd0cc209e2824c58f209141762c8827103b1416e6bd8dc102de358282ccda706ba373a823d0471a82415e32f865b0a1a14c282ac0bb20a1414e13880bc8e8313b418b46a781e202fa339c11900121a9c3a08672a0a300bc827c4dd209b0bc4177804ca097036c05f50498cb61964305845f0cc13f4e3578fd30609411e6e0865f0cb614c427390459b96197432d85a507b6336402a8db8a087197c32d85130a6141060db813c91e34104143828311e14106471828f125540fe81180d6a053132c32c9028a07b0b7426580fea073109481c501f8986407c1e8471389861c4c31a503b89863f84389d0190e2540e61d18309064540de0d8811f027540d680d8fe2a067006c00c88449f63160c2744cbf82da3ec22bfc65f0afd32f665f8cbd05e540c6199838890f7212c00b887a8dab1b54169502f80fe222a815c3a3205613824dcc33306b126064dc801b003226024dcc9b9002e2c1a80dd01b05a540b62c085d4a0570c841c4502987120e3c28b85648baf175c27285daa04f16340eb471f8ce21c7a812c11f042d1ce63358738a047130c34b87510e291aee3a886baa043043c24a80d8a03f1c54380c7510e011c6e337871b0985407611285b705a63f8480dc6d320331d743ad50178666119280acf3f087e3cd2361c7510d85404e0f082d30d861d4436a5011886217a2807c50f0a6d40361338207201716440ec5009836e0a6c0b04d4b9a96353417950078222027426c82f2a00b035c0f086990d8b1cec36250038a1e400627a84e89fff0a6c0db82f2812f044404b4ffd8a1e13a27d0ccc119860bca6b6cd6f1ada0bca663cd4f1aa20bca662ccc5198e0bca0a3c32d1f42051a04ec111013903e608682bd01f119e633c87430dd93fee38887489ff33dbc3764ff789da13a27fac51f09d13fce28c84e89fe314647f44fef80461aac33dc7330cf53fb628f83409fd7194425186389fd313ac2744fe78a3a3f9a366c75d0d993f9e13781569fcb14542744fe38ca2129c31c4fe18ca218e27eec7510d2d1d1639987449fb716342744fb19f0a198a25fc6c30d8a19a433586d50d320b4c25f80d69853197c32d8659185214fc6114c9f82de05cc64f4f8b85de0b940b44f8189ba0bc417780489457197c32e8a391456141451b4cbb8b163ec2330cf810a2a32ec2c8866109d133567c583028ccb1c4437346618cc23412331c16d029119867ed8f8109d632ec28a865b0cb21644306826f048e182c21b865f19aa198c6c08db31f9a19840a4816b0ad20d6c7e046618cbe196435886b70cc2199435486f302320cc40b5835b0ad1198e7c085150cb6196465d85910c1a091c32f86630ad205ac7ee81490d62198435481190a063f6c7c085151976164432d86590c1a091c32f86630ad205ac7ee81490d62198437086a9023a04647ef865d060a16dc27e8c4e9fbf16d428583049fbb32ec7c085150cb619642c8860d04de1bbe0288cc68cc733542658f8106b6145465d85910cb6196430584371fb6134c2328fdd0cc61bbc1988d3a9fbb1b8c181830706360f841e183db18dd335602f8cd49f5b197c32e8fac8ccf199c35c4cd59f02145432d865919761644305845b19a93f6e7c084ed1a713f661988fa102913f5e33386ae9fab1abc1838fd38cce1ba27dfcf671f7e343a7e8c7430cf13f3e1ff808a9f9b04c46384f8b8dce1c443564cbb99763e2a7e5c05d1a253f067e083030dc2198437683309f9314c46e24fc1863631c25c9c65f0cba14242858b929f173e0428a865b0cb2363c2c1860b0cba16946878f8b08b63efe02f8d889f5b14242858c3e9f17134c26583db08c93e0632d86591f023e2c30585830b1e16446dd806100be343a7c5cf811f7e3e2c27485830b22363a7c5cf8b1f5a335668c805119a93eb67c0865b0cb213943068fad04de197c17782e502c214cc7e04fc780be347a7e2c3e31b413f0e32d865f1f6d3f0602f8d1c9f5b3efc6c784e51f593efe7c58f6696f3150c29f8b78972f13e45cb4fbd8cbe197432c8b9b172614f45bd4fbb8a7a2dda7dcc65f0cb637047dbc3510a613d9e0308f669f6b05cc08e4fb39b9a0d746d14fb18cba196417582dd0ba6175420082169f173e0432d86590b1e183422d8f8b04de32ec6994faf83e633f27d6c65d0cb63eae17582e503ce169a7d2cd1f00ba36327c5c247086e197c32d8f8b1afa3e942988dc09f4b36bc32f865b06860cbc37986650d6e051c0ac85331b813e2e32f865b1a8214c41238fa5086e0d0c7b486b70cca1bcc197865d0cb63e2a7d4c5b716693e9e2da8c269f4b197432d8f891afd3e8e7cf83309f431adc7cfc7110de53e7632f865d0cb22a1c53f853f140d3e6e1ae8f9986623e5e1838f959efa1bb27c9c65d0cb20ff42e94f9189b20bc417583ff1f1f027c0444f8d87fe0c5a7c5cdb11f130f6c2d24f818a1e3e027c3c16f1ed23e1635886610d5204627c1c65f0cb22cac598853d06613e0668e805119ad3dfe7b881489efb1d0c37046b38e661aca7bdcd1f1b5e10fc6dc4f79983e14fc60c4f778ba6083c2044f7587fe0f1a7b9c11d1ee31ac47b7c7430d513db61ae830699d733e40b78cea9ed7197c32c81850ac93da60b781489ecf017468c4f658cba196c32c85d71ec7072c2d34f619b7205bc6af4f5f80c201646af821519e532ee029805d1975) (q (ReplayFast.packedGroup 6 0x271429f8982a187138c26e84cb217a13b41c450c1960e2f5c29f8bd0a17f13d40c948099302202285ec65f0cb20bbc16e85690ac613bc0c850bb820e01ac1168094a173000c0d3800d211d42de15090a6a16b151c1968f9f0e5142ce257864c9f532bdc7d48b26a16303141e384b7020142be10481d9057a020a856c2a50c5940c61d09030a1570e9c24384e0a153168c247862a892b1254853c10f01b5428e2c683c68c3f0a4430f470f884a12cc1d184e086930e641a446a581d6111438786a4a143041c146800d01ad427e2c4860c986b137426982ef05ca05941ac8c34a13b3f4c08d50998306055a629d09911692a2632d86590cba314c03982ef05d604f42838a889f2713c42c58f92a12b01ac23e9082a0df117420346838e3a1a0a46fc1ad073e00fa3a7c74f0cb2137426982f105de0b9406d88df180a19a402689da99af0ffc04246698cbe196c33448df8cba196c17582e5213e237a645c4e306291d3e17782e50e9e058263ec4830522188406987570d3b1c7434e4c519b2201846de492d8b0213a23a7c74f05ca134c17880db0cba196c17782eb18a205a4293892d09ea13a42c388de925b0bbc17582dd125a161c13684e9017a07640ab84f109da087c4b1c0f1033124b632e865b05d60b9446fc1e705f616b23a7c65d0cb60bbc17582e505ba1d3c63e827b04f2161c49684f50b4a04d4850909509a60b9417880d900e6197432c8cd711bd24b626982e505e2036432f865b0cb224b484e853912c6301263ec4dd09a619842c18c8b18fa3e84274851b0a1e0d627d0c65f0cb6138c27a85331ac131f63a785830cc2428c28784e900e61d3c33085832146143c32e906f09a60b9417880d90cb20bbc17582dd09ea2e6c63e8fa1018e237a851c2ef05ca059449684f51ac1322e6288c0509a60b9417880d90cbe196c32c853912c7335c6458963209e1e82837d06f0cc2160c68484f509d2143c68e506fa14641bc68e50a385ba0b943a78279213f161c32e865b05f6169284ec4dd09a624b484a8ff506b124b60a684e88e9f134c17282f101b219643a7909f213a428c27284e702ae429c8548d051197418c4b0892d0162232a854c2f1207a00ac17b8312a0c7418c4db80a7178d429e26982e505e2036432f865b0a62335c852c65b0cb2259c4b0892d0be63722851c74f213e427426982e505e2036432c90a30a26147c68e8cd71b9236b42218960a1471d3c32e865b02aa1694850c2fb18a1427e32d86590b061474306509d89a6132c7c484668e9f0b9417781610e9e350417d9076a13716147ba5097a12e426c12982551add426e6c1824f1b2522d632d86591169426632d865909a6132c23484650a1e163c30646718ce21a9284bcd0d1a4a09446874c358cbe196c60285391869335e68e8c8b018e335a84ac65f0cb6144c29948df92ca141c46f507580e6197432c8bcf0a0e28f2831c0ab014a2762803c0730cb2150468e8dc91b5a110c60f4c5185de0b948378168966f1964480865b0cb22cdc59890631609313e0558d24986b196417782e5191605944edc9630f42004c3ef4963801e004447940738cbe196426982f105ca01cc06d8962916b143c308482985ca134c17880da8cd314e4645407385de0bac039813d20e901ce32f865900e6028433482f9186919a632c865d0cbe313c17782dd05ca0bac3348071200e22d4210865b18a20a44241810700d6034c335869881370bac16e821709e6086a039c66900e2196432f84d905e20bac04d86690cb2197c16e84cb00e20bc407e807313b5026e04d88b48cd719ac38183d08e9f0b9417781610cbe196c29c8d408cd3196c32c865f18a20a44241864f105219a43a786209507004c64548298cb2197c083865d189e137417882ef0d16425445a8421045e024c026882900024214541509589b20bc4175809ea127197432c84f3041a16342ea50838212420a816c65d0cb240b27c4c65d0cb63e2236bc2d301261b5c346c73b0d19424636b82d2a11f042404a80430e0b1a3439d867e8cdf19bc382508d82e2358a364c75d0d91408e81180d48d231c74348508b9aae35cc0b78d9ea113197c32c84ef031e1592843cb0d163e0c0459450798cbe197432c8c4f17ee309c6208b35060215046cf50778cbe197432d85a509ce14ca5f9c65f0cb22fcc282907897e7197c32c907717e5421617782eb02791a0632f865b0a6519b633686808e1f19c4387469f8eba1a7a832d0650e05420e04a869701ad41f632e865920f933de67b8d8b05d60b7410d8dc503ee2e5a840c65d0cb213c42ea507f8cba196417582dd042e08642c084f120fb10142e9507b9b3a36dc1f18dc4a0f3142c54150778a0e293a83ac65f0cba19646278a830a162fca7d7cd911f5e359a603c19902ad1a163388684980b196432e8c070cbe301417782eb0a0e04f452b5005820e40120f0c1e10d861a2a7b5c5191ed541ce0fa8b96a0e3197c32e865b0b4e139c29846978d2e1d44345472f8cda1cba837c65b0cbe14e417782e520860582836c65f0cb6138c27a85331b8a07e46b046eb8e621baa835c2ef05d604d2834c4431b55419e3a8874e9f1316147c450658e761d4a349c6710d252e6e17782eb09d213d409a4b978cb219745cd865f172d418e05585f31a4915ae6e98d7f04a2363a2b4c56b09c615a2830c26d03a1) (ReplayFast.packedGroup 6 0x30de86884f509b2132c17582dd21a600d42078fa90436048c85f90df186e18cc83c50dfa0b22c1a7d4c65d0cb23ea286ed0db09ea13946ea8fb321be42fc583812521ba0762583c65f0cba2c6c58c8505160d436e27a865d0cb21364265816b21a600d420790db21c6439485f8c370a8218cc874cc2700e614145eb4c3789ea139432f865d1b3e33e41f490e901760f1c6dc843d17be30dc2828c38a1d313d4272865f0cba0764091907921ce17c45dc8bbb0a0e28aa873c65b14e63eb45f2507997e641e2872c65d0cb20b9416e827701362d7c2a08633172e309c2da8c1696bf367c67c8d8d07d209440fb8b5ea1c713d40b590d321b63ecc6e690df217e438c86ec24721b9438e61484e50cbe076409190e10a7e17c45d650e18cba19645f98c26a1bf364412890dd828e371286dc4cb09b2103c32f86591b9e37546d390591a020fa486ccc170a7e304266dc16511fa336c5cd4fa99f5243642d985b115e5436632c865d1f522e5c2da8b28a1ab0fa460b50d381e200d266dc8fd0dde336c8358fa1986a18cc6a14f838a0e41ac5054cdb91fa0bbc16e81930dde435427b84e51b9a43647d09047048e052435b87110de63e0c21e8dbd078e0ffc67e804f19b53e86271865f0cb6134c265846321a61bcc38886b71f42051286cc65f0cb20bac17282dd04ee08646c88251160a2bfc575853d028e429286bc2fb07891c863a18720a1ab23f437790cf20d641143198c34a1a710dc866835b066141162729044a19f37340b78d669fab3f5408e50cd806a02ec6264b9b89ca138c32f865d0cb6196417782dd196e313c6588cb5032e18cc0398b9b0a82309c65985050b4a32bc5eb8bb185ea14c25cdc07309ca138c32e8659166a2c7c1ae8ca50a0e2e6c50548fd91fa34ea4e2c50514e123f647e816b09da430c27584ef09c6197c32e865b0dde2ec44e281490d6e1c44379906b217e35042988343065e30d42f78d0d149a14045fa50c783ea3622862c4e509b2132c1e380c501e2103a7efcdd11f1236f24e2c65b0cb21364265824704a22a244e290471b0a36446c4840707c630ee61d85f118792ec686188fd02d613ac277853b09a6132c21b8463138a052435b87110de62ec24e2c247189a3e242b546a9823a1aa43a186b1028a05644e24c4d89ca0bc426982eb05ca0b740ec821f01e2313247ec8fd1a7534867c48db0989b036c05e48fd8cbe19642b4835b09da430c27588fd1fbe34840a38d4097e33134540850b17e142fe26e84d90645051e271865f0cb614c4299834302b2051a852cd611b8a07d46c54b678cb62e5c5b085ef16cd348627684eb09de091c12890471b0a364454483310dda1d0c37083071a42418e1f18d88951317d42f98a88a08f139417582dd03b20314078821e9fbf134c265843708c60cc437687430dc234827d0c1590a662cda690c4ef20d613b4271865f0cb62cdc2988533068605640a38c350be234341818d389a1b197432d84ff0a062a1261ac65d0cb201cc27e84f9150d2cde7c48dc291fb138c32f865b11fa0cb41a185311b9123f637687430dc230d20b2c4d309960bbc17282dd04f611a40b288fd1b0635d46868443166e35f469084f509e2064c8238d809a4335f46ba865b0cb213742658d73070e0d7460ecbab183e17c460e4b3789c6197c32e865b05de0bac17282dd09de13ac2768cc71b0235cc6bd853106860cbc37687430dc21aa408e81191fbe13f462248fd89a6132c23482e505ba09ec32d8d2111fa36d468a82551f422cdc4c54fa19b5e0bbc16e8193024213cc863907491fb348417282dd04f6138c32f865b05de3e8483185310a660d0c8108159028a1adc38886f3065a0cbc47e90cb0886064c1ae84f51a25418e7d08d2109a6132c23482e505ba09ec177906309ea13c40c9898b21a618cc6e250639f42348426984cb08d20b9416e827b09ba0e1c8528bab1b820d746ce50478c66262a7d0cd2105ca0b7413d84e30cbe196c1778dc90a6214cc1a1902102b2051435b87110de60cb447e90bf20b1348669d84e30cbe196c3778fa10a6214cc1a18159028a1adc38886f3065e110c6904fa18dde14ec85281490d6e1c443798d1d08862ec61978343208d1bbe17782eb05ca0b746a5416582ca1bbc6864a838a82196461485f1183d059617284e30cbe196c1778abd1506134c265846905ca0b7413d84dd02ca418c8528dc102de15045d58fa1070d2eae32d865917562ecc2f78bb0a14b095468e5063a18a059617282ef02c930d66ea8da7060e374c1f18b319f1236fa541c2ef05ca138c32f865b218605ac32c856915062af60b085329507134c17282f101b2132c23482dd04f61374177816506b22cc455e81411506433c6d64a83924a2a0c5d14abd89a6132c234865b219a2aec55e90cf0bde36d2598c4d305ca0bc406c84cb08d20b7413d8659186a429401390631a39262e32c8a89166217cc58247eb8a7a1fac00c898aa1a7196c6e790c9166d434626e84cb09de13d41c350cf9a3a110c6e450cd9a3a09546e44c4f89ba132c861838c966f2bf42f78b0291fb0c9426984cb08d20cbc19690cb11fa15062a1854100e523f632f8b370a7a2bfc47e85f5189d432e68f84431b9d432668f82551b9d3486692843d1a323e2469050c78c6636ca862c4e30cbe196c4e2c5331b91260e32f8659138e))) (q (q (ReplayFast.packedGroup 6 0x14f45844b8999ce0f946af4b83823a1ab435787110da21b9c39583030a8e14142848f9c9403197c32e8a0096d73d846a1816f172527de27284e30cba196426c84cb0bae27dc204845d16bf435c19f4b038a0e14245854a098cb619645058a090bde280a502cb33140a142c5844b0185de0b7450d81930d52059417884dd05d62c0410f8b03160b03c4026802c9607138c32c84dd09b2132c65b8cb1193632d41c78ca502de18cc1a0845d195a101c1f18b2896030bbc16e8a1b03261aa40b284d909962c0458289f7081e2d7c5818fa919fa2dac5b1c4e508ba0f1a581c4cb09b2103c2728659219e422c2a0816f0c66339c58183e9182e0ccc1e3805b1ec12d7e26584d9081e196c6cf8d631b9a33e41f481f9172e2e242f78b8308ba016c6dc4b0589c6137426c84cb1962326c65a838f02de3ea48378340960313642658cb71f4237547d4840f13ef03c4870498b8d52286c0b282f109ba0bbc17582dd131613d42788193043227dc8798afb85ba0bac10c8cb1193632d46508a338c6641ca4fbc4f109ea138c26c84cb196e3e846ea83791f520d04869845d0815262e17282dd04ee1aa450d81650cb20bac4fb84f31a0a262c092821b21ca32c465a8ca116be18cc1288b049317059450d86a905ca0b7413b89f71a0a13cc26c84cb16022ecc4c58b63080e2bfc57d8121146618cc83a8a7504a2418c6c24a3389b2132c203865f0cba368c6c88dbd19fa09441f28bbb1466141c5dc4afb89b2132c2038fa91f4a368c6de8cfd07ca2bea4c5c2ef05ba065c4c58cb49767059450d86a905ca0b7413b89f71a0a2c04279865f09b2132c5af8b63080e2bfc5d986330a7e368c6c88dbd19fa09441f28bb8976713cc271865f0cb63edc67b4b5f89ba132c1c78ca104a22eb2580c4f309b2132c6588b5f16c6101c57fc0f1011529d632e865900e631042838a7493ef059450d82e505ba09dc17781931a0a197c32e8bb31f4a2c0457f850720d627da7d2c25109c6197c32d8fb71b15262e26c84cb0c663ea4837898a9a3b03c40624b6388ba4312354ca1b02ca0b9416e827b0d522d8c7d28fb91a3a0954272865f0cba3f240ec812502462c0457f850713ed3f262798fc89a3b138c32f865b1f6e34727dcc4f309ea139432e84d90996367c6e690c9217e07641058123081e33e483a8a2b07d22c9c2838bba9f4b2d8c35484f305ca0b7413d8a1b0cb2425c7dc8fa521f218cc582812120e943e6691805d1b213ee635484f316c6425c17282dd04f605947dc8fc9975a138c32f865b21f218cc29f8bcb0bde2f041998fc8a1f3197432c807309f22f3a7dcca1b02ca138c7dc4b5f9b9a1364265840f16bd2d8e6828164964f197c32e84d909962f242d985b116c62ee4105840e94032c9c500850716493e1602b8d00946f197c32e8bc90b662d8c0918501146d3416271865f0cb63edc6e446a985ca0b7413d8a1b0cbe197417782eb03261aa47c282551a093e165d98b0115fe141c09a89f69767286c0b28b0306a2416a5d6c5410cbe19645d6853f17651aa617782dd03260b9413d84e30cbe196c6e78d6b1f423e1484b905503de1aa27c2c65f0cba2c0457f8f690a0e3e12879c3790e97013401846b98d7217ec368874aa0ab13940ec4b0389c6197c32d853120b52bae16e82eb0432138c32f865b0cb22c145818aeb0bde2bf419985312149286e69784ef09d605942718c9706fa0d0450d90f320aa31325c9c05b19cd2db667e8b6b80b636f2513c65f0cba289c5c98b6b0a0e2db2879c4e306fa0d0426984cb08ce138c32f865b05de0b9455e8b3699bf34940288cde9437138c1be834109de13b427582e505ba09dc879845d21ca286c6738d6b1ace355c6a981f721f1286e27784eb09da0b74175821921e2286c87d8da704a2361287dd0f721f313ac27684d90996101c27782dd05d6086432d8b97143609442f88d911b120f8c5c450f79b2601846df50f389de0b7427582eb04320b9413b9097143643cc87acd0900ba354a50dc4ef0cbe19745b18b650a0e41ac50d50f389da13ac277906b217e28ac0988c7103ea34ca878cfaf03ea07e467650ef9a4a01746c94a2989f6292a513c65f0cba289c5148505143943b627690be82cb059487650dda17e437458350ed89c6197c32d82ef05ca2af46bd50e185e2136417590df813e020a7c1cb851446141c5c3416582ca34ea64fcdb31b2e196426c84cb21a633c420783e916512e6e0398f83166923f626e84d909960bac16e838721a6103c10f8fa882cb059447e84dd09960bbc16e8b9b09e613c40c98387193e42fc86f90e11a860d7469c50e18cb6196458f8b1d19b317c42f78fd8993f13cc2788c9f05de0b740c9865f0cba41ac85f8cd90a82437687090db8a7e2974610850b17a143567b28dcaa1a3297452f8505148133668698cf9009e3362543c65d0cb22fcc543507996c613e45b24fa19b9e336e0b78d6a993f0bbc16e81930cb6196465b8cb11936329464f835d163e2c742f88c37828e32ba5cdc16511fa13945cd8cdb09ea434486d90dd186e0494090907903b2091c7d090d4a1d718cc2a450d5a0b2051c6e450798cb2136426582e505ba09dc872840f20f22d7c319907504a23614676835d21a941e682c90791b25439607884d305ca438e85380bca0f3369c26c84cb081e34041f481f716ed) (ReplayFast.packedGroup 6 0x41ac66f865d150e362c2f784fd1435362e32e8a299a6613f627c84fd145132be2858c2098773de458b4c378cb6196461d8bb694e33f0c657409b828e325c04d8c36905336140308d9a8137026c53884e30cbe196c7df80f11052413c05e802d029614cc6c580611b6d3f266a98fc780c2357a7dfc09b1f7d3ebe6af805f1a113e9618386e30dce1ccc38887230d5a151c27e81189a67197c32e8be9188a142c53b4d0d8882094c5e08ce589f22f0a538c65d0cb213642658a708137197432c8ce51aae3614686809b20d642fc2eb8a27080207cc6774d0d9b4e361417282dd04f23f1c6894ce58cba1964686906b217e026c2eb8401144e33946a9805919cd281632f865d1409339669981f319c9026e27584dd0996174404d8b6301e20e1c8284d0d89d6138c32e865905ca0b7413c815702d63e942eb81ef1f5e43bc7e490bf20d6047435687110dce2a1c580853d09f60c0a525d0bf20d62a1c7dc865d0be22c0468684f909fa292a825c05d1a493ebe17282dd04f2373c6c68fc71a3d3e9617282dd04f217442008fa51f5e35ac7e4cd531f8e34227d7c2dd05ca09e47d78d3303e633847e3c2531f73197483590bf14562c042848fb78a0e2e7a7d7cd9303e634027d2c2e505ba09e432f865d1f4a35ac6a98d0904a641e27d2c3e109c6055c0b5811d0d5a1c443738305063241ac5134c37986e13da7d0c0611b7128ce16e82eb0432367c6d38da31aae28cc6c24f9d8dc63d8631987330e4615226bdcdcd07d233e261bc2dd192e051c27182e50312055c61b827897e72fcc7ce8da297e73d845f94c3785ba0bac10c906b217e23f4582c2f109ba0bbc5824bf189c610dc21e83411951262e29f8c2082cb197c32c90d91629051e6978165028e262c27584f309e230dc32c84e509c6196c30682710cc234242798bf0986f196427284e30cb6183413886611ac6355c3058437048e197c32e84dd0996116c1c38d5b20d642fc1ae8a8721b63f624c5c2ef05ba051c27984eb032613c432c84e509c6196c0b2860d048e182c32e84dd09b2132c172827508c2117c1c3898b21a629c604d84090bad262e6588ca519520d7461b414782ca051c4c58a71192d30fe5bb85b318252fde32f865d187e16cc5c24a7189ea13642658bf7080e196427284e30cb6183413884ef0cba42fc6908d7b1f4204940908a87144e16dc5384fa189ea2e4c10581231f1e3d847cecd9b07ce33ba7c7ca87140214fc5d94f6187c60fa46794bb38cbe2eca6bdc65909ca138c32d860d04e2348c5fb805f1b7934867e38db89883082c0454bf78cb21394271865b0c1a09c427a84ef0c1610dc12384dd0996116c1c38bf716d605ac69081490d6e1c44379833106ba3e246d04b6b85e2132c17782eb05ba00d407e820b16d52fde277865909ca138c32d860d04e20bc426c82eb17ee31041058f8e9883347c02b8cf897ef196427284e30cb6182c277865d17730eec5b6c5a51b95262e0a384f509de196427284e30cb60594305860d09ba132c17282dd04ea118405d845f070e414435441478cb21394271865b02ca182c30682ef05ba262c5b681931882051c5fb82710cc234246b38bf10cb21394271865b0c1a09c4330860b0cba116c6ad906b19ee2ee40e585a71ac933de27282f109960b7401a80fd07fe326e1e182f906212ee632c84e509c6196c30584370c1a091c32f865d06b60c2c1878fd9144e2a1c29f85b717712fde17782dd03260bac172821904ea02ec01a906b06160c3c57f88fd83ee289a0a3c4e30cb2139432d860d0c1610dc5b68c41048e23f413886611a12355c0a38bf71ab5051e1ae8fd9028e416a47ec2ef05ba064c32f84dd09960bac172821904ea11841c390d303ee2e5c5bc88fd15de3ecc6d94c419ac619848248271179336e40308d8c96db196427284e30cb6182c3068b6d04e219846848bc917ef116c5f8c05f1abd2f2632c84e509c6196c30682710cc2182c26984cb08ca2eee7c48d6496db13b432c84e509c6196c305860d09b2132c17582e505ba086413a80bb08be42fc8358407144e022c0fbd0f119ce3ebc0fb8d529317196427284e30cb605943068c9b0cc2412413886a9995a0184650416582ca1aa44c54b01950e197c32e8a1b0be228ac5e4850b1739286e32f865d0cb62fc24fbc65f0cb6045c29f8a810bde29da4c5c4e30cbe196c7db8d7a8d53286c0b284d909961aa44c589f709ea13cc580820b0246103c5b190bf1a0a2db45dd4bf39b7a0f9467e4bbb9b72016c67c4bb394de3eb45f04b0193ee13cc27a86a91436059458090bf172604845d98b6315fe34145dd8b6d96da2a1c3198dbd19fa0f946d14a878cba19640398bf3150e14245fb4b6d94ea18cc5b64bbb8cba367c6e68db9144e0f8c53a8a718b6629c47d68be2977316cc61f4bb385e2136426984cb05ca101c207845d01e2412a5c9c2ef05d62dae09e8126960327dc27984f50d52286c0b284e30cb2137426c84cb05de0b7465b8cb1032e32d41c78ca50c660d0422e8cad080e0f8c7d48541182d27de4c586a91436059432e865905de0b740c989f709e22c0465b8cb1193632d40b7863300e613e459a4b0189e2138c1bc90cd068127de17782dd1436064c354898b02ca2c0464b906b217e27dc0f7820f0ba22d8c5b58d431a72280432f865917122e0c1ad8301210e)) (q (ReplayFast.packedGroup 6 0x134c26582eb05ba2f5410c8afb20d6297c5b383c3078e0be418888fd06f22bfc23448fd85ba0bac10c88fc96cf13c416e82eb04320c341ff88fc94bf41ac27884e309a6132c52f837906820cf42338b6718a213c416e82eb0432197c61186331ad6364c0fa8a271f7a0c342d88fbb1709308e27882dd05d608642768d631b1a07d46234a5fa0d613c46288a5f16ce13b487b8c078c662f225b3c4f105ba0bac10c8a87172e0c3457f81f694bf134c265846309e2197417282dd04f2297c6ea8d911a46303c52582531786141c51a4a5f85ca0b7413c84d30996118c27882eb0432297c6b58d251b7e36d46c9843f03ea289252fc4f105ba0bac10c8c0f14be2d9c5c74bd5813613c40a384e509c6134c26582eb05ba2f545f68c0708d230e46118cb71ad641ac1bc833d188a3e4468081f9188f0bdc5134c3997aa134c26581470136301c2348bed09e2139427182eb05ba32d41bc833d188a0bc426582dd1f2203f48284c2398720bbc1758633026a30d2603c4ed09c60bbc16e826d1846301a61cc14701362f545f684f109da139427184d309960bac16e8cb1184611a41bc833d1872311610f83ff188930e604d84e51f2230e41868c4585f60f0a611c4f104da31325f6c4f109da138c26984cb05de0b74233826d02ae31340cc4bd5813613c4276814709ca0bac16e8c2317aa0f1c18683ff043e07648358c451ad637545f68d00988b026c27283c7061a0ffc61c84f105d60b7410f830f028e311465a8cfd19ee289c0a5906c988b18cc5434c39813613c417582dd043e13b46b18dcd19f241ac5f6c1f9144d2f560a3809b09da13c4611865d0cb22f547f6830b06f232dc6588cb5195a324c319844100e6312c2828bec97ab0bbc17582e505ba352c0a3809b09da13c46118bd51a91308e27182ef05ba09b40ab904703312f565ea8633181e41ac5c74c0f97de41a468c4bef888210f468a4bd581362ee62768d42944b197c32e8b8d1716141c5124b8f8cba19640398c4b0a0e29f25b3c65f0cba16dc2d98c39188a29e4186850917d52bee57d8cb696c72d9c5448a5f8cb62e5c5b385f1171d292e32f865b00e6311c2f88bc08e57197c32d80730bde308a04dc14709ca138c32d8659013613f6306826f04e6198487a409b9a72051c04d8c9719be1cac13690550ba2083c0f784e302ae05ac85f906b02aa13ac27e8d6b1b9e340408e8a5f0d5a0f943888dbf0de62d8c8518db5086e41645dc44fd828e026c64b8cdf0e5609b482a85d109fa292a5dcc329068633c227ec26d20aa174485f906b09c6055c275865b09ba132c5438c0f1f722c042f8853d14360e1c01584fd0189286e530850917a91cae3958d38941313942718b5e93ef1974504472b992e051c04d8cdf13ee1cac6928a1b08023e122a3c3070a8e1c8c3714a1b89a6132c8518d0508d11cae04d8147192e27dc66f82f109a6132c16e8a1b08d22ee439585d108020eec82a80fd17de1974272865b0b4a370a5f7c4e30cbe196c29885330666052c01a472b8cba196417884cb05ba175c10780fd181e13f627e84e30d5f3f0c6b044fda17e41ac32c865d0bae07bc32f8d2102d6047435786d10e5613f42a38301149214045f744fd8cba13f2690c4e302a633c4199803499e3410c7c54c0fa17e41ac271865f0cb62a1c52f90e71f1e17c47dc8bdf9ac22efe0a585329773051c04d8c971436337c4fb84eb09ca197432d8bb91497325c0a3809b19be13ac27290d514952e0e27e8b009453197427e8bb2943727dc27284e3078a286c17d833e943727dc66f90a30ba241541f090bf20d613ac271865f0cb628a40b5814b0a6637046b08fa5150e14f450d8d329453137466f84eb09960e1c16e82f113ee428c20080fd006927de32e84d30996119c4fb8da71b36344c220906b217e28a24fbc4cb09a6119c66f89f71b6d297e543865d0cb2175c5d981ef0a7e14f47ea49f7a17e41ac27584e30cbe196c26c84cb14be0f842e8840920aa27dc0b5814b0a662efc5c18a871a420d7429e8dab1a2a11046994bbf85e213641758fed0056437a5c1cdc11f4a35824fbc65d1a4227dc504ca09160628124fbca87144e14fc4fb8d331abe11046844a6d85e2137426582ef070e1d2a52fd0bf20d613ac271865d0cb2175c0f7820f14be3fb41ad8a6d02ae2ef40b58b89177e3ee45808a890a0a3efa536c6590cba175c10781ef09d629b45c48c05170605ac5df811d0d5e1b4439584fb0a8d2e0e5c18bdf1a6614fc5434bdf950e14fc50dc5ef143529b632c865d0bae07bc27584e30cbe196c5ef8a6d1f1e05ac0a585331faa3582536cdb91a3e11047d68a6c94bf0b7426582f101fa13741c38c0f171230147ce816b19e2047435786d10e5619745df85470a0a142452f4f9d89ba132c1c38034986f197c32c90c0981f2f7c8738a871f5a17bc5364be78cb6196460a8c170bde303a5efc65b0cb22f9c5ef85ef17c92efe66a811c977b196c32c8c3715122efc2f78bbc99e30d746d583e519e130166dc83e519f11cce7ce83068e471ccc39146698cb20bc426e84d305ca03641ac8dc11b5a18cc1ae8ad3129619a40098c049877197c32c8dcd1b6636f41ae843d1875416e6998beb1f7f142453c4db79b7e017c6924d8b972e14f45c24cdf89ee138c32f8659031243b42b4815706fa09b426984cb08d2) (ReplayFast.packedGroup 6 0x19745c98123150e1a8c2a0853f186e32bc0f849c595f637320d5c4d90996051c279840709ba026c00a84ef071e138c32f865b03560494090814b0a661d7447ec4fd067a1ebe17b8a288ebb197432c8c1718262ddc2d98dc4835706ac17282dd04f21364265814709e6101c26e809b002a13bc1c784e30c9e13f41a08f810176012c3adc01b003a1eba327c165179106ae0a384e509c623f45f884d90996051c279840709ba026c00a84ef071e138c32f865b09a609b42338fed09fa193c0d5814b0a6641ec1dc8dc88357136426584070cb619640d58b1f163a2c5c2f787648c9f132c269846709b2101c32f865d0cb205ac0d58765181e306c60c8c1f0b6214fc6e641ab82ca0ee46e741478356026c00a82dd05de13ac0cc90bf20d61a8c0d5814720d642fc04d84eb0c9e05cc5e446a38cba281a327c01505ba0bbc0cc84cb09ba0e3c32f865d1ac6271461b8a8703e2174629f8cae83e3197c32e90d0835713dc0a382dd05d6086426c84cb080e026c00a84e509c6196c32c82ef0356064486190bd03e218342e887650e3a18e40b68fa915d609446c84639988a3602124c65f0cba3e0a0f8c4e509c6196c32c82e505ba09dc13a84610c1506ae29d814705ba0bac10c84e509c6196c32c864f0ba21c7435181570c1a157c3b290bf20d62a1c5138b010b6e128c1588c571b46364431c81f10eb61d7436989690602281412485f105a606ac5264a058cba3edc51549699602197432d8a1b0be21ff65178507175d1d966d38b0b1ba91a8e2e8871d028e1a8c139905e8e3b311c6b346a38ba21ff40388a250a76051c16e82eb0432138c32f865b0c9e0b9413c80a1217e41ac5438a270b6e128c1588c571baa18e43b2871d0d4603ac4b489f7829631324b4c65d140a27dc58180bb12d1174685f85d08ffb28940a382dd05d6086426c84cb080e026c00a82f103ee04045f9809b002a0bc426e82ef15e6266c2af8b77003201243fe4a2581360054271865f0cb21374265816b0ad2054c4c3cbd507111bf632e86fc8fd309cc82f8fae8ba341ac26c84cb080e28a20a3c14709d6174483589870fd127166ab83631ac5261e69c809b06c6350a3f4c09b1942005416e82ef0332132c26e838f148d012e00a82f109ba0bbc58a89870032012c3f445d18136005416e82ef028e13ac0cc84cb09ba0e3c27184d317e2055c13684671fda13f44e285d120d6289452349c58136051c27584cb09ba00541c784d317e2138c16e82ef0332055c13684671fda13f4272865d0cb2175c7b289c5041e29e458b8c0f1ba529e653c8d9f02e6355a53ccb8902e6301227ecc2309fa367a523c65f0cba2c6458d850713f9289626584d308ce137400a838f0cbe19645128d571ac6357c6b5836317de3de2512c4cb09ba00541c781731b3e3dec6d78a2506be045c52d49c58996137400a838f0cba19642eb820f138a308c0b249c585e2005481e8d1f1ef633e406f89cc828f051c4e284f70136359c6c0816d05de0b7400a81910cba43b48358a07940a2c0c503850513f127160a38da30136005427184dd09a6132c17782dd17e237544e2838f0332055c13684671fda30ea4e2c14717e237546b3865d21da41ac5c18bf11baa36f432e84d3099609b42338d231f9a110437ecd3314f2141452343c984da07621dcc65b0cb2134c2658c17182a2f9c2f8846704da2ea20a3c4d90996101c04d801505de0b740a38191138a328464b8fa903de132c26e809b002a0e3c27284e30cbe197432d8659162a2c94594853d1ac6367c6dc811d06be1ab46d7871106821bf421b83b907922db2650cca102da05cc6be4ca1a11a354264bc4e30cbe196c61c8c4d8a6641ea623cd5707c6357a622cd7907c635ca61cc2ef05ca0582611c36106c6365a5f8c4e509c6196c32c8be384de18325f0c1f919e6017c6704bb39aae07e4677414785de026c00a82dd028e06644e2c4d90996101c8768bb317c22712542c5f11509271617782eb026a27125d9c2ef05d604d45d98be19a7a0f8c69c4bb38cbe19745f08be30a0e29125afd0a701852c2e1f18dbe95f7367c1f18db8938b19745d98fad138929b64dd8b0b002e20320a3c4e3028e054a27ec35f1b5d051e265809b002a138c32f865909ba0bbc17284f70ad22d7c1c4409b89ca138c32d8659028e13f4306826f04e6026c650805d1925026e32c84e509c6196c27e860b013613d4277814703062bec22d8a6c95f7051c27e865909ca138c32d860d013609bc2798c51028e13f432c84e509c6196c3068273013613d41378183217e13cc26c84cb080e2bec09184ef17923d9c6c28d8907c63e3a57dc14715f6026a5eac4e316d70bbc1728b5f9f8605a227ec4fd05ca0b7427181470136325c0c1815704f213cc1758b5f160b2c1410d4b5f8136325c0a38afb83062e4a27ecc97013613d4277814709c6137426582ef05ca060c0a9815704da2dac1c384fd0666410c0b444fd89ba026c27784cb09ea051c0c184e302ae09b45b5838709fa297e2728b5e89fb026c0a384e509c6134c26584fd08ce09b447ec157024a076227ec09b09e613d426c84cb080e13bc32c84dd09fa32dc6528cb1071e32d46568bf10c660f8c61e44fd8136132c0a384e305e20b740c1815704da2e4c10580fd209e00b204dc14709ca138c32d865909fa026c27884ed09ca)))) (q (q (q (ReplayFast.packedGroup 6 0x75c02582eb05ca3e240f641ab83560f8404d801505ba0bbc09081990abe012c27190ed03e213b40b584e50cbe197432d814b0a660d941a083bb0b4a1c2c0f7811d0d5a1c443738da1060a0c6c637470b8cba139432d85a505d60b941f5c1ed03a90d9604d84e50cba196c1b281cb0b4e36c41af8da086cb012c26984e32092132c2348a870136197451385b31b5a0d7c6d38d130886416a0d5c09b002a0b7417781210332157c02584e3209243b454381f1094e13ac27681ab00e20bc481e853b076a139432e84d3099628a41e385b108d20c947c0850b06020e5420b836507d61bec398870a8a1726ec00c880c83e3197c0f887c70a16141c5e847c78cbe1974610850917a506ae54384d909960bac16e840f043e1f1c51441218096026c00a84e30cbe197432c82f1024206ac27684f11ace37340b986a30616291c1b08db3028e3e0481e87eb1319205e0a384fd148d06ae3ad804b03562eea08dc131023506ae09081ab013605cc82241ab80960ed42758fde824304840d588170b5e0bac16e821f00960ffc271815309ca23f464d4817902e3ea247ec4ed0136005426e84cb17aa0e320a3c45d068104862d784e302ae026c00a82f105d60b740d584ed130e08645008d630a82051c4e2812104e60c3481e8d091306037c0458ce6828f13b46b1830b11fa051a500c5af05ba0bac10c84ed0096026c272817316ce36341e181f505f2289a4c3c1ab09da16bc04d8bf1130e358c6b589c50c660c2c54349878356026c0b98bb892eb012c27284e30cb6196439ac45b0c151c9e39387348e8f1c9c3a341ab89c606ac0a947e9a06233c23e3c5b7144d1ebe17c83c28c7325d400b87c68357026c26e80150996197c32c85af09ee261c2b4404b8356012c27a906a83571fa431c809b009613d427687af1942005416e82ef033213c427181ab0d46291c1b08db305ee0cf20d5c7e90c72026c02584f509da1ebc65081ab002a0b7417781990cba19644e0898d0cbe19742d8853d1665270632e8659163e16c458d498d80e62cd42838a0a8fd3026c02584f509da1ebc650801505ba0bbc0cc830b0d451ebe02584f505de0bac09a84e30136005402584f505ba0bbc276819902ae27043f4804b09e20b7427a82eb138208644c687af0136005417784ed033206ac1f089c513ef3ea462849c58cba19642a081731ace35ac3198073184e141c53149c1931a1ebc271809b002a012c27a82dd05de13b40cc815709e2134c2658bf104da119c7f689c102e6291c1b08db51b6618cc6078b8e9383359c6af8d5b1ad610f43198b8e931b012c271809b002a13d416e82ef09da06640ab84f105d637346b1898d0432363482f81f504e62e5c6038dce931b012c27681ab09e237346dc83e719f2138c04d801509ea0b74177819902ae0f84272865d0cb60bc4136903d01163d8c6e547af809613d417782eb061604d404d8015009613d416e82ef09da06640d584f10f5e23f40b986a291fb0bac16e8d67150e16dc3198a271ad63f9c10c47af89c6026c00a804b09ea0b7417784ed0332055c0d584f10cba0bac6e68db9150e16c42db8a2704322fc413687af1b9e347c220905a8357012c27a82ef05d604d40d5424988c219820d5c09b009613d427681ab1942005416e82ef0332092440bc30d0d45092604d801509ea0b7417784ed033228020d5c04b09ea0bbc17581350356026c00a804b09ea0b7417784ed0332092418686390a821a8a3d7c04b09ea2fc45f646399772012a124c1ab0136005402584f505ba0bbc27681990cbe19641248541164a14f459442498356026c00a804b09ea0b7417784ed033213c41758dcd1ac6280400e8639043236340fa82488c73012c2768db909c6026c00a84f505ba0bbc0cc815705e2134c2658bf104da373c233903d1a3e174622089cc8357012c27a82ef05d604d404d8015009613d416e82ef09da06640a38a1b061a2ee4090cc370cbe19740908a86828f0c2c1878a288097026c00a84d909960bbc16e814709de13cc203804b032e06ac31c89c502e217441b18da31f52048c3add0bf0d45174604d814709de13cc0d589c5009618e40b882ef05ba00540cb84cb09ba0e3c26c8323160d06ae04d814709de132c00a84d909e6101c17782dd0096065c0d58123172506ae27184cb09ba026c00a84ef071e23f427984ef0cbe197432c8c11182e304c0b28dcd0b66141c5bb812314b1012e26c84cb028e13cc203809b002a1394271865f0cb6196417884d303561834305827308ca40f402589f7028e13bc27984d90996101c32c84e509c6196c0d5860d04e6134c305846505e2026c00a903d0096271432f8f810ba215043f587ed003226322e8c4e30996026c00a814709de1964272865b0356183413984d30c16119427984d9080e0bc481e804b17e627142e881230115174626584dd01360054277838f0cbe197486e412183e21744583404b89c6132c26e809b002a13bc1c7833d009604843d7404b813600540258f810eb6270400b88168357132c26e809b002a051c277838f09e6138c0d58157024228943b289c5217e25a65808a870a7a25a2512c14709c606ac0ab812109b2132c2798407217e28a250dc65f0cba3044609850714b1281e61f8c168357132c0a384f309ba026c00a84ef071e138c32f865b035642fc4e289f70cbe) (ReplayFast.packedGroup 6 0x2e5c2a087fd0c9d1c2e02584e90b0e351a37ec0390041176e02585da824b049402585190bb713a42dac5811a8d0926025865d0cb2136426582eb05ba085c20485da824b012c28c8f6b049204946a98fc700961d6c27441258096196432f85190aca06247b58249024a13742b184cb07120bc416e826d0b6a164c22e81d9078e42c404080c48b6b357c02a8cc2849316d41248d8500a63332124c2e509a61c2c26e86590096197c28c8563099615940c48389024a092437e845d02962d7a385c4dd0cb2012c32f85190ac6132c2b281890712049412486fd08ba13a42c285b51ba6146432f865b0a66012c7b587c71ba20b7417582190cba196c8528b970b622e342f78b988493196c32c82730492184237ec04b1ed6196432f85190ac615942da84cb031213741c4870b0fd61bf43f447fd87c6431a3f4c04b0cb2197c28c856502963dac16e82eb0b6a08642b184cb03121fa45b1470b8b6a012c32c865f0a3215940c484dd0ac6132c1c487650e151fae28c865f0cb614cc2da907b0f8f012c32c865f0a3215940b5856306b63dac8528fd48f6707dc5f98fd48b6b012c28c86590cbe158c2b28189024a09b40aa84dd09962dac1c44125824a012c7b585b519761ecc7b38d528f671964025865f0a32158c2b284dd099606241c4812520be2dac0aa47af8096197432c85d50ba607bc1f08fd48b6b012c28c8f6b0b6a16dc684805f1abe1d6e2c28d648b6f012c27445b5824a16d47e58d848b6b049487c804b1ed6196432f85190aca049426e8563099606241c482dd05d60864178903d09a60b9438580d920be198432e865b0b6a2e5c2d88b6513422e6448d85f1014a34922dad05f0cba19640fa85b70b6a343c4b28bcf014a2772385c04b0cb2197c28c856502d6158c1ad8f6b1faa1bf67e190a4824b012c28c81250d47164c274467d9fde04722e8c7110cf90496025865d0cb213642658125035716347bb85d4824b012c7b586590cbe14642b1835b0aca0bc40c4903d0c721a8c26584d308ce04946de8dd51a4611046b384dd09b20bbc175813b064631c409886fc824b05ac0d584d90996101c0458faf03de05ac025811d0d5a1c44373812509d2161c7e28dba83571364265840709a6119c5f981ab1b7a375467e8d2301be1742351cc9300be32b231cc65b0cb216445f141ab97e60bac16e821f09b2132c204863903563eba31ccd1319de2ecc06f899a83572f847ea4125860e366c02f8d12809742140254121938e005c40d409b8cba196404d8fa7172d026e2d885b716f5012e04d801505de0b74090812509de065c02581ab0d45012e09284f50996137404d801509de0e3c02584e30c72051c0d5875a8c730b9416e863902421c2c13b812509ea132c26e809b002a13bc1c784f30cba0bc481e9097175a41d46e68a370ffa00744d9850712d918e609284f50996137404d801509de0e3c0d5863912ea1d6e27e81f08c7304940d582ef02420b7404d801509de065c3518125009606ac27a84cb09ba026c00a84ef071e13cc09084e305e20b9416e8a8703e213f400e86390a82051c8648dcd207a09ec5938a2b0a122692385c04b09ca138c32d865905ca0b74306860b08be09d231ccd7306c635f2185c1ef048e0762092c2ef05ba048404d80150322012c272812509da328431c412580960bbc16e8121013600540c884e309ba132c092830b071e328440b430b86160bbc16e8121013600540c884eb1b02359c0b6875a824b0bbc16e8121013600540c8812519421d6a092c12101360054861897502490c2e2d782ef05ba048404d80150322012c27284e3061642f465084f70c731a8c18687ae86170bbc16e8121013600540c88c4f0c7213b41858ca10d4518e64ba812500960d96271845d14bd049617782dd0242026c00a819105e20b9481e827b217e1a8c1b28f8102490d966c1816d1ad50496351865d1602049428285090c7104965808a870cba196c3f58a6c8243048427a84cb09ba026c00a84ef071e13cc0d581251b4637341b181f0824b048402581ab09ea132c26e809b002a13bc1c784f309c60bc426c82eb150e07c427e8147207a0d940928a270b6e28a486f840e86cb0bc404d801509c6012c09084f509961374277838f03e213f40a3903d0cbe1a8c7c0801b003a1ecc3d585090f4506ae27a90be8243012c04d801509c60bbc17282dd024206642af84ed0356355c3858d5306ca07c41af8d5b12ea051c6b582791a122c041298a2b0a122812385c09b002a0b741778121033206ac2768d570abe012c271865d0cb60bc45f890ed1ad62a1c0f8835f1ab6051c81e87c716023e0428585090a0a1c2a285cb01150e197432d850a8f8f138c32f865b17bd06ae04d801505ba0bbc090819909d606ac3e3450b8a161fae50285070be229323e3c04b0b670ed47ef41ab8136005416e82ef0242066427582eb0356086402584e3209213b42af865d0cb60bc41728365150e07c451385b303ea364c6c2835f1b0e051c13c903d16023e0428585090e172a1451c43658136005416e82ef024243b40cc41ab8096026c00a82dd05de04840cc84ed09d6157c27284e309a60bac17281ab04da051c0ec821f217e07c41b28a290102438a1b2ca870096138c824809b0cba16c41b28b831b4d0d9632e865b06be0c046da8b9f0be22fd20d5c4e50356)) (q (ReplayFast.packedGroup 6 0x142c32e865b0c9e18cc6d9866106621cac2f784f918491b8619885fb1ff61bca327c65d0cb2137426c8073184e14141918bd68a1713f41ae8ca883ef036c2f6814d024a012c26e84cb05ca0b746b181f70c9e147c354827902ae060c1c783410a160ef4274450b829a04946b180db03ee193c28f85ed05ca0b74354827902ae060c26584dd071e0cf47c082f101fe32c46c68d1f04a61b846bd808b023e0bdc5158b0103e2142428546e1935a2ea400c88048d53147c09284dd0996051c3d9838e8c9f04946c685ed0cba134c26582e505ba36bc327846904f2347c86582530cd33394525464f824a36bc26e84cb070e193c65884fd0cc20cb41a190431b81198632f865d0dda1d0c370830309fe13ec610464f80960bac16e870b0dce086a0fbc0db0b2604940fb85b687730bc426e812185de060c3a540db8bda053409284dd09b2134c265840701b60ee409085130a3e0e1c231864f20f61982090c3b901b6049426e84cb0e3a19a4354812102ae060c1c7833d05ee314431983e3150e32b408f83630135048606d83b90cd21aa45f9871d09b2132c20385ed024a137417282dd04f21ecc1c78341067a3e0417b80bb0116314432c863307c62a1c656811f06c604844e046a981b60ee4334871d09b2132c203812509ba1aa40ab8183071e1f1c32c8c1706c629c2354c4d90996101c2f6812509ba0b9416e82790f660e3c35487c78c663142354c659182e0d8c35447b380960bac16e8183160a1c2a38ec3b901b6136426584070bda0534092865d0cb2137426982ef05d60e1c231864f0cc21c7431983e300e636ac1ae8c270a0e04f4531471d9b7a36cc1ae843d1f811b9e0c190d28cc3137409284cb070e17b417282dd17ce2ef427e854106ba09e46548db3030618cc64f464f89a6132c2f6846309b2101c38e8d5b06ba2f9a1dcc6e701b70ee428f864f01b619a21dcc04b09d2198433480db09b2132c20385ed024a012c26e85870f5e055c0c1838f07722fcc105908502590ee62f68cb306c60ee23d7c1250096137426984cb04da073c2338fed071e1c2e0c1812e81b7136426584070bda049402582f109ba134c1c384630e162fcc105812f0116060c06d903c8e17134c26585ed08c619645f38bbd06ba09b46d98c0f0c6630f2334c4d90996101c0a682ef05d6359c38e8633026a29d2330c1251a8509260c184e9039e04ba0a6c14d0492147c2ed4249822a0534025866119760924092865d0cb2137426583870cd21c2c273851d0baa174c6da8da71b9e07bc1f0808120b23f540b58173006a32da3aec2730eb51c2e33484dd024a132c1c3814d009604543308cbb0492134c385875b1b7e118c6da87af1a4a10fc82c875c8f5f0bbc16e80c512c6055a3aec65f0cba306c27c8c188eb7196c32c909e8e1719a408a8661024a417c1398db520b21d6c6e44669829a012c08a8661197620a42f684dd024a132c1c38115029a012c3308cbb04920b9416e870b0cd209e43ae814f09ce434c35484fd02e61eba3aec5db029919a626984cb0bda118c26e8125070e19a427e835d1b0e32a468e84d3099617b42318659181e345452582530a7a2f1a334cbab151219a23adc4dd024a132c1c3865f0cb60bbc1758531026a0bdc0f8470b829a1984025811519761b9e0928bc88cc30534025858d09d214742898dc9009605342c684e90a26367432e814d009619642c685d5041e174c26c84cb081213a4385826d0c9e147c26e8125070e144c3308f890eb9198632e86590096174c32d87af175a19843738dc28e170494025814d0b1a13a428f85130a3a1c2c6ce84cb09ba0e1c26c865d0cb2012c2c685d30baa083c2048f890eb61d761ae8db08eb7134c26584690cbe1ebc61490070a7e17bc60c470b809605342c6864f09d119a632d8659183905360a6851f0a3a144c6ce86691b911b9e1dd85a48cd304946e08dc509ba132c1c381150c6601cc32e865905de0bac6d6835d184e141c09a8a62829b053402584e90b0a351a330ca891505193e09281f78a2637020a6c12509a6132c327851d0a26147c2318d9d029a036c0fb811505ba0bac10c84dd024a132c28f83870a26147426c84070eb61d946da90590eb9036e17884d305ca09b406d80c2829b193c2898d9d09a6132c327851f0a3a118c28984d9080e36dc0a6907b17790536327851f024a14746db84dd09960e1c26984630a26053c0a68669187507de08a82dd05d6086426c84cb080e0bbc0b5819915fe07da327c4d90996101c092811505de0bac16e864f0e160864330815702d6066457f882903ef04540fb811d0d5a1c4437382dd05d6086426c84cb080e19745f98b870cbe2e1428283048cc3045426c84cb080e04943308a331b6e132c269866108ce045416e82eb0432197c32e8bbd16c61ff46918dbd1a1a3642327c4d90996101c08a81250cbe0bbc17582dd0e16086482f827314662f24327816b03322bfc0fb8bf31b161eca327c115024a417c13984d90996101c5198bc905ba0bac10c87c70fd23fb405d864f0a8227da327c11514661364265840717921fa416e82eb0432193c0458bf28fd3045416e82eb0432136426584070096197c26e835b20522bfc0fb8bf30f662e5c29f8b848f8f045426c84cb080e28cc26e838721ee1d6e26984cb08c604545e482dd05d6086461d8c071f52) (ReplayFast.packedGroup 6 0x36f43198dbe960b360c3198d80960709b40ab4afba0323f82579c4d909960bac16e821b0b26102a541ca791a8519de33b86e88a83197c32d82ef05ca058429c44fd94f2150426e84cb0c9a0e1c26c82ef05d62a0c65884fd064604f40f84a8389ba29e4265864d070e413401845418c9a137453c84cb070e13642a0832315052bae025850f1f623682543d0850255150626e8a79099619341c3865f0cba13ec27f8b330a823082542c50f1f611bee37d87629507197c32c8c370a822c2429e8b0c94f3012c32f86590a1a159253ac50d0ac529c6288833c8ac315843254a6d846e17a252fc48508d1291e0158a36947305340cb81b1025928de16380fe9467163c22f83c4945700d4514c02f144f06cc0264a25810610a404f4a1ba0ce1b52503c3e11403117c40d49f781fa00d24eec29b035e0bca4e3c4ed062527166448c8705e5270668c8d1705e526ee2c185a30c2526861d4857e933707041d8857e931b0f8c182498b874a0c4a4c3c2b51307406c31b4975902e1bd24b6c3db078925961b7861092c7184c30682c50db9088630a860b053218ba10ec22105ae087248dc58f1fc91a9624f86a491fb013c73348df8896114c270487b8c2618bc16a864a90530f6c1e1481b8b1e0f1a318c6310b71205e33381448c230c7c189460f8c22139c307480d87ba0d6417e480582da04723fecf7302891fae12380bc8fd30c6c182426b81e200b2130c26104d60bca3e3c497054a429a3d9c3e307ce3a923d7c1ef20b91d960c7812a8ea3082c82e474b8b2209c40eb474386be0c1a39dc56f0e5e130a39ac2b120391a9608286a48e63041c81f472b873a42e238fc28b200912fe08384be8e33107484a4717820e31f238ad03310f51c4604d8c448e1b107485d470997ee01ca1a4c4790691187e329861e8dbf08e47ff46d18466409206ac10701a9034e08380d281af041c06b46358ca218d231bc6510c6d177e32a85de8c37194c30d40438216010a01fc10b007d025608480948123042404840938212024a30ec6530c39188632986208c33194c30c456f8cae15ba360c6df0d8119de36886768ceb1c4433a46fb8e621bea37cc7310df11af639886bc8e071cec38446f78e761c0a365c73b0d95018e3a880628de71d4438646e78ea21bda367c7510d9d130e38c84c28db71c5c26146d98e2a130a169c6db05a51a1e36c82d280c71a1c03140eb820a03aa076c10501d90106085804081df041407746dd8cb242ca369c65b21511abe32e90108d53196c85646a38216237a330c04b20f90136089804c808f044c02340498226012206cc10f01b1193e0258cba8203043408040fd821a03f22bec65f0af915ee32f857a8af3197c2bc45778cbe15da04fc111013d026608880988c9b14447e1462f8cb618ba2f5c65d0bd5192e32c864c8bd319742f445e78cba179a2f2c65d0bc9178e32e85e281f7043407d40ff821a03fa324c6590c95191e32c86488c8b196432346398cb21912316c65b0c5918ae32d862a8c53196c31445db809640b22dac2a1204116c604d8d728a1713bc7b543b985a6130c38f86dc87231b4c169438b80c23cda178c2d30dbe1b720d5c0f1005d066e2768383062d06561f1843d1f3105961c884c9071505360ca82d9033504962c284e8813734e404d81250a262cda090c1830069036e2c584e88137026c02584d90996036c0908409042a40b46a341218242026a06dc09b01b6142a092c5db01350486025865d0cb216d42e940db8096197432c84d9099606aa04dc65b0cb2048428f809b01b6163c39a40db8136059409080db029a35ac6c986a92095026e092812102ca147c2d883410772036c31c82f108c2193c025809b06c63ec4659409b824a04840b2851f0b620d041dc80db0c720bc4230864f09961364203809b1ece364204dc51f067a0bdc04d464f9ece3632178c2f11b9d18e606d814d0c9e35aa1dcc1210a3e16c40b280db029a18e41dc864f8242147c0a6804b09d2160c6b246398c7235aa2d8c1210a3e059426584dd024a0e3c2d886390de6048428f85b68c73060c0ab82e505ba1ecc13c45b182ca142e0a68fc882cb048428f804b0d46053406d86391ad604946e7812109ba132c0b2838f05e332dc1b182f082cb18e428f804b0306055c3d784e88243036c0a681250096137426583870c9e1b9c09083b90a161cac330409b8136197c32e81f10d5e047c0b28b070b62262a330cdb50cc20cb41a190431b911cae28e81f682431b9c0a680db0c9e137409284cb070e196c32c84d9080e048428582f10a3a1cac139861102ae10dc3a5809b0e8636ca3a5c4d909ba047c19181f08e871984198472b81b6137409284cb070e053432786e70242142c17886590a3a196c26984650e3b182c379c5831a8d0bc626c84cb080e197c32e8dd50eca026c60981651822141c08f8a588243137409284cb070e0bc409046398a3a18e2373c0db024a012c6e7851d03ee049428e86391791193e26e812509960e1c02584d905d60b746b18d671ab635ac1ae851d0c72086404d840703ef163c274409b8136197432c8a0681b7049426e84cb05ca0b742f680db03ee147c32786e70d5209e40ab815503060e3c19e83511f151b9e0fb851f01b6012c35146af8cba1964874464f8a3e053435741f783ee036c0a6812509ba132c1c38bbb0772))) (q (q (ReplayFast.packedGroup 6 0xb740c9850d15790516299853102b20d0c2d640db81b615ac289864d028a13640f9804b05de0bac27485811ba604f4283456b8d3e036a26cc09b1f26134c26584630eba119206dc1450c9a07dc06d8db0823f047c2ea40db828a13642db86610eb607140fb864d002a05ac17782dd01b615ac2ed86690a0e047c36881930322193c2b18d1d06b6303c7ec8d7e8cd3071403080591b7e340410a864e8bb707dc025865d0cb217542c585da8ad7051426c85b70cc21d6c0e281f70ad5036e0a284d90b6e19843ad864d0096134c26580da8cc307140fb865b0cb20b9416e827704ea1624305845f0bb701846dd45d39fb609da2dbc14509b207dc02584e90b1a363a27ec35b1fa9036e06d846289b305140fb864d002a012c32e865909ba134c26582ef05ca0b74273850d0a1e17540c9811f212609dc6e9850708c63e4c1c390bf12d236344b48b011afa094450241f78c9a0054025865d0cb6196417782e505ba16042ed85d30b4a07dc286850f0326047c849827709b2141c6c980611661136626984cb0776118a0fbc5810b6d051632680150cb6196426984cb09fa07dc1da84d90a1e05146a385830d021834305814b08ca09c40308d6e85ef026c00a804b09a60b9417b8313214e00ac05e41458a1e00540b5865f0cb61964299853102b20d0c0a286b71f3e0cbc21b871c89b3136437741f789b207dc5798dbe8ac7012c32f865914e907de27e81f71b76143c00a816b0cbe196c32c85830d0214c4306860b02b2052c1a184371af225d419741f78a1e012c0fb44fd89b219346da850f09fa36c226cc66909b2158c1238661027e00540b582ef05ca052435b8f9f02c2197c32d85390a661c241a182f509ce0cbc21b843d078a36ea2d8c50d09d116b64ba832c8ac7193409f801502d6012c32f865b0cb216b46d88dd10b6218cc6e5850d0ac6415c1ad871186860cb429986f502b2205a2d8c07309f216c22d6c5ed0c9a134c2658f890e12118c28390090cba196c83882f50b591c2632f865b0a720bd483b45b18bda193400a865d0cb2134c2658bcf0b6209442318f89186a41ac61a8d8f023e1ad62c981d88a0f141c35a46b9802a012c32f865905de0b740c981910a1a0e0c2b144d98cd2136417bc2f720851ad683a8a89171d1a7e28980150cbe196c5df45078cbe197432d869f151217bc5e58bcd0a0e28ea34fc65b14961a7c2838a7b0be228d234fc65d0cb631242f88bc289b317b43268d751b0235fc1f38d7d160a1d3c26c45b18cba19646258a89179d13662f684dd09b2134c26585b1070e3e241ae8463080e1c445f343e78a1a012c17782eb05ca0b7427485870b0a0f9c6b646698cd23e246a346698cc217b432684d30996118c334843d1a7919a632f865d17d613e45f446618c9a34ea2e6c64d1b66012c32f865906b629d47d945b39a8635248758d4c8b2b1ae40a4453f8e8e1ad227ec04b1f6107ce00a865f0cb62efc45a4015802a144427e4015802a012c0f9853d8a2613a227ec0150b6d10fe83386d887cf01846bc41f3802a012c17282dd09d2143c0f9827707ce10fc29f863309fa35fc29e8d8e89fb1d3c27e453d8c6601cc32e86590a7914fe0f98a791b1a372c7c48fa08a7b13e41288bce887f07cc00a804b09d2143c32e865b1f56374a1f3c1f309fa005402584e90a1e0bac16e83e71baa42043308a87042d0f9e1f38d8103e636441288015009613a428782e505ba09dc2d98db30cba134c26584631b7a10f433443e783e60bac00a84fd21020b743308217022a3e4c1f38f5f1b110f9e030805b19d907ce02581f30cba196400a85d51a922a0c02581f3025e0054274850f07ce14f43198d4c87cf07cc541865d0096196400a85d509fa04bc274850f07ce34ac0b7874f1afd0f9e582863319b507ce27e8015009613a42878a7903e63e4c330820d09a6132c2318d3b07ce36fc02d8d0087cf34f432e865b087a016c6738cfb19d6169c29e8b2f039617c457e41f394f2350c00a804b09d2143c6a48d3b1a8e197432d865909a6132c2d38f890396118c69e8d4d087a18cc52584f9189503b632d865f09ce30e4299401589fa351c2c3859520fe16042c2858303e62a0c32f865b09ce14c453c83510e9e134c26584630cbe196c26c853f160e03b45ca8b8b002a17bc2058dd51a020f9c38440ed8a7e197c17782eb0b9a18cc6b38db3022e10f409a8a76802b14fc15a865f0cb613742658b9516f22e2c1c6849d08ea17bc00a86191b6a1d3421f869f1a4a03b4078899e8b2b012c54341f380962a1c0f9453d8cba19645cd41f38cba19645cd81f30cbe0bac2c882dd0b1208642c1865d1b1e37446b281f515ee13e457a450584e6055a0f9c1f30b0e374c54181f30b1a161c3198dd083e713f402581f320fe165418a865b0cbe139c17b853083e72a0c27e865f0cba07cc576853d0a092bb627e865b0cbe139c298804b05ee0c5229eca830cb6197c273853109fa134c265840507fe2c1c2e686330a7a0d446d98463087a2cba2e6cd6b1baa07d46c9453d8cb6197c27385310cba134c26585ef06a2118c59684f9165507ce54184fd0cba19642e685810bae14f46c78cfb03e6359229ec65f0cba141657b8af50a7a2bbc184850515d9173626c84cb0b9a18cc7d4840b15e73e246e945cd9b22016467e45958b9a2bcc1ff8594960f) (ReplayFast.packedGroup 6 0x44441a80a7108d1a1638d873d0bbd09362f684cd05b62f5432385af09aa0b8c3168113021a040c26f82ed022215fc5f4824d135e201c5e2889717862f043298291045e10840d6873f0d0a1a4c17880e501c2275635180c701210936089810d0206092c126884f014a27544eb87b117ce274a5f4c1130206043c088892512be25743cd883d12b6092c1268be78ca608bc21081ad05e21cfe39f85de97c7257405289d497c3029424189d6909f04340878111109e029441e4bdf8afe2f025ebc4df05da15fa5eac10d021e232c26a82e30bda18b45e88bcf021a26bc5e9c10f014624925e8c10d021e17d42f88502979f043408785ef09ff13fc4da4bcd8b1a07625e5c231043d2f26583827e978f014402f8e70977f06bc0b44bbd84b6075a5ddc23b177310bc04f4bb3830604aa2b3c5190acd02de05b848b01b12ebe04084b701f92eb628f833c975708f42d085ea975306e402643df87ba0f7c13f4b9f86a20cfa5cdc5190312055a5ccc7410a82271a5cbc21514e925a61b0817312d12e5618a83a3062d2e4e19f83a106812e3e28785830c46184a5c6c55117170e942be4b8984da24aa5c3c14708ba139c1e34b85830e05e413e481b83ae08c40ec47118742163c2b5858f10361c441e24b838a2e0d025bdc65f095a0cfa5bcc3e101092d965b28d9896ef044c086802e96db044c0868b6b86f200ba5b3ccab08ba32425b2c45d1a212d8e086811119ad2d7e089810d00592cde3469090966b176c06b42dd81aa0b7401f4b338396020a598c58703a92cbe3038648965b072c0f34b2b846a04b2594c239046204b2593c183031609d2592c0f11a3a1c1605e84118916429a0b3c1d5052607620b1c16305c2059a020c22f0842024c3828040881b1044263840c96370e6c23c86da963308cc81b4b158b262c540ec8b0d81f20af407f83fb16192c562c982c312fa03fc586c4b1078d2c2e27384e3025e04b40ea81d9057606c411c81e504f92c1e215842306292c1626284d107192c0616284b50b9e192a369c29f0da52bde1bc833c8cd30c5c2b385690a2a19a24c5ca77131615f257ac1b50aae29dc38e476589de1d92579c51706fa0cf2108c211025d2bbe244862c95db18b42d54aeb895e182432348bd8a3e0b0445e4abd836a15fa544c51f067a3fb418983170a8312ac2a04a87896e28da541c43f0c3929fe28c815294f712448534a798072002253bc3ad0af929d6277818f025d29c61d0838c8ac312e42b04a4b847e020a51dc4f5025d2816047800a93bb055c14a81528a8310942a049b786c20cc24cfc7270e49264e0ab88df02a525f61618081096e04024bcc2c3097605941c6810109ea0e8c040831492eb0d844b4c3310cf2008a495c51f02a9237e0db829504f922f615c8156916b341c0638cc0828b0434088814490670434087826d0179205e089810d0ebb060c016464d89e219323adc27701791d3e2c983c28aaf0e942ab81b50af91c7627a83128e27138c29b8533075215f2388c4230e1f12cc13f47098b22075a377c2bd096202ec07e46df8b220752368c04d0366054a35cc4270bd11a7e14d829505be0b540eb821a8d2f10042c583c28d0309042f54669896a0b142e786468cc3147c0ab8153052a06e40b4465f86a229c232ec4350486027a32dc1c10099196621a809c8c9f3ec4317464d880a0c5a2edc6970121173621a85ea8b6f216450a806b119d16ce22d833e8b5b16247f4456b890e12341e24015802a27722b1c01511bd098600a82608a8300548554527802a1c3a270c0150dbd0bce00a902a84ff0054270427d802a0bca0f5c27d05aa09fa0f4c1eb05be07a2285c57d0aee06d4283c15f02a5141600a8153025604bc0af823305e5140e0a589d689ff029c49544fb8a2e13a226ec3790681136625482b70e25134e15b8636899712a415b83b887cf231403b883a877b22f403c883285ef406431b42ef88be02fa175c8b712fa02ac4bc42e58a3a09cc0aa42dd8cda1a6a0fbc255029107ce1f481f9213907c628e850482972f14052895e828b082c041411f88ba0cfa076c9ad132601ec42340db8bde26da04dc003211d005600a8d4080e7003c811404b83ea3f5200ac64d1a7601cc00a804b07ce35fa039c04b01b6197c32e82ef05d6142c09a850309fe13ec53f401580961434039809b06b600540b5865f0cb61c4482b404b823e34bc00a8073023e012c07684e90a1e15041a186b90136137432684cb071a00ac1ad816b09a60cb437a86670292091c0a28f932126118c0629096828b01cc04d835b023e15041a1832d0dda1c8400a816b009603b4274850f0b6503b6076811f80e6012c06d8319002a0c5426e809b0c9a132c1c6865f0cb6134c289908509d214cc0a5811f0dde141c1de8462823f005432f865b0a2614cc0a5864d05ee314a04dc0db0632012c1894073823e01cc5758da680e7047c0f982dd0ac6367c04d80db0cbe197427f84fb1b4201cc61081f70c66173208fc1f305ba158c06d811f06ba0c6c636411f802a05ac32f865b05ca051404d811f0a4e150208fc1f305ba197c32d853906860cb437687210a1e139c2b180db063200540b5804b0cba19642d9811f03e10b960f982dd0ac6026c06d801502d615041a18d7d09f642d216ec64d09ba132c1c383890a1a42220f9c09b002a197c32d82ef05ca)) (q (ReplayFast.packedGroup 6 0x26c42ef857d0b5e14ec32388cb0152127431b871b056a0e5c4bf8557135100f60208d45171e0304086810f049602c439f824f014e173c465803d179e0a9c2fe89aa854f04342d0898f00d2337201ec10d021e03040208b8f0162093c05385cf1196127432881130f5211dc39f81030b3a167c4d5898f083a01ac115803c849f0304058873f00822e3c089810d0206043c3c788bf0b9e127c4658651049e16742cf8923120a11c420e822b00da00f666e8441079e1c1c3808c770d261b6401e8094849f043408788bf056e127c26d82e909fe2f3c23a82a70c3102c60208b8f0182136c174810d021e02ac05885cf119617d424e82ad049e2324143861b054f1d3480c86350b5e17a2127c10d0222043c415859d0b3e230c45d806d19b9092e26d82e90bd203042f8824f0bce195c42780411a8a2e3c089810d0206043c12580a5050a1ec415381ad0b9e232c30e8bd104a616742cf89cb132201ac11585f28c3b043408780c100822e3c05285cf11960a9c14285af109e040c30e850317c218843a6875920320bc431a8227094626742e589cc8c3b04342ce89cb0bfb01ac66e424b9a8a03042f8824f0bce195c0208b8f05d2044c08782e305da0b6c3cd81ad1a96043408780c100822e3c2e788cb118e0aac427810304962f44129859d0b3e253c487822b00da17ce36a86c303bd093e020824f1a89179e086810f12b602944e9424f8bce093a2f8c10d135e2f4c06045e789be0bb42c0814b0af9173e26682db0c92191c2e0850d1259171606085c51785140e060810d021e140a2e2c10d021e2f8a2e1c10d022202122dcc4f309d11586309860f0b1215822bdc7dd001e23ba2aac58512d9134e275892c855f162c1fe83c683fb0df45c141a98b1a052e2868fe881db1acc0a440e9835a15ba073c52309d103960d6839f0e75038e31985b881b7014c65c40c1821a043c0608d02819f08b40d440a9815217cc2f889d88153036c4d740418082043408780c11a35010605480b3008102a626f82ed0afe04340548041019e211c070c4f91361033e070810d0152010408780e301ca033c24d849d135a170c46540e1821a02a426f82ed0cae0382072c10d0152010439f841d083e26ac17c89a481c7043408987a909be0bb41cf80e0819f0104086810f015222fc23b81030e361b643ab8701019d03862bf89b0819f0104086810f015222fc23b873f01da043408788bf05c6135430f89b50c5e16744d5806b07a102a605780418152137c176804117bd033625484d280830444054889702962f0c210822f0af6043c4928113100e04344d782e902060bb40d6839f0082032c06480cd211e000409e8a348083044444b8113100e04344d780e501c20acc157804115fa2d840008b191469032e071839f035a0ee416980cb019e1a0c34886a301be0242071c1ad01d2039c07182d30d061a444ea414b8af602a40888897021e044c403810d135e03b426d85550b8a08b4113822b146a2d845a18bd703fa2f04465839f09521a040888897021e249408689af020616842cf8bb5029611f420e8a828af702a408689af01da043c17184df09aa0bb432b86510ca631645e088cb029617f42bd854f0c9d1716054861d0aaa17140888897021e24940898807021a26bc07684db05d2040c16986d50d22419c2f38a3500021c345da85cf0bd5179e054861d0aaa1714089880701da2f5c2f3839f1781187608689af021e0adc15788cb03fa2d822aac10f0152249408689af05c613541458291168615540a545e78222225c0878925021a26bc26d810305a61b5434890670d02173c5da847d083a01ac1dc80e30121173e2ce814b090618722e2c113100e06b45eb8bc08b87136c17485c30bd10a9e086810f054e0ab44ce81fd119515562cf862e849f136c17485e883fb136c17485c50bd102a6054884f05d2044c0868103021e0b8c26a82ed118e1e6c15581fd12be18bc127859f0b3a243c4a78281045601b420e8c55035204f446d41a9800206a459b8094849f043c12741fd821e07f4127c95d021e0bb426f857f09f2256a126c58d03b2173c85141fd8c2e03b40fe860f1b8d07f630b84db099a0ba416d81fd0c96191c2f385150b06184a0fec2870ca6185c086810f118e0aac089879b109e03b408184df05da04442d785bb0b8a170c48c808700ee089c67f863b0c2615ec28e895b19d206b412783910d9207f2076c4cd021a043c16d81110bda2f54323864909d609342dd85c50b86021c076855504aa213c41a80a512a6246403f8684906b04340888087133a273403d86859fe633a22aac10d0222135417185ed0c5a044c081810f09be0bb44d78807178a249444b8bb716c2194c24182910832129411382af0afe2f040d6839f077103b62f684cd05b6191c2d7864909aa0b8c316810d0206044421c84410876155439f84ff0ca61a14053883501da26b420c86db0e060fb2342c10d0222021c08788bf122601dc67a4555821a043c342424d97aa135417185ed0c5a0434087824d0aaa1a1605880ab0be623222aac5ed099a0b6c32385af0c92044c08788470d0a20d4053878f073e0e5c493855512411a1639f8421045e135417185ed0c5a13fc329843b0872040c3424847821a043c4d980a7125113fe086810f09fd20d6089810d0f520e7c1cb89b10aaa26a239fc10d021e) (ReplayFast.packedGroup 6 0x5ac58146fd82e61bf22efc4a30bbd213e276884e81cb195c07244d98ca213622f9c51b0be51c1e2778706934f162c30f47178a3a1c5a2d9c5110b6526960118437048e205e06e80c48c170614277812a852b0a5413a42058c46182a0c5c4f30306205c102818a933b144c84c418b9766060c0c589928a830de42a0499186f20c5a4c7c623201d256e2c1895a912f146c44b473d8a361cf24c4c1e101291526319816f0a91084e1098f030a3e3cb2109c5130a223bfa0c5c213031604ba4bfc51709a525b62c08ff08b7316042dc45f78c6617da4afc4b50c711c4e2728623171e183438982d90db9257631985949197188c4658b8e92b7188c2d5495383ea3ed2496c513125924a60b88148924f10f41288fd8924712d4324491983de021a2a0c3130a820c5a349c6930ecd19c639380e281df3f8407786710ecd15065b683790a822bda489c51d02ad24162c88fe491e32ca400a48cb8c16231e15f864a918716ac2d288bf847a1ae2327c5170c9d22ee0b9802287030e041b8827e912f118419f484f8706063c3b287390061211e1bc8b6d151120f63778034906b04c408c482986be3e623eec25102911ec637b83ce8e7f12ec07e42a18542055239ec46106811cee097823302551ce60de8734840b081409747378306068a39ac12b025e08cc09e472b8852026238bc26f02a90e1e26284d1070d1c460d9827c858f0b1c07e470f87ca0c12383c185025d1c061ff83148da325f405e46c984b20a6c0aa46a986820cf4255848708cd1a8e14986b489970a6c149892a820b0414265469185820052342c0010fdd02e605c86848d0f0ae413e4685852e0362341c603053218aa335c34117261c3a101c203149604b2334ce2f1c620d74716465b8c5614e232cc235013919561c484ad096604e2327c37706822e6419e46218416075230fc20d03a91876242848d067d186e21685e28bfb09bc17545f388b6140c38883408be310dc09c45e784da075a2a0c5410681141628985048997194426545df8ca21cd2072c10b01c9033e08580ce89b3041426c45cf89da19a22e6c41f0e5517162c288288b670d445bd45ad8a2a16b22d0cba90da1166e329871681a3167c06840e9873e03a22ccc511173d04e62c983c6826f04e417381368a07146c2d9450184da031227fc4830c3d02a615f80a889f30b0c5d7447f8542125223ac42d175511b627a831688d713d418a443b8486173221cc3b10cb510861218658868f0afc57543458a3e055a175c59303ad0a9e24890b6850f125c3544253886e0f841e3424f85b20b9c10b424b84b22e12117c46d098a11aa0d6c29505b2098c0b041a789de05f409741a389e6085409741038b1a083c0ea40e18b0e16a2068c29f047a032e31584cf0bd50326244862a81830b9c1708b2c8153182425786488083120c310403d81820104089810d0206043c0888d45171e00f405485c50caa06b40d189af112e201c0708421119612a4065828d05160344064829115762d0c5e285a30a5e2ed45d1866b1635032e054810d034626bc08780c1008235145c780e111960adc01e85c50222225c1178113100e06b432a810301962aec0d3800d0d0e1af40ae40cb8152068c08180c1021a26bc0898807035a044444b803d0b8a1954117810f008235145c780e111960adc21080cb178212a4295852d0a062e8c2418621073610fa0d1c1ad007a02a42e28655008235145c780c102260434081810f09be0bb442780a5050a08bc3d880e111960ab427c85e70496140c5e88be10c3e1d343ac857d20320bc429d81a30c6e262425385571385092e06080a90206010401e85c5035a0a14427822f0226043405287b1021e35145c780e111960ab427c85e70caa14a429589bd05d6003c0d38c8d0d0e095435e815a835b00f405485c5008203040878925035a0a0c14388ef12be14ac27c85e6835b092c086810f0152231c06080411a8a2e3c07088cb09522494155803d0b8a044441e822f0842044c3cd86550206093c0d381ad054e23bc2f385030a5a186c49f9067073611fc36c424f8caa040c26f82ed0722406431b84f90a760d12125c10d021e03040208d45171e02a407088cb124a00f42e284df05da094c5e8824f049613e41a2c57d0bcd0a9e08781130f3624940608041034e06b4477852b0bcd093e088810f107a161c2cc859b129e243c0368cc88497010428680a9021e00f42e282e905da13a427785010276236a070c4cd05b60382054c0411a8a2e3c06084cd021a043c16d80a9049617d446580e18c92191c058c581029502a60208d45171e02c4086810f015222fc24f81130f1e030439f803d108e108432a8103088610e4070891f07361b64373834481c3030421c810d021e02a445f849f02261e3c39f803d108e108432a80410206038439b873d20ce1c6c1cf89270a5214b427f88f10c41038605480c10e7e00f4423822f084201046a28b8f099a043408782db0bbe16bc27c8647124e232c2948bce8153030439f803d108e108432a80410226043408180a708ee1ea405484ff0496110c21d824f134e14a4070424f8736003c36c86e7068d092e0208d45171e02c617482e305da0b6c6a540a9821a044c06080a70f5211dc39f803d108e08bc2108655008235145c784cd0206043c26f82ed05b60a44310874d0ea61d5c27c90190e72))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d6c27e8d36868304346038191992a34b417682e9068204cc16d8191022634a4631816d007204c43db434181b6051469842fb86be05b433189190d61073e4fc87b70006215a052c063007a0e240868111010a22dc16d84db099a043c17180bf04f6146c19f8341014a0ddc20382fb17050296031803d05b60b8c086810f071202fc13d851b0682044404181cf010a029426684df071e0c3c274438980c600f4086810f05c60b6c05f8274814b018c01e8113021a043c17182ed05b600b4017837d0326051405f8b2680c7044c08682ed05b62fd40a2838900c600b4404802e80c70e2403183b5014a2fa45b340a580c62fd42af8bef028a0e241da8b6308b6164c22e82db05c609ec0ec81ef014a164c22e82db05c6116c13d81d903de0ba417686551a160144662465582da20147ea86ad0d560d6c33286b3060a19540fb865f1a35195618d8c728abf2fd403181450712116c22e82db05c609ec64c8d4f1a0e35a4632825502260434087855f0f52028c3c7455f807231ea052cd7116ca328c6d282551809018e5fa81450abe0434088808303de043c052806318b631ac0b6880500be317c05e82471efd029617482e305da0b6c6bb80551989018e0868bf505da0b6c0a28191021e018c12380bd09aa0ba4089810d021e0b8c17682db195627144e0816d00721e2c05287a680c704340888083116e036c03882e90226043c17182ed05b6195465589c502da00e43b8878b0f4e1f8c1a387ed00ca028c03184a9056e1a84075465583de01545f58c8e8abf357402a8cc08ab7145c2758fda89ab015402f8cb887132fd4266810d021e13541c4846520a6118a1c4cbf5028a04340888b63071236546ac855f17ea05145b1838905da0b6c0c887ab194d0e265b18be317ea051421b810d09be0bb416d8111071235c45af8655032232743d28b790ab51e963d28c7e96bf0b6c17482e317ea05141768cc716c635c408681110abf020c0f7808507c213f6089810d005a13f4017438997ea05145b18bf70b260bb416d8b5f03262ddc1c4855f09d1301e089802c97ef2d8c5fa8be3028a10dc26f82ed05b619540c88bf7180e35545f78828980f2d8c21b816d180e1bd419787a519051bd637686f51ede199c4028663181f07bc12386b4980f10dc1af833112321bb25fbcbf717d232425fbcbf5192a04340a28437021e02f41238bf70b8530166aa8beb97d6198a5fbcb63021a04441f088291aaa198c0b686b11ede2f9c08e4bf581b634c25f7c3e10b852f86470882f00da23aa0a7c14f09d10bbe086810f017d036e17780da8ab70d7c3a18f9506550bbe0e2855b05de043408780bf08ba10dc5b182e902260b6c08885c301060f8420082190eba014c5f0455b80c2156a5f3c1ef0105156e0298cd087131334089810d09be0e242ad802c916f04340888bee8f4b044c0868be7116e2fd400987a5003a1f325fac113021a043c3c5801d0f0922de086810f0022006400788b697cf2fd40078be697eb044c08787d700261e523d5cc690f5636525f9c36102e243aa5f8c4ef0b611eae26d84cd09be0bfc18d838906461eaa5f7c20f01052fb626d82e90226043c26f82ed022204ec1918c670f2220dc00088d097d73dc440244fd82d613f248cc10d02223df47b78307023a0f8448c4be980a2323a5f3c10d021e23e400b88c08eb7044c0868383005d0bbe086810f05c60b6c177875a97c70b8c176816097c3323c667882919952606003877c8f57044c08687aa90130df40c940db80ba036a3d5c98110121f9400e87aa9013044c086880897bf125c8534bd7857e09ea5eac42f01312f4e26883228247139409181d493af164c15e89d6885310a404e46a3841a1a8c4d34bd1895e04e25e7c1391706108c259840e897f18a4317844b091e2e0a0edc4bf03b52f2e2f486b9085a0f0a2e7c12d036204ba0bec17d025606fc2e74bc98c522bbc38b862c8dbb192c36e84b502712f1611d8a82885310a421783c28c3f163430f4bc38afa02c42bf4bc184aa09447684bb78846123c13f42c385820aec16b82d503da079c2c381d881f70b0c04480fa8e13022407e46018c02191a12ec25d0e110d9e1808366975f06cc2b4471185821c425d5c1b902c1085e10b902703ae087c272812a842f085c10d84f30255272e1d889ca94f70a7485349c3853a29ea38bc3d9138507ce098831b03e51a1e1188686823305bc08c469184621c5c3488fe68bf743ac31985fa831b06341084ba3946e3b8476b843d1da928de80a844308823caa4bcc16512f212ec51b8a3a8493147c1249098973f2f241c74b998a3e098c0c08156970b081c0934b838b260f12335c61d0cd52dee28f815295d7121c23447258802083c04545fb8bf61d1c39249d995d608ba101c1ff04062c644ec4b6d80d617325b0c6b517960baa59bc6ed165b1c8487542a1854202f258dc35b0cbd2c66100823b01052bae233848717592a2605e89d78586076239fc02d0e7e00c2140c28113ad2a0e2c981d4949705a4289815693b313940ea49d784520e424eac20b024d274e13681508d831b043b349cd8b1a3fc24e5c1c10091270e2c283c4937b10c42f149b58b0616ac2d28431047a17a24d9c09f010526c629a8531054626be247862a8cd7108c33549ad890a108c255827e848710d412185e8935705b40b88f589353) (ReplayFast.packedGroup 6 0x26f42f485e5099e165c27485230afe15dc17085150c6926f6173857f0a4614a42748597137a178c21682fc85ef194415682f7050111c6238847308f2299a238ca5508e2294259cc2ad05622ce2602c1090bbd18d6315862d0b2e16c2292c4930a4a18b215bc2b70c692fde14e8494973f21b45cf4bf58b26082c5f381d48813132426b840886573e5c1954bef86e20c7c1884bed869609fa054c6b50bb2175c27580a897d312b42588034840b160c2878204964f162c5934be7979a1ad21a0c36906812f8e2d983df06da197a491c5d90baa0afc4914bcd8b9e04bc5948808978b0ffc16d874e976f0f1c1e28baf87ee0f5c13f40c18182157a5cfc5a90cba2f825c3c4e70b512de627285a896ef0e8c1d7802e96cf0db419e4b6587b6161486b82fc852f1a9c68e8297214d2d8e044865d0bb10dbe1bf836e96bf07540eb824703de2faa59bc43710512cd62558468965f0eac29a43f595fe020c1fa809e964f13c41fe83c70ab30f0c18b8b95095a1214583827e8973139c27883170bba12e415f8559165d1b3e36782569617089c03d8090814f029c06945078a26141a2afc2930abd01ce1cd80728cb312b41d0827e885f10a42178659178912a627584a894ef0d7c181470383ae1c0c0ec492b8b160f141e1844907e209fa25bc45d06960d3c1e9827f017e031625b84bb170d02fe06280bf052e1252381c231068a24ac45e8014839b072c0e68962825b13d4096411b83ea046a33bc7030ec1002e33b800a859f02fc16780c2945728cc22f82e504e60a9c06145f3827217cc5c147258cd62c543924a2383b20744273837702a928261058a3a8d83075c40d80148983164482e85c30bcd12f626084bd1669174e14c85d28bb701ac23e85db01a515960df8bc30d0112a631d85150ac903be254801d0a8603ba0bacfe10d8205d24e2c2d505c2065a4e0c4ad071926e61eb82fd078213442678309135b0c8c17e49ab884a09fa26dc2b909b5264e1ce841f000608ac034908e80830a44020497b894e0e5438d4977820e120c21f84fe92e706fc53b496b8836407a4a7c1c1175d24661ff83c091e312c407f486d890221b40358aa0890301bc034887088ef075c10c42dd85ba11dc49d8471127d11de2398479129d0b7623e848108ee2fea167c2bd02010b2e16782cb05b9237e1d58ba89087210c46f886500fe216a46fc07700f2288a421c973108601ec4b5436789420d9a300c2bf0c011b6e11586da916f0e844dc409b80da026a45ac0790125026e1ce822b013520ce72489ab1ea5202614982bb04f91fb61e9827e8ac3147c39e81f108c209cc2b047e386ba05bc7ec47b180ba1eae0288e6a8f530b8416a815502a214640cc402b81ea03c4015815713ba09e2293ca0917260ffc27e837906ea0f0430e85268daf194420c8109056e01e436b47a78262399a3d2c0611d151e8e142828d05162a621b7c36f04fd03ee07d80fe8eb7094473d46db80da0252024c2d30d3a034a014c0050085009e24d83b7082a1ec436d402580920094013802912ed00964bd80251525025e11d80968e2313d42368b95095a09fa348c4e507850b6e042808b085e0b6a343c0f1010919ae392840105de02ec09c451d809e3a02150c51d0a32192212fc25f054119561b08b3706611656319825502de1652152c2550b29036624b82a501b100f601e88f08c9f00f43884631807a2eda2f9c03d0cd5170e01e86908ac700f44d6455f807a1a1a293c03d173d0e0601e83808a0b00f42f944fd807a193a1efc03d07bd092e01e824a89c300f458544df807a264a26dc03d11bd135601e8504802b00f400a44cd807a158a130c03d04c10e2601e852686ef00f427042f3807a0bca13fc03d04fd09f601e827c86830d2c19e4305807a0d4417e8321063e16cc327859904fe12242988537037629da17dd05d0b2209c40f786310c290bbe1078bcc85db1944158909081e703cc51542e981e22bfc171c08505b708d404f419189e63f6a0a2c3fd140100f617482e305da0b6c01e8cbc82770f9c48b413386be0cb2089c3510a2214c201ec04f007904462868ff6821f144429b410d830a29fa01ec03d19c5036e0348898814b164413781d8814709bc35a403d814a00f40518bf51066014462f40a598ba028e0528bf5028a00f44198113021e044406d80a3000a001c3b488b518f5028e05282ed17ea05141748133007a20cc06d80a31a0d036e06d810d014a2fd401e883316c604ea086c0db021904ee18d8d10821b00f45fa88330321036e0988bf5028a0ba4176813b014a028e086810f0222036c001882d0146210a06dc113021a043c3c380a30f4502965fa80a516c600f441980db0323135468b40db807a2fd441980a516c6036a052c0a517ea00f44198c831a22332c0638bf5028a02945f640db80a2135466840a5821a04445f38bf5028a036c66080510149036e5f780db014a014462e40a597ea00f44198c5f021a04445bc80a5007a2fd441981451a0e036e18286e91fae046a052c10d02222f9a031cfd3023900f606d819119020bec052810d00c605140c8803d048e04442e1808307c207bc17742fb821a043c03180bf03222d8c63c805f190d0bbe6418c7b190a31fc17d84fd18e90646031803d05c60b6c1778275028a34a417682db0682064c08681110322020c0f7808507c2)) (q (ReplayFast.packedGroup 6 0xad403b80ee8027219452287c316da2362007c597001e162400982e105ce009c2f584cf01ce18ba013c00f0b2e188c2d685768027003c2cb85ad0af9003e2cb800f09ce16042c6858b0b7a16ec2df80270a52004c16f80258bd610b421882fc802700fc2be853b004e14ac294843b01a216bc31580c908de133c24784970d0217ac16b82230092004c0698025105e21cc438887510da032a012c10900e62b7c4768aa315aa2b6c557865105620a2c436841d093a3f8481d80cf0ebe1d9c1c987db1fba0bc405381a1004901ce20c8091154e238454b810110da01ca048c09111d623bc5f080ca81231064145886d1ce202ac556809115b102ae05583b7156102ae20c807b1616176c34480a1203209e40808ae101562afa069c9e113e6278c4f788cd10aa27b4240841501230404039c6931615004e01385290a560324315846f099e123c24b804904460b5c26285af00e6024450c88cf142e283450a85b710b2194414680130946105403d81748123024446d88d911ae034c4164091851214ec00980d500de035c34a86990d36406434686f90692024442d886510d604061588fea812310740488071108604040cd8323148a2c2c50e40d5820e299c5108a6514d6218c24e82b100f610643288069097a40ea039c0270a5214ac064862b08de123c24b8049044614ec0d280730ca203541448129020e004c0ae86bf0d761a7436a80d7056201bc034888c8253133c26289ad060a04b40cd89cb0252022400882cf17461e6a06ac5af01aa243c486890b1062240c24e8415076e0ac403d8fe10cee0fb206ac65104460b5c2d78107051a004c0ad80d501ae028413c8b39038e0bc4035876716ae12747f041c7910a02ac43f415b8ca2088c16b869b0d3a1af4169815b167204fc2e9407380e62d745ac8b5b1222221c59e8415076e126c146801300d601ec6698175897a1cc2039c1a500e625844a889591082034e1db806d1ce101ce144801302ba1afc34e80d700de01a44554049809230044a08b511806034c5fe4049844614ec039833f009104a66f881311c0501ce54e88e7158a2b2424080cb158d01260398049121224f441c891505123012024c107051a01245a68b3b1696220c176841500d61a345854049851a041c328812916e22fe45ff82b100de28dc0244129820e177c5b98b6f01a701bc065c3b71ce101ce16881a514a6284450f8a5514a2234c42f807b00de10541db85db1d26110c74b403f85c20b9c065400f801e039c013c57f05c218a2007c0d10b2e16bc2f0859d1786159427482d9033a0b840dd81b50382148c2928577050e2bbc29d854b1fe225fc2a680270ca2003c01f8a91153a239c4f48ac3056a041c1458229206900fe32882dd0b5e04a424e803f04f609dc05081c503aa172c03988f712761e4c49c893d056a042c0ba4073820e0a340e380d30f7a29440068072838f19445718b4d16961fc45a482b502eb10541cb903a81a70a3408386510452077436386c30d3a1b5406982b500de2c3a01fc1d3007d04a616e893f169e29545fd8635102100fe59f8a2d1742247c31a87fe801f0b742d78129001e00fc0e3832703a620045a08ba7124205d451741d38bea3d1a0e3ce17002600443c785f51e6900fe0e3803f055a0ad457e403f8ca23f8c3af803f1fba24945a18bb5100e01bc85041c7903225145a98a5b181605d600881da807f1d8c33690190726071c0ba88db0f8a00fc50141c78726243c3fb8ae7007f004c00d803e82eb34fc140400f8ca216bc00788ef15762a944f88ad1020e0ab42538afb0501003e2d7849d001e172c0ba81d3038d05d63e88ab515522794546801b0562045c0ba41c7893a0ab42fa8fe10ebe1d8437986cb088e0c9c54f89eb15262aac1148117038e07ea007c49d0ca2003c15685f503a63f843af86f3088e11141938acf076e2b32007cab90fa22a644718ab7082a0e6c3d1800f00de1cc20e9c49d0bea02ac47088cd0f12042c17b412985ba16bc13d8277014207145c181d50b9604a40e981df093a089447588ed11d20edc1938e14844b1944083822515162a7c5518aa1056a0e4c20a903a844b0a2c06a80730d2a2a5480c82b51fc1077e4778ad7154a0a2c03941d383a615ec1938f2c83a723a400787d68253382400980110f2e1e643cd8795076e0c9c795407380de035434a869920321b140ef82cd04523f847f184a314b1009e16e81290b960f040e98073004d074e52b89410e3e2d42013c9db03a6009c55341d383a6385c112832712c230c40ed8a7c83a72d145ae8ae916aa05044de407385ba09ec13b80a1038a074c5538b5116ba2d645ad87f912222d5420a83b70936042c14683271b5201ca0e9c2dd03a6295c4a0871f90262b2c5fe8635845201bc165c00d0e3d074e4ed802703a6282c1148900804f1f7c4798ae115be2b64569810b073601bc1db83271b52009a0e9c1d31c2e0c9c112c94b181a298c0edc06f04521c7a0e9c289183e25846188a7d104e0e4c037822900360b2c0ed41298252074c0ea827683a718d40e9822516d22dd45c88ab316fa2be40a089db137b0c9c7094225844a295c4f98a3d1416276c0e381411c21089616e8225174a2b2c58881c702823bea112c22513b6240408b8e0292032404591806f0e3d18d650c8b5116ba2cf45748b5513b6045c1938e0e8b2f) (ReplayFast.packedGroup 6 0x17b4137808b013a004401480d500d6256447d8943122e231415a83e701dd035643e888f10ca033608b8832805339fc7448e951d221f8c749400d931e143c31185330752160c4ad800d05c20a4c2be860d0a9e13a2006c95b0b06188c2d2850f0a66035c27485830c4616942f08427086210d4209898f090e143c29983a912b608f42f680d10c1a02e4006827d171a157c404857d057a14ec0148c2d185e2b545908bd9114e25346048b7f13920a440cf848301b100a606a80cd0052255c4ac8933107623b447d8943122e2314147819f01b30e5411381048053041c035889b116222bc45086510c3225ec3ab400d833a06fc0da81c1002203540148be515ba22bc539882512ae08b4003800d051a01ac84140298ca618643a987550eb21bdc33683cf005220ec47688d911f60424147822d05e20ad44ac402980d6226c439877f10ca00341ce8028802330b40088c2f15aa299459088a7129a194c147822d056a286c27f40d7847a143c2c18205171e0afc149827d0ae213a42e085e9098e232a06ac47d08f6255a066c3cf0dfe19bc80c87570c32273c0668c4281a715f416c850b04e9034628786230a660d1c2a78712819f170427440cb976e02de22a827e8153083c20080a8816b269c10684f317cd02a6541859302721d3c23a80a8815712ac20784cf08d1028e05185c30bf9029e1368b030d82055204dc20f0b1a0bbc27884b909d102560f181e504f9024622f8a330e9609c482e85a31376183c1628515049a1b7203bc4b10e1101ce4948171165a1ac2037c58b078d01b60c4815311be00c2034c4f50255010e01782c7006100fe449807f10a500961ce86d8802701e403d89988023042c0838796801f18f432085e905ce15f2001c00f004a035c073815b0006039c01280d701aa090c27284e305b2067417082e7037606d40e086b90bd2179426384130022032c0098bdf007e01cc02186851101010e114804310de1ddc41b806f08fa0b2a021c229000201b440787e50fa6194415a8289202500fe02187770fde00fc3e94043808601a45a38881120e08b4146800d0e3101a66ee8069126201b441b406980de036a021c86f15362b045478b9f11ca194415a828b019d004e01282e70bd2131c20984cf01ce090c06a86b90006035c0098005026a37ba009c2d9019606ec0e08011036a0b840ce84e3002608b40038077007e1fe43f987e10fea128c15a804300d62f7c3c640438ca2025402186890fe2406403440778fb21f3c3e687db0fbe01b436d865109460ad4344901900861f54034c5290aee18b429d80d080870e6423c896a807f08b4144803f0fce2624034879701b2054c6f281411006180405a88230f5a1b5c40e403f80da078436d4013838206d40dd82e1033a0b643bf87730efa1dbc3b882290512004c29d854f0ae21e0c31684a3056a17b40ba40138aee192c29487830ef2194425182b5073211e41dc4011821604243bb8c61063604c469a846b1a4d000e07380d3004a035c06a824300ee057417381c10d7217a426784c70006042c084876c800707040da81bb05ce0b840ce82d90202010c00183430732004c09485710c96024401f8a1913c219442518011015500fe01f809a81231db404884a30f9500fe008803e813711e41cc89f310aa1944251806d12d500fe23c839901360d2443586e70ca2128c36c401393de219450b80a70f85000e16c819d05c20b9c0dd81b50382010c00189ef10ca294c50b822b092a004a001c1c1036a06ec170819d05b2040409485290ae228444fd885f13d21ef4325822b00da0a241ce800314ae173401f86d711a611c405b896e825315dc316853b0a9e154427685ed0252066c4fa8a13143206843dc419b8bda06940948101033627cc4ef87b5056a000c31b86930db50696094886110d6215c3b681a1872a006c15a83670df618da0cdc289045601b40cd8a630f960c040018dfa833704a42f68175056a073c4fe83011bbd05d632889828087040443189ff142a27b4532822b0512010c52885290aee18b429d854f0aa217b453581290ca2261a021c7c100060e7450a822b13da00444c9804311ae19fc06c868d012622d4038807b12e2288405a821682bb009406b80e702b715fc09ac52905f904a625084a314c5040620d841f10c5039e01284310d5e0b9c2be84ed0645034e0df857d09de034a03bc02501aa090c42e8a0f021208ac03b8a3f0a52268455e8577033a0b840dd89f90a76153c2a889e7149e29041448651056a0e4480c84930c5a129c068c5ed0c6d01de012824310ba035c521841d0212035423c80d10afe15f45c6852b0a9e154c03b40d78b3a186a06ac23d0b3e1792069c241026901de4f38a41149e27e4507885d094e0e4c32882b5033e08ac03b40d185b2067417381bb036a07040df86b90bd21abc4fc89e7148a131c2098435141e1eec42e822b0512042c1cd803f149e032e2a7864a807f194415a84a30771009627584f10afa15dc2948025007e17842ce89ac815711e420d84c30df20d22053c0110135024620e81090f721ef43e587bb00da11e41cc8651203d01de14483b8804b13ac2bb85290afa0b9c311802480e701cc4c0880a80e700140008898809301cc013801b0a8601246ed813112e101ce535811717010126159854301de376c0988842804f208c3d6877d0ff6))) (q (q (ReplayFast.packedGroup 6 0x256c2c186230b4a08f4006801b0026005c2f48413098e26d445f82430a1e14c414d85ed0e9e13a423f8011057e072c138826f06ee192c3848bab0a7613bc27680250172001400088370f2224d44978933126e24c4084839f094201e2002c087000a001c014807b1bc100a6003806b0a1230ac6f987b31bd9001601980c700fe00146eb40118c46143c298800d12b6160c27485a5002e22fc013823d003617a420984c7099e26d4121861302260042000c0290ca6010400080d10eed00a644f806b17b900063a987550d1a1cbc074889d17b600043864025804a00a43dd8a4d148a29245208483019d00a60148077073a194c02089770eaa1cbc0748a6f09422972014c7c30f7e02743e4402591aa23443c388d711b223742508395021600a2008c47f0e9e0714009829b0a1e17b423280a120ba07c416281cd06ee09f429d84ef1756067410f8071004a00fc085809311aa234446b88d900222372049c0770b360a44020874d0eaa1b34397809301d201ac4344093946227fc154825680ef29a45398a61150211f4067403f8f0e1db43e087c900d60332012c0b9004a042403b80930cae03443ca87910f3e1e5c3cc84a1007d0346035881d102a208440584a101a9024e3ce806b103d01de116800101261a24345868f0d9a419c375872f01d201dc1ce831d01a2251c180895481a313fc0358c3280ef2e7458480771269009601280c6819f128407240c78efe1da43bd8777013a1e02012c0c7115a22cc41f88a911462274329847b09fe12848338024818f0e7c2b7872d0d9a142444a8879106e01de154828504ad009e00d8623002e256c2c185a5117e08f42878531001a009c309833300921d3c27480770aba258c82e404992b6003414d85830c46034c2d240278036160c31185a512b608f400b85e9098e0afc325855d0b61006e2c1895b0c46169411e800d0a1e005c45f85e9099e131c3068205004e006c16c815f052a1d3c0898464807f0e5403c40278c46143c2c1860d12b6003414d85a5047a09c40f3401d8c7e0066306826703cd005e4ad85830c461694006829b047a143c29885e10032005c13e863f003700344ad829b0b06188c2d2823d04fa143c306826902c100661a6835304fe115c31e8204802f00340d784a9037206dc0af82d90b06188c2d285e10a1e16e42d7853112b60d5c1aa827f0c7a18341028247086e116432c800f096216d414a81cb1fb6022c08084f10066033c00c8017007e01ec00d88a1205e212a00dc10700d6302200bc07f004e01ac4608795002e23e200cc0330036007401f807f004e01ac45c80190f150076019807b003a01fc0358026803b19a40638dfc803700cc00d803f0092210a00dc07f004e007400d806b0f09012603d803301a2035c024806b00fe375a06bcdd91bf20d8c6fb40d18066023c098807f1c65033e067884301731e9c6ee4079882a00a6329847b005101de28786130c1a12bc23284cf09a2121c2f485310c7600ee0dd857c80531b648338618804b042c20b802480270b2400a40118ca611ec30c84a1072a10fa007c487095609fa006c98f001e0814243843712b6188c28785830c1a091c00685330752169411e85ed150a01dc2f4865904fe16bc2dc85ad1786159427885c90b8e12642588457033a06d40e08033005209bc05c81010116004c008803f00fe009c08483cb079a01ac03c86530c321d343a9875720321a3438d803b0f0a0adc3d0403b80760e5c049822d11a9009e01380d1137e005c58940d18032006c4c24027902a009c3f3407f8e2a1dec3b5801d0ee100fe7128e291c3e388c3f18e20802300441e583cd00f601ac01f88b1115e22843bf865101a100fe01f865101ae01fc26c8775072e222a06bc76b10a2212c068c39712ed01ee09d83bd00fe01ec415401380b6033a008c0110026213403f888c819f396c7288e4f1caa1f8c72b40cd88f60f44832861880f325244b388c911fe247415880ee80ef160c31184c7131e003c10284870a1e183400683b5005209c41a884648053160c31185a5001e256c28780d90c19003e4c7850f0c4614cc1d485830b4a256c0078487095e09fc2f080d109d1003e4c7850f0c4614cc1d4823d0b062e3c14982bf04fa15c400780cf119500362878583001a13a2007c4c7001d003628786230b06169400686130c1a1704068400d92b60a4c12385830c4616942878533001a0f844c783a9047a17b406b84870c1202e406d874f039609c4137826704fa15c40df81b50382040403b8087020a00cc0148ea907c2210c03c807f00f617a442285b9019900a61f080770e9e10dc2c186230b4a256c11e850f0bda039c1de807904fe17a424c84570b7213c40148107007e22343ba888b112219441cb841512ed041e035801280f3104c2188078820b121c2569016820310d4210808b096209fa073c74f00ee00cc0438e271cb23b24760817110ee2bc403588f481b7256c2c186230b4a036614980d3847a079a03cc07900fe01ec4258849105602744284079877a034c2528079007e222444588910ca203561ca897681a7265c4ca89a3013b12841ca865312ed00364c7850f0c4614cc1d485830b4a256c11e80d7086e121c0068659099a09fc22c84af096212ac22b860d052602e454285e90b5e16e42d68bc30aca13c42e4819d036a07040698033048e) (ReplayFast.packedGroup 6 0x43aa00ac1a5002a0baa008c5c5002215520bbc74f00222e0a045c2d301163b744968ed88217082c0bb82a1025a042c09e401187c20042045c08b05a607ac74c82ad00b23b42156c0b500b63b5a045c2d303d63b5415b8ecf058e022c0d1816b1dc23b5c7698305124e0d74156430581ce3b42163c589058d022e0d182150c9a022c25d8a468603163c15742b788020ada148c59104160a42165c75d03061ce45d942118a26060c10889dd09a90aa61b780d083d73b3404bcedd05a6160404b82a9026e07ac29e8ed883d70ed416581eb045e378c7708ba31d9e04c45e08a3485971604163cffd1db1025e16982a91daa04dc04b8ed31bc63b7476c81a9058e3b6c1538ece812f0ed46f18131059608bc5d18edd1bc6163404d8e991cc2023c433865d012e2f542d442a99dae3b7418082a88253162c26784c708d204a2154c2d31da6162c1ed869705523a62180ced704363b7217bc5550b8a0bb41fc83f10646134423442bd857a1d0a154c3db0552398415a8de285e3163449181d884df013c0298e9c814b09bc05242ed87b62d942e282fd09562baa169c2d305c7015473042dd86ba0652169c2cb1dba0b3476b42d19dba0b361ed85c50aaa088459a421b84361712165cedd150a3b62163c5870a790b162c385b085670ffc15942bf9ec21aaa15ec437057909be2c8826f0b86075a15ec3e102710a860418a870111092e33886e4826b403409a40e78b1a039a035c06b0541026e202809a802b00540ab41a58496098c0d242b789e6162c34b821500de17742578a5f0c0a13a215ac08f00150a862ea82bf0c0e0a845eb421b87fa0fdc1f783db0442086c13f42b38b0a156484d42b18b260abe1ff85591ee907362c581cc855b0d7c76d8b971c550aae225871685530f841f283c31dad0a9e1ae82a382de0a4a01fc4ab007d0a5625589aa81f703ec04242938636335441a41dd89de0772148c621179a402a147c26d039d0a367808ea11eea3bf2145c3ff0481026604f8099046a3f3a144c37f0e8109d618f836904e9022e202808a844f089c08f42858b1624ac22883c480270aec009827a85070e9432f428187b617141c482fc819314440898599019214d2111c511136104be1b6812e81930a8c06441e18446078213ac33d09c60c4a134cb8b0cbe15e207bc3fb01ee0b6a133c691025503662c980d884bb10ac212874e84af11244dc833a849b145c19e833f06d603ca122c2db097612c40e8422387a60c8417e41e1848a0d0411180f306ea0782122c22509ce0f0c645831f04660f1a115c22b15ed0906171808a816f09041d382f5064202dc1e0424389ca08a42f482df047a2bb2114c4e516f208a42d24241890e12341e0423f837a0eac02640fd93ae03f211dc5930e0508ce1e980f2845b1374115c4e3132108a614f862c844f139c1e2416989be054c4ee82d902d1089611283f707de07ec1b48309175e0bf2112c3f707de07ec11184e30c220fdc1f781fb01e60cea111c34101e60ce20fbc16f1ee207da110c585118612242aa421b863e0bf41d08610800b0884002887a842f058c5df8912840b010c0268a2705b227da0fdc34f17d90096153802483cf14c42a884e883c326e413f41df85fa0e8c19e41dd8b0a16c20edca2921a500061ed800083a7163c13f84cd07f60f1a0e8cf7507fe139418b41cf81e2347405e81d1053a1042075c16d0ffa20145f5867d05061ab41558f9f06620cb424f847301d61a9435080610d9d036627a83c301b20f1a0e6c4f3055e0ff406c83c283973f5c333819a81e7114407941c785820ae416c82d5149605420c3c20b09c105e657981fd06fa121c869803501ee119a0a7c5931476053c0ec415587c61d0a00ac179030e005440481548383100c2568316837f075c0ec8b61046206ee16a81ec836b114422487ed0e9d069612c850704f904d604a8134834316440ec86130c1e1454580419f897e0a7c12e419d84e21d2c44b846117ee030a0cdc663061620120c6cb8305d6270c061417d86be06520bac1f504a22faa0afc5c50aaa0f8459b40e581ca07520aec2391011056e151852f177d050611d809e827708cc11c8a82808f0eac023411785b2045a067c0cf03a904d612e86df03fe09f2097c37b04fd04a61ea83f1077d048619083ef062904660988118822f06f439f410b847e2caa084c12f0e761cd416c821a820f0b5c09e4105965207b2080c51f1fda0484377909881e7112413f40ef89da160c2d840e98b4e16ac2168a6c81cf187c10680e5979a0762001c3ad0005036e10a808a81b31214583871080db146403640d78b2610ba06ac4c901e5034e1328a8881a313bc0be40cf84724102066c3a70099031e24388b6813b1444182409389da2592043c23309b501fe1c189c680f7121c32c407989121a0a03bc4ef031901ae2ec84b50ba9012657a806880170c6c098800b0fd101062048562807f109c13f4029827a04dc1198a3a804f0eac1ac401983d20062012c7c70a6d00761d88b2e803710941d7827e801b00bc1c2800c803304dc122401786fa1cf2009c2e10325004621b8f9a801b0dcc13f4001801a256c14d85830c46169411e8001037609f428780110c860062008c00d0002256c14d85830c46169411e81bb04fa143c2be84d7003a17a2003c4b1057a02ec07f4005896a231a000c049004e)) (q (ReplayFast.packedGroup 6 0x13b41598ea300ae025c0908092816f014c70c4099810a016404c80531c9902661ff85c4810b3c5c04280291c8613c42768f491e9e3d341b08173057e254a042cf17010a162c15780d0810b02dc0148115064a026404280d11e2d02161ff82af172a1c047c684e713820e34582891909763f3c042823504320b5416c862b13162ec204ccf17064a0264068c0591d5d02de05b8049064a3aac1ff8b951f1a0e3426384bb051502de02483251d5602661ff82891f1a1c041ff8121016e03ec04c830b013d012602c8f16805309c427a821b005203fc1388593200600a407f827101220c9409a402981d2034413880ff064a0a1c2c984f501ca081c06c83f707de0ac40e680290e3a01243088bb704fe0e0c00785390d3e0dec0b0428781fe09c427a85930a7a03a2014c38d14e22c141d2802881d30c9413880ff01d204d61c2808a81d309c407f859301a20c9427a80d901ca25f40e681ff050e0daa068c0ff04e203641f7859309ea039417980d1026a0aac15440d189ea0b140e6859301ca03641f78a6d03fe081c06881e501d103465e4827d0b4a03441ec836e85e70bcc19280ff04e213d4158839b81160e4602880571cb90e1627a82b100ae3b2a179c0ff0b2609c406c83ef012509c6179833905e609c4000839084e30e441c282f301fe3aec287827100ae3b921c8c0ff05e6024475b80571dc509c62c9845f140209c482e8b010c290e1607f84ed120a0bce59382f286d30fbc186824301960bde1aa82fc85e703fc19282f7044203fc17b82b109da138c2c980a705e50bde1cd80ff06d20e4414c838505ee038c0e38eb5009e39f21b4c0ff0b2613b42d88368870b0e1475e439187223afa1d1c519014d0bde70f804f1c350a6614c8eb884430ffc3a785931eea088452f42f381fe3bdc7798e331df2038c77341c78b2609b41e481c716c109be13782f681ff0e8427a832507460ffc3808f8d05e603fc0428433051503fe4bc84bb00ee03fa1d1c3a307520e8217bc2f71cc90ea627a821b1d8a013c746435786ae3b1a1d1c3a109ea0c9402e83a30e023e3405b808a874f10cc07d43a380a601641d084f5043639721d0cee9073f014c733433987fe280419c439d8b8a3bd21cdc39b1c9e014474d439b809e015c73143698a3a3ada071c0e302e20f842f8865480d7139c03541e78a1a079a122c4c506d1088e1a8822284430ffc12241b187b60882064c3510191045e0d8811683a3149c0e84383898a0e0a00ac5130029077e1a581de87330f4c5d7414f89ea053a1a7c45d017d09be028826e821f0d440874257869e095a1cbc51f0be501061dd8040872b13cc0734275869609d20aec1b102b901fe28c807e872707b414d87a8814f0f2405382c1160506ee2c982af043606ec5b040938126032a143c59304da179c28080bd0a7a0eec143829d118607b21c8c04f1d0d0e160278e848533013c74140e386c2038c607807281d30bac14c80e8805300a44e28197035e196a014c06900520b840db865a809325cc0244383891218c45c140e381c6267c5f9437f9d62013c73c40cb819611345db4369889a0da45c1437b836e06bc095436b8a424002179c3ff08da11ac27a8325016f0ffc09080b7051612ec179436989220b3a1b3c44d0e2d0bce179844d13710d5e0278e8e82b7015470c407d80fa056a1a4c36101d501f603e8f3906ae38f41a4836102e6164400b819b015a02bc2e882ad086e008c138881686af0d1c1ab8ea8868f013c738407f89da0e0c03f81890ace00c40a983ad175103be0f780ea80fb01f479d80ef1e6d01f603e815b86663c4203ecf1f00fa3ce41a482a71bd901f678f85ad1e7a0d1c754801700fa3c04260834c80fb164478f80170bda0d5c71e835f02b60ab43d7807c86af005c1a9c1a1069b2f1c1564349814a3c021a3c1f31bd90d061b88610867f017415641d38786163c7ba844b07fe2fbc0e9433d83420c1602f82ac84a71a9c248829683b703c40ed41a184e21d2c0788b25053a414a0cfc35d060a19947cf8f6d04a60cc203ec35f02da03ac7ea807d0cf90246500845f01221d2c82e8271034208c40f68627033d074e1e981d28673163c7ba83ff08a60f0c07d82db17720b5c478432d85b60f0a172c4ed12350a8e21b89b681673ed47fc89b6815f3e8c0cd40ad82da02cc7e88023015a02bc7ec40b38d621bb4059866282b705b40cd85d11f3e008c0578330816702cc198404780be014474840178a0a056c17280471bda2f1c76b873d002e0d6c1bc8f3905463c7a023c15b05ca381c71e816d008e37b401c831b026219ca023c15b05ca38f40b68e07027e045478f84fd029a0cb46f68137007204c43db805d008e225c76b433380a639c2196c2e51e222f1c0ce8ed682b70b9478082e502b60c9e5e38ed6864338f40b98363052637b2172c273033a0184164c0551cd509ce19082e282b7118444b827303e20b940ad85610592183a036c37d00da2bca190c3b5178d0c7e1ad8292863b0d8c0b982931bc90c5e0988dec862b0144738431380a239b2185c2d701fd0c1635b86ad02de3da4185811c83371ab435b819a801300e418d800885ef017402880571ca50b4e22d851b0be50b460c48a7e858f05cc32a42b781163b5a156c08b05c63b5a045c2ad0542022c27882f71db90ab616882a19db2000476e41eb82e6) (ReplayFast.packedGroup 6 0xc9c1cb8449047609642c980170a2e156c03c83db0b8a230c0ef829515de0d4417e407980f23d0c1a881e70cbd04be08c8ecf00a239a208cc517026a37b428b813502323c0400b81d902d605b471e81791d5207cc2ad8f3c8233145c09a81f5074503ee07d8037029e3c747878f2f0232017c76a411982323bfc10980a70b0e3cc208ccdeb0636046409786ad1c7619944c687e90e1e3ccc1f081f91d4d053e0a7803703ee017c76d41f7829e00dc0fb805f1da507de0a780fb043e05bc00b81f71bea0a4c1ad865f1e8d07de0b781f70cbe0d6c149822083ef37bc76c81f70231087e07d814f043e00da0d6cb7b068a19840d6873e843f087c110822d06b608aa116c65f00be3b62115c017076a0a4c0b582250b661664283846704d2122408942259db2014473942219bc601446ee421f80be3b3a0a7c0fb006e053c164421d8206083c0788b1907e9053e0a7821b80aa39d20a7c14f03c30154736414f802e053c0f082190a3e2e2458180a7035e161c13480c91e8507860f0816f0636046414986ad06b6199432f898d0fd21c3c7a283e103f23aaa10cc0551cd107e61078afe829f005c0fc814f0a3e2e2458180a7035e161c0cc826905aa03245df41f982de07e46eb8293163638fa0fcc16f06c60a4c0f0c0551bb9053e18e8e34806f03ec0a781e103f23c747878f2f043238ec2c980371dfe084c05340379bd604c418d816f02320a4c356835b0cea39bc5028673006e3a9a10cc36302e60a4c6f541f9829e03ec0f0845d03f2166478941f988ba17cc28885551e85036622e8b830272108c1eb84b701b1078678f8f111e563ce46f681e11e02147c05381f58b0e3cea0f0c16f03b30a4c58d8f36829f053c76a81d380a239ba0a7c14f1e3e3c840b08f2483a30f6c0ef8284829f03ec0a78f390642005c0e6cf371e7614441a885b30b322f8c5b3846705fa133c191414f829e071e78b81611e25070676d81bf80a239d20a7c14f036b3b6476e81618cbe0d441ed85c520720bf20a7c05700a2164c7268e730152144427b84e8825f0d8c0b9829281f73ba477680cb01f60486777811180aa399a07dc45d0be6144477840d9825e0cea065cecd018701447334037806e06aa04ccd1d01e20704026c463091602f2014c005066500764db836102e22694494400f8cf20082002c00507fe00a40078379132208ac18884e505ea0f0a007c00507fe1714798800f000a0c9400e8221000a007404c8028803b00141ff801d0b8a3c5a00ec01d022a01341928024809b00a40028b2707fe03c43438aff046a086416c82c1006a00b41b8804c812705bc049409981e22f1200ec325001e00141ff801d029e088204bca5f01e20b6a00ec00507fe171477a8029000a0ffc2e2832509ea0484174808b00ba3c5a007c029000a0ffc2c781d2800b2c9c002800f014a06fc7578005036a003c00e809700ae022a00ec09901b1003e00280290b26003c06184e309da03ec04881bf01d2096c132811105ce05840c9814f07de0c3c0658031003a06de755817b809e39da0a7c59300521d3c5f783d3019503ee00281b50116034602b80511c99030e00285930052048410d834101d2032c5db84cd01f5003e00280290b2613d406c812106820fdc0658bb70732003c17e83090409026601484f50306053c5d982cb0e6a13e40db89d280d305ec08b806881273dcc3ee40058126001478b409381a2001604c80050033024c7514005838e006400281bf01a1006600c802580ba022a00cc02906f209d4112822d08a20812002c029043a163c500845f14660fbc1fb872b0732435c2aa83d705f2178c1c080190682138c0028025018609842ba80450765071e0e384f504363c5a0e3c4f5043603420ddc0531c9503ce00d80428093014472f4029805208940f080f3036a0d442e280491d5500a601481bb0052071c79885af037d071e0148f3100023cb20dfc21b07b617140d883ef07ee0c3413f82f7048506d613a8225036a04e20ddcb271e6503ce112827501e613947ba8233078505164af8bd10c7104d622e85f281e70ffc1578b950e023e34273837503a211741d380f2820f173c09681071471044610f83ea81f702cc15c821f05be09ea074c593037d02ce0ea816703da0b5c13d40a381be110c4b440858a26029a014c0850052028c04280290166044471b40b3810a00a402c80a386723872014c0e9010a04d401483391d5900a609a80fb010a024458a80290542163c1da82ff06c202b40518ea1051a3f3c21b81ef016504d604280fb0223024408840fb810a03ec278814506020a8409a805d1d4504d60a2811180ae0a8207fc361117503ee04280ff022203ec19c8eb082230ce475140fb8052021407480ff0b1e17b41da82ff03ea03ec02e82a108be3dd414683491d5903ee0428a2b01f503fe02c809281f7017415040e985ca0212049c04f1cd502165938085064a024c0748e4281270214192809301d3164c16683db043617141b38368813313b410d40939e9a021401480990126164c08a84ed02220ac47558f0303f22d7c5f5824703b208c40dd4099822a0c9404b82210735025e2c980a709c60ac40e340939e923d3c0718f06810b021404983fd0b89024e04c8e370132021401480931e323c6c78a82c707b610dc7358919009e3a8a049c099010a16140148115064a)))) (q (q (q (ReplayFast.packedGroup 6 0xc06180ea81db2fa407e803481d706fc04540c3803a030c068cead009e39d2061c01d0112030c0488f4b0b263c140018f2f05fe02a40a280d11de603ac0b28e41029a0d7c0b680af16be2c7c21b85ef047a2e0a075c2ff01e208cc3a78b8307f60fcc22680e984fe2ddc17e83ab00f606aa068c1c91c82057c7a440c3803a3c5400e809380a639d2044c01d1e72086c00ec01d01123c0400180928113007410c40739cee01be0278eae80831004037402182be3c5a00ec0eb0006007404587b10b2600840cf80c3011605dc00880d10b2618841058bbb0d6a059c044824703da0f8409d8f6d13aa1b8c0b580ec8043074c045401d81d601cc0108197003a02a40748437008204e2074c24d06ba0cc43768f6f0fc6303c08e404182ee0bfc1f080410292091c0c6401d80e603ac0cb801100420074074824702920f8409c84370fc6091477b41499eda1b8c359814902de093647e8e9e848b3e6c3f183e91d3d0076075802101220514039819702ee164c1ae800305fe00747a88ef702de08cc0b2814d1c8a2c7c5af8cd9047b1b4c58e401d812205dc1ae82ff04660914198843702720f847b686e30cf61acc391801d047909163768721047a1bd40718ef8847b38cc2a48e4684670f4c0fd83bb05d1065e0758021012201cc0088197134e1a8c279820d03da08f41784197832e0dfc03980eb032e0084119817707a6024417f83e91f3610dc09c8bcf081e03540278e1901c639ea119c0eb00e6065c0088eae832f03ac010859300e6082c0e486210d6a059c132801103da0b9c09d819713a9008603980eb004208ca10ac4f30b1608542008b628467004478b407380420bfc00380eb0042000c78780b5000603ac0108f0f01223cd42c982ff1e66051431982331c7605941b1817100e61ccc58f824707c22714175881b0b8a07b2119c1c9045907ce16e8e4681d703ac010800304663c446f681f3054e3bba121c0a100e23cfc0d0905d01de38f20f9c1f304770d1c75441f3869a0e543a881c903e508ce075823300aa37741538e66846703ac119823580aa016c726423380060084164805503d30e5473c82dd00be39ec3a882ac8393082c0788aff04062892075c0031e56000c04640218042000c0a180939e0e004477f40218042009602980591c9900860a18003004a000c0a18233004201c417f8011046a05940a681c503d202841ae80531c32399c0b88ae50392024c075423580420bfc02981fb1cce10dc22f875b0fc5008611a802506ba014c6ee8e191bfe05c401c80210cf63f4437186b11eda1f741f08a011cf508d601280f106ba0bfc02981fb086e117c7cd8e7b07c2094437080db0c6639e2119c003044908c679a81751e6508b6753804f1cdd08960298e6e83f70a5c268838703b504d66f582dd1be5000e001813503f60d44112822b0a060812115ce6b00aa3c42112c1fb0006050c102822186a2140a102c16106a2197c2cc80c9050608cc17e903912e6155c13341fb83f63d0c0a181f902b301740ac41fb826a3c4a001c20500063d040b081e6800704d40018ee9040a07ec0b080611ddd07ee0018ef082b3014c730414380a60184738400385fe0c9400380170006014c73d4003844208140b0851105fe005c07d82ff064a001c0fd805904a20884102835102de005c09a865f0b3216cc1ad84370bf6050c2b6828304d200ec2a383df071e0b64170810f07c20bf413b8649164a000c758824f0bad050e1a88511022614d430b81590bf214fc0a1422185fe0c94003822100ba3b62110c20503f20bfc192838b000d08161028f431dea144417f801701f6087e2cc80c9089e0a0c134803b05c218ac087420585fe0c940038f430a220d4408f805d1db907ee09a81f71df507e622e855483ef014c734411d82de04720f9cf391e7e3cf40f98e3c83eb0bfc00341f386c605c439990eb07c61ca470381eb8ba2008401c8dec83b30d8c0b98732839b0d8c0f5413585fe07141928135000d04be0e28325025e001a0dac0511db504d60da813504e60c9a0e3c0511db106d609a819d072a06d40e38e7b00aa3cfa0e3c135038e166432f843706b6073418d83030dc61c8c3a281d903cf39d402a8f3883b318cc2a285f70ada185c08941cd9bba01546f641c7826a046479b41b580f23cf209ac12f026a0b4c73d80511dc104d62f68225036a0584059820b072102ce2c980b30d6904be1b2845d01b22fd45c18139031a091425b825b214e0cec25982ce81f70d442cc85b308ce133c268861d1359002606482830a15001e07d80071e3a3c3400480b983c23c7a004cf211e4a0d441ed824d04ba0bf2003c0fb00123c3c0038f2b011b015473740078b263bb4796814b1e623ccc2aa85c5000237ac1f082cd063604c40f9800b213a3a9c04681ef01061ad407880068013002416480090222002405c815b15e60d4408cc0551ce502e605c80551cee161c02f83a31cc102e610c816d00aa39cc32f831f1bb901e602a8e78801300240e38f10801300247778ef51de20e742ad835103620a0432f400980f204bc08c801700123cfc76b8ded04aa04c465f81cd1c79002600480b9026a07f4579837d08a20d2c0fd82330e9e0fcc10240b99c562bcc1a88ed88013164c0cd867503b201446ee80b9001237fa0eccde31c020c6c0988a78826b014470c40798232) (ReplayFast.packedGroup 6 0x13403480e504320364083843d0222015470c8361058e02bc2c68e7881cb023406f8119006f09d401b404d84e6086406f80d9020a03940348107046a037c21e832501e2048c1748403022205bc02a8e7912ba091c0268d1c8247133c26381ce820f015473d4105813608d2072c0e5046902261bc808881cb037c03480d901120de4046406981be03940348325060a03640e4823480d301a406f80e581b208d4066c4f50416041c504406981be0364082839500d23cd477f8f33055a2e8c31982a500b605ac5048ea680d30e5427a854113220de4273871d01ca109410584f9081601a45b584ab019a0cea082c08d072a13d42a0899106f2139c38e80e5084a082c06a840a81cf06bc0cc88bd0586418206fc003017100460c1801109ce2c0a06cc00301af0074064c0051e1a03160298e6c817f001428f80c481430144769406f809e3a9201bc5b3013a0f7c10f40038012003c01b80a1017e39040af8009001e024c2c980031cea01bc0da40bf801239d405f804f1d5902fe0048003001e024c03a81b48143002400780930b26000c797851f014e070201bc0090126003c00180a1006e0342050c0090126000c02580d080eb164c13685e701e2347405e844d14f500f616b80de8023060c05383c90bce274c271820706ee2eca004c09300060294004800f0126164c00180a1064a00f4008806f0116032c02b80511c3239ec7268173088602a432a8e7880df09b42f3881b072500f617f800901420c940b2835d001e024c0018037072a05140bb801101ae01bc73d8e4d1cf218cc1f488a500ea00f2050c00f0006028473780f91ced0286049800f0012164c001813f0142084c02880a705590286007809305fe04bc06481c6806f164c10586b507922c3409a40098142003c0088e770142003c008806f006e014400440a1812600dc05040098126003c054800305fe02fc06c80091db102fe07382ac806f000c0078093006e012c05f81ff002a08b4755801102f502fe0c185930792049c09d81170279024e05f80931e29040607a827881f303e407dc51f03a103e628f816101f203ea05fc0bf001e004473b80531e2d03a61f980e8817f02fc07fc2251e1d02fe007800305fe147c05f80c5023902fe00c80bf023903260b080c88013144c0b0800881f70bfc07d40c588ba051c08f8b93071e03141a740fb87b616142aa85c504ae3fd4228840f084e08a207cc3db0aaa171412b81df08a20fcc13f40df85ce080407540a1838a07d201bc51f173200dc0c1810116f62c0c39f836d175100f61258f6c801f003c0f34037973209240c1820b09ca2dec4ea837703a9003e0a1800f0006029400e400f801e3c4401b823b1e560d7479f800305fe00f40b28e3d01423bbc0b980df1e7a1634107810305de0f245d1822f162e057418b8a5a81bf07341638729086e2e8c06dc5d10a02037407f40a1841639c402882ad0792418427284e70b0e1b24082403d80060bfc025834d04da0bbc0734037801e3c4417f8325007a028401b80030a3e2e640c88e3d06c601c4001851f1e7e0bfc79e840d0c8a0fa4319815902d60d1458180f91dae037c4e840a1807a01c40018325001e3c4417f80370a3e060c58180fb035900f60018325001e0bfc01b8ea90a3e3c445cc820b1ce2014401e8ed68097048c0b4400f80b60284001800f003a16340258eab0a26030e05383048097003c050801d0006163410783c90609003e06d80a1031a06fc061819d033e012c7998f511dee3914705843d02e600e400789b68097067c1f1804b060e065c3718ef91c1a19ec37e419d80060bfc0738304832f0f8c16e819681cf09b4078828f03f6067405e82010412139c2458a7b08ed036e0508003034a13cc0738f1b1d463c3c39b81a3087a38dc0b5882912ea0f8406e80da834b06340f481be824726740c18211034a275411c812283d301540f48e6e82d3082c0c1870b13aa138c091823902d106fe78d8f1905ba3c3a0d9c325000d028602d80a0835b147c84c818304da06b2050c32505fe001c05083950039028619282ff0142001a0a7c26d03390286001814f0a3e0bfc0d980a101f506ce0df823507c601540d98e7a829f017c0a7800303e606fc1f18055046a06ce28f81b3003a39844d48732837f147c78c8eb11dbe2e64105803d814e2c0c5c4906109ca00f20d9c51f06b60d8c0d981bf1c6e07b4101c587014d07ce001851f1e363acc770820b16062e2483084cb177d07b61b18e4283b33bbc03ec01700fa3caa0e9cf2b00fa3bba0e7c463052d06ce0d981be8193197c2d980c905060e3a0e5c51f05aa0b840cc89dc837f147c7f686a913b2131c25882408367147c5d681ab069616820cfc35d06c638ea0cec0f11a3a097c382419783b23bb20c6c18d1d51064e2558463099e101a0c6ceb11d660b74753404b83e638ea012c16d00ba00940254167839602bc37482bc829f0bfc192814e804b281c0454019804a0062059c5930392082c31086b502ce02cc0f1827b05b20aec09e8b8482b30fa4399414d838a001a0a4c95d048e2c94175829d017904e612983c4816f02dc71b40bf88ba03c405f8253044d04d6620820301060fcc04f411d8f62056476840fd802e067476640eb812a2cc2061cded026a37d2044c0f1006a06ac0d9819304ca0b040e7401d828608aa001c089003a)) (q (ReplayFast.packedGroup 6 0x29401f80d081af145c2c58fe8807f16141ed855509d2077c12b8229007e1712068cf43014b02940e280030042145c1a8811f023902960108325000a01dc003402180420894010815f00a639da010c077004202940af80d10b263c5a068c0031e2e0e8c059c08b004b014473b402180ee0084012858b000613ac2d88f2d0b16000c27585b102be3d0a012c0d11e5a02cc0688ef11e060d7c0128f448167034406d80d71e06057c0598f4481b73bc4068c39f044a034400081f706be00947a640d181a2035e1188efe81a3057c0fb8f4d016705d47a7402180ee02cc052802102be3c1a052c005000d0086052802081673bb40af8ef4815b00140d940a586be164c0b3407780ee001403e80ad016a02b405285930166164c5f88f2c814b035c05680a5064a13bc5fa80d101bd035e05680d70b262fc405984ef17ea036c06fc59317e23d0a044cea9000a3a9203bc08909de02b403b80cd9e7602661628f3680ef02b40448055046a082c03b81a701d639da044c07d013202b404480cc81b700141b385550b8a115420780d989ae097440640d1800a034206bc0b5015903462aa80ab0b89022627a80ad14120224085403b82260a0c01d40ad803a034471b80d7015a008478740ad81a2007406b8003015a3c5a068c14301ae0344029800303ba39da068c0531ce5021e0438002819f141407c40bf82c2028a059c4ef09f502b627785170249028602c81ba810f14640c2860b0e0e04340438156813701640298e54812701bc0018b97003101be037800f000a3c34001806f001e024c0ee8f16812701bc789408f80b2014c72f406f80de0c9402e82ad001e0014047809a80df0284037800f012607747984093801e02840378005012501be0078505001e01bc102409381263c72052c4ef12350286050806f1e59028e1ed85850aaa171419a88c305fa2f2414f842505be17a45c340a1801e001404dc09300b5026600480d0811b10dc17d405b80123c8a01dc10f0076044a025c4ad01a900460c180110096016c27184e52132054c4ee82630e7e06e413e81ff019e049a02dc04b0022060c3858bb30e76081c08b84df04fa139c12c81d705360542007c00f109e016c034c0091e7100a60148f1080b7003c42780478012086a007c00f1e3e0234007805b008e0ab202dc069001e072402a805b1ca901a600780550f49013601b804d052d003e0078a75013239c400e820b00d10266007801d14ea082c11a408f8eca13bc0c78735021206f4135408d80de037a03ec00900063c8a037c4ef06fa063c0378af280eb0f7417e406f806208fc095404d8326118c26382e8806f131426784070481002601b80050a76002402680d901220c4c769404d8a76002401b800501b23ca40268e3900ea3bac0378ed300e2110c05182c71d4a1c94793406f806e001429d8009009a38e403a8eeb02e601bc06c859301ca0f2478e81ef06c23ed433e86ad01ba3e7c151850080eb00dc002853b001239b4050806f006e001429d8009009a38e47948e6d01b2164c05f826d026a0f2478e816510362fd4103820d06c210a475286451e4e18cc452808f1bd101be01b80050a7600240268e391dfa3ca473680d9009e3a9402887251da63c9c071812f1e3901360268037000a14ec0048e6d00de0282038c005029901be01b80050a76002473680d900ea01ba026c037000a14ec0048e6d014214ec0048037000a3bf4794804d1dd605bc29d8009006e001473680d90b26013c752813901e219ac21b81491e4d013629d8009006e001473680d9000a14ec00480b300dd00de01b80711dde01f401b8327006e02347958f3f00e23bbc738804d0a76037c06c80991c7a05cc1b0804f1d52026c79e82c721d610dc06d8728813314ec06c804d026a09b406f80371ce2023404c8068811b00dc038853b01be013406c832702460392038c0370a76036406f804d1ce20c9c0448068806f14ec06c804d014a2f1c29d803705c50136026823b046a013608380fd01ce14ec02685ed01b201c47808eef1c7a3cac1b080ad04863b5a038c2190a7603f406c8071020e039c02685ed011a04445e38055055a386482e836101dd041e07e80e70a7601340e982350a7603f4073804d03a614ec07380d9067a013207ec0fd0a76036402680df09ea16447fe8f3681fb14ec06c804d01be13d4148823481cf14ec06c80df009a2f1c28d8591200203f2072c26d1712039c1a2403781b2013407280df025a00dc0838235087a026c02a8e19058e39e201bc0df01ca013409680d9022a00dc046412d81b204b411a413589c61394053412d84da053c0788b2509ce02f414e8bbc824709b438184e5108d039602680d901ca041201bc26d039600dc5c48bbf06890416778851304063bd2072c04d01b2037c11a808984da082c504812d0302288a026c04d064e01347808f3f1ce2037c06c80891c7a05c40728f2b06c2013c754809b1e7a381c5f981eb0e51039602680df006e3cda044c0d9009a3c0479f8e7101be0394777816f0112013c75480f10136048c79e82e90806041421b846309161fac4ae41059dde3c046f68d1d048e04c47c34089811201a2072c1c900d3013c754404d8432036406f8069009a0394082810700aa398422080570b2a393404d8e78820b3be47668e3304aa11040b8895d00ae3bdc04d8e9e81cb) (ReplayFast.packedGroup 6 0x794208874f0956071400085ed0b0a0014021806706ce034c02b805b012a0fc45e4816304fe16942e384e90a420194005406787b62e0c3a784ab000217b400282cd05da11a40948bd280b700140e2804301a2015e1ed8b83007a0794208858501a61d3c02b86b516c2020405e405787b61d3c2c288c30c2e00f40f18b83086e12ac0008005048e030405d805704ba0bf41a185f90e923e7c19740579366103a024c6f10e8e17e2021ceed00663d7201ec3db0e9e16142d48a83084e08dc2e585e8804f015c31640018b0a0f6c0028001004e00f40218555078612ac024801f0156103c1b380d900af077403e4049800a02d40108f288087000401f81f904ae00f4013858507b615541e1833508a20cdc03b80f305f900f6013800107b61a5c037801f030e00fc1664027807a3be4000c03d00160f6c51985850aaa0f0c155845300020e2400d80430d2e230c3018048800314141ed82fd055600040138555018e00c4519800500fa063c065403d8b0a0f6c0028115007a28cc00080170016019c03e81370aaa0f0c155845311861894301821700920bf40138359018e00bc032804301ea13e4075811c80930a545bb811d09f2402a01ec03d000a3ca201ecdf50b0a0f6c01e86e907860f843f4403d809200f478d8fd71bea046c7a8403d8b0a0f6c00281c5001a1d3c5c184ab1186015c207803d179603840f28bc902c20b340428f0a80af0f6c3a7858504ba109c17e80e103ca2f242928079014e3c2a024c3db000a1a5c024805b038a003402b405b87b61a5c02d40579e16033c03a82ac8093015c024408382c23bd203cc16105d901d62e283db0b0a0214136806a80e717141ed858511860b343e383c904da1b42037c06f001e085400f406f839201da030c0770316004400f405d80123bca02ac00300160c940c481f1067d01360058f2100fe3d02020c1c5006500ee0c48b9b00760df40fe8179107900ee579837d03fa062416886090ad200c4296899a804709d401185b307be027201cc03309d616342d88f0280670034002801d0066011c006803b006700340028069001a13b400280cc801b002c0068033003900de04f8060806700cc0068089007200dc1a98234806f078411a8079178e01541568e7b1cde03c40ca803706b60a5c06a846280730c54156823b01e206840264033801a00cc03e85ad09a6163409f80390206083c17781e5043a017413d865d215d00e611a823a806701f42c684eb0b623d0a006c04100de003401c8017006500e601c87ab011500e62e283e10b0a012c041400d80de01040064033817e00fa006c585011201f400683b5059a00cc02580391cd900361ed85550b8a161415580910002230c31285ff0c061ad417584f903c60364266800d06e610e43278568806701f42c280890b8a1554255843707c20f6c08a8007059a230c02587c7081e034c12e842716c2191c03a80e10dde0d0c04a8033065501be78b80890166164c039804b827203c4025844d065a0eec074404180de0102044c325022a001a037c0d700f9010602080678b5a01f2020c07d09d6162c2d8804100ce01bc2e240839cd63c346f382b51d4501be1f08def1ce63aac15a8f2080d7162c35a82eb0b9607945e485a480cf019c78940418d2e100402080f7012d019e05481b680cb05fc2b980450385018659280f1166500ce1ad817f129e00ca027ce8b009e3b0a02fc1db075606aa02ec4e300d5016e047835680a309bc02e80a08053003c7774021812601da00fc06f00ed003e00780768017007c0108051016e007c0148e3d1c320f6c2c280051c72000c05880771c661d3c6eb813707c2230c098800b0f8e019403388d680a3007c71f4029803e056a010ce43003f007c028802100b601a478f802909da026202dc05b00a300840f08047003e007401dc4ed00760b1408c403b80aa39da011c4fd013a088c134803b05c226ba010c01f00ee00840288eef05fe050c003835f02863c442c380031ce22f1c0278ed71d520e8c780816d033619942e88f9f0e8629dc011813307c20c6406e834300ea0902028c0770222008400f808300a20184192805f00aa0ab473c83e302aa1b9439380030a2a20a4046801c80c3007c010808300a20224001405180c202940288587015a015473d835f02fa10f40578f08815b01442c383250006146406140a5815a16041af8055003a39a40528e7a815b25b4001408980421454269408380ee0bfc03080068043008400f807703b201dc77a80770042005c03081f5000614542d68f4d07c6055402f88290dca0ab421b872705f63c5a010c05b00c2008202dc01f1e75008602d8003004213ac03b8089015a145c04140ad9e2e163477a8f071e9e3cc41af80a5887a02ba044c003004213ac00f8f110b1a16c479b40839fb63c5a02dc0210006273478b40519e3605f478c402180ee0bfc00f80071e9a3cec0be8f4e803f01dc0028021014a007c0008f20803f001473683db076a007c34b8039809e022200fc039003d00fe0b0803e80730014062401f800a3bac736805b07b616141da8f0d015a1d3c5c18de91c0a00e406d8efd02da2d7c0cd81e50ba2013c0288411003e022476980dd07e602f40a080c10105036e2c283a3059903462c580050296016a052c021000a3c92010c0770042029411080171de1029600180210a2e))) (q (q (ReplayFast.packedGroup 4 0x542e280010bda161400383fb07e615542b5807b08d2017c0054007800e006200dc09b009d004e2e2855509560f6c17e8425000a009c2078015000217b40d89039059a006c009402787b6001c34b8018802b001c00085ed07b605840fc803f01461a5c02840138356002a003c0010bda001c00980fb00ea019a009c007007a078c0f283db0e9e00042f68585118606c43168161002a01ca003c3db007a07943a780010bda16140028007072a230c0d88026800f0714002800700260584033803d03c607941ed874f001600bc1f98036805f010c00980310b0a002c01e83db17060794208816100ce034c04a83670e9e12ac01c83f104fe0d5402282fd05020c640174039807a07941ed8b830e9e12ac00085ed0b0a001446184f7081e13a412e852505f900c62c2800b007a0f6c5c181e50822058403380d3012a0d9c21b874f095600042f68571035205fc4618647009615a430b8b6106b60a04123834300920ca2017cb830e9e12ac1f08005081e02c40058031005e05ac05d86b503de018c77681770531004e1ed803d03ca1d3c0e280010bda16145e485a51186171c27480130a4200e4778401387b61d3c2c2803d03ca00042f68bc911861a5c5c1806b0b4a171c27481f90a2e0cdc00980ed0015010e0e28005036604dc1ed8b83007a) (ReplayFast.packedGroup 3 0x4400d801700aa000c28c800b031227745cd8013003e0dcc01585a10059007e86981010069005e009801680370324009c00500fa164c0008011076a0c941d18025056d00460098011001601b4001401780023c5a008c0ff002204540384013800a3c74004806d0015002600880170012008c03e4009800600240264011802601dc0c18011003e068c0078005010e006a009c013004e0c1408283a08027004c0144027805e009c01880011eb5009e013802f1eae00c60138029010600be28f8060804f009c1da800e804f0ed4005803b00b900660008f42802b034400f400d801a3bea009c0011de9001e7aa80018026)) (q (ReplayFast.packedGroup 2 0x2c004800d00060004003834c801b000410c8f008013000405c400384da2e6c0014007800200ec0044005801e000600c8001000a164c00b8005000e010477a4007800200447834005800a008400a8005800a004c003400580220014009800c802f00145f8807c8027014c0008e768023000400b80591d5e) (ReplayFast.packedGroup 1 0x2001409080030002050c0194003800200740048047001a001c0014009801a000c003800100d1001e03f800a8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28375 : (runProg 6 (evenMask 217) (s28375,get4 s28375 0) p28375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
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
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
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
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  intro h9 h50 h52 h66 h98 h116
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u74 := (R u98 (R u66 (R u65 Z70 65) 66) 98)
  have u82 := (R u98 (R u66 (R u65 Z71 65) 66) 98)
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
  have u114 := (R u50 Z2522 50)
  have u54 := (R u52 (R u50 (R u49 Z2523 49) 50) 52)
  have u58 := (R u52 (R u50 (R u49 Z2524 49) 50) 52)
  have u18 := (R u52 (R u50 (R u49 Z2526 49) 50) 52)
  have good : Claims4 f s28375 := ⟨⟨⟨⟨⟨⟨Z158,Z4851,Z158,Z158⟩,⟨Z1389,Z5334,Z1389,Z1389⟩,⟨Z2231,Z5806,Z2231,Z2231⟩,⟨Z3135,(R (R (R Z6932 u18 18) u70 70) u82 82),Z3135,Z3135⟩⟩,⟨⟨Z557,Z4981,Z557,Z557⟩,⟨(R u32 Z1520 32),Z5413,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2363 48),(R Z6058 u70 70),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3395,(R (R Z7222 u54 54) u74 74),Z3395,Z3395⟩⟩,⟨⟨Z775,Z5114,Z775,Z775⟩,⟨Z1770,Z5539,Z1770,Z1770⟩,⟨(R u52 (R u50 Z2643 50) 52),Z6292,(R u52 (R u50 Z2643 50) 52),(R u52 (R u50 Z2643 50) 52)⟩,⟨Z3708,(R (R Z7505 u18 18) u82 82),Z3708,Z3708⟩⟩,⟨⟨Z1185,Z5225,Z1185,Z1185⟩,⟨Z2021,Z5692,Z2021,Z2021⟩,⟨(R u113 Z2921 113),Z6488,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4749⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4887,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1412,Z5356,Z1412,Z1412⟩,⟨(R u48 Z2261 48),Z5832,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3184 u54 54) u58 58),Z7056,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨Z618,Z5030,Z618,Z618⟩,⟨(R u96 Z1559 96),Z5436,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2406 48),Z6128,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3462,(R (R Z7308 u18 18) u82 82),Z3462,Z3462⟩⟩,⟨⟨Z969,Z5140,Z969,Z969⟩,⟨(R u98 Z1846 98),Z5566,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2731,(R Z6340 u58 58),Z2731,Z2731⟩,⟨Z3820,(R (R (R Z7534 u18 18) u54 54) u82 82),Z3820,Z3820⟩⟩,⟨⟨(R u32 Z1206 32),Z5255,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2058 112),Z5718,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2988,(R Z6592 u58 58),Z2988,Z2988⟩,Z4767⟩⟩,⟨⟨⟨Z378,Z4920,Z378,Z378⟩,⟨(R u96 Z1457 96),Z5374,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2314,Z5861,Z2314,Z2314⟩,⟨Z3251,(R (R Z7091 u18 18) u82 82),Z3251,Z3251⟩⟩,⟨⟨(R Z668 u69 69),Z5065,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1603 96),Z5472,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2465 48),(R Z6182 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3543,Z7336,Z3543,Z3543⟩⟩,⟨⟨Z1044,Z5164,Z1044,Z1044⟩,⟨(R (R Z1923 u69 69) u97 97),Z5600,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2797,(R (R (R Z6384 u18 18) u54 54) u82 82),Z2797,Z2797⟩,⟨Z3866,(R (R (R Z7557 u18 18) u54 54) u82 82),Z3866,Z3866⟩⟩,⟨⟨(R u96 Z1247 96),Z5286,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5743,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3030,(R Z6676 u54 54),Z3030,Z3030⟩,Z4792⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),Z4944,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨Z1502,Z5395,Z1502,Z1502⟩,⟨Z2341,(R (R (R Z5973 u18 18) u68 68) u82 82),Z2341,Z2341⟩,⟨Z3320,(R (R (R Z7188 u18 18) u74 74) u82 82),Z3320,Z3320⟩⟩,⟨⟨Z736,Z5089,Z736,Z736⟩,⟨(R u96 Z1649 96),Z5502,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2487 112),Z6236,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3644,(R (R Z7410 u18 18) u82 82),Z3644,Z3644⟩⟩,⟨⟨(R (R Z1142 u70 70) u82 82),Z5186,(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,⟨Z1993,Z5658,Z1993,Z1993⟩,⟨Z2833,(R Z6432 u54 54),Z2833,Z2833⟩,Z3883⟩,⟨⟨(R (R Z1333 u18 18) u58 58),Z5314,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨Z2189,Z5775,Z2189,Z2189⟩,⟨Z3081,(R (R (R Z6765 u18 18) u68 68) u82 82),Z3081,Z3081⟩,Z4813⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4860,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1398,Z5338,Z1398,Z1398⟩,⟨Z2237,Z5817,Z2237,Z2237⟩,⟨Z3147,(R (R (R (R Z6954 u18 18) u54 54) u70 70) u82 82),Z3147,Z3147⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4992,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1530 32),Z5417,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2377 112),(R Z6076 u70 70),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3432,(R Z7231 u74 74),Z3432,Z3432⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5118,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1796,Z5547,Z1796,Z1796⟩,⟨(R u52 Z2647 52),Z6300,(R u52 Z2647 52),(R u52 Z2647 52)⟩,⟨Z3719,(R (R Z7510 u18 18) u82 82),Z3719,Z3719⟩⟩,⟨⟨Z1190,Z5230,Z1190,Z1190⟩,⟨Z2025,Z5696,Z2025,Z2025⟩,⟨(R u113 Z2930 113),Z6508,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4753⟩⟩,⟨⟨⟨Z336,Z4900,Z336,Z336⟩,⟨(R u32 Z1424 32),Z5360,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2275 112),Z5837,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3206,Z7064,Z3206,Z3206⟩⟩,⟨⟨(R u9 Z624 9),Z5038,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1574 32),Z5443,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2411 48),Z6140,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3500,(R (R Z7313 u18 18) u82 82),Z3500,Z3500⟩⟩,⟨⟨(R Z984 u81 81),Z5145,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5576,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2774,(R (R Z6350 u18 18) u82 82),Z2774,Z2774⟩,⟨Z3824,(R (R Z7538 u18 18) u82 82),Z3824,Z3824⟩⟩,⟨⟨(R u32 Z1218 32),Z5260,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2070 112),Z5726,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2996 u114 114),Z6603,(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4773⟩⟩,⟨⟨⟨(R Z403 u70 70),Z4927,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1473,Z5378,Z1473,Z1473⟩,⟨Z2326,Z5866,Z2326,Z2326⟩,⟨Z3260,Z7100,Z3260,Z3260⟩⟩,⟨⟨Z677,Z5071,Z677,Z677⟩,⟨(R u96 Z1607 96),Z5476,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2474 112),(R Z6190 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3572,Z7379,Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5170,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1950 u34 34) u54 54),Z5617,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z6396 u18 18) u82 82),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3871,(R (R (R Z7561 u18 18) u58 58) u82 82),Z3871,Z3871⟩⟩,⟨⟨(R u9 Z1257 9),Z5292,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2136,Z5747,Z2136,Z2136⟩,⟨Z3034,(R Z6688 u54 54),Z3034,Z3034⟩,Z4797⟩⟩,⟨⟨⟨Z471,Z4948,Z471,Z471⟩,⟨Z1507,Z5401,Z1507,Z1507⟩,⟨Z2345,(R Z5998 u68 68),Z2345,Z2345⟩,⟨Z3331,(R (R (R Z7203 u18 18) u74 74) u82 82),Z3331,Z3331⟩⟩,⟨⟨Z740,Z5094,Z740,Z740⟩,⟨(R u96 Z1653 96),Z5520,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z6246,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3651,(R (R Z7490 u18 18) u82 82),Z3651,Z3651⟩⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z5194,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z2004,Z5662,Z2004,Z2004⟩,⟨Z2837,Z6446,Z2837,Z2837⟩,Z4733⟩,⟨⟨(R (R Z1357 u74 74) u82 82),Z5318,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨Z2209,Z5779,Z2209,Z2209⟩,⟨(R Z3103 u116 116),(R (R (R Z6797 u18 18) u68 68) u82 82),(R Z3103 u116 116),(R Z3103 u116 116)⟩,Z4820⟩⟩⟩,⟨⟨⟨⟨Z263,Z4871,Z263,Z263⟩,⟨Z1403,Z5343,Z1403,Z1403⟩,⟨Z2241,Z5824,Z2241,Z2241⟩,⟨Z3155,(R Z6971 u70 70),Z3155,Z3155⟩⟩,⟨⟨Z588,Z5000,Z588,Z588⟩,⟨(R u32 Z1535 32),Z5422,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2387 112),Z6110,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3437,(R Z7258 u74 74),Z3437,Z3437⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5126,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5558,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2713 113),Z6314,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3756,(R (R Z7515 u18 18) u82 82),Z3756,Z3756⟩⟩,⟨⟨Z1195,Z5242,Z1195,Z1195⟩,⟨Z2029,Z5701,Z2029,Z2029⟩,⟨(R u113 Z2937 113),Z6528,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4758⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4908,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1440 96),Z5366,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2285 112),Z5846,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3211,Z7078,Z3211,Z3211⟩⟩,⟨⟨Z634,Z5046,Z634,Z634⟩,⟨(R u32 Z1579 32),Z5449,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2431 112),Z6156,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3519,(R (R Z7318 u18 18) u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u52 Z999 52),Z5150,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5580,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R Z2781 u114 114),(R (R Z6358 u18 18) u82 82),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3830,(R (R (R Z7543 u18 18) u58 58) u82 82),Z3830,Z3830⟩⟩,⟨⟨(R u96 Z1232 96),Z5264,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2076 112),Z5730,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3005,(R Z6620 u58 58),Z3005,Z3005⟩,Z4779⟩⟩,⟨⟨⟨(R u9 (R u1 Z411 1) 9),Z4935,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1484,Z5383,Z1484,Z1484⟩,⟨Z2332,Z5871,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7176 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z681,Z5078,Z681,Z681⟩,⟨(R u32 Z1633 32),Z5483,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2478 112),(R Z6206 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3613,(R (R Z7400 u18 18) u82 82),Z3613,Z3613⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5177,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u98 Z1956 98),Z5624,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2819,Z6404,Z2819,Z2819⟩,⟨Z3875,(R (R Z7566 u18 18) u82 82),Z3875,Z3875⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5302,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R (R Z2162 u34 34) u58 58),Z5764,(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨Z3045,(R Z6704 u58 58),Z3045,Z3045⟩,Z4802⟩⟩,⟨⟨⟨Z512,Z4959,Z512,Z512⟩,⟨Z1511,Z5405,Z1511,Z1511⟩,⟨(R u48 Z2349 48),(R Z6024 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3339,(R (R (R Z7208 u18 18) u74 74) u82 82),Z3339,Z3339⟩⟩,⟨⟨Z761,Z5100,Z761,Z761⟩,⟨(R u96 Z1657 96),Z5525,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2615 113),Z6264,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3666,(R (R (R Z7496 u18 18) u54 54) u82 82),Z3666,Z3666⟩⟩,⟨⟨Z1164,Z5201,Z1164,Z1164⟩,⟨Z2010,Z5674,Z2010,Z2010⟩,⟨Z2870,Z6458,Z2870,Z2870⟩,Z4737⟩,⟨⟨Z1362,Z5322,Z1362,Z1362⟩,⟨Z2218,Z5784,Z2218,Z2218⟩,⟨Z3109,(R (R (R (R Z6803 u18 18) u58 58) u68 68) u82 82),Z3109,Z3109⟩,Z4829⟩⟩⟩,⟨⟨⟨⟨Z309,Z4878,Z309,Z309⟩,⟨Z1408,Z5351,Z1408,Z1408⟩,⟨(R u48 Z2249 48),Z5828,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3179 u54 54) u58 58),(R (R (R Z7039 u18 18) u74 74) u82 82),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z5014,(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨(R u96 Z1549 96),Z5432,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2401,Z6118,Z2401,Z2401⟩,⟨Z3454,(R (R Z7293 u18 18) u82 82),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5133,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1818,Z5562,Z1818,Z1818⟩,⟨(R u113 Z2720 113),Z6324,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3761,(R (R Z7520 u18 18) u82 82),Z3761,Z3761⟩⟩,⟨⟨Z1199,Z5251,Z1199,Z1199⟩,⟨(R u48 Z2041 48),Z5705,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2978,Z6574,Z2978,Z2978⟩,Z4762⟩⟩,⟨⟨⟨Z354,Z4912,Z354,Z354⟩,⟨(R u96 Z1450 96),Z5370,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2305,Z5854,Z2305,Z2305⟩,⟨Z3236,(R (R Z7086 u18 18) u82 82),Z3236,Z3236⟩⟩,⟨⟨Z654,Z5059,Z654,Z654⟩,⟨(R u96 Z1599 96),Z5458,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2435 112),(R Z6174 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3525,Z7328,Z3525,Z3525⟩⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u116 116),Z5157,(R (R (R Z1039 u68 68) u82 82) u116 116),(R (R (R Z1039 u68 68) u82 82) u116 116)⟩,⟨(R Z1918 u97 97),Z5587,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R Z2786 u114 114),(R (R Z6368 u18 18) u82 82),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3860,(R (R Z7548 u18 18) u82 82),Z3860,Z3860⟩⟩,⟨⟨(R u96 Z1241 96),Z5269,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2104 u33 33) u57 57),Z5739,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6640,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4786⟩⟩,⟨⟨⟨(R u9 (R u1 Z420 1) 9),Z4939,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨Z1497,Z5391,Z1497,Z1497⟩,⟨Z2337,Z5951,Z2337,Z2337⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7181 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z721 u70 70),Z5082,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1645 96),Z5493,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2482 112),(R Z6220 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3617,(R (R (R Z7406 u18 18) u54 54) u82 82),Z3617,Z3617⟩⟩,⟨⟨Z1095,Z5182,Z1095,Z1095⟩,⟨(R Z1974 u70 70),Z5637,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2827,Z6418,Z2827,Z2827⟩,⟨Z3879,Z7614,Z3879,Z3879⟩⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5306,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2168,Z5768,Z2168,Z2168⟩,⟨Z3049,(R Z6735 u68 68),Z3049,Z3049⟩,Z4806⟩⟩,⟨⟨⟨Z519,Z4969,Z519,Z519⟩,⟨Z1515,Z5409,Z1515,Z1515⟩,⟨(R u48 Z2359 48),(R Z6042 u70 70),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3384,(R (R (R Z7213 u18 18) u74 74) u82 82),Z3384,Z3384⟩⟩,⟨⟨Z771,Z5107,Z771,Z771⟩,⟨(R u98 (R u66 Z1753 66) 98),Z5531,(R u98 (R u66 Z1753 66) 98),(R u98 (R u66 Z1753 66) 98)⟩,⟨(R u52 (R u50 Z2639 50) 52),Z6280,(R u52 (R u50 Z2639 50) 52),(R u52 (R u50 Z2639 50) 52)⟩,⟨Z3675,(R (R Z7500 u18 18) u82 82),Z3675,Z3675⟩⟩,⟨⟨Z1177,Z5211,Z1177,Z1177⟩,⟨Z2016,Z5683,Z2016,Z2016⟩,⟨(R Z2888 u116 116),Z6468,(R Z2888 u116 116),(R Z2888 u116 116)⟩,Z4742⟩,⟨⟨Z1380,Z5330,Z1380,Z1380⟩,⟨Z2227,Z5796,Z2227,Z2227⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6814 u68 68),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4837⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z4852,Z159,Z159⟩,⟨Z1394,Z5335,Z1394,Z1394⟩,⟨Z2233,Z5810,Z2233,Z2233⟩,⟨Z3141,(R (R (R Z6946 u18 18) u70 70) u82 82),Z3141,Z3141⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4982,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1521 32),Z5414,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2364 48),(R Z6066 u70 70),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3397,(R Z7223 u74 74),Z3397,Z3397⟩⟩,⟨⟨Z777,Z5115,Z777,Z777⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5540,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u52 (R u50 Z2644 50) 52),(R (R Z6294 u18 18) u82 82),(R u52 (R u50 Z2644 50) 52),(R u52 (R u50 Z2644 50) 52)⟩,⟨Z3710,(R (R (R Z7507 u18 18) u54 54) u82 82),Z3710,Z3710⟩⟩,⟨⟨Z1186,Z5227,Z1186,Z1186⟩,⟨Z2022,Z5693,Z2022,Z2022⟩,⟨(R u113 Z2924 113),Z6492,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4750⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4888,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1413,Z5357,Z1413,Z1413⟩,⟨(R u112 Z2269 112),Z5833,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3189,Z7059,Z3189,Z3189⟩⟩,⟨⟨(R u9 Z619 9),Z5032,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1560 96),Z5437,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2407 48),Z6134,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3465,(R (R Z7309 u18 18) u82 82),Z3465,Z3465⟩⟩,⟨⟨Z971,Z5141,Z971,Z971⟩,⟨(R (R Z1869 u68 68) u116 116),Z5571,(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨Z2762,Z6344,Z2762,Z2762⟩,⟨Z3821,(R (R Z7535 u18 18) u82 82),Z3821,Z3821⟩⟩,⟨⟨(R u32 Z1209 32),Z5256,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2061 112),Z5720,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2991,Z6596,Z2991,Z2991⟩,Z4768⟩⟩,⟨⟨⟨Z379,Z4921,Z379,Z379⟩,⟨(R u96 Z1458 96),Z5375,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2315,Z5862,Z2315,Z2315⟩,⟨Z3252,(R (R (R Z7092 u18 18) u58 58) u82 82),Z3252,Z3252⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5066,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1604 96),Z5473,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2471 48),(R Z6184 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3564,Z7344,Z3564,Z3564⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5166,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1924,Z5603,Z1924,Z1924⟩,⟨Z2807,(R (R Z6388 u18 18) u82 82),Z2807,Z2807⟩,⟨Z3868,(R (R (R (R Z7558 u18 18) u54 54) u58 58) u82 82),Z3868,Z3868⟩⟩,⟨⟨Z1250,Z5287,Z1250,Z1250⟩,⟨(R (R Z2133 u73 73) u97 97),Z5744,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3031,(R (R Z6680 u54 54) u58 58),Z3031,Z3031⟩,Z4793⟩⟩,⟨⟨⟨(R u9 Z429 9),Z4945,(R u9 Z429 9),(R u9 Z429 9)⟩,⟨Z1503,Z5396,Z1503,Z1503⟩,⟨Z2342,(R (R (R Z5974 u18 18) u68 68) u82 82),Z2342,Z2342⟩,⟨Z3322,(R Z7189 u74 74),Z3322,Z3322⟩⟩,⟨⟨Z737,Z5091,Z737,Z737⟩,⟨(R u96 Z1650 96),Z5512,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2511 113),(R (R Z6238 u18 18) u82 82),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3645,(R Z7418 u54 54),Z3645,Z3645⟩⟩,⟨⟨(R (R Z1144 u70 70) u82 82),Z5189,(R (R Z1144 u70 70) u82 82),(R (R Z1144 u70 70) u82 82)⟩,⟨Z1996,Z5659,Z1996,Z1996⟩,⟨Z2834,Z6436,Z2834,Z2834⟩,Z3884⟩,⟨⟨Z1337,Z5315,Z1337,Z1337⟩,⟨Z2203,Z5776,Z2203,Z2203⟩,⟨(R Z3099 u116 116),(R (R (R Z6779 u18 18) u68 68) u82 82),(R Z3099 u116 116),(R Z3099 u116 116)⟩,Z4815⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4861,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1400,Z5339,Z1400,Z1400⟩,⟨Z2238,Z5818,Z2238,Z2238⟩,⟨Z3152,(R (R (R Z6957 u18 18) u70 70) u82 82),Z3152,Z3152⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4994,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1531 32),Z5418,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2378 112),(R (R Z6084 u54 54) u70 70),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3433,(R Z7239 u74 74),Z3433,Z3433⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5120,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1797,Z5548,Z1797,Z1797⟩,⟨(R u52 Z2648 52),Z6302,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3721,(R (R Z7511 u18 18) u82 82),Z3721,Z3721⟩⟩,⟨⟨Z1191,Z5231,Z1191,Z1191⟩,⟨Z2026,Z5698,Z2026,Z2026⟩,⟨(R u113 Z2933 113),(R Z6516 u54 54),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4754⟩⟩,⟨⟨⟨Z346,Z4904,Z346,Z346⟩,⟨(R u32 Z1425 32),Z5363,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2279 112),Z5839,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3207,(R (R Z7068 u18 18) u82 82),Z3207,Z3207⟩⟩,⟨⟨Z628,Z5041,Z628,Z628⟩,⟨(R u32 Z1575 32),Z5446,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2428 112),Z6142,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3501,(R (R (R Z7315 u18 18) u54 54) u82 82),Z3501,Z3501⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5146,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5577,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2775,(R (R Z6352 u18 18) u82 82),Z2775,Z2775⟩,⟨Z3825,(R (R Z7539 u18 18) u82 82),Z3825,Z3825⟩⟩,⟨⟨(R u32 Z1219 32),Z5261,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2071 112),Z5727,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2997 u114 114),Z6604,(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4774⟩⟩,⟨⟨⟨(R Z404 u68 68),Z4929,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1476,Z5379,Z1476,Z1476⟩,⟨Z2327,Z5867,Z2327,Z2327⟩,⟨Z3261,(R Z7173 u74 74),Z3261,Z3261⟩⟩,⟨⟨Z678,Z5072,Z678,Z678⟩,⟨(R u32 Z1627 32),Z5480,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2475 112),(R Z6198 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3575,(R (R Z7389 u54 54) u58 58),Z3575,Z3575⟩⟩,⟨⟨Z1070,Z5171,Z1070,Z1070⟩,⟨(R u98 Z1951 98),Z5618,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2815,(R (R Z6398 u18 18) u82 82),Z2815,Z2815⟩,⟨Z3872,(R (R Z7563 u18 18) u82 82),Z3872,Z3872⟩⟩,⟨⟨Z1281,Z5293,Z1281,Z1281⟩,⟨Z2140,Z5748,Z2140,Z2140⟩,⟨Z3035,(R Z6692 u58 58),Z3035,Z3035⟩,Z4798⟩⟩,⟨⟨⟨Z472,Z4951,Z472,Z472⟩,⟨Z1508,Z5402,Z1508,Z1508⟩,⟨Z2346,(R Z6002 u68 68),Z2346,Z2346⟩,⟨Z3333,(R (R (R Z7204 u18 18) u74 74) u82 82),Z3333,Z3333⟩⟩,⟨⟨Z747,Z5095,Z747,Z747⟩,⟨(R u96 Z1654 96),Z5521,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2612 113),Z6248,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3656,(R (R Z7492 u18 18) u82 82),Z3656,Z3656⟩⟩,⟨⟨Z1148,Z5196,Z1148,Z1148⟩,⟨Z2006,Z5668,Z2006,Z2006⟩,⟨Z2838,Z6448,Z2838,Z2838⟩,Z4734⟩,⟨⟨(R (R Z1358 u74 74) u82 82),Z5319,(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨Z2211,Z5780,Z2211,Z2211⟩,⟨(R Z3104 u116 116),(R (R (R Z6798 u18 18) u68 68) u82 82),(R Z3104 u116 116),(R Z3104 u116 116)⟩,Z4822⟩⟩⟩,⟨⟨⟨⟨Z267,Z4875,Z267,Z267⟩,⟨Z1404,Z5344,Z1404,Z1404⟩,⟨Z2242,Z5825,Z2242,Z2242⟩,⟨Z3156,(R Z6974 u70 70),Z3156,Z3156⟩⟩,⟨⟨Z590,Z5001,Z590,Z590⟩,⟨(R u96 Z1546 96),Z5423,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2388 112),Z6112,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3439,(R Z7265 u74 74),Z3439,Z3439⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5127,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5559,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 Z2714 113),Z6316,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3758,(R (R (R Z7517 u18 18) u54 54) u82 82),Z3758,Z3758⟩⟩,⟨⟨Z1196,Z5247,Z1196,Z1196⟩,⟨(R u48 Z2032 48),Z5702,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2939 113),Z6532,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4759⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4909,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1444 96),Z5367,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2286 112),Z5848,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3222,(R (R Z7082 u18 18) u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u9 Z637 9),Z5052,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1580 32),Z5453,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2432 112),(R Z6160 u58 58),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3521,(R (R Z7319 u18 18) u82 82),Z3521,Z3521⟩⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z5151,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨Z1899,Z5581,Z1899,Z1899⟩,⟨(R Z2782 u114 114),(R (R Z6360 u18 18) u82 82),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3854,(R (R Z7544 u18 18) u82 82),Z3854,Z3854⟩⟩,⟨⟨(R u96 Z1235 96),Z5265,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2079,Z5731,Z2079,Z2079⟩,⟨Z3006,Z6624,Z3006,Z3006⟩,Z4780⟩⟩,⟨⟨⟨(R u9 (R u1 Z414 1) 9),Z4936,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨Z1485,Z5384,Z1485,Z1485⟩,⟨Z2333,Z5872,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7177 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z694,Z5079,Z694,Z694⟩,⟨(R u32 Z1642 32),Z5487,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2479 112),(R Z6207 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3614,(R (R Z7402 u18 18) u82 82),Z3614,Z3614⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5178,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1958,Z5627,Z1958,Z1958⟩,⟨Z2820,Z6408,Z2820,Z2820⟩,⟨Z3876,Z7571,Z3876,Z3876⟩⟩,⟨⟨(R Z1302 u81 81),Z5303,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u98 Z2164 98),Z5765,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3046,(R Z6708 u58 58),Z3046,Z3046⟩,Z4803⟩⟩,⟨⟨⟨(R u9 Z513 9),Z4960,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨Z1512,Z5406,Z1512,Z1512⟩,⟨(R u48 Z2350 48),(R Z6026 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3351,(R (R (R (R Z7210 u18 18) u54 54) u74 74) u82 82),Z3351,Z3351⟩⟩,⟨⟨Z765,Z5101,Z765,Z765⟩,⟨(R u96 Z1658 96),Z5526,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2616 113),Z6268,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3668,(R (R Z7497 u18 18) u82 82),Z3668,Z3668⟩⟩,⟨⟨Z1167,Z5202,Z1167,Z1167⟩,⟨Z2013,Z5675,Z2013,Z2013⟩,⟨Z2876,Z6460,Z2876,Z2876⟩,Z4738⟩,⟨⟨Z1374,Z5326,Z1374,Z1374⟩,⟨Z2219,Z5785,Z2219,Z2219⟩,⟨Z3115,(R (R (R Z6804 u18 18) u68 68) u82 82),Z3115,Z3115⟩,Z4831⟩⟩⟩,⟨⟨⟨⟨Z310,Z4882,Z310,Z310⟩,⟨Z1409,Z5352,Z1409,Z1409⟩,⟨(R u48 Z2253 48),Z5829,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3180 u54 54) u58 58),(R Z7040 u74 74),(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨(R Z614 u74 74),Z5015,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1556 96),Z5433,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2402 48),Z6120,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3455,Z7294,Z3455,Z3455⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5135,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u52 Z1828 52),Z5563,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u113 Z2724 113),(R Z6330 u54 54),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3762,(R (R Z7521 u18 18) u82 82),Z3762,Z3762⟩⟩,⟨⟨Z1200,Z5252,Z1200,Z1200⟩,⟨(R u48 Z2045 48),Z5706,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2979,Z6576,Z2979,Z2979⟩,Z4763⟩⟩,⟨⟨⟨Z360,Z4915,Z360,Z360⟩,⟨(R u96 Z1451 96),Z5371,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2311,Z5855,Z2311,Z2311⟩,⟨Z3248,(R (R Z7087 u18 18) u82 82),Z3248,Z3248⟩⟩,⟨⟨Z660,Z5060,Z660,Z660⟩,⟨(R u96 Z1600 96),Z5459,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2436 112),(R Z6176 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3528,(R Z7329 u58 58),Z3528,Z3528⟩⟩,⟨⟨(R (R Z1040 u68 68) u116 116),Z5158,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5589,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2787,(R (R Z6372 u18 18) u82 82),Z2787,Z2787⟩,⟨Z3861,(R (R (R Z7549 u18 18) u58 58) u82 82),Z3861,Z3861⟩⟩,⟨⟨(R u96 Z1242 96),Z5274,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2110,Z5740,Z2110,Z2110⟩,⟨Z3026,(R Z6644 u58 58),Z3026,Z3026⟩,Z4789⟩⟩,⟨⟨⟨(R u9 (R u1 Z421 1) 9),Z4940,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨Z1498,Z5392,Z1498,Z1498⟩,⟨Z2338,(R Z5958 u68 68),Z2338,Z2338⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7184 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5083,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u96 Z1646 96),Z5494,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2483 112),(R Z6228 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3618,(R (R Z7407 u18 18) u82 82),Z3618,Z3618⟩⟩,⟨⟨(R Z1119 u54 54),Z5183,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1977,Z5642,Z1977,Z1977⟩,⟨Z2829,Z6420,Z2829,Z2829⟩,⟨Z3880,(R (R Z7624 u54 54) u58 58),Z3880,Z3880⟩⟩,⟨⟨(R Z1328 u18 18),Z5309,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R u98 Z2170 98),Z5770,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3050,(R Z6744 u68 68),Z3050,Z3050⟩,Z4807⟩⟩,⟨⟨⟨Z522,Z4971,Z522,Z522⟩,⟨Z1516,Z5410,Z1516,Z1516⟩,⟨(R u48 Z2360 48),(R Z6050 u70 70),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3385,(R (R (R Z7214 u18 18) u74 74) u82 82),Z3385,Z3385⟩⟩,⟨⟨Z772,Z5109,Z772,Z772⟩,⟨(R u98 (R u66 Z1756 66) 98),Z5536,(R u98 (R u66 Z1756 66) 98),(R u98 (R u66 Z1756 66) 98)⟩,⟨(R u52 (R u50 Z2640 50) 52),(R Z6284 u58 58),(R u52 (R u50 Z2640 50) 52),(R u52 (R u50 Z2640 50) 52)⟩,⟨Z3684,(R (R Z7501 u18 18) u82 82),Z3684,Z3684⟩⟩,⟨⟨Z1180,Z5214,Z1180,Z1180⟩,⟨Z2018,Z5684,Z2018,Z2018⟩,⟨Z2890,(R Z6476 u54 54),Z2890,Z2890⟩,Z4743⟩,⟨⟨Z1382,Z5331,Z1382,Z1382⟩,⟨Z2228,Z5797,Z2228,Z2228⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z6851 u54 54) u68 68),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4842⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z4853,Z160,Z160⟩,⟨Z1395,Z5336,Z1395,Z1395⟩,⟨Z2235,Z5813,Z2235,Z2235⟩,⟨Z3145,(R (R (R Z6950 u18 18) u70 70) u82 82),Z3145,Z3145⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4986,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1522 32),Z5415,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2375 112),(R Z6070 u70 70),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3399,(R Z7225 u74 74),Z3399,Z3399⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5116,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5541,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u52 Z2645 52),(R (R Z6296 u18 18) u82 82),(R u52 Z2645 52),(R u52 Z2645 52)⟩,⟨Z3713,(R (R Z7508 u18 18) u82 82),Z3713,Z3713⟩⟩,⟨⟨Z1187,Z5228,Z1187,Z1187⟩,⟨Z2023,Z5694,Z2023,Z2023⟩,⟨(R u113 Z2927 113),Z6500,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4751⟩⟩,⟨⟨⟨Z334,Z4892,Z334,Z334⟩,⟨(R u32 Z1414 32),Z5358,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2273 112),Z5835,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3191,Z7060,Z3191,Z3191⟩⟩,⟨⟨Z621,Z5035,Z621,Z621⟩,⟨(R u96 Z1561 96),Z5438,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2408 48),Z6136,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3467,(R (R Z7311 u18 18) u82 82),Z3467,Z3467⟩⟩,⟨⟨Z980,Z5143,Z980,Z980⟩,⟨Z1871,Z5573,Z1871,Z1871⟩,⟨Z2768,Z6348,Z2768,Z2768⟩,⟨Z3822,(R (R (R Z7536 u18 18) u58 58) u82 82),Z3822,Z3822⟩⟩,⟨⟨(R u32 Z1212 32),Z5258,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2064 112),Z5724,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2993 u114 114),Z6598,(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4769⟩⟩,⟨⟨⟨Z389,Z4923,Z389,Z389⟩,⟨Z1463,Z5376,Z1463,Z1463⟩,⟨Z2318,Z5863,Z2318,Z2318⟩,⟨Z3258,(R (R Z7093 u18 18) u82 82),Z3258,Z3258⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5067,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1605 96),Z5474,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2472 112),(R Z6186 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3566,(R Z7350 u58 58),Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5167,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1945 u34 34) u54 54),Z5607,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R (R Z6390 u18 18) u58 58) u82 82),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3869,(R (R (R Z7559 u18 18) u54 54) u82 82),Z3869,Z3869⟩⟩,⟨⟨Z1254,Z5288,Z1254,Z1254⟩,⟨(R (R Z2134 u73 73) u97 97),Z5745,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3032,(R Z6684 u54 54),Z3032,Z3032⟩,Z4794⟩⟩,⟨⟨⟨(R u9 Z460 9),Z4946,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨Z1504,Z5397,Z1504,Z1504⟩,⟨Z2343,(R Z5978 u68 68),Z2343,Z2343⟩,⟨Z3326,(R Z7191 u74 74),Z3326,Z3326⟩⟩,⟨⟨Z738,Z5092,Z738,Z738⟩,⟨(R u96 Z1651 96),Z5513,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2512 113),(R (R Z6240 u18 18) u82 82),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3647,(R Z7420 u58 58),Z3647,Z3647⟩⟩,⟨⟨(R Z1145 u70 70),Z5191,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1998,Z5660,Z1998,Z1998⟩,⟨Z2835,(R Z6440 u58 58),Z2835,Z2835⟩,Z3885⟩,⟨⟨Z1340,Z5316,Z1340,Z1340⟩,⟨Z2204,Z5777,Z2204,Z2204⟩,⟨(R Z3100 u116 116),(R (R (R Z6794 u18 18) u68 68) u82 82),(R Z3100 u116 116),(R Z3100 u116 116)⟩,Z4816⟩⟩⟩,⟨⟨⟨⟨Z261,Z4865,Z261,Z261⟩,⟨Z1401,Z5340,Z1401,Z1401⟩,⟨Z2239,Z5822,Z2239,Z2239⟩,⟨Z3153,(R (R (R Z6958 u18 18) u70 70) u82 82),Z3153,Z3153⟩⟩,⟨⟨Z565,Z4995,Z565,Z565⟩,⟨(R u32 Z1533 32),Z5420,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2385 112),(R Z6098 u70 70),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3434,(R (R Z7245 u58 58) u74 74),Z3434,Z3434⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5121,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1799,Z5550,Z1799,Z1799⟩,⟨(R u113 Z2708 113),Z6304,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3735,(R (R Z7513 u18 18) u82 82),Z3735,Z3735⟩⟩,⟨⟨Z1192,Z5234,Z1192,Z1192⟩,⟨Z2027,Z5699,Z2027,Z2027⟩,⟨(R u113 Z2934 113),Z6520,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4755⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4905,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1430 32),Z5364,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2280 112),Z5841,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3208,Z7073,Z3208,Z3208⟩⟩,⟨⟨(R u9 Z630 9),Z5043,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1576 32),Z5447,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2429 112),Z6144,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3505,(R (R Z7316 u18 18) u82 82),Z3505,Z3505⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5147,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5578,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2776,(R (R Z6354 u18 18) u82 82),Z2776,Z2776⟩,⟨Z3826,(R (R (R Z7541 u18 18) u54 54) u82 82),Z3826,Z3826⟩⟩,⟨⟨(R u32 Z1221 32),Z5262,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2073 112),Z5728,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2998 u114 114),(R Z6612 u54 54),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4777⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z4930,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨Z1482,Z5380,Z1482,Z1482⟩,⟨Z2328,Z5869,Z2328,Z2328⟩,⟨Z3262,(R (R (R Z7174 u18 18) u74 74) u82 82),Z3262,Z3262⟩⟩,⟨⟨Z679,Z5073,Z679,Z679⟩,⟨(R u32 Z1628 32),Z5481,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2476 112),(R Z6200 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3589,(R (R Z7398 u18 18) u82 82),Z3589,Z3589⟩⟩,⟨⟨Z1077,Z5172,Z1077,Z1077⟩,⟨Z1953,Z5619,Z1953,Z1953⟩,⟨Z2816,(R (R Z6400 u18 18) u82 82),Z2816,Z2816⟩,⟨Z3873,(R (R (R Z7564 u18 18) u58 58) u82 82),Z3873,Z3873⟩⟩,⟨⟨Z1284,Z5298,Z1284,Z1284⟩,⟨Z2143,Z5750,Z2143,Z2143⟩,⟨Z3041,Z6696,Z3041,Z3041⟩,Z4799⟩⟩,⟨⟨⟨Z475,Z4953,Z475,Z475⟩,⟨Z1509,Z5403,Z1509,Z1509⟩,⟨Z2347,(R Z6016 u68 68),Z2347,Z2347⟩,⟨Z3335,(R (R (R Z7206 u18 18) u74 74) u82 82),Z3335,Z3335⟩⟩,⟨⟨Z748,Z5096,Z748,Z748⟩,⟨(R u96 Z1655 96),Z5522,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2613 113),Z6252,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3663,(R (R Z7493 u18 18) u82 82),Z3663,Z3663⟩⟩,⟨⟨Z1160,Z5197,Z1160,Z1160⟩,⟨Z2007,Z5669,Z2007,Z2007⟩,⟨Z2840,Z6450,Z2840,Z2840⟩,Z4735⟩,⟨⟨(R (R Z1359 u74 74) u82 82),Z5320,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2212,Z5782,Z2212,Z2212⟩,⟨Z3105,(R (R (R Z6799 u18 18) u68 68) u82 82),Z3105,Z3105⟩,Z4825⟩⟩⟩,⟨⟨⟨⟨Z300,Z4876,Z300,Z300⟩,⟨Z1406,Z5345,Z1406,Z1406⟩,⟨(R u48 Z2243 48),Z5826,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3157,(R Z7009 u70 70),Z3157,Z3157⟩⟩,⟨⟨Z591,Z5002,Z591,Z591⟩,⟨(R u96 Z1547 96),Z5424,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2389 112),(R (R Z6114 u18 18) u82 82),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3451,(R Z7274 u74 74),Z3451,Z3451⟩⟩,⟨⟨Z936,Z5129,Z936,Z936⟩,⟨(R (R Z1815 u67 67) u97 97),Z5560,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2718 113),Z6320,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3759,(R (R Z7518 u18 18) u82 82),Z3759,Z3759⟩⟩,⟨⟨Z1197,Z5248,Z1197,Z1197⟩,⟨(R u48 Z2035 48),Z5703,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2942,Z6570,Z2942,Z2942⟩,Z4760⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4910,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1445 96),Z5368,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2287 112),Z5849,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3234,(R (R Z7083 u18 18) u82 82),Z3234,Z3234⟩⟩,⟨⟨Z647,Z5053,Z647,Z647⟩,⟨(R u32 Z1581 32),Z5456,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2433 112),Z6164,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3522,Z7320,Z3522,Z3522⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5153,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1905,Z5585,Z1905,Z1905⟩,⟨(R Z2783 u114 114),(R (R Z6365 u18 18) u82 82),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3855,(R (R Z7545 u18 18) u82 82),Z3855,Z3855⟩⟩,⟨⟨(R u96 Z1236 96),Z5266,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2083,Z5733,Z2083,Z2083⟩,⟨Z3009,Z6628,Z3009,Z3009⟩,Z4784⟩⟩,⟨⟨⟨(R u9 (R u1 Z415 1) 9),Z4937,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨Z1486,Z5385,Z1486,Z1486⟩,⟨Z2334,(R Z5887 u74 74),Z2334,Z2334⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7179 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z695,Z5080,Z695,Z695⟩,⟨(R u96 Z1643 96),Z5488,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2480 112),(R Z6208 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3615,(R (R Z7403 u18 18) u82 82),Z3615,Z3615⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5179,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u98 Z1962 98),Z5631,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2821,Z6414,Z2821,Z2821⟩,⟨Z3877,(R Z7585 u58 58),Z3877,Z3877⟩⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5304,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2165,Z5766,Z2165,Z2165⟩,⟨Z3047,Z6712,Z3047,Z3047⟩,Z4804⟩⟩,⟨⟨⟨(R u9 Z515 9),Z4961,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨Z1513,Z5407,Z1513,Z1513⟩,⟨(R u48 Z2351 48),(R Z6030 u70 70),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3357,(R (R (R Z7211 u18 18) u74 74) u82 82),Z3357,Z3357⟩⟩,⟨⟨Z767,Z5103,Z767,Z767⟩,⟨(R u98 Z1749 98),Z5528,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2617 113),(R Z6274 u54 54),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3670,(R (R (R Z7498 u18 18) u58 58) u82 82),Z3670,Z3670⟩⟩,⟨⟨Z1173,Z5205,Z1173,Z1173⟩,⟨Z2014,Z5679,Z2014,Z2014⟩,⟨Z2882,Z6464,Z2882,Z2882⟩,Z4739⟩,⟨⟨Z1375,Z5327,Z1375,Z1375⟩,⟨Z2225,Z5786,Z2225,Z2225⟩,⟨Z3121,(R (R (R Z6805 u18 18) u68 68) u82 82),Z3121,Z3121⟩,Z4832⟩⟩⟩,⟨⟨⟨⟨Z320,Z4883,Z320,Z320⟩,⟨Z1410,Z5353,Z1410,Z1410⟩,⟨(R u48 Z2255 48),Z5830,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3181 u58 58),(R (R Z7054 u18 18) u82 82),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R Z616 u68 68),Z5017,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1557 96),Z5434,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2404 48),Z6122,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3456,Z7296,Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5136,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1840 u34 34),Z5564,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u113 Z2725 113),(R Z6332 u54 54),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3763,(R (R Z7531 u18 18) u82 82),Z3763,Z3763⟩⟩,⟨⟨Z1201,Z5253,Z1201,Z1201⟩,⟨(R u48 Z2048 48),Z5713,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2984,(R Z6584 u54 54),Z2984,Z2984⟩,Z4764⟩⟩,⟨⟨⟨Z366,Z4916,Z366,Z366⟩,⟨(R u96 Z1452 96),Z5372,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2312,Z5856,Z2312,Z2312⟩,⟨Z3249,(R (R Z7088 u18 18) u82 82),Z3249,Z3249⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5061,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1601 96),Z5462,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2462 48),(R (R (R Z6178 u18 18) u74 74) u82 82),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3531,Z7330,Z3531,Z3531⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u116 116),Z5159,(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R (R Z1041 u68 68) u82 82) u116 116)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5597,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2795,(R (R Z6376 u18 18) u82 82),Z2795,Z2795⟩,⟨Z3863,(R (R Z7550 u18 18) u82 82),Z3863,Z3863⟩⟩,⟨⟨(R u96 Z1244 96),Z5280,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2121,Z5741,Z2121,Z2121⟩,⟨Z3028,Z6648,Z3028,Z3028⟩,Z4790⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),Z4942,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1499,Z5393,Z1499,Z1499⟩,⟨Z2339,(R (R Z5962 u68 68) u74 74),Z2339,Z2339⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7185 u58 58) u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z724,Z5086,Z724,Z724⟩,⟨(R u96 Z1647 96),Z5497,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2484 112),(R Z6230 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3619,(R (R (R Z7408 u18 18) u58 58) u82 82),Z3619,Z3619⟩⟩,⟨⟨(R (R Z1121 u18 18) u54 54),Z5184,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨Z1989,Z5646,Z1989,Z1989⟩,⟨Z2830,Z6422,Z2830,Z2830⟩,⟨Z3881,Z7652,Z3881,Z3881⟩⟩,⟨⟨(R (R Z1329 u18 18) u58 58),Z5311,(R (R Z1329 u18 18) u58 58),(R (R Z1329 u18 18) u58 58)⟩,⟨(R u98 Z2176 98),Z5772,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3051,(R (R (R (R Z6750 u18 18) u68 68) u74 74) u82 82),Z3051,Z3051⟩,Z4808⟩⟩,⟨⟨⟨(R u9 Z525 9),Z4973,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨Z1517,Z5411,Z1517,Z1517⟩,⟨(R u48 Z2361 48),(R Z6052 u70 70),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3388,(R Z7215 u74 74),Z3388,Z3388⟩⟩,⟨⟨Z773,Z5111,Z773,Z773⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5537,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u52 (R u50 Z2641 50) 52),Z6288,(R u52 (R u50 Z2641 50) 52),(R u52 (R u50 Z2641 50) 52)⟩,⟨Z3704,(R (R Z7503 u18 18) u82 82),Z3704,Z3704⟩⟩,⟨⟨Z1181,Z5217,Z1181,Z1181⟩,⟨Z2019,Z5686,Z2019,Z2019⟩,⟨(R Z2891 u116 116),Z6480,(R Z2891 u116 116),(R Z2891 u116 116)⟩,Z4744⟩,⟨⟨Z1383,Z5332,Z1383,Z1383⟩,⟨Z2229,Z5801,Z2229,Z2229⟩,⟨Z3133,(R (R (R Z6887 u18 18) u70 70) u82 82),Z3133,Z3133⟩,Z4843⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z4854,Z161,Z161⟩,⟨Z1397,Z5337,Z1397,Z1397⟩,⟨Z2236,Z5815,Z2236,Z2236⟩,⟨Z3146,(R (R (R Z6952 u18 18) u70 70) u82 82),Z3146,Z3146⟩⟩,⟨⟨(R Z561 u73 73),Z4990,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1523 32),Z5416,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2376 112),(R Z6074 u70 70),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3403,(R Z7226 u74 74),Z3403,Z3403⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5117,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5543,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u52 Z2646 52),Z6298,(R u52 Z2646 52),(R u52 Z2646 52)⟩,⟨Z3715,(R (R (R Z7509 u18 18) u58 58) u82 82),Z3715,Z3715⟩⟩,⟨⟨Z1188,Z5229,Z1188,Z1188⟩,⟨Z2024,Z5695,Z2024,Z2024⟩,⟨(R u113 Z2928 113),Z6504,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4752⟩⟩,⟨⟨⟨Z335,Z4897,Z335,Z335⟩,⟨(R u32 Z1419 32),Z5359,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2274 112),Z5836,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3193,Z7061,Z3193,Z3193⟩⟩,⟨⟨Z622,Z5036,Z622,Z622⟩,⟨(R u32 Z1573 32),Z5442,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2409 48),Z6138,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3498,(R (R Z7312 u18 18) u82 82),Z3498,Z3498⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5144,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1873,Z5574,Z1873,Z1873⟩,⟨Z2770,(R (R Z6349 u18 18) u82 82),Z2770,Z2770⟩,⟨Z3823,(R (R Z7537 u18 18) u82 82),Z3823,Z3823⟩⟩,⟨⟨(R u32 Z1215 32),Z5259,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2067 112),Z5725,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2994 u114 114),Z6600,(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4770⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),Z4926,(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,⟨Z1466,Z5377,Z1466,Z1466⟩,⟨Z2319,Z5864,Z2319,Z2319⟩,⟨Z3259,(R (R Z7094 u18 18) u82 82),Z3259,Z3259⟩⟩,⟨⟨Z676,Z5068,Z676,Z676⟩,⟨(R u96 Z1606 96),Z5475,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2473 112),(R Z6188 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3569,Z7352,Z3569,Z3569⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5168,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z1948 u54 54),Z5610,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R (R Z6392 u18 18) u58 58) u82 82),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3870,(R (R (R Z7560 u18 18) u54 54) u82 82),Z3870,Z3870⟩⟩,⟨⟨Z1255,Z5291,Z1255,Z1255⟩,⟨(R (R Z2135 u73 73) u97 97),Z5746,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3033,(R Z6686 u54 54),Z3033,Z3033⟩,Z4796⟩⟩,⟨⟨⟨(R u9 Z463 9),Z4947,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨Z1505,Z5398,Z1505,Z1505⟩,⟨Z2344,(R Z5994 u68 68),Z2344,Z2344⟩,⟨Z3328,(R (R (R Z7202 u18 18) u74 74) u82 82),Z3328,Z3328⟩⟩,⟨⟨Z739,Z5093,Z739,Z739⟩,⟨(R u96 Z1652 96),Z5516,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2515 113),Z6244,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3649,(R (R Z7489 u18 18) u82 82),Z3649,Z3649⟩⟩,⟨⟨(R (R Z1146 u70 70) u82 82),Z5192,(R (R Z1146 u70 70) u82 82),(R (R Z1146 u70 70) u82 82)⟩,⟨Z2002,Z5661,Z2002,Z2002⟩,⟨Z2836,Z6444,Z2836,Z2836⟩,Z3886⟩,⟨⟨(R (R Z1354 u74 74) u82 82),Z5317,(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨Z2205,Z5778,Z2205,Z2205⟩,⟨Z3101,(R (R (R Z6795 u18 18) u68 68) u82 82),Z3101,Z3101⟩,Z4819⟩⟩⟩,⟨⟨⟨⟨Z262,Z4867,Z262,Z262⟩,⟨Z1402,Z5342,Z1402,Z1402⟩,⟨Z2240,Z5823,Z2240,Z2240⟩,⟨Z3154,(R Z6963 u70 70),Z3154,Z3154⟩⟩,⟨⟨Z567,Z4996,Z567,Z567⟩,⟨(R u32 Z1534 32),Z5421,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2386 112),(R Z6102 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3436,(R Z7247 u74 74),Z3436,Z3436⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5122,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1808,Z5552,Z1808,Z1808⟩,⟨(R u113 Z2712 113),Z6308,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3741,(R (R Z7514 u18 18) u82 82),Z3741,Z3741⟩⟩,⟨⟨Z1193,Z5236,Z1193,Z1193⟩,⟨Z2028,Z5700,Z2028,Z2028⟩,⟨(R u113 Z2936 113),(R Z6524 u58 58),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4757⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4906,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1432 32),Z5365,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2281 112),Z5842,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3210,Z7074,Z3210,Z3210⟩⟩,⟨⟨(R u9 Z631 9),Z5045,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1578 32),Z5448,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2430 112),(R Z6152 u54 54),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3506,(R (R (R Z7317 u18 18) u58 58) u82 82),Z3506,Z3506⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5149,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5579,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2780,(R (R Z6356 u18 18) u82 82),Z2780,Z2780⟩,⟨Z3829,(R (R Z7542 u18 18) u82 82),Z3829,Z3829⟩⟩,⟨⟨(R u96 Z1229 96),Z5263,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2074 112),Z5729,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2999,Z6616,Z2999,Z2999⟩,Z4778⟩⟩,⟨⟨⟨(R u9 (R u1 Z408 1) 9),Z4932,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨Z1483,Z5381,Z1483,Z1483⟩,⟨Z2330,Z5870,Z2330,Z2330⟩,⟨Z3264,(R Z7175 u74 74),Z3264,Z3264⟩⟩,⟨⟨Z680,Z5075,Z680,Z680⟩,⟨(R u32 Z1629 32),Z5482,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2477 112),(R Z6202 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3591,(R (R Z7399 u18 18) u82 82),Z3591,Z3591⟩⟩,⟨⟨Z1083,Z5173,Z1083,Z1083⟩,⟨(R u98 Z1955 98),Z5620,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2818,Z6402,Z2818,Z2818⟩,⟨Z3874,(R (R (R Z7565 u18 18) u58 58) u82 82),Z3874,Z3874⟩⟩,⟨⟨Z1293,Z5301,Z1293,Z1293⟩,⟨(R Z2159 u58 58),Z5751,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3044,Z6700,Z3044,Z3044⟩,Z4800⟩⟩,⟨⟨⟨Z478,Z4956,Z478,Z478⟩,⟨Z1510,Z5404,Z1510,Z1510⟩,⟨Z2348,(R (R Z6020 u58 58) u68 68),Z2348,Z2348⟩,⟨Z3337,(R (R (R Z7207 u18 18) u74 74) u82 82),Z3337,Z3337⟩⟩,⟨⟨Z749,Z5097,Z749,Z749⟩,⟨(R u96 Z1656 96),Z5524,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2614 113),Z6260,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3665,(R (R Z7494 u18 18) u82 82),Z3665,Z3665⟩⟩,⟨⟨Z1161,Z5199,Z1161,Z1161⟩,⟨Z2009,Z5673,Z2009,Z2009⟩,⟨(R Z2864 u54 54),Z6452,(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z4736⟩,⟨⟨Z1360,Z5321,Z1360,Z1360⟩,⟨Z2217,Z5783,Z2217,Z2217⟩,⟨Z3108,(R (R (R (R Z6801 u18 18) u54 54) u68 68) u82 82),Z3108,Z3108⟩,Z4828⟩⟩⟩,⟨⟨⟨⟨Z308,Z4877,Z308,Z308⟩,⟨Z1407,Z5346,Z1407,Z1407⟩,⟨(R u48 Z2247 48),Z5827,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3158,(R (R Z7011 u54 54) u70 70),Z3158,Z3158⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z5007,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u96 Z1548 96),Z5431,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2390 112),(R (R Z6116 u18 18) u82 82),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3452,(R Z7277 u74 74),Z3452,Z3452⟩⟩,⟨⟨Z941,Z5132,Z941,Z941⟩,⟨(R (R Z1817 u67 67) u97 97),Z5561,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2719 113),Z6322,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3760,(R (R (R Z7519 u18 18) u58 58) u82 82),Z3760,Z3760⟩⟩,⟨⟨Z1198,Z5250,Z1198,Z1198⟩,⟨(R u48 Z2039 48),Z5704,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2973,Z6572,Z2973,Z2973⟩,Z4761⟩⟩,⟨⟨⟨Z353,Z4911,Z353,Z353⟩,⟨(R u96 Z1446 96),Z5369,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2295,Z5853,Z2295,Z2295⟩,⟨Z3235,(R (R Z7084 u18 18) u82 82),Z3235,Z3235⟩⟩,⟨⟨Z648,Z5058,Z648,Z648⟩,⟨(R u32 Z1582 32),Z5457,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2434 112),Z6168,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3524,(R Z7327 u54 54),Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u116 116),Z5155,(R (R (R Z1038 u68 68) u82 82) u116 116),(R (R (R Z1038 u68 68) u82 82) u116 116)⟩,⟨Z1911,Z5586,Z1911,Z1911⟩,⟨(R Z2785 u114 114),(R (R Z6366 u18 18) u82 82),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3859,(R (R (R Z7547 u18 18) u54 54) u82 82),Z3859,Z3859⟩⟩,⟨⟨(R u96 Z1238 96),Z5267,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2084,Z5738,Z2084,Z2084⟩,⟨Z3018,(R Z6636 u54 54),Z3018,Z3018⟩,Z4785⟩⟩,⟨⟨⟨(R u9 (R u1 Z417 1) 9),Z4938,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨Z1489,Z5389,Z1489,Z1489⟩,⟨Z2335,Z5946,Z2335,Z2335⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7180 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z697,Z5081,Z697,Z697⟩,⟨(R u96 Z1644 96),Z5489,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2481 112),(R (R Z6216 u54 54) u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3616,(R (R Z7404 u18 18) u82 82),Z3616,Z3616⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5181,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R u98 Z1967 98),Z5633,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2823,Z6416,Z2823,Z2823⟩,⟨Z3878,(R Z7613 u54 54),Z3878,Z3878⟩⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5305,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u98 Z2167 98),Z5767,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3048,(R (R (R Z6734 u18 18) u68 68) u82 82),Z3048,Z3048⟩,Z4805⟩⟩,⟨⟨⟨Z518,Z4967,Z518,Z518⟩,⟨Z1514,Z5408,Z1514,Z1514⟩,⟨(R u48 Z2352 48),(R (R Z6034 u70 70) u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3359,(R (R (R (R Z7212 u18 18) u58 58) u74 74) u82 82),Z3359,Z3359⟩⟩,⟨⟨Z768,Z5106,Z768,Z768⟩,⟨(R u98 (R u66 Z1751 66) 98),Z5529,(R u98 (R u66 Z1751 66) 98),(R u98 (R u66 Z1751 66) 98)⟩,⟨(R Z2626 u116 116),(R Z6276 u54 54),(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3672,(R (R Z7499 u18 18) u82 82),Z3672,Z3672⟩⟩,⟨⟨Z1175,Z5208,Z1175,Z1175⟩,⟨Z2015,Z5681,Z2015,Z2015⟩,⟨(R Z2887 u116 116),Z6466,(R Z2887 u116 116),(R Z2887 u116 116)⟩,Z4741⟩,⟨⟨Z1376,Z5329,Z1376,Z1376⟩,⟨Z2226,Z5787,Z2226,Z2226⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z6809 u68 68),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,Z4833⟩⟩⟩,⟨⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4885,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1411,Z5354,Z1411,Z1411⟩,⟨(R u48 Z2260 48),Z5831,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3182 u54 54),Z7055,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z5019,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u96 Z1558 96),Z5435,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2405 48),Z6124,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3460,(R (R Z7307 u18 18) u82 82),Z3460,Z3460⟩⟩,⟨⟨Z967,Z5139,Z967,Z967⟩,⟨(R u98 Z1845 98),Z5565,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2726 113),Z6336,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3764,(R (R Z7532 u18 18) u82 82),Z3764,Z3764⟩⟩,⟨⟨(R u32 Z1203 32),Z5254,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2050 48),Z5714,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2985,Z6588,Z2985,Z2985⟩,Z4766⟩⟩,⟨⟨⟨Z377,Z4917,Z377,Z377⟩,⟨(R u96 Z1456 96),Z5373,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2313,Z5857,Z2313,Z2313⟩,⟨Z3250,(R (R (R Z7090 u18 18) u54 54) u82 82),Z3250,Z3250⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5062,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1602 96),Z5463,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2463 48),(R (R (R Z6180 u18 18) u74 74) u82 82),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3533,Z7331,Z3533,Z3533⟩⟩,⟨⟨Z1042,Z5160,Z1042,Z1042⟩,⟨(R (R Z1922 u69 69) u97 97),Z5599,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2796,(R (R (R Z6381 u18 18) u54 54) u82 82),Z2796,Z2796⟩,⟨Z3864,(R (R Z7551 u18 18) u82 82),Z3864,Z3864⟩⟩,⟨⟨(R u96 Z1245 96),Z5285,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2130 u97 97),Z5742,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3029,Z6652,Z3029,Z3029⟩,Z4791⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),Z4943,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1500,Z5394,Z1500,Z1500⟩,⟨Z2340,(R Z5970 u68 68),Z2340,Z2340⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7187 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z735,Z5087,Z735,Z735⟩,⟨(R u96 Z1648 96),Z5498,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2485 112),(R Z6232 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3620,(R (R Z7409 u18 18) u82 82),Z3620,Z3620⟩⟩,⟨⟨Z1125,Z5185,Z1125,Z1125⟩,⟨Z1990,Z5657,Z1990,Z1990⟩,⟨Z2832,Z6424,Z2832,Z2832⟩,Z3882⟩,⟨⟨(R Z1330 u58 58),Z5313,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u98 Z2179 98),Z5774,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R Z3075 u58 58),(R (R Z6755 u68 68) u74 74),(R Z3075 u58 58),(R Z3075 u58 58)⟩,Z4812⟩⟩,⟨⟨⟨Z531,Z4980,Z531,Z531⟩,⟨Z1518,Z5412,Z1518,Z1518⟩,⟨(R u48 Z2362 48),(R Z6054 u70 70),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3394,(R Z7220 u74 74),Z3394,Z3394⟩⟩,⟨⟨Z774,Z5113,Z774,Z774⟩,⟨Z1765,Z5538,Z1765,Z1765⟩,⟨(R u52 (R u50 Z2642 50) 52),Z6290,(R u52 (R u50 Z2642 50) 52),(R u52 (R u50 Z2642 50) 52)⟩,⟨Z3707,(R (R Z7504 u18 18) u82 82),Z3707,Z3707⟩⟩,⟨⟨Z1184,Z5224,Z1184,Z1184⟩,⟨Z2020,Z5687,Z2020,Z2020⟩,⟨(R Z2892 u116 116),(R Z6484 u58 58),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z4745⟩,⟨⟨Z1388,Z5333,Z1388,Z1388⟩,⟨Z2230,Z5802,Z2230,Z2230⟩,⟨Z3134,(R (R (R (R Z6903 u18 18) u70 70) u74 74) u82 82),Z3134,Z3134⟩,Z4850⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28375 ok28375)
