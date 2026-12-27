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
private def s37907 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 3293523) (lf 11007082518) (lf 1155209)) (node (lf 130304007577771) (lf 9297996768450533867548) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663051) (lf 9298276005921082507318) (lf 1663051) (lf 1663051)) (node (lf 991273) (lf 17248977060) (lf 991273) (lf 991273))) (node (node (lf 97316511015049) (lf 7822104113566684741648) (lf 891803996690890790) (lf 97316511015049)) (node (lf 133602945179827) (lf 9371765731446508404766) (lf 133602945179827) (lf 133602945179827)) (node (lf 1712209) (lf 9150566958536455831630) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 1998977) (lf 16577880243) (lf 16577880243))) (node (node (lf 119307280507017) (lf 8043708236831480463376) (lf 111062083518506) (lf 119307280507017)) (node (lf 8120639513) (lf 7896044225443127574568) (lf 8120639513) (lf 8120639513)) (node (lf 9076770979996205891734) (lf 1157506477490077708) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 138005018534075) (lf 111059801817096) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 270365) (lf 7822347312344609701912) (lf 270365) (lf 270365)) (node (lf 8523341883) (lf 9150422825756193669166) (lf 8523341883) (lf 8523341883)) (node (lf 16980353243) (lf 1157560354097512468) (lf 16980353243) (lf 16980353243)) (node (lf 3440913) (lf 82473304375316) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13490069641) (lf 3490145) (lf 7748434234160559046678) (lf 13490069641)) (node (lf 25841409253391) (lf 8043735265026314502172) (lf 25841409253391) (lf 25841409253391)) (node (lf 1495245659191222346) (lf 8043744288718243676218) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 9224444023324234301610) (lf 1071947981584711718) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 679963) (lf 6420178585559972954128) (lf 891810593760657458) (lf 679963)) (node (lf 99517816152213) (lf 9298059819944828796958) (lf 99517816152213) (lf 99517816152213)) (node (lf 16174948497) (lf 9150566962934502342742) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511255) (lf 1157562556476244038) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 120407194837147) (lf 6862891440528599253016) (lf 7748524321546269409330) (lf 120407194837147)) (node (lf 32439015923739) (lf 7896134297435675148328) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885013) (lf 1125988426924900364) (lf 16711885013) (lf 16711885013)) (node (lf 139105067180253) (lf 16375709708) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 161631833489447) (lf 6346391615862070296604) (lf 161631833489447) (lf 161631833489447)) (node (lf 17114325151) (lf 7896161322331974303790) (lf 17114325151) (lf 17114325151)) (node (lf 8523604047) (lf 1157536164975558678) (lf 8523604047) (lf 8523604047)) (node (lf 3408159) (lf 1098962981406064660) (lf 3408159) (lf 3408159)))) (node (node (node (lf 112711552868493) (lf 3408249) (lf 891802896508174362) (lf 112711552868493)) (node (lf 105015105872015) (lf 6420223629252828135454) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523139655) (lf 7822347338732888768584) (lf 44535523139655) (lf 44535523139655)) (node (lf 1648386740367253550) (lf 1157540564364312618) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 14295474325) (lf 7379472327789397770256) (lf 129755660976198) (lf 14295474325)) (node (lf 65424633258007) (lf 9298122870339612098590) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704738771155) (lf 9372081032898448162936) (lf 134704738771155) (lf 134704738771155)) (node (lf 135805189939383) (lf 17248977132) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 85837127663781805736280076) (lf 9297870665461944008728) (lf 16376283218) (lf 85837127663781805736280076)) (node (lf 102816351084699) (lf 9298140890235679752232) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584816600607743361050) (lf 891801246435426318) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140204578824415) (lf 8781325797102559870990) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 101716168335525) (lf 9297915703657241051164) (lf 101716168335525) (lf 101716168335525)) (node (lf 1515681) (lf 8043618184630142189620) (lf 1515681) (lf 1515681)) (node (lf 729169) (lf 765700457674129434) (lf 729169) (lf 729169)) (node (lf 3195187) (lf 8781397857995132813332) (lf 3195187) (lf 3195187)))) (node (node (node (lf 113260302041231) (lf 3506557) (lf 8781451904489196240922) (lf 113260302041231)) (node (lf 7583703057) (lf 7822203200455068467230) (lf 7583703057) (lf 7583703057)) (node (lf 122609439695047) (lf 9150666034429723279432) (lf 122609439695047) (lf 122609439695047)) (node (lf 9372026984762097385646) (lf 141303083319346) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 118209782210711) (lf 7896044212248988041232) (lf 1126035157779693686) (lf 118209782210711)) (node (lf 105015642742935) (lf 8043564134837543878696) (lf 105015642742935) (lf 105015642742935)) (node (lf 103366625961301253300994070) (lf 765700456466169864) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69827377979483) (lf 6567707497755597504520) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 52231030431771) (lf 7379517368183718068248) (lf 52231030431771) (lf 52231030431771)) (node (lf 4094009373) (lf 9371927868729675431980) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029675210) (lf 141298251235348) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3318163) (lf 93468018163726) (lf 3318163) (lf 3318163))) (node (node (lf 163831125229611) (lf 6862999529118679597084) (lf 163831125229611) (lf 163831125229611)) (node (lf 117661570236615) (lf 9150512902146787754038) (lf 117661570236615) (lf 117661570236615)) (node (lf 9445732885817342951584) (lf 1157560354500165658) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3162439) (lf 7748524305053594992660) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1351821) (lf 3490133) (lf 1071946881334886422) (lf 1351821)) (node (lf 130304812884139) (lf 7822320292945868685340) (lf 130304812884139) (lf 130304812884139)) (node (lf 181425459003467) (lf 8855337977568157040698) (lf 181425459003467) (lf 181425459003467)) (node (lf 7583899689) (lf 765703206922960934) (lf 7583899689) (lf 7583899689))) (node (node (lf 7674566190327676371080) (lf 9371630615761105649680) (lf 134151560003622) (lf 7674566190327676371080)) (node (lf 133053122248883) (lf 7822257243650597011486) (lf 133053122248883) (lf 133053122248883)) (node (lf 5436448785) (lf 9298239990318203011150) (lf 5436448785) (lf 5436448785)) (node (lf 139104664576213) (lf 17249026170) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7969822190145161576584) (lf 7896161305839299887120) (lf 16375955498) (lf 7969822190145161576584)) (node (lf 16711622839) (lf 9297996775047603634216) (lf 16711622839) (lf 16711622839)) (node (lf 5973401685) (lf 141298251169804) (lf 5973401685) (lf 5973401685)) (node (lf 9372081034555501002938) (lf 6272532573176966791180) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1319069) (lf 9371873814539030609944) (lf 1319069) (lf 1319069)) (node (lf 4228243487) (lf 7822320302841473335342) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 90170759233558) (lf 14832803997) (lf 14832803997)) (node (lf 3391763) (lf 1062931985363812372) (lf 3391763) (lf 3391763)))) (node (node (node (lf 110511187435657) (lf 3244399) (lf 115458787917846) (lf 110511187435657)) (node (lf 91276186993368266130636814) (lf 8043744272225569259548) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306960629963) (lf 9371909862027747311674) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057627309) (lf 1157560355305472038) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1946361877) (lf 7822131135164449013776) (lf 1107983375874834482) (lf 1946361877)) (node (lf 134702859460773) (lf 7896134291938117009438) (lf 134702859460773) (lf 134702859460773)) (node (lf 120410953392339) (lf 9298239994716249522262) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684415537923153974) (lf 1157555959674814538) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 119857371906203) (lf 7895909108658213191704) (lf 111063962566726) (lf 119857371906203)) (node (lf 94905178124558541550665754) (lf 9298086847040151207976) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711884953) (lf 725164211931660302) (lf 16711884953) (lf 16711884953)) (node (lf 9445872513900345131196) (lf 6567707501054132387854) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 127005875314855) (lf 6862900449926877265948) (lf 127005875314855) (lf 127005875314855)) (node (lf 1056817) (lf 8855401021365870575662) (lf 1056817) (lf 1056817)) (node (lf 14967070927) (lf 141303083089942) (lf 14967070927) (lf 14967070927)) (node (lf 3162407) (lf 801730903557947412) (lf 3162407) (lf 3162407)))) (node (node (node (lf 112711552966797) (lf 3539321) (lf 1107975678622351386) (lf 112711552966797)) (node (lf 8781505959783715651750) (lf 7822176178857304195102) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 43435743043599) (lf 9371873840927309676616) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192058063) (lf 141303620124714) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1237015) (lf 6862972500923845558288) (lf 945866983428735050) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 9298140884738121613342) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319253) (lf 725156514947497992) (lf 134704470319253) (lf 134704470319253)) (node (lf 9150697582724241866934) (lf 141303620681838) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 121506572230805) (lf 6862945483724127797272) (lf 16510779510) (lf 121506572230805)) (node (lf 7010609527555859234970) (lf 9372026945722454507560) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733373595) (lf 945844441963970574) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445881521099197104318) (lf 7453178238191565750286) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6789194545579406164104) (lf 7895981168451274506268) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 2105505) (lf 7896044233139708969014) (lf 2105505) (lf 2105505)) (node (lf 1827025) (lf 10805788698) (lf 1827025) (lf 1827025)) (node (lf 3424567) (lf 7305712375291212873748) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1187857) (lf 3408255) (lf 111061009776666) (lf 1187857)) (node (lf 16174686383) (lf 9297942726354516951070) (lf 16174686383) (lf 16174686383)) (node (lf 122609439694991) (lf 9372062992111659581512) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507192107185) (lf 1157560356110778418) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117659959230615) (lf 7600959357463881646096) (lf 8781451911086266007590) (lf 117659959230615)) (node (lf 9076653869361651925158) (lf 9371729708147047514152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415315) (lf 891801246032773128) (lf 135804250415315) (lf 135804250415315)) (node (lf 1702429936701104186) (lf 5682272789415183171592) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 122606218076311) (lf 9297978751853001097240) (lf 122606218076311) (lf 122606218076311)) (node (lf 12685107373) (lf 6863008546213539004462) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 1157518572655034388) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 111060204470286) (lf 3482023) (lf 3482023))) (node (node (lf 102266259734699) (lf 7896026204447548293148) (lf 102266259734699) (lf 102266259734699)) (node (lf 1646665) (lf 9298113876334496874550) (lf 1646665) (lf 1646665)) (node (lf 16242262246) (lf 93469495533610) (lf 16242262246) (lf 16242262246)) (node (lf 3293511) (lf 9076743921558627172372) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 22541666230281) (lf 3473751) (lf 6567788570245471715350) (lf 22541666230281)) (node (lf 130304812884133) (lf 9298059818845317169180) (lf 130304812884133) (lf 130304812884133)) (node (lf 129207314784459) (lf 8043699252721969889338) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726091) (lf 17248337958) (lf 15906726091) (lf 15906726091))) (node (node (lf 188437) (lf 6862891436130552741904) (lf 11409850410) (lf 188437)) (node (lf 11363464596172608782356) (lf 9150422816960100646942) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14027448521) (lf 9372081009808703979598) (lf 14027448521) (lf 14027448521)) (node (lf 136905641074869) (lf 1157540566243360838) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 32437673631771) (lf 9298122862643030704144) (lf 111062620389426) (lf 32437673631771)) (node (lf 12416524441) (lf 7896107275837910876200) (lf 12416524441) (lf 12416524441)) (node (lf 8120901717) (lf 10805673996) (lf 8120901717) (lf 8120901717)) (node (lf 2072701) (lf 81373255860236) (lf 2072701) (lf 2072701))) (node (node (lf 11611218085) (lf 9371900836136794882072) (lf 11611218085) (lf 11611218085)) (node (lf 12819325103) (lf 9371846805035894243374) (lf 12819325103) (lf 12819325103)) (node (lf 1826911) (lf 765700457405693974) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 9224047658170929299476) (lf 3490073) (lf 3490073)))) (node (node (node (lf 24740957921293) (lf 3375473) (lf 135249997512726) (lf 24740957921293)) (node (lf 97318524477583) (lf 8855419025868775440412) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960629901) (lf 9371927876426256826426) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080994218401956012) (lf 1157522972178006058) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 46732801155093) (lf 6420223621556246741008) (lf 14094205010) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 9298086841542593069086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 133055269994707) (lf 9150666044325327929434) (lf 133055269994707) (lf 133055269994707)) (node (lf 140204444672215) (lf 1157562556744679498) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1286173) (lf 6420178589958019465240) (lf 115462277578826) (lf 1286173)) (node (lf 103916399583387) (lf 9371900844932887904296) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909905947) (lf 747686058359308302) (lf 52232909905947) (lf 52232909905947)) (node (lf 2089087) (lf 738672811790483470) (lf 2089087) (lf 2089087))) (node (node (lf 126455515512999) (lf 8043492070646436053020) (lf 126455515512999) (lf 126455515512999)) (node (lf 1564849) (lf 8855419035764380090414) (lf 1564849) (lf 1564849)) (node (lf 17114587351) (lf 1107974029086474262) (lf 17114587351) (lf 17114587351)) (node (lf 3309863) (lf 129753379143700) (lf 3309863) (lf 3309863)))) (node (node (node (lf 43432789811215) (lf 3277179) (lf 1062940781859618842) (lf 43432789811215)) (node (lf 8781505959233624260750) (lf 9297915704756752678942) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100948774286038799349235726) (lf 8043744296414825070664) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 131407411798191) (lf 1157562554597195818) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 47830836387863) (lf 7822203192758487072784) (lf 129756466282578) (lf 47830836387863)) (node (lf 135802102669491) (lf 9372062969021915398174) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098997070630109332) (lf 725160912994074632) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 136905775554777) (lf 141303754948726) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8117414157133615939724) (lf 7895981166252251250712) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9224218816401005428890) (lf 7527055302971760164908) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245066907) (lf 1157555955648282638) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056893) (lf 134151425605646) (lf 1056893) (lf 1056893))) (node (node (lf 828759099802173576) (lf 6715398554930970476572) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 179225630408775) (lf 9297996782744185028662) (lf 179225630408775) (lf 179225630408775)) (node (lf 1810641) (lf 1157536165243994138) (lf 1810641) (lf 1810641)) (node (lf 3350935) (lf 108861583835156) (lf 3350935) (lf 3350935)))) (node (node (node (lf 44531361882121) (lf 3539327) (lf 16375824410) (lf 44531361882121)) (node (lf 11879653521) (lf 6863008537417445982238) (lf 11879653521) (lf 11879653521)) (node (lf 131405532684431) (lf 7896161339924160348238) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153054011731607728) (lf 13557309514) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 48929945329673) (lf 8855337954478412857360) (lf 15839051814) (lf 48929945329673)) (node (lf 9076653868811560468630) (lf 7896026211044618059816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976631447) (lf 945844441561317384) (lf 122609976631447) (lf 122609976631447)) (node (lf 139105067229403) (lf 747687707224096776) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 122606218043535) (lf 9371783742546483036184) (lf 122606218043535) (lf 122606218043535)) (node (lf 12685058205) (lf 8855256906177794457646) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 1157533965818052628) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 16375726094) (lf 3178761) (lf 3178761))) (node (node (lf 128655344124075) (lf 9371765730346996776988) (lf 128655344124075) (lf 128655344124075)) (node (lf 114912455614601) (lf 9150548930943806783542) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781959) (lf 2105508) (lf 16577781959) (lf 16577781959)) (node (lf 3260747) (lf 84672461881366) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1188989886728896521) (lf 3375457) (lf 1098969578610147350) (lf 1188989886728896521)) (node (lf 8707709976289488486564) (lf 7896134290838605381660) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128656686547147) (lf 9150512904345811009594) (lf 128656686547147) (lf 128656686547147)) (node (lf 16040943787) (lf 1157536166049300518) (lf 16040943787) (lf 16040943787))) (node (node (lf 221207) (lf 8043483056850111528976) (lf 134151828439082) (lf 221207)) (node (lf 134702591025331) (lf 7822320294045380313118) (lf 134702591025331) (lf 134702591025331)) (node (lf 16174948557) (lf 9298239993616737894484) (lf 16174948557) (lf 16174948557)) (node (lf 1117027414004367540) (lf 141303620354118) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 3959676955) (lf 5829873772398985314328) (lf 16376021042) (lf 3959676955)) (node (lf 67624059232307) (lf 9298059825442386935848) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564384969) (lf 1157540562351046668) (lf 14564384969) (lf 14564384969)) (node (lf 14020102025499227422780) (lf 97865930522636) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1368103) (lf 9298239960631389061144) (lf 1368103) (lf 1368103)) (node (lf 12819292319) (lf 8855364992568851546158) (lf 12819292319) (lf 12819292319)) (node (lf 6376087583) (lf 10805755926) (lf 6376087583) (lf 6376087583)) (node (lf 3440925) (lf 84672327663636) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10537279629) (lf 3539313) (lf 9076743922658138800150) (lf 10537279629)) (node (lf 96218744414351) (lf 9298239962830412316700) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132620) (lf 9298276008120105762874) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826572574799) (lf 1157533967294447658) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12147957909) (lf 7895963147455695224848) (lf 16510124150) (lf 12147957909)) (node (lf 31339772796967) (lf 8855392005370522796062) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972369429) (lf 9372063002007264231514) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905775308983) (lf 141303620452434) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 33537051025421) (lf 7822131139562495524888) (lf 135253487173706) (lf 33537051025421)) (node (lf 138001528610995) (lf 9298122875837170237480) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626072694811) (lf 801729253887852558) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138711701987074490430) (lf 82472901722126) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 26940786663433) (lf 7600815248872875294748) (lf 26940786663433) (lf 26940786663433)) (node (lf 1548465) (lf 9298239972726016966702) (lf 1548465) (lf 1548465)) (node (lf 17114587295) (lf 90170759266330) (lf 17114587295) (lf 17114587295)) (node (lf 3309867) (lf 1125990076729212948) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1216014783430770703) (lf 3391869) (lf 97866870046746) (lf 1216014783430770703)) (node (lf 3288719377) (lf 6715398556030482104350) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300559) (lf 9371909869724328706120) (lf 114912858300559) (lf 114912858300559)) (node (lf 9372026984762366017742) (lf 1157533967831318578) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 47832447049751) (lf 9371729694952907980816) (lf 1126015366570393682) (lf 47832447049751)) (node (lf 105015642841239) (lf 7379481348182792060968) (lf 105015642841239) (lf 105015642841239)) (node (lf 65426781003847) (lf 1157509775756574728) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302812229816) (lf 738668413341253640) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 34636696870935) (lf 7895990173451506008088) (lf 34636696870935) (lf 34636696870935)) (node (lf 4094124061) (lf 7527172396562072010796) (lf 4094124061) (lf 4094124061)) (node (lf 138003407855819) (lf 1157562552718147598) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105597) (lf 7305658328797149446158) (lf 2105597) (lf 2105597))) (node (node (lf 1342104577880981547) (lf 7895990175650529263644) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 127007486189767) (lf 9371846809433940754486) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105561) (lf 141303083122714) (lf 2105561) (lf 2105561)) (node (lf 3473729) (lf 130851816718356) (lf 3473729) (lf 3473729)))) (node (node (node (lf 82209907429036952849055752) (lf 6715299469142098378768) (lf 134156257542170) (lf 82209907429036952849055752)) (node (lf 1466419) (lf 7896026205547059920926) (lf 1466419) (lf 1466419)) (node (lf 8781587041621250719886) (lf 9150548944137946316878) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16443662547) (lf 2105580) (lf 16443662547) (lf 16443662547))) (node (node (lf 84122774184073) (lf 7600977371862391160848) (lf 8781596026274342125606) (lf 84122774184073)) (node (lf 8120639543) (lf 9297978760649094119464) (lf 8120639543) (lf 8120639543)) (node (lf 135804116066455) (lf 1157560353292206088) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204578857179) (lf 91268592222216) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 8191210140627843104910) (lf 8043681219631762702360) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16980091037) (lf 7600896323561772761134) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 141303083073556) (lf 6241755165) (lf 6241755165)) (node (lf 3211535) (lf 738672812193136660) (lf 3211535) (lf 3211535))) (node (node (lf 11068316686594672508940) (lf 7822257242551085383708) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 114362699792520) (lf 9298140897932261146678) (lf 114362699792520) (lf 114362699792520)) (node (lf 991345) (lf 115459728089170) (lf 991345) (lf 991345)) (node (lf 3359055) (lf 1098962981540282390) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 1220745) (lf 3375445) (lf 891802896239738902) (lf 1220745)) (node (lf 103915460059301) (lf 9371783744745506291740) (lf 103915460059301) (lf 103915460059301)) (node (lf 50033081294923) (lf 9372062982216054931510) (lf 50033081294923) (lf 50033081294923)) (node (lf 598057) (lf 141303754293366) (lf 598057) (lf 598057))) (node (node (lf 114908697059465) (lf 7895891089861657165840) (lf 945847192219435046) (lf 114908697059465)) (node (lf 133603213615283) (lf 7379535385880762466334) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436465225) (lf 9298140911126400680014) (lf 5436465225) (lf 5436465225)) (node (lf 16846315731) (lf 2105588) (lf 16846315731) (lf 16846315731))) (node (node (lf 6789122479188201341064) (lf 8855364976076177129488) (lf 115460130095146) (lf 6789122479188201341064)) (node (lf 12416639157) (lf 8043618178033072422952) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061472918) (lf 725164211797442572) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 138004481663163) (lf 115457848393736) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 270361) (lf 7896134288639582126104) (lf 270361) (lf 270361)) (node (lf 4228309039) (lf 9297996778346138517550) (lf 4228309039) (lf 4228309039)) (node (lf 14832853149) (lf 1125988427461771284) (lf 14832853149) (lf 14832853149)) (node (lf 3457297) (lf 7305586274501646270484) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11342651529) (lf 3514795) (lf 1062947378661048342) (lf 11342651529)) (node (lf 61026049810471) (lf 8855392004271011168284) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249052440094493458444) (lf 8855401027962940342330) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 130307900154029) (lf 1157555957258895398) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 679987) (lf 6862900443329807499280) (lf 945853789289201714) (lf 679987)) (node (lf 134702322573477) (lf 7600977379558972555294) (lf 134702322573477) (lf 134702322573477)) (node (lf 8855378520966094717072) (lf 9298140915524447191126) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69827109511223) (lf 1157540566511796298) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 120409073885339) (lf 7379400274593406222360) (lf 8781541989675883348018) (lf 120409073885339)) (node (lf 67623924949035) (lf 8043708250025619996712) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564368537) (lf 725160913396727822) (lf 14564368537) (lf 14564368537)) (node (lf 139105067180221) (lf 5534689832924518449166) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 161631833538599) (lf 6420178592157042720796) (lf 161631833538599) (lf 161631833538599)) (node (lf 1056829) (lf 9298113871936450363438) (lf 1056829) (lf 1056829)) (node (lf 6375989279) (lf 945844442500841494) (lf 6375989279) (lf 6375989279)) (node (lf 3440927) (lf 9076491719979493965844) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11611119757) (lf 3424633) (lf 909817295017689114) (lf 11611119757)) (node (lf 131404458746023) (lf 6715371534432717832222) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523106831) (lf 8855365006862502707272) (lf 44535523106831) (lf 44535523106831)) (node (lf 1648379043718479918) (lf 141303083253802) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 117110136348821) (lf 7600833256674315042832) (lf 1071965573972082758) (lf 117110136348821)) (node (lf 65425170161703) (lf 9371909846634584522782) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311307530389) (lf 88520619204628) (lf 119311307530389) (lf 119311307530389)) (node (lf 9372063017957968363734) (lf 141303754883190) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 85837127663781805736230924) (lf 9371657641756916432920) (lf 1999084) (lf 85837127663781805736230924)) (node (lf 138001260109995) (lf 9371927866530652176424) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733439179) (lf 1157533965415399438) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204578824383) (lf 6567734522651896659982) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 92919941079177) (lf 9371702679952213475356) (lf 92919941079177) (lf 92919941079177)) (node (lf 2105529) (lf 9371846808334429126708) (lf 2105529) (lf 2105529)) (node (lf 106390194915959185433296928) (lf 1157518573057687578) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391797) (lf 93468420816916) (lf 3391797) (lf 3391797)))) (node (node (node (lf 113261375783055) (lf 3539325) (lf 9076599809669085937690) (lf 113261375783055)) (node (lf 11879702701) (lf 7895990176750040891422) (lf 11879702701) (lf 11879702701)) (node (lf 131405532717255) (lf 9298239987019668127816) (lf 131405532717255) (lf 131405532717255)) (node (lf 9372022478413690945710) (lf 1071954578654478386) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 100066162573463) (lf 8043618164838932889616) (lf 93469628776486) (lf 100066162573463)) (node (lf 135802505322663) (lf 8855220874082240544808) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151126) (lf 1157522969896304648) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827377979451) (lf 81372987424776) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 86441664369572614550798358) (lf 7600878297068635340824) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8389107757) (lf 9372026947921477763116) (lf 8389107757) (lf 8389107757)) (node (lf 8191345281055680184474) (lf 747686058761961492) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3350935) (lf 97866064740366) (lf 3350935) (lf 3350935))) (node (node (lf 102816082665643) (lf 8043591149838238384156) (lf 102816082665643) (lf 102816082665643)) (node (lf 126457663258823) (lf 9298086854736732602422) (lf 126457663258823) (lf 126457663258823)) (node (lf 1925351) (lf 1157562553523453978) (lf 1925351) (lf 1925351)) (node (lf 3211591) (lf 7748542319452104507412) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1351829) (lf 3539285) (lf 134151425671190) (lf 1351829)) (node (lf 130303739125901) (lf 7896107269240841109532) (lf 130303739125901) (lf 130303739125901)) (node (lf 181425459019851) (lf 9150485882748046737466) (lf 181425459019851) (lf 181425459019851)) (node (lf 8120770601) (lf 1157518573862993958) (lf 8120770601) (lf 8120770601))) (node (node (lf 7674638256168252850316) (lf 5829873768000938803216) (lf 1107976778805067814) (lf 7674638256168252850316)) (node (lf 133053390684339) (lf 7896044219945569435678) (lf 133053390684339) (lf 133053390684339)) (node (lf 5436416017) (lf 9372026966613175435342) (lf 5436416017) (lf 5436416017)) (node (lf 139104664576181) (lf 909835987185123398) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7969822190145161560200) (lf 8855391997673941401616) (lf 135251339690026) (lf 7969822190145161560200)) (node (lf 12416622761) (lf 9371783751342576058408) (lf 12416622761) (lf 12416622761)) (node (lf 5973401673) (lf 747686058225090572) (lf 5973401673) (lf 5973401673)) (node (lf 9372081034554964132026) (lf 7305550241306580729868) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1319065) (lf 7896161310237346398232) (lf 1319065) (lf 1319065)) (node (lf 8523341871) (lf 7896107279136445759534) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 141298251251734) (lf 16980353229) (lf 16980353229)) (node (lf 3375385) (lf 8781325800401094754324) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110512261177481) (lf 3260783) (lf 15838920726) (lf 110512261177481)) (node (lf 97318524510375) (lf 8855401011470265925660) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793849485) (lf 8855419042361449857082) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104127393965) (lf 1125991177113255974) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5704458261) (lf 7895918111459421437968) (lf 1125997774384349234) (lf 5704458261)) (node (lf 134702859460757) (lf 8043708244528061857822) (lf 134702859460757) (lf 134702859460757)) (node (lf 133605361377491) (lf 9372026971011221946454) (lf 133605361377491) (lf 133605361377491)) (node (lf 1684415537855774774) (lf 141303620386890) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 981886983952629915) (lf 8043483061248158040088) (lf 115462009143366) (lf 981886983952629915)) (node (lf 103916399648939) (lf 9371873823335123632168) (lf 103916399648939) (lf 103916399648939)) (node (lf 9150562459341049888920) (lf 1157509776159227918) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9445872513900345000124) (lf 81373390077966) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 127005875364007) (lf 7600770212876601507868) (lf 127005875364007) (lf 127005875364007)) (node (lf 96718788214909369626001440) (lf 9150548926545760272430) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587355) (lf 1071945232067444758) (lf 17114587355) (lf 17114587355)) (node (lf 3211559) (lf 11007066132) (lf 3211559) (lf 3211559)))) (node (node (node (lf 918828892453732493) (lf 3187075) (lf 1125990077131866138) (lf 918828892453732493)) (node (lf 8781442908838841073806) (lf 7895963155152276619294) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028197556239) (lf 7896161336625625464904) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192058031) (lf 1107978977626996778) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2080579607) (lf 7379481334988652527632) (lf 1071967772995338314) (lf 2080579607)) (node (lf 93696104730989123407757334) (lf 9371927861033094037534) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269854716114) (lf 1157502079175065608) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9372063017957162926262) (lf 1108016361022341230) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 121506572230797) (lf 7895963151853741735960) (lf 16779214970) (lf 121506572230797)) (node (lf 9224227824150620029098) (lf 9298275998224501112872) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003542139035) (lf 1157540562485264398) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445881518900173848766) (lf 8781343811501069385742) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 828759099802173604) (lf 8043555121041219354652) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 9445588753034933305504) (lf 8043618185729653817398) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105567) (lf 17248239642) (lf 2105567) (lf 2105567)) (node (lf 3473719) (lf 7748434233061047418900) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9346855575561) (lf 3441023) (lf 115459056353306) (lf 9346855575561)) (node (lf 11879686313) (lf 9371729702649489375262) (lf 11879686313) (lf 11879686313)) (node (lf 131405532717199) (lf 9372081006510169096264) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057660081) (lf 1157562555134066738) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117659959279767) (lf 7822320286348798918672) (lf 108862791794726) (lf 117659959279767)) (node (lf 9076653869361651925142) (lf 6863008542915004121128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748119) (lf 1157533965012746248) (lf 119311441748119) (lf 119311441748119)) (node (lf 1702429936633724986) (lf 738672811387830280) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 105014032031887) (lf 9371765728147973521432) (lf 105014032031887) (lf 105014032031887)) (node (lf 12685107357) (lf 7600878309163263246382) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 801729254290505748) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 115458251046926) (lf 3514795) (lf 3514795))) (node (node (lf 1053944579064430763) (lf 8043600157037493141532) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 44535120453641) (lf 9371900852629469298742) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 141298654019626) (lf 16577847527) (lf 16577847527)) (node (lf 3342663) (lf 738675011350642710) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 40133852274697) (lf 3359067) (lf 91269531746326) (lf 40133852274697)) (node (lf 130303739076749) (lf 9371846795140289593372) (lf 130303739076749) (lf 130303739076749)) (node (lf 129207314800843) (lf 7896134307331279798330) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726059) (lf 891803996489564198) (lf 15906726059) (lf 15906726059))) (node (node (lf 221205) (lf 7379400270195359711248) (lf 891806195714146346) (lf 221205)) (node (lf 1387141674337476628) (lf 9297996769550045495326) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 16174948559) (lf 8855401042256591503444) (lf 16174948559) (lf 16174948559)) (node (lf 139104664330421) (lf 141303083483206) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 50029859676187) (lf 9298239956233342550032) (lf 115460666966066) (lf 50029859676187)) (node (lf 16711622825) (lf 8043681228427855724584) (lf 16711622825) (lf 16711622825)) (node (lf 5973385241) (lf 17248124940) (lf 5973385241) (lf 5973385241)) (node (lf 68727731888189) (lf 7748299120674179547148) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 12148088997) (lf 8855401009271242670104) (lf 12148088997) (lf 12148088997)) (node (lf 12819325087) (lf 7822347324439237607470) (lf 12819325087) (lf 12819325087)) (node (lf 6376087639) (lf 1157518572789252118) (lf 6376087639) (lf 6376087639)) (node (lf 3522841) (lf 6125012668180596998164) (lf 3522841) (lf 3522841)))) (node (node (node (lf 42333143965709) (lf 3457393) (lf 137449020801046) (lf 42333143965709)) (node (lf 131403519221927) (lf 9150566931048665137180) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062970472298815690) (lf 9150666026733141884986) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1135037413930401964) (lf 11409825834) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 46732801187861) (lf 6862945479326081286160) (lf 1933476) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 9371873817837565493278) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 133055538430163) (lf 9298239996915272777818) (lf 133055538430163) (lf 133055538430163)) (node (lf 140204444672183) (lf 141303083581522) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 15944730714125) (lf 6862900447727854010392) (lf 15839346762) (lf 15944730714125)) (node (lf 138001394393243) (lf 8043744278822639026216) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626341195803) (lf 1157516373229092878) (lf 67626341195803) (lf 67626341195803)) (node (lf 69827243729007) (lf 6124994650483552600078) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 126456052383911) (lf 9297870667660967264284) (lf 126456052383911) (lf 126456052383911)) (node (lf 1564833) (lf 9298140893534214635566) (lf 1564833) (lf 1564833)) (node (lf 14967038111) (lf 1157560354231730198) (lf 14967038111) (lf 14967038111)) (node (lf 3326247) (lf 1071946881200668692) (lf 3326247) (lf 3326247)))) (node (node (node (lf 43433863553039) (lf 3309947) (lf 8781397861293667696666) (lf 43433863553039)) (node (lf 1450033) (lf 6862963501421172195358) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929432590) (lf 8855401035659521736776) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773452495) (lf 11946696754) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 47832447000599) (lf 7895990169053459496976) (lf 1071972171041849426) (lf 47832447000599)) (node (lf 101717107859607) (lf 9372080983420424912926) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364884) (lf 1157506477221642248) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775554745) (lf 141304023384186) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8117414157133615890572) (lf 6715398552731947221016) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9224227823600260169882) (lf 8043618180232095678508) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003676356811) (lf 141303619895310) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056889) (lf 1107975677817045006) (lf 1056889) (lf 1056889))) (node (node (lf 828759099802157192) (lf 7527055294175667142684) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 179226167279687) (lf 8855337975369133785142) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105565) (lf 945844442769276954) (lf 2105565) (lf 2105565)) (node (lf 3375425) (lf 111060607123476) (lf 3375425) (lf 3375425)))) (node (node (node (lf 44533509398537) (lf 5756068777307456864272) (lf 135250265948186) (lf 44533509398537)) (node (lf 16174686377) (lf 7379517371482252951582) (lf 16174686377) (lf 16174686377)) (node (lf 131406606491791) (lf 8855392031758801862734) (lf 131406606491791) (lf 131406606491791)) (node (lf 1153054011597390000) (lf 17248632906) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 84628054252200188107210772) (lf 9150485859658302554128) (lf 130853024677926) (lf 84628054252200188107210772)) (node (lf 3825655861) (lf 8043600163634562908200) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 1157555955245629448) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067229371) (lf 11006967816) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 7010483411371519295630) (lf 7600959361861928157208) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16980091061) (lf 9150404811357684154414) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 909815645347594260) (lf 8389369941) (lf 8389369941)) (node (lf 3211529) (lf 8781541969884674048014) (lf 3211529) (lf 3211529))) (node (node (lf 1417261) (lf 7379535384781250838556) (lf 1417261) (lf 1417261)) (node (lf 119310502125705) (lf 9298122883533751631926) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 108862658322502) (lf 16577781927) (lf 16577781927)) (node (lf 3293515) (lf 7748326147769501958166) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1188989886728962057) (lf 3408225) (lf 93468555034646) (lf 1188989886728962057)) (node (lf 8707709976289488486540) (lf 8855364982673246896156) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128657491853515) (lf 9298086856935755857978) (lf 128657491853515) (lf 128657491853515)) (node (lf 16846250187) (lf 945847192018108454) (lf 16846250187) (lf 16846250187))) (node (node (lf 417815) (lf 9371648630159615164432) (lf 1107978977828323370) (lf 417815)) (node (lf 103915996995749) (lf 7896107270340352737310) (lf 103915996995749) (lf 103915996995749)) (node (lf 14027432081) (lf 9372026969911710318676) (lf 14027432081) (lf 14027432081)) (node (lf 1135041812513849524) (lf 1107994370789785670) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 6107160603) (lf 6198808653873847435288) (lf 135251876560946) (lf 6107160603)) (node (lf 33539064422427) (lf 9371846801737359360040) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711885015) (lf 141303083008012) (lf 16711885015) (lf 16711885015)) (node (lf 14020102025499227422780) (lf 7748434228663000907788) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 30239724216359) (lf 9372026936926361485336) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114325175) (lf 9150512897748741242926) (lf 17114325175) (lf 17114325175)) (node (lf 6376054863) (lf 891801246972297238) (lf 6376054863) (lf 6376054863)) (node (lf 3473693) (lf 7748326146669990330388) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11611021453) (lf 3211639) (lf 134156257509398) (lf 11611021453)) (node (lf 131403384971431) (lf 9372026939125384740892) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062970472097464460) (lf 9372062984415078187066) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826572574767) (lf 909820594022334506) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14295441557) (lf 9150341744470226436112) (lf 16778559610) (lf 14295441557)) (node (lf 65424767508519) (lf 9298113863140357341214) (lf 65424767508519) (lf 65424767508519)) (node (lf 51132995624981) (lf 9298276037806919712880) (lf 51132995624981) (lf 51132995624981)) (node (lf 135805995245751) (lf 1157560358258262098) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 51129237069837) (lf 7895918115857467949080) (lf 137452510462026) (lf 51129237069837)) (node (lf 105015911211163) (lf 9371909852132142661672) (lf 105015911211163) (lf 105015911211163)) (node (lf 67626072629275) (lf 1157522970298957838) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578889967) (lf 7305586271203111387150) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 31338833174537) (lf 7822176177757792567324) (lf 31338833174537) (lf 31338833174537)) (node (lf 1548449) (lf 9372026949020989390894) (lf 1548449) (lf 1548449)) (node (lf 778329) (lf 141298251284506) (lf 778329) (lf 778329)) (node (lf 3326251) (lf 6567788569145960087572) (lf 3326251) (lf 3326251)))) (node (node (node (lf 113810124972175) (lf 3416479) (lf 7305712378589747757082) (lf 113810124972175)) (node (lf 7583703087) (lf 6862972508620426952734) (lf 7583703087) (lf 7583703087)) (node (lf 131405666967751) (lf 8855419050058031251528) (lf 131405666967751) (lf 131405666967751)) (node (lf 9372026984762366017710) (lf 1157536166854606898) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 100615985504407) (lf 7822239221555506102288) (lf 134156391841902) (lf 100615985504407)) (node (lf 100617327796375) (lf 7600842277067709333544) (lf 100617327796375) (lf 100617327796375)) (node (lf 47834326425623) (lf 90170759118856) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315055288) (lf 7748272096877392019464) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 52228882915351) (lf 8855220865286147522584) (lf 52228882915351) (lf 52228882915351)) (node (lf 8389107771) (lf 9371864818334892130348) (lf 8389107771) (lf 8389107771)) (node (lf 120410684874907) (lf 725162013311025172) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105593) (lf 7453232281387094294542) (lf 2105593) (lf 2105593))) (node (node (lf 1342104577880981547) (lf 8855220867485170778140) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 127008023060679) (lf 7822347328837284118582) (lf 127008023060679) (lf 127008023060679)) (node (lf 1777825) (lf 1071945232335880218) (lf 1777825) (lf 1777825)) (node (lf 3506497) (lf 16375775252) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79724190736521) (lf 6862873421732043227152) (lf 765703207124287526) (lf 79724190736521)) (node (lf 32439284441139) (lf 8043600158137004769310) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092566125297806) (lf 9298122896727891165262) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662515) (lf 17248927854) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715094462613) (lf 9371864802941729341456) (lf 97867943788586) (lf 101715094462613)) (node (lf 3825639449) (lf 9371765736944066543656) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571270) (lf 1125988426656464904) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204578857147) (lf 93467615510536) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 8191210140627843072142) (lf 8855337958876459368472) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564735) (lf 7896044228741662457902) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 1071945231933227028) (lf 8389369885) (lf 8389369885)) (node (lf 3244303) (lf 6124994653782087483412) (lf 3244303) (lf 3244303))) (node (node (lf 1351112876781576204) (lf 8043618171436002656284) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 118760746303624) (lf 9150666024534118629430) (lf 118760746303624) (lf 118760746303624)) (node (lf 925769) (lf 141301338374226) (lf 925769) (lf 925769)) (node (lf 3457359) (lf 747687708163620886) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 1351817) (lf 3391829) (lf 909817294749253654) (lf 1351817)) (node (lf 95119232770189) (lf 7527172387765978988572) (lf 95119232770189) (lf 95119232770189)) (node (lf 1486237360290627659) (lf 9372080996614564446262) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 8121098313) (lf 137449960644730) (lf 8121098313) (lf 8121098313))) (node (node (lf 114910844559503) (lf 8043465042451602014224) (lf 129753513492518) (lf 114910844559503)) (node (lf 133603213631667) (lf 7527109338470707314718) (lf 133603213631667) (lf 133603213631667)) (node (lf 7583965263) (lf 9371927887421373104206) (lf 7583965263) (lf 7583965263)) (node (lf 16846315699) (lf 17248993398) (lf 16846315699) (lf 16846315699))) (node (node (lf 7969714099905612644488) (lf 9150512881256066826256) (lf 15839084586) (lf 7969714099905612644488)) (node (lf 12416639145) (lf 8855274917277769089064) (lf 12416639145) (lf 12416639145)) (node (lf 9076798001593970114710) (lf 1157509776025010188) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372081034555501134042) (lf 15838806024) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 270353) (lf 8855364980474223640600) (lf 270353) (lf 270353)) (node (lf 4228309023) (lf 9371783754641110941742) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 1157562553120800788) (lf 14832804045) (lf 14832804045)) (node (lf 3490065) (lf 7453160227091591118868) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13490135177) (lf 3539297) (lf 108861718052886) (lf 13490135177)) (node (lf 61026049810447) (lf 9298113862040845713436) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306155323595) (lf 9150548933142830039098) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091597) (lf 134151559979046) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10109185075051814371348) (lf 7379409277394614468624) (lf 129754318798898) (lf 10109185075051814371348)) (node (lf 134702322573461) (lf 8043699237328807100446) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728595) (lf 9371927891819419615318) (lf 1728595) (lf 1728595)) (node (lf 66528440148023) (lf 141303083515978) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 120409073901723) (lf 7600761203478323494936) (lf 8781560004074392862770) (lf 120409073901723)) (node (lf 67623924949019) (lf 8855364989270316662824) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711885001) (lf 725162012908371982) (lf 16711885001) (lf 16711885001)) (node (lf 139104664527069) (lf 5682263785514463297550) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 100617059377319) (lf 6641539521041959993372) (lf 100617059377319) (lf 100617059377319)) (node (lf 466993) (lf 9371900848231422787630) (lf 466993) (lf 466993)) (node (lf 8523603999) (lf 1157540563022135318) (lf 8523603999) (lf 8523603999)) (node (lf 3490079) (lf 747687708029403156) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13758603405) (lf 3449251) (lf 945846092036718618) (lf 13758603405)) (node (lf 131403384938639) (lf 6862945487022662680606) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232104534087) (lf 9150512912042392404040) (lf 52232104534087) (lf 52232104534087)) (node (lf 1648386740299874350) (lf 1071950180607967274) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 14295670933) (lf 9371720687753653223440) (lf 134153707487302) (lf 14295670933)) (node (lf 65424633159703) (lf 8855419026968287068190) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206611) (lf 141303753916449) (lf 134705007206611) (lf 134705007206611)) (node (lf 9372063017957968363702) (lf 137454792482938) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 86322065875085) (lf 6420223625954293252120) (lf 16376512622) (lf 86322065875085)) (node (lf 138001260109979) (lf 9150666016837537234984) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003542139091) (lf 909815644944941070) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445881521099734106334) (lf 84671925010446) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 97318121824393) (lf 6862963500321660567580) (lf 97318121824393) (lf 97318121824393)) (node (lf 1450145) (lf 9371909858729212428340) (lf 1450145) (lf 1450145)) (node (lf 1827037) (lf 801729254693158938) (lf 1827037) (lf 1827037)) (node (lf 3424565) (lf 7748398204264028389396) (lf 3424565) (lf 3424565)))) (node (node (node (lf 927837191354318991) (lf 3359103) (lf 9224173762259030786074) (lf 927837191354318991)) (node (lf 11879702697) (lf 8043564129339985739806) (lf 11879702697) (lf 11879702697)) (node (lf 113813078204559) (lf 9372026963314640552008) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 1157555958064201778) (lf 1974385) (lf 1974385))) (node (node (lf 117658348617879) (lf 9371783738148436525072) (lf 7748398214159633039398) (lf 117658348617879)) (node (lf 135801968320663) (lf 9150368779262130241576) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215052822) (lf 10805641224) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727731871803) (lf 7305577260705321746440) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 86441664369572614550765582) (lf 7822239225953552613400) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8389107741) (lf 9372080991117006307372) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675162) (lf 1157516373631746068) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3416479) (lf 7748434229762512535566) (lf 3416479) (lf 3416479))) (node (node (lf 129205167038635) (lf 6863008536317934354460) (lf 129205167038635) (lf 129205167038635)) (node (lf 126458200129735) (lf 9371873831031705026614) (lf 126458200129735) (lf 126458200129735)) (node (lf 1990887) (lf 91270472278054) (lf 1990887) (lf 1990887)) (node (lf 3227975) (lf 8781596016378737475604) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 90169886736520) (lf 3359063) (lf 1107975678353915926) (lf 90169886736520)) (node (lf 130304007577765) (lf 8043681221830785957916) (lf 130304007577765) (lf 130304007577765)) (node (lf 120410416455883) (lf 9298059835337991585850) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040960235) (lf 1157522971909570598) (lf 16040960235) (lf 16040960235))) (node (node (lf 7674638256168252850312) (lf 6198808649475800924176) (lf 1125991177314582566) (lf 7674638256168252850312)) (node (lf 133053390700723) (lf 8043618172535514284062) (lf 133053390700723) (lf 133053390700723)) (node (lf 7583965201) (lf 9298276019115222040654) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028053) (lf 1157536168196784198) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1269787) (lf 9298113855443775946768) (lf 137450362978346) (lf 1269787)) (node (lf 12416622745) (lf 7600959370658021179432) (lf 12416622745) (lf 12416622745)) (node (lf 5973401625) (lf 1157516373094875148) (lf 5973401625) (lf 5973401625)) (node (lf 9298289549712696230074) (lf 7453124193896525578252) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319057) (lf 8855392002071987912728) (lf 1319057) (lf 1319057)) (node (lf 8523341855) (lf 8855337970971087274030) (lf 8523341855) (lf 8523341855)) (node (lf 14832738461) (lf 747686058896179222) (lf 14832738461) (lf 14832738461)) (node (lf 3408153) (lf 1098960782382776340) (lf 3408153) (lf 3408153)))) (node (node (node (lf 900812294652559497) (lf 3285391) (lf 130851950936086) (lf 900812294652559497)) (node (lf 97318524510351) (lf 9298122869240100470812) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886871693) (lf 9150566947541339553850) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135039063399416012) (lf 1157562554328760358) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 29139004497941) (lf 8043492064049366286352) (lf 13288898630) (lf 29139004497941)) (node (lf 134702322458773) (lf 8855364983772758523934) (lf 134702322458773) (lf 134702322458773)) (node (lf 1089990970954121427) (lf 9372062999808240975958) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140204444672243) (lf 1107996569813041226) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 119859250954395) (lf 9371648634557661675544) (lf 15839313990) (lf 119859250954395)) (node (lf 103916399648923) (lf 7896161319033439420456) (lf 103916399648923) (lf 103916399648923)) (node (lf 1794139) (lf 90170759168014) (lf 1794139) (lf 1794139)) (node (lf 9445872513899808129212) (lf 7748299121773691174926) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 100067236446375) (lf 7822131141761518780444) (lf 100067236446375) (lf 100067236446375)) (node (lf 1564861) (lf 9298122879135705120814) (lf 1564861) (lf 1564861)) (node (lf 14967070879) (lf 1157555956185153558) (lf 14967070879) (lf 14967070879)) (node (lf 3227943) (lf 891802896105521172) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1171471) (lf 3219847) (lf 6567788572444494970906) (lf 1171471)) (node (lf 8781505959783715651726) (lf 8855193846986918133790) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61028197523471) (lf 8855392028460266979400) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735759) (lf 1157560355573907498) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5838675991) (lf 7527055287578597376016) (lf 134153975922762) (lf 5838675991)) (node (lf 101717107957927) (lf 9298239963929923944478) (lf 101717107957927) (lf 101717107957927)) (node (lf 990910679573217428) (lf 725157614459142152) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9372058511608756486326) (lf 1157560360137310318) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 8117288054694580748428) (lf 9297915701458217795608) (lf 1098989373040967750) (lf 8117288054694580748428)) (node (lf 9224227824150620029082) (lf 9372062974519473537064) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245066955) (lf 141303083024398) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105473) (lf 747687707626749966) (lf 2105473) (lf 2105473))) (node (node (lf 792726454291169416) (lf 9297933718055750565916) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1630279) (lf 8855274924974350483510) (lf 1630279) (lf 1630279)) (node (lf 1826977) (lf 891801247240732698) (lf 1826977) (lf 1826977)) (node (lf 3522871) (lf 1062947378526830612) (lf 3522871) (lf 3522871)))) (node (node (node (lf 44531361898505) (lf 3473791) (lf 15838953498) (lf 44531361898505)) (node (lf 11879686289) (lf 6862999530218191224862) (lf 11879686289) (lf 11879686289)) (node (lf 131406606491847) (lf 9372026965513663807564) (lf 131406606491847) (lf 131406606491847)) (node (lf 1153054011731837136) (lf 13288874054) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1253401) (lf 7896107262643771342864) (lf 111061815083046) (lf 1253401)) (node (lf 9076626847213796245654) (lf 7379517376979811090472) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441649815) (lf 909815644542287880) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204713140467) (lf 82472499068936) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 122606218076303) (lf 7379535382582227583000) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980091067) (lf 7822239238048180518958) (lf 16980091067) (lf 16980091067)) (node (lf 8389369947) (lf 10805739540) (lf 8389369947) (lf 8389369947)) (node (lf 3547567) (lf 15838855182) (lf 3547567) (lf 3547567))) (node (node (lf 128654538801323) (lf 9150404801462079504412) (lf 128654538801323) (lf 128654538801323)) (node (lf 48933166964745) (lf 8043744286519220420662) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911047) (lf 141299190890546) (lf 16040911047) (lf 16040911047)) (node (lf 3195211) (lf 6125012669280108625942) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 40134926016521) (lf 3539291) (lf 1062940781591183382) (lf 40134926016521)) (node (lf 130304812884109) (lf 8043699236229295472668) (lf 130304812884109) (lf 130304812884109)) (node (lf 1053962173398221003) (lf 8043708259921224646714) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16846282987) (lf 1157533967026012198) (lf 16846282987) (lf 16846282987))) (node (node (lf 417813) (lf 7600761199080276983824) (lf 945849391242690602) (lf 417813)) (node (lf 101716973740197) (lf 9371783745845017919518) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027448465) (lf 9298122900026426048596) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982863572) (lf 1071965573770756166) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 3959660571) (lf 9372026932528314974224) (lf 15839150130) (lf 3959660571)) (node (lf 16711622809) (lf 8855337967672552390696) (lf 16711622809) (lf 16711622809)) (node (lf 8120901657) (lf 891801246301208588) (lf 8120901657) (lf 8120901657)) (node (lf 1711438235534573660) (lf 6272568601973985820684) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 12148121765) (lf 9298122867041077215256) (lf 12148121765) (lf 12148121765)) (node (lf 17114325179) (lf 7896134300734210031662) (lf 17114325179) (lf 17114325179)) (node (lf 6376087631) (lf 801729254424723478) (lf 6376087631) (lf 6376087631)) (node (lf 3375389) (lf 6272586620770541846548) (lf 3375389) (lf 3375389)))) (node (node (node (lf 42334217707533) (lf 3482023) (lf 1062958373777489942) (lf 42334217707533)) (node (lf 131403519221903) (lf 9298140883638609985564) (lf 131403519221903) (lf 131403519221903)) (node (lf 990906280989769868) (lf 9298239979323086733370) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1135039063399170220) (lf 17248370730) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 10537345173) (lf 7379454313390888255504) (lf 15973253230) (lf 10537345173)) (node (lf 9002857885867424645268) (lf 7896161313535881281566) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 133055538446547) (lf 9372026973210245202010) (lf 133055538446547) (lf 133055538446547)) (node (lf 136905775440087) (lf 1071972170840522834) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 33537051025429) (lf 7379409281792660979736) (lf 130855440597066) (lf 33537051025429)) (node (lf 105015911276715) (lf 8855401018067335692328) (lf 105015911276715) (lf 105015911276715)) (node (lf 67626072694859) (lf 765700456868823054) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138711704186634616894) (lf 6272568603073497448462) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 126456052433063) (lf 9371657643955939688476) (lf 126456052433063) (lf 126456052433063)) (node (lf 2105535) (lf 9371927869829187059758) (lf 2105535) (lf 2105535)) (node (lf 17114587343) (lf 1125988427595989014) (lf 17114587343) (lf 17114587343)) (node (lf 3195179) (lf 134151425654804) (lf 3195179) (lf 3195179)))) (node (node (node (lf 43433863667727) (lf 3342715) (lf 1098969578878582810) (lf 43433863667727)) (node (lf 3288719405) (lf 8043555122140730982430) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300615) (lf 9150548940839411433544) (lf 114912858300615) (lf 114912858300615)) (node (lf 131407143362735) (lf 17248436274) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 3691241495) (lf 8043564121643404345360) (lf 134154512793682) (lf 3691241495)) (node (lf 135802102669479) (lf 6715398561528040243240) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269854716052) (lf 1157507576733286408) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 136905641107641) (lf 1157562559697469558) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1302559) (lf 7600842268271616311320) (lf 1302559) (lf 1302559)) (node (lf 4094124085) (lf 9297996777246626889772) (lf 4094124085) (lf 4094124085)) (node (lf 122610245001371) (lf 1107974028549603342) (lf 122610245001371) (lf 122610245001371)) (node (lf 1056881) (lf 1125990076326559758) (lf 1056881) (lf 1056881))) (node (node (lf 1400875) (lf 7600842270470639566876) (lf 1400875) (lf 1400875)) (node (lf 179226167328839) (lf 9150485880549023481910) (lf 179226167328839) (lf 179226167328839)) (node (lf 1810593) (lf 1157540563290570778) (lf 1810593) (lf 1810593)) (node (lf 3408193) (lf 115458653700116) (lf 3408193) (lf 3408193)))) (node (node (node (lf 82209907429036952849072140) (lf 5829855753602429288464) (lf 137449289236506) (lf 82209907429036952849072140)) (node (lf 16174686353) (lf 7600878300367170224158) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092566125297862) (lf 8043744299713359953998) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577896691) (lf 14094180434) (lf 16577896691) (lf 16577896691))) (node (node (lf 84628054252200188107210760) (lf 9298059812248247402512) (lf 16375922726) (lf 84628054252200188107210760)) (node (lf 3825655849) (lf 8855256902879259574312) (lf 3825655849) (lf 3825655849)) (node (lf 118211661586583) (lf 134151224229896) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067163835) (lf 945846090828759048) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 8191075032088930599054) (lf 7822320290746845429784) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12684992669) (lf 9297978763947629002798) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 945844442366623764) (lf 6241820701) (lf 6241820701)) (node (lf 3293449) (lf 9076743918260092289038) (lf 3293449) (lf 3293449))) (node (node (lf 26941055131661) (lf 7527109337371195686940) (lf 26941055131661) (lf 26941055131661)) (node (lf 118761216090310) (lf 8855419040162426601526) (lf 118761216090310) (lf 118761216090310)) (node (lf 15503777959) (lf 141300533067846) (lf 15503777959) (lf 15503777959)) (node (lf 3342667) (lf 1062934184521318422) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 10268844169) (lf 3440993) (lf 7748398205363540017174) (lf 10268844169)) (node (lf 8707709976289488437388) (lf 9298086840443081441308) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128657491869899) (lf 9371873833230728282170) (lf 128657491869899) (lf 128657491869899)) (node (lf 16846250155) (lf 1157540564095877158) (lf 16846250155) (lf 16846250155))) (node (node (lf 679959) (lf 6198817656675055681552) (lf 1125993376337838122) (lf 679959)) (node (lf 103915996995733) (lf 8855337962174994251806) (lf 103915996995733) (lf 103915996995733)) (node (lf 16174948553) (lf 9372081013107238862932) (lf 16174948553) (lf 16174948553)) (node (lf 1135043461982617780) (lf 1157560357452955718) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 50031738740763) (lf 6420169582758764707864) (lf 137450899849266) (lf 50031738740763)) (node (lf 67624059232283) (lf 9371864816135868874792) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384921) (lf 1071945231396356108) (lf 14564384921) (lf 14564384921)) (node (lf 1711438235534327868) (lf 108861046964236) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 1324087980348211239) (lf 9372062965723380514840) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 12819226783) (lf 9298086850338686091310) (lf 12819226783) (lf 12819226783)) (node (lf 8523604055) (lf 1157533965952270358) (lf 8523604055) (lf 8523604055)) (node (lf 3490077) (lf 1062934184387100692) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13758505101) (lf 3252619) (lf 747687708432056346) (lf 13758505101)) (node (lf 105015105904783) (lf 9372062967922403770396) (lf 105015105904783) (lf 105015105904783)) (node (lf 1062970472298815628) (lf 9372080998813587701818) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 62129856700463) (lf 1157536166317735978) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117110136316053) (lf 9297915697060171284496) (lf 909835987386449990) (lf 117110136316053)) (node (lf 30239992635415) (lf 8043744273325080887326) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544200349672429731860) (lf 9372063014101892137072) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140204310323383) (lf 1157562557281550418) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 51131384569883) (lf 8043492068447412797464) (lf 15839412306) (lf 51131384569883)) (node (lf 138001528610987) (lf 8855419032465845207080) (lf 138001528610987) (lf 138001528610987)) (node (lf 104576584825608357357961242) (lf 10805690382) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204578889951) (lf 7453160223793056235534) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 2751782921) (lf 7895963154052764991516) (lf 2751782921) (lf 2751782921)) (node (lf 2105533) (lf 9372062977818008420398) (lf 2105533) (lf 2105533)) (node (lf 778321) (lf 747686059164614682) (lf 778321) (lf 778321)) (node (lf 3457325) (lf 91269397528596) (lf 3457325) (lf 3457325)))) (node (node (node (lf 113811198828687) (lf 3441021) (lf 7748434236359582302234) (lf 113811198828687)) (node (lf 3288702993) (lf 7379481342685233922078) (lf 3288702993) (lf 3288702993)) (node (lf 114912858267791) (lf 9150566955237920948296) (lf 114912858267791) (lf 114912858267791)) (node (lf 8855513644349823500462) (lf 945853789087875122) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 118208171548823) (lf 7896026197850478526480) (lf 135256306122870) (lf 118208171548823)) (node (lf 135801968418983) (lf 7822203205952626606120) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426781003799) (lf 747686057956655112) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153058410180837560) (lf 5534689829625983565832) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 34636696870927) (lf 9371729699350954491928) (lf 34636696870927) (lf 34636696870927)) (node (lf 4094074909) (lf 7896161321232462676012) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855771) (lf 725164212334313492) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105585) (lf 7748380186566983991310) (lf 2105585) (lf 2105585))) (node (node (lf 163830319906859) (lf 9297942725255005323292) (lf 163830319906859) (lf 163830319906859)) (node (lf 127008023109831) (lf 7896134305132256542774) (lf 127008023109831) (lf 127008023109831)) (node (lf 2105553) (lf 1157555956453589018) (lf 2105553) (lf 2105553)) (node (lf 3522881) (lf 135249863294996) (lf 3522881) (lf 3522881)))) (node (node (node (lf 97316511015053) (lf 7379382255796850196496) (lf 801732004143317030) (lf 97316511015053)) (node (lf 1378133375436881971) (lf 9150404802561591132190) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 8781650092566125265038) (lf 9371909873022863589454) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846348531) (lf 1998881) (lf 16846348531) (lf 16846348531))) (node (node (lf 119307280507029) (lf 7822347307946563190800) (lf 8781451913285289263146) (lf 119307280507029)) (node (lf 8120639541) (lf 7379535391378320605224) (lf 8120639541) (lf 8120639541)) (node (lf 8191327264458147414166) (lf 725157614727577612) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204578791643) (lf 97865662087176) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1318945) (lf 9298059816646293913624) (lf 1318945) (lf 1318945)) (node (lf 4228341815) (lf 8043618181331607306286) (lf 4228341815) (lf 4228341815)) (node (lf 14832853205) (lf 1157555956050935828) (lf 14832853205) (lf 14832853205)) (node (lf 3293455) (lf 6272568606372032331796) (lf 3293455) (lf 3293455))) (node (node (lf 97318390292645) (lf 8855274910680699322396) (lf 97318390292645) (lf 97318390292645)) (node (lf 972891882211819656) (lf 9298239977124063477814) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 925737) (lf 17248911524) (lf 925737) (lf 925737)) (node (lf 3195219) (lf 765702106673135638) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 1220749) (lf 3424597) (lf 945846091768283158) (lf 1220749)) (node (lf 130303739125925) (lf 7600959364060951412764) (lf 130303739125925) (lf 130303739125925)) (node (lf 181424653697099) (lf 8043681238323460374586) (lf 181424653697099) (lf 181424653697099)) (node (lf 8121098281) (lf 141304022728826) (lf 8121098281) (lf 8121098281))) (node (node (lf 6493974569610265067656) (lf 9297843639466133225488) (lf 1071947981786038310) (lf 6493974569610265067656)) (node (lf 102266796671155) (lf 7600896314765679738910) (lf 102266796671155) (lf 102266796671155)) (node (lf 5436465169) (lf 9150666037728258162766) (lf 5436465169) (lf 5436465169)) (node (lf 16309182643) (lf 16778535034) (lf 16309182643) (lf 16309182643))) (node (node (lf 7969822190145161576596) (lf 9371873810140984098832) (lf 130853293113386) (lf 7969822190145161576596)) (node (lf 12416639129) (lf 9150422822457658785832) (lf 12416639129) (lf 12416639129)) (node (lf 1777753) (lf 90170759151628) (lf 1777753) (lf 1777753)) (node (lf 9372081034555501134010) (lf 16375676936) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1319071) (lf 9298086838244058185752) (lf 1319071) (lf 1319071)) (node (lf 8523341879) (lf 7600959373956556062766) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 1157509776696098838) (lf 16980353237) (lf 16980353237)) (node (lf 3522833) (lf 7748308132271480815636) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13490266249) (lf 3211631) (lf 111060741341206) (lf 13490266249)) (node (lf 61026049777679) (lf 9371900838335818137628) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082829) (lf 9298122885732774887482) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091565) (lf 141303620091942) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1220629) (lf 7526983229984559317008) (lf 134152365310002) (lf 1220629)) (node (lf 134702591025317) (lf 7822347315643144585246) (lf 134702591025317) (lf 134702591025317)) (node (lf 1522266157846528083) (lf 9150666042126304673878) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69826975031351) (lf 1071967772794011722) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 102265185861787) (lf 7822122132363240767512) (lf 134156257738802) (lf 102265185861787)) (node (lf 67623924883483) (lf 9150512894450206359592) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564270233) (lf 1157507577135939598) (lf 14564270233) (lf 14564270233)) (node (lf 139104664527037) (lf 738671712278839310) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 127005338443943) (lf 6715326497336932417564) (lf 127005338443943) (lf 127005338443943)) (node (lf 1056825) (lf 8043744282121173909550) (lf 1056825) (lf 1056825)) (node (lf 14967070935) (lf 129753177833494) (lf 14967070935) (lf 14967070935)) (node (lf 3522847) (lf 765702106538917908) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13758734477) (lf 3506553) (lf 1071946881603321882) (lf 13758734477)) (node (lf 7010555477762724118670) (lf 7379454321087469649950) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61028197556295) (lf 9298086864632337252424) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203907735783) (lf 1157555957527330858) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 954862087519273109) (lf 6715398548333900709904) (lf 1107994370991112262) (lf 954862087519273109)) (node (lf 93694038668630720082395158) (lf 9150566932148176764958) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330785941) (lf 137449759055994) (lf 121510330785941) (lf 121510330785941)) (node (lf 9372063017957968232630) (lf 141304023318650) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 103914386186389) (lf 6715371531134182948888) (lf 135255903092846) (lf 103914386186389)) (node (lf 138001260044443) (lf 9298239969427482083368) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510733439131) (lf 1157536164438687758) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445881521099733975230) (lf 7305604285601620901902) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 101716168335497) (lf 7379472334386467536924) (lf 101716168335497) (lf 101716168335497)) (node (lf 2105521) (lf 9372026952319524274228) (lf 2105521) (lf 2105521)) (node (lf 1827033) (lf 1157522971104264218) (lf 1827033) (lf 1827033)) (node (lf 3359031) (lf 97866467393556) (lf 3359031) (lf 3359031)))) (node (node (node (lf 113261375897743) (lf 3383707) (lf 108861986488346) (lf 113261375897743)) (node (lf 11879702673) (lf 8855220868584682405918) (lf 11879702673) (lf 11879702673)) (node (lf 131406606491851) (lf 9298276015816687157320) (lf 131406606491851) (lf 131406606491851)) (node (lf 13577380161132323012656) (lf 141303620190258) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 963870386419859607) (lf 7527172381168909221904) (lf 97867675353126) (lf 963870386419859607)) (node (lf 7010591510958326464662) (lf 9297942731852075089960) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748167) (lf 17248092168) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827243499579) (lf 7748299118475156291592) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 87421577519247) (lf 7896026202248525037592) (lf 87421577519247) (lf 87421577519247)) (node (lf 12685107381) (lf 9371756733043346669614) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029609626) (lf 765700457271476244) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3449251) (lf 108861181181966) (lf 3449251) (lf 3449251))) (node (node (lf 129205167055019) (lf 7822239228152575868956) (lf 129205167055019) (lf 129205167055019)) (node (lf 126458200178887) (lf 7896161326730020814902) (lf 126458200178887) (lf 126458200178887)) (node (lf 1990891) (lf 141298385584166) (lf 1990891) (lf 1990891)) (node (lf 3260743) (lf 1098993767732101140) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1122313) (lf 3424599) (lf 1125990076863430678) (lf 1122313)) (node (lf 130304007577741) (lf 8855337961075482624028) (lf 130304007577741) (lf 130304007577741)) (node (lf 129206509478091) (lf 9371846811632964010042) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846266603) (lf 11141390374) (lf 16846266603) (lf 16846266603))) (node (node (lf 7674638256168252833928) (lf 6420169578360718196752) (lf 801734203166572586) (lf 7674638256168252833928)) (node (lf 1482805) (lf 8855274911780210950174) (lf 1482805) (lf 1482805)) (node (lf 14027448525) (lf 9372062995410194464846) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028021) (lf 945864784204152902) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 2080612379) (lf 9371900831738748370960) (lf 108863597101106) (lf 2080612379)) (node (lf 16711622837) (lf 7822320299542938452008) (lf 16711622837) (lf 16711622837)) (node (lf 5973385289) (lf 765700456734605324) (lf 5973385289) (lf 5973385289)) (node (lf 9372076526007534436538) (lf 8781289767206029213708) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 99517413531813) (lf 9298113859841822457880) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325111) (lf 9150485876150976970798) (lf 12819325111) (lf 12819325111)) (node (lf 16980353181) (lf 1157516373765963798) (lf 16980353181) (lf 16980353181)) (node (lf 3424537) (lf 9076473705580984451092) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1155085) (lf 3342703) (lf 16375791638) (lf 1155085)) (node (lf 131403519221931) (lf 9371909845535072895004) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306155323533) (lf 9298140900131284402234) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135039063399415980) (lf 801734202965245994) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 46731190542357) (lf 9297870661063897497616) (lf 13557334090) (lf 46731190542357)) (node (lf 6936804533563976614036) (lf 9150512888952648220702) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119861130461395) (lf 9372081014206750490710) (lf 119861130461395) (lf 119861130461395)) (node (lf 140204444672231) (lf 1157560357721391178) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 119859250970779) (lf 6198817661073102192664) (lf 16376184902) (lf 119859250970779)) (node (lf 138001394393267) (lf 9298113868637915480104) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626206978075) (lf 141298251186190) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445872510601273245884) (lf 5682272792713718054926) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1035927981531660455) (lf 7895918118056491204636) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1564857) (lf 9371909855430677545006) (lf 1564857) (lf 1564857)) (node (lf 14967038159) (lf 134151224344598) (lf 14967038159) (lf 14967038159)) (node (lf 3260711) (lf 945846091634065428) (lf 3260711) (lf 3260711)))) (node (node (node (lf 25840603766799) (lf 3244411) (lf 91269800181786) (lf 25840603766799)) (node (lf 8781505959783715618958) (lf 9150341752166807830558) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929465414) (lf 9298113886230101524552) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507191861423) (lf 1125993376136511530) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 30238650343447) (lf 7600842263873569800208) (lf 1126010968523882570) (lf 30238650343447)) (node (lf 101717107957911) (lf 9372026940224896368670) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834406036) (lf 1157503178686709768) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13872528070710259286072) (lf 1157562559160598638) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 8117414157133615939732) (lf 9371702677753190219800) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9224227824150619963546) (lf 9372080988917983051816) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003676356819) (lf 1071945231530573838) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056895) (lf 11007016974) (lf 1056895) (lf 1056895))) (node (node (lf 828755251310133384) (lf 9371720694350722990108) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 47834058006599) (lf 9150422830154240180278) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810649) (lf 1157533966220705818) (lf 1810649) (lf 1810649)) (node (lf 3391803) (lf 8781451901190661357588) (lf 3391803) (lf 3391803)))) (node (node (node (lf 26939175837705) (lf 3506559) (lf 130852219371546) (lf 26939175837705)) (node (lf 16174686381) (lf 8043591150937750011934) (lf 16174686381) (lf 16174686381)) (node (lf 122609439662223) (lf 9372062994310682837068) (lf 122609439662223) (lf 122609439662223)) (node (lf 9445818464107209818288) (lf 17248600134) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 13745439023113) (lf 8043681215233716191248) (lf 115459861659686) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 7822239234749645635624) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631495) (lf 1157536164036034568) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204713140459) (lf 84671522357256) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 105014031999119) (lf 8043618169236979400728) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685058221) (lf 7896026214343152943150) (lf 12685058221) (lf 12685058221)) (node (lf 6241869853) (lf 891801246838079508) (lf 6241869853) (lf 6241869853)) (node (lf 3383707) (lf 130851414065166) (lf 3383707) (lf 3383707))) (node (node (lf 128655344107691) (lf 9297978754052024352796) (lf 128655344107691) (lf 128655344107691)) (node (lf 4899528713) (lf 8855401025763917086774) (lf 4899528713) (lf 4899528713)) (node (lf 16040911015) (lf 1343649) (lf 16040911015) (lf 16040911015)) (node (lf 3244363) (lf 6272586621870053474326) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 40134926082057) (lf 3318163) (lf 8781397859094644441110) (lf 40134926082057)) (node (lf 6936768500368374268044) (lf 9371864809538799108124) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119860593524939) (lf 8855364999165921312826) (lf 119860593524939) (lf 119860593524939)) (node (lf 16040943819) (lf 909818394999078950) (lf 16040943819) (lf 16040943819))) (node (node (lf 679957) (lf 7822122127965194256400) (lf 129753781927978) (lf 679957)) (node (lf 101716973740181) (lf 7600959365160463040542) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027432137) (lf 9371909876321398472788) (lf 14027432137) (lf 14027432137)) (node (lf 1135043461982863540) (lf 1157555959406379078) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 50031738724379) (lf 9372062961325334003728) (lf 130853829984306) (lf 50031738724379)) (node (lf 1531963) (lf 9150485872852442087464) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 945844441829752844) (lf 14564384981) (lf 14564384981)) (node (lf 1711438235534573628) (lf 91268860657676) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 98967590600869) (lf 9371909843336049639448) (lf 98967590600869) (lf 98967590600869)) (node (lf 12819292335) (lf 8043708253324154880046) (lf 12819292335) (lf 12819292335)) (node (lf 8523604059) (lf 1157522970835828758) (lf 8523604059) (lf 8523604059)) (node (lf 3391773) (lf 6567734525950431543316) (lf 3391773) (lf 3391773)))) (node (node (node (lf 42334217805837) (lf 3506545) (lf 8781596017478249103382) (lf 42334217805837)) (node (lf 105015105904807) (lf 9371927859933582409756) (lf 105015105904807) (lf 105015105904807)) (node (lf 1062963875027697804) (lf 9372026955618059157562) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1957999) (lf 891806195512819754) (lf 1957999) (lf 1957999))) (node (node (lf 99516339658901) (lf 7600815242275805528080) (lf 1999012) (lf 99516339658901)) (node (lf 1499191) (lf 8043735266125826129950) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 9298276025712291807322) (lf 1744981) (lf 1744981)) (node (lf 136905775440055) (lf 1157555960211685458) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 51129237069845) (lf 7600770210677578252312) (lf 16376217674) (lf 51129237069845)) (node (lf 105015911276699) (lf 9150548923247225389096) (lf 105015911276699) (lf 105015911276699)) (node (lf 50033349713947) (lf 1157518572252381198) (lf 50033349713947) (lf 50033349713947)) (node (lf 115457138711704186097745982) (lf 6567716508253387145230) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1384489) (lf 7379454319987958022172) (lf 1384489) (lf 1384489)) (node (lf 1548473) (lf 9150666020136072118318) (lf 1548473) (lf 1548473)) (node (lf 14966972575) (lf 1157562553255018518) (lf 14966972575) (lf 14966972575)) (node (lf 3244331) (lf 1107975678219698196) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1216014783430656015) (lf 3375485) (lf 93468823470106) (lf 1216014783430656015)) (node (lf 3288719401) (lf 9371720695450234617886) (lf 3288719401) (lf 3288719401)) (node (lf 131405666967755) (lf 9298122893429356281928) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773255855) (lf 891810593559330866) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 5838725143) (lf 8855220860888101011472) (lf 1108000968060878930) (lf 5838725143)) (node (lf 105015642841255) (lf 6862972514117985091624) (lf 105015642841255) (lf 105015642841255)) (node (lf 1761367) (lf 725164211529007112) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 5534653800828964536328) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 17044242358287) (lf 7822203197156533583896) (lf 17044242358287) (lf 17044242358287)) (node (lf 4094124077) (lf 9371783753541599313964) (lf 4094124077) (lf 4094124077)) (node (lf 138003676356763) (lf 1157560353694859278) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105599) (lf 91268994875406) (lf 2105599) (lf 2105599))) (node (node (lf 32438747504683) (lf 7822203199355556839452) (lf 32438747504683) (lf 32438747504683)) (node (lf 118211393167559) (lf 9298059833138968330294) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777873) (lf 129753177866266) (lf 1777873) (lf 1777873)) (node (lf 3440961) (lf 15838904340) (lf 3440961) (lf 3440961)))) (node (node (node (lf 82209907429036952849072136) (lf 6420151563962208682000) (lf 9076743924857162055706) (lf 82209907429036952849072136)) (node (lf 8855234388183685070992) (lf 7822239229252087496734) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8191291231262545068174) (lf 8855401038958056620110) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846332147) (lf 17248698450) (lf 16846332147) (lf 16846332147))) (node (node (lf 84628054252200188107194376) (lf 9371846788543219826704) (lf 137450094542886) (lf 84628054252200188107194376)) (node (lf 3825655833) (lf 9150404808059149271080) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164759) (lf 141303619846152) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067032763) (lf 1107975677414391816) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 8191210140627843104918) (lf 7896107267041817853976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16980091053) (lf 9371765740242601426990) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 1157540562887917588) (lf 8389369933) (lf 8389369933)) (node (lf 3326217) (lf 5682272796012252938260) (lf 3326217) (lf 3326217))) (node (node (lf 33538124898317) (lf 7600896313666168111132) (lf 33538124898317) (lf 33538124898317)) (node (lf 972891882211819656) (lf 9150566945342316298294) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1108016365720617126) (lf 141300801503306) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391821) (lf 8781343815899115896854) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 11342585993) (lf 3473761) (lf 97866601611286) (lf 11342585993)) (node (lf 1433647) (lf 7896161312436369653788) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 8043735281518988918842) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 141303083221030) (lf 15772246187) (lf 15772246187))) (node (node (lf 417819) (lf 6346391609265000529936) (lf 11946721330) (lf 417819)) (node (lf 134702859460787) (lf 9150485867354883948574) (lf 134702859460787) (lf 134702859460787)) (node (lf 14027399313) (lf 8855419057754612645974) (lf 14027399313) (lf 14027399313)) (node (lf 2023543) (lf 1126008769299300422) (lf 2023543) (lf 2023543))) (node (node (lf 6107389979) (lf 6715317487938654404632) (lf 7453376416366379712562) (lf 6107389979)) (node (lf 67624193450011) (lf 7822347321140702724136) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564368585) (lf 141303619878924) (lf 14564368585) (lf 14564368585)) (node (lf 139105067245805) (lf 15838838796) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 161631296618535) (lf 9372080980121890029592) (lf 161631296618535) (lf 161631296618535)) (node (lf 17114325167) (lf 9371873826633658515502) (lf 17114325167) (lf 17114325167)) (node (lf 6376054815) (lf 909815645481811990) (lf 6376054815) (lf 6376054815)) (node (lf 3359007) (lf 8781343814799604269076) (lf 3359007) (lf 3359007)))) (node (node (node (lf 112710479126669) (lf 3277175) (lf 11007115290) (lf 112710479126669)) (node (lf 131403384971407) (lf 9372080982320913285148) (lf 131403384971407) (lf 131403384971407)) (node (lf 1695823) (lf 9371864833728054919240) (lf 1695823) (lf 1695823)) (node (lf 69826438094895) (lf 945849391041364010) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12147990677) (lf 6420241635954756255760) (lf 945864784405479494) (lf 12147990677)) (node (lf 65424633258023) (lf 8855401012569777553438) (lf 65424633258023) (lf 65424633258023)) (node (lf 1531274456747122708) (lf 9372081028500401651824) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 140204310192311) (lf 141303218012270) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 85837127663781805736280084) (lf 8855148807692109463576) (lf 130855977467986) (lf 85837127663781805736280084)) (node (lf 138001528610971) (lf 9150566937645734903848) (lf 138001528610971) (lf 138001528610971)) (node (lf 104576584825608357357895706) (lf 17248141326) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204578889919) (lf 7748308128972945932302) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 97318121824421) (lf 8043537106642709839900) (lf 97318121824421) (lf 97318121824421)) (node (lf 1515697) (lf 9372080992216517935150) (lf 1515697) (lf 1515697)) (node (lf 761945) (lf 1157516374034399258) (lf 761945) (lf 761945)) (node (lf 3457327) (lf 7748380189865518874644) (lf 3457327) (lf 3457327)))) (node (node (node (lf 95668115996815) (lf 3473789) (lf 1062947378929483802) (lf 95668115996815)) (node (lf 7583703081) (lf 7600842271570151194654) (lf 7583703081) (lf 7583703081)) (node (lf 131405666967695) (lf 9371927884122838220872) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372026984762365821102) (lf 1157540564901183538) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 118209782161559) (lf 9150404794865009737744) (lf 137455329378426) (lf 118209782161559)) (node (lf 135801968418967) (lf 7895990182247599030312) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426780905495) (lf 1157516372826439688) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056315) (lf 738671711876186120) (lf 2056315) (lf 2056315))) (node (node (lf 52228882915343) (lf 7379508360984463310872) (lf 52228882915343) (lf 52228882915343)) (node (lf 8389107765) (lf 9298122878036193493036) (lf 8389107765) (lf 8389107765)) (node (lf 138003407790235) (lf 90170759217172) (lf 138003407790235) (lf 138003407790235)) (node (lf 3219847) (lf 8781397854696597929998) (lf 3219847) (lf 3219847))) (node (node (lf 163831125213227) (lf 9371729701549977747484) (lf 163831125213227) (lf 163831125213227)) (node (lf 1035945575865450695) (lf 8855364996966898057270) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1712289) (lf 141303619993626) (lf 1712289) (lf 1712289)) (node (lf 3547567) (lf 137448886583316) (lf 3547567) (lf 3547567)))) (node (node (node (lf 114908697059469) (lf 7600743184681767469072) (lf 11141414950) (lf 114908697059469)) (node (lf 102816619602099) (lf 9297978755151535980574) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092016033906830) (lf 8855419053356566134862) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 1999009) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094462601) (lf 7896134284241535614992) (lf 108863060230186) (lf 101715094462601)) (node (lf 3825541145) (lf 7600896320263237877800) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061571222) (lf 725160913262510092) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204578660539) (lf 7748434226463977652232) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 270367) (lf 9371846792941266337816) (lf 270367) (lf 270367)) (node (lf 4228341791) (lf 8855274920576303972398) (lf 4228341791) (lf 4228341791)) (node (lf 14832853197) (lf 141303619944468) (lf 14832853197) (lf 14832853197)) (node (lf 3375377) (lf 6567716511551922028564) (lf 3375377) (lf 3375377))) (node (node (lf 97318390292621) (lf 9150422815860589019164) (lf 97318390292621) (lf 97318390292621)) (node (lf 118761216090248) (lf 9372026953419035902006) (lf 118761216090248) (lf 118761216090248)) (node (lf 991305) (lf 141303217422446) (lf 991305) (lf 991305)) (node (lf 3277139) (lf 801730903692165142) (lf 3277139) (lf 3277139)))))))
set_option maxRecDepth 524288 in
private def p37907 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x172c3ab9238a4a70ed42e58178a4a3170c39a90cf1031493e13281a503a1493602980511261492e33b85e8a3d708848f552498cfa0baa923c585086919ce3ae86729ac335846af83caa48b103423b5243926e013c4aa52418faa0eaa91fc0d912c548f625784b10d06159a52ed23d00a6014452e523d952e013c5c35231a4620eaa91dc6750d8948e623b847d0c2e196a363c6c70bca1b2a412c76d104948de0d282e6a46b1d9c421427b86fa09ea919c1890b1a01240a8480590b62012410c76b1042170a918c7d3219f219c43247c3881a158a179d0d90a6e433a13dc35505e609ec148c3ab05221f0c42d87d4a45f149436d522d9be237bc1e5522b864a43ea914c60f0c65489e19c82d7244b1a141464d098c1e18c2683cd091a0e0f2a703c26b06de063c10b4e059c0a381c1e552238316482c2ec83caa443063c0e9521f908a1f1290ec67d0bd1486e30e85e8a433183c90bc5f50bd148561b7826b0795040e0c58102a427147c24b83fea423183c2f4520f9ac635941e5520d9c6238bc1e54d699c12382c1e54d679ace35a41e55191880e46440ef520b831604220b9c187072605ca3bcc779109a1fb2429c81710a548268b087eca40f17b42f452058c3e17a2901c6190bd148061b291f0a3ff18648fc51fd80b21eb43bdc83d0ef547ee30f841ca3f317ac2f4475f8fc61d7c3f68406a3ef18741a181f0a3eb18542f451f38e9e1ce28f8c7510af60eac0a187d510b61e5a427c83d109d47be34085e8901b219c40651ed8f6a07728f5d17f23b947a63ae87590eae324431d8c88a3cf088c1138d36a3cb17742e98001087946fe2ee83c9078e010404551a18eba1d6c5838afd0c0a2c123b0c67f234106760ce8615237e1a143b085e8a387470c1e84d77902e1fa23b0d1bf0d0a1d846bb51dd844207826bbcdbb232a377a3b0c19d0bd63a140ce86150eb21d5c8df86850e0e0c5c3ae87610cbe087c6bb81e10f6a1d7c3d5819f0c0647740ce8615237e1a143ac87570e0e0c5c3ae87610cbe087c6bb81e10f6a1d7c3f187ab0346067c8f1875b07a61a9c2fe8cbca3c71a9430583d29aef46fc0ce86150eb21d5c342870706861c146bb85d30b96158c0498d69233239223b0c19d0c2a46fc34287590eae1c1c1a18e351aee067421f8615237e1a143ac87570e0a14b4383831723c61ee43b087f3081639ca8f1c75d0eb2077c8f0c1f323bf18bc73c4d77814235da8cbc75d0eb6465a3b1c7630f7535de0ce86150eb21d5c8df86850e0a15646bb51dd833a46fc34285ed1d3246546fa51db800a085a8ecc40b23af46440f051d5a3160f428e9c7630f6547463d983d5239f1d8c3f551b5a2ae46d46e351cd909a1de28e5c4f501d547260de91c799f247160028e02a3871fa440b87b0a37f46fc72a51c1813e373a8dfc09f1b9546f63f1875f0fda102a5fdc75d0eb618243058bfaa36b028472f51978c12182c65347ef907a1fba0cec7590eae06748cb87050cee1a0c3428eb9014602846e35197a32e46d40ce85e90cee1a1473351b78d0a17a26bbceb91baa1d6c3ac8697054a024c6bb51978eb217948db85d3232e1d6c2ec8e830d2a1a5c15284cca37702846ee51b989b23a628d8c75d0eb246c28dbce55236b465c8ab4bdf8c7e18ec5ef51b3806a346a3ffc82d0ffd46c6103862ea35f1d743ad875718062fec31c8be0a35b18e45ee51578146455a8d5c227034546a676684471d3946863ad875707860ed436186c509ee0b9a8cbc19d0eb21d5c34187070ab2465c1a1875d2342398431782071bd946860ce86830ab21d643ab87072342465a6bfc0b11afd469e2ec85d3001613523e0d1610f81469615e8db2a3471d6c3ac83c3077a1a5c8cc82aea3431d743ac91a10c5a027c6ec51a18bba174c219875d0eb218bc103809f1b75467e317820b086946663ad875909921a528cbc3170a5a1d743ac91971c8e46643168ebea3333aa43ae8759083e10243f987610f72077c0f9862f1d7d465e1de83b506921d743ac91970c5a0c5c1de83b506924664296841f22b61ee43b087f308123aac8ca8df6a33b1a9c5de5199877a0ed48cc8348a3371a9464751999c9246546f551979bfa3b048cac75b0eb20a8c34b5193a2fa102a8c8c7b922fb205c3f9517b8eba1d6c3ab8b4d168a18ec572419d8eb21d5c2f3860f0c3618748bd87091d4a174c2e585630a5a06641da83c70492179c2f18dd91c863afc111919108161fb43f9875f0ec21eac41387b90c8645f41908e61051a0adc2fe819ca32306643ae875707860ed421f84471d2646241f38ec309ea36a417782c516e218e45bb518f888e463620583d5231745dc3f651898eb61d5c27986c2a30f01ec0315185856e068a8c1c4f507cd45ee30e860f22f63b028c0c22322b645fe3da875f0f56067a5d8c75d0eae2ec45da8639081545ee2f383bd076a0d243ad8dd90eb21a5c152917aa2fb390c8ad8ebea2f7024c6bc5179a2c607828bbc84d0fc51ede41e87b6a2eb377475485371d6d45ce8b281e0a2e3321431d8c7ea2df1b0c16f84fca2db179c8b5c4f5096945a61119167a2b645960d191638f6a458642687aaa2bf111c1ea515d8eba1d5c11d865aa2b7088c0f05159888e102a8abc09f1ba945563ad87590eae1b1c13f8696a2a73adc1118e1ca2a3028c04d8e1d05ca36928a7c3d707e9) (ReplayFast.packedGroup 6 0x3241e48177159e176406880cf19562bec25484ff0d821aea265c7590eae1d7465f83650af61d6c65e874d0a221c6442e80738ece201c25f406f8eae1d741da85cb25a203241e48177159e044461b815b02b206043ac875b197a1d342ec83c325e2132c64d851100e6041c037899b001e033c05792d71afe2bec34f869d04fe0baa039c7570eb61d7465e851125a203243ac8cbf06ca15ec0c092e30e9a17741e483c707860ef41da80a70006023c91192f7122a266c3b283010f1a1f5440d80f7075601cc2e144cb8eae1d741da85cb01920f240bb8acf0eb61d642ec85d3099e02ec062899b01a232ac254856509fe132c33e8696899f1d5c3ae83b50b9603241e48177159e1d6c3ac85d90ba60f0c1de81071336034465584a90aca13fc267867d06860abc34b52f1a5a203243ae87570bb2174c1e483c300160014083899b01a232ac0378c9b19a712a4266406f8eae1d6c3ae8cbd07920f0c96880c90bb2041c4cd83010bba0f1c971808f122a1d6465f836503021d3497b92f10eca340466987d500de0eaa97ec3bd078e085c3ae875925f718d46fe52f9877a0ed430f861b069d1aee35d85e8a5eb00dc68d42fd85fa0a4a946c5d90ba64a32968c75d0eae4b443b292f4a5ef1d5c3ae92f590b21d64979ccbf06ca15ec3a6871ca5e31d743ab85d907920f0c05380af0216266a968c7570eba0604971875b197a17742ec83c9078e1e34968899b0a2a0c0407a800f011e2454976c01307fe3192968c7570eba4b445e380b90eae1d743ad8cbd0bb20f241e192eca5d7008c08552d18eae1d6c3ae8cbd0f1a4bac4cd85d907920f0c96892eda5da042a977c6a515f54bb6012802316354b461e383c3077a0ed4968800324454b463ab875b0eba32f41e383c301f2497c96852eb85fa060428a80ad01e549e60899278a5d31d6c3ab85f305ba1a0436252bd83064af2973c4f305d548ee3ad875724751e3e422878ea5c700249714d7f8eae1d742ec85d307860ef46bf52e3878e0f0c00081d325c54b963ad87590d2d1f5e3eb83aaa5c7212c6374d7f89aa0ad464d8d7f178d4b860c180f700f24b7e3c788450f014b762ee85d9078e0f0c0e883fd18dd20263b588088f9b1db43e652db844a388a3e3c8670f8d4b662ec83c90786001c000810aa5af0c0436780f7108e1e4641187909cef3a1426c8e76a5ab385471c82231d2d4b4e71a8e7b04463842968d2a916354b3e5c88b9f079e2eba966c75d0eb61d5c65e8c69191e32b45de83cf0c7a3a5a965c0df24154b261b28142a58f1d6c3ab85dd0bb20fdc67392c718d1339e67383ef1cdd4b1e1e383c3255217642ee83f716354aae3ae875b0eb21a542f3862e96371d743ab8b1b0c0a4aaa58dc75d0eae2c6c63252c5878e0f0c91052c38eba1d6431752c18bc618ba95fc79f10311e0e3c7884510391da63b48782902b1db440a479f90ce1e7a95ec0f7253e050a41dc84d10754ade3ad8757256d4aee6d48e6107860ed41758ec305822bea95cc75b0eae17c436252b789f21b0a95ac0f901d14ace7498eb309b23b0a958c75b0eb219ec1528696a54b398476183c3076a4a92957c08f12294a869508e78a55b02e43ad875901761a72955c60b16914aa600581d2a5431d743ac83c7077a18d49509257055a001c10b4b1b8c0e2c6a94ec99d0d4a265a8d2c3c70786072a637c75d0eb61d5c65e8b490c163192636ce69234a38a261fc24f03e11e1e3b68786963b00040e948fb91f61d5c3ad8c6f0eba31b41e383c30c0a181c61f8b1d22bb009c0e948fb801223ea5adc75b0eb217642e986970d3a19e426648fb8eb61d5c637875d18da181c58e819111f5285e30c915c91f71d5c3ad8c6f0eba31b43028c3f0c0e2c7495388fb253a174c1e483bd16b6346c0188a170016054a953c5dd07920f1c015808ea54b387c17492a3857e2bea94dc7590eba4a6c31a52a18eba1d6c3ac86970bce18b294fc79710b61e32419c76910654a763ac875d0c6a4a743ad875718de1d746368605109630fa94ec75b0eae31bc3ae8c6d253606443038b1ca5370f1c1de9299a4ae085a94bc3c7077a0654000821ca52b1d743ac85e30bea18bc76182c51c3d4a4e109862ea5230234000808aa51f0f1c1e18c0383962f6600281d095f71d743ad875717fe300c57d860517b14a3605384d495f717742ec83ff0eae1d745ff875b1806181c0138afaa51702e408552898a763a8a943c35f0e394a1642d8858a50702f408547938eda1e4a940c75b0eb20f1c1e185e90d2e17d493fc18f039549f63ae87590bba174c1e383bd042e10d431a527b822e49e63728de2a4ef3b4c72483231ccd19863ae87590bba174c31786350c2210d232fc6610bc6197a93ac341050d49ce005821ca4e30ef41da819d0699496e341925aa4df1a141a2828ca4db390c75f82231c3d49ae75084471d9d465633d9194a4d339ec73c875d0eb2183431652678eba1d643ab86150cb217943835265868a049a931c5ed07cd49860b38128a4bf17742ec83fe909717742ec800107fd1ea60cf80190f521dc64258770a4bb174c1e483bd096604a401c80c102a5496e3ac87570e0a15740ce51cf8f66473c1e952598eb61d6434b82ad232a35f404a8e64a4af1d743ac86130c5927361359220938b27141ad8357139927164e283631401495624b83f6a473)) (q (ReplayFast.packedGroup 6 0x226c01b88c4899f00cc01a89ce84f701bc3ab874d11ee284c4bf8c0f1786061413080ad04f5032e2ee85d3086a4a82037c75d0eae174c1e483bd25c601bc51d815300064b8c26780cb1a3d133e97187570eba01bc51d83bd0ba60f240a982fd8eb61d6405f80c10d39032e06587570eba17741e383c925c6023c48a85d3077a01bc51d81510bb233dc0358d5305fa266c0098c65086a10f41fb861108ca1074090806085fb4b8c3ab875d00de28ec141c3bd0ba60f240c7c0b502a5032e3ab875d0bba0f1c1e492e3011e245406583bd0ba601bc51d8153031e002c94c418f8ba64b8c1de83c90eae1d740378a3b02a60f1c93940cb91f64b8c3ae87590eae2d8c31a91b280df4b8c3ab875d0bba0f241e383c3077a0ed496880c90196023c9118915133601bc47d8033199603bc68092a11a3d050692b821c80df1774971806f0263174c21a40cb80de4b8c2ee85d3019610d447d40cb83021d643ab875d197e15ec1b2800f0196326c098876b02824b8c1e383bd006e2d8c0c780050439063e97187570eba06043ac8cbf0af60d9400780cb193604c43b58141006e2d8c20f828313361d6c65e851506020bf40568bc7099e4b44064874d07860ed494d862d0e3a46540c785e310b21d9442086cf0d3e0bac57d81b305820b1470644cf8eb21d5c3ae8cbf0af60d9400780cb193604c4141899b0eb632f428a8301251a0bf60c08540850704c496880c90eb21d5c3ae8cbf06ca15ec0c0875b197a17641e483c3020e02f40538bc7027e1e643b387c505f904c603792d101921d743ab85d90ba6172c1e483c3076a04340bb8acf0222044c61b8cb50ace158c3818701099e266c08391991d05032e03792d101921d643ab875d197e0d942bd875b197a1d342ec85d30b960f241e183b50a2204c40868177159e044c65a85670ac61b7c252871910ba1d9c40384bd014e02bc06541318eae1d6c3ae8cbd0a221d6465f92d101920d942bd81810bb20f241e185951336041c053813f00e61e62037d2d101921d643ab875d197e0d942bd875b197a17641e483c300de0434141800f0262326c2ca899b258e041a2cac51103020c04057854181ee4a7c09f413180de1d743ab8131196a156c0868759197e0d942bd81810e9a17642e98d7f09990a0e3ae875700de0a0c64d83c7078604c465a855b0bb2174c92f8c6f03a614fe00584cc85071d5c3ad875d197a0f1c1da83bd07864b44064922313360c0428a85dd07924b8c04789150302176405792f70eca1e3497680f682634b4406487570eba17642e583c9076a0a0c2dd85bd0b2a16642c98c8b159e32ac0bd804d00b6017423289151776140c12c869f02624ba496e92d1019206043ab875b0eba32f43a685d907920f0c007800300ee041c3c0899b0ece0c0442186ce82631d743ab82830b2632ac96880c90bb2172c2ca8c8b076a0f242cc8acf02f6119427e84a50eb232fc2bd806f021a10042de804d00b6245402e8bbb04b214fc3b788130a821b7c281867f0a5a12cc098812d0ba60ef41a5861f03da4bc410391a3255e135229fd2d101921d643ab875d197e0d942bd8181078e0f0c1de83b50efe1e5403b813f001e03bc911899a850714b40378131025a14b4037810d25a2032409892e30eba1d5c3ac85d90ba6172c1e483c707860ef41da853f24920d04094817b258e041c3cb899b015a02bc5e38c9b04fe0a0c57d80d319564be497884d5232a4bfe10b862ea5f31d6c3ab85dd0bb2174c2e585e30c221b14281846525e710f420b52c780de04343ac87570eba32fc1b2857b0302029c09f876b8f3a1dac43092c6a5e34b8c2ee85d325af10f420d52c78eb21d5c3ae92f2a49301bc08692d1019204c42e583c9077a0ed41a5861f23f6106c9248797025205ec23292af80064b1a17cc2f907060eaa3cbd2d101924b8c3ae87570bb20f241e181071a021e5c4cd5249a5a20324971875d0eae17742ec85d307920f0c1de80a7020e266c0568bc7055e46c421e520b87860ed417385f305d514fe296806f021a100496880c90eb21d5c3ae8cbf06ca15ec0c085d90b960f241e183b50dbe0d1430d853f0e0a204c33e86830ede0bac27f879515f632ac09f80d3014e032e083899a80df100496880c925c61d743ac87570b960f241e183b502ee2b3c0378cb50226166468280cb1336033c57d8797015a2f1c9058de30c361c2c382827f2491482e3ac87570eba32fc1de83b50dbe1b9461b827f06991e5e3ab875b0eba32f418085150eb232fc1b2857b03024b8c3a685dd07920f1c09f87970eca1e3440d80f70b86003c03892ae81971d5c3ae83b50b964b4406483c902ee2b3c2cc81130eb232fc1b2857b030217641e183bd020e029c09f8ddf0f2a1dbc409853f0dbe1b9461b92b1069901be96880c90eb21d5c3ae8cbf06ca15ec0c0874d0bb20f241e1806f0196266c0838d7f814e1aee09f84cb8f3a1dac430871c81974b443ab875d076a172c06483c902ee032c567406f8eae1d741da85cb25a203241e48177159e0ef40888c370d76326c6bf899b015e132c36f806f069d35fe96880c9079217641e1920b0006041a35dc7570eba0ed42e592d101920f240bb8acf022230dc97c85d90786133c4cd81070eae1d741da85cb25a203241e48177159e044461b92f9099e02ec4cd44cf8eae1d741da85cb25a2) (q (ReplayFast.packedGroup 6 0x178c2ee85cb197a17b423b4cd5970e312431d8c42999717d41244cc194ba23a265ec75d0eae0f1c1da865f0cb217bc1234cb5830202bc17f80f6995703041ba8b64991716ac3a54c6f96e646745d54c6b825e12d42d9817a87f70b64146839301c50fe61fc85d707f531961bc872c987b123c9224c37892e15fc2f040dd831603740bd4bc784b6199a5e1c6930b0e1caa5b2c18902a52d8e05f815296c30f2c14a821696b71a0425a4b5786ca1c6a40ac60d0cc51e9e2e192bf02c914f60b1853d102a1e9a0a1c18106c200c40a14b0b8cf2132425947838b861e0c0794a578cfa1c1a288c5dd0ba60f1c1de821b0872144251dd1cf034128de11c81f0940717c45014a138c2646c2501c67f2311273e2ad84fa933b000c26a478590461e124bfc261091a01d24b8d195042d23de3ab87590eb6330403785dd0bb225c41ff88f692e31d5c3ac875b198201bc302860718d6009c5a749178cf2468a48ac00705f1132e2bd84cb2591239627a80e485f30be43ae87590a6218d473c45318bba174c21a843d0c224b0a17cc3c7077a0be417ec217001614c217cc0cb021a17742ec82f9014e0bf400192ad07fe01bc3ad875711ca2674302897e91cb01bc3ad87590eae1d340c188e50d76330447bc60518d52396037875b0eae28f43028a128d7715ec1b286ba8f3b208c3ce47f99cd21f560518eba8f8b19d42f447818bba17643bfc3ff07c11dae3ad87570d4a034c5a6891700223352311c75b0eae4a72298c19516b50be606582f9040e39e217cc3bd0ba60f240a983c7078616f410e86230a6217d42f4867b05f114c61e383c3076a114433d83410bd2049c14681f10be217b417784cf82ce093a228c3c3077a0be61578b5a81971d6c3ac85d307920f1c1e183bd076a054406587c5099e0d3c1a691950cf611442fa86972562072c13f8afb0a62078c3b5806f0eb61d643ab874d169a270c5a78ae9030215ec1b2825b05f21c7494287d48ed701bc3ad87570c0e28f45de8d130266066c6b245318efe174c1de83c902a201bc3ad87570f021daa228c75d0eb2114429892fa899f032c2ee85d3033a19dc26787f910b217a430d860f087121663ae87590bc617d43178e1e8ff3032c33b819d0ff2183c2f4806f0196067433b87f90c1e1d6c3ac86950d2e1f142e983bd079205443ab83c707860ed42fa92811a1a031490781330ed51fe61e383bd043611442fa8e1e899f19dc1de83b52542133c2de91950692114492b85f10bea4a92267c06f11f6174c1de83c902a21d743ad87590eae18d43c08d1b147a133c44d86070c0a270c9538a128f8b1f140ce86771b7e17d42f4860f1bb11f161da83bd01960d343b7d1951b7514c62ee85d308a21dfc902843888a307942f440cb8ba60ef41e481510eb21d5c06587c508a21fe42f381ef10b21dbc3b28de31b76081c2988a3f146e1b9450147658eca28dc501811d13691dbe2ee85d307921dba298c0cb0f8a11443fc85e710b21d5c2ee85d3079210e42989253118b37643b2c765152a044c61848598ba60ef41e481510eba1d64950862d0f02210e3ac8757147e28dc50186e51d8d1fe606587c508a2174c1de83c902a21d5c2ee87f90c26187c21c92a11bb21e047638ea50a7628da3fcc0cb0f8a11441e383b503de07c42f485f10bea17b412785310ff2465410392a48ff3174c2ee84350b791f163ac87570cee187438344518196174c2e585670c3e159433c81ef03e211441de83c902a201bc3ad87570bba0f1c1e191990bd210f42fa820703961dac6898dbb078e0f0c1de83b502663582228c3c7076a106423284630bd217d412740cb8ba60ef41e481510eb61d642ee85cb078e032c3e285670aca19e42288697000a0654208808f0a211f1606585d3077a0f240a8875b0eb21d5c2ee85cb078e19dc38385e30c36183c34a85630872086c254851107ca1c66010808e882317742e98411258610f2228c3bd078e085c97e8dfd08224b0a065c5d3077a0f240a887570bb2172c1e383b508a2032c8ca82171b761c646188a0302262a546fe817725561e643c6d2b109991c661de91950ba60f240a887570bba1c6451b876525fa1dbe929853108691c661de83c70eb21d5c1e183b5022e28fc3728e0488a31d643ab86770e11032e2e983bd079205443ab85dd078e1f143cb8c310196022c92988e5152a044c6828d2b006201ac3c691db19b1032e3ab87971862174c1de83c902a21f142ec85cb07860ed42288de30a62032c6e885351baa1e6408381771b0e25c454a80cf01a22bec9738c288a6317742e9884288a301343ab8759187a0d942bd8c31079a01bc3a685cb07920ed40898a9502ee1e6442c8ebd0e3214dc29888571d621dbc23287f9183a121422848598bba174c29d85391d46210e2328417083a204e308843c8f3319e48b547978f2e1e6419283271c611f163ac8757147e28dc50186e50f2e1e6672883211cd51db63b687a68f2f370c6f183231b8d1e363ac875716ca295c5b0927916ad14463ae875911f618d428847819bb2346c0998d788eff1d743ac86130c5d1dae51e860713851d9e037875b0eae30ec3038b0a8ecb045c0888aca8d3b01bc3ab863d1bb23b1c752853b190916f61e383bd253608722cac75713be1d643ab8bbf176a49ec5c24541822e378a288c757078e0ef468d821b099e) (ReplayFast.packedGroup 6 0x1d7414681a924b218ec3718c16a4b31d6c3ab8b1b191d49267348323248b370c76151e18b961764281875d0eae3b3c76a8ea124d636dc26f91d198fa18ec63b4ad580b6216456a8df698df31bc8e886a30d422dba8e8c7570eb631bc57d86a5175d473e26f8c7c9763059c0334ad590b20f1c1da824915aa17945d8928f0a821ccc76492591bfd3606303928f15d12ec642c83c7076a092456a91d10bee17941e18ecd248a473c689831703c21ee440b87f3176214d475d84b5096613d41778db3051203140488d80a39f178c3ae8759239e1fcc40b87b923c20772922c75d0eae0f0c1de83b506960ba47348323170a2dfc5b486391b8635fa911c62d0c5e011c21a51e38fda1914413c84d104d474642c92d2a39f14b45b8843f0815376676682231c512dce8e881a295ab3b3c7168223078e0f0c1de83b51bb24a3c56a4b7180ce04945b14ad59daa38b43ae875b07860ed473582e9057e2dcc5b8860715a937de3ad87570bba17641e383b51ab2347c6a88d57049a1ccc0378df723ce16546998c8f0bea467630283f5189137de03785e50bc61d743ad87590eae2ef45cf84471a86354c3038d4d15d24a04317485990b239ca665c605166d21666658655043e17b466c85eb0bde178c3ae875b0eb221648ce8df703c21ee440b87f3239e4a3c8cc8dfd0c5a107c20485410dc2180c58c860118cd473e2f1875d0eb20f0c1de83b506960ba45e88d7f0c5a107c20485351d0a468c70e91b3857e397a8d1c5e50bb2172c25a812f02ce140a651cca30dc632928ceccd91996087c32a88590bd617bc31b852d1bee07843dc88170fe6301a6fbc31706462d8c72a4d0583461eac42687b503ba07cc6824dd99c0a46547694b638bca0f242e983c3077a0ed4145828d05de059c5b180609997332c7394d0d9d5646546fb4cef9bee06f40028cee96c7049c01c8b6299971d743ab865f087e33642f585ef077a0ed47448d0d1996370c6ec8dfd069532ee65d8b470c16318a8ccc5dd0bb20fd26fecec1232a37f26eccdc307860ed468982e91afe2f426e1c5e30eba1d64316862f083e07cc8c84d7f9c3e3b0c15f8e6097a31d6457d8bcb0dc22f42665cd1b199535e626c8e5e9a371b9c37288f69a2717941e183b5051a04bc0b382ee9a1b14b4665c40b0fda21343f185ef251e17b42f1875d0eb239e4316862f083e07cc8c883230a821b8c30183d11cb2320e6fa91951d31180e3ad87590bfe180c5a545418eb61d5c03785fd0bf22d3202dc5d30b960f1c1de83b5069e159c02d85111ca238f46e1853b0a82391c64185f50be209246658e4c9907391c71e87590eae17742e58e3908ea111c60dcb55190a30563718c828a83178c3ae875b0eb20f1c1e183bd076a17bc2f585ed1ad2393471c8e430c5a107c20487ed109a1f8c3d581a3033e478c2fe8cb08a23174c2e58567077a0ed41a78759182a14447588dd1064e150468d8a668a833aa41e383b50492069c2f98d130ecd144660a83bd076a0d3c2f1875d0eb20f1c60d85110c5a18bc20f923303e607743dc88170fe6101c204854111f214ec12484470bea373a288cc1b182a174c2e58567077a0ed41a783c70a2217d42f8824914ce46643998ec28a23306c60a85d30b96159c1de83b5069e177423a851116aa3afc2238e9299971ccc5334c1b982a0ef41da834f0bc61d743ac83c71d8e18b4317841f246607cc0ee87b9102e1fcc2038541199649aa60ac5ef0bd630547588dd11c323abc19381e10f6a21343d581a31bee0afc75591951cb530562f1875d0eb2216460a862d0c5e107c0f981dd0f72205c3f984090a76372a60ac8590c6e14440f087b9102e1fcc6ec853b180f102420f926890b317ac2f785e30eba1d641e383c3077a0ed47168ed51d8e18bc0f981dd0f6a21343d581a3057e3b4c70291951cd5016e02d8e34908716543ab91e90dc6321202dc21f077a0ed41a785e30eba1d641e3805b10b2210c316862f083e48cc0f985410fe6205c3dc81df0f2e35848ca88c5808e085a42cc5d30b96159c7588dd11d520c9c11185951c3246245aa484380b6174c2e58567077a0ed41a785dd108623142888ebf044616545aa885908e92d563ac8757182a30743708c1a918b3434421c3bd078e10e410d405b8bc61d743ac805b108618b4023862e908717b41de83b5069e174c2e585670bba17641fa8d791d8e3a943ae875b1bb214ec6158c2d0c0a301a288c3271bb110e6004821880b7087c3ae87570cbe33642e985e30eb2177402d81d7886a18b202dc5d3077a0f240a885cb0ace0ed41a785dd078e086c21c805b0a22075c4218d7f1d49210e4fd92f5182114462e985cb0ace1d646bc8b5316aa35fc3708eb080b7174c1de83c902a2172c2b383b5069e1d5c288884300b62312533c75711ee2ed43728b8491af18e446b805114cd46663ac8ecf119a346a8c4c5dd0b9617bc2fa84749aff376429d8ec69af337641938ec69ac3377c1938ed29a3f17742e58cd908f5346e5be86e11705276e8ca8d2e8a8310042e985cb0ace102420388f90a82165631f863d00dd15063ae85950c722dfc4ed86e70a8123e66ee853b1d9d23366ee83271d9d229e46688f900aa229a689c7331d5d235668988ad00aa2352689c05100a62992686c5e30eba1d64682c62f1d8d34063ae875715662ab431d8a5e99b3)))) (q (q (ReplayFast.packedGroup 6 0x17941464b698bc61d743ac862d24d925c61da83c305d2178c3ae87590eae2e145c18b690dc22df4206862d1afd21663ae875b0eae2de45c28b8116fe2da435186391d99076e02d85e30bb2172c2f785eb0bda076c69b846b083a25c42ad885909f62d8c947812525ba33ba4b8c97115d739248ca8dea92e30ef41da834f0bd639341e383c30bde35a490682e90f2e0afc57541db8bde17b42f5805b0bc61d743ab85d90b9634fc235865f083a087c67189710ab62d8c27d8317024a076c70e92dd25c702746c752dd879217741e380e500c24b4696c9299803a023a0edc5d90b9613ec8cc928f0bc6106494c8e9d03b60adc16280eb1b394a662f1841903b60adc075875d0eb635841628da509b245e40cf919718a6181c62a4d619b662fee04e8eba83b7178c3ae8759079217741e383c3076a068c3d5884d0f6a076c0f9862f15ea0bbc07291e500c24b640474af58eba1d6c57a8bfb17a6181c5ea49718bda178c2358ce3233217bc947875d0eae197c10f84190bca1d6c1de83b5069e0a3415b89711c5a36fc19391a10c0217f4619497183461eac42687b503c2178c3ae8759078e0ef473c8d610c5e10b44b84ce38bc611ac20e85ef0bda17ac1e183bd076a0d2c1748ce30ab64a6496e8d8f1c5a38a470a8e0d05824b4296ec5ef0bd617b41da83c305d24afc57592dd1d420c8c72c52dda59a4b462f585ed0bb2172c27d85ef076a0f0c174875915f62bac19186e31cd2397c26c8bf2a59b39ac0518ebc99c717bc1da85eb07860ba41de834b0f2e2bac67192c79b7e027c7064aeb8bde1d743ad8bcd179e181c9478aea99c717b42f585ef251e46648d081bd238e0afc6f6800519c54afe63682bf058a365a94fcde3013e39aa57bc5fb162d2bd63ae875b15ea2bdc3028aeca53717b48cc528d8bde390e1e383c30326072a667c1bd1a5e0014667405b80b6390a93cc4470e664676037919d191d49668cc9259170d488e6c9875d078e0f0c1de83b5241a482c15e8afb17be2daa721c5e30eba1d642ee85d32446390a924ce4d078e0ed412483c3077a35a47238e3d0bba17642e58e3908ea111c5d88d930a060bbc16284df17b9216672683c7076a0f0c1de8d691ca20d2c90682e9057e4a6442c4d818bca0f242ec83c30512038c05c801d021533be71c8e4d078e0ed41e183bd1ad21d743ad85d90b96364c28182ef058a137c56acbef15e2181c5f840b582ce02d402f485995f638e472687590bb2172c6c9850309be2f243718bf280b7016c42c8ad51a8e3ac47548cef0bea17cc8c48eaf0e6636048e781a70a81473e7578e8d0eae17642e58bb11b42140c26f8bae9b033abc74687570bb2172c10f85951762368428191ce99df2164754875d0eb60f1c1da82491c32088c6c085f1251e46646778ad915c618145724d8190b23aa470c8223078e0ed41248eb10eb61d5c757873300de36045de4df78bba17642e583c3076a11d45d8850305de31ba56ac05b10b217742e583c7076a2b542f985f1049211d46fb928d253e4a3c8cc9249255e4a6c2238e1524f20c5c675c1e10f6a21343d5819f037a37d40028ceaa4f317c42f2875d0eb20a3436092790c722dfc3718bb8a53717c42f98e971c464a6c18b92b183c21ed442687ab19e6067a957c7590eae2e7c5ce92ad8dc61b848ec529f878e0ed442c85f3049217742e585f108ea2ec41de834b24164664924925f170e111c6ce809b1cb14a362f985f11bee0f1c1da82490eba1d6c96a8dfd251a4a3c8cc929f0b2a496692c92ab8c762c94643860b18854a7e2f2929b253e1b04953d1551d914a7e5d8929b0be217943ad87570bb2172c3638289253e13f2950cb25164e1814586529f976236b42f28067024a12cc06280911af92d363ad875716362d3294dc5f31c4617c48cc928f0bca1d6414686c124f233cc8d086e3165249ec1e78b1899e706f46ff800519e54a362f98dfd078e0ed41248bb10be21d741de834b24164a3c8cc925f044616547069259064618ec60b525f8eba1d6c7118dad1cca0c8c15e9245979a17e45e74dfd9d9e088c7164df7878e0ed412487590eae35646a88d331a86479c2238b9f173a1b8c64fcdc31a992b5602d88590bca178c3ae87591bee2b542fa918924be491464f81ab034e4a341468289062e4a6c6fe85410c5e1ccc0ca8dfea53b1ccc322529ba4d6370c763528d8eae17642e583bd076a0d2c94c8503251a49a43998767064639646cb8447239d4a36935928d1cd54a660b38061016b174c1de812701c600e405a8b64a51b3a842ec85cb0a0636dc939c4df05822f7264fd1890bea17642e583c3076a2ec4033850318de0bac0d491992492327c3999278a49349ac5c34c6f8eb61d5c6375245a4be17d42f28ed5235249248cc8b87035649141464b878eba1d6c5cd8b990c0a2e1a92fc5f50eb61d5c2ec85cb043e2ec4033850323c2497c9399199193e16543999281991e01bc3028c48993f17d42f2875d0eb63a5c6d684df2502049425a8eb70a6a314464f860519414a062fa85e50eba1d6c14681a924f249ec3718c23184a181c8d0527b8eb22ce48cb8c56a4f32c6c96652738eb61d5c1de83b50696482c93485950e662bec64786a518f949a674b8dad1cca137c19182c11791497e2fa821f176247848d48ecd2492466492f9245862e491292fd1e90bca) (ReplayFast.packedGroup 6 0x63c16d81a90a062e048cc8e89169a2eca682cebb09b636ca667cd7707a92ece75b809d1b59273e59a919718a5063e38c85f30bea1dbc05a81db00b6179414489cf2332063c0d38bb317022dfc7448c83169b333c58d87331d7636cc26d8e9c96371d6c3ab806f16362d343048c68999f2b5c3998d6099071d6c74b8ecd1d6e2bd426c8ad7184b1a8c59b919718a92fee3518ca697670f242ec85d30b960ef427d85030ab6059c071812901724b640a9418f8bca0a242f985f50eb61d642ec85d30b960f1c1e183bd031e06b4281819317022dee0e98003099a1a5415a49cf8e3217cc2fa876f03b6016c2f187570bba17642e583c7076a35646a8824d1aae11f46a18733083a156c6a584fb09b231bc2ca8c7c8e3302d43b781db00b61d6c3ab83c7076a092438c85f1139e35646a88d331aae088c3998b7180de17e45de49cf8be2178c2328b7108391c661e383b503b609243b780b500b61c644e7928f23322dec15b82df0d822e045fd8e891766320c56f875d0eae308c60e843f079e4b3c31c8b8c9847363c26d8e1c983b068c3d887b3102e1f443f4882f07a2190c302860922f52b7e3ae875b15bd2ece74b8bb31d6d2fee96a8dfd22a62ecc11192e29767466494785e51b5a136c56b927b0dc64a9c6ef4b7ba3324a3c1e383b504921d743ad87570bb2172c363818f09fa156c74492d315c22e145bd8bb6970b181c3048b8e95c31d643ab8ae915ce1b845704ae3976e2b8c5bdc60b1719273e2f185dd0b963544699847d044610742ad8d4b139e0b7c04e8d26939f1794146831722f2333c0cf4719878e0ed40ed82490ede016c2f283c90bba17642e583c30e320bbc4e7816700be2da427d92d101c92da62ad925c939f178c3ab85dd0bb2172c6ac8d511a66355c23e8d4304461ccc20e855b1a9613ec26c8bae8e330f1c1da81db04921dbc05a805b0bb2172c38c89cf031e140c5bd8b6918de36cc5fd8b818bca156c25a4b698b96176428185e50eae376496a859504461ccc6c78b6909be31f420684b5013a454a5bdc5cb0bb2140c3ac8e971c463b346d684df058a2bec5f986e117da156c04e8eb6939f178c2ee85d90b9635446998d5708fa088c63789cf08391c662ec85cb1ab237f476a8c6f0a06063e0b38d8100bd02d63b781db00b6178c1e485dd0bb2172c1e383c3076a02d42fa85f104920ba40c78b0108ca107420c8bb100c6156c27f871896030ed41e182e91aa234cc6ab8d3b04f71ccc951418f8be217d42f185d90b9635646fe8ed508ca31bc20e8bb10ab613fa05ac3bd076a0d2c3b781db00b61d5c1e180b50be63a2413d81ab05d6063c6a88d571a76307439983231709063e2ec85cb1b9613ec0c7427b80b6076c3b783bd076a0d2c05a8e890be617642e58b8104f634146e584fb16fe2dec0d38b010e661d9c56b83231af23962580c5d90b9613ec3ae875b1d3a39a475d8db30646136c6128b010c0e308a5bdc5d90b9613ec6378bb31d3a3aec6d984db16f534161e383b5049a497c6ab427b80b6076c3b783bd076a0d2c05a8e89170217cc3ae85d90b96087c60e8dcb035a13ec5bf827b0e6618ec74e8e691d7636cc19184db184509ee2f985e30eba1d641e485dd0bb2174c1e383c3077a2bec95d862d0c5e10b41fa82171c0e002c0e1810716ca023c673827a983b17742e5847d1a760c8c60b4b818be617642e58d5119de372c27d8b7f82ce03aa56bc75b0eae01bc6568607167502d61de83b506961dbc0ed875d0eae17742e583c70492341474492ed016a1b04905818f1a6611f469d822306462e145bf863916f1063e1e485d3077a063a05ac05b03b61dbc1de83b506960f1c1248d051d121d743ad80b517662e045bf8607251e2b5a5d9c5e30eba1d6468d8323183a1b8c5dc8bb30c722e74730840d0c5930763ad87570bba17640378bbd0c0a45fa05ac7570eb64bb4363805b03b61dbc1de83b506960f1c1248d051d121d743ac85d90b96088c6998e0d0646307431d8c350dc230ac2ad80b509f94bb60ed85f6a4bf17642e5873318de273c53351a382ce04ba8bfc3f51721372e2ad91a29a0b0f242e983bd1aa23b3c6828dcb0d82482c0c7c167024e017c0728039031d372e05a925e9a0b0f0c1da82e9016a33ba3b7c1db077a0ed41a7876f1d1234149768dcb064e17cc8bf52ed8be617d42f2875b0bb2172c74b8ecd119a466414682db0352140c6d687672342137c5e6860718494b9e6f0809f1cd134163b785f31d121e5c1de83b5069e34148bfd17f24d31ccc742517f8eb61d5c03785f9187534160ed8e7a99df3b342ec85cb0a0649a25e6c75d0eb617642e58c330d461a845e68c2305b6140a56fcbab15be181c5d44b058eba1d6c61986a3179a06a43008b048edf0ef41da834f03b61d743ad83c707860924677917f0ede34126efce23251e466467991a08edf0c9c3b78ddea2ff076c1e383b504920ef41a7875d0eb60f0c3cb8d059a0a2e045bf860718062b5a682c1db25a530763ad87570bba17640378c3b0c0a0fd46074c178b2a1d743ab8c170c763072677c3c7076a09241de834f0bc61d743ac8ecf1c5a37f4677879717060adc6824cef8eba1d6c5c08b7f22b6181c8bf4ce38bc60f242ee85d30b960f1c1da8465083a106403180670aca05dc27a871987c200f438c47bb8f761bac3e888549707)) (q (ReplayFast.packedGroup 6 0x102a6c2cde3012636142648ed29b17182c6434d2fa2e22e5a651c7590eae328c6104bfb80b6329c6978d8b17f64a7e72c91b581463a425fdcd8b17f6178c3ae8759236a059c94f80e505064a64093805f1cc3078c3178e6101463aca94fc1670bd6178c3ae875909ae1b0465d80e3043e0a0c09381e30c5e4a64030843f253e4afe70692bb8146387294fd2451d7d4a6696c83c90bba0f1c94c4283a5b20a0a8dacd8b2369497670e80a11b7d49161ea87e50fd220f440b88290f62190c2fe819e967b1d743ad8c5b1962182c59e520b8a720c946158ded8bf230b25fdc75b0eae17642e58bfa9b171d6c3ab8d8b1c2a39646f6920b251e46643638af509ee0af46ce4ded9d4239641de83b5069a4aec6e74d8b8eb61d5c922928f2332482c36384f715ea362c706809b1b1d2b8e3ae875b15c5362e6f682bd0bc636a48d88d8aa41717ac2ee85cb0d82482c5c0816708ea4b72922c5eb0bc61d6c3ab83bd076a0d340f8821f248a1b1c15b925d253e4afc8cc928f03461ec440b87e916361c6431c85fb07a12c5e8cc928f16364aac3ad86e30e32180c2fc85fd162d4b3e04f8de2a4bb0ef41da834d1d9e399495d8ddca48b0ef41da834d0d8213dc922925d1c5a4afe70692bb1b7d49761da83bd069a497495f8ded8bc639848d88deca57f0af46c392bb864a4aae3ad928f2332468438c86092547181c605525d9cd60af46db5245877a0ed41a6875d0eb649747168e0d1b7e0c94922525d89ae178c0f8821f03461ec440b87e907a60fa49478af49a5f34bc2fb524981463ada911c91709a909ee1da83c305d23a5c7508e9d1c2a09ec72c51d18fca45fe3998d79907a20a43224d379d9a137c6d64d2f876a329c02d85e3077a08fc0f88d2f06993416682925d1d3934168d48d049a5f0ed41e182e9251e46646e58cbb879217741e3816701c64b4402f4ca780b6178c64fcd2f23623532612c5e30a5a14d420e8d469767323c5cd8aeb8c76321a4edc75d0eae47445ca405b8bca178c3ac8757077a0ed402d870713b634dc5d98aeb06912ece5d985f31c9a17d471c85ef1c8e1d5c2f285e30eb21c1438385d90b96157c092855d2312390427d806709b206ac6534bb38eae17942f187590e0a1c1c1e383c3077a0ed46b4819d068a04949068bb30bda17c4124928f1c9a0ba403382bf07b22bd25d9c7570bca178c3ac8705078e0ed41e183bd1ad206742af8e3d0e0e0d142ee85cb1c722ecc2f582491c8e11d42238bb124452ece3ab85e50bc61d6438383c7076a0f0c1de8d69033a0d14382855f197649224edc05b13b62ecc2f585f30be230943ab85e50bc61d643838345033a36fc2f98d78984b1d5c2f285e30eb21c1c1a2819d1c463854382852d062e1d743ad85dd0b96156423a8e19251e46642238b1b255647625d9c3c7076a276c2f985eb049217c43ab85e50bc61d6402d8707062e1c143ad85dd0bb2172c1de83490abe157423a8bb317622fee90584fd0d8d2ece6a88d431a8e111c64f49db80b62ecc5fd8c2513b532b63ad875700de32b43028c58994f1d6c03381a715ae329c31c8dc397ba1a8c63c4ca78eba1d6c65386a317dd30962fa85d90b96370c27d87570bca178c3ac8707068a17bc3ad919922f645fc93681ab034e2c6c57a86a718492cde8cb8b36a4db17d45bd82db035246ec92fd1a924bb3a4426e8d9ca3772c6c56f863b139d46a626c84df1b49273e3ae89ce96f717943ad87590bb2174c1e383c3077a0a240d6819316f545fe3ab85e50bc61d6438383451bc2370c0508ebaa2f746ec75b4df785b603aa6e1c7570bca178c3ac8707068a17d42f787050a5a0c5c2ee85cb0ab211d46e18ddf043e39cc0f087b9102e1fcc20584471cdd377e2f283c90b960f1c1e183b500ce018c0bb82db051206b40c9801f03a5370e2f78e7a9ac312a4641c6951d91276e4ed8d5297f72ecc2fa85ef0eae17942f1875900b61c14383875d0eb617742ec85cb077a0ed41a4855f024a157423a84fb0ede466496e80672416069c64187f915ea2c6c35386a3194e18e463c4bb38eae17942f1875900b61c1438383c7076a2ecc6b082491bbe370c6fb8345033a36fc7148d790eae17942f187590e0e0d140ce87050eb6156470c928f1bfa2fec13f86971c4d37f61e485dd0bb2172c1da806700c605dc27a83e100420ffa5fdc7570bca178c3ac87050a5a1c1c18b875d0eb610fc1ec83dd23b22bd458d863b0d4e2fea6fbc3c7076a09241e183bd05d20d240928067251e0f641ee8b7f1b9731b457a4dc38bc61d5c2f287590e0e1c142968d611bbe0c5c6fb8345033a36fc70a8dc31b9638626e1c44723b2370c9364df7878e0ed4124875d0bba172c1e183bd05d20d242af8475176231b457d8bdf1bee2dac8d48eae9bbf388c0ce925b068a376675b80a31cc935866b08cba9b9715646bcc0a11c3935863ab85e50bc61d643838345033a384265dc5ed0eae17942f187590e0a1c1c2ec85cb07860ef41da82e9069204942ae9199251e13ec57a80eb18db4afc6c78c6d058238325d9c7570bca178c3ac805b0e0e34cc0ce925b068a1dbe6a580a31a75016e02d8e348e332c6c3ae875b03b61b8c8d08c330c1630220edc75d0eb61d6465d418f95c22e1432140b58eba1d640cd863b168e1b8459e405b83b6016c2ec85cb0ede02d438c85f50be6) (q (ReplayFast.packedGroup 6 0x150694785f10ff215044ce85ed259a2c5e3998dd8933b17c41da83c305d22c6c57d83db16fe31b22a0c5d30b9615842f8875b077a0ed41a685411daa39a46f08d8517f60c946168607160515061de83b5069a174c2e585610be20f0c17485411c5a378c75e8eb11cd614dc15f8af28a8317c41da83c305d236145fc8c611685032e2a080cb1d11150605a85f11d09032e6898c5f0ba6172c02d80b516c6159c65985e3078e0f0c39980cb1a9a46c40e5854081972d8c2f885e50bc617642e983c3076a11946718419162e0bbc27a84b107c2212c3c080cb13392c5e2f285e30eba1d64146828915f6078c3178cb9162d2d8e2f685e3078e0ed41a08b63187d344e05a85ed1cf532e62f283c90bb20f0c27a80e923ca4a0c2584b638be217942f183c3076a0d040f8828d16c60bbc1ee805d01ca0a0c0934cb38be217b42f185d30b960f1c1da85650ac20d040f8824f08ca2d8a62fc0b50be217b402d85e507860ed46898c5f096a0f6c27a82ef051a0a247218cb91c5a3b546598db6997302d42f284b507b613d465c85f107860ed417783dd00b6380c6ab8db31bfa2bd40f192949c071ccc58d4cb9816a17c41e183b505de17b47118ecd1b5a4a3c659c2c515e9317e02d80b50bda17c4689875b0eae32cc8fd83d908ca35646a88d571a9634ac399853900de32e43028c5e9967016c05a85ed0be2344c2f183c707860ef41da8cb31daa378c75e8eb1251e14dc5a18c6115e6380c13f81ef032a3812701c5e50eb61d6434b8ed29967016c05a85ed0be2344c6598ed1232a380a689c5e3078e0ed41a081f11a26093a659ccb30e6636149478b429b0b35849448dd49ac314e429a8dd0996702d4658c5ed17eb3b248ca8dfe95e71d743ad8bf717ea181c5794b438eb61d5c0378cb90c0e2d0a630c75d0eb61a9c3518ca119622cfc1ed860918b92c065808d5897a32f4468d8bf98eb22bec5e886e317f12fee3ae875900de32cc3718c2a964f1d743ac806f0dc2322258bc5e30eba1d6431785f1252a36a205ac05b0bca178c3ac8757016a20f63838343068e067496340b580b62c5c744805b17f6329c6c280b506822e0c360883d06822e0c3609199251e178c0f885eb0eb217742e58b1b164e4aac38c86e30c72311c23a805d18c204ba623cb290c12311a05ac05b016a2c5e2f18ae19d2646c46fa418f8eb62b8205ac05b016a3b1c2f183c707860ef41da91b11c0902d65fd805b194e02d46c283c90ba6172c1da818f0ace2c5c6b086c109ee12a45c181771b421d6c2f287590d2a3b026d0c5e30eba1d64316862f081a078c0334d618eb61d5c1e485cb076a1b1c16f8177164e31867089199251e1d5c3ad86c7056e1d746b0821f03461ecc3e8882f1b42190c1e78b150c0231826d0c75b0bf935862f285e303e245546b0840d00cd358692b8ec0964f466494785e30eba1d6458d8b2724f646ec37192ab1947387c60ec1e30c5d2c5e02d8bfb194e063c6c280b50bd617943ad87591ac220f6653805b17f636142f585e5254e2c5a414c5fd0e31076e3ad85fd139d063e6c280b523324a3c2f1875d0eb22d6c26b86c11706076c0c781e323bd063e8fd843f0eb630741ea87e5107a20a4651818e983b17ac75f85e315ef46c46ff41db816a36145ad86c11706135c8cc928f0bd6178c3ae875915ee087c0f1862f1d7e387c9228b1b0c72076c59e4af78bba36142f585cb08ea0ed41e480b516b613dc0bb8066816b1d6c2e985cb0aca02d47508e911b9e14e4947919915ed02d62e585d30aca361405a92f0964f2c6c3ad87570d8e273c15b863b0c722dca05ad199251e17ac2f285e30eba1d642ec85cb164e135c36084fd17060a2405a821f03c618bc6d08c1d163645ec22386391d46374429c8b3c9b43178c1e485d9078647ec20d805d23ca4a2c0714c1d9d7e491470f40b58eb645ec05a8ae195c22e1457140b596362bd431d80b5167a387429c8dbe9667178c3ae87590bba174c2e583c7077a11d4031803b03ae0872593d199251e17ac2f1875b0eae1b1c15b82df164e47ec21f8b3303e2309c10f8c2318524aac38c8d1b0c0a4bd2599c7570eb61b1c16f82b70bd62ccc61192fd183a087c61481a30f661f4441785fb0c85307660e8ca399462cf431d8b1a99472c6c31d81db8dc2076a599c7570eb61b1c15b85eb0bc61d743ac8c51166646ec10f81e30c5e2dcc70f4b339d6e377429c919716652c9e1da85cb079205dc2ee84751946308c97e9301043e36840d187b30fa220bc3ad8c290c8618143048b26a60317742e5847500cd33563ae875719a9328e628927b1636465c3708b3298eb1d643ab8c7b18fa1b8463a4c518eb21d5c62c8c510dc2315a614d1c30345309e3ac87571946346c61486e1184d36862238ea309b6368260ac7590c8a2d5468d8c14a5fb3adc26d8daca3a347441ea52fb9af21f9297cc83d10514b5629b8c749b0b361411f85f69b0b36142f181f106824b52697c75d0eae3b347578ebb088e14d469752d5a332172c2e9856525e24a3c96a52f7967a317497ac609167d4bc675e80a11bc54bb657d863917dd4b761e383c3077a0ed470252d98e661baa6c2c5f70bc61d743ab823f2536197c0f8846b068217942e985cb0ace12cc9478d8525ab1d6c58d92d50dc217f40ed52d58eb62bde59e85fd8bf217f457b52d18a76) (ReplayFast.packedGroup 6 0xd042b28de1239214e459ecb3d16272cfc3028b1290030d0414640cb8eb21d5c2e985cb18fa31ec63a86e30aca0d0460940b58bb2172c27d805b009a178c3ae8759078e0ed405a824701962d3463782b710021f2c5e98bd523561eac42687b503ba07cc5ec480198de0adc2e585dd00b6013423e85e50bc61d743ad87590eae2e545d48baf0c72388c74b8eb7034611243d88ea9102e1074400852d094e12dc6414b4d969a08841138e46969b4b6c70540cb816a016c02685d90b9613ec2f285e319b232f421f8b4d2536032c15b928f03b62f4c5ea822103461ec43d58817109a1df43da805902aa2fb45fc828b05420f242ec83c3000a042c0724c25837a2b625fcc31704fe07640f9819697db178c3ae875904322f6631792b297ab385426c8e1c97a7390426c8e3881974a6c2f28289251a01ee57a80cb00f52d3605a85d90b9613ec1e183b505de0f1c1da805b009a091c637925f169a465471382211c912d361e383b500b601341238c6f0eba1d6c1e181cb15aa2d3402d4b8f87aa45dc3da4b69879217741e3803f01152d366f38221058a364a10cc5e30eba1d641e383bd0432085c216862c816b02d42fb46238896113474640b5816a178c2ec85cb09f617945a6862316d22e3c0f78bc5832a0a2a5c7c3c70786078c13f8bd9032d2da602d804d0bca0f24146834124a603aa311cb4d0caa2d8c05a85d90b9613ec1e183b505de188a5b1c5e50bc61d643ab876b86861c1a311d25f0bc646c45c185d30b960d042b291fb0c462fb46c28ec68c47172c2e985650eae188c3b58d8519492d362f180b52362016c026875d0eae17742e985cb03da07c48fb865f040a0d0423b856525ad2cde1628da50142361a580ce15058a3672576c44916e51dae2e585d30aca1d6c31186a31b0a328205ac3c700b601341da80b5049e17642e584fb25362bb4580876a96671b8c5a5476b878e0f0c0e5876a95db0f1c1e181cb15da2c066fd84d91be92bb63ae875b18a631543038b10939f010c05f8b64907b136475e46239c5a0b146db40b58bc607b40f891f7068202d413f86228f973a5c26c8eb68c4717943ac875b0d2e0f0c1e4805b009a494c2e585d30aca176427d85e30eba1d5c2ee83c70bee072c32f929b08ee106c8df86230ed639dc6fa476b8eb6273c8cb8cca8c471d6c1148b1b0d4231447694229953e2e3c02788f2816b47dc2f181f1068202d40f6410988923aa205ac5d90b9613ec1e4805b009a494c2e985650bc61d743ad87570bba0f1c1e185f70396197c23b841b237e466407582290212339c05a8bd317aa181c5764229879217641e18003020e00b2065c75b16361a8c3538b3680f71d6c03d8b1a816b1d6c3ab807b18b21dac311407b8d461a9c62a405b8bca178c3ac875700b6032c3838343068e01ec69d809f1a5501ee3ab85e50bc61d640658705016a17d42f7805b079217741e3823903da01ec2ac91891666018c0028205011d01ee02d80cb0eae17942f187590e0e02d41a185f30ff2016c06587570bca178c3ac8707068e02d42fa8343047246642f985d90b9613ec03d81a90bde37648ab8e591cbe13648dd407b8b96016c06587570bca178c3ac8707068e174c3828563016a17cc2fa85d909f608e40f683c9078e0f0c1da81ad0322074c011807b01d205da03dc05b0bc602d411c81ed0eae17943ac80cb0e0a1c1c1e383bd00be368403d821c819702d42f985f50bde016c2f285e30bba172c1e183bd076a08a4653823903da07c41a680cb0f960bac0b38bb100be2da423a47cb8be617d42f785d90b9606b465d81910a062e0459940cb84520ef41da85e300b602d4653823903e20d342f985f50bb2172c1e184fb01961efe175854182ce039494c805e819702d41148ca700b608e42f181ed0bea46640f883bd076a0d342a085f30bb2172c27d819903aa0f1c1e181ad16fe06440e9800f0046000c15792dd238e032c63745418bde3762065c733195a2bec06591a905823672114c05b0bc6327c11480b50be617d42f7805b0bca178c3ad8759079217742ec85cb078e0ef41da823903da07c41a08ddf08ea150420692570f7e0b6c13f850302ee1a5c258805f234e00ec10e47bf8bca0f0c14481ad252e27322a0c5dd016a17bc2e585f500b608e42f181f10682377c23a81ed0ba6106c023843d070746c41e383c3077a0ed49164229816a016c2f285e30ba6172c114856506820b1e0f881ab051908a605a85f30bea17642e584fb0bde1d5c2ee82291ab2350c6a8847d1aae352c612873309b23292114c0b50be617d42ec85cb09f617bc02d85e50bc61d6c3ac823903e22dec8cc82db035209fc744869704522d3476642298be617d42ec85cb09f617bc9368ec881971d5c3a688f700de2bec311825b0706060c17b82290f7e20d43ec87cb07560b1c1af80d3178902d602d85e50bc61d643ab883d016a17c42f6805b0bca174c2e583c3076a032c1748b01251e15044ce84b1096a2bdc1f08b6308ca2dfc2b34b63876a0f0c1748dca95ef17642e983d90f0200140019222933b17c41da83c305d20f6c27a8dca8a834a3c2f885e30ba6172c2a08465083a10642b2899d0ff217c41da83c305d21d7457b87331c5a39ac15f8af5235e0f6c35091ad17dd2bde2f883b507860ba42f685e30bba174c7118e65057e2bd44258af70879))))) (q (q (q (ReplayFast.packedGroup 6 0x17642e585f309f6177423e88dd11fe2dec0d48b831bb22e162ca844d18de3a725bdc5cb016a17645c248ff80b602d42f785cb0bba013423e85d90be613ec1e383b5058e093446e810905722cf40d48b7a91bb17cc2f7875d0eb61d5c63b8c7d18f2276c76686a30c0e2f740d48b20858f17642e580b50be613ec02d804d0bca178c3ae87590eae0f242e982c70e0e1c141a3856324a6234c46e80b50bde17cc2ec85cb09f61d5c2f285e30eb20b1c38383470ba61c142b183c900b6013492988d30f96177423e84190eba07b48df88ff0b2a235c59fc8d900a229aa47fc5e30b96016c02680b50bde1d5c2f28759058e1c1c1a385d30e0a158c2f985d909f60f2492988d31a0a1f2c47f81a901d523fe2e585dd00b601342f7847d0eba1d6c92c48678a22219c5c348d38bc6172c2ee805b009a17bc23e8419167e22ae02d804d0bc607b446991bf11562aa402788fe858f172c2ee805b009a02d42f7847d0be6178c16381f1034e2e2c3d987cb2332290638c8b1b0c7229025c5c0b50bc60b1c0f881a70bb2172c5c2c5f309f62cf25bcc75d0eb631dc63c860716412dc66e18c7c858f17642e580b50be613ec2ee805b009a17bc23e85e30eba1d641638d0523321f2c46e85e30eba1d6c0f68b7103522c6c53185950c7633546c585108f971f2c7664b71878e0f0c0d680e90322008c0e942c78bb2172c05a85f309f60b1c59fc1a7167b46640ed4aff8eb61d5c63e8c7917ba1a8c76142c7858e0ef41da834d0bb2172c05a85f309f6177402d804d0bde11f42f181ed15ca042420c841d237e049446988ab80a601544554ae593b63762163c0b50bca178c1638b630bb2172c05a85f309f6177402d804d0bde11f42f1875d0eb2174c1a0856523f6042456a8ae503c618bc95980cb1d8d2b962ec85cb09f61d643ab818f173e2e745cb86e10f652b562e585d30aca176427d875d0eb61d5c10f818f0f6636146408c7f190a1a8431d8ecc831f276c0658ece816b063c02d804d076a0f1c2f5824f23324a3c531818f016a4a3c8cc805b0bd625c41138dd894c71d6c5724971809a0ed41e3824f0b96177423e875d0eb6388c5318cd516361444433c63b1b1521962e585dd00b601342f5847d0bc62bd40cd85110212014c02a8419083a46fc092889c8a231d743ad92a0831f17dc05a83b507860ba42ec85cb09f6016c02685e50bc61d643ab83c7031e091c66c8cbd05721c1c28887b30f561ce41108c6f12e20c8c734473997a6393218cc75d0eb62b5215cc5e50bc61d643ab83bd076a0d2c1a4855f0e09063e31b80b5076a0f0c17485e50bc61d643ab874d0a221eac0c781f10e0e19543d99199251e2c6c57a87190d4e16741c38cc51d3a39a439c82b910ca219c3e98a41079e2b8c18c86e30756097c58c4ae38eb64a8c8d04a418e321d6c3ac8c470dc620f657f860718311ece750883d1da9063e28887ab016a063c1a392708f572f54714418f8a221ecc06487ab0c6e02d41da83c305d2178c3ae87590e9a0ef41a6810d23324a3c58d8af50d4e16741c38cc51daa1ce443788230f4a058c0c788dd83c62f620c7c75b15c6063c5c28125148114468cc928f0a211ece3d580b5076a0f0c17485d90b9613ec02d804d079231b40bd8d0515f6016c02685e30eb20f242ee83c716de2fcc53c865517ba014446e808b0f6607bc9338bc904161b8c76347b396de1d643ae85e31cc11eae05a83b507860ba42f1821f03da1ecc8cc87ab16362bd43538e8496471d6c59e4af3868e49c492e47b3a33214443d5c3c70786188e0c881ca8a2317642e584fb03b502d602d80b50bd6188c5a685110d822e0c94783170f561ecc531ce15089a388a3d9c7b319d638e23d9c05b089a4ac472347ab80b62d3402683b5078e093c2e585dd08fa2b6a288c05b016a17ac3118b4d009a0ed41e3824f0b96177423e85e50bc61d743ad87590eae0f242e986c7056e0b7c0bd88d314c6068c3d987ab0fa2213441787b515e61c1c288812f024e158420c8b69167e2c8c74b88d716e12cfe3ae875b0eb21d5c5cc8b9f17362e745bc86e31d42181461445118eae17942f187590e0e172c2ee805b009a11f42e98565083a14440848e47182a3942579c05b0bca0c5c8aa8af29647113497e4af3a3ba3922531cc231c29234e026875d0eb60f242ee83c7172a2ea45d58a6300a2234c56f8605011a00ac5c5462380b601341da83c7016a17ac12785cb0bba11f42f185d316c607c41a0856523f6042431186c1251e2bcc56d462380b602d42f585cb0bba013423e85d316c6178c1da83c7049e07c41a0856523f604242f2875b0eae1b1c8aa8b3f05be188c5cb8d851da5188e3118e97044e3852311cc23044e4bf2084c62302123a5a56dc75d0eb62e645cd860715b52bce2e585d30aca1774026847d0eba1d5c5798e151c463874716844d1ac245c2579c5cb0bba013423e82271d2e45d47548af30892066c5914b3f8b961774026847d0eb61d5c36382df167e188c4ed4b3f879201349298ddd22ea36b40ab8abc816b02d459f85f700b638a47268221078e0ed402682470eb64a6c9478ae595c62e14572860515b12cfe05a8e9d00b601342f185dd0ba6172c1e383b516c63b5459f847d049e07c41a0856523f634ba59fc0b516c63b54714875b25364a3c4148b631daa3aec3ad85d30b96) (ReplayFast.packedGroup 6 0x17742e583c3076a17ac32f8ed505d211dc2ad919916362bd40cd8b230dc2180c58c47818bc607c402d82270bca1d6c3ac88ab04fe1a5c76482b700b60b1c2f181ed009a1d743ab83c3076a17ac32f8e9d05de10fc3c0919909ae037c1ea87e911fe205c01687b119f229360de81a091570f2402d804d0bc607c41a09253016a089c163875d0eb61d5c45585f71bba1b1c27b8dad02ae466457a819b149e29343028a46915717ac7424781816a016c02685e50b9612d461e92571d850b1e16388ab15be1a7c1e183b505de0ba405a84f50bc607c402d804d07920d049298af70f012b7e56f8c6e95ef02d434f85e50eb61d642ec85d307860ed41ee84b117ba31ba579c55b083926765b5875b0eae2e7c3518b9a91570b1c34f88ab0bed22ee61e862c91574a6c53148678d422f8218cc5dd0ba646c4102843c858f1a7c2f181f100b601341e483c3076a0c642f688ab05d222ec7118595058e2eac433834707b6494c6df8d0102ae03ac6c742c78bda388c1ec8b99058d22ee34f83b507860ba42f680b500b61794113899d1cca12c415f8af715e922ae18c85ed0d3e016c5b188ab1c4638b45d5873307b22c6a455c3c900b601342f181f10682494c05a83190d3e07b41e183b515e622ac17784f50f0303941f080250f0122ae2f181ed016a0f2402d804d03e20d04929822715e62d8c2f2875b0ba6172c58984b51156159c20c91bf11761a849774b138bda02d41ed84f515ea0b146d648ab8792016c02685e303e20d0492980b516c617942e985cb096a22ac20c856695e7016c11385ed009a1d6c1ec82c716361a8447f8cf30c450c6634f85e303e2016c026875d0eae17742e585f70cbe11dc18c8b130bc6177402d804d0b961d743ab869f0bee197c23b80b503e20ef41da8b4b069a156c20d81ed0ba6011c579843c969702d42f285e30eb21d5c5a2c5590e092c4e34f83b507860ba405a85e324b649c42ad9199163620fe3ae875b0eb22bd40cd82bf0d462d2c5a28b130dc239aa18cc31917d920b6416883e97db387c579c5e32362379a428c82d10a10c661e4805b009a178c0f8834124a602d434f81ed0bca1d6c3ac85d90ba60f0c1da831909ae12c45798bdd85de09fc34b84d517b302ec0724af3a3322c6c46fc6a715e922ee311819b14fa013c46f4623949e013c45d431980b601342e5869f0bee17943ad87590bb20c64281929b0c460adc06f827f0d2e23fc0168ce71d3233dc0de8a3a91ff0f242ee83c70076022a311cb1b00b61d6c57a819b0d46293c0278d8111750c6694d81da816b0c6405a85f5251d0c6657988ff00b602d42fa85ed0c462d3402683b5078e093c2f885e30eba1d642ee85d90ba60ef418c8a6315b6112c757841910960ffc21e800525fd0c6657988ff00b602d42fa85ed0c462d3418c804d076a0f1c127875b0eae2ea45c58bd58eba1d6c3508639176d2ea63ad8757173e1a845cd4b8b80de2ef4574c60715d12bce02d80b50bea17b43118b4d009a0ed41e3824f07b2298a47fc05b016a17d42f68623169a01341da83c7049e17742ec8eb714c6025c6be800307fd188e02d804d016a17d41da83c70bda093c2f183c303da188c2f1805b009a02d42fa83b5078e17b412781f117522bcc05a85f1076a17d41e18ba905d223fc5c5805b009a0f1c2f6824f0632135c5d58bd398de1fe25e4c0a31cd12eae3ad87570b2a089c7148e2d0e6601bc647860716552ea647f8b8b0bc6016c02680b50bea0ed41e385ed049e07c42f885d30b962d8c1a0856523f62ea41138adb08963ac475787331b0a2d0a5d4ce291c3a386471685350e662d0a47fc0b50bc6016c02685f5076a0f1c2f6824f03e217c41e18ecd1c4623fc1748e6524e20afc1a38afb162e3b3a5c5c5e300b6013405a85f5076a0f1c2f6824f03da0f0c1ec862300b6013405a85f5076a0f1c2f6824f063217c45c58b99044e298a5ccc3c3076a38a458d86a70e662bd471691f705d12e2e2f1805b009a02d42fa83b5078e17b412781f1063217c43ad83c31d9a3adc58d86a10d4e2bd41748b6306822e2c7678ddd0a724bda18cc0b50bea0f1c1e18c0306312e0e2af819c8633016c05a85f50bda0c645a6804d076a0f1c12787cb15bf0f6c53147cb80b601342fa83b5078e17b41278ade8633016c02680b50bea0ed41e385ed049e178c1e181ed0c461f2c02d804d016a17d41da83c70bda093c18c83db170616545314b8b816a17d45b18cb2970702d41ed85f10bea17b41e183b51d9a388c47f82e91cca0afc57a48ff996202d218cc7cb00b6013405a85f5076a0f1c2f6824f0eba1d5c18c8595175218e45d743198f96016c02680b50bea0ed41e385ed049e17c41e18ecd1c462b7c02a88ff05d2399415f831891ff02d42f68eb70bc6016c02685f5076a0f1c12781f10792174c2e58b6306823b3c2b292531bba237629c8abc8f9702d42fa83c70786300c02d804d016a17d41da83c70bda093c1638b7907b61f2c433ccd50eba1d6c4338b1a8f9717d42f68e230e7333cc28842c787b20f740ed40b580b601342ec85cb078e0ed405a85ef0be613ec163824d11ba1ce43e5822511fe113474e8c6f03522dee8cc8a6291ff016c05a85ef0be623743e582c70e7208941e383b5009a09342e585dd08fa17641fa8b8691bb0f1c05a85ef076a016c02682c7049a)) (q (ReplayFast.packedGroup 6 0x181454b46239566013c4834411955e013c48242c781ba0f1c1e185ef180508a63ad87570452466c57d42298d421a9c5f040dd80b601341e383b5058e03742f7824d0452113c531422981ba17d42e585dd00b601342f7847d016a178c1148af3089e1042114c3bd076a08a416383d9069603742fa85cb0bba016c02685ef08fa17cc3ad83c924a61e5c60b87671d9a2c1441e80551522181c522422981ba17d42e585dd00b601342f7847d089e08a45a5841182121442114c0dd089e0f1c16383b500b601342f7824d14c6037405a844f0bea172c2ee805b009a17bc23e85f3058e178c1e483bd076a2c6c288810900aa08a42ca8af3119a3b34929834f179a46843048a8287b302d42f285e30eb21d5c1de83b50e0e1c142ae834885733abc76a92af1c9908a671c844d1c8d086615b83170519037606e83c7076a0b1c02d804d048e02d42f285e30bba17641de82190bda17c45a68ecd14c60f641ed8adb096a212c22583ff1d5e001420c82170821086605a83c7076a0b1c02d804d048e178c2ee85cb043208a423e8b4d0e7108a606e83c7076a0b1c02d804d048e17ac7268e2904422dea10cc3c7076a0b1c02d804d048e08645a68b7a84330b1c02d804d19b22d2c11440dd878e0ed4163805b009a091c1e1869f04320ba406e85ed169a2b7a06ec69f076a0f0c10c82e9078e0b1c02d804d048e02d42f185cb0bee336415c8b4b0f961e5c5c0855b083604bc096919901ba2da458d8a6315ea20fc01686230d46385466f83ef0f011f2e163805b009a1a7c2fb8cd91696086415c83b507860ba41e382470eb61d9c8cc8a6315ea468431186a30e32182460542198d3e0f1c1da82c700b6013412380b50bca178c3ae87590bba17642e983bd043232f45a685f714c62b6c1ed87cb0962212c1ff8003000a135410b82f90c5e2f5475f4219878e0ed4163805b009a091c68f82190bda0f645a68a6284332d2c05a869f078e0ed4163805b009a091c2f285e30bb2174c2e583bd04522e042ad85030966106c8cc8a630c4608640708129018201145b24219816a466458d85e30ab6106c2f282c70eba1d641448af50d461e0410c862f23ca339a3c0c75b0eb2319c3708c5c84530f1c1da82c700b6013412383c9077a494c1a7919914c6188c28582288c4739441108e2c8453298c3ad871904521814304862284531c6458d875b0eb21e041144219832a0862285c3c90bba0f1c94842c7858e17d42e585dd00b601342f7847d0be6142c74e8ecd089a113c288450b858e17d42e585dd00b601342f7847d0a162c6c28881091696204474b87331d4120462268e7a8a17113c16344e189be36a2227c5f523310b1e05a805b009a178c1e383bd076a0b1c12786550bda113c70a850b1c1a138428884491c322d2c5798e2d069a36fc38c832523421824571450b80b601341da83c7058e093c22785ed1c2a195405a85e30eb61d641e48b63253638b458d85110892386420c8af324a620440f78719237e182c30486050a15182e38c8b1b0eb61d6430548118bc61d743ac8ca2889f016c02683b5078e0b1c12785eb089e3a12305c60b0f032b8c30386e316311b064338b72889f016c02683b5078e0b1c12785eb0786113c17480b50bc6496c2f686550eb61d641e483bd09c22c6c2888af50d460afc7358e590892396c20c8af3069a494c0f78719237e182c304850b96662c1a270c05b009a0ed41e382c72536093a227c0b500b601341da83c7058e093c2f685eb0caa17942f185d307860ef4227834115e607bc146828b05de466428884e103b603844e7812689c32c6c05a85e324b6016c3ad86a109c220a475044e18eb61d6422483cf1d62302c3718c66889f02d42f1805b009a0ed41e382c7049e17b42f58655043e17943ad875925361b0422784d709c207bc146828b056e037c0d187b111fe205c01687e90a1610742548ce70d2a0f4c74c450b832a02d42f1925b0bda17942e985cb0ace12cc0628ce7001a0f4c1058e9289c3113c26b805b009a0ed41e382c7049e195405a85e3253614442f683c924a6087c2f2875d0eb61d640f1862f09c2106420e91e509521a5428582b703461ec440b87e91d320f4c1f78cf68a171d6c2ee805b009a0f241e3808d163617b457a86a319ce182a270c05b0bca1d6c3ac84e104fe1a5c75584491d31138605a85d30bc6496c2e585671636016c3ad8af50d463a942248ea11b9e14ec97b444f80b601341da83c7058e093c32a80b50bc6496c94d8b1b0a2216842f585ed0d8203241e492530c6e12942f2875b0ba6172c0ed84b50d4e1a842b38af5080210643c081ef237e182c1e784830a16113c27087fb106a20423c0c05b009a17942f1875d0eb61d641e485dd078e078c13f862f0d2e4794046860b079e3a62305ca9f00a223ca288c75d0a221e04305860718851e063ae875b190e182462246c1963617642e583c3076a140c17788df03b50b1e05a805b009a178c3ae875b0eae0f240f682c70d8217b42f88e291d9a089c53183d915b6112c757841915e646fc92988d717151ce6579810915b51b065bd82c700b617742ec86c11c5217ac1fa89708d830b1c2f181f103da02d402d804d0bba172c113878124e222ac2fb847d10ca1b048cc8b8102121ce2432c5f724e2466443248ab816a49c402d85e324b601343ae87590eae) (q (ReplayFast.packedGroup 6 0x4bc420892b3184d10460ce861f00f618749788d850bba172c23a85d30ac2184c2f385d909f61d6c3ac81e70a6209fc34b92b3031e10445d345318ba617643ad87590b7a1e3434a427b83320ed41e182e90bb2172c27d83c7043e093c5bf827a833b17642e584fb00f606641e383c3076a14c435282e9033a07c410f824f16fe4a7c13dc19918da068c3d888170fd20ed41e182e90bb2172c27d875b1a0a2fc43ae8bef0c0a0f4a0cec1990bb2172c27d807b033a09ec97885cb0ba606742b28199076a0f0c174875d0eb6309c5e8876b1bc23aec9058e688a6317642e584fb033201ec3ae83c707860ed435282e924e20d1c13d8dd90e72087c1278b7f18da341497685308e73066403d9271068e17642e584fb04f637641da83c305d21ce43be91fb024a1e042ca8bd28f03066413d85d90b9613ec6ec877d076a0f0c1748ae501d634123bec199076a0f0c17485d90b9613ec02d875d0bba10fc91c8b7f18da34142988afb0c762fba39cc1990bb2172c27d827b0bba11d496686cb8ba6172c2b081991bb20ed41e182e91a5e2c5c6378afb0b2a1dac57246a580b617a433d81da8b7b172c2e985650bb213ec03d85dd08ea4bc46978c6f15aa10462ca8ec88633016c18c407b80f6016c30c83198bd219d40edce0123623b0205ac05b0eb61d5c2ec85cb07860ed417384fd0d9501ee02d8619142e02d403d8e0d2576016c20885e880f7016c3ab875d0c32196c11f8a17016a01ec2ee86590b9611dc1e483b50682076c343855b051a12d463580e1025d076e2ee85d90b960f1c1e184fb1c3a1eac04b8d65000607441fe81da816b18642ee875700b61d7432c85cb0cb608fc23b807b016a0c6472c91b50ab602546b88b0b1d310f6673b83d4863318642ee875700b61d7432c85cb0cb608fc23b807b0d4a02d410f843f07b2156c2de81e3025e055418c8d591cd63b5415f82b8863316f42ee875700b61d7430c86590b96196c11f847700f61a941ec855b0836078c50b83c30eb617641e383f50632072c41445bd8bba1d5c02d875d0c3219642e5865b047e11dc03d86a507b2156c2f48679016a3b4c30c875d0eb218bc02d8a170b7a3b441da83c305d21d6c3ac8d7f15f61a845fb86e118011a963ac8757068e2e0c38543d980b61d5c3ae86190cb617642e584fb07b21a940f18e770e711dae26c91b28e7302d402d87570eba186432d823f0cb2172c3ac8c27117616f21ecc0b51daa1ecc1ec46a58c321d743ac862f016a4acc2dec05b0eae1d7430c865b043e196421f8a171afe2dca298cc6d1a0a2dca05ac619040a19ec74c8619040a1a1c73b85d90b96016c30c87570eba196421f865b043e081434384fb07aa1fa440b87b1167a06dc0cf407b816a016c50b807b0ec214c48ab8e0c8a631d5c02d875d0c32196432d807b0bba172c11f8477016a285c3b085cb0ba606742b2841b24e207bc18c8dfb014236ea227c05b0eb61d5c36286c3056e135c5b9407b80b6186450b807b040a36fc0508e1d082319e4713420580b617a203dc0b500f6470472c407b816a4b9c02d8a170eae1d7430c865b016a177411f927103de0ed41e182e90792494c2ec85d3078e0ef41ec84d70822054410281cb00f51046938819d0eb61d642088afb0d422f3c53e8c0113da1b8c0888de2882349c43ad8757057e1a9c3528dc7147a30ec0888ad087b3016c3ab875d0c32196c10f8659087e2dcc15f8e5480f70fd403d40b580b6186405a82c78d0e17a215cd1fd0345069e40b877c81bb137c1ea40b580b61d6c3ab85d90b9602d4340916f0d8902d602d8a170eae1d7430c8659087e196c1e4823f24a605040d385cb0ba6159405a8ebb1daa378429c91c51c5217742ec83c7078607441fe8cf9037a2c8a05ac21f01ba17642e584fb01d6497415b821f00b6068c3d888170fd202d42f4867b23723ae206ec5d90b9613ec2e985651a0a037475d8ed51b6637840ab88dc834f34ac0508d4a82831d643ab86850ed5037668283c3076a0bbc2ec85cb09fa050406e925c8283373c6ce8b0102ae29e206ecb3716e502d61ea8e910142373a02dc3c70786037402d85f51805016e06e80b500b601342f1875d0eb217742e587810bde069c23e814115e6113c08482b9038606443178ce719aa3afa15cc0b50572245c7004141877a0ed415c814107b20d2c2e585dd00b601343c085ef08fa03740d481a70be60f242ec83c70786494c3cb8859182e391c7678cef01c6008c954810a8283172c2ee805b009a1e042f7847d01ba069c05a85e30ba60f1c1e183bd03da07c41638af30322074c000843502810b1e2e585dd00b601343c085ef08fa03740d382b90eba1d6c1e483bd076a494c1a68b4b0212113c2858b870e72104215cc0dd00b601342f285e30eba1d642ee85cb078e0f0c1de82c70f0217d42f981a7035211f4144819303a6008c00085bd042e18bc2988419021220443e58dff1c6a08944ce82b89023172c2ee804d08fa0f242ec925301c6140c57f881104523b322dec5e5078603743c081a90512064c1e381d30002008c14682c70b96177402d804d0bea11f40d385f30bc60f242ec85d303da0d042de9253086a038c6ff850311a62e14408c3c9009a494c68082291bc2055c6d947cb8bca178c3ac8757068a1c1a3c0d28f01b91ce639c804f11d218144814739955a) (ReplayFast.packedGroup 6 0x2d42ee85d9078e0f0c71487331c3e46c40e583f5163513860ce80b500f617742e584750c16138414186a489c3138405a819d0bba01ec2e584750c161b7c1de83b5069a113c352c1090eb61d6435287331d5e18142058b270dc217e4646476b88161ce637588530fe51a963ad87570bba17648ce44e1816a032c0ce85dd00f6172c23a860b0dbe0f242ec85d3077a0ed434381e705160a3416d8503096a12c42b3828302f6049c0618b6502121a9436584e11d851b2e309820b03dd042608484471a8d1a963ac875718f6304c3718c7c8c171d6c3ab85dd0bb238a493c8e18833b032c36f80b500f6016c2ee85cb077a0ed4711819d0d4a187c1ec834d03e208e423e841d0c1612ac2f4460b816a01ec71180cb033a1a9430f86df077a0ed41ec834d03e208e40f785cb0bba11f420c91bf079205e46a88e651bba0c943658d3701d606948cc91a10e321444304860a8d972a2c609805111c10f6630f807b00b617742e583c707860ed4579847d0472133c34e81ed03620bac070819107b11a9603d8e650dbe1d6c2e985cb077a0ed475486a50ace0d346ee88f9064a37b45fd46a580f63aa42ee85cb08ea113c6a881090c0a101c20f92571d7d18163ae875b0fda21343f183d10bfe17ec643444f80b60f0c1da84cf089e0baa1ecc1d3003e017a0cec0cb0d0e01ec0ce82048507016c1e485dd078e08e403181e9036209ee01d801f011d079e343805b079217642e985cb07860ed41a08567096612d428182db099e06cc1448179018a4bac07140cb8dbe02d403d85dd0bb2174c2e584fb0196079c1ec86130c3e11d42b0827b25660a0a1ecc1e7019601ec2ee85cb0c0a1a941ec81f1047211f48cc87f90e66136458d8d4b034a113411443d98196079c30286a51a0a0f642ec85cb09f61b7c03d85dd077a0ed41a6869d08fa10742859199024a03ac3fc87570e66136458d8d4b034a11343118ba88d4b032c0f386050bb2172c27d807b0bba1b2c0f882390d491b2e2ec85cb09f61b7c03d85dd077a0ed41a6869d0d4b11f435287330ff11a963ab8c7d089a1dba34ec05b07860ed411c87bf099d18162ec85cb09f602d41e383c31c521eac39992a515ae46c40e543d983ce032c2ec85cb09f61b7c05a807b0eb61d5c2ee85d3078e0f0c23a856104f60a0c1ec873309b201bc75184471d66323c8d886070c0a2cac8ae8c4887b33aec75784470a6a46f41ec444f84722ec2141c5dd00f6172c23a86df077a0ed463a8c2702121654223834d1a8e3abc11c8733239d09ee2e985cb0dbe15842ec84fb0f5638642238c7483cf1a74065c0cb0c3e09ec141844e8197016c2f481e7089e0a0c2ec85cb09f61b7c03d805b0bba19ec2de81f103de08e423e80cb1a0a0b6c07481b3050e008c96240cb8dbe354c22680ca8b7b01ec02d85dd0ba6172c1a082850aca47ec23e84cf847206d2141c5d90b9613ec36f807b00b60f242ee85d308ea15842678d0505b606d407580e90472494c1a082830259133e2e985cb0dbe15843ab8c75184e111c1a08eaf1b0a1ccc652444f8bb2172c27d80b5078e0f0c71487ab0e662b5c0e591951c4d079e03d8bf482a708e42f48285036902d60a980b50c3e0c6205ac19902a6016c2de8761016a01ec3ad87570bba172c23a81e7089e179c30e86c50d863ac47508ecf056e135c070926b16e6087c11380671ab1113e0f385dd00f6172c23a815300b606642de8761016a174c22785311d7a158475884cf1bc614dc93586a4899f0f1c1da812f099e07c2352c75d0eb632042fc8c7e8a631d643ab8a56889f079c2de9271068e1b2c76341e782a6016c0cc85bd0ec24a7c36f85dd00f6172c23a819902a6016c2de8761016a0ef41da86a50a620d3439c81e70bce2ec43b78109044e113a39cc31902a514c62e985cb0dbe15842ee807b08ea14c408484471cb6351c8d185d30b961b7c2b087571b0a37445fd83250c7230c2298cb551a3614c2365c5dd0eba1d642e986c1a33e18b2352c1530b7a016c0cc87610d3b01ec6ec45bd82a6016c34085e90c3a184c763805b02a61a042f486131d261d6c0a9805b0eae1a0436282df0d8617642e584fd0bd21a741a0827b0c3e177403d84750c2616f42238ea48b7b1d6c3ab805b0d861d642278c170b7a1a94760469d80f6016c0a986810bd2187c309861d0d823a4c2e585dd08ea17643ad875700b61a0436281990eb20f1c1e186cb0d2e465413f83f503961a7458d86390e311b2e34e84471d551a762e985cb0ace1d7422791e90d3a18ec3708c7e8d83016c0a9868104f617a2298c7590eae306a0a9c19900f61d743ad85dd0b960f0c1da81530c3a184c30f8e9308ea14c417486cb1d623b3c7358ed524d64a9415f8bdf0d811b2e298807b02a6184c0cc8ebf254a1ccc3098ec28d4b12a434a415382a6016c2f4867903b516f668d88428a63016c0a986870bd210463098e7884f701ec0cec6131d7d054e0cc807b0ba6172c0ce85e70c3a184c30f85611d2610440a9827b03320ed41e182e90bba01ec2e5861f08ea184c30e85d909f61b2c3d98eb124d62bfa0a9c3c90ba60f1c1e183bd076a0d04146828b025e04b41778167049e02fc0f4804302a510460ce861d0c263a4c2e985cb0c3e15840cc83c3076a4bc420882e924e235fc5e844118ba6172c0ce861f0c3a158430985d909f6)))) (q (q (ReplayFast.packedGroup 6 0x19dc48b4aaf81c614740854aada50a4902150c2a105152a7e2ae88d6952f10fc1ea4a8382ee019a53ec36f04c60f2a53cc5ed07c5295e68c8d170795293e6ea8dd30795291633b86930e1928f627d80e4907f1a1414d883e942f02547ea49ed812a3c4a4edc82d0f5d273e151828a933b09d4250867292ff124c1f14971a4621cda48bc2a30511241e00283fe920b028c04b8fba92070ba4071470b8e161fd247fc70d0e0e0e6c3a342f18e1e1c141b686d685db0bc41d782ec91f3024c7d548f38d0647d229ec5990a79238604c904e91bf15142a785e091bb1c3436b83ad0d41235e34184b48ebf111c3af915e91a71cc435548cd825206240a585e09177069c3dc48ab858a068a385c76303b91c2638585e70e11219e21f8bb090cb08840d142c3a2ca077215dc2c305760c6242dc317024d216634288538c2a481a426c22103b921161f783d29087059c02f483f865e0a2a0b5c1b5036205ac41ec30505d520d6199833f07950de62c7837916c920962f78233104706fc0d8481f854a201a26ec4d909ba400a40ec25b0fad206e12281b090330ddc36b48178d0a0b6c146481185b649ba407c2a3100f1a141a2828a8ff711241ea47f98cce20cc2e1453d82fe14f23fbc36f16c11fce31f88d68997060426547e980f64b4a3f1c18123e11aee0c086ba8fbf493492147dd830248023edc07b1c691f662898cb48fa71d545e347d18ea22d5a3e7c753250d1f2e0c092c88f930c2c90a47bf860a48da09fc181027d1cd63a787348e6f1d3c39b46cf8ea61b3a38bc7510e2d01e60c2807880eb061403a40f7830603da079c18301e503d60c180f48e3b1d4438e47158ea21c5238dc7510e35199e3aa86668f4b208c3d247778fa21dda3bac8170ee91ef641a87fa8f6720d43de47ab908a203a3cbc845100d1e3642287c8814b216c052478990b61fda3c0c85b0f9d1dce42687728b87207c2e1477d903a170a3b7c81b0b851d8640c85c287571f6c1d5474b8fb20eaa052c78901491d263ae805b0eae19620b1c17f02c501de0c2807682cb05fc0b24043808632aa3a3c75719151d163ac8bc28e5f1d6c917472d8eb23192395c18512fd198600486608e53016c95b46dd8a3e495236dc497248d023e0c6808e811306340444087831a021a046c18d0119053e0c4814e81170634045414d831205320a8c18902a11b6602d876082f7061c0bd4177830e05da338c75d0ce119be3ae866e8cdb1d74336410b8316042a082c18b0209041e0c581068daf1d6439746a58eb61b72350c7570e951a763ad86da8c171d6c36c46058eb61b5a0bac18702e905e60c381788b7b1d5c3a444e18eae1d1a23fc7570e8911e63ac872c889f1d6439544118eb21ca21ecc05b24750f261ba923286330eac2e188250fb90a0e3e983aa84f70eac3ef87dc84a3059c030424b8bda11c41f341e789b214d48c6419d88fe172423c418f84960ec412841418cf217a203dc41115c2104403d41098472019a065c67f0bd102d620e812500cd01ee18c87590eae042430f807b016a1a0c5a240b580f6050408480cb016a38b473583d9259d01ee03d81090282187c0c7841d04f6032c14181e70abe0f2402d819d089a492c6a9419d80f604240a0861f031e107413d80cb0506079c2af83c90b96176427d819d22ae39a20ced19903390f268ab8e6483cf079c7674283819602d41e48e2c84f7042430f818f083a17642e584fb0282032c05a805b04f60f2414187010bd10f26084861f016a016c2f486771c4d09ee13d8e2c831f042430f81410bb2172c27d85dd00f611f40c7827b0792042430f820484f708e40f883bd076a1a741a6418f828202d495f41418212187c02d82c7016a032c0a08e2d00f63b3c08485dd0b96063c23e81e79ab2113413d418f8282187c02d823903e216f42f44109819602d403d805b0bba172c23a84e10c16063c0f3844f02121dbc302419d833a1d743ad85110d4a06944ed8b870d422baa302ceb10c0a101c20f92571d8d113e02d83bd076a113c141834d0edf187411441e7831e182c05a80cb09c2177403d85cb08ea1d643ab85d909f6079c084827b0c3a1dbc1a3870b03e214b43c0819d0efa3aba3c0c5d90bba06941fa85108efb1814205476f8196177403d85cb08ea02d4270860b031e079c084827b0eae18743ac85d30ac61c141e4c67703b509ee2ec85cb09f61d743ad8ed50f66067463c89db18ee181c0d28b2083cf177403d85cb08ea016c1e483c70472018c22781b103ce187413d81ec83cf17742e584751d6249ac3be418f816a032c27085dd00f6172c23a85d902823b54758818f24d61a1c0f3828d05b6140c6db91e109be1e045ca418f8196050476a860b016a13842ee807b0b9611d42ec84fb0ede04243d9818f033a1e060d28b78828318740a0477d8b96174c2b185d909f63ac475e87b325aa378a3b7c5d90b9613ec2ee807b08ea08e48fb8eb10f6649ac0c7460b819601ec02d8ecf0c3a08a403d861d02823762270c5dd00f6172c23a805b0bb20f0c1da8e231c52386471684470c3a0504174819d09f608a634185e8833b08a43ad875716e1032e03d85dd0b960ef41da86df01960674270861f0c161df41ec834d03e208e423e85d90bba0fd43b7477d89c2187c065805b058d1dbe3b7844d1a7d1dbe93486a58eb61d5c940460b8c3e) (q (ReplayFast.packedGroup 6 0x1d36307805b04510f5e03782fd1d62183c1eb8eaa8e9318342f442f98e16101a0ebc687051901be0eb82f900dd0f0e1e1874885f3075417e87ce83af0bf43ae87590bba174c17c86130c0e1b2c0eb47498ece346c5a146078c26011c3ae875918390f0e3ae875b0eb20f0c68d86e1186a30e43038b0887871d645fd83c30c0e2d043718b0287871d6c3ac8cb70dc630b217cc06f0dbe39241e18e471062466442582f88787183402d83c707860ef41da85e90cf619e448a920c8e271d743ac929282630bf43ae8759026101be389805b0f763a1403787490cf2142c71a47499c02284c724406f80de1d34023821f23ae1d223ddc06f0e9a1b7c17e85d30b9615843ea85350f763ae23eac75d0eb631742fc8c5a8f771b7c023821f00b61d643ab83bd076a37ec5099195069639041f18c0f181a10fc956474d85fa39ca037c75b0eb21d5c03785f918ce1b8c634406f8eba1d6403786e318c51d263ae87590e9a17e4037874918c51d363ad87590eae319c63487498dc21ccc603471380f638d403d86df0eba1d6c1e383c3077a0ed4741922d232a39541a58323181617e4604459582ae01622a0c02100c111463dd81e085fb150474186110eba1d641e383bd258618b4216845100f60bf2228c6110b2a1d643ae862d085a0be43a687330c221d24228867b0e2639923a6c4510cea19ec73486790fa9165630887590eba18b421684510cea19e433d86df0b2a01ec23182f91bb21ccc5e488388b2b011c1e383b50b2a118c232824c8b2b18443ac875d0c5a1b7c1de83b508a219ec1a5842d25860f1c10b875b0bba17641fa8191105115063088e8307ae3a22228c61104090f5e02d924a808f011c3088450808f011c02d83d70a17184c2f4420b8c26082c0f64451808e08121ebc3d7008e016c2f484038c1e3a221ebcb051cf61f6c02d85dd160a172c1eb847b0f9e0f8a1ebc451008e1f6c02d875d0eb61d643ab85dd0ba6142c031840325721b0c16e83d70a8210d493e8635232a06445318e27044639222a0cb05078e0f0c004800103922c1a201d2690805142e2ee83c70a15100e2ee83c70806142e285927d000a023a285c75d0eb22c9a201c6df076a0ef42a0834f0fb62c1402384510806142c2ec85d300be018c09284b509660f5c2ca92e509aa469c003927c8b2b17642e9827f018a13548ca8b131635142e50183b500b617742e5847b230605ec3a6827f036a2bec28585951a66355c1628d268e9b172c1da817b00b617741e383c305120bbc0d883e30e9a1654015808c8b2b1d5c2ca8b3f173d16563ab85950c451d362ee85d90ba6172c57044038dbe0ed41de8541069e1144533827f0ba6172c2b087db00b6100c3a683e50f9f212c2ee85d9120e49f23a6c5d30b9615842ee83c7077a1d34070805f025200e45b28003011d1d363ed85d90b960f1c1e184ff05ba1d341eb87cf001200040e48b1a8f9f1d743ac85dd0ba610d493e863503222c6a3a6c7db00b617741e383e300c6212c31cc021011d100e3ed8b0500b61d5c2ee85d90ba6172c23d83e307ce18e427f82dd106e212c5da8b9f086a0be447d84031d5518e631c88f700de1d5c3a682db01be038441b895d14d62ed45b38b9f030614542d1856d0f9e1214574d2850edd299e36f85cb08a20ed41de8541069e01bc02387db160a016c3ad87570bba17640da86c50512299c27f8cbb08f620dc59083e310962c745744a67808e1144144805b0fb61d743ac85dd0ba60f94425843524fa065431a454188a2011c14684510a82011c533828a964f00ec01e8634963b1d743ac85dd0ba610d4703863494cf016c0d883c70786064c58e927c8e53049c01c805e8a831ca471a86df0fb62c1402d85dd0ba6172c1e183b505de38441118a670ace15848c184f50a8211ea394ce3508a22c1436f80470fb6174c2e58a030e520b742b08a6704464b8c8a9491581463902228c451164e3a12228c7331d061f6c17c8009122a1142593c3c3008e1f6c95c83b50e520b9c0cc8a03164e454472f4b27814602746cb46398c721d743ad875717652c8631c875b0bba172c23d883717351aa62fc86a8808f3a0c59387db0eba1d642f3862f0c5a2c8402341db83b63922590c6770cea49a47444047808e0be258bc34703e12c4e02d81b5234920e675d87331d7920de1e383c3077a0ed48f38b131ad120c672887331c991f4e1a081f08e2719e4924425b84b61f4c41888371072433c13d88210e261cda098c62d0bba04c2589c225044634ca3bbc7770fd518e62ca875d0eb61d5c5db863917791f6e7378b13164e39cc22387da8fd3183c92547db8bb217741fa8b050b962c4c23a8b27162e339c03d8b21170e1fa459985d90bba172c59387db0ba608945704b338386461c93e4b27960a39ea591c611085a1062590ca630b2a144258bc75d0eae33542ca8b8d0c722e42589c3bd00f61d743ac86110c5e0f1c316842d042e0644582805b036217642ee83f50fd2298a583c05b0362379c6ff8deb0446298a582c05b0eba1d5c580c60d0cb51966306865895ff195c35045c386121a721d2c1850b861df43b4878f00ee0e9407b4af786d6054257ac57d0acd0a8634282a095d7063c126826503652b961ce817895c334f469f85e095bf1a0c2ae84b295b70a2c1448317056e459a56bc06700c22b56133808e95a3) (ReplayFast.packedGroup 6 0x13345874c15870602547294c138cf60a22607c18d031606dc008802d199130362ed85d519a5302e1e083c50016000c0e44c0984fe0aba603c3070365300e1858303036530062f3836f06e618ca5fdc353065a0baa5fcc23904820d225fbc16723462fd60938bf38b062d925f8ce17058a367a5f7c28906ce0a32282c3010a2a03d403bd2df00ed140628285c70a012fb624485710ef92f86182924e97bf16e40bd41738d0e2f841468173072605e42788bde97c31a1c1cc8a9502f22f7e2d684b497bb147c28b83e497ab17142e8847a97a70844106835297a30e6c2d886bf0d411d161b987449697119420c47f787ce197432f86150fed25fe5a5897f0ce12f3e2fa890707ce14641ff4bcd84d2193c5a58906903717bc40d4bc98be648723b8c61708d6106200cc77100312f1e17081b4978716a423e4bbd87fe0f925dbcbb70896113488f4bb7a24a11248914bb5874216e40bc4bb38b0211e25d5c495011d2ea60c981b0974f11e434d4b9983de07c410181fd172b08dc1a94b918926193c0f681fd040e19ca5c5c2070c612e1e2e2843c970b16ac37f84e09707187c5c0c39f072a07c252ac61f072e29525bdc39b09c12de61ca84e096e7187c20c91fb07c60f9c58dc5a716352dc6103863295cb16cc5724b6995d21c6a5b3c61903d92d8e30f8a7d03da0e44132835296c316345b24b578b122d925aac5170a052d3630884190c5e10943384b4b893a19c25a2c5ef048a06d25a1c613040607ba21dc48f08f510de21d85d1086d2d0628d86a4967f16d42de4aff8b6a2bfa59ec31101c52cde0e381ac966717d40da4afb847218642f78afb146d2c9e2ac88d6964307c41b481ec963b08ec0f646638c3217bc3314b1b8a321c6258bc44b08152c4e416882a961315fc21a4b078c3e2c162fa81f115f706c40f6838f060a299a571c1f114ce07b254ac39901c216cc0bd477988161de402c4a7d8c3e07ba533c26b06d20d4a531c1b1035a178c52ac38f03e10e0e0c3818b0705294e0c381890682049a520c18d030e280a509c3430ac9280e11c805e89f317c427c4a018696049a4e3c6870961247e317863106e6162c22749158c9e124c3388475033a09d42db805e8c9f124c32782690ce1241e2fa83e291f7178c31988f78c5e237e24c8670919b145c460c5af07951dce8bb877322c20f4c00d81a109ae03b415b80e891771a14145484b872616b4092817690731a141444837811e099c0f648358a361a72418c4f70cfe12c2414c3130d491fde2d8839b0d7e13823edc61f03e207b41b4826d04391f56294831502151f3e3e78033006e23023e7c9c7006a224a3e4c5190a4e03a23dfc529020d1eee92586d689f313e41f3479b8ab2106a3b3c67d23f11d762bf858509651d6e136808c808f011c53e4759808e23323abc04711bd1d3602388348e33011c61b4713808e1fda2f0c0470f910f2e02385e086a7011c1e5435186a20eb41a9466d8ce219b4134870b840207b236cc3bd15911b2e0898a008d83185c2f4466188ca107232cc5a5071a4942303c38d0e6d180e004821a8bf716941c683188bbb26bc06789288bb3269c068891e8ba7157409445cb9342295408b8a528a6318741a381ee88071da43cd43d9864e07821ebc4df058a28ea1e3c61d162d0f0e27c82e8877b30bc0888a34876b02ec074438385b6038a17ec55b0835081645d805883b72a2c53880d3126504c63708a9480f700f4047406f8892016e8ea8406808f39e43ae87590bba174c17e80470c261b02023c2fd008e016c758806f0cee3aaa037c04705fa016c758860f0409016e36f82fd008e38f4037875d0eb60ef41da8d0d0bfe17ec72d834b064630ca023c1db1be219840c8813100f6016c21f806f07d2011c10f8b1b0c064ab471a413188061c4c098405b80de0fa402d83e280f70f1c03d806f077a0e0c673800123b50e0e17e875d0eb217742e98635086a01bc0008ce683b7184c1c1406f80de076c36586130261076e303806f80de0bf40ed8eab00de0f5c2ec87190a6209e40ed82fd008e087c1e383b507b2172c385874d078606943df8249048e1b6432c91a3087e36148ec8e488e9b09e4051809b1d7a36dc17286d88e17076c02d875b0eae1b1433f870a8b9701bc1eb85d90e3214c413c81db24ed0f6603783d70bb21c6429882fd00b6174c2e583d88e3309e40ed87590eae0ef41da834b069219f4382855d0e17028c75c45d980de0f5c0ed805b0bd21a047334511887e2dca1ecc0cb0ac10f5e03781db05fa011c02d875b0eae17742e985cb078e0ef41da85e70c1a183c3628249034a4ba41a58ed3078615845018475233229047328a410e32391c1918ae283b70bf4023805b0eb61d643ab85dd0bb2172c1e383bd076a19d41ec86c30d2a076c306860f04920694974834b07ae0f0c7588e6b01463af450183f508ea49ac28843d78ba6172c254856083b719d4102406f85fa011c3ac87570ba6172c1eb870b094a01bc307874d03b619dc96187070e0a078c2b18345014638c20edc3d700de1d3430781da8e9b183c023821f0eba1d643ab862f0c5a07cc20f81dd0f7245f4204852d0e0a19dc741406f80de3a22385c06f0e163a2232cc05b0eba1d5c32c470b87ae1d3475c860f008e087c3ae87590eae19dc961862d0e0e1c140f981e3083e14b4720870b0811))) (q (ReplayFast.packedGroup 6 0x2a341e0817d078a0984246815902760d741b0813502722f045a992e1001e00449108b0282b3062c4b7818d11c6061c546815d02b20e241c2850516fa2f2c007801117c22c0a09dc15b091a098418c83ab026e04ec3c287910e56055c079415b84c205840af815b07561e143c88ac686ab19bc164818b12de06240c688e3030e2a340ed85db0d5a1afc17f82f705f62c0c5e58bc119160d546158765091a1694414818b12de06244fd8187151a05f4348868f183e0ef42ba851316d119be1648187151a076c0c483bb0bbe17541e287550e9e1d446638c2b0eca0ef4377866f0c8e1eea35fc2c90f0e1ab435f818b12de06244fd818d11c6061c54681db0bb60f040be83ab24821e44942877d160600443ec8c1f0e361a923bec2c90f0e1ab435f818d11c6076c645877d091a30aa3c3c187151a06241c683850eca0d545e546ad83120b244fd8187151a0eec2ea835d06ca2f0435683bc8efb062c4b7818913f6061c54685db02fa0eac9208791250a20a438d8c1f0aea144c057831902b603ca38dc68d077a15ec38d46bf831a238c1308c8b18551ac62ed83c10d621a721bec18703120df41c08a7b06aa1d92356c68f0dad138e2ed83c10d390d562ed83c10d661a72164c115127a06340c3817d03120eec2ea818b136222641bf82c9146a1b5c271868f0d1a278c0638a2106aa0bec0588cc3191628c413087d7243e0a4a271c18909c50b260c482c909c728cc0c483c50bbe19cc2fc8a30863f1a0414686bf16b50b2638881db05921c2476242c98e22176c2e683c107660b2435084e10c16185433b870c85930d6c3a88711030e06244d8837f031a226449e81db02fa177c1e2818b0d3e1ab435986b113d6039c06782f71b6a1cec386866f0c3a28c46c8826106420a0c3e382c883b717340c381890766062c36f8c8709c216f42f5831f0d5a1acc35880e703b6138c193893d0f0e044451489eb01b21df23c3c1870316039c53d8abd01a61df69018d9089c7061c0c585d507761b7c23c818d02fa06242ef83c5151a238c61789fb12de30845e587510af60d94286859f05ee0e143398c2b04c2123418c41db8dbe17341d984e10d3e16f42ea83bb08f2061c0be818b0a5e14e4299878710921b2c3a889e5022624840ed8a8b0a1a1df43d584e293cb061c0c580e7031226a44f280cf1b4d1e1e0c3818913ed0c7e64385d507761b7c23c818703120c7c3c389f7823a045c37289b28f0f1b7c2e683b309c21a7c2de818d031224cc3c3892102262244246848713fa19344fb47879092145418085d507761b7c23c86cb0ea214cc297817d0f0d27fe0c68187114609845474933830e0624548811313fd1b2e0c381890d9524860c68187114612342438a8f0c9a2a1a424c1870312062c490811312651e1e41088470d9d0c7e36f85cd0766321c270869f0baa0eec23c818d030e05f42ef83c5031619cc651831f151a238c617896f185a30ac3a883650602145413088490f0e1e4c13d815d02b22b1e395813301e50c7e0c6818702fa0c7418f893d02222b1c56488ad19422b12651c18d02fa06240c589fb146a28cc44c892b14620c7418f8ca18ea20c0428a826104f6212642486ce993f28cc0888ac6991f04442bd8ac8927b061c0c4818b127a04444954c8d8ce630aa645c5df078a19ca643c18703121d942ea83bb0dbe11e464186e1030e2a34642c189021e27ea641c18703121b9c37186d88dc3061c0c486e10d971b2c5494c818d020a3263fc30305dd1ce6192853b25a21ccc39c4c7997ba0f2a63bc263043931d6196828a98df0ffc24e84970c692ef66248bbc98db0c3405e8c6b8a46042a634c2390361319e30c865c98cb160c0a84c6181c216cc0bb4c5f8c3e1062024c04916c1317618786910d49316e136808e98b3186411f81f098ab498c58d8a7898a30b945a247798896089c3bc4c4987ca12441f34c4786ee098c10b4205840a0782622c41b091e107261fc42505f930f630786770e3e1c3261dc44f06da30e614d828a8867012c2bf84328c9319242498670986f0d0453e4c358b721382619c2a30cf61a6a618caf30ab630a62f384b4984f08f4116835298470a2c181828c8eff171c2e4877e919b123c341875d0d06235c46684b2983b130c27584ae9837185c20e4439831a06241dd85df0baa0f14219843887870f040c383b30316038c1e180e4981b30340164ae18bb617342ef85d515c110e621c804a9833135c0724c1789b2136c6d84c15830e062c17280e291cb23947474c0d800a072a604c5db031a177c0c583f500592c3e0c6818700c125e60c6818712db119403048ef9a92156c69448e58ab637323cac187031623920e4c18d030e017a09fc13f02c61e7c3ca40b3831a061c0c4818b1a22002400380b3112621f445281c9015e23ac4b68c0d02522c3c477496d831a061c452818b10fa039447680d11b11072668880071ad902ce68880071ada34440e48007001202ca4afc27f01c502ce4bc896d016602446cc40b38316062449183c1030e0eec07280e3181a25d40598c0912bd25b60c58187126a0624491812712da04446e449798316061c49a8189124604a44bc8b0f822637220e4cd110002001c00481870316339407780111b32039407182b7182a135c67280ef1b32176c1e081890baa0f1470781c9147626dc73680af09ea) (q (ReplayFast.packedGroup 6 0x1b940c5896f0602063447180270ea605f409d8b5304ba00c43a587b303f504ee05680b102fa0ef40c38a8d031a238c013818b12de01c437287530602062409c8e7f187a045c3b2838d0a2a04ec61585a50c4e18a436c8c110af61c742448ae88163009c03880ad0dca1d4c09c8e7f187a0ef40c6818702fa06242ef83c5127a04441ac8301115a045c3b283810bf21c6c05886d91906323c3e8885710c619c4867827b0c6e096439b8a650b42193c55540b1877a02b40be813900e21b940138359127a0c040c68187022222b40c48e7f187a045c3b283810bf21c6c3a986250c4e2a942e5804b00660974690874b064e1ecc0fc402780e202b43728139077a06244fd802706ae0d6c4e58a350c4e17e438d4027804e061c0c480ad13620ef409c8e7f187a045c3b285a513f60dfc03886e5031624ac1808515031a22643a9817d01620974130815d13961c6c36c86290e2e285494284890aee1dba058c75302fa177c1e28283219e1cdc2fc863702c1009e0c38189077a04e473f8c3d015a045c3b289fb00e21b942ef83c5064a320c05880270bf20586338871a82bb06240c6889913f60ef409c825d04c2272c313871a8163062c0c4892b0cf61a243458a2113c6031c0588d6a804f04e430680ad031201c437283c1078a17a42f786010bfe26fc506802703a1045e2e683b3026102b609c8e7f187a0ef42e6818703120ecc05681170dce1d94098c5bd09c2047633a8606815b04e473f8c3d1d0e061c0c480ad135216640c68891077a212403889330a2a1d4c0be853b0a5e04744fa84890ede1e24210411d877a14bc0c38189015a26a42cc818d1122212403889330a2a1d4c09c817d023a21044239285104212344fe86250c521b2c4e2871c823b02b41de884900e224cc1808515027239fc61e85cd030e06241d986cf0d3e17e427089fd0eca189437040ad877a212403889330a2a1d4c09c818d030e05f4089856f114602b436581170a7614cc08e8a850c4a058208ec48900661dbc3c48422822f04e473f8c3d1d0d02b60c3818d077a044c451856f109201c449983010a2a1d4c09c8e7f187a17340be81890bbe0f141d983650e3a215c42e88610bf2433c91a8a8f0d9e19c434f863709c21d9409885970e6e20841c5848714b6193c5434071827239fc61e83bd030e0624148811710920474089856f0dde1d9403886cb0dc20d9438a885d243e1e5c0568a890a260572056c1870d2229b405682fb052501c60c38189077a04e461e8117023a044c37787650b2e1d3c0c688a30ade21240be818b0d1a1a3c0638a8914da144c05782fb00e104761de8117109204e461e818d030e05f40c4818b112226a437785990eca1d3c08e868d0d1e031c4fc89e10ad2144c17d80b100e3360c29d85391ae612f430883551016201467f87930ede01c407b411d830e06244d4838d0b32176c1e086cb0dc215b418e8714822f04e461e83bd0bb60f040c38189022e047437787650dce165c1c0831b13660d6c38b831d90ae433c39a869f0d390c6e0c3818b03122464346868f018e26b44d280b11b050a462ed83c10d3a0ef439584e30e361d5449e81391cfe30f40c6818702fa062418d811106b222b41be82610dde1d9418e8c83064a1a343478ab714de02bc17d8290863b061c0c483bd027230f408886ef0eca0df41ac869f127a05f418e86d9191e1c7442b8863219e09ec39a82f70b3a29ec35c8abc863b061c0c4818b0d1a1a3c0638ab7015e360a18dce7f0d3e0ef439584e30e361d5449e8139187a0f040c6818703120eec1e283b3113226c4377826106fe1d942d2831d0e6a21a44388e05250a1df41ab831b1396081c727477d82fa062438b827b146a0bec34789e2863b061c0c483bd027230f4377876513620dfc49e817d063a320c192868d0d1e28844f182fb01620a42271c13909c639fa38dc187031228c40888ac489c71c6c271472b830e2a3464283bc8e37177c1e286750c0e19c2377c5cd076616f427086af0c1a1f12372c3bd0dca30b236cc3bd030e062436c41eb840e07aa372c1870312327a371c1870316039235fc5f30bd11ac638687090cfa2bfa356c18d030e2aac480804f172d1a962f587c48cdf19fc27984b48ccf11ac60d46078c1a47e22c9c3c50766091c2f7824c8a0b098433344bf8c9217a2201c261091a1fe21dec187031204ac6e443ab8e661aaa1afc61106ab10b420d42c9812a35720edc40300f1057e1fb80b282b7112c11282f8826304c437286e3159504c60988a8c827304e40c381890256375a09cc15b023e04e20adc5df078a19cc0c3815b0272057c49981618bf22a3a0afc161030e056c09c818903b60b240af85930b2e2a2c358876482c3061c0ad85df078a1d540b042c9830e056c0c489a9027221242ed83c10a2614345448a8b0d621d9464589ff05921a743528c5d0d721a345368a710d960d7c05682fb070e1f8a164c187031a228c0c489a90bbe17540178033087a2a120edc187031a228c2ef83c5091a05820afc139030e06240ad89a90ade05f4410876f10c220140af41618ce62a3a0afc139030e06240ad89a90ade21240ed8187031226a41dd85d50fa22a4c36b868d1512057605784be82b7046c09cc2c90bbe0f1409c8c8c82b31694303413983160b244b78355185a1454180866f031227ec0c688e3030e) (ReplayFast.packedGroup 6 0x19cc32f4c83824e31861cc828c98bb080c14d81ef0bce0a2a57fc1bf15fd24ce02f893300c531563438288987f087430981f0987712843384c2185360cac14348718bca0a223e6c7cd10e105462c6815095ff07f461085e315fd30d616d81ac829f02dc0a74c2f868207a2616c68123fd30ae19a834309c130860fe822b03d9307e33c84b298230e5c134835297f719dc34d86950a4a0c3c34e4bed89da042c0714bdf8bca178c20d84b3096a16145e5c5170ef91d2e30a874a978315f428b85a707952ea624e862c8dab1b5429480e901ca0e641744b9786060c2434b43158a520c5434e4b95a20e089c8714b858442089487c4b7da2c229325b4c221044e43f25adc5f10f892d4e02280bf16c112b634184ac805717b401544038eaa100a327c74f0c9d02d630b80b48ad3186c2b444cb8ea2132a3fcc5ef0ff11bbe30c86ee948319fc36548478c3a211a2b6ca410ad9096e3a8825a967f0164296831702aa04ba59ec23b0bde06c241ec4cf18d228dc456838f10792c765c8865a9637007c44c4b078cee4862582c5c70ac52c0e1b48348958b1c7c38248ad8be608e452088ad15892bfe5d48196958b31a411c8ac515c51a26232868895f711941f34adb8e3e48a2565c2bf10c928ce30d8a329593081c563c71f0c5d28ce33b8a3294e319dc53848c18c362302495c61b12552b16171824103692af633a91fe8d7f19d435f4ab78e3e18b2555c61304120cc40f74aa58b6211fa52dc61114b52a4e29c8327044a2a3a548c5e50e3e30f438388fb07621d1a547c73308a12a362f181ed045a23ea545c36d0c5d28ce38f8a3295130e843504a338d361a5c35d8a32950f08941ec49f78e3e27dc61e4a85a2c246aa53dc3f307c129c638f869a94df0afc8d54a6d8ac6009a532c60d040e2c72531c22503c1296e22a8461079610a42a4841a8d8717c43614a358852152424447118e2218ba519c521099928c62e186988b7b16c42de4a29856e039a344c3e30d120f9a510c82d0755285630d841c92f3422c33a90888c0308ec30c86008edb47cc0b2876d10e11a264bc84650d122d2a506c68523e927fe34c829185221a5a4fec353184e0cec0f449fb8c3646da4fcc497179d068616281a0937f300c02346c38d921b0c4df83e693ef1c144fac3950d4127ae2c5843c93cb1a6c34a89e3861e20d236cc6170db11f8e30d8228885f10bc3f144ad87961d5c26284ac93c313cc1f349cb88de11741e548c18abe106a015c471048a206c01588c100c500ae23882451036018c01583e2936310744d88418938b212c03349bf87362cfa4d8c40d120e2c6c1de49a9837a067a4d2c39302ed25be224918c927b0c8c0f049338b6e05da1bac37503dd02d662c823f08d602d23c9c79310c50816226822502ae0812495c55f0839248626084ac922f1dec02c490187de2c52471d10d20ea0c8488e48cd836a0c140d848c184e22262456c2d5036922660d881b5060a074a424c2e50365211e1a181ee9083099c1a94837873a05da405c4db07a5201616681b48ff308ec0da47f78a2e13323f1c43107951f5e2d48af48fa313d41f247cb884e0f2c22a84188f7f145c26a47bb86de0d9c53e45fb82fe17ea3d9c397008d1e6e2eb85028f0f048c3c3442b871e0d4a213c42708551e4623084ef0efd1d663a987588f130e3c1c88b328f0f0dac0a747858dee0db4227477d883a3114460476785a62cf40d947658b8a171c26a47538ba2175c26a474b8e761c1239bc1c703651cb67a48f4b088e3d1a395c44f0c691c7679b8f3506423cba38bc4b10e2e12d238dc39d02f50236133808c8e2f15f426a4703824e159a377c23b16411b9e23b85a90b5e073a10ac215041e0d4a372c09701463ca2370c23b03611b66231841d18aa1062367c2db05111b2e16e82888d7715f42c2841a81db03b400d468f89d612c2346c343064915a62ac8569119a1072345c52d039d134e1a0828a89a3134c2e784d0885710ac1e54689963610720ffc1ff045e07b2331c22315b517ee3a785fa880706142014659871e2fea327c17f0cb118ae3438c3a8c4b17b43fb4601960a2cca265c365099502b61b480ac8bff18543b345f9846e298a2e5cc5b106d165e5838b328b1f1d4435d41eb8c2607aa282c48d0a09073e34384b4839b073c1df81cc8adf184461f456d95f62d122b4c61b0f3514ce11d86628a5f0d0409745158af61f42271c57b0f95122630f841a81630e54058442387323182024c375009110862908c5c877b17d41f3437d874230d21bbc3a117bd0d762fa83e486b70c543df4359872a2e121aac61f03e10c96343828a80871624021431d8b1e1cb218dc52d09ae12d2180c67b122d0bee3098207032e00140f68be105110a4e0d981b5038206fc5ca429186ee0a0e2c3847884b30aa40cb41fb8656309a0fcc5ef046606d20f2c2272356191497c87ac82c317cc17281b482bb19ec34c413d8b02113a09dc263048d04e61b686f3089d045e0cd80f505961f1c3c540b18dfe16ac2de40ad8e0607941a540738be20fd2038c57b0e39009e1de8139031a061c0be8189031639fc61e8071015a1b943a9802701622a344b788e3022e14543b285a502760d841ae813d026a0d945a98bc1185e1a4c3158c1f182201cc5f6413b815a061c0588a8d03120ef409c8e7f187a045c3b2838d00e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7cc0ee81151a8a38cc70b82211bde1ed48b0819f000a06f467641159c6607642e685df08ee0ecc09d8def022a34f215ec0931a45045608a84491cd904560f98187031210e4351860323220be418b8221022a0af2301c6a30316061c3ef81f3001200cc6858d15109a08843da917722c2180a351c1870312275402789aa8873063446782211c1d0af60938dbc82b707646f785cd078206341dd85df078a0ecc23a8249161e10e4109815b1c7639146b48d351a1e351c11388cf00d60014670415b9bde10e410985cd0bbe076423a8b0f078a0ecc12481f3031a062415e815b0d463a547108d4f1a3a112411087f28d47056c1e283b3049206340c48d470d4634c467e82230fe7275401988ce8d470f141d98249031a06240c588d503ba27544aa88cf0f6a00cc8bb91611a163454301c19f181e0fa41e842bd8b9a177c23a818903163a2c70b8ea71a8a113411389d512aa02a40058d7282b730546a0815b1d2907666f7860300160af417381d910b2376c0498d7a8c070af417389e10d06214c15e81d91cc6027c6ed42e78b9a0eec2ea83b30d450af615e8def001607640c383bb078a062c173879501c6002410d86031af6025c75a46038b9a17542f68a0d0e921584142802685cf0af40ec8def05ce36ac2f683bb078a180c3a4867b1b5d0b9e15e8def0016076417385ed08721d2433d8e7e89f31d24301443987760f1421c821a85cf02446bd42bd83b207cc2e683c1031a061c2ef83b31402013409d87f31c8a3884731847b044207743da916115963b2c27c82e71b560af45b588c700a229623f9c5d31bde00242f683bb078a1fcc10d4a018ba62802568c5cd077617541d9834b0ac2009a500c1d9140229b46a480a31a7129b60c6818708e20182500c18d030e0f141d9824900be353a4f0c5cd077617541d98a6c8fe717340c381890baa04a42b087012421174e0c3818907760ecc2e98a008d470d3c2b3802683b307646f7800b078a0ecc31b8249031a061c02f8d23012234943ca80971a9107661e28def077607642f886a30d02182c0ec85f10b9a177c31b804d08f62784381c3b30b9a061c0c483bb0baa15840138129069d1a8e35183c28d5b484410d46a383b217c433e8def07760f14305c5e90c1e180a0ecc5df0c6e0f140ec86710c150f0e2e6818703120eec2ea83b306961c0c01341d991aa17342ef8637009a11ec1e283b3049207cc0c3818b0f2a038c1e182b70d46039426b87f3062e22ec3568ad1068a07648d58e171c3614d471541d98f5a1ebc3db882d03b2392c1d58e4e95a3235456881a30f5a1edc0ec8e3b1c7e14dc6e04ad19c2e386c29b8dbc917717342ea8563068a15823f9c5cd0baa009c45d85608d4706546f7460b8766173431b86a111aa177c026847b078a09246f785db0782061c0c582ef0fe6255452f8b9f16d6033c6d88d8d0d461ccc15f8b9b1b6a3654568860a91ab0f041dd83c5076623523f9c3c107660bbc0c6818708961fcc7568bf116ed235611282271ad11ab60c6818711aa1ab26a3c44708963502536c34914d934fe6918d7312de35ba3a5c67d0e950b261648d3e998306340c38cc09a8711ac12442c9813e0b2269fcd6b0126371269dcd3f1a76356a69fcd3b012e368a69dc09d012235d2660ca5d198234de4658055114933060c68187198134ce2e6818d030e177c02f8061048a11d2380c5cd030e06242ea85630ac21c040934c15982a353c6988223088e0be260ac44902b60be41108e20947b1c042ed85cd030e06241dd83b30316485c1c183490ba6305451e4d2f872a0d3a438c1c1052a21c2695c5af09fd349e2f281a90511348614683b107220fec61a80f903a5347e68681b5073a0d4a68dc2a302b93186343839318c134662d581ce8daf073c65385170b5e140a208c4110dae15142c38ca69a27140c38b4b418d0e3444520842105462d044e34d118d3a20d429084b09a1b06cc13281b49a0b183c47f4625838a08c40d84233846606c413986249a030db467fc4111766330c23c4cf98d421d1c2d881ce8a3b147429184b0817b148c05e487190e206ca5e3c391178d1b2e34086ca99ef14648a74cf384e2023a677cf5b1ebe111c7ac46738ce204743394ceb8a2e161c1e54ce7872e0e441d783ad056a0abc33d828c82eb0e64074817499c70dcc2274cdf81d205da21bc48f086a10dc2c5862e865f0cbc45d4453879e114a66cc2670cbd33562f1862c99a7126421a4841872e2102665c49b086905461368216807f00fc0a84cc984fe329c061812c998f0dc45b24cc586e22d5a661c4c5183d32e61838cb887af06f41f783d688570c0c21548478446067a411c23110451ece18188470f6647da415d29d0e6620aa121c243178d32f633d828a997717940d94cb98a3a4b2a05ec0bd020d14e630e870e85e70bcc82590450a6a410a179c2f30a7614e48644cb785ae0b6c0bb4cb5859a2cda0a9c61f02a628da63ccc7908f932ce30f8335046e07c2658c7bf194d32b630f8b9899570b5c0d64ca78d0e12ca5e5c6bb17952dc63098b70994b15fc20685669947187c0f64ca18546065a64fc4f7191b0b7c075482b8dd621444154c678bd6319a3b3c2cd0ece32344384aff84562bfa63fc1d718fe0c92647c7ed104f209c94e437586ea049a646c2cf19170c340714c878a0213fc28c83e2990b) (ReplayFast.packedGroup 6 0x2282052c1870316038c01a819f01920f040c6818907760f141d984ab1a92295c110806b10ee223c45088c906b22364054810f014a16941c687a102c512ae15b8187031212ac050827f024e3722255c52d0956144604b815b1a4512ae0c4818b0016031c25b84a70ffa45844328d2c8827386c04b84059ac6002c6f243d58c2e17ac8f741c9812e02846ae4033831a061c0c48033114e07245a8803113a507260278053154500de0ee85cd030e06242ea80370ac649942b040379ce21e5405681dd070614b40c385df078a0ecc0c580371c6e072437382471a6a0f5460c840487ab06340c4841f0066012c68741c987660f041dd81dd07060f146b487951c6e061c0c581c883b30fdc16380b28393038c15b80e509ae04ee0c6818700be0764030403783ba0e0c3ca813b0d0e0f141d981c904922c3c01b86550bd10f0e0c6805e82771e540ee80ad070614b42ef83c507661b9c1238d3d0276384c114896e82771e54296818d0312088409d83c30812107c019804b1a290f0e3f687f522c21d8c43291dd05930adc18b81d6827714b4224840b02761fb2160ce1302b7056c8ee422989ae1b8a0eece53033f07741148795030e062c1ea80e305ca061c0c482c1013e373442d809f1b9a09e42e98dcd009a3a6c25285cd031a061c2ef83b309f214b4472855d08ee3a7c27085331d2a067c399862310550b0613c818d030e350450185d3013e37320eec2290f2a182c0c6818703161b8c1ea80e309560774699806100be104c0d585e883bb08a4305827903ba156c160809f1b710776114860b0dc6135c296879503ba0b242888003078514462e685df08ee176c1fa81870312175416380b3005e10d4328809f1b92049c0f18510859317342ef847704f20f141d985d3049a144460480050591194632880b2859309e41e083c503a6000c16441dd84521e540ee82c7000a37ba0eec3d50bde08a43ca85df0dc613dc2ed83f504f21754059802f086a19446f781910dc20772328c18d03121f3c50288e700622d62305c22907660eec13c802709f20d3434183490f2a176c0c681870bbe062c1fa860b01c60b9c01681a92435182e1dd802704f20ecc27c834904520d3446b84f70ca21e542e685df0c1647ec23e83d50d0617bc90d460b84520ecc1dd8279004e13e41a686830692235c27b86510c16486a328c279078206340c383b30316280c481460b84521e5416385df0bb60fd427c85cd08ee0f540c3818b01c606ac660809f1a5113e60c381890251101622487fb231610121eac22904f20f040c383b303161b8c07184f705d10f0e04a8d3e85cf0f040c683c503163032114c0a31ce9086e15b80e2822b17340c381890baa17b43ca811502521c048fa8560822b0b9c42c89e0806f17340c681870bbe11dc328805e806b061c0c583d4806706340c38115006600d401b889f00aa22fa01ac18d030e06244478055111500ce0c38189006a014401989a0822b045401986a2822b06340c488c3006e2252056c21b1bde045405685f3078617342ef8475161e0f141d9824d032206c210dc0ad043608a408a85f31bde0eec1e284f88787045405683c309e617cc6f780050bb62ef21e1c0ad043608a408a85f307760f146f7860b15a108a633f867d15a1086e08a80ad0be637bc16e8228815b37bc08a818d030e062410d80ad05ce002c1e1805f00c2049c0948383043e10fc18b852d109a1c0c8ec80911b211c0e0c38189043602b417381290a5a049c18b8115031a017c10f8d3314da38ec756913b151e3a9a056c0ad0d061fcc08a40ad822a086c6f783c107661c0c69980ad0bea0bac1144703822a1c0c34287f39bde1fcc10d8d3302291fce1dd83c50bea182a10dcdef022a077400583831a76045410d85f503ba37bc1dd83c507661a1c3f981b109f20932426c3c107760f141d98d7323b2359a3f9c1911bdd164e22582252539086e08a81dd070637bc0058d3b1bde077408a85cd0bbe11dc3438383001600142ed83bb0bbe0f141d9800907ee086c301824d058e33042c942c7858e39b2301c5ef0e91164e69280911a4507766f781dd015a174c160c00b059102b608a83c3030e06241d989e1024e04a40568a3c83bb37bc08a83c107660bac0ee85f5045306440d941dd87660f0c0f983c50582087c12685930c2a08a430187f31a4a367c6c88da30892077460b8b8e8fe7026c04e8e5c8c07395c04d8d9a8583176c2e685df08ee0ecc1e082eb1bde045400281b507fa17bc1608603058e3302301c5db0b9a140c2ef847707660f041758d451a4a34e46aa8d4f1a8e49ca160c5cd0bbe11dc1d983c105d6395c6a08e9b1c6e366c74a819f058208945b545118bb6177c1fe82c719822b8221cc3c1078a07421eac2df01c50be62ed83c1031a06242ef83c5031607441fe8ce91126248c00889b6858f0fbc672419f833e3a2c6a38e94833f11242268ea682b7458c4324115822a067c0ad818d030e06241dd83b300be018410f8655087e1944163802702520d248db82e6858f17342ea82c705ce08a42b142c78a5a061c0c48127062e476417c82c70ba50be645d8e3f014638ba0ecc21f0a21067e08a81d91d16385c0cf8d9f1bde002c0488d72833f38ec0f9818d030e017c587821f087e47b409dc187031645dc8b083d50346135c5144115822a35147198e170442)) (q (ReplayFast.packedGroup 6 0x49bc6648806876b0b9427b83b5106118062d4877e8a4717d41de8c490b5207220abc8ab02ae47f20bec0e501d6148c0be45e182ce03920c6cc9f09ee063409281ce8bbf16b42d981ce86eb0cc41ba45db8896323c20544518e660c9c11184508bab03e4072427d857e068c3e0827c838f07140e381ba8ba712c43eb84b4804f009c4df45cd804e21022cbc02719d515a60138c108a23009c5e544f9804e1df2256c02717bd12ae0138cac8873009c3d9442f804e2f02215c0270855109e0138c788827009c68f4405804e10ba1f6c0270c010fae0138a5a87d3009c4fe43d9804e26c21e9c02709590f2e01389ca878b009c2b443c3804e109a1e0c0270f950eee01386d8842b009c10a4293804e0a4a0fdc02703f50ece01386588707009c5cc4353804e2f4a18cc027184d0be60138ae285cf009c5b142c7804e299a160c02716e50af60138596808f009c0234247804e1d5a114c0270e99086e013871883bb009c38941d9804e17820e4c027079506ee0138352837349bc3428345056e234c387418d85be32020c5c04118b506260b68ad6830f03940bec3070215057e3078bc8827713cc54f41378bba27a209ac44725a1045627983bc8227001c21a41118d0e1324152869a821f17c49084027804e37bc00580911ad902ce3069206815b08ec5b34027804e366201bc195055d00d63428343051900ce1a181d6804f077401983e9070600dc1738027006a0774529809319ad00de013803500660774529803719ae02846788795058d00d60ee83831c1e00d4056803303ba009c5298795016502b601a80ac81670fbc6e640ad804e077452984ab1ba500d60078033006a1e5405980ad03ba0e0c21c40b38066009c0ee8a530b9a06340c381890baa062c00a801710e621d40898111110a284c43d40358066009c0ee8a530b9a06340c381890baa062c05980150376005c0dc887310ea044c088888510f60d0c2b28c9f185622242d2838d006a37cc004800b07b100d63a7803302fa0fb41f5810f006a35b2087c137026a0c62059c00f03ba0e0c1e083c503a200cc056c1870312062c05680131236043c49740ad831a061c0c48114806702b40058033016637ca08ac88d021e2272059c0b3015a002c3ca80a11bf102ce0ee80ad0016009c5298db8815b07740568795004e294c05981c91ba502ce01381dd14a602b43ca80b2815b045401981dd004e294c68a8dcd1ade04cc0ee8383015a003c01982f8822b02b40078115005e176c2ef815e822b07740138a531b92009c0ee879514a602ce04981c91ae902b605680331cd902b63ca80ad000639d401381dd14a60722056c1dd004e294c66b80a119e100d60058dee806707741c18033080a024c01a4033845200cc01a82bd0bb60f34056800f006a06340c381890bbe0fdc059806b1126043c45240ad806a024c01b8cd10016336a01bc0031ad900d60ee802714a63722019c1870316086c09d4027806a00cc01385db0bbe076201ac187031200dc09480270f2a00d400383c107760f141d985d3149e024c6ba40359a06028468b4033804e0b041e083bb078a0ecc0008d06804f00dc01383bb076613e41a48383058237941e283b3006a09240c3818b0066038c15b80e509ae0b04536813b1be500d60c383c300670b04696803507a60f141d98383048e17542ef802f086a02b42e6803308ee045423d42c1806e009c0c3818907760ecc20983830581104e0028187031200dc0948035015a0f041e2841308c707440cb4413877600dc01383b30692061c0c5895e87b335bc0998d14850b2b644588013128902965738b2900aa294201ac037004e0f4c0c3818b01c60a1413f82b701ca135c01a83c5076602941c182470bb617340c483bb02520d3c30d841b083a0f6423184fb194e104c585800318161b741638cf51c4a06340c381bd147622d456c8a47009e3502209c5db0782177c2ea84d50d3a33dc17382c7016600bc21e871f0d2d0f6601b802707660eec0c3818907a604a41a7861b083a062c071828501ca02942e685df08fa0f742f443d3806e009c0c3818907760ecc160c1290691029601b8027031a061c0c483bb078a0ecc02f806108d609241c1812917f100de0c68187078a0ecc0ee8383006e029402f8d4300c1029601b80a5094a0b0447782bd857a002c69642c1814a07742098229070600dc25287950ab21a1c2ad83b307760d3c14682b705821444343855b07660eec2ac834f051a0adc1e083c507a637040498d67001637a21e9c22110ca1ec43d68d770f6e0f4c30583d91b91182e1f78cfa8a23029401b855b000a000c6dc80931abd104e0ee80a5070600dc2ac855b07660eec1a78d311c1236f4715841319ba00146f24413864e06340c381890826228c0878890882701ac6858093000e358a160ce3711ca350474f8327058102960c3818b183207741c181870316038c15b80a5000a000c2098de4814b061c0c581dd01c60adc1c183c107760f141d980a5000e00242098e1b012e483a209ce331bf2061c0c481c9024e0c5c28840a583ba0e0c20981870316038c15b81891c6602946668cf1044221940508cd7024e067e18b9178814b061c0ee83c507660e0c1238189014a0c5c093819f0ba70284255c1c9001636e20cfc3c1031a061c0c483bb078a0ecc6a48a57149e0884035888f0222) (q (ReplayFast.packedGroup 6 0x15fc0e485ab0b5a169c01f8c95156a325c38a8857219e1a7434f838c807f1264283857f0392154c2d385ad0aae23bc2e085bf061e19dc36f850f0a26050c38a885f10c21da43ce8435005e138c039814f007e254449d89831106014412e807480e7282c2f480730e5d050e1878c5716be265439783fd029e00a40078a2d028624422bcca71054a0aac53385788c970bd4487457994e20ab415282ab014e2b6c307871f0c5e126433b8695061e1b7c587857f039214a428d86d1096217a454887070226158c1a4842d0c6e17bc334864b18ca2b5c0dd837b072615e40ac85a58aea15cc516415982b212f22bccba10af2325455a8c97165a262c5ae825706c6169417f890e82b3200c40490cf10c21c545608159195d0d2633883b10cda0d22089c57f0abe044a548c60f0e3e18bc1ac864715212c3e53882ab0c1e1c7c31786770d2a0c3c5478c3d072a06ec33486a115fb1abc2f44a6795b6183c38f862f093219dc34a85c714ce1d045474a678b8e171456d860f0e3e18bc24c86770d2a29c418785570b56154c38384350d3a19cc1d8826904160d221efc5f109e60f7a210c2df09ee1082363ca4105ba17cc533442198aa1a1c0e789c708421b1a522c5a70a06173c2b34033806610e4346489d86821f4c44e81ee898f151c26384ae85c70b6c0b3876701c6051c171833703762394118827100bd0b8e05c8286828f051c196812685ab0b8c16a81ba8d270a6414f81ba863f157456f8807068a49bc3498a450e120e6c30a831f19f12bde2d68cde94a70a9465e882b09922c2c063800714a6160c57b4157844e055a065c5f10c3e032a413ca63044a209c3da4af18cfe12d205ec30d01792ba611f81ed0316018a0d2c265072e06941244ae78bea06c2571c00700120aba512c55b05fa105c2f3846108aa12cc25a85310a2e16240e4481983de1c242c58818906f018441b806292d719fc303494392d603644a1489781a2034c53b457982fe060c49c4577830a060444b45718ae215dc2bc8a2495c30ccc38347418e7a1d0434e83bf0ce12b661c4876c95af09cc0e549719de606f483f490f8e9e25c246dc399037522065bf8cde819f243c454888111b60e2c067876c8567065c00582b29293427c459c0a32161004e57e8949002622ca079c0af01e501ee010807a95a31bdc5d9438d871a1cd2565c37116a52b1634382db14ce0a2227ec5c90bae13f220ac61b08291b2629084210b860a22363c1d70d921b1c2f580b0954716a42d68066951f19dc3078ac4923719fc48d4a6d98aa299e52b81d6902715342e485c515e6204c20b4a5b8a9a17242e288a7039e18442d792f28d8b0c042e18d1a8b7b1b2436283950b79295e68681b518061c4a529c4a90246031a527c4f502fa271a0a1c25d02851b7633c86f70db9292e16e926e9487179434c44918922127c03043fd8cfa17a42f883fc947b0f9469583e2945316dc02e871a942713ac08080e881f303e40714a05a4c2468c1b58b648cab03a43ea86c888db11b432a4a03854a304a4fec28913fa0a2a500c2a5197a0a244fec31713c30adc0ad49d38a5a25ba4e5c29718a926fe2d38566835f17cc0e082d5035d26c624d863093430bbc0df81ba92bf0ec416b81d0928f024c04c8f8690e30b344384945852a011a497d1e3162d235634288d4923717c42798903896a1e0625883e7189216a42be8bdd03910ca63c0832881e70bdc06980f28e17184c385442b86ce10aa477c5a9091e0722473c1fd170206ea472c231035922262f5888891b311241e848d58686232614588c90519234e2d985b71861233e097812906d62d8224ac49503912326181835514fa2954023428184fe0a0447f48c78bea06ca461c0950146026c7c3800b200d1dde1c6853c81fb0f942ea80e501fa0ffa00dc77700351f2e27881c88dc7017c37180668a6304a43e5812c80872b7c2ae8531068e010c09648bf83de07b419d8331045606ea45dc4c915bd22c62ac84b2914f073c2888ca6914706340b98c9e91430a3414385e703b207ba44fc2db166522761458c23008d2246342926f0872134a3e0c3a10f811a9e2ce86a683b709cc18281ba8287050c01881da905309cc339882891131cec30a865a85970bd40cd82ca8f07060c2ba80af0f051db62d280550c7e1db2442c3850b46059243dc5d70a360d7423e485b875a0ee412648538b5211ea426c34d06a20e440f648418c5a311c31843a98bca17ac34d8695054e1a721d3c38f058d0e961b681ba81ef0e941d383a900ef01dc07b482b8cf213242584131872a04c2038c36500e120762d08483104120160c0857b15d214523bfc27519b10fde1fb846f0efd1ff62d681788fe705fc24380510faf168c3d347cb872605ea3e0c5b902ed1ece2c284970391062e24d818a8d4f1a9c39a47958f2a1ecc4a580d9128d1ece06780d115e11e56525892f01a6290a229c59b08a51df63aa881c827f167c06c813e8eaf007c047474d89de1e642d680e48e333d745c290e48e270d9c1c881ba8e0717bc402470195fe06ec19d84aa8dcf111c11191d88dc7125467946bb895a311427a83bb08ca118425786bb084d1b860b380e28dbb12a434d46d9837a3e92351c3ef221d19660518fc88cab116c0e4417582ea05e2328c26b0c5d01e600a807885670ee41df82b28c470c34081460b8aba) (ReplayFast.packedGroup 6 0x142409f825d02fe167c0898be316ea2b64602425d84ba269a09fc13f07160e1c353859d0a1221a443592850f5613941d18aa1079e2ac21d1c5730e290e2e569858f136904fe284817f0b3e0e14089816300ea1e7c2ba813f07461d821b1c3630b3e0e2c06c838502c61e8c3d2878d10de1a9c59882cb17490e2e4f3858f17d10d8e4d6858f1575044e3a885730225066e0188201041e0ec433b871f0d2a183c58189c723de066c3578a8e8693173c2eb843485ef0c3c33b81bb08560e5454786cd0d3a173c58242ab8c1e1c3438385ab0ac6173c2e8857f0d3a18b439d825384de19c201fc03f092e2ea20cdc57f0ac6172421a414386de084c10a8339055d044e3b792850e2903ce28480f2808f0e7c02340798c1e1c7c33b826f045206ec38387430e7e19c42eb869c80e7183c38f86770e0e2a3c2bf85ad024a158a036c57f0b4e072201fc52507e900c656d803f151e15fc2968a710e3e183c33b8707062e00c431784990d2a0c3c36f87e900e61a7447781c90d3e1afc2ff8673105217c435b86b50b2216b42a9825304d209d40328079054a0d0c3c3819b01d6050c0898137029e05640c184b9097602bc03a87510e2a215c42e8861219e1e3c410806d11160e3444d406d80da121c07a82ff137105660678159154e013c5c9415980a2014c53040cf91fa033c468414f8fbe21fc43a805510ed04de79e8f411e663cec3738f348227044c25c84bb01a602bc0a78997132a260c441874f026d053e4a1874f029e03643278879090e258a0a7c875128224dc09bc4871009034e09b85d901b2034c48c4143813a041a089c143112e24e406c8964820f3e2c7be8f7b1f061b9c7c2407995b600fc547857f00e6183c38f862f0932072433b869514e20c3c34e85570bfe1c1c1b3834880eb287451f89b313ba27bc1c3876c80e719dc38f86950a4a14a42e38adb007e2a3c2bf860f0e0e00c4252862f14e201cc1528c33068a0ce42b18693085a09cc13a802d001901ce33b871f0d2a1fa401f8a8f14e2183c383836700620c3c571809d0da2146c56d857f0c1e1c7c3178499086a157c1a485ef0daa028c80f403f95b6183c38f862f093219dc34a8a71007e15fc2d581c90da22a442f4403f95b6183c38f862f09320c3c33b8c3d06ce0e540dd8669007e2bf44fb40318c1e19dc01885e8807f171c3a040318c1e1c7c33b869500621c3438386af152100c633b871f0d2a183c3178adb093229c41b38075054a00c429483150d5e17fc547857f007e0722018c03109ae19dc03a84b114e20ab41b3871f0d2a183c3178adb09320c3c36f807307620e5419f83930ce61924547869d0afe171c2b1842d18ca0e3c26b80e70556401a039ca71054a0d9c33b871f0d2a183c3178adb061e06ec334807900e62a3a03cc4990c1e044c1a4407594e20d9c18b86770e3e1a54307862f0062135c56d8499061e1b7c03a857f0dfe1e1c08389c704fe30cc1a28343067206ec334827304d209d40cd8af701ce0bdc0328079200e135c3ca82ab01b2034c34e89310d7e053a03cc4d715ee271c29686770e3e1a54538830f0c1e1b7c0ac85d90556072434e85910aa61afc2f8807906c2250c4b2887912c625a43a784870a1220121b0c0af112d0aae283852505550bde2bf85a90f85066e294835b01d616b40e44159938e2bdc03280e71e7e3e1c81b901d044a254c5b680af13a1041e56d8a710cee1c7c34a860f0c5e01d41b3803109ae0c3c15781070a521b440ac86690bda06ec21582290726039c0cd42ab855603640698937126a246412a89408557176412e859f01a2250c4b0896312d21d3c13dc4831009097653a8a7314fe09562cd84830ea220120cdc4d70962066c12a8f8701263fca12ac4df2255066e81c809920ed05662bf84990c1e002421a855f0691041e56d857f14e20d9c38f860f0c5e12640e483a9007f155c1a4403195b6183c38f862f093219dc34a8a71061e00fc03a852d0afe00c447782470392155c2d585ad0b4e154c38383670f0e1fa434e869f0d7e17fc33988290be21adc129826904ea0d2403283170dbe0d0c0758107028601e40ac80af145e276450c89e9135e0e2c2ee876c82b325644b3894b029f066c38c40799f7e3f147f28fe10dce3f8a018cadb0c1e1c7c31784990cee29c401883b906ce19c438386470bd100c653886770e3e1a54307862f007e01d42f486770e3e1a54368851b0a4a14a42838adb0afe183c317849914e20c3c36f8a910e0e1e1c01881bb0c9210ac3898671072618dc03c8c95192e2d745d08c4b1316287c6388be7156a0d9412a857b029d01e62d2815900f228b45178a0b125227244ec8a1913d226bc1b18255029f120c17b85fa80f306040578977132e26544c1874f0e2a2074430403184a609cc13482750286169403c8c5716be265459c8911145a0bfc00b803106c202bc95e40798ea21c5442e885f10c61e5c3b484bd00f224a44e489bd13b2060c1b182ff04f60e2c5174079815e25dc4a88883129600c42458078828732542bb8c9716ba2cb45d0898b143e1d441b182ff07162ab428a4075861e183c33b8a8f187a0e541b381bb0cd217a4039c6af0d3a171c4fb403f8c1e1c7c33b869514e20c3c2bc8507007e2a3c57e869c807f15e42df85bb0a0e29c415580a715b6183c38f862f093219dc34a830f0dbe)))) (q (q (ReplayFast.packedGroup 6 0x1d41878073008e1a7428385c70bae173c5fd831506de1b7c38680f5085a0d5410b8e0702a20ec401687470c6e17bc4b880ce80e3045c3a8807101e6036443e411792fa02bc62740f390ba217c3c788330a0a25ec62680110fb1033e08380f3116a2c645888b15161a15ec06740f3822e03cc245875100e2201442f88330a0a2cd42cd8b24822f22e445b82551179041e4dc89b7111a26ec4de89c10b36120c0c2811281eb271c2b1926f0736085421a40f3965e2ce45948b470aea033a06cc0af121223f448688eb0b3609ea067c59b0805029e441887310fe21f412a888680eb01cc38f803f14e219dc34a89e3061e1a74307862d006201d4386840d014a271c2f482ab0ca623fc93740a594e200c41b786770e3e1a541878ae3069101d603986770e3e1a54538830f007e1a742e383950d42194c3a440738cee29c438f8695061e00c4307862d007e278c34e85cf0b8e1c1c5478bfb014a01cc18a807507620834100826b04da2c0c01682a5001901d633b8a710e3e1a5418780310c1e18b401f89e30d3a173c2e38707151e0294039836f03760cf403a40a5951e1c7c30786770e0e29c40188695061e157c114820f069101d60ca821680e710b42588562807f1c7c307862d14e200c41b786770d2a0c3c34f86bf0da2056403981bb0e7e1c1c5478317067e0cf42158713072614b42bf88ef0792222401f8563043610140e4883107be085c356849b055a1ad41ad8137020e010604c8f98807f29c433b871f0d2a0c3c018860f0d7e18b4368815900e649fc1b781bb0e7e1c1c19f83c9151e15fc47783930e2610ac19e837b0d3e1b7c2c885a7007e029402080f3019e01d406480a680eb142403a81810aea036407a8ad3177e32fc02a8755090a1f5a07ac74f0e6a21ac43787ab0f4a20842728443090a059456640d997c632445ce87350f9a0b2a067c5090746215c867879f0f8e203439a80f5019e05fc06c8165022613941658443173d033e3a889b5159e033c55940f58ea22f944f880cf17fd03ce1b7830f03760dec07980c901ea0e8c42b90cf0f3e1cd463e8ac3175e01540b240f5975a2b046578ad918f503ce1b780a786b60ab4462404186de0c3c0dd837b014e010455a8c9519262f9c50f817f0ea201c412f82f506ca2ab2053c0a705ea03cc39a8a27174a327464d836505961e340c0877c81e721a443592850f1a0b2c4eb85151745029e5f58a7716da2b645ed404186de0c3c0dd837b01920d6c05382ad042e00bc02080f313ce132c5f440f381b20bd445489ad15762ae413087dc814b02945968aef1492036407a40a581e61cd4434886f250a1e941d18b3915f229440528b2901b22212079cb3b169e2cac5a489c30a121d44067c485100900fe53886770e3e1a54018836f061e183c31686d102b201cc0dd873f151e1c1c19f85a70b22172435f927f079215fc47783930e2610ac1bd869f0dbe00fc06780f501e61cd459d894f169e2cac5a4850d0306066a079c86910d64a143c783a3167201d44a680f315f103d65988a4915ba2b6458f40cf8d3e1b7c12b818301ea003c00b801107fa062c47688e911ea23c40e580ce81eb0bfc12d82af01ea1e2c86787351502045c53542af8a1a144c55a425b85fe096c157838d10d61e3c07a850d0a2631c2157c2ff18fa2e7c5f2850d022d096e17f825b055e01540b287a30f1e1e3407a82cb0a1a144c5f342af93be2efc5d28bbb0ea2144c242878284b70e3456c886b0f1e03d428685131741095e12b8919123a249456c892c84af095c12d895713222b6449c425b830215d412d82f7055e14244cb8ad912b1095e0c08987131225544b1898506ca18ec12b864a85ef12144cd8ad912b50abe089864f133d096e12d893a807f29c433b871f0d2a00c41b7830f0c1e18b4368815900e606ec39f8a8f0a9e1c1c19f85a705ee17c42e4857f0d7e00fc020843484b7250449f893703971214091419b890a044a01fc03114e20dbc33b871f0d2a0c3c0dd860f0e0e0e4c215819503961e5401f802d12e1056621284290392154c39e8a8e826f019412d8137029e05641b180af03360aba12dc06501a60d8412d872d19de04cc7878f0d1e161b9c784436186c2260c91f893686c30d840578c7086c7053c0ac80af1356225402789d4855f268c028888e84b7053c05781588337053c0ac805500a602bc445413f8db23b7a039c6770e3e1a54307807315fa1c1a091c509022501ce33b860f0bd204fc039803104d6098c106820f0cee1c7c34a86d10d3e183c3168a7106de0c3c36f86af0be21adc35a8a8f007e066c2a5812311de04341a28435055e1204053825b192a315c65785a50a1e193a12dc17f0b1e26f45058a1913d2287c51589d9145e0bd428785a3070a18f412d413f80e600c410786770e3e1a54368860f0c5a1b7c3f486af0be21ad4547803f0336152c092812311de10d455f8aa9135e2b0c54d8ac1156a12043aa85a10a1e2012039c6770e3e1a54307862d09ae066c57e8a7100620dbc33b871f0d2a0c3c1068345055e029c56f810d04da09ac13186d10c1e1a7c31686df151e01cc2a5855702460724477821b090204fc12ec6b70bd104fe1b18509027e0ea41c5825d070e1a9c434886d250a1ef41d18aa114d22ac445780530c7e114a1d4c50902fe167c06c811317ae2be43048bfc827f) (q (ReplayFast.packedGroup 6 0x185c20c841b08ae096a25cc4b91695061e0c380ea80a70f9402985e510a645aa187c5e509421a741db830f174d12862f28a4309421a5226ec57f0b0a12ba265c271093600f43ab44bf98c205da25ec6871191023624d808c8977198425cc5e315f512861b98478893f12d425786790ec912362f384b28917096c0e4875d082d0b1e34382c711910b9e2328a24808f20dc02383e2858f0cfc1958335058e0b9a243ccb303750bc6178801511b911ce1dd8472890b20dc0478ad507622a0a241c2c502b510a6208861105ea120c20c406d80da18441f5841880db1844214842500da13e2241c45504b5120688e8733222d11ce279801486ff19e43a4426797620184133863886af2d2c2bf8660865313b40e442478d06072412384f109690b0e8b584f50bca0f9a0b1c221058621940ad82b906ae1ec41bf917d0816101c2cc856b02c614f43d080a3065107fe2fa84b103fe12d2234c5f30cde13cc0ff84b088a7136c4b74443a3a61d8c1c3442f8ab612b2216c09d1f0110ae80981bd1dd9096e2a6825a882310a421281c8880b238c202832706464162202d22b20ad100e16288ab13b61aaa1fec097022e02747bb43f7872e0e3c1d883ad187e07a21fac1bf038206ea1efc36d0d350f3e1528cbc87931dc4333846b0afe2ec403381710ac90ea626c87fa874f009429383fe874b439c4d48efc8747177c4d243a184560cac0dd439f8b5e01821cac48f0869030e0618b5687270cac38581ba871b1a4c17f438b8d0a0a3438687090c2a2f42197c41106e60cba1c4c345100e23042af8acb02590e1e8ee821910c907160e288e4870b0be419a8a36853b0a7463a437b994e075c192812d199233121b2c44d171e298a1b1c44903cd0d8615f832302b50d6e26b89d2829b05342c18cc2846708cc144435987220e9205cc30d0172042a058c0b10dfe0d646338d2e867f0c141858c54855b0ec4156433d885a1dc2091c12305110c56225822523b1037622680dc85ff0cbc41c82f7859a06ea17acc45083610a40e442eb88d2072216ac61123dd0b2e1938826855f06f442342ad84e224ca155c311180d0a160da88cd11320ec4175427b875e074a130c2d50525042630f91fb0212212c51b403f84c200fc7ab4261972a088411290f284bf21340f7425b8a86072212bc6770e91095634b869b0a42170a121c6cb05ba08ce52b828c841f2fb407541cb8396034a100c2e501d507fe2be8bdd0a45072e2e483f683370b64690418b8c322ba20c4c52510f5061618289a08307080c4734181889624ba0bfc6a31df905e62e4818882cb183c564408b8c1e022a0acc3af12bd050e19b8c82827f21c45a041378bde08ca091c30b139901ee24b807a822f02844a341138d0622c2083c613171503de2d48ca481eb0cac62e40f3860a0e9a073c47114f103661b68ad081a7147c3d940cf8b021e12057c5ef0485029e2dc8a88814b18640ff408b8cee27da03cc22b0e1501de5e68ae680370fbc0de801b108901d616d80e880e713f4217407183a607341828b3280a717b41f24049894226c201fc03f1edd011e28c849f039100fe1118f60805b0184239802c806f09d461d40318a5a463a016c45f0391004633b860f0062004413784bf0cee1c7c3078a7100620dbc34a830f002209bc0dd802d073e0e44383402d806229c41b786770e3e1a54187801104de06ec30780370e861c1c19c8079102a17ac34e85cf151e278c19e85c7005900de018801114e20dbc33b871f0d2a0c3c13781bb00f2183c2f486710ba217242eb869d0e7e1ad43838a8f06720cf4016c03706de0ab425882171646158a00bc5ad072604940bc40158b6227d2009c28111fe0e3c17440118e3e183c3168a7100620dbc33b8695061e1b7c01f869d062a278c5fd85d70b8e141c039804700ea0054052842d12560f240248011002e00b408380cf0c6e27dc54486a10dfe01941d88b830736085c0738795055a014c00982850e3a08947be8f1502663fba029cee91dae04cc76e401783b22e0c7034011879200440388183002e182403b80a70116166c241811300a6244a045ca1b01163222029c1830b36044c51c8bb90aea02bc02980f6814f28ac654808b8fb21e4c28a40779216288c64c8c9318e6122c3a8807680e3029c2458071124e26344c7898b13021d5403bc59b100901c624581850c1226644c980d3130900461e48011014e25d44be897712f625cc0c280f2809309b404581bb0742019a008c183079201c402480110bd217bc544407183060f24024801107421f045da82e9110100460088c4d11d6312c6208c4f17122a643aa857b00e100462ba80af002223c46298c6318862e3454e875100e30e2406887f280231d5400888cb11d22294242838900aa23b40c1859b01a21e9a008c25f05fe004452e848d00ed01264498a0f140e282c50880f31411005603a8a710cee1c7c34a830f006201cc023803f0d3a141c2e38bfb13c60c54307862d06de1b7c4e382a5186617a402480d9072a09fc1a28343028607643508cdf02a218dc2f785ed005a033c09f801500e2248c4498a0f140e282c5088a09030603ce24680d38b36048a00ac0e7002a005c07980d31dd503ce00b80af0c12324c77b84dd1de9005603280a7029e005476c40d98e3e183c316803114e20a9402486770bd230cc34a803f13c6) (ReplayFast.packedGroup 6 0xd0440083f718fd131e82f80992045031e3c780c7098e17d42bf9118898f031c15843e5a03e026482c42b18f26002c84f40c78f1e20242fa87d109ea027c063903f000a2ef42e380fd8a4e05d2063c5f5012a031c005857f1fb5031e06380db812a3eaa063c4010bea460c3cf857f09ea31242bb80fd000e131c1f280db086a11b41698bdd183a048406382b1180242ca404c0950136200c402c00b1f01200e04d90008ffb024c3fe478fa1ce41fc04a878f09ea1ff687a882b1f791fde2e3847a87db03f424f413995fe17d430983ed040e142c4bf862f0c62162c09c8b43089d1fce28590b28fc3001477c47df89ea45ac8e58a9f176a005c38347dd865e2a7a3d3d01301223ef21c5c38b1ef6024c7f6438b812202647c9432f901e15741a2832f07151a2e3d3822509ae1a2c2ed478f80161e3a089c3bb0225014e27a80528d7719ec50040fd989203f2156c26505590b0e35d82c28337002c0cd43a1846e0e8217ac61105e90bfe91382fe8397147c0e541898b8e0622300c5a70c0116f605085bc8a9715f42a545058ab614121fec4a507f91f6630f88a68faf183c5634073895201ca121c5f30485030e1b880c28f3b17cc42440138606004a30ec61d10311e3e3ce878e8f9b17b490147c9900222741cb87d2863b1a1c1a084d30a5e049c28584a9063a0dc405f89e505691f1e0488fc08f4f112c3d382c9104d1f0e19b86928f830c94395c36d04a901c6038885b049a098c395407195ce01c41dc826b0e551ef63d183ff0ba21f04573807104d60ee43de47c187fe174442d824d04c61ef62278c6e8f673ce43d5c0911e551ea67ec809120591e9e1d58b130b251e9680680911f6d1e5e16b85f50f461e941458ce30c6a009c0ec8ae687e317d427e84ef09ce2b141f881c90a8e1e5c65347a5859a0cb41d9844f0c6a09ac13181b08f47188490b47a1a16a209c85c479f89ea3124429847b0b8e05a424f873517791e7604d80951ef51e5e2c485308f2b151c6614793a03e02447e3478fa02202447dd41638896058a3c6c55d0efa2b7a3c5c09f207d1e1e3aa8785813240fa3c1c55d15be1dbe3be876e84cf1244133478187e20f823bec0c124c11dbe93085891409099e0b382668b0b16142664219888e08646bb917d22be0c6e18d840a8ec30264382c0931f01005638280150e1919f633e87608edb13d454f476997ea04ba3b0c5f10bd11d5e61e8015151d1d5654f855d063e201c93783450c160e2c18182b50e460cba203c44b080d1d4604c80931e451d3e04f80991e6d1d1e341916b09ea153c258817502fa31ac1d787fc8dbb2c2c41583cf054a1b721adcb0b06b620aa3a1c17d09611cfe7708ee50e7e3b723a0c5ed11e51cfe0b98a4e8e7b46ac9048b168e6b13d42ea472da3260e1a392c685054a280c38f8254823f088408f91cd00b2046408d91d8823f1ed43f6811f23b91a9e30786a6823f047c205471d856e46aa087c67d021d1c6605080931fc11bde1e286f721611c5604e9002808b0114930470ba0b60eec83046fd814602747ff46f78d5e0e2436cc0a3213d1b5605190a08d5f1abc81f46d1812e3f0a35fc0a3012e02747bf46b5889a333c1c3401980321f820c5c46b03161dc2357c4a50d5d086e1f9821a8d5f028485846ad80d61ea2355c15519191a9e3498669158d08663dc87b10446456c10c81a2870f1ec43dc838688e7027c0498f28883b1c7c15a43d38162197a089cb27022613bc273841085e317942ac82f10c36107462283dd08c20f4a178c4e71241044e0898b270d06156430d866f09de0bc42c3870d08e61c12350c23f16cd1a7616782888d37089c2ed4673a0ce17b4837465b8a5a45aa329c4c90021192e0888b0b079e192c1b68bb28c9f089c94e464b82222c2c4158725137d00c65858031105519264e38031194d18fe16b82ad163624ca31ecc69107a133c11c82d305c20be2018c4d7006118ee04e90448c733e6c0488ff28c131a0c2bb45fb8d0a48422c1c4f70b05145634282db0a291776393834e8bb311b409b45c181223e7a2dfc59f0ff516f605180971f2d16ee34085bd051916e61fd834e887310e401a45b5888e079a2d5c67b0a15116e33d874887cb460c27a845b07ca4ad43e483fe8b4b19e4285457f89ea15fa2d1d17f0f59167e296859e88731a141a18439051516862968ca688ef11dc1f2459f89ae073a2cec0e315ca03a22cdc87106a632822ccca210fcd0e36913838c84871a0412145918d2632f21c9c1fb066a0e4a2c1c5f30cfe20c41728af10b061b322c7c68705460c041928255071e036437b872705f60d3a2c1c5ab15ea1bf42f44581907e06ea2bfc6790f021e6223bc47707c515ee1e583e08af31a1c2bbc4f50f0245aa0c2c76515e90566151867b060209540ac82db030a0db414544698cfe11a22bad15f088e4bea2b9c545198515961f78a3a8ac7111c11185228aa7106c62289ea8a9712a43fb4529814602547f3437d86fa196a23bc4e707950ca62d7832908ed05d60ba80e48a470fbc8e189a886ff17bc1bf45158d9e295c912408b951e16d4045451387220922287c3f10391143684a8ffd22d6424a082c51d0209142612986328a0f0ee4127448d891a0bf2282cc2905f90a0e1b6828285d7116417542e78ab60bf420b916d05cd13f634381fe89cb147c28c89c689c7))) (q (ReplayFast.packedGroup 6 0x2c38b860f0d061c7c1ed82b880d301a488d806900e20fc406386830136451c0aa903080d301c41f880c70d0601a406a82fe87b7004c12a42ffa03e055488b42b98d061f7a06ac06900e20fc406384c70d06484436f84a5013e035415f844b044e29bc15c87b10f5a45f497c8407162e19142b5877681ab0f34339876d205901a603883f1018e131c307813b0d064844162809b01220bfc02bc6830896089c06a91ab0a5a1ec43d688d7096600540d3917d25f213bc1ee83db0b2e015c203864300d2107c33284a282ab196c0aa44c7818e04ec2bf84c70b4613d454f882b000a1d1a2d1d01f013e02547fa88bb1f11131e06480c70136024426388bb1f9915fe2bf80c70d0604ec81d84f522d62a7c2a781750a3a002c38b457f8136449a1f8c741018f246c2d180c7027601c4005857f0546001419283f10d371a1c8b58017149d0fc618082a3064a0e3c0cc800b0d0e0bbc1db8b9707e233fa2bfc0710276031c00585a30802014c2bf83f18d0e0fc48189033205a1a6c345853b20361b347f843f182c61a1c04880991fb23e641f886cd8c261f22029c68709ea271c38b87530a3e014c1f045a39236031c2f6813b0d0e1d242d185d986020a8c12a8d010649168e09d80c70bda15e400586870e9215fe817818181223f5a0b1d03101223f7209bcf8901263fd2063c57f02c6031c2f8867f09e601c409b82270cde14b458b81810fda1cc48b0871d0d9904de2f8867f0aee40b2063c57f00e204dc2d18401018e445a2d1c401027615fc09b80710b46031e0aa852d018e170e2f2916a82ab089c58b87790fda05548b091852395168e04a800b1fb104de0b1901f0afe058c038902d206204dc819457f82c617b42bf867f0aee407c2f6857f0cfe15dc27981630b4620ac2dbc0951f01168e2f6857f0cfe058c2bb902e8aff17b40b185a30b6e15fc80f45b7a232168e0b1813b00e2100404a85a3100a17b48c1860d0b6e002c7ee8fdf06c23f0a2dbcb9108d9168e04a813b0a1b002c7eb446d840e002421b810685ff002c7e741638276026c064800b0f2504ee7a7846d216a058c09d82ff0eaa05cc038903f0d0612941e6844b023e00cc7fe850d239614b415b873c82c70bfc3c3813b85fe058c2f8813b0c1240fc2d1809f1ffd168e09d878482c7427c85c807105fe11b423d86830dbe12941e682bf0b46027c81f855d22d614340b190088b470bfc021878a88f7026c84f446d8e820bfa18ec0911f510bfe48d8f4f05fe1a1c038831d0f3e11b485c847b0a5a45ac800850b81223eaa23dd0b50d3642ea236c5ed0877116c85943f19fbe1a2c7e143ed8c960f3c5018a53066e0c1c17741118d0e2c2c088829d17650c7686e82ff0d0e100485980b3063a184c3e48173207e0fb404c900a87db1a1c27a916b01ca271c28e8af50e2e1cd4300431da1b6437c345909885ff427c17f85f1216e15fc40142ffa13e3d3c85b807105fe17b433c809b200245ac29690b521761a6c85c42ff8cf21fcc85d90b906c2424209bc44b044e168c53740d5962e1de43f680d51509031e27a8c492306214c23d85b707d901c606386870f1e17d423484fd0466139c16b85c300e204dc0a082a30d8a0014192869702b21bd42cd8282826f1e3c2fa8071018e11a43cf81370d0e15e48598b070a160bfc798903120361ea4345903285ff01c43c790b3160e17d406386870a1611a43cf81371e9e17d42bc84690f4a15e43d4831d0d160bfa18ec0911f850bfe0488fde80e31e3c06386870bea01c490885792076031c3c782ff001617d4038832f10510bfe03880c70f1e1a1c90c831c85030b3416b82ff03760dcc140431d80e2031c3c785f5065e1762038c0c70f1e17d42bc883d106211b409b878f018e17d42bc8401107a13f434385f504662a5416684ef0af211a418e807107e2241c23d843b17aa124c3cb40718bea13f43438233152a11a4166831d05ae13bc27380710f7a241a038c47b08762f54249807088db04dc3c780c70d0e17d411982cd05ae100423687a30d2b2bfc0dd829b06560c92297c341001614bc07a8bf488db1e3c063846d0bb3208481f446d8f1e031c3438137080217d427e8233152a11a4166831d0f4504de063878f09fa139c34385f50466207409b838d0ae6176209bc5f508b611a4343823309fa139c2e182cd05ae04dc14f87c0826f33fc0dd8695026e13142364581904a160240ec0c70d0e02cc063878f0bea15e440e883d801620e6817883381223f6a40ec81d1063031c3c785f50af240fc04c902e9053024404c8fa0904317d42bc80992075207606386870f1e17d411984690af242cc16682d7104a0ecc3f0cc3903751e3e3c780c70fc213d454f904f21ea1b7440ac0931f791f863c780c70fc20c7c40c47e1902a1f843c780c72032183c3fe809920a92056063878f0fba405404c90508ffb1a1c2ae8a9f068a49bc5e8870e8fbb1f743aa432f8d0e1d5454f9211065d1f8606385ed141a1e3e48d881509ea1e3c3fe904e8f1f031c40a85790bda178c27a89c70d0e45ac3e4878f0b8e1f84007817d024a0a2c15190f49033238480948158b8e1e9a3cfc4c91056139c3cf480d8c321f223e3c7c7202d1e7e3438a03054a28c23c7c0c72116421c7a6908d0d1641ea1fbc6870682134c1fb8c7f06f60a6c5f981428b8f002c83f43f78d0e) (q (ReplayFast.packedGroup 6 0x43415c40b980da002c3d9806d0066015c2fa840f09fa11a417f800b14da0adc26b80992066406c54387b510760eac0498f8e80af015c7b1803300ae02e416181e4817302e402b83c11e8902e63a7805780660eec03680570186032c27a82c30171032e01983bb019640b404d9116819700cc02b80cb01a640c404d911a81a704e4089803301fa404c069901e81fb04e4399803300ae044c07e861f0136439c82c822711562bcc3d6843f1af104e6061903301364472089c03300ae030c30f806d0bea050409c914281fb00cc02b80c3077601b4086811309ea02e60c4800500161e442a180fd02ea17942fa87d50a3a12c408a80b908520a4426a41158c3e328c53e83910a0e2132089c09f0132407a06ac3e10a9a086a02bc057022a03542f8867f0aee044a06ac11501aa015c061803302260b0c827815520b10b0e2ad8189a2da0b0a08ac0d500ae030c01983bb1236043408a809f222e446c87d90e7223a11441a1852d0b85045604f901e81ab015c06a85f5006603f4089c3c11fe1035608680c301aa17d402b80330776027c88b90fb0686447202bc91b00ad035633f84f30be200cc1dd806d022a0d743618c49000a06241ff405781920f0402b80990225015e1e680330776030c06a80c907820bb40c783ed0132026c82683e3058a2da41bb805716dd0fb6061803307762a9406483c1079a0354176818f0132026c1f1d065209a1c2c1628b690e662dda1eec00500d90f0601983bb0ab60b9c21783c118621374257845508c2109a1e0c033085e0b9c2ad84e709de14c42c681c908aa125c1f141138136418a088c6310c5a084409e40d581920354082c03307760fb206ac09901364162061c03301861f8c2ac8b2702260f7420a40c38066186c178924a80a71a1c08240338066128a01aca9f0aba1d5a019c0350066246c89c4033806a00cc2f683c10066014c2f6861902820442029c0350186014c888913b06c24402029c741006701b4061803300161a1c01a913301aa440417d861305461f2402983c3a0d2026481340d58d0e01b401a83c2806700d40618033222244d489d82bf044e29bc39987ad0f5e4be441686a90c8100ce061806d006a00cc06a432f865e178c3fe40338d060f0c0199100878727f4151913681ab030c34f819900da00d4888809b204e035489943c18d0e1d2489942d590e21602061c0c3006a43b4088803506fe44ca0f5c8710d2a0504002862102b2166a061c03500da030c27a90ed000a17d40f583bc822300d489b40c380da00d4813800b017b02447e940bb8e8a3352036cf4f07e201b405d855b0cde42e205dc3c107e2101c03680bb017a0344088900d018612b484d41118782228c80040c3a01a15fc82440bd817a17c416a90b2817b026482440bb80da0fc437b83c121c2228c337900f0ab60264825406d87e2101c37b83c101a21a1c05d855b05ce329c3ec81cf025204bc27384ef00da0cb41e18b57018604444fe909881770f041f883bb01a2101c20180bd0176400205ec6f70d3e11fc05e8099208d100e20383f10dee0f0406886870806156c3ec916b025e427480783170905100e1f886f72096026405d900e81a31a1c0b98c6111a6156c8b5817a817b0b1406481990d0e089c39991ab08061eb426b884f039e271c29686eb062e0a2c25e80bd031e25740688a6a880f41fc1e083f10d0e101c859457fa3960c9c4f0447f954a346423f44c78ab6229a256c3c10d0e0fc430f87c90175103e34385f504660b3425e83a105790f061e08035077642ba05dc0fd0bc6179405d43c18782427a1f6c42f07d90f0620780352196026c80480fd0bc6179421780bb895a15342a184f502ea12c428e80bb04b60f0400684550f010fb62ad82e707b6179c1ec8c4508c20fb2207c40f1e9d128e01a8f68881f246c04d83f1078a103c85d90b901a7089c15f8a6f0f5a1ebc97c882d253a0eac21f84d707c20f9c2f185e5095a1064258854d01a5103e83f85f501fa4002203c611242d0fc601a90ae81fb13d42bb8c490fa2460c2f384610586156c07e825a87db14c42c684270392139c25743db85ce156c0ff9217096613bc20780d3120d0d0e80f84052236460c21f882685ff186c341921684f73434463827b15d50bbe36e83ec830b073c0c289c683d731243fb8bbc83cb027c7a24155a0ea41cc1b0905682771ccc0f240c786fe42ca01ac0c70069047e3a88f2e818f04ec200800b018e014c15180050d360c9201ac11f018e13d441580351ec604de04a8f2a818f00d40638f38823f00d47b840d78132024479240c7806a04ec00587aa80e31a1c18082a3064a0e3c17783b719fe2e5a034c5ed0d0e1d242ec405781ae296201ac91b00d20fc40638683027601c40cc8057026e183c06a803500161ff40aa844b057227f408f82a31ff105560aa8ff6826f01a406387dd00ae04ec0f5800b026d0ae67be80931fdd07ae0b9868309ea45ac07289c7001615142c781578a3a13520aac0931f15015e03483f1018e04ec0ab860f00161ff415c80710276031c034815707e2183c3fe868324220b1402b800b02a900d6346803506860a54177839703d5055e03480c702761f7400582b900e204ec063806907e2002c3ee81568573024404c8fa282af0554225809102ae3e720aac0990b81035634184f522d62a7c2a781750a3a) (ReplayFast.packedGroup 6 0x1aac800410587de3092072d0af01ca42c484f855b114e184485940e581ca42ba07fc6dd0c950396858909f01ca1a1c85980cb0c22228c2fb85e881cb1a1c85990b70c22229c2f485430a9a17dc06a84e90982271a06ac61105d6104420c40cb852240fa05ecf550e663d4a059c2d105323152038c0971f4901b6051802880d30cc45b2812880c32c5c2258225167e298a023c1670dc5010619881e8807b14d42ed4033804a09441f3806102da321a014d0b1004b00f427a8033005200942328afb09720f842f281cb09610096012802900e244da014c005004a42bc01e84f50066119425d80d509710096020803d09ea100403481cf138e0094014860115e900a6012803d09ea01a44e3806d00650096014803d09ea01a40e789c70afa1004020891b004a40fc00582e6804b00f427a80330bc20404012857a805300f403485790bc613d44e381cf08021a1c0238199008200cc125810d0ba62bd406583e102e218048e580e50002001416c80290db601941248269108242ca034c069008e066405980bd080201c482c90a70016034e0498fc680d3011c0cc80b3017a10040388068817b00cc01e891b09ea059c2f08b7f060e0ba41d88397071e019c02f872908ba023a059c033007a246c27a8047033202f400280b281a3088c0ab40b3880202cc85b40bd82ce17845bf80ff003a0ba41cb805e816700f427a80410cf21e6425885d315ea0f842e483a70e9901b60b38bd9149d011e023840100da43d4038c041007a13d401986790f3220ac258860115ea059c0be406d807a13d401985f5077a0d745de846f0b9e2f7429385e12479011e00290b7007a13d433c81ff20fd010601e8033008e13d434184b10c12178c068824b008201b400587170ea6147c33683e108da450a036c041216d011e0688041226e01b40208033007a13d434188d70a5a092c85b804700e2001488c800b0e2e13941f0843f08161fb48b08f07055e4512038c041221101b6020803d09ea2a7c034c09f20e1011e01e84f50d0607fc87a8041807a13d446b85450d0612c4260824700660f2c1f0804112362a7c2c786090bc6127424b8ab7222a00f427a8a9f0066235c2a286830962130412383cb07c218242f1849d092e2adc04f906c808300cc01e84f511ae1a0c2a284b109820f2c12383e1092e18242f1849d156e42ca01ec91b008200f48a4404182721e7c0b1803d806604e40c48041001600f4023806d204e11940348c3080db04e40208189001600f4023806d039e156c05e406d817a01a627784e702721a1c019846500da122c2ad8753194d00f601e82b0808f04e40c480690016011c0cc88390d0e0a8c0388301064a09541c785dc80d3010409c80d101a60f0a020c047033204e40c480090d0e0414020800b01660fdc0d0901b0856089c8168069205d089e8c08317139e40ba0d0c1390312002c02380b3020a1a1c16281a109ae073c113852d0a8e180417882ed087e1c5c27283e085e3102c5be87ec85db271c0e780330546130419283cb0392212c24883e08343011c09c81890082002c17681a100d220ca176c18900160414113421b81263b8a059c13903121004020800b05ce135c059821a85cf073c2c78184816704e40c481050082002c023883300d202cc0d0c1bd0341010609c818901a6002c020821b8e0a3fc2020c091008102ce10d8eee808f04e40c480b3001600143d38047056302f481341eb90e20b5c34a40b3806604e40c486870166002c3d385f510e208cc41183b305ae1f82069c859065d02ce0c4800b01a60624158813908021a1c16180b30132404c2fa823305ae07ac81742c3813240aa158c0330272206441f8871244e06ec2fa8822820b00140c440cb806610e434381cf138e240c2be85e30f92174c2b383e10bbe1504300403d80661a1c232861f18be47ec08284bd0f9215341d1883700ce00f424d80cb15a90a4604c900083430b140d087a90f5e20b404883ab1fbd089e77680911dc5086e04c8eec83cb3f0c048901a818708c41568ae6808f00cc3c884650bea13f40618bcf0ba2011a0c4c139200242dc3cf850a820b1844082417590121e4a065c03308ca187c5a5866106ae1534579843d010620da036c06d01950416019846515e604120abd1651279055618e8ffe8273202415841138d062a7c2ae8adf0c1e1efc3908014820b10643308b23084a153412d848509ce29ea068c03308ca156450a406d8f2a19e4019842f0ab60b9c03684772426307a065c0d1019503f6002907e81a3178c01984650cc20d5c20c82f10a9a20dc24d825b09ce13041f083f30a4a121459184a0819719e4019846515f613bc0238543098a105c2c589e4818717d401986890bce0f6a036c06d120502e6308868880db13bc27380330a1e11da02bc00b1fbd00ce036803300ae1a1c068891b017213d416180ca817303f41e080c301723fe4036800b01720412061c91b0186015c019806d00e218442c788a6820b02447d040fd817201b4082800b01a73fc40488f988173246c019805701a21a1c036810d017213d4065d16b01ca271c005858f0a86055a05cc91b017200cc1dd806d00161ea205cc06d00ae002c01980b90fb20264086858f01263e3205cc06d0186015c05c800b021a09e41e6809907ba032c06983270716024c8c081bd0e7d034e0498f908197))))) (q (q (q (ReplayFast.packedGroup 6 0x192479880bd14820b742f985bb0d223d4205ec649079a10040ce844708fe02f47a984df18fa12a47a88b0b01ff024479340d182fa01d61e68023080201cc0ce844702e201d434180d10eaa40fc0b9821901fe063c7a6822514be046c08c831481ff1d540b982cb1e9d03460b8802300e6032403a86df088e129484f8f4f044a034446b84d706ca463c3af915f0aea0e04190856b0fca14f448b40d18a5a157418a8321207d01d61e68023080201cc0ce844702e201d40c780d10d0e1084324847f029603fc112868b173e0ac4845414b8d0e4234113859f058903fe7a981a11e99034622380d080eb01cc011844702e201d407f814b05b6075c18b90bb0f423d3a0a5c1710046111c03980d081ff13dc0b0879d04020e741ab40d1a13e42ec7a783230f420b9c18a407581a21a1c32482db0d9e075c636831700ea135c1b28f4e81a3111c84f90bb1e9e0c8c15787a080e7008c0b880d100e6052c800407382fa01cc2008755207e0264049900b01fe3de2039c37702fa1b1c3438447079a400485d90b90532137c048903f231e3eac296807282ab09240aa417d88f6400200ac60f0d06235c2598757002a161c3df40d18046111c0b880d10d0e108485c817d05d640fc10c829920fe42ec16d81c506970e3485b42998e6614ec14c42eb80021a1c17582f120fe14b4162417d82fa1d5481f809305cb3eac01890b682fb108485c90bb034241fc125903f02fa23e20d0c44704460b142cf91d081a3008c0b881a1000203443c1903f216642dc32988f881a3427c22384012176034483f836b213e42ec191800102ce0b9485c87330ed614b48d1834b24c1068684f81a1012a027c7d5878d207d068684f8447080242ec068907f03420dae81f85830e7242e2068c32301a21b9c15f852d059242e20d0d09f21760c8c15790b90e661dac29691a324c206841a5c2f106d60d2c2f28bc68747137c8e8439f84f2013a1c3cca716aa073a060c55b096612d428b85030b5e204a039c4b3096a0304261807285e31dbc25942eb8006059c34382db0ece1b3c0eb8bef038a1f0c15a42cb85b637dc0eb84d705950a5e28884b48523156c0b388cf0ede123205fc325017e049a0d0c167234649841b5803906960e4402f417d8d0e0b6c36781d717de0a5c0cd834e82d3113441340518ab61dbc9308c1d095e12cc0a485e709f1008e0b890af004601420a5c0030a150146857900108f609e41e6804f200211ec1e686c70132024481f8fab0ab6001c65381cf14b6130c281402380a2052c0008171084242e4011907f0dee42ec0d08f4f05d605f2011c687158a0b6c21781d7078a0b6c5f7834f072232ac01183fa80a3052c84f809500a1052e0b8814b084242e4343816920fe088c37b90bb03423d3c148800705d640fc3318451018a1682175c55b0ede329a148c1710dee42ec21090b91f560034049903f0ab60bc40e7843f09ae47420b4cac505b610bc81f80931f56280c85b414b82d2427a022c1670ab604a4022814b0a0a105c27582ea82d3027c04a903f1f56156c60e90b305ea05a42788bd9095d089e148908c82e342c40b8822682031a4c60940e381c603ac080801d073e13ea172c2e50f3a008c071435790b6071a113d0b521220c9c85886af044e0d5c1bbc3771de50d5e11383571e9e089422389490486204417690ba86af3bcc1ab83778ac641fa1abc24b12910d0e80380992089089e113832f8d5e42c2113d0af044e0c9e09c90b0863b1bf4851809b200d089e4a48389044e09e41e690bb1e9e113411282ed0486013a183c317079d089e4a48279079a092c02741ff83fe089a17fc6e303610bc60b3806704a200e403e8513024d0bb617691d121710bb685884d921710ba655184bf00cd0b9e29682c8855f0ed415742d18a6e114a165c31706c90b2627b8af0858b111c20587ed22c21b9c16481cc80e701cc28185b302510ac64fe92ad0e8a2e72157c5f30cfe0b9427b865480c31edc3f7806085330c9c3b5424b85c6092a131c09704c50a4635a8f5484c702747bc424b85b6059c5bf8767155d092604a809b1ef1091e19187330ed5089e7d48097214507fe04a80a31f5d073611181a283970f3402741a7889a0b2a0d0c687088620bc226864e83131044271404fa15a0624857909f20fe013c1ea90b909b2058c85b800314063bcc4b882b70ac904161a086ae811b025c7d8404f809e427a02aca531056280c0018cb8809f41fc0d0817d009d01460018faa809f06840e690b10d0e013c81f8f4f0cce150c2a690b3216e035428e809314a63eaa027c3f9009a05cc0279091207e069c779404f809a0fe477983ef037a291c0288523161a087c027845716ce1d6c45a4051837a0fbc026843f00aa014462f8105011a22d20d3c3ef037a47ac08c8a468343185c26390b08313016485740e58142410202cc0590d5e03920bec00311f240fa02cd07f01ca427c02c90b482af025c7d9405980b242b2086c0971f59016602c861f021a1f2202cc05902ae05c60018163812e3eaa0abc3f92122088c0e690b31de618441f782af0a4604143d8843f1aee1064591880b084a400405bcad504a1016602c861f068230dc3e98263049e29541ce9275024e339c05b80e3027302748004059a1220164086c67b216d01667a78223089a1ad41c384d709b2136c0d380592172) (ReplayFast.packedGroup 6 0xaae2fa9204846f19ec902417d85b6231c44f85f5196605f4450859d05560e820dac0a1012e3e620bec1a106820b6c0d9817d036901e62d6817a804f184c2fa834115561f4c0f78079046e009c0dd82cd24e901ee2fa806d0072227c16d873710b601ec20980f880db252403680c7817e031c85b429986b642da030c77b00c10a5e88980971f8d0a468168f81006240ba069c0d320b10a2e04f80951f31092635f824920410a2604b8ee0806b0dfc01a4285885e48142f48611220909ee33b855f125609cc0af808a84e717bc360406da15a01b484f42638ab6098a079c61904762cf43fc80ad01e607c2131c679052e307a12bcbd5065100d60af803481c7183c071422b812a028c7f04227a13e02fc04d801f18a240020a9c003002d007e84f8153003e1e2a0a9c021004a054a0b8c017218505ae0b3812682a7054c8564135953e2b7c2ae81670f0613c4275877d0eb101662f788f28043016401480212166183c02c85f5236e016401090b3160e028c853405980b200840b590c102e2206c09a90c482e343048618017218a090c392416b817e17bc0108059141a02fa09ac615071a1c7c334865080b3098c36c90d121aa17bc12b8020803f091440d805900be007c11340e38e462b8202cc5ef048a0162025c037009501660b3816a80571d248684021865e42c409a824301c6000c171800700b205c421f802100560b8c121822b013a409c818902d0a6a1ccc3b58307201508ae171822a80b30164858422b813a40ca02cc1350486038c1718059048a17bc5a2881b0e060b5c115405980b21c52131c6d904c504d636c8029026a000c07141358db2098c12285ef063a059c09a426380b242fa0f4c5a902f105ce1898309035904d644c805f00fa0bfa091c239026a05cc0f485e30bca28dc0f68b21066a24cc13681bb059a2cdc09181ac83d305cc09a8239099e31a446682d7055a0be40dd85e706560a2c1b781e882e708e416d8c35099e349c2f1830b0709055e049903e81c7038c01480e3005600ce00b81568043008401940e382e6038c12182631fc20254890426381c6090c13140e382e642fc0b980e30e3240fa071c26302e6038c04b809d1f05098e0b980970cb1092604d80911f9505ce02c8b4504923ebc0ff82db02e5092602c81ff168a0b6c131422ba16642dc306822504e209cc1be805e844f206c2f7824511320a14138884281c70b6c0b380e3049508961d98590840317bc235824504021dc210ccfd101224092102c1c50375080603184cb036107661a9863083a70c2c0e981d9056a09cc3eb401782c6009431b8017215906862f185e50f91063e0c785f5057a187c6598c37058208ac0138a2924ea0dd417b418f86820b6c44f88c702fb08dc450416382c642c20b9c091200d00f6112803c82e317d41de8179190d030e8078f311fd62a4c806407b8bea0b6c44f8aeb0f12339c14340398bea0b6c13d889e8067090c2fa868915f611942f389070466146416d842309fe030c4b685a700f6105a010c2430bea1a2457d84650bce241c01982330a32008416d84ff0aaa05b40bc8039025104ee1b9841c826b08e40c785e70fa5046e0af80d080ef17d403b827312fd017602e88ce8233009485640e996fe13dc86340cb804a187c0be8171028903162fa82ab09da0b4c074406980d204ba05bc0b7176102fe85a801782a6008c21c8059002e02fc062903f0132024c7bc8031201502fe1e68017080202fc0ce805902a6008c210847f019605cc81f90bb026a1fc4428853b088e42e439992d902322aca065c4470d0e200415b82db21763d3c85c813b20fd02fe05f80cb018b054c01180590d0e1f2430990b2817f008c00b815300b2108485d80bf207e04d43f888510a7642e496c83170c92024c19280c51f5502fe343834109a6059c61191a3024e02fc2a38cc706e20c64394401782a609e41e68017009d00ee1d7811a802f00ec857805902a6008c3ec82c7097a156c00b80cb186a1d9c1d0403b82a6008c01d90ae831f08e43e4880109a630bc2f182d703b231a20a9c153216905f60a2855b06bd05c63098aab15e6156c17e856f16c204a4469847c82a7054c02c909f012a0b920a9c153215e0164011909f013e40fc21785a5216d054e857805900460f3430f8153028a1e2c84f4153a13e05f404f8045207d05162ad8af305fa311423e85c511a616bc094843d028a127a08dc3bf059e040201dc61f1966046c11c810919461f4c590893308b209b401d808f196a06ea0a5c48923f631145c3847c822716648af4059a16a22cc01190b1213e01648578439217602742da9001022642e202cd0b10272008c459909f08020f340a58f4f089a016446a90bb0c3e090c176821f0fa60cba0a5c0231166427c20083cd00b2046e659815304720b6c2f28ca3186a076414441138d020b7c40086ae81ff100402740df8c3a19dc29c40dd98ee08741aa83b10699034601a8112817b110c39687eb0b7d0146501882b01be294a011d0b500464242022c04500a20a4203ac67900e71304347402382e2008c0398075017a03442238755207e1a0c10c900120fe3d3c11282050b2a0c5c3bd81d70fca0b7406e90b8817b01cc03a802302e2034405e80ff20fe1a1c162859f0d6903fe3248f311ea2132407f40bd817a0894223900121760e8c36390b8817b)) (q (ReplayFast.packedGroup 6 0x7641328435086e1724098865e80370b9c004800b0d0e07341118e811cfa3f6c7909137229200f47b880051e0e06f41f783d7205e0bc40b38bf70a5a151c5f9813d0ee61d0c18b87b50fda135c3df81df0816102400d8a3b0ae207d40fb8445088203c415d42e7839a0634343800b05ce067c0c086070f510b9e0e6818d1079097667f862104ba1a5a11ac45f046906060c0902a85cb131c308914284470a6c63a41cd84460734343907105460bec83642df84d21c4a111c1cd0d0e002c0498fdb05460bec7eb421b87de3c020e6c005039a415c0e6800b05c9073601281cd20ce073416f8eef20e20c0415b819f043641ba0e6c1cd04450b4636486968447002c01280931fa1073616f800b0d0e07340498fdb06020a8c15b86631fb2086e2ff858f07de06f416881ce839b002c10d419f84460c0415182b7064a067c0e642df85be002c3438f9920e20c04151832501220e3c1a78ff106da108412a41d183a2096216fc00b0d0e0b9c0498fdb06020a8c16f82d9064a1cac1a742e780161d82172c0931f8508d611a877f00c90ae615c809101323e52171cee31f020f5c7ee41858596009452281848597329c3b2817c855b009468942ab9962073a055c00501550a261628ada815702ac77e80ab0555099e14482668557002c04a8ee2815702ac88c80950156002c7ed40ab801602ac012829700160094145c0a3142d029e38780a7025502ae0559115001602547eb42218b7a0aaa055c22121f6002c0698297221e02a488b82ad0ac64442054c00b052e19e406987931e32443c7e3896b0e920fe4351842f037a444400c8f6305e2059c3a184d70a96279400d8379015602a4504422180160b8c165809b012a028c1458fd11f023f542ae8783078a2a7c1648f2b1fa6135c1108fdc84a719dc30785e90e3e00441628adb02b6065434b8521099a17442be82530c8e2a3a171c00b0596002c04d809501460a2c7ea8fdf1fa23e0433c81bd06460fbc8c091eb1fb23cac4b581671fba1d0c15f82d189ae28ea165c0951f85099e04a8ee681cf059c073847104cd0b161a485848583028c4f64221857e0882158c4731e850ab630882628513028c14442ab85560254049905c85573f2c04f8f9a8533184420c8425016d0a1604d809f1fe1089e62f8c850932197a0f8c91f0ce2237c2e88ce316e1066e0f8819b03d907a68858efb07ae406a0a4d1a302ce05ac0a485610b4e17540f4422184422bb20ffd1110776445a0fcc1bd07de1ab20e1c3ef003301ac00c88d883730b641a9419b83fa0cec0dd405180a20bba0acc1c302b1063e0128a3c81a70a2c069417d804a0e1a0adc60f156d054e4388694821b0ebc0cd4105804a1b5a07fc0bf02e103960028026811b0084841407b844e009a00fc01f004d0086010802680573d3c03d90b10056009c83f407180063bc2015c02b00e204340158071216e023436a83cf06820392046d0930d761b52038c07b216e01c40468949006604141e7408d80f642dc038894900661aec848407180e242dc03d89490cf61f32038c07100f607fc2f690b708b60234038d0b70db217b422d83cf14060c5c15b815b212d00ae03d90b1005602fc013815302fa185407f80a320fa01c484584d9075225bc3f3852d0a6e20b40dc903c80e301c41e78a03068a0b7c81f82d11ff505f60a9802701fe02fc8468363211617ac4bc87492109054e01580ff02a605f4051818f012e07e41d487e7105a1364050903f017e18544b7852d0372427a0fcd0a921361aec7db418f814240fc4488347215213641d490a50fce004461e87ff096e14b4253417d805603fc0a9817d017d054e051818f02a619ec1428097053207e484e429988920d8c29a872d21350a160a9867b017e072e30c87c90d5d063e051818f012e072c84e90ab03f31aec7dc41cb8cea112429a909f0e5a42420c7cabd017d05f601586150d4903fe01383cd0146013a015c07b2162009c01580a3039602fc30a85ff21ba13641d480a112de1f9c81f852d105a06e4853402b81fe028c01540ff80f64352015c17d017e03fc2f58027005607e430b818e83f3429c34090892132437c86684490a6a1cb2015c0bf01fe17ac03d90a30d0200aa0c7d1ef214d05f607f80bf185a429a0a9d0ab06c642a207fc027079a01ec02790dd21aa0d8c86f40db8cfe47e2063c46723f5030e01280fe80f70094856807b0cf242da03dc07b0186427c06390af013e0a1481f40c78532036a061c279004e01ec012804f0d0e02fc848880d207e42dc1ad88f880f7009403d80bf215902f604d806c80f7009c859896b004a42b4859807b017a427c85b90b920fe0afc04f815b207e0c5c2ae8c3c817b01ec84f90bb21720d8483f407b84f20094027907f007b112434380bc804f009c8588119004e00f2036d007004a400a01ec0c72161009e0368243094a009c036809d200200e616d80af03f2040485b40279e9e42d40a980bf215a42c485a90b900da01ec061802702fa00e404e9005201e00f47fe417d802e20441a283cf013a402a013c0272165030e036807b031e0c9c01c806c80f717d4036807b207e1abc86990d721920264803889f0a2a087c17985db21b101ee03680c302fa01ea061c0c3055a411a061c06d055642441a1806d0bea02744fd80c285570aac33d900b013218ea156c0992011) (q (ReplayFast.packedGroup 6 0x3ec2f04115803604e206ac3cf216d02a600d81d5015642cc08e90b681230ff408b405180a2020e00d909e80a3041c054805080ff03542a182f480e71e5433c807280a3075400d819901560144200839e80a30664028801b1f56020c048900102ae00b600086790f2a059c3a184f109d6072403f802c8107006c7d58093207e003433c801b0f2a0244800807385e2059c2a880730392020c0164107803642da06fc611098d013e00d84010332013a054c0a903aa006c055c023215902a633f860700d342cc00dc0090152045400d800b0332037c30880ab040e328c53e821f062e0e440e8816503ca01a41dd8b5b024a093c1328197051e07a413e80a31fd101a60f2800b022a02a406f80ab0332006c0e882071946087c00281e9118601a411580a30582099c0fc8f2c80d307440b28207000a18440a1829902ce28d45c88069081a041a0f4c09503cb002c08a80a901be02ac0cc801b03a205941038a7d062e328c10f80050c2210040f283bb16b607a2092c207000a29f430886611696050c09284250b9625b20f4d11b03fe447424081f723a60e920f2c00b022a02a406f80ab0332006c0e8816503ca3f1a0b2c20714fa328c0b28a3304d20a9c38941e58332006c08a80a901be02ac0e882071946087c002910f03ca025c78d8eff03f23d920f2c1990036045405480df0156081c6518005028608b455583e9054e065c18883050dc2002c00d8199022a02a406f80ab04920746103800514fa18441e28263109a0ee40e840df83ca1432065c0df0195050e30f8ca304be08b40e840a9801602a47e980090016006c0548143004a07a47e34143801602a47e88235028607a600580a9045d050e0fe80ab0c26081c0f6821f000a02a400581431e223cac0fc8ee28287002c054823503fa02ac08a81e9000a081c30981ed0cf216940f7801b03321a841168a8d0bee1c9c1ac825f054e1b4c34c814301360a4211ac0a90036002c7e3422f81463f520fec0a90a1907de41788550c821ba43328710815302a401280950036002c14b40a9801202a20fac4490fd61fd418d87fa81530254054801b221d07461db81d08153025400d9111012a02a20f4c207002207a414440a9803607940549117088e02ac103861303da001410f85231df902a608a801b03ca00140548efc83d3081c0b2857319a62b6a0f2c0950036445208ac00b03ca3f6a065c61f068e24ac2af83c70aa6052c11e86b080bb081c53e8ca30c3e0f140f4805d022a097c5c88a8a80bb187c02e80ca83d30f14103861f018e06240f485cf15e62aac2278b910c5d01762ad82fd00ba2bca08ad1fb040e328c53e8115019e08b45a641e98c3e081c651825f000a08bc1db87bb08c5037e460892b0abe0d1c1e3865701bd031e2a680c683cb025400d91188157006c0554117822e18e20e6c1bb0cd20762070c0e11fa906f614a869c833f0ce416c922481830bec151867b060232f402386b71a360a0c34b4047854632f4180867b04aa0a0c23c85cf0d89006e06082a3008e19ec269801b0016061c00580c10cf60a8c02384d30369044e08987d303fa0e7438d81bb128a0b3c93a40ed8b8a16b45b280ec831b0a5416f891e830f41ac0498fd48263024c7ed4113868207ba078c3411002308c46d40ed868204b2073c1bb066a0b6414640e1812240a2023c0470036440c00586d0808f030407080090016006c7ea82a30cf600141808cbd071e3f5c04e80a11f023e6401d822306a606ec650826513fa011c79540e1812e002407680c1054619ec00d80e113fa3daa070c0c10036001478180e1054632f418b81bd0122460481480e7227d03b600d912b0182038400d80051e060a8c33d89fd1ed60c0415b83ef037a293451d87b10122135c3ba902901da1782060c0c10016025c7ed40e1812641aa060d14100371a1c00481cd007a006c3e484d30c260a8c8a1403d868a15741bd401b8d0e07341118009004a002c00d803d098e156c30881cf194e296c67f8b570252038406081310d0e044a01ec01b004a03c487f81cd02620a8c1928337062e1e5400286870446002401289fd030e00ec01e8353037632840db8265008e46047b941878016009410c40f18d0e006c0e6822319fe03c4619813081e3006c01280f121fd050e17881670a961d0a098c025225d03c634381cd044600240058b5719fe006c012914306020a8c3ca869709820c940788b9704aa097435c86b302863d9c0e781bb0aa2049411a81c881e31a1c4fe401b8d0e07341118009004a002c00d855b194e296c5ab812901c203c406040e18ab6329c0e784c70c2e1a1c012804501c20c0415587530eba11f420b40f18d0e073411184c70c2233fc2ad81cf01e2044e18082a30d721a5a078c2e50399006e0e6800b003603c48848301000a0a8c15b83250262442c88391011f86443432481130122130426b901b039e04940c3413180161a1c0e682230012006c07891090f2a2d940a182a3064a0c04002825519fe00f401d81e881e3002c00d81cd031a079200dc1cd00360a8c00282e70d0e002400589fd033e03c47b78fd9012240b417881670e8613ac2a586c481e3006c00482a30d0e073419283370f2a001418082e704460094005819904aa0fe467f803d067e00ec1848ca105c6189c0488eed085617f4480403d8c1a06ec1a986691942) (ReplayFast.packedGroup 6 0x2e60bd85c516c9012e85b800b216e006c009911921ea012c294408d8b8e022e04a8fbc80ef02fc0158ffb026a0232017c60f005e19f40178077017200bc03b85c7005e01dc83f802f0bda0314012810f04a624ac2af808a821f00bc03b90f4818b00bc03b8007018a17b40048016818b00bc03b80b98fd243d203bc077004a008400481250c1e057424780b90772084439183330c5e237c32683bb16121c2205cc0250042043c004812b024a05742fa81f1160e004c5b081390abe02e41dd83eb08c204b40e58531018a06fc114413982ba123c01280210bea0d2458483ff031e2ef4057926104ad04ae01280a78016008203bc0250042002c01280210bea48443078009027204fc3198d090e460de437986f1025601dc05381cc8273009446180250042084409285f50272231c0e081e6805f43ac017827b225d00be8948013080200bc093912f0237002c0098127006a084c129404b80b2046a017c02f225600d4897402f809600bc20084a5004244bc097c01115b6002c162404b9e3a001c0258431025e2b7c54f80350f7d04be004802080972b6c00980070012008400f8adf0aba2a7c274814909aa18d43a585890095049e0af801e814f0eb41cc84128027004c30583450542008440f889104f241fc01490988027183c097880724de0c0c44883890d0a0d14053816d02761c1c1cd801301c60dbc0ee826f056a056c162801081c718cc31784991611004e937860f068a1a144038303014e04ec383839b025e008407180130d0a183c07d85e881c7201c9378303042a029c34281270e761a9c07182b4824f0d14403926f0606183c09780a700421a140a181bb06e6049c8f741438606183c1dc82b50e3e049c3e240a78012203c00d81f90c1e04bc40784d1107e201c93783030d0a0d140fd81fd0286489c14092171a0a1814002835307ea140439083790c460fe4053852b0bd2155c0e481ab0cd6012413b41fd901e03e20fdc80f0036204487a41f9949643d20b6c60f100e49bc1818685068a30f438687210e460ad40b6800916c905b61a2812c825f1a141a2831f0aba0524386403d8eaa002401e412780261af438341038052423a077c55102da04ba03cc12d00f2049a072c0bf210103261458296813b009c00580e5004e07f4365809d1db607ec79680ef019221c408181f91ece3dd426f850107de0fe44bb409d813a07ea0fec02705463dc20fdc0271e7207547b841f9804e07dc8a182430bea21c433d82a303f2346c34b8bdd0b0e14fa0fcc8350e5e0d720fbc1f71ee202dc01341f79ed6009c0058f7103d61b920f8c2070c2604fc45f41eb848607a6180815905ae166a0b2c61102c9072e0e588c683cf104c10741cb804e2b9c1cb824d041a0aca0aec9f9120d04fe0e08c03032d03460dd8b970201020e0418f571ee2009c06881eb0601034606881cb026f19e401381e506020a8c09f82d7197a1a5c0ae834f0e4e0a0a05bc00b00363d5c09b80b703aa0ac423980951e4904de005813701a2006c7ab8f6303cb19e418082a318ea0b7416b804702b2166a0eac2db0601034606881cb02be3db2068c1e503aa3cac7b680d101263d120f2cf6d0ca63dc20eac059039702147ab41b58402009a0cfc23903d9060e0048162807300e40c1418983c6082462f91fb0c520f4a057c825015e06ec1698188831b1a140cf81bd06a504e61698138831317bc05783f5036503ae075826d1085061e0c38021055e007a09ac55d15be1e0c09a877d0059060e0c18026830f092c013418398a2007a08ac303191503ae5d88bab108500ce21e8032815b02b408a80ea82f32bfc07a8871090d02b60b1823b015a1bbc0b783551706060c438834c82df058c11d85ef163a14ca0b2caff14ca081c6518a7d028e0d640e08197054e07c20a3c20711ee2dc2075c1470bde02b411d80eb1706060c0d784e081af065c650818c818f02d406b823f0cce11ac06382e900c61f6c0b28189059e284a0b2c1650726082418c835482cb328c0fd8a7c82c7009c4568123003d03ae58e80ea81ab1bec37c86ed01a9055e00d86f6802f005c84341498d0605243a984b282931a0c25988d70eca165a0a3c56d004d050e91382d482730b841a94125804a0014010411f80f6048c013411d8036424208bc2790051045623385551835041e00d90ac81f703ec00d90b1003617940518029213e072c84840fb81f6025c2f785c71f7903ee2f790ee81af08fc62c80d708d6199c1e489c481f3006c87a40eb9946197c137822681af1dc42358667047e1a8437f865f00c618a44ce40d586aa47ec30d870917061ac2019c41b17861062014c01b213e00a406a801b020e00cc50183cf216a0adc18b91688067006c01940d5809e006c2f6843b020d00a600d8029009d00765bf801d09ae2a5c12840b781ae047a039c073001902a60da8186809f013c042c01b0055020e00d8f4e809f013c041405197de0a340758b7f02de0d3a027c051009e006c858801b012e001c7d5404f81520144027801b2162045404280b700360d1435740b781aa058a042c01b215e42c485690b92176079c21f8085016e028404b903f02923eaa05bc0a1012e40fc7d5816704a22ec419680f9059e1732042d0b1215a42e485790bb03ce10fc0508097207e3eac0b3817902920cdc12880b7028e02142eb81bb09f6)))) (q (q (ReplayFast.packedGroup 6 0x44cc08d8f1f1e0a070c7b6407386fe01be005801b0072022c873403d89e2154425a40398052015421080390036075401e90ec8097177c2788742807b006c0ea8fbd007a0754025801b000a3be4151808f064a0c0416c803b0cf2010412a86c507de0db4141834f06a60524650841f09962f840378843010500f601e815a807300a401c806b80820172025c041004a43fc08b90ea805b00b40394029809600a401e806b022e015404381e50f4d021e014806b022e023483f402980d6009425281750016028403d8803005241f2035c08700d6013a043c01b0082021a046c5ef004e0914466881b168a012c1bf80550d8e0b5c112862504d609c4006806300be117c08281210865021e871806b80820dfc882404b8096006c035904f06fe41b2035c06b06fe0b0a035c04b00360264809404b809600aa027c041023a41ea025c04f0095017683f81172121016e2ef8176809f015402d804f20fd016e2f78b451036091431f404f8082045c15c404d81063d8a020c0410032006c015805b017e1a8411f90b30416026c8008095013e3eac089800301d5010600c801b213e006400d8025008203fc05f80552189010600c801b004a42b400c801b216e013430c8019003600ac11f8b210d0e203462c843900aa010402e865f009e02c40e7405d98b20cd430c823f16421a8400c801b04de08740dd81010c4e2e5a027c65f0cba16c42f58b7880830064020801b080240fc21c8687087e174c26b8093231a14ec7dc404d8032006c0158c59066a186411f8b210d0e10e4052820b19fe001c068801900361a1c406903f01263ed2020c0190036016c020802b017e013c026405b8032006c08c404d8032055c00d86a118b208fc05a846b03160da40c4918701b90106083801880670b5c14640318b92175c1564019817a017406480ad0082002400c800515fe02340268087004a00c404a80bd00663f447e98f1107f23b8c079844907de01ac0ce88e8808300c404a80bd1fad00c602e80bd003202b457f8033006202440468613040e00240a3804d008200141bc80870bea2edc1fc9111221e3c640bf87cf00b50106063805d017a02b400c8141044209240b6813d0082078c45f4091a22a017605e80ad0032030406a809100120172063c0c72232035600c80ad15fe0b6c61082930bca039a063d119017a02b400c800900ba0244060c15305ae0cd40eb405d8032048c0568aff01ea017205ec00b015b006401380210472048c00f816102c6184c08f8025024e026c07d40a1817a428202ec00b01d900c6079801980ba00c400c80a320f9017600c81390063006487a867b20fe02b4005809701410066877802521d60174018803321da43d483f85c707de00247de90f11e2e081c3508f57003202540db8ca121cd017607e8ef8806343cc87a803321da017404a80311f79017601280e500ba43d433c90e7015b0a8c269405da1ea0174827803321da00c440a405da0a643d402e809f21d1017602a80931f81013e0c58001018d00ce019804f21e200cc027805d20fd023e33c84c10d32146c258405d8066013c004800b011e02b406081d100b9030630f820703de07b416380d6815b00cc02790ee811f00cc02783c521dd013e30f8163011e0594009804e811f023c09d80ad01aa09ca047c61f02c6060c0bc913d0182042431e842f011d042605b91428183187c0b1804d028a013a047c61f02c6001457f808e806700cc06040cb80160322019c109094a00840b7812b076e0ebc0ae861f0306002c0658165015a052c2a48bf30066175c266817b031e01e40f1813f021e05ca0c7c16f094a0084005861f030605740658165021202b40a585490066175c266812b03821e741698173036505ee252802102de057430f81830196059405681090296152401985d7001604ac2528021035e070425284cd036205ce187914282131294010816f025605e430f804d0c7a067c11c8173011a06542f283c713fe450a047c19f0472064410185f9035a06ec169810912661164047416f894a013c010415d894a00840ae816f0256013a0b7c5f502db0edc169829282bb1294010800900160af430f83d90bea28a4027812b06ea1da40f1813e818341fc09c843901ea43d433d8237054603020adc093209d051e30981468197004c06541498c1a0732020c041033505160128144815b185c0564143813e00a209ec38302c50236309808c827718640b74113803640fa057c0af00710276041809c81e3002c02a8020814302847c940e7837a039a076c52f01da03c42f381128273002c482412da1de002c096412fa09e002c40a412d812e3ef2095c701066212aa093c025221d049601290ea82370094896410f95fe17cc1304107803642ba081cffb00f601b2020c203008103ee80a807b206903161b383de8153028c014408d840e067c0fb408594ba34dc474404f82f2002c069404b850a0f92021c00b015100d63a2813d194d00be00d804f211d004e01a8025005e004c05180c48027004c84f801b005f00d41e6802f020500d601a801300860234873404381f6010c009801b010a012c0838023026a200a07dc03501f6041c87540fb806a03ec08180a321dd040e01a801321cd03ee00d80bf01f61fa485b40c5803642c2025c01b020500d601a827b009500d600981270012012c01a811b025d) (q (ReplayFast.packedGroup 6 0x3c08b80070d0e00442f490f50bde00548a280372292452c83881a7010500a6011800f022e43d200ac1b5017d003e0078041002a438c1bf9108802b0054020800f21c5005600380bf00461b1c02081e92211003e00d819900d6008a003c007003600940208023022e424a003c00f00120494012800f0056001c07f400f804604940078401009a0054014803301e20122019c00f080201340118c55064a004402082d7069e0db434386cf0d8e0954028402980461a1c36786c7001607a402840158046009400a829f0536431200ac125001e100401186c7004a00540f480f1007205c200ac04d00461b1c0088041006a00547038029004e054410b804f04620ec41378c3500b6335403280f7020900a60208e0700461a1c438835300660e4465540158022008c01a86c7009a003c2008029001600545628051804600440c240158046002c34385e30c661d7400a82aa805300a42f780508053009c0088023006a1a1c56282331806013c16b802903b606ec02d863504e201943ae839480a3004401180350d0e178c47d891f0c6619ac3ae8434809f009c0d88c0300510136007840100461a1c0088041006200bc013804d077e0edc19f82cd0202085c40d8a6d18aa00d447d404d80461a1c0078401005e007c63a829f00930094862401f80461a1c0178027007a00c43638025037600a400f8325008a019c02f810504da02042a886e3004e206c0d885e3009211d2022c5df109605f200fc023005e009c0228687007a1b1c13f837b01de151c026881b0362178c00f806304da09d46658630803f008c0088025122a11d400f848f0176271a026c011004600bc01380450d8e09fc0778b7b0d0e00f40188041004a06a470381db04e2018c0268b0108e901360118011004a007c24789c70e8a18d2022c687007a1b1c0eb81c511ca09c437180631096041201ec0310d9e0b6c1258167022a2fbc102402f80461a1c018801110e2088c0f2835307ea06ec0178197186a2b1401a8269258100c619b8032805f004401181e50d0e088c00588710d8e0d4c1fa8197006a0b2c018854701c610d42f18635046615a40d8400f80460044012800f005a42f40f28025229900b606f8022801f003c0129066801f003c01280230d8e42f40f4914c8057008c3438602801f003c011802b0016004402081370261003e3088023114e003c0168099005d00de3088023114e003c01685d70a86153410086c7002207a4002862b090a10342848110805f0094812402d8c22008c01688a6804700040938001004500b603a802c8047008c017911706fe4462017c025008200bc8734023804a010401790e7008218dc0118011006e184400480051dfa3c64020802507f24464351800b04c63f1c1a88405029a416409989f2806f444402086370046001401e80410c6e008c01b8011223a111c012911902fe19e400583d101a61e4c3f282af0fde4be488d840b0b2614b4178804c807b010431b8009004500de02090fa803f17243cd40158012038a008c01f002600dc0af80110ca607a406940118002446400a860f003e1a0c01b8025007a0fe40af8011002621c40059227107e002416580530062016c0dd852d0ab215142a7843508ea12140ec809d011209a410c814f010a086c4b78761019a3fc200ac60f003e00dc0af801100260f14004800b002a034c40b818d019e038a01ec005003d00de00f801b002604ba008c01f0036183c34185e90bde036c00090e721ea004438f82a305a1007e0098041003e40fc83f81432121007e3078bc9003e489c013803d0bde01141dc8037009e349c0e381d3054a42da01bc3c50d0600dc136807d1a121d74665404f8026007c9138027008a08c461a8932808b0d2c00f403d8bf6007a016d0b70a9a003c00084eb008a0f1402080f922321a1c6fb8cb700a100a6118824103750076015833d0045003e2a6807e800300a4000800b012a00947e8800f003a000404a802d0a5a157401e804f00c2001415780571fa63f6402c8fdc80c3006c7de4059888e091a027c0411f8500f604a800f000201647ed402d812a0004007801d00820024016867900b212d417884d7016e3f4c3fd87e51f8601847ec402d812a3f6a007c095001e00947e8801d0ab600a41648045001e0f140208001003602547e18fbd1fbe3cac7ee832302d23f6413986791fb500a6007809b0b6d007613c80d3001f002c000c09f207e000408c40038f2a19e403a8bb1108600f424a40018002087c0018041004600ac85b8b0b105614b42ad84d7005242bc433918c8007025413c815500063ed2000c001001e3bca001c041004600b401540018006026c04a8f79000602540208fa70002013c015878300e60c8c0f087b522ee45840d182b7003a1b82027c00f04f201ec04a80711f49003e13c807b01360104252800f009e01dc036907a809f09e403d804f00560104011800f0136400409a806f22e60adc15f8b7f09ee42e2036c06d04f201ec83f406d813609e4252806d0332061c081406d80de07843da9161013600948408025094a068c15b82bf005603a4036406f81360c8c03790f7012a027c83a8fdf2066002c0c34073803642ea037c01b064642ea02cc00b00b200e40694059801600a433c8073001201bc0578059000a0edc15482af1a221a6434b89ff06f20a0c12c816b036e) (ReplayFast.packedGroup 4 0x14000c00300024452002c007000a1a1c005800303023f5c0ea803d012641e2006c0030301001e001806921e1001685980038046001c006800500061b1c1bf81e9017d001600680550045000e0118015002e003c0118117003a43b40068039000e1a1c020800506020a8c0048ca1064a0c5c00f804b0006020c0fa8763007e0782001c38f008200340118039034a1a1c00880030dc60d3c21180c515ea073a00fc023001e045c3d34017801e008c08b801d21da003401c80070d0e004402081f3002e084c1808211041a2f1418b838f03be0d4c068834f0f7200ec059837922fa011409487c70a5a456200bc00f0046045c00e800d0072005a00ec0110046003c08b800d0d0e09e4020802d005200741c580c303720c0200ec611003a1094318849308310076011800f022e00b41c5800d004601d412d81cf19861f2a00ac00f022e41fa006c023001a003c08b86c721e900360068005216d003600e8015001e008c08b802521ea008c343802f001a0a7400f82cd1395009600a800f0046045c87a802500a2002c85b4029875e0edc1a78c22804b008c343801100820b6c367802517de075c28e830d069e0434085402580461a1c008804105b62fbc2dc81d6803b00a40158041004a00240554015800e010400a80090039005601686110046))) (q (ReplayFast.packedGroup 3 0x247c13a891500c5006e3b480b900f1006668681ad0bc609a448f401785ae32ec01840158006000400d812c80070004001802120fd000e00090b10152000400a80030032006c4a440158002000c00c801b2162000c00c801b002a068435740158006006400d90b70b5642ca001c0012206028c001401185b60a6c143400f85ae0cdc143400d854632f433d83010012090c0f58159194209541b480d9008e186c2a94003a1f6025c00140078002029a002c00100420c04151867b03d6203c16e8c75008d000e002801b00060172002d0e300073f0c07891088003000c0008005000e009c0ea80f10019000e0019142800b) (q (ReplayFast.packedGroup 2 0x1e0ea9142800b000c00a80050012025c00080cb03d6001c7ed40098002002c0648001226200348a040058006005400080430002002c06480090802004c00784010012004c4388353032e0fd41968011000a20f2009c00510e2002c009819503260a6c00b81bb104a006416d827f0036208c11885e30bea) (ReplayFast.packedGroup 0 0x3001600040018015000a03240048007085a025c004c00101c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37907 : (runProg 6 (evenMask 217) (s37907,get4 s37907 0) p37907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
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
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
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
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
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
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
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
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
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
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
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
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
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
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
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
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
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
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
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
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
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
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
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
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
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
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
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
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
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
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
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
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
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
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  intro h9 h50 h52 h66 h98 h116
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s37907 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3704,(R (R (R Z7310 u18 18) u34 34) u98 98),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1125,Z5146,Z1125,Z1125⟩,⟨Z1871,Z5705,Z1871,Z1871⟩,⟨(R u52 (R u50 Z2643 50) 52),(R (R Z6392 u18 18) u58 58),(R u52 (R u50 Z2643 50) 52),(R u52 (R u50 Z2643 50) 52)⟩⟩,⟨⟨Z385,Z4744,(R Z7492 u18 18),Z385⟩,⟨Z1284,Z5257,Z1284,Z1284⟩,⟨Z2030,Z5829,Z2030,Z2030⟩,⟨(R u113 Z2934 113),(R (R (R Z6559 u34 34) u58 58) u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z600,Z4878,(R (R Z7644 u34 34) u98 98),Z600⟩,⟨(R u32 Z1432 32),Z5367,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2239,Z6036,Z2239,Z2239⟩,⟨Z3150,(R (R Z6840 u34 34) u98 98),Z3150,Z3150⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5029,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1576 32),Z5539,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2377 112),Z6228,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3394,(R (R Z7178 u34 34) u98 98),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3762,Z7346,(R u66 Z180 66)⟩,⟨Z1160,Z5173,Z1160,Z1160⟩,⟨(R (R Z1945 u34 34) u54 54),Z5738,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨Z2731,Z6434,Z2731,Z2731⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4770,(R Z7513 u18 18),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1341,Z5275,Z1341,Z1341⟩,⟨(R u112 Z2076 112),Z5854,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3005,Z6600,Z3005,Z3005⟩⟩,⟨⟨Z648,Z4910,Z7698,Z648⟩,⟨Z1483,Z5391,Z1483,Z1483⟩,⟨(R u112 Z2280 112),Z6098,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3192,(R (R (R Z6998 u34 34) u58 58) u98 98),Z3192,Z3192⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5058,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1608 96),Z5566,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2409 48),Z6264,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3462,(R Z7199 u58 58),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z289,Z3859,(R Z7402 u18 18),Z289⟩,⟨Z1191,Z5194,Z1191,Z1191⟩,⟨Z1978,Z5761,Z1978,Z1978⟩,⟨(R (R Z2809 u51 51) u53 53),Z6468,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R u66 Z503 66),Z4803,(R (R Z7534 u18 18) u54 54),(R u66 Z503 66)⟩,⟨Z1376,Z5301,Z1376,Z1376⟩,⟨Z2165,Z5872,Z2165,Z2165⟩,⟨Z3045,(R (R Z6680 u54 54) u58 58),Z3045,Z3045⟩⟩,⟨⟨Z695,Z4935,(R (R (R Z7751 u34 34) u58 58) u98 98),Z695⟩,⟨Z1509,Z5410,Z1509,Z1509⟩,⟨Z2320,Z6134,Z2320,Z2320⟩,⟨Z3251,Z7064,Z3251,Z3251⟩⟩,⟨⟨Z1017,Z5086,Z1017,Z1017⟩,⟨(R u96 Z1653 96),Z5603,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2465 48),Z6302,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3555,Z7223,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3878,Z7440,(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1221 32),Z5228,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2014,Z5783,Z2014,Z2014⟩,⟨Z2838,(R Z6516 u54 54),Z2838,Z2838⟩⟩,⟨⟨Z557,Z4853,(R Z7566 u18 18),Z557⟩,⟨Z1403,Z5335,Z1403,Z1403⟩,⟨Z2211,Z5982,Z2211,Z2211⟩,⟨Z3108,Z6753,Z3108,Z3108⟩⟩,⟨⟨Z740,Z4992,Z740,Z740⟩,⟨(R u32 Z1533 32),Z5502,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2342,(R Z6180 u18 18),Z2342,Z2342⟩,⟨Z3326,(R (R Z7108 u34 34) u98 98),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5116,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5684,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2487 112),Z6344,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3642,Z7258,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3713,(R Z7316 u18 18),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1130,Z5150,Z1130,Z1130⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5713,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u52 Z2647 52),Z6402,(R u52 Z2647 52),(R u52 Z2647 52)⟩⟩,⟨⟨Z401,Z4750,(R (R Z7498 u18 18) u58 58),Z401⟩,⟨(R (R Z1304 u73 73) u81 81),Z5261,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u48 Z2045 48),Z5833,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2978,(R (R Z6568 u34 34) u98 98),Z2978,Z2978⟩⟩,⟨⟨Z616,Z4883,(R (R (R Z7649 u34 34) u58 58) u98 98),Z616⟩,⟨(R u96 Z1446 96),Z5371,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2243 48),(R Z6048 u18 18),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3154,Z6889,Z3154,Z3154⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5035,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1580 32),Z5544,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2387 112),(R Z6238 u18 18),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3403,(R Z7183 u54 54),Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z185,Z3821,(R (R Z7355 u34 34) u98 98),Z185⟩,⟨Z1169,Z5178,Z1169,Z1169⟩,⟨Z1958,Z5742,Z1958,Z1958⟩,⟨Z2776,Z6444,Z2776,Z2776⟩⟩,⟨⟨(R u9 Z460 9),Z4777,(R Z7520 u18 18),(R u9 Z460 9)⟩,⟨Z1351,Z5286,Z1351,Z1351⟩,⟨Z2110,Z5858,Z2110,Z2110⟩,⟨(R (R Z3021 u51 51) u57 57),Z6616,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4915,(R (R Z7733 u34 34) u98 98),(R (R Z666 u69 69) u73 73)⟩,⟨Z1489,Z5395,Z1489,Z1489⟩,⟨(R u112 Z2287 112),Z6110,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3206,Z7042,Z3206,Z3206⟩⟩,⟨⟨Z971,Z5062,Z971,Z971⟩,⟨(R u32 Z1640 32),Z5573,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2429 112),(R Z6276 u54 54),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3498,(R Z7204 u18 18),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z293,Z3864,(R Z7409 u18 18),Z293⟩,⟨Z1196,Z5201,Z1196,Z1196⟩,⟨Z1990,Z5767,Z1990,Z1990⟩,⟨Z2819,(R Z6484 u58 58),Z2819,Z2819⟩⟩,⟨⟨Z512,Z4815,(R Z7539 u18 18),Z512⟩,⟨Z1383,Z5305,Z1383,Z1383⟩,⟨Z2172,Z5954,Z2172,Z2172⟩,⟨Z3049,(R Z6692 u58 58),Z3049,Z3049⟩⟩,⟨⟨Z704,Z4941,(R (R (R Z7766 u34 34) u58 58) u98 98),Z704⟩,⟨Z1513,Z5414,Z1513,Z1513⟩,⟨Z2330,Z6142,Z2330,Z2330⟩,⟨Z3261,Z7074,Z3261,Z3261⟩⟩,⟨⟨Z1036,Z5096,Z1036,Z1036⟩,⟨(R u96 Z1657 96),Z5657,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2474 112),(R (R Z6310 u34 34) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3575,Z7239,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z353,Z3882,(R (R Z7445 u34 34) u98 98),Z353⟩,⟨(R u96 Z1236 96),Z5233,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2018,Z5787,Z2018,Z2018⟩,⟨Z2870,Z6528,Z2870,Z2870⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4860,Z7584,(R (R Z562 u67 67) u73 73)⟩,⟨Z1408,Z5339,Z1408,Z1408⟩,⟨Z2218,Z5994,Z2218,Z2218⟩,⟨(R (R Z3127 u53 53) u57 57),Z6764,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z763,Z5000,Z763,Z763⟩,⟨(R u96 Z1547 96),Z5521,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2349 48),Z6188,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3335,(R (R Z7129 u34 34) u98 98),Z3335,Z3335⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5132,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1818,Z5691,Z1818,Z1818⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R Z6354 u18 18),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3649,Z7276,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3721,Z7321,Z158⟩,⟨Z1139,Z5155,Z1139,Z1139⟩,⟨Z1905,Z5720,Z1905,Z1905⟩,⟨(R u113 Z2713 113),(R (R Z6412 u34 34) u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4757,(R (R (R Z7502 u18 18) u34 34) u98 98),(R u9 (R u1 Z408 1) 9)⟩,⟨(R Z1328 u18 18),Z5265,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R u112 Z2061 112),Z5837,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2988,Z6576,Z2988,Z2988⟩⟩,⟨⟨Z621,Z4892,(R (R Z7689 u34 34) u98 98),Z621⟩,⟨(R u96 Z1456 96),Z5376,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2254 48),(R (R Z6062 u34 34) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3158,(R (R Z6907 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨(R u66 Z921 66),Z5041,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨(R u96 Z1600 96),Z5550,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2401,Z6246,Z2401,Z2401⟩,⟨Z3437,Z7187,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z261,Z3826,(R (R Z7360 u34 34) u98 98),Z261⟩,⟨Z1180,Z5183,Z1180,Z1180⟩,⟨Z1970,Z5746,Z1970,Z1970⟩,⟨(R Z2783 u114 114),Z6452,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z475,Z4785,(R (R (R Z7524 u18 18) u34 34) u98 98),Z475⟩,⟨Z1355,Z5290,Z1355,Z1355⟩,⟨(R (R Z2133 u73 73) u97 97),Z5863,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3031,Z6628,Z3031,Z3031⟩⟩,⟨⟨Z671,Z4923,(R (R Z7741 u34 34) u98 98),Z671⟩,⟨Z1500,Z5402,Z1500,Z1500⟩,⟨Z2308,Z6118,Z2308,Z2308⟩,⟨Z3211,(R Z7054 u18 18),Z3211,Z3211⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5068,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u96 Z1645 96),Z5577,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2433 112),Z6286,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3505,(R (R Z7210 u18 18) u54 54),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z309,Z3870,(R Z7418 u54 54),Z309⟩,⟨Z1200,Z5206,Z1200,Z1200⟩,⟨Z1999,Z5774,Z1999,Z1999⟩,⟨Z2829,Z6492,Z2829,Z2829⟩⟩,⟨⟨Z519,Z4819,(R (R Z7547 u18 18) u54 54),Z519⟩,⟨Z1390,Z5311,Z1390,Z1390⟩,⟨(R Z2186 u98 98),Z5962,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3081,(R Z6704 u58 58),Z3081,Z3081⟩⟩,⟨⟨Z721,Z4960,Z721,Z721⟩,⟨Z1517,Z5422,Z1517,Z1517⟩,⟨Z2334,Z6156,Z2334,Z2334⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7092 u18 18) u58 58),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z1040 u116 116),Z5103,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5661,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2478 112),Z6320,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3613,(R (R Z7248 u34 34) u98 98),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z366,Z3886,(R (R (R Z7450 u34 34) u58 58) u98 98),Z366⟩,⟨(R u96 Z1244 96),Z5247,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2022,Z5817,Z2022,Z2022⟩,⟨(R Z2891 u116 116),(R (R Z6538 u34 34) u98 98),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z580,Z4864,(R (R (R Z7592 u34 34) u54 54) u98 98),Z580⟩,⟨Z1412,Z5357,Z1412,Z1412⟩,⟨Z2228,Z6002,Z2228,Z2228⟩,⟨Z3137,(R Z6793 u18 18),Z3137,Z3137⟩⟩,⟨⟨Z768,Z5011,Z768,Z768⟩,⟨(R u96 Z1557 96),Z5528,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2359 48),Z6200,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3351,(R (R (R Z7134 u34 34) u58 58) u98 98),Z3351,Z3351⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5137,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1851,Z5695,Z1851,Z1851⟩,⟨(R u113 Z2615 113),(R (R (R Z6364 u18 18) u34 34) u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3666,(R (R Z7297 u34 34) u98 98),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3758,(R Z7329 u58 58),(R (R Z164 u2 2) u3 3)⟩,⟨Z1143,Z5166,Z1143,Z1143⟩,⟨(R (R Z1920 u69 69) u97 97),Z5729,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2720 113),Z6420,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4763,(R (R Z7509 u18 18) u58 58),(R u9 (R u1 Z417 1) 9)⟩,⟨Z1337,Z5270,Z1337,Z1337⟩,⟨(R u112 Z2070 112),Z5848,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2996 u114 114),(R Z6592 u58 58),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u9 Z630 9),Z4904,(R (R (R Z7694 u34 34) u58 58) u98 98),(R u9 Z630 9)⟩,⟨Z1473,Z5380,Z1473,Z1473⟩,⟨(R u112 Z2273 112),Z6076,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3181 u58 58),(R (R Z6982 u34 34) u98 98),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z936,Z5052,Z936,Z936⟩,⟨(R u96 Z1604 96),Z5562,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2405 48),(R (R Z6254 u34 34) u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3454,(R (R Z7192 u34 34) u98 98),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3832,Z7381,(R u66 Z284 66)⟩,⟨Z1186,Z5188,Z1186,Z1186⟩,⟨Z1974,Z5750,Z1974,Z1974⟩,⟨Z2795,Z6460,Z2795,Z2795⟩⟩,⟨⟨(R u66 Z499 66),Z4793,(R (R (R Z7529 u18 18) u34 34) u98 98),(R u66 Z499 66)⟩,⟨Z1362,Z5294,Z1362,Z1362⟩,⟨Z2140,Z5867,Z2140,Z2140⟩,⟨Z3035,(R Z6644 u58 58),Z3035,Z3035⟩⟩,⟨⟨Z679,Z4930,(R (R Z7746 u34 34) u98 98),Z679⟩,⟨Z1505,Z5406,Z1505,Z1505⟩,⟨Z2314,Z6126,Z2314,Z2314⟩,⟨Z3236,(R (R Z7058 u34 34) u98 98),Z3236,Z3236⟩⟩,⟨⟨Z995,Z5080,Z995,Z995⟩,⟨(R u96 Z1649 96),Z5582,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2437 112),(R Z6294 u18 18),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3524,(R Z7214 u18 18),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3874,(R (R Z7434 u34 34) u98 98),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1209 32),Z5223,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2007,Z5778,Z2007,Z2007⟩,⟨Z2834,Z6500,Z2834,Z2834⟩⟩,⟨⟨Z531,Z4825,(R Z7551 u18 18),Z531⟩,⟨Z1398,Z5330,Z1398,Z1398⟩,⟨Z2203,Z5972,Z2203,Z2203⟩,⟨Z3101,(R Z6734 u18 18),Z3101,Z3101⟩⟩,⟨⟨Z736,Z4973,Z736,Z736⟩,⟨(R u32 Z1522 32),Z5464,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2338,Z6168,Z2338,Z2338⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7098,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5109,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1797,Z5671,Z1797,Z1797⟩,⟨(R u112 Z2482 112),(R Z6332 u54 54),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3617,(R (R Z7253 u34 34) u98 98),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z379,Z4739,(R (R Z7480 u54 54) u58 58),Z379⟩,⟨Z1254,Z5252,Z1254,Z1254⟩,⟨Z2026,Z5825,Z2026,Z2026⟩,⟨(R u113 Z2927 113),(R (R (R Z6552 u34 34) u54 54) u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z593,Z4868,Z7614,Z593⟩,⟨(R u32 Z1420 32),Z5361,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2235,Z6024,Z2235,Z2235⟩,⟨Z3143,(R (R Z6808 u34 34) u98 98),Z3143,Z3143⟩⟩,⟨⟨Z774,Z5016,Z774,Z774⟩,⟨(R u96 Z1561 96),Z5534,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2363 48),(R Z6216 u54 54),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3384,(R Z7174 u18 18),Z3384,Z3384⟩⟩,⟨⟨(R Z1119 u54 54),Z5141,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R (R Z1867 u98 98) u116 116),Z5700,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u52 (R u50 Z2639 50) 52),(R Z6374 u18 18),(R u52 (R u50 Z2639 50) 52),(R u52 (R u50 Z2639 50) 52)⟩,⟨Z3680,(R Z7304 u58 58),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3707,(R Z7311 u18 18),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1126,Z5147,Z1126,Z1126⟩,⟨Z1873,Z5706,Z1873,Z1873⟩,⟨(R u52 (R u50 Z2644 50) 52),(R Z6396 u18 18),(R u52 (R u50 Z2644 50) 52),(R u52 (R u50 Z2644 50) 52)⟩⟩,⟨⟨Z386,Z4745,(R Z7494 u18 18),Z386⟩,⟨Z1287,Z5258,Z1287,Z1287⟩,⟨(R u48 Z2035 48),Z5830,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2936 113),(R (R (R Z6560 u34 34) u58 58) u98 98),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z612,Z4879,(R (R Z7645 u34 34) u98 98),Z612⟩,⟨(R u96 Z1440 96),Z5368,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2240,Z6042,Z2240,Z2240⟩,⟨Z3151,(R (R Z6841 u34 34) u98 98),Z3151,Z3151⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5030,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1577 32),Z5540,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2378 112),Z6230,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3395,Z7179,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3763,(R Z7348 u54 54),(R u66 Z181 66)⟩,⟨Z1161,Z5174,Z1161,Z1161⟩,⟨(R Z1948 u54 54),Z5739,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2770,Z6436,Z2770,Z2770⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z4773,(R Z7515 u18 18),(R u9 (R u1 Z426 1) 9)⟩,⟨Z1342,Z5277,Z1342,Z1342⟩,⟨Z2079,Z5855,Z2079,Z2079⟩,⟨Z3006,Z6604,Z3006,Z3006⟩⟩,⟨⟨Z654,Z4911,Z7701,Z654⟩,⟨Z1484,Z5392,Z1484,Z1484⟩,⟨(R u112 Z2281 112),Z6102,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3193,Z7037,Z3193,Z3193⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5059,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1635 32),Z5570,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2410 48),Z6266,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3463,Z7200,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3860,(R Z7403 u18 18),(R u66 Z290 66)⟩,⟨Z1192,Z5196,Z1192,Z1192⟩,⟨Z1984,Z5764,Z1984,Z1984⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6476 u54 54),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z504,Z4805,(R Z7535 u18 18),Z504⟩,⟨Z1378,Z5302,Z1378,Z1378⟩,⟨Z2166,Z5887,Z2166,Z2166⟩,⟨Z3046,(R Z6684 u54 54),Z3046,Z3046⟩⟩,⟨⟨Z697,Z4936,(R (R (R (R Z7760 u34 34) u54 54) u58 58) u98 98),Z697⟩,⟨Z1510,Z5411,Z1510,Z1510⟩,⟨Z2326,Z6136,Z2326,Z2326⟩,⟨Z3252,Z7071,Z3252,Z3252⟩⟩,⟨⟨Z1018,Z5087,Z1018,Z1018⟩,⟨(R u96 Z1654 96),Z5616,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2471 48),Z6304,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3564,(R (R Z7228 u34 34) u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3879,Z7442,(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1229 96),Z5229,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2015,Z5784,Z2015,Z2015⟩,⟨Z2839,Z6518,Z2839,Z2839⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4854,(R (R Z7568 u34 34) u98 98),(R (R Z559 u67 67) u73 73)⟩,⟨Z1404,Z5336,Z1404,Z1404⟩,⟨Z2212,Z5988,Z2212,Z2212⟩,⟨Z3109,(R (R Z6754 u34 34) u98 98),Z3109,Z3109⟩⟩,⟨⟨Z747,Z4994,Z747,Z747⟩,⟨(R u32 Z1534 32),Z5505,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2343,Z6182,Z2343,Z2343⟩,⟨Z3328,(R (R Z7118 u34 34) u98 98),Z3328,Z3328⟩⟩,⟨⟨Z1070,Z5122,Z1070,Z1070⟩,⟨(R (R Z1814 u67 67) u97 97),Z5685,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 Z2511 113),Z6348,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3644,Z7265,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3715,(R (R Z7317 u18 18) u58 58),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1131,Z5151,Z1131,Z1131⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5714,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u52 Z2648 52),Z6404,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z403,Z4751,(R Z7499 u18 18),Z403⟩,⟨(R (R Z1305 u73 73) u81 81),Z5262,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u48 Z2048 48),Z5834,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2979,Z6570,Z2979,Z2979⟩⟩,⟨⟨Z617,Z4885,(R (R Z7650 u34 34) u98 98),Z617⟩,⟨(R u96 Z1450 96),Z5372,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2247 48),Z6050,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3155,Z6892,Z3155,Z3155⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5036,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1581 32),Z5545,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2388 112),(R Z6240 u18 18),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3432,Z7184,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z186,Z3822,(R (R (R Z7357 u34 34) u54 54) u98 98),Z186⟩,⟨Z1175,Z5179,Z1175,Z1175⟩,⟨Z1959,Z5743,Z1959,Z1959⟩,⟨Z2780,Z6446,Z2780,Z2780⟩⟩,⟨⟨(R u9 Z463 9),Z4778,(R Z7521 u18 18),(R u9 Z463 9)⟩,⟨Z1352,Z5287,Z1352,Z1352⟩,⟨Z2121,Z5859,Z2121,Z2121⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6620 u58 58),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4916,(R (R Z7734 u34 34) u98 98),(R Z668 u69 69)⟩,⟨Z1497,Z5396,Z1497,Z1497⟩,⟨Z2292,Z6112,Z2292,Z2292⟩,⟨Z3207,(R (R Z7043 u34 34) u98 98),Z3207,Z3207⟩⟩,⟨⟨Z980,Z5065,Z980,Z980⟩,⟨(R u32 Z1642 32),Z5574,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2430 112),Z6278,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3500,(R (R (R Z7205 u18 18) u34 34) u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3866,(R Z7410 u18 18),(R Z297 u69 69)⟩,⟨Z1197,Z5202,Z1197,Z1197⟩,⟨Z1993,Z5768,Z1993,Z1993⟩,⟨Z2820,Z6486,Z2820,Z2820⟩⟩,⟨⟨(R u9 Z513 9),Z4816,(R Z7542 u18 18),(R u9 Z513 9)⟩,⟨Z1385,Z5306,Z1385,Z1385⟩,⟨(R Z2183 u98 98),Z5956,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3050,Z6694,Z3050,Z3050⟩⟩,⟨⟨Z706,Z4946,(R (R (R Z7767 u34 34) u58 58) u98 98),Z706⟩,⟨Z1514,Z5415,Z1514,Z1514⟩,⟨Z2331,Z6144,Z2331,Z2331⟩,⟨Z3262,Z7078,Z3262,Z3262⟩⟩,⟨⟨(R Z1037 u116 116),Z5097,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u96 Z1658 96),Z5658,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2475 112),(R (R Z6312 u34 34) u98 98),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3577,Z7241,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z354,Z3883,(R (R Z7446 u34 34) u98 98),Z354⟩,⟨(R u96 Z1238 96),Z5234,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2019,Z5788,Z2019,Z2019⟩,⟨Z2882,Z6532,Z2882,Z2882⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4861,(R (R Z7588 u34 34) u98 98),(R (R Z564 u67 67) u73 73)⟩,⟨Z1409,Z5352,Z1409,Z1409⟩,⟨Z2219,Z5996,Z2219,Z2219⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6765 u18 18),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z764,Z5001,Z764,Z764⟩,⟨(R u96 Z1548 96),Z5524,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2350 48),Z6190,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3337,(R (R Z7130 u34 34) u98 98),Z3337,Z3337⟩⟩,⟨⟨(R Z1090 u81 81),Z5133,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1825,Z5692,Z1825,Z1825⟩,⟨(R u113 Z2612 113),(R Z6356 u18 18),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3651,(R Z7293 u18 18),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3733,(R (R Z7322 u34 34) u98 98),Z159⟩,⟨Z1140,Z5156,Z1140,Z1140⟩,⟨Z1911,Z5726,Z1911,Z1911⟩,⟨(R u113 Z2714 113),Z6414,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4758,(R Z7503 u18 18),(R u9 (R u1 Z411 1) 9)⟩,⟨(R (R Z1333 u18 18) u58 58),Z5266,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨(R u112 Z2064 112),Z5839,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2991,(R Z6584 u54 54),Z2991,Z2991⟩⟩,⟨⟨Z622,Z4899,(R (R Z7690 u34 34) u98 98),Z622⟩,⟨(R u96 Z1457 96),Z5377,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2255 48),(R (R Z6064 u34 34) u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3168,Z6910,Z3168,Z3168⟩⟩,⟨⟨(R u66 Z923 66),Z5043,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R u96 Z1601 96),Z5559,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2402 48),Z6248,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3439,Z7189,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z262,Z3829,(R (R Z7361 u34 34) u98 98),Z262⟩,⟨Z1181,Z5184,Z1181,Z1181⟩,⟨(R Z1971 u98 98),Z5747,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R Z2785 u114 114),(R (R Z6454 u34 34) u98 98),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z478,Z4788,(R (R (R (R Z7526 u18 18) u34 34) u54 54) u98 98),Z478⟩,⟨Z1356,Z5291,Z1356,Z1356⟩,⟨(R (R Z2134 u73 73) u97 97),Z5864,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3032,(R Z6636 u54 54),Z3032,Z3032⟩⟩,⟨⟨Z676,Z4926,(R (R (R Z7743 u34 34) u54 54) u98 98),Z676⟩,⟨Z1502,Z5403,Z1502,Z1502⟩,⟨Z2311,Z6120,Z2311,Z2311⟩,⟨Z3222,Z7055,Z3222,Z3222⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5071,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u96 Z1646 96),Z5579,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2434 112),Z6288,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3506,(R Z7211 u18 18),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z310,Z3871,Z7419,Z310⟩,⟨Z1201,Z5211,Z1201,Z1201⟩,⟨Z2002,Z5775,Z2002,Z2002⟩,⟨Z2830,(R (R Z6494 u34 34) u98 98),Z2830,Z2830⟩⟩,⟨⟨Z522,Z4820,(R Z7548 u18 18),Z522⟩,⟨Z1394,Z5312,Z1394,Z1394⟩,⟨(R Z2187 u98 98),Z5964,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3082,(R Z6708 u58 58),Z3082,Z3082⟩⟩,⟨⟨Z723,Z4967,Z723,Z723⟩,⟨Z1518,Z5459,Z1518,Z1518⟩,⟨Z2335,(R Z6160 u58 58),Z2335,Z2335⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7093 u18 18),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z1041 u116 116),Z5106,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5668,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2479 112),Z6322,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3614,(R (R Z7249 u34 34) u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z372,Z4733,(R (R Z7451 u34 34) u98 98),Z372⟩,⟨(R u96 Z1245 96),Z5248,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2023,Z5819,Z2023,Z2023⟩,⟨(R Z2892 u116 116),(R (R Z6540 u34 34) u98 98),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z588,Z4865,(R (R Z7593 u34 34) u98 98),Z588⟩,⟨(R u32 Z1414 32),Z5358,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2229,Z6016,Z2229,Z2229⟩,⟨Z3138,(R (R (R Z6796 u18 18) u34 34) u98 98),Z3138,Z3138⟩⟩,⟨⟨Z771,Z5013,Z771,Z771⟩,⟨(R u96 Z1558 96),Z5529,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),Z6202,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3352,Z7141,Z3352,Z3352⟩⟩,⟨⟨Z1095,Z5138,Z1095,Z1095⟩,⟨Z1853,Z5696,Z1853,Z1853⟩,⟨(R u113 Z2616 113),(R Z6366 u18 18),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3668,Z7300,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3759,(R (R Z7333 u34 34) u98 98),(R (R Z165 u2 2) u3 3)⟩,⟨Z1145,Z5168,Z1145,Z1145⟩,⟨(R (R Z1922 u69 69) u97 97),Z5730,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2724 113),Z6422,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z4767,(R Z7510 u18 18),(R u9 (R u1 Z420 1) 9)⟩,⟨Z1338,Z5271,Z1338,Z1338⟩,⟨(R u112 Z2071 112),Z5849,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2997 u114 114),Z6594,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u9 Z631 9),Z4905,(R (R Z7695 u34 34) u98 98),(R u9 Z631 9)⟩,⟨Z1474,Z5381,Z1474,Z1474⟩,⟨(R u112 Z2274 112),(R Z6084 u54 54),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3182 u54 54),Z6985,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z941,Z5053,Z941,Z941⟩,⟨(R u96 Z1605 96),Z5563,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2406 48),Z6258,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3455,Z7195,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3852,(R (R Z7389 u54 54) u58 58),(R u66 Z285 66)⟩,⟨Z1187,Z5189,Z1187,Z1187⟩,⟨(R Z1975 u98 98),Z5751,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2796,Z6462,Z2796,Z2796⟩⟩,⟨⟨(R u66 Z500 66),Z4796,(R (R (R Z7530 u18 18) u34 34) u98 98),(R u66 Z500 66)⟩,⟨Z1369,Z5296,Z1369,Z1369⟩,⟨Z2143,Z5869,Z2143,Z2143⟩,⟨Z3041,Z6648,Z3041,Z3041⟩⟩,⟨⟨Z680,Z4931,(R (R Z7747 u34 34) u98 98),Z680⟩,⟨Z1506,Z5407,Z1506,Z1506⟩,⟨Z2315,Z6128,Z2315,Z2315⟩,⟨Z3248,Z7059,Z3248,Z3248⟩⟩,⟨⟨Z997,Z5081,Z997,Z997⟩,⟨(R u96 Z1650 96),Z5583,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2457 48),(R Z6296 u18 18),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3525,Z7216,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z335,Z3875,Z7435,Z335⟩,⟨(R u32 Z1210 32),Z5224,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2009,Z5779,Z2009,Z2009⟩,⟨Z2835,Z6504,Z2835,Z2835⟩⟩,⟨⟨Z544,Z4842,(R (R Z7561 u18 18) u58 58),Z544⟩,⟨Z1400,Z5332,Z1400,Z1400⟩,⟨Z2204,(R Z5974 u18 18),Z2204,Z2204⟩,⟨(R Z3103 u116 116),Z6741,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z737,Z4975,Z737,Z737⟩,⟨(R u32 Z1523 32),Z5480,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2339,Z6170,Z2339,Z2339⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7099,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5111,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1799,Z5680,Z1799,Z1799⟩,⟨(R u112 Z2483 112),Z6334,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3618,(R (R (R Z7254 u34 34) u58 58) u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z380,Z4740,(R Z7489 u18 18),Z380⟩,⟨Z1255,Z5253,Z1255,Z1255⟩,⟨Z2027,Z5826,Z2027,Z2027⟩,⟨(R u113 Z2928 113),(R (R Z6556 u34 34) u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z594,Z4875,(R (R Z7633 u34 34) u98 98),Z594⟩,⟨(R u32 Z1425 32),Z5362,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2236,Z6026,Z2236,Z2236⟩,⟨Z3144,(R (R Z6819 u34 34) u98 98),Z3144,Z3144⟩⟩,⟨⟨Z775,Z5017,Z775,Z775⟩,⟨Z1572,Z5536,Z1572,Z1572⟩,⟨(R u48 Z2364 48),Z6218,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3385,Z7175,Z3385,Z3385⟩⟩,⟨⟨(R (R Z1121 u18 18) u54 54),Z5143,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨(R (R Z1868 u98 98) u116 116),Z5702,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u52 (R u50 Z2640 50) 52),(R Z6376 u18 18),(R u52 (R u50 Z2640 50) 52),(R u52 (R u50 Z2640 50) 52)⟩,⟨Z3684,(R Z7307 u18 18),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3708,(R Z7312 u18 18),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1127,Z5148,Z1127,Z1127⟩,⟨(R (R Z1893 u5 5) u33 33),Z5707,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u52 Z2645 52),(R Z6398 u18 18),(R u52 Z2645 52),(R u52 Z2645 52)⟩⟩,⟨⟨Z389,Z4746,(R (R Z7496 u18 18) u54 54),Z389⟩,⟨Z1293,Z5259,Z1293,Z1293⟩,⟨(R u48 Z2038 48),Z5831,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2937 113),(R (R Z6564 u34 34) u98 98),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z613,Z4880,(R (R (R Z7647 u34 34) u54 54) u98 98),Z613⟩,⟨(R u96 Z1444 96),Z5369,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2241,Z6044,Z2241,Z2241⟩,⟨Z3152,(R (R (R Z6843 u34 34) u54 54) u98 98),Z3152,Z3152⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5032,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1578 32),Z5541,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2385 112),Z6232,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3397,Z7180,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3764,(R (R Z7353 u34 34) u98 98),(R u66 Z182 66)⟩,⟨Z1164,Z5176,Z1164,Z1164⟩,⟨Z1953,Z5740,Z1953,Z1953⟩,⟨Z2774,(R Z6438 u58 58),Z2774,Z2774⟩⟩,⟨⟨(R u9 Z429 9),Z4774,(R (R Z7517 u18 18) u54 54),(R u9 Z429 9)⟩,⟨Z1343,Z5280,Z1343,Z1343⟩,⟨Z2083,Z5856,Z2083,Z2083⟩,⟨Z3009,(R Z6612 u54 54),Z3009,Z3009⟩⟩,⟨⟨Z660,Z4913,Z7708,Z660⟩,⟨Z1485,Z5393,Z1485,Z1485⟩,⟨(R u112 Z2285 112),Z6106,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3201,Z7038,Z3201,Z3201⟩⟩,⟨⟨Z967,Z5060,Z967,Z967⟩,⟨(R u32 Z1636 32),Z5571,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2411 48),Z6268,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3465,(R Z7202 u18 18),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),Z3861,(R Z7404 u18 18),(R u66 Z291 66)⟩,⟨Z1193,Z5197,Z1193,Z1193⟩,⟨Z1988,Z5765,Z1988,Z1988⟩,⟨(R (R Z2813 u51 51) u53 53),Z6478,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u66 Z505 66),Z4812,(R (R Z7536 u18 18) u58 58),(R u66 Z505 66)⟩,⟨Z1380,Z5303,Z1380,Z1380⟩,⟨Z2168,Z5946,Z2168,Z2168⟩,⟨Z3047,(R Z6686 u54 54),Z3047,Z3047⟩⟩,⟨⟨Z702,Z4938,(R (R (R Z7763 u34 34) u58 58) u98 98),Z702⟩,⟨Z1511,Z5412,Z1511,Z1511⟩,⟨Z2327,Z6138,Z2327,Z2327⟩,⟨Z3258,(R (R Z7072 u34 34) u98 98),Z3258,Z3258⟩⟩,⟨⟨Z1021,Z5091,Z1021,Z1021⟩,⟨(R u96 Z1655 96),Z5642,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2472 112),Z6306,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3566,Z7231,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3880,Z7443,(R Z350 u69 69)⟩,⟨(R u96 Z1232 96),Z5230,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2016,Z5785,Z2016,Z2016⟩,⟨Z2840,Z6520,Z2840,Z2840⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4858,Z7571,(R (R Z560 u67 67) u73 73)⟩,⟨Z1406,Z5337,Z1406,Z1406⟩,⟨Z2214,(R (R Z5990 u34 34) u98 98),Z2214,Z2214⟩,⟨Z3115,Z6755,Z3115,Z3115⟩⟩,⟨⟨Z749,Z4995,Z749,Z749⟩,⟨(R u32 Z1535 32),Z5508,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2344,Z6184,Z2344,Z2344⟩,⟨Z3331,Z7121,Z3331,Z3331⟩⟩,⟨⟨Z1077,Z5127,Z1077,Z1077⟩,⟨(R (R Z1815 u67 67) u97 97),Z5686,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2512 113),(R Z6350 u18 18),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3645,Z7274,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u98 98),Z3716,(R Z7318 u18 18),(R (R u66 Z87 66) u98 98)⟩,⟨Z1134,Z5152,Z1134,Z1134⟩,⟨Z1899,Z5715,Z1899,Z1899⟩,⟨(R u113 Z2708 113),Z6408,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z404,Z4752,(R Z7500 u18 18),Z404⟩,⟨(R (R Z1306 u73 73) u81 81),Z5263,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u48 Z2050 48),Z5835,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2984,Z6572,Z2984,Z2984⟩⟩,⟨⟨Z618,Z4887,(R (R Z7651 u34 34) u98 98),Z618⟩,⟨(R u96 Z1451 96),Z5374,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2249 48),Z6052,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3156,Z6893,Z3156,Z3156⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5038,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1582 32),Z5547,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2389 112),Z6242,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3433,(R Z7185 u58 58),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3823,(R (R Z7358 u34 34) u98 98),(R Z192 u67 67)⟩,⟨Z1177,Z5181,Z1177,Z1177⟩,⟨Z1960,Z5744,Z1960,Z1960⟩,⟨(R Z2781 u114 114),Z6448,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z471,Z4779,(R (R (R Z7522 u18 18) u34 34) u98 98),Z471⟩,⟨Z1353,Z5288,Z1353,Z1353⟩,⟨(R Z2130 u97 97),Z5861,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3026,Z6622,Z3026,Z3026⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4920,(R (R (R Z7736 u34 34) u54 54) u98 98),(R (R Z669 u69 69) u73 73)⟩,⟨Z1498,Z5397,Z1498,Z1498⟩,⟨Z2295,(R Z6114 u18 18),Z2295,Z2295⟩,⟨Z3208,Z7046,Z3208,Z3208⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5066,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1643 96),Z5575,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2431 112),Z6280,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3501,(R Z7206 u18 18),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z300,Z3868,Z7412,Z300⟩,⟨Z1198,Z5204,Z1198,Z1198⟩,⟨Z1996,Z5770,Z1996,Z1996⟩,⟨Z2821,Z6488,Z2821,Z2821⟩⟩,⟨⟨(R u9 Z516 9),Z4817,(R (R Z7543 u18 18) u58 58),(R u9 Z516 9)⟩,⟨Z1388,Z5308,Z1388,Z1388⟩,⟨(R Z2184 u98 98),Z5958,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3051,Z6696,Z3051,Z3051⟩⟩,⟨⟨Z719,Z4950,(R Z7773 u58 58),Z719⟩,⟨Z1515,Z5416,Z1515,Z1515⟩,⟨Z2332,(R Z6152 u54 54),Z2332,Z2332⟩,⟨Z3264,(R Z7082 u18 18),Z3264,Z3264⟩⟩,⟨⟨(R Z1038 u116 116),Z5100,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1765,Z5659,Z1765,Z1765⟩,⟨(R u112 Z2476 112),Z6314,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3579,(R Z7243 u54 54),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z360,Z3884,(R (R (R Z7448 u34 34) u54 54) u98 98),Z360⟩,⟨(R u96 Z1241 96),Z5236,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2020,Z5813,Z2020,Z2020⟩,⟨(R Z2887 u116 116),(R (R Z6534 u34 34) u98 98),(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨Z565,Z4862,(R (R Z7589 u34 34) u98 98),Z565⟩,⟨Z1410,Z5353,Z1410,Z1410⟩,⟨Z2224,Z5998,Z2224,Z2224⟩,⟨Z3132,(R (R Z6769 u34 34) u98 98),Z3132,Z3132⟩⟩,⟨⟨Z765,Z5002,Z765,Z765⟩,⟨(R u96 Z1549 96),Z5525,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2351 48),(R (R Z6194 u34 34) u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3339,(R (R (R Z7132 u34 34) u54 54) u98 98),Z3339,Z3339⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5135,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1827,Z5693,Z1827,Z1827⟩,⟨(R u113 Z2613 113),(R Z6360 u18 18),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3663,Z7294,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3741,(R Z7327 u54 54),Z160⟩,⟨Z1141,Z5160,Z1141,Z1141⟩,⟨(R Z1918 u97 97),Z5727,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2718 113),Z6416,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z4760,(R Z7505 u18 18),(R u9 (R u1 Z414 1) 9)⟩,⟨Z1335,Z5267,Z1335,Z1335⟩,⟨(R u112 Z2065 112),Z5841,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2993 u114 114),Z6586,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u9 Z624 9),Z4900,(R (R (R Z7692 u34 34) u54 54) u98 98),(R u9 Z624 9)⟩,⟨(R u96 Z1458 96),Z5378,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2261 48),Z6066,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3179 u54 54) u58 58),Z6920,(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨(R u66 Z926 66),Z5045,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R u96 Z1602 96),Z5560,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2403 48),Z6250,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3451,Z7190,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z263,Z3830,(R Z7365 u54 54),Z263⟩,⟨Z1184,Z5185,Z1184,Z1184⟩,⟨(R Z1972 u98 98),Z5748,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2786 u114 114),(R (R Z6456 u34 34) u98 98),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R u66 Z496 66),Z4789,(R (R (R Z7527 u18 18) u34 34) u98 98),(R u66 Z496 66)⟩,⟨Z1359,Z5292,Z1359,Z1359⟩,⟨(R (R Z2135 u73 73) u97 97),Z5865,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3033,Z6638,Z3033,Z3033⟩⟩,⟨⟨Z677,Z4927,(R (R Z7744 u34 34) u98 98),Z677⟩,⟨Z1503,Z5404,Z1503,Z1503⟩,⟨Z2312,Z6122,Z2312,Z2312⟩,⟨Z3234,Z7056,Z3234,Z3234⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5072,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u96 Z1647 96),Z5580,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2435 112),Z6290,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3519,(R (R Z7212 u18 18) u58 58),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z320,Z3872,(R Z7420 u58 58),Z320⟩,⟨(R u32 Z1203 32),Z5217,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2004,Z5776,Z2004,Z2004⟩,⟨Z2832,(R (R Z6496 u34 34) u98 98),Z2832,Z2832⟩⟩,⟨⟨(R u9 Z524 9),Z4821,(R (R Z7549 u18 18) u58 58),(R u9 Z524 9)⟩,⟨Z1395,Z5328,Z1395,Z1395⟩,⟨(R Z2188 u98 98),Z5968,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3094,Z6712,Z3094,Z3094⟩⟩,⟨⟨Z724,Z4971,Z724,Z724⟩,⟨(R u32 Z1520 32),Z5462,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2336,Z6162,Z2336,Z2336⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7094 u18 18),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1042,Z5107,Z1042,Z1042⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5669,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2480 112),Z6324,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3615,(R (R Z7250 u34 34) u98 98),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z377,Z4734,(R (R Z7452 u34 34) u98 98),Z377⟩,⟨(R u96 Z1247 96),Z5250,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2024,Z5823,Z2024,Z2024⟩,⟨(R u113 Z2921 113),(R (R Z6542 u34 34) u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z590,Z4866,(R (R (R Z7594 u34 34) u58 58) u98 98),Z590⟩,⟨(R u32 Z1418 32),Z5359,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2230,(R Z6018 u58 58),Z2230,Z2230⟩,⟨Z3140,(R Z6799 u18 18),Z3140,Z3140⟩⟩,⟨⟨Z772,Z5014,Z772,Z772⟩,⟨(R u96 Z1559 96),Z5530,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2361 48),Z6206,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3357,Z7156,Z3357,Z3357⟩⟩,⟨⟨Z1098,Z5139,Z1098,Z1098⟩,⟨(R (R Z1865 u98 98) u116 116),Z5698,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u113 Z2617 113),(R Z6368 u18 18),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3670,(R Z7302 u54 54),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z178 66),Z3760,Z7336,(R u66 Z178 66)⟩,⟨Z1147,Z5170,Z1147,Z1147⟩,⟨(R (R Z1923 u69 69) u97 97),Z5731,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2725 113),Z6424,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4768,(R Z7511 u18 18),(R u9 (R u1 Z421 1) 9)⟩,⟨Z1339,Z5273,Z1339,Z1339⟩,⟨(R u112 Z2073 112),Z5852,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2998 u114 114),Z6596,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z634,Z4907,(R (R Z7696 u34 34) u98 98),Z634⟩,⟨Z1476,Z5389,Z1476,Z1476⟩,⟨(R u112 Z2275 112),Z6086,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3184 u54 54) u58 58),(R (R Z6992 u34 34) u98 98),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5055,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1606 96),Z5564,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2407 48),Z6260,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3456,(R Z7197 u54 54),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3854,(R Z7398 u18 18),(R u66 Z286 66)⟩,⟨Z1188,Z5191,Z1188,Z1188⟩,⟨(R Z1976 u98 98),Z5752,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2797,Z6464,Z2797,Z2797⟩⟩,⟨⟨Z501,Z4797,(R Z7531 u18 18),Z501⟩,⟨Z1374,Z5298,Z1374,Z1374⟩,⟨(R Z2159 u58 58),Z5870,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3043,Z6652,Z3043,Z3043⟩⟩,⟨⟨Z681,Z4932,(R (R (R Z7749 u34 34) u54 54) u98 98),Z681⟩,⟨Z1507,Z5408,Z1507,Z1507⟩,⟨Z2318,(R (R Z6130 u34 34) u98 98),Z2318,Z2318⟩,⟨Z3249,Z7060,Z3249,Z3249⟩⟩,⟨⟨(R u52 Z999 52),Z5082,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u96 Z1651 96),Z5585,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2458 48),Z6298,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3531,(R (R Z7217 u34 34) u98 98),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z346,Z3876,Z7437,Z346⟩,⟨(R u32 Z1215 32),Z5225,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2010,Z5780,Z2010,Z2010⟩,⟨Z2836,Z6506,Z2836,Z2836⟩⟩,⟨⟨Z545,Z4843,(R (R Z7564 u18 18) u58 58),Z545⟩,⟨Z1401,Z5333,Z1401,Z1401⟩,⟨Z2205,Z5978,Z2205,Z2205⟩,⟨(R Z3104 u116 116),Z6748,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z738,Z4978,Z738,Z738⟩,⟨(R u32 Z1531 32),Z5488,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2340,Z6174,Z2340,Z2340⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7100,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5113,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1808,Z5681,Z1808,Z1808⟩,⟨(R u112 Z2484 112),Z6336,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3619,(R (R Z7255 u34 34) u98 98),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z382,Z4741,(R Z7490 u18 18),Z382⟩,⟨(R (R Z1276 u17 17) u57 57),Z5255,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2028,Z5827,Z2028,Z2028⟩,⟨(R u113 Z2930 113),(R (R (R Z6557 u34 34) u58 58) u98 98),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z595,Z4876,Z7639,Z595⟩,⟨(R u32 Z1426 32),Z5363,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2237,Z6030,Z2237,Z2237⟩,⟨Z3145,(R (R Z6829 u34 34) u98 98),Z3145,Z3145⟩⟩,⟨⟨Z777,Z5019,Z777,Z777⟩,⟨(R u32 Z1573 32),Z5537,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2375 112),Z6220,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3388,Z7176,Z3388,Z3388⟩⟩,⟨⟨Z1122,Z5144,Z1122,Z1122⟩,⟨(R Z1869 u116 116),Z5703,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u52 (R u50 Z2641 50) 52),(R (R Z6384 u18 18) u54 54),(R u52 (R u50 Z2641 50) 52),(R u52 (R u50 Z2641 50) 52)⟩,⟨Z3699,(R Z7308 u18 18),Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3710,(R Z7313 u18 18),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1128,Z5149,Z1128,Z1128⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5712,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u52 Z2646 52),(R Z6400 u18 18),(R u52 Z2646 52),(R u52 Z2646 52)⟩⟩,⟨⟨Z400,Z4749,(R Z7497 u18 18),Z400⟩,⟨(R (R Z1301 u73 73) u81 81),Z5260,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2039 48),Z5832,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2939 113),(R (R Z6566 u34 34) u98 98),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z614,Z4882,(R (R Z7648 u34 34) u98 98),Z614⟩,⟨(R u96 Z1445 96),Z5370,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2242,(R Z6046 u18 18),Z2242,Z2242⟩,⟨Z3153,(R (R (R Z6845 u34 34) u58 58) u98 98),Z3153,Z3153⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5034,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1579 32),Z5543,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2386 112),Z6236,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3399,Z7181,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3820,(R (R Z7354 u34 34) u98 98),(R u66 Z183 66)⟩,⟨Z1167,Z5177,Z1167,Z1167⟩,⟨Z1954,Z5741,Z1954,Z1954⟩,⟨Z2775,(R Z6440 u58 58),Z2775,Z2775⟩⟩,⟨⟨Z459,Z4775,(R (R Z7519 u18 18) u58 58),Z459⟩,⟨Z1348,Z5285,Z1348,Z1348⟩,⟨(R (R Z2104 u33 33) u57 57),Z5857,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3018,Z6614,Z3018,Z3018⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4914,(R (R Z7724 u54 54) u58 58),(R (R Z665 u69 69) u73 73)⟩,⟨Z1486,Z5394,Z1486,Z1486⟩,⟨(R u112 Z2286 112),Z6108,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3202,(R Z7039 u18 18),Z3202,Z3202⟩⟩,⟨⟨Z969,Z5061,Z969,Z969⟩,⟨(R u32 Z1638 32),Z5572,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2428 112),(R Z6274 u54 54),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3467,(R Z7203 u18 18),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),Z3863,(R Z7407 u18 18),(R u66 Z292 66)⟩,⟨Z1195,Z5198,Z1195,Z1195⟩,⟨Z1989,Z5766,Z1989,Z1989⟩,⟨Z2818,Z6480,Z2818,Z2818⟩⟩,⟨⟨(R Z508 u73 73),Z4814,(R Z7537 u18 18),(R Z508 u73 73)⟩,⟨Z1381,Z5304,Z1381,Z1381⟩,⟨Z2169,Z5951,Z2169,Z2169⟩,⟨Z3048,(R Z6688 u54 54),Z3048,Z3048⟩⟩,⟨⟨Z703,Z4940,(R (R Z7764 u34 34) u98 98),Z703⟩,⟨Z1512,Z5413,Z1512,Z1512⟩,⟨Z2328,Z6140,Z2328,Z2328⟩,⟨Z3260,Z7073,Z3260,Z3260⟩⟩,⟨⟨Z1023,Z5092,Z1023,Z1023⟩,⟨(R u96 Z1656 96),Z5649,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2473 112),Z6308,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3572,(R (R Z7238 u34 34) u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z3881,(R (R Z7444 u34 34) u98 98),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1235 96),Z5231,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2017,Z5786,Z2017,Z2017⟩,⟨(R Z2864 u54 54),(R Z6524 u58 58),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R Z561 u73 73),Z4859,(R (R Z7578 u34 34) u98 98),(R Z561 u73 73)⟩,⟨Z1407,Z5338,Z1407,Z1407⟩,⟨Z2217,(R (R Z5992 u34 34) u98 98),Z2217,Z2217⟩,⟨Z3121,Z6757,Z3121,Z3121⟩⟩,⟨⟨Z761,Z4996,Z761,Z761⟩,⟨(R u96 Z1546 96),Z5520,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2345,Z6186,Z2345,Z2345⟩,⟨Z3333,(R (R Z7128 u34 34) u98 98),Z3333,Z3333⟩⟩,⟨⟨Z1083,Z5131,Z1083,Z1083⟩,⟨(R (R Z1817 u67 67) u97 97),Z5687,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2515 113),(R Z6352 u18 18),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3647,(R Z7275 u58 58),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3719,(R Z7319 u18 18),Z141⟩,⟨Z1137,Z5153,Z1137,Z1137⟩,⟨Z1900,Z5716,Z1900,Z1900⟩,⟨(R u113 Z2712 113),(R (R Z6410 u34 34) u98 98),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z405,Z4754,(R Z7501 u18 18),Z405⟩,⟨Z1307,Z5264,Z1307,Z1307⟩,⟨(R u112 Z2058 112),Z5836,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2985,Z6574,Z2985,Z2985⟩⟩,⟨⟨(R u9 Z619 9),Z4888,(R (R Z7688 u34 34) u98 98),(R u9 Z619 9)⟩,⟨(R u96 Z1452 96),Z5375,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2253 48),Z6054,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3157,Z6897,Z3157,Z3157⟩⟩,⟨⟨Z920,Z5040,Z920,Z920⟩,⟨(R u96 Z1599 96),Z5548,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2390 112),Z6244,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3434,Z7186,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z247,Z3825,(R (R (R Z7359 u34 34) u58 58) u98 98),Z247⟩,⟨Z1178,Z5182,Z1178,Z1178⟩,⟨Z1966,Z5745,Z1966,Z1966⟩,⟨(R Z2782 u114 114),Z6450,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z472,Z4782,(R (R (R Z7523 u18 18) u34 34) u98 98),Z472⟩,⟨Z1354,Z5289,Z1354,Z1354⟩,⟨(R (R Z2131 u73 73) u97 97),Z5862,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3030,Z6624,Z3030,Z3030⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4921,(R (R (R Z7738 u34 34) u58 58) u98 98),(R (R Z670 u69 69) u73 73)⟩,⟨Z1499,Z5401,Z1499,Z1499⟩,⟨Z2305,(R Z6116 u18 18),Z2305,Z2305⟩,⟨Z3210,Z7053,Z3210,Z3210⟩⟩,⟨⟨(R Z984 u81 81),Z5067,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u96 Z1644 96),Z5576,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2432 112),(R Z6282 u58 58),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3503,(R Z7208 u18 18),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z308,Z3869,(R (R Z7413 u34 34) u98 98),Z308⟩,⟨Z1199,Z5205,Z1199,Z1199⟩,⟨Z1998,Z5772,Z1998,Z1998⟩,⟨Z2823,Z6490,Z2823,Z2823⟩⟩,⟨⟨Z518,Z4818,(R Z7545 u18 18),Z518⟩,⟨Z1389,Z5309,Z1389,Z1389⟩,⟨Z2185,Z5960,Z2185,Z2185⟩,⟨(R Z3075 u58 58),Z6700,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z720,Z4951,Z720,Z720⟩,⟨Z1516,Z5417,Z1516,Z1516⟩,⟨Z2333,Z6154,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7085 u18 18) u34 34) u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z1039 u116 116),Z5101,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1770,Z5660,Z1770,Z1770⟩,⟨(R u112 Z2477 112),Z6316,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3591,Z7244,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z365,Z3885,(R (R Z7449 u34 34) u98 98),Z365⟩,⟨(R u96 Z1242 96),Z5242,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2021,Z5815,Z2021,Z2021⟩,⟨Z2890,(R (R Z6536 u34 34) u98 98),Z2890,Z2890⟩⟩,⟨⟨Z567,Z4863,(R (R Z7590 u34 34) u98 98),Z567⟩,⟨Z1411,Z5356,Z1411,Z1411⟩,⟨Z2226,Z6000,Z2226,Z2226⟩,⟨Z3133,(R (R Z6783 u34 34) u98 98),Z3133,Z3133⟩⟩,⟨⟨Z767,Z5007,Z767,Z767⟩,⟨(R u96 Z1556 96),Z5526,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2352 48),Z6198,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3341,(R (R Z7133 u34 34) u98 98),Z3341,Z3341⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5136,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u52 Z1828 52),Z5694,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u113 Z2614 113),(R (R (R Z6362 u18 18) u34 34) u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3665,Z7295,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3756,Z7328,Z161⟩,⟨Z1142,Z5164,Z1142,Z1142⟩,⟨(R (R Z1919 u69 69) u97 97),Z5728,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2719 113),Z6418,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4761,(R (R Z7507 u18 18) u54 54),(R u9 (R u1 Z415 1) 9)⟩,⟨Z1336,Z5269,Z1336,Z1336⟩,⟨(R u112 Z2067 112),Z5842,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2994 u114 114),Z6588,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z628,Z4902,(R (R Z7693 u34 34) u98 98),Z628⟩,⟨Z1466,Z5379,Z1466,Z1466⟩,⟨(R u112 Z2269 112),Z6074,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3180 u54 54) u58 58),(R (R Z6961 u34 34) u98 98),(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5046,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1603 96),Z5561,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2404 48),Z6252,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3452,Z7191,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z267,Z3831,Z7379,Z267⟩,⟨Z1185,Z5186,Z1185,Z1185⟩,⟨(R Z1973 u98 98),Z5749,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2787,Z6458,Z2787,Z2787⟩⟩,⟨⟨Z497,Z4791,(R (R (R (R Z7528 u18 18) u34 34) u58 58) u98 98),Z497⟩,⟨Z1360,Z5293,Z1360,Z1360⟩,⟨Z2136,Z5866,Z2136,Z2136⟩,⟨Z3034,Z6640,Z3034,Z3034⟩⟩,⟨⟨Z678,Z4929,(R (R (R Z7745 u34 34) u58 58) u98 98),Z678⟩,⟨Z1504,Z5405,Z1504,Z1504⟩,⟨Z2313,Z6124,Z2313,Z2313⟩,⟨Z3235,Z7057,Z3235,Z3235⟩⟩,⟨⟨Z989,Z5078,Z989,Z989⟩,⟨(R u96 Z1648 96),Z5581,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2436 112),Z6292,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3521,(R Z7213 u18 18),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3873,(R (R Z7424 u34 34) u98 98),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1206 32),Z5221,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2006,Z5777,Z2006,Z2006⟩,⟨Z2833,Z6498,Z2833,Z2833⟩⟩,⟨⟨(R u9 Z525 9),Z4822,(R Z7550 u18 18),(R u9 Z525 9)⟩,⟨Z1397,Z5329,Z1397,Z1397⟩,⟨Z2189,Z5970,Z2189,Z2189⟩,⟨(R Z3100 u116 116),Z6715,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z735,Z4972,Z735,Z735⟩,⟨(R u32 Z1521 32),Z5463,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2337,Z6164,Z2337,Z2337⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7097 u34 34) u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1044,Z5108,Z1044,Z1044⟩,⟨Z1796,Z5670,Z1796,Z1796⟩,⟨(R u112 Z2481 112),(R Z6330 u54 54),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3616,(R (R (R Z7252 u34 34) u54 54) u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z378,Z4737,Z7472,Z378⟩,⟨Z1250,Z5251,Z1250,Z1250⟩,⟨Z2025,Z5824,Z2025,Z2025⟩,⟨(R u113 Z2924 113),(R (R Z6544 u34 34) u98 98),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z591,Z4867,(R (R Z7596 u34 34) u98 98),Z591⟩,⟨(R u32 Z1419 32),Z5360,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2231,(R Z6020 u58 58),Z2231,Z2231⟩,⟨Z3141,(R Z6804 u18 18),Z3141,Z3141⟩⟩,⟨⟨Z773,Z5015,Z773,Z773⟩,⟨(R u96 Z1560 96),Z5531,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2362 48),Z6208,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3359,Z7173,Z3359,Z3359⟩⟩,⟨⟨Z1103,Z5140,Z1103,Z1103⟩,⟨(R Z1866 u98 98),Z5699,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2626 u116 116),(R Z6372 u18 18),(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3672,Z7303,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z179 66),Z3761,(R (R Z7343 u34 34) u98 98),(R u66 Z179 66)⟩,⟨Z1148,Z5172,Z1148,Z1148⟩,⟨Z1924,Z5733,Z1924,Z1924⟩,⟨(R u113 Z2726 113),(R Z6432 u54 54),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4769,(R (R (R Z7512 u18 18) u34 34) u98 98),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1340,Z5274,Z1340,Z1340⟩,⟨(R u112 Z2074 112),Z5853,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2999,Z6598,Z2999,Z2999⟩⟩,⟨⟨(R u9 Z637 9),Z4909,Z7697,(R u9 Z637 9)⟩,⟨Z1482,Z5390,Z1482,Z1482⟩,⟨(R u112 Z2279 112),(R Z6092 u58 58),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3189,(R (R (R Z6996 u34 34) u54 54) u98 98),Z3189,Z3189⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5056,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1607 96),Z5565,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2408 48),Z6262,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3460,Z7198,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z288,Z3855,(R (R (R Z7401 u18 18) u34 34) u98 98),Z288⟩,⟨Z1190,Z5192,Z1190,Z1190⟩,⟨Z1977,Z5760,Z1977,Z1977⟩,⟨Z2807,Z6466,Z2807,Z2807⟩⟩,⟨⟨(R u66 Z502 66),Z4799,(R Z7532 u18 18),(R u66 Z502 66)⟩,⟨Z1375,Z5299,Z1375,Z1375⟩,⟨(R (R Z2162 u34 34) u58 58),Z5871,(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨Z3044,(R Z6676 u54 54),Z3044,Z3044⟩⟩,⟨⟨Z694,Z4933,(R (R Z7750 u34 34) u98 98),Z694⟩,⟨Z1508,Z5409,Z1508,Z1508⟩,⟨Z2319,(R (R Z6132 u34 34) u98 98),Z2319,Z2319⟩,⟨Z3250,Z7061,Z3250,Z3250⟩⟩,⟨⟨Z1016,Z5083,Z1016,Z1016⟩,⟨(R u96 Z1652 96),Z5586,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2461 48),Z6300,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3540,Z7220,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3877,(R Z7439 u54 54),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1219 32),Z5227,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2013,Z5782,Z2013,Z2013⟩,⟨Z2837,Z6508,Z2837,Z2837⟩⟩,⟨⟨Z548,Z4846,(R (R Z7565 u18 18) u58 58),Z548⟩,⟨Z1402,Z5334,Z1402,Z1402⟩,⟨Z2209,Z5980,Z2209,Z2209⟩,⟨Z3105,(R Z6750 u18 18),Z3105,Z3105⟩⟩,⟨⟨Z739,Z4981,Z739,Z739⟩,⟨(R u32 Z1532 32),Z5497,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2341,(R Z6178 u18 18),Z2341,Z2341⟩,⟨Z3320,Z7103,Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5114,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z1812 u97 97),Z5683,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2485 112),(R Z6340 u58 58),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3620,(R (R Z7256 u34 34) u98 98),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z383,Z4743,(R (R (R Z7491 u18 18) u34 34) u98 98),Z383⟩,⟨Z1281,Z5256,Z1281,Z1281⟩,⟨Z2029,Z5828,Z2029,Z2029⟩,⟨(R u113 Z2933 113),(R (R (R Z6558 u34 34) u58 58) u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z599,Z4877,(R (R Z7643 u34 34) u98 98),Z599⟩,⟨(R u32 Z1430 32),Z5365,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2238,Z6034,Z2238,Z2238⟩,⟨Z3147,Z6832,Z3147,Z3147⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5020,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1575 32),Z5538,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2376 112),(R Z6224 u58 58),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3392,Z7177,Z3392,Z3392⟩⟩,⟨⟨Z1124,Z5145,Z1124,Z1124⟩,⟨(R (R Z1870 u98 98) u116 116),Z5704,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u52 (R u50 Z2642 50) 52),(R Z6388 u18 18),(R u52 (R u50 Z2642 50) 52),(R u52 (R u50 Z2642 50) 52)⟩,⟨Z3703,(R Z7309 u18 18),Z3703,Z3703⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37907 ok37907)
