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
private def s25088 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 7600833256674315042832) (lf 9224434997425697816650) (lf 22541666230281)) (node (lf 134153036562613) (lf 7600833269868454576168) (lf 134153036562613) (lf 134153036562613)) (node (lf 122609976631495) (lf 294945) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204713140459) (lf 1062947375842476052) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 100066162573463) (lf 6346436649659320827928) (lf 100066162573463) (lf 100066162573463)) (node (lf 102816351084699) (lf 6715425585324827770924) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241869909) (lf 115454224138248) (lf 6241869909) (lf 6241869909)) (node (lf 3211535) (lf 7305712376390724501526) (lf 3211535) (lf 3211535))) (node (node (lf 1318945) (lf 6641584557038233780252) (lf 1318945) (lf 1318945)) (node (lf 14295867593) (lf 8043699249423435006004) (lf 14295867593) (lf 14295867593)) (node (lf 16040911015) (lf 945849385739436044) (lf 16040911015) (lf 16040911015)) (node (lf 3342663) (lf 9076897047244492931098) (lf 3342663) (lf 3342663))) (node (node (lf 34637770711055) (lf 9371873816738053865500) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967695) (lf 88520215609356) (lf 131405666967695) (lf 131405666967695)) (node (lf 1153054011597390000) (lf 7748542316153569624078) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3539325) (lf 108862791794726) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1216014783430770703) (lf 7896017190651223769104) (lf 135255768875116) (lf 1216014783430770703)) (node (lf 135801968418967) (lf 7822230227550390878248) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973401625) (lf 945853789087875122) (lf 5973401625) (lf 5973401625)) (node (lf 68727732084797) (lf 14093533204) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 50029859676187) (lf 8043555118842196099096) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107741) (lf 7822257251347178405932) (lf 8389107741) (lf 8389107741)) (node (lf 14832803997) (lf 13288128520) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 8707809041183276679190) (lf 3440925) (lf 3440925))) (node (node (lf 100617059377319) (lf 8043555121041219354652) (lf 100617059377319) (lf 100617059377319)) (node (lf 126457663258823) (lf 9371864823832450269238) (lf 126457663258823) (lf 126457663258823)) (node (lf 1941613) (lf 1071972167417741324) (lf 1941613) (lf 1941613)) (node (lf 3539285) (lf 1062942977795899428) (lf 3539285) (lf 3539285))) (node (node (lf 7010555477762724118670) (lf 7822176178857304195102) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781650092016033906830) (lf 88520215789582) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028021) (lf 747680004065902612) (lf 139104933028021) (lf 139104933028021)) (node (lf 7526956208386795044880) (lf 111062083518506) (lf 7526956208386795044880) (lf 7526956208386795044880)))) (node (node (node (lf 82209907429036952849055752) (lf 7822347307946563190800) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639513) (lf 7822320299542938452008) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 16778535034) (lf 1794139) (lf 1794139)) (node (lf 69827243729007) (lf 1126034055449444372) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 15944730714125) (lf 9297978751853001097240) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228309023) (lf 9371900847131911159852) (lf 4228309023) (lf 4228309023)) (node (lf 17114587355) (lf 909805195020582924) (lf 17114587355) (lf 17114587355)) (node (lf 3326247) (lf 747682203089272858) (lf 3326247) (lf 3326247))) (node (node (lf 12349472937) (lf 7896017197248293535772) (lf 12349472937) (lf 12349472937)) (node (lf 120410416455883) (lf 7896161336625625464904) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438094895) (lf 675618011847245838) (lf 69826438094895) (lf 69826438094895)) (node (lf 3260783) (lf 1098987168514752548) (lf 3260783) (lf 3260783))) (node (node (lf 11879702673) (lf 7822239229252087496734) (lf 11879702673) (lf 11879702673)) (node (lf 16174948553) (lf 141298653020180) (lf 16174948553) (lf 16174948553)) (node (lf 140204444672183) (lf 945840589646282772) (lf 140204444672183) (lf 140204444672183)) (node (lf 7822122127965194256400) (lf 111062620389426) (lf 7822122127965194256400) (lf 7822122127965194256400)))) (node (node (node (lf 1946361877) (lf 7379400274593406222360) (lf 1946361877) (lf 1946361877)) (node (lf 67623924949035) (lf 7896161319033439420456) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003676356819) (lf 134148203380744) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056889) (lf 1098960780235407382) (lf 1056889) (lf 1056889))) (node (node (lf 52228882915343) (lf 9298122867041077215256) (lf 52228882915343) (lf 52228882915343)) (node (lf 516153) (lf 9298086850338686091310) (lf 516153) (lf 516153)) (node (lf 1810649) (lf 693636807732150284) (lf 1810649) (lf 1810649)) (node (lf 3359035) (lf 8781451904489196240922) (lf 3359035) (lf 3359035))) (node (node (lf 59926403964965) (lf 9371783744745506291740) (lf 59926403964965) (lf 59926403964965)) (node (lf 15906480331) (lf 9371927890719907987540) (lf 15906480331) (lf 15906480331)) (node (lf 8855513644349823500462) (lf 7748326143371455447054) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3473785) (lf 16375513124) (lf 3473785) (lf 3473785))) (node (node (lf 102266796671155) (lf 8043708244528061857822) (lf 102266796671155) (lf 102266796671155)) (node (lf 14564368595) (lf 1125988427595989014) (lf 14564368595) (lf 14564368595)) (node (lf 13872528070710125068344) (lf 801731996492808212) (lf 13872528070710125068344) (lf 13872528070710125068344)) (node (lf 6420223621556246741008) (lf 129755660517446) (lf 6420223621556246741008) (lf 6420223621556246741008))))) (node (node (node (node (lf 24740957921293) (lf 9150359758868735950864) (lf 129756465823826) (lf 24740957921293)) (node (lf 65424633159703) (lf 9371720700947792756776) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 765703206922960934) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204578791643) (lf 945864778902454292) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 117659959279767) (lf 7379454317788934766616) (lf 117659959279767) (lf 117659959279767)) (node (lf 7010609527555859234970) (lf 7600869300864496861228) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6241820749) (lf 137447141048328) (lf 6241820749) (lf 6241820749)) (node (lf 3457297) (lf 8707664925995200561174) (lf 3457297) (lf 3457297))) (node (node (lf 270353) (lf 7822176177757792567324) (lf 270353) (lf 270353)) (node (lf 14228750536) (lf 8043708256622689763380) (lf 14228750536) (lf 14228750536)) (node (lf 1108016365720617126) (lf 1098976173398310924) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3195211) (lf 909818389160312868) (lf 3195211) (lf 3195211))) (node (node (lf 97318524510351) (lf 8043744272225569259548) (lf 97318524510351) (lf 97318524510351)) (node (lf 131406606491851) (lf 91270269943820) (lf 131406606491851) (lf 131406606491851)) (node (lf 16443662515) (lf 8781596013080202592270) (lf 16443662515) (lf 16443662515)) (node (lf 3441023) (lf 8781596026274342125606) (lf 3441023) (lf 3441023)))) (node (node (node (lf 113811198828687) (lf 7822239221555506102288) (lf 135256305746036) (lf 113811198828687)) (node (lf 7010591510958326464662) (lf 7527091329569755938856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973286937) (lf 945864784204152902) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672658288700) (lf 1108000964973576212) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107160603) (lf 7895990173451506008088) (lf 6107160603) (lf 6107160603)) (node (lf 16980091067) (lf 9371846803936382615596) (lf 16980091067) (lf 16980091067)) (node (lf 1826911) (lf 1062960569982205960) (lf 1826911) (lf 1826911)) (node (lf 3408159) (lf 9224317875248083648534) (lf 3408159) (lf 3408159))) (node (node (lf 1035927981531660455) (lf 6862972507520915324956) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12101460473106039095304) (lf 8855337977568157040698) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 139104396091627) (lf 15838576652) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391835) (lf 945853783786012708) (lf 3391835) (lf 3391835))) (node (node (lf 8781505959783715618958) (lf 7527046288075924013086) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436448841) (lf 891801246435426318) (lf 5436448841) (lf 5436448841)) (node (lf 1135043461982863540) (lf 909809593067159572) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 9297843639466133225488) (lf 9076743933653255077930) (lf 9297843639466133225488) (lf 9297843639466133225488)))) (node (node (node (lf 114361021759633) (lf 8855391997673941401616) (lf 114361021759633) (lf 114361021759633)) (node (lf 16711622839) (lf 9371846801737359360040) (lf 16711622839) (lf 16711622839)) (node (lf 67626341195803) (lf 98312) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578889967) (lf 7748326147769501958166) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 51129237069837) (lf 7600959361861928157208) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341855) (lf 9371927868729675431980) (lf 8523341855) (lf 8523341855)) (node (lf 14967038111) (lf 82464848642060) (lf 14967038111) (lf 14967038111)) (node (lf 3260715) (lf 945840589646364698) (lf 3260715) (lf 3260715))) (node (node (lf 163830319906859) (lf 7527091322972686172188) (lf 163830319906859) (lf 163830319906859)) (node (lf 119860593524939) (lf 7896161338824648720460) (lf 119860593524939) (lf 119860593524939)) (node (lf 132507192090831) (lf 7305586271203111387150) (lf 132507192090831) (lf 132507192090831)) (node (lf 3375473) (lf 13556596772) (lf 3375473) (lf 3375473))) (node (node (lf 16174686381) (lf 7527109338470707314718) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 115459526115348) (lf 1728595) (lf 1728595)) (node (lf 140204310421719) (lf 93461307228180) (lf 140204310421719) (lf 140204310421719)) (node (lf 9150287701274697891856) (lf 8781596032871411892274) (lf 9150287701274697891856) (lf 9150287701274697891856)))) (node (node (node (lf 46732801155093) (lf 8855139800492854706200) (lf 46732801155093) (lf 46732801155093)) (node (lf 94905178124558541550600218) (lf 8855401018067335692328) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003676356763) (lf 82465788182536) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105593) (lf 6567788570245471715350) (lf 2105593) (lf 2105593))) (node (node (lf 86441664369572614550798358) (lf 6420178592157042720796) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 96718788214909369626001440) (lf 6863008549512073887796) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777825) (lf 91262015537164) (lf 1777825) (lf 1777825)) (node (lf 3375425) (lf 115459056353306) (lf 3375425) (lf 3375425))) (node (node (lf 90673421238059478307602444) (lf 8855337961075482624028) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1062970472298815690) (lf 93469293944874) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1974385) (lf 801718802353258510) (lf 1974385) (lf 1974385)) (node (lf 3195259) (lf 1108015258624950308) (lf 3195259) (lf 3195259))) (node (node (lf 133053390700723) (lf 8043744273325080887326) (lf 133053390700723) (lf 133053390700723)) (node (lf 16443416787) (lf 891801247240732698) (lf 16443416787) (lf 16443416787)) (node (lf 1153058410315284664) (lf 1071947978161569812) (lf 1153058410315284664) (lf 1153058410315284664)) (node (lf 7600815242275805528080) (lf 137452242026566) (lf 7600815242275805528080) (lf 7600815242275805528080))))) (node (node (node (node (lf 1206988891270283277) (lf 7379481334988652527632) (lf 137453047332946) (lf 1206988891270283277)) (node (lf 101717107957911) (lf 7600842277067709333544) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191327264458147414166) (lf 945847192018108454) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9372081034555501134042) (lf 1107994367903711252) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 84628054252200188107210760) (lf 7895963151853741735960) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124085) (lf 9371756731943835041836) (lf 4094124085) (lf 4094124085)) (node (lf 6241755165) (lf 945849385739436040) (lf 6241755165) (lf 6241755165)) (node (lf 3375385) (lf 108861718052886) (lf 3375385) (lf 3375385))) (node (node (lf 1319057) (lf 6420241642551826022428) (lf 1319057) (lf 1319057)) (node (lf 1468220762757857351) (lf 8043744285419708792884) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15906726059) (lf 1098987168514752524) (lf 15906726059) (lf 15906726059)) (node (lf 3342667) (lf 1071947978161569828) (lf 3342667) (lf 3342667))) (node (node (lf 105015105904807) (lf 8855419025868775440412) (lf 105015105904807) (lf 105015105904807)) (node (lf 122609439662223) (lf 111061479538700) (lf 122609439662223) (lf 122609439662223)) (node (lf 16846315731) (lf 130851414065166) (lf 16846315731) (lf 16846315731)) (node (lf 5756068777307456864272) (lf 135251071254566) (lf 5756068777307456864272) (lf 5756068777307456864272)))) (node (node (node (lf 927837191354318991) (lf 8043618164838932889616) (lf 9224471044914414518380) (lf 927837191354318991)) (node (lf 9076653869361651826838) (lf 9150404808059149271080) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885015) (lf 945866981079924810) (lf 16711885015) (lf 16711885015)) (node (lf 139105067245757) (lf 16375513108) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 120407194837147) (lf 7527082313574408159256) (lf 120407194837147) (lf 120407194837147)) (node (lf 12684992669) (lf 8043699245025388494892) (lf 12684992669) (lf 12684992669)) (node (lf 6376087583) (lf 1098993765584617480) (lf 6376087583) (lf 6376087583)) (node (lf 3178789) (lf 135249997512726) (lf 3178789) (lf 3178789))) (node (node (lf 26940786663461) (lf 9297942725255005323292) (lf 26940786663461) (lf 26940786663461)) (node (lf 118761216090310) (lf 9371864826031473524794) (lf 118761216090310) (lf 118761216090310)) (node (lf 132507057627309) (lf 675618010907705358) (lf 132507057627309) (lf 132507057627309)) (node (lf 3408225) (lf 1098976173398310948) (lf 3408225) (lf 3408225))) (node (node (lf 3288719401) (lf 8043564129339985739806) (lf 3288719401) (lf 3288719401)) (node (lf 7583965201) (lf 1125988427059118094) (lf 7583965201) (lf 7583965201)) (node (lf 2023543) (lf 1071939182068416532) (lf 2023543) (lf 2023543)) (node (lf 6346382602065745772560) (lf 134151828045866) (lf 6346382602065745772560) (lf 6346382602065745772560)))) (node (node (node (lf 679957) (lf 9371909838938003128336) (lf 679957) (lf 679957)) (node (lf 12416524441) (lf 8043699242826365239336) (lf 12416524441) (lf 12416524441)) (node (lf 67626072629275) (lf 2416082952) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578824383) (lf 765694402843934742) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 85837127663781805736230924) (lf 9298059816646293913624) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17114325179) (lf 9371756733043346669614) (lf 17114325179) (lf 17114325179)) (node (lf 761937) (lf 108856348934156) (lf 761937) (lf 761937)) (node (lf 3457325) (lf 1098962979258662938) (lf 3457325) (lf 3457325))) (node (node (lf 102266259734699) (lf 7527109337371195686940) (lf 102266259734699) (lf 102266259734699)) (node (lf 1679437) (lf 9371909871923351961676) (lf 1679437) (lf 1679437)) (node (lf 140203907735759) (lf 8707538820807587446798) (lf 140203907735759) (lf 140203907735759)) (node (lf 3539313) (lf 1126010965704917028) (lf 3539313) (lf 3539313))) (node (node (lf 8855234388183685070992) (lf 8043618172535514284062) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119861130461395) (lf 129753177489428) (lf 119861130461395) (lf 119861130461395)) (node (lf 9372063017957968363734) (lf 115454224138260) (lf 9372063017957968363734) (lf 9372063017957968363734)) (node (lf 6346391609265000529936) (lf 134152364916786) (lf 6346391609265000529936) (lf 6346391609265000529936)))) (node (node (node (lf 3691192343) (lf 6641539518842936737816) (lf 3691192343) (lf 3691192343)) (node (lf 103916399583387) (lf 6641611587432091074604) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003407790235) (lf 1098960780235292680) (lf 138003407790235) (lf 138003407790235)) (node (lf 3416479) (lf 8781397859094644441110) (lf 3416479) (lf 3416479))) (node (node (lf 122606218076303) (lf 7526983236581629083676) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564833) (lf 7527109350565335220276) (lf 1564833) (lf 1564833)) (node (lf 1990887) (lf 137447141048332) (lf 1990887) (lf 1990887)) (node (lf 3506497) (lf 134150754304026) (lf 3506497) (lf 3506497))) (node (node (lf 129754184655018) (lf 7896125283639350624284) (lf 129754184655018) (lf 129754184655018)) (node (lf 61028197556239) (lf 88520752545800) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192107217) (lf 1071934784022020110) (lf 132507192107217) (lf 132507192107217)) (node (lf 3309947) (lf 1126035154961088548) (lf 3309947) (lf 3309947))) (node (node (lf 93091568025198314593337380) (lf 9298140884738121613342) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426781003847) (lf 10805788698) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 11408850964) (lf 2056315) (lf 2056315)) (node (lf 9297915697060171284496) (lf 9224471024023693590598) (lf 9297915697060171284496) (lf 9297915697060171284496))))) (node (node (node (node (lf 43432789811215) (lf 7379508356586416799760) (lf 9076897078030818508882) (lf 43432789811215)) (node (lf 105015642841255) (lf 6715425583125804515368) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798001593970114710) (lf 891806195512819754) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298289549712696230074) (lf 1062960569982205972) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 118759605141657) (lf 7379472332187444281368) (lf 118759605141657) (lf 118759605141657)) (node (lf 4094074925) (lf 7896026213243641315372) (lf 4094074925) (lf 4094074925)) (node (lf 16980353243) (lf 945853783786012680) (lf 16980353243) (lf 16980353243)) (node (lf 3490073) (lf 8707773012386257649686) (lf 3490073) (lf 3490073))) (node (node (lf 30239724216359) (lf 7527046286976412385308) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211393167559) (lf 9371783759039157452854) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846250187) (lf 1107996566926999564) (lf 16846250187) (lf 16846250187)) (node (lf 3375445) (lf 891806189405683748) (lf 3375445) (lf 3375445))) (node (node (lf 131403384971407) (lf 9372080982320913285148) (lf 131403384971407) (lf 131403384971407)) (node (lf 8191291231262545068174) (lf 129753177489420) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028083) (lf 9003083042754686468110) (lf 139104933028083) (lf 139104933028083)) (node (lf 6420151563962208682000) (lf 97867943788586) (lf 6420151563962208682000) (lf 6420151563962208682000)))) (node (node (node (lf 44531361882121) (lf 7896125277042280857616) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655833) (lf 8043618178033072422952) (lf 3825655833) (lf 3825655833)) (node (lf 14564368537) (lf 1062964971585765458) (lf 14564368537) (lf 14564368537)) (node (lf 9445872513900345131196) (lf 1099008059235991572) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 119857371906203) (lf 7379517368183718068248) (lf 119857371906203) (lf 119857371906203)) (node (lf 4228341815) (lf 8043708252224643252268) (lf 4228341815) (lf 4228341815)) (node (lf 8523604047) (lf 16375513096) (lf 8523604047) (lf 8523604047)) (node (lf 3211559) (lf 9003083047152732979222) (lf 3211559) (lf 3211559))) (node (node (lf 101166882300070) (lf 7379508363183486566428) (lf 101166882300070) (lf 101166882300070)) (node (lf 1486237360290627659) (lf 8855419042361449857082) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1080994218401956012) (lf 9529622542) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3514795) (lf 945864778902454308) (lf 3514795) (lf 3514795))) (node (node (lf 3288670225) (lf 8043591150937750011934) (lf 3288670225) (lf 3288670225)) (node (lf 14027448465) (lf 17247272980) (lf 14027448465) (lf 14027448465)) (node (lf 136905775538391) (lf 84664811470868) (lf 136905775538391) (lf 136905775538391)) (node (lf 6862891436130552741904) (lf 9076861027243566923818) (lf 6862891436130552741904) (lf 6862891436130552741904)))) (node (node (node (lf 417819) (lf 6346382606463792283672) (lf 417819) (lf 417819)) (node (lf 1531963) (lf 8043708250025619996712) (lf 1531963) (lf 1531963)) (node (lf 138003542139091) (lf 111055640625160) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445881521099197104318) (lf 945838390623109142) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 17044242358287) (lf 7896161310237346398232) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819226783) (lf 8855337970971087274030) (lf 12819226783) (lf 12819226783)) (node (lf 1827037) (lf 129749619998732) (lf 1827037) (lf 1827037)) (node (lf 3424565) (lf 93468823470106) (lf 3424565) (lf 3424565))) (node (node (lf 128655344124075) (lf 8043618171436002656284) (lf 128655344124075) (lf 128655344124075)) (node (lf 12249124504285802504204) (lf 9371900865823608832078) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 131407411798191) (lf 9224047654872394416142) (lf 131407411798191) (lf 131407411798191)) (node (lf 3309943) (lf 1098993765584617508) (lf 3309943) (lf 3309943))) (node (node (lf 3959873587) (lf 9371783745845017919518) (lf 3959873587) (lf 3959873587)) (node (lf 48933972369429) (lf 945844442500841494) (lf 48933972369429) (lf 48933972369429)) (node (lf 9372063017957162926262) (lf 134148203511828) (lf 9372063017957162926262) (lf 9372063017957162926262)) (node (lf 7600770206279531741200) (lf 111063962566726) (lf 7600770206279531741200) (lf 7600770206279531741200)))) (node (node (node (lf 3691241495) (lf 7822131139562495524888) (lf 3691241495) (lf 3691241495)) (node (lf 105015911276699) (lf 7600842279266732589100) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029609626) (lf 10334978056) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3547567) (lf 8707628897198181531670) (lf 3547567) (lf 3547567))) (node (node (lf 8191075032088930599054) (lf 8043492070646436053020) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1515697) (lf 7822320306140008218676) (lf 1515697) (lf 1515697)) (node (lf 892965) (lf 909818389160312844) (lf 892965) (lf 892965)) (node (lf 3211591) (lf 9003074042152501477402) (lf 3211591) (lf 3211591))) (node (node (lf 34637770743847) (lf 7896134290838605381660) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405666967755) (lf 93469293232136) (lf 131405666967755) (lf 131405666967755)) (node (lf 1153054011731837136) (lf 91268994875406) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3416479) (lf 7453286337776762372134) (lf 3416479) (lf 3416479))) (node (node (lf 134702859460787) (lf 6715389554328785485864) (lf 134702859460787) (lf 134702859460787)) (node (lf 119311441748167) (lf 93469293232164) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827243499579) (lf 891810587452260372) (lf 69827243499579) (lf 69827243499579)) (node (lf 6715389541134645952528) (lf 130855440597066) (lf 6715389541134645952528) (lf 6715389541134645952528)))))) (node (node (node (node (node (lf 40133852274697) (lf 7822194185559232315408) (lf 9003083075740035301450) (lf 40133852274697)) (node (lf 1499191) (lf 7822194198753371848744) (lf 1499191) (lf 1499191)) (node (lf 135804653068499) (lf 1318948) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204713140443) (lf 1071954575231434772) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 117658348617879) (lf 6420223625954293252120) (lf 117658348617879) (lf 117658348617879)) (node (lf 138001260109995) (lf 6862999537914772619308) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241869901) (lf 294920) (lf 6241869901) (lf 6241869901)) (node (lf 3244303) (lf 7453286328980669349910) (lf 3244303) (lf 3244303))) (node (node (lf 270367) (lf 7379454319987958022172) (lf 270367) (lf 270367)) (node (lf 1679561) (lf 9371864822732938641460) (lf 1679561) (lf 1679561)) (node (lf 16577781959) (lf 891810587452260364) (lf 16577781959) (lf 16577781959)) (node (lf 3457353) (lf 765703198936973348) (lf 3457353) (lf 3457353))) (node (node (lf 61026049777679) (lf 7896161312436369653788) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609439695047) (lf 10804690956) (lf 122609439695047) (lf 122609439695047)) (node (lf 16577896691) (lf 111060204470286) (lf 16577896691) (lf 16577896691)) (node (lf 3359103) (lf 8707755006783841157158) (lf 3359103) (lf 3359103)))) (node (node (node (lf 96217938927759) (lf 8043591143241168617488) (lf 137454792163436) (lf 96217938927759)) (node (lf 105015642742935) (lf 7896017203845363302440) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 11946696754) (lf 5973385289) (lf 5973385289)) (node (lf 68727732019261) (lf 1062964968028782612) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3959660571) (lf 6715398552731947221016) (lf 3959660571) (lf 3959660571)) (node (lf 12685107381) (lf 7896044227642150830124) (lf 12685107381) (lf 12685107381)) (node (lf 16980353229) (lf 1062958370958917640) (lf 16980353229) (lf 16980353229)) (node (lf 3473693) (lf 8781596017478249103382) (lf 3473693) (lf 3473693))) (node (node (lf 127005875314855) (lf 9297933718055750565916) (lf 127005875314855) (lf 127005875314855)) (node (lf 126458200129735) (lf 9371873831031705026614) (lf 126458200129735) (lf 126458200129735)) (node (lf 7584194637) (lf 1098993765584617484) (lf 7584194637) (lf 7584194637)) (node (lf 3359063) (lf 1098971775351734308) (lf 3359063) (lf 3359063))) (node (node (lf 8781505959783715651750) (lf 7895963155152276619294) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465229) (lf 747686058359308302) (lf 5436465229) (lf 5436465229)) (node (lf 136905641074869) (lf 765694402843820052) (lf 136905641074869) (lf 136905641074869)) (node (lf 7600743184681767469072) (lf 8707773023381373927466) (lf 7600743184681767469072) (lf 7600743184681767469072)))) (node (node (node (lf 114910844559503) (lf 7896134284241535614992) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416639157) (lf 7896107275837910876200) (lf 12416639157) (lf 12416639157)) (node (lf 67626206978075) (lf 1342275592) (lf 67626206978075) (lf 67626206978075)) (node (lf 115457138711704186634616894) (lf 693636808403271702) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 33537051025429) (lf 9371765728147973521432) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341879) (lf 8043744281021662281772) (lf 8523341879) (lf 8523341879)) (node (lf 14967070879) (lf 9529573388) (lf 14967070879) (lf 14967070879)) (node (lf 3162411) (lf 801725399423025178) (lf 3162411) (lf 3162411))) (node (node (lf 1400875) (lf 8043591149838238384156) (lf 1400875) (lf 1400875)) (node (lf 129207314784459) (lf 8855392028460266979400) (lf 129207314784459) (lf 129207314784459)) (node (lf 1648379043718479918) (lf 6124994650483552600078) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3285391) (lf 1107994367903711268) (lf 3285391) (lf 3285391))) (node (node (lf 16174686383) (lf 8043600158137004769310) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 97867339808788) (lf 14027399313) (lf 14027399313)) (node (lf 136905775440087) (lf 10334978068) (lf 136905775440087) (lf 136905775440087)) (node (lf 7895909104260166680592) (lf 8707773027779420438578) (lf 7895909104260166680592) (lf 7895909104260166680592)))) (node (node (node (lf 5704458261) (lf 7526974227183351070744) (lf 5704458261) (lf 5704458261)) (node (lf 67623924949019) (lf 8043735271623384268840) (lf 67623924949019) (lf 67623924949019)) (node (lf 122610245066907) (lf 135247849226248) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056881) (lf 1107967979624366102) (lf 1056881) (lf 1056881))) (node (node (lf 52231030431771) (lf 9371909843336049639448) (lf 52231030431771) (lf 52231030431771)) (node (lf 516145) (lf 9371873826633658515502) (lf 516145) (lf 516145)) (node (lf 1810641) (lf 945838390622994444) (lf 1810641) (lf 1810641)) (node (lf 3391803) (lf 108861986488346) (lf 3391803) (lf 3391803))) (node (node (lf 59926403964941) (lf 7600959364060951412764) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306960629963) (lf 9298239993616737894484) (lf 130306960629963) (lf 130306960629963)) (node (lf 9372026984762365821102) (lf 84671925010446) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3506553) (lf 16509747236) (lf 3506553) (lf 3506553))) (node (node (lf 1089973376620331187) (lf 9371873817837565493278) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 134704738771155) (lf 747686059164614682) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775554777) (lf 891803990382395412) (lf 136905775554777) (lf 136905775554777)) (node (lf 6641584550441164013584) (lf 130855172161606) (lf 6641584550441164013584) (lf 6641584550441164013584))))) (node (node (node (node (lf 42333143965709) (lf 9371720687753653223440) (lf 130855977467986) (lf 42333143965709)) (node (lf 93696104730989123407855654) (lf 6641611585233067819048) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164759) (lf 1157518573862993958) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204578791611) (lf 13288128532) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 13745439023113) (lf 7527028270378879615000) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150620029098) (lf 7822230229749414133804) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369941) (lf 801731996492808200) (lf 8389369941) (lf 8389369941)) (node (lf 3490065) (lf 8781451902290172985366) (lf 3490065) (lf 3490065))) (node (node (lf 1319071) (lf 7895963154052764991516) (lf 1319071) (lf 1319071)) (node (lf 1630279) (lf 9371873829932193398836) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 909835981346619404) (lf 16040960235) (lf 16040960235)) (node (lf 3244363) (lf 945847186716147748) (lf 3244363) (lf 3244363))) (node (node (lf 97318524477583) (lf 8855401011470265925660) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439694991) (lf 93469293232140) (lf 122609439694991) (lf 122609439694991)) (node (lf 16846348531) (lf 9076743918260092289038) (lf 16846348531) (lf 16846348531)) (node (lf 3473791) (lf 129753513033766) (lf 3473791) (lf 3473791)))) (node (node (node (lf 95668115996815) (lf 7527109330774125920272) (lf 137455329034356) (lf 95668115996815)) (node (lf 9076653869361651925158) (lf 7822239234749645635624) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901657) (lf 1071965573770756166) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672121417788) (lf 1126015363751493652) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 50031738740763) (lf 6715425574329711493144) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058221) (lf 7600977387255553949740) (lf 12685058221) (lf 12685058221)) (node (lf 6376087639) (lf 1126010965704917000) (lf 6376087639) (lf 6376087639)) (node (lf 3473695) (lf 129752439291926) (lf 3473695) (lf 3473695))) (node (node (lf 126455515512999) (lf 7527055294175667142684) (lf 126455515512999) (lf 126455515512999)) (node (lf 1477229061658451976) (lf 7600977394952135344186) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 139104127639757) (lf 15972810764) (lf 139104127639757) (lf 139104127639757)) (node (lf 3539291) (lf 11945787428) (lf 3539291) (lf 3539291))) (node (node (lf 8781505959233624260750) (lf 7600833264370896437278) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436448785) (lf 945844441963970574) (lf 5436448785) (lf 5436448785)) (node (lf 1117027414004367540) (lf 945838390622994452) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 9371630615761105649680) (lf 9224317886243199926314) (lf 9371630615761105649680) (lf 9371630615761105649680)))) (node (node (node (lf 188437) (lf 9298113855443775946768) (lf 188437) (lf 188437)) (node (lf 12416622761) (lf 7600977385056530694184) (lf 12416622761) (lf 12416622761)) (node (lf 67626072694859) (lf 909805195020582920) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578889951) (lf 84672461881366) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 51131384569883) (lf 7822320290746845429784) (lf 51131384569883) (lf 51131384569883)) (node (lf 12819325111) (lf 7527082325669036064814) (lf 12819325111) (lf 12819325111)) (node (lf 17114587343) (lf 84664140333068) (lf 17114587343) (lf 17114587343)) (node (lf 3309867) (lf 10335059994) (lf 3309867) (lf 3309867))) (node (node (lf 163831125213227) (lf 7896026204447548293148) (lf 163831125213227) (lf 163831125213227)) (node (lf 128656686547147) (lf 8043735291414593568844) (lf 128656686547147) (lf 128656686547147)) (node (lf 140203907735783) (lf 7453160223793056235534) (lf 140203907735783) (lf 140203907735783)) (node (lf 3457393) (lf 1062960569982205988) (lf 3457393) (lf 3457393))) (node (node (lf 11879653521) (lf 7600896314765679738910) (lf 11879653521) (lf 11879653521)) (node (lf 50033618231379) (lf 115457378631700) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204310323415) (lf 97859890610196) (lf 140204310323415) (lf 140204310323415)) (node (lf 9297861653864642740240) (lf 9002956961756329164850) (lf 9297861653864642740240) (lf 9297861653864642740240)))) (node (node (node (lf 46732801187861) (lf 9371648634557661675544) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916399648939) (lf 9298122875837170237480) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003407855819) (lf 945838390622994440) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105585) (lf 7305658333195195957270) (lf 2105585) (lf 2105585))) (node (node (lf 86441664369572614550765582) (lf 6641539521041959993372) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564861) (lf 7527091336166825705524) (lf 1564861) (lf 1564861)) (node (lf 1712289) (lf 111055640756236) (lf 1712289) (lf 1712289)) (node (lf 3408193) (lf 8781596019677272358938) (lf 3408193) (lf 3408193))) (node (node (lf 130304007577771) (lf 9298059818845317169180) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 137449759055994) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991998988336) (lf 891790796242845710) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3219847) (lf 1126029657402867748) (lf 3219847) (lf 3219847))) (node (node (lf 1482805) (lf 9298122870339612098590) (lf 1482805) (lf 1482805)) (node (lf 16443449557) (lf 909815645750247450) (lf 16443449557) (lf 16443449557)) (node (lf 9445854497302812229816) (lf 891806189405683732) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 7822176171160722800656) (lf 9003074066341757288518) (lf 7822176171160722800656) (lf 7822176171160722800656))))) (node (node (node (node (lf 1207006484530069517) (lf 7527055287578597376016) (lf 9003074072938827055186) (lf 1207006484530069517)) (node (lf 135802102669491) (lf 7822203205952626606120) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571222) (lf 11141390374) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372081034555501134010) (lf 1126008766681628692) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 84628054252200188107194376) (lf 8855193843688383250456) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094124077) (lf 6863008545114027376684) (lf 4094124077) (lf 4094124077)) (node (lf 8389369885) (lf 11408850952) (lf 8389369885) (lf 8389369885)) (node (lf 3408153) (lf 9002902903167637831702) (lf 3408153) (lf 3408153))) (node (node (lf 29140078370853) (lf 6641602571436743295004) (lf 29140078370853) (lf 29140078370853)) (node (lf 179225630408775) (lf 9371909858729212428340) (lf 179225630408775) (lf 179225630408775)) (node (lf 16846282987) (lf 945866977925742604) (lf 16846282987) (lf 16846282987)) (node (lf 3391821) (lf 1107976775717404708) (lf 3391821) (lf 3391821))) (node (node (lf 96218744414351) (lf 9150566931048665137180) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405532684431) (lf 115459526115340) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315699) (lf 134149948997646) (lf 16846315699) (lf 16846315699)) (node (lf 5829855753602429288464) (lf 137450094542886) (lf 5829855753602429288464) (lf 5829855753602429288464)))) (node (node (node (lf 113261375897743) (lf 7822320286348798918672) (lf 113261375897743) (lf 113261375897743)) (node (lf 9076653868811560468630) (lf 7527109343968265453608) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384921) (lf 13557309514) (lf 14564384921) (lf 14564384921)) (node (lf 139105067180221) (lf 16509747220) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 120409073885339) (lf 7896017195049270280216) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091053) (lf 9371864818334892130348) (lf 16980091053) (lf 16980091053)) (node (lf 6376054863) (lf 1108000964973576200) (lf 6376054863) (lf 6376054863)) (node (lf 3195173) (lf 137449020801046) (lf 3195173) (lf 3195173))) (node (node (lf 31338833174565) (lf 9371729701549977747484) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663051) (lf 7822347331036307374138) (lf 1663051) (lf 1663051)) (node (lf 139104127393965) (lf 78067741655054) (lf 139104127393965) (lf 139104127393965)) (node (lf 3440993) (lf 1107983372787269668) (lf 3440993) (lf 3440993))) (node (node (lf 3288719377) (lf 6715425577628246376478) (lf 3288719377) (lf 3288719377)) (node (lf 14027448525) (lf 88520752545812) (lf 14027448525) (lf 14027448525)) (node (lf 69826975031351) (lf 1098960780235292692) (lf 69826975031351) (lf 69826975031351)) (node (lf 6420169578360718196752) (lf 135251339690026) (lf 6420169578360718196752) (lf 6420169578360718196752)))) (node (node (node (lf 221207) (lf 9371927853336512643088) (lf 221207) (lf 221207)) (node (lf 16711622825) (lf 9371864816135868874792) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357961242) (lf 93461307097096) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445881521099734106334) (lf 801723200399769622) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 990895282853224602) (lf 7896134288639582126104) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819292335) (lf 7822239238048180518958) (lf 12819292335) (lf 12819292335)) (node (lf 1056861) (lf 111055640625164) (lf 1056861) (lf 1056861)) (node (lf 3506477) (lf 1107970178647621658) (lf 3506477) (lf 3506477))) (node (node (lf 1053944579064430763) (lf 7600896313666168111132) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 59928551710733) (lf 9371927886321861476428) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203907735727) (lf 8781325797102559870990) (lf 140203907735727) (lf 140203907735727)) (node (lf 3228023) (lf 14093533220) (lf 3228023) (lf 3228023))) (node (node (lf 1466419) (lf 8855274911780210950174) (lf 1466419) (lf 1466419)) (node (lf 133055269994707) (lf 137449758998548) (lf 133055269994707) (lf 133055269994707)) (node (lf 9372063017957968363702) (lf 294932) (lf 9372063017957968363702) (lf 9372063017957968363702)) (node (lf 6420178585559972954128) (lf 135251876560946) (lf 6420178585559972954128) (lf 6420178585559972954128)))) (node (node (node (lf 30238650343447) (lf 6862900447727854010392) (lf 30238650343447) (lf 30238650343447)) (node (lf 138001394393259) (lf 6862972516317008347180) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029675210) (lf 1125982378402168840) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3449251) (lf 7453250300183650320406) (lf 3449251) (lf 3449251))) (node (node (lf 105014031999119) (lf 7600770212876601507868) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548473) (lf 7600896326860307644468) (lf 1548473) (lf 1548473)) (node (lf 1990891) (lf 765703198936973324) (lf 1990891) (lf 1990891)) (node (lf 3522881) (lf 135250265948186) (lf 3522881) (lf 3522881))) (node (node (lf 129754989961386) (lf 8043699236229295472668) (lf 129754989961386) (lf 129754989961386)) (node (lf 61028197523471) (lf 88521021014024) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192107185) (lf 1107963581577854990) (lf 132507192107185) (lf 132507192107185)) (node (lf 3342715) (lf 7748398214159633039398) (lf 3342715) (lf 3342715))) (node (node (lf 93091568025198314593337364) (lf 9371927861033094037534) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 47834326425623) (lf 1062938033081122842) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827377979483) (lf 1062942977795899412) (lf 69827377979483) (lf 69827377979483)) (node (lf 9371702673355143708688) (lf 115462277578826) (lf 9371702673355143708688) (lf 9371702673355143708688))))) (node (node (node (node (lf 43433863553039) (lf 7527082309176361648144) (lf 9224471030620763357266) (lf 43433863553039)) (node (lf 105015642841239) (lf 7379508369780556333096) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 945849391041364010) (lf 1777753) (lf 1777753)) (node (lf 9372076526007534436538) (lf 1098989367538040852) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1269787) (lf 7527046284777389129752) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 8043600165833586163756) (lf 4094074909) (lf 4094074909)) (node (lf 14832853149) (lf 11945787400) (lf 14832853149) (lf 14832853149)) (node (lf 3522841) (lf 8781559988681230073878) (lf 3522841) (lf 3522841))) (node (node (lf 161631296618535) (lf 7600833263271384809500) (lf 161631296618535) (lf 161631296618535)) (node (lf 127008023060679) (lf 7822338321638029361206) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846250155) (lf 1126010965704917004) (lf 16846250155) (lf 16846250155)) (node (lf 3391829) (lf 909820588183601188) (lf 3391829) (lf 3391829))) (node (node (lf 105015105872015) (lf 6346436652957855711262) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781587041621250719886) (lf 137449758998540) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 139104664576213) (lf 9076897040647423164430) (lf 139104664576213) (lf 139104664576213)) (node (lf 6641512492847125954576) (lf 9002812842170206535722) (lf 6641512492847125954576) (lf 6641512492847125954576)))) (node (node (node (lf 44533509398537) (lf 8043699229632225706000) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825639465) (lf 9371783751342576058408) (lf 3825639465) (lf 3825639465)) (node (lf 16711885001) (lf 1108000967859552338) (lf 16711885001) (lf 16711885001)) (node (lf 9445872513900345000124) (lf 1099009158747635732) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 981886983952629915) (lf 7600878297068635340824) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228341807) (lf 9371873825534146887724) (lf 4228341807) (lf 4228341807)) (node (lf 8523603999) (lf 16509747208) (lf 8523603999) (lf 8523603999)) (node (lf 3227943) (lf 9224443976037650251798) (lf 3227943) (lf 3227943))) (node (node (lf 11812544678) (lf 7527082315773431414812) (lf 11812544678) (lf 11812544678)) (node (lf 181424653697099) (lf 9150566947541339553850) (lf 181424653697099) (lf 181424653697099)) (node (lf 1135037413930401964) (lf 1062927584632930318) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3539297) (lf 13288128548) (lf 3539297) (lf 3539297))) (node (node (lf 7583703057) (lf 6863008537417445982238) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 91270269943828) (lf 14027432137) (lf 14027432137)) (node (lf 136905775538359) (lf 747682203089190932) (lf 136905775538359) (lf 136905775538359)) (node (lf 7379400270195359711248) (lf 9076897056040585953322) (lf 7379400270195359711248) (lf 7379400270195359711248)))) (node (node (node (lf 679963) (lf 6641530511643681980440) (lf 679963) (lf 679963)) (node (lf 67624059232283) (lf 8855364989270316662824) (lf 67624059232283) (lf 67624059232283)) (node (lf 121510733439131) (lf 115454224007176) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445881518900173848766) (lf 10066624534) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 34636696870935) (lf 8855392002071987912728) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325167) (lf 7822338317239982850094) (lf 17114325167) (lf 17114325167)) (node (lf 1827033) (lf 130849265844236) (lf 1827033) (lf 1827033)) (node (lf 3506485) (lf 7748434236359582302234) (lf 3506485) (lf 3506485))) (node (node (lf 1417261) (lf 8855274910680699322396) (lf 1417261) (lf 1417261)) (node (lf 14027432139) (lf 9371927887421373104206) (lf 14027432139) (lf 14027432139)) (node (lf 140203773452495) (lf 693632410356760590) (lf 140203773452495) (lf 140203773452495)) (node (lf 3408249) (lf 1126015363751493668) (lf 3408249) (lf 3408249))) (node (node (lf 102816619602099) (lf 7600977379558972555294) (lf 102816619602099) (lf 102816619602099)) (node (lf 51132995624981) (lf 10805755926) (lf 51132995624981) (lf 51132995624981)) (node (lf 9372058511608756486326) (lf 135247849357332) (lf 9372058511608756486326) (lf 9372058511608756486326)) (node (lf 7822131135164449013776) (lf 9002920943954426413126) (lf 7822131135164449013776) (lf 7822131135164449013776)))) (node (node (node (lf 5838725143) (lf 8043492068447412797464) (lf 5838725143) (lf 5838725143)) (node (lf 138001528610995) (lf 7822203208151649861676) (lf 138001528610995) (lf 138001528610995)) (node (lf 9224362949183415074970) (lf 93461307228168) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178765) (lf 8781415873493153955862) (lf 3178765) (lf 3178765))) (node (node (lf 8191210140627843104918) (lf 9297870667660967264284) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1515681) (lf 7600977391653600460852) (lf 1515681) (lf 1515681)) (node (lf 958501) (lf 1062940778772611084) (lf 958501) (lf 958501)) (node (lf 3227975) (lf 9076861018447473901594) (lf 3227975) (lf 3227975))) (node (node (lf 25841409253391) (lf 8043708243428550230044) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858300559) (lf 97867339808776) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153054011731837104) (lf 93468018163726) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 3441021) (lf 97867675353126) (lf 3441021) (lf 3441021))) (node (node (lf 103366442524850) (lf 6862963506918730334248) (lf 103366442524850) (lf 103366442524850)) (node (lf 135804250415315) (lf 97867339808804) (lf 135804250415315) (lf 135804250415315)) (node (lf 1702429936701104218) (lf 909824986230177812) (lf 1702429936701104218) (lf 1702429936701104218)) (node (lf 6862963493724590800912) (lf 134153975529546) (lf 6862963493724590800912) (lf 6862963493724590800912)))))) (node (node (node (node (node (lf 40134926016521) (lf 7895981161854204739600) (lf 9076897073632771997770) (lf 40134926016521)) (node (lf 34638307680295) (lf 7895981175048344272936) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976631447) (lf 2105380) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204713140411) (lf 1098976173398310932) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 963870386419859607) (lf 6641584554839210524696) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 138001260109979) (lf 7379508371979579588652) (lf 138001260109979) (lf 138001260109979)) (node (lf 8389369947) (lf 129749620129800) (lf 8389369947) (lf 8389369947)) (node (lf 3293455) (lf 7748434234160559046678) (lf 3293455) (lf 3293455))) (node (node (lf 270365) (lf 7527028272577902870556) (lf 270365) (lf 270365)) (node (lf 1745097) (lf 7822347327737772490804) (lf 1745097) (lf 1745097)) (node (lf 16577781927) (lf 909824986230177804) (lf 16577781927) (lf 16577781927)) (node (lf 3490121) (lf 801731996492808228) (lf 3490121) (lf 3490121))) (node (node (lf 91277957943850287122137102) (lf 8043735265026314502172) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532717255) (lf 88521021014028) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 9002920913168100835342) (lf 16846332147) (lf 16846332147)) (node (lf 3383707) (lf 111061815083046) (lf 3383707) (lf 3383707)))) (node (node (node (lf 113810124972175) (lf 9371756716550672252944) (lf 134156391448686) (lf 113810124972175)) (node (lf 135802505322663) (lf 9371756729744811786280) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385241) (lf 1062947379399721010) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672658419804) (lf 1071972167417741332) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 50031738724379) (lf 7379481339386699038744) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 8043618180232095678508) (lf 12685107373) (lf 12685107373)) (node (lf 14832738461) (lf 945866977925742600) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 9002956946363166375958) (lf 3490077) (lf 3490077))) (node (node (lf 127005875364007) (lf 9371720694350722990108) (lf 127005875364007) (lf 127005875364007)) (node (lf 126458200178887) (lf 7896161326730020814902) (lf 126458200178887) (lf 126458200178887)) (node (lf 7584194605) (lf 1108000964973576204) (lf 7584194605) (lf 7584194605)) (node (lf 3424599) (lf 891810587452260388) (lf 3424599) (lf 3424599))) (node (node (lf 8781442908838841073806) (lf 6420241643651337650206) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436465225) (lf 765700456868823054) (lf 5436465225) (lf 5436465225)) (node (lf 139104664330421) (lf 801723200399654932) (lf 139104664330421) (lf 139104664330421)) (node (lf 7822104113566684741648) (lf 9076707904856236048426) (lf 7822104113566684741648) (lf 7822104113566684741648)))) (node (node (node (lf 114359947894926) (lf 8043708236831480463376) (lf 114359947894926) (lf 114359947894926)) (node (lf 12416639145) (lf 8855337967672552390696) (lf 12416639145) (lf 12416639145)) (node (lf 52232909905947) (lf 2416017416) (lf 52232909905947) (lf 52232909905947)) (node (lf 115457138711704186097745982) (lf 6272586621870053474326) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 51129237069845) (lf 7379535382582227583000) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228243487) (lf 9298122878036193493036) (lf 4228243487) (lf 4228243487)) (node (lf 14967038159) (lf 1071934784021839884) (lf 14967038159) (lf 14967038159)) (node (lf 3195179) (lf 891797393312612378) (lf 3195179) (lf 3195179))) (node (node (lf 32438747504683) (lf 9371756723147742019612) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314800843) (lf 9298113886230101524552) (lf 129207314800843) (lf 129207314800843)) (node (lf 1648386740299874350) (lf 6272568603073497448462) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3309935) (lf 1126008766681628708) (lf 3309935) (lf 3309935))) (node (node (lf 11879686313) (lf 9297978755151535980574) (lf 11879686313) (lf 11879686313)) (node (lf 16174948497) (lf 108862456250388) (lf 16174948497) (lf 16174948497)) (node (lf 136905775440055) (lf 1125984577425457172) (lf 136905775440055) (lf 136905775440055)) (node (lf 8043483056850111528976) (lf 115460666966066) (lf 8043483056850111528976) (lf 8043483056850111528976)))) (node (node (node (lf 29139004497941) (lf 7895909108658213191704) (lf 29139004497941) (lf 29139004497941)) (node (lf 67623924883483) (lf 9298113868637915480104) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003676356811) (lf 137447140917256) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105599) (lf 1125982378402283542) (lf 2105599) (lf 2105599))) (node (node (lf 34636696838159) (lf 9298239960631389061144) (lf 34636696838159) (lf 34636696838159)) (node (lf 1056831) (lf 7896161322331974303790) (lf 1056831) (lf 1056831)) (node (lf 1810593) (lf 10066509836) (lf 1810593) (lf 1810593)) (node (lf 3473723) (lf 9076689881661633511450) (lf 3473723) (lf 3473723))) (node (node (lf 59926403915789) (lf 7822320292945868685340) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906513101) (lf 9372081014206750490710) (lf 15906513101) (lf 15906513101)) (node (lf 9372026984762097385646) (lf 8781343811501069385742) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3539321) (lf 16778215460) (lf 3539321) (lf 3539321))) (node (node (lf 133053122248883) (lf 7896161313535881281566) (lf 133053122248883) (lf 133053122248883)) (node (lf 14832804051) (lf 765700457674129434) (lf 14832804051) (lf 14832804051)) (node (lf 136905641107641) (lf 945847186716147732) (lf 136905641107641) (lf 136905641107641)) (node (lf 7379454313390888255504) (lf 134153707094086) (lf 7379454313390888255504) (lf 7379454313390888255504))))) (node (node (node (node (lf 42334217707533) (lf 6641611572038928285712) (lf 134154512400466) (lf 42334217707533)) (node (lf 93696104730989123407855638) (lf 7379481348182792060968) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 801732003941990438) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204578660539) (lf 1062958370958917652) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 31337759285257) (lf 7600815246673852039192) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150620029082) (lf 7896017206044386557996) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241820701) (lf 945847186716147720) (lf 6241820701) (lf 6241820701)) (node (lf 3522833) (lf 9002812831175090257942) (lf 3522833) (lf 3522833))) (node (node (lf 1319069) (lf 8043537106642709839900) (lf 1319069) (lf 1319069)) (node (lf 47834058006599) (lf 8043735278220454035508) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846266603) (lf 13288128524) (lf 16846266603) (lf 16846266603)) (node (lf 3260747) (lf 11140382756) (lf 3260747) (lf 3260747))) (node (node (lf 131403519221927) (lf 9298122869240100470812) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405532717199) (lf 97867339808780) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880275) (lf 9224317870850037137422) (lf 16577880275) (lf 16577880275)) (node (lf 3506559) (lf 130853024677926) (lf 3506559) (lf 3506559)))) (node (node (node (lf 113260302041231) (lf 7600896307069098344464) (lf 9003083094431732973676) (lf 113260302041231)) (node (lf 9076653869361651925142) (lf 7896026211044618059816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384981) (lf 1126008769299300422) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792886373586534460) (lf 15838576660) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107389979) (lf 6862999526919656341528) (lf 6107389979) (lf 6107389979)) (node (lf 12685058205) (lf 7822338316140471222316) (lf 12685058205) (lf 12685058205)) (node (lf 6376087631) (lf 14093533192) (lf 6376087631) (lf 6376087631)) (node (lf 3490079) (lf 130851950936086) (lf 3490079) (lf 3490079))) (node (node (lf 126456052383911) (lf 7600842270470639566876) (lf 126456052383911) (lf 126456052383911)) (node (lf 14027399367) (lf 7822338323837052616762) (lf 14027399367) (lf 14027399367)) (node (lf 139104396091597) (lf 1071986461069115404) (lf 139104396091597) (lf 139104396091597)) (node (lf 3318163) (lf 1062947375842476068) (lf 3318163) (lf 3318163))) (node (node (lf 1450033) (lf 8043555122140730982430) (lf 1450033) (lf 1450033)) (node (lf 7583965257) (lf 1062938032275816462) (lf 7583965257) (lf 7583965257)) (node (lf 1135041812513849524) (lf 10066509844) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 5829873768000938803216) (lf 129753781469226) (lf 5829873768000938803216) (lf 5829873768000938803216)))) (node (node (node (lf 221205) (lf 9371900831738748370960) (lf 221205) (lf 221205)) (node (lf 12416622745) (lf 7822338313941447966760) (lf 12416622745) (lf 12416622745)) (node (lf 50033349713947) (lf 9529573384) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578889919) (lf 8707556839604143472662) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 85837127663781805736280084) (lf 7896107267041817853976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819325103) (lf 7600869301964008489006) (lf 12819325103) (lf 12819325103)) (node (lf 14966972575) (lf 2416082956) (lf 14966972575) (lf 14966972575)) (node (lf 3326251) (lf 1062934181702828058) (lf 3326251) (lf 3326251))) (node (node (lf 163831125229611) (lf 8043600157037493141532) (lf 163831125229611) (lf 163831125229611)) (node (lf 128657491853515) (lf 9371900864724097204300) (lf 128657491853515) (lf 128657491853515)) (node (lf 132507192058063) (lf 7748308128972945932302) (lf 132507192058063) (lf 132507192058063)) (node (lf 3482023) (lf 1098989367538040868) (lf 3482023) (lf 3482023))) (node (node (lf 16174686377) (lf 7822257243650597011486) (lf 16174686377) (lf 16174686377)) (node (lf 120410953392339) (lf 1318932) (lf 120410953392339) (lf 120410953392339)) (node (lf 140204310323383) (lf 108856349065236) (lf 140204310323383) (lf 140204310323383)) (node (lf 9371648630159615164432) (lf 129754318340146) (lf 9371648630159615164432) (lf 9371648630159615164432)))) (node (node (node (lf 1237015) (lf 6198817661073102192664) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 9371927866530652176424) (lf 103916399648923) (lf 103916399648923)) (node (lf 120410684874907) (lf 10066509832) (lf 120410684874907) (lf 120410684874907)) (node (lf 3219847) (lf 91269531746326) (lf 3219847) (lf 3219847))) (node (node (lf 87421577519247) (lf 6715326497336932417564) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564857) (lf 7896026217641687826484) (lf 1564857) (lf 1564857)) (node (lf 9445732885817342951584) (lf 294924) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3440961) (lf 129752707727386) (lf 3440961) (lf 3440961))) (node (node (lf 130304812884139) (lf 7600977378459460927516) (lf 130304812884139) (lf 130304812884139)) (node (lf 61028197556295) (lf 88520215609352) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323012656) (lf 909805195020763150) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3244411) (lf 1108019656671526948) (lf 3244411) (lf 3244411))) (node (node (lf 64324987412517) (lf 8855419026968287068190) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443482325) (lf 945844442769276954) (lf 16443482325) (lf 16443482325)) (node (lf 1153058410315055288) (lf 909820588183601172) (lf 1153058410315055288) (lf 1153058410315055288)) (node (lf 7895963147455695224848) (lf 9003083073541012045894) (lf 7895963147455695224848) (lf 7895963147455695224848))))) (node (node (node (node (lf 1207006484530167821) (lf 7822203192758487072784) (lf 9003083080138081812562) (lf 1207006484530167821)) (node (lf 101717107859607) (lf 8043564134837543878696) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076770979996205891734) (lf 1125991177113255974) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9372081034555501002938) (lf 945866977925742612) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 118757994471574) (lf 9371702677753190219800) (lf 118757994471574) (lf 118757994471574)) (node (lf 4094124061) (lf 7600878308063751618604) (lf 4094124061) (lf 4094124061)) (node (lf 14832853205) (lf 891810587452260360) (lf 14832853205) (lf 14832853205)) (node (lf 3424537) (lf 9224263832052555104278) (lf 3424537) (lf 3424537))) (node (node (lf 1315079681447624741) (lf 6862963500321660567580) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 179226167279687) (lf 9371927873127721943092) (lf 179226167279687) (lf 179226167279687)) (node (lf 16040943819) (lf 13556596748) (lf 16040943819) (lf 16040943819)) (node (lf 3457357) (lf 1125991174495322148) (lf 3457357) (lf 3457357))) (node (node (lf 131403384971431) (lf 9298140883638609985564) (lf 131403384971431) (lf 131403384971431)) (node (lf 131406606491791) (lf 141301337702412) (lf 131406606491791) (lf 131406606491791)) (node (lf 16309182643) (lf 137448483930126) (lf 16309182643) (lf 16309182643)) (node (lf 6198790635077291409424) (lf 7305712387385840779306) (lf 6198790635077291409424) (lf 6198790635077291409424)))) (node (node (node (lf 9346855575561) (lf 9371846788543219826704) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515577) (lf 7600896320263237877800) (lf 1515577) (lf 1515577)) (node (lf 14564368585) (lf 1071967772794011722) (lf 14564368585) (lf 14564368585)) (node (lf 139104664527069) (lf 16778215444) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 120409073901723) (lf 8043591147639215128600) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091037) (lf 7822347323339725979692) (lf 16980091037) (lf 16980091037)) (node (lf 8523604055) (lf 1126015363751493640) (lf 8523604055) (lf 8523604055)) (node (lf 3227941) (lf 8781713111068560949270) (lf 3227941) (lf 3227941))) (node (node (lf 22542605918217) (lf 6715425576528734748700) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033081294923) (lf 8043735281518988918842) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135039063399416012) (lf 765690004797292558) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3473761) (lf 1125997771565187108) (lf 3473761) (lf 3473761))) (node (node (lf 3288703017) (lf 6862999530218191224862) (lf 3288703017) (lf 3288703017)) (node (lf 14027448521) (lf 88521021014036) (lf 14027448521) (lf 14027448521)) (node (lf 1684415537855774774) (lf 1107967979624251412) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 6641530507245635469328) (lf 137450362978346) (lf 6641530507245635469328) (lf 6641530507245635469328)))) (node (node (node (lf 417815) (lf 5829873772398985314328) (lf 417815) (lf 417815)) (node (lf 16711622809) (lf 7822347321140702724136) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357895706) (lf 97859890479112) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445881521099734106302) (lf 891795194289356822) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 120958896832669) (lf 8855364980474223640600) (lf 120958896832669) (lf 120958896832669)) (node (lf 12819292319) (lf 9371765740242601426990) (lf 12819292319) (lf 12819292319)) (node (lf 729169) (lf 115454224007180) (lf 729169) (lf 729169)) (node (lf 3522863) (lf 1125984577425539098) (lf 3522863) (lf 3522863))) (node (node (lf 128654538801323) (lf 7822257242551085383708) (lf 128654538801323) (lf 128654538801323)) (node (lf 12249124504285802504266) (lf 7896161339924160348238) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132507191861423) (lf 9002686725987477143566) (lf 132507191861423) (lf 132507191861423)) (node (lf 3252619) (lf 1062964968028782628) (lf 3252619) (lf 3252619))) (node (node (lf 32439284441139) (lf 9150422816960100646942) (lf 32439284441139) (lf 32439284441139)) (node (lf 133055538430163) (lf 725164212468531222) (lf 133055538430163) (lf 133055538430163)) (node (lf 9372063017957968232630) (lf 129749620129812) (lf 9372063017957968232630) (lf 9372063017957968232630)) (node (lf 6862900443329807499280) (lf 137450899849266) (lf 6862900443329807499280) (lf 6862900443329807499280)))) (node (node (node (lf 47830836387863) (lf 7379409281792660979736) (lf 47830836387863) (lf 47830836387863)) (node (lf 138001394393243) (lf 7379481350381815316524) (lf 138001394393243) (lf 138001394393243)) (node (lf 8191345281055680184474) (lf 891797393312530440) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3482023) (lf 7748398205363540017174) (lf 3482023) (lf 3482023))) (node (node (lf 122606218043535) (lf 7822131141761518780444) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548465) (lf 8043618184630142189620) (lf 1548465) (lf 1548465)) (node (lf 16242262246) (lf 801731996492808204) (lf 16242262246) (lf 16242262246)) (node (lf 3547567) (lf 137449289236506) (lf 3547567) (lf 3547567))) (node (node (lf 129754989985965) (lf 9371864809538799108124) (lf 129754989985965) (lf 129754989985965)) (node (lf 100949364644900102929432590) (lf 10804822024) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507191877809) (lf 1125977980355772430) (lf 132507191877809) (lf 132507191877809)) (node (lf 3375485) (lf 93469628776486) (lf 3375485) (lf 3375485))) (node (node (lf 93091568025198314593222676) (lf 6420241649148895789096) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426780905495) (lf 91270269943844) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827377979451) (lf 1071950177184858132) (lf 69827377979451) (lf 69827377979451)) (node (lf 6420241635954756255760) (lf 9002956974950468698186) (lf 6420241635954756255760) (lf 6420241635954756255760))))) (node (node (node (node (lf 43433863667727) (lf 7600869285471334072336) (lf 130857722298476) (lf 43433863667727)) (node (lf 100617327796375) (lf 7527082322370501181480) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401685) (lf 891810593559330866) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 1107996566926999572) (lf 2072701) (lf 2072701))) (node (node (lf 2080612379) (lf 7822194189957278826520) (lf 2080612379) (lf 2080612379)) (node (lf 4094009373) (lf 9371765739143089799212) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 909835981346619400) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 9002920917566147346454) (lf 3375389) (lf 3375389))) (node (node (lf 161631833489447) (lf 7822194192156302082076) (lf 161631833489447) (lf 161631833489447)) (node (lf 127008023109831) (lf 7896125297933001785398) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 14093533196) (lf 15772246187) (lf 15772246187)) (node (lf 3424597) (lf 945849385739436068) (lf 3424597) (lf 3424597))) (node (node (lf 131404458746023) (lf 6715371534432717832222) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092566125297806) (lf 88520215658510) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104664576181) (lf 693636807732150292) (lf 139104664576181) (lf 139104664576181)) (node (lf 6715299469142098378768) (lf 7453376411968333201450) (lf 6715299469142098378768) (lf 6715299469142098378768)))) (node (node (node (lf 82209907429036952849072140) (lf 9150503874056812068880) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825639449) (lf 7527172394363048755240) (lf 3825639449) (lf 3825639449)) (node (lf 14564270233) (lf 16375881844) (lf 14564270233) (lf 14564270233)) (node (lf 9445872513899808129212) (lf 1108016358136594452) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 119859250954395) (lf 7822239225953552613400) (lf 119859250954395) (lf 119859250954395)) (node (lf 4228341791) (lf 7896161321232462676012) (lf 4228341791) (lf 4228341791)) (node (lf 14967070935) (lf 1071986461069115400) (lf 14967070935) (lf 14967070935)) (node (lf 3260711) (lf 9076897045045469675542) (lf 3260711) (lf 3260711))) (node (node (lf 12349415590) (lf 7600869292068403839004) (lf 12349415590) (lf 12349415590)) (node (lf 181425459003467) (lf 9298140900131284402234) (lf 181425459003467) (lf 181425459003467)) (node (lf 1135039063399170220) (lf 1098956382188765198) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3211631) (lf 1062958370958917668) (lf 3211631) (lf 3211631))) (node (node (lf 11879702701) (lf 7379517371482252951582) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 141298384551956) (lf 16174948557) (lf 16174948557)) (node (lf 140204444672231) (lf 801725399422943252) (lf 140204444672231) (lf 140204444672231)) (node (lf 7526974222785304559632) (lf 108863597101106) (lf 7526974222785304559632) (lf 7526974222785304559632)))) (node (node (node (lf 679987) (lf 6715317487938654404632) (lf 679987) (lf 679987)) (node (lf 67624193450011) (lf 9298086847040151207976) (lf 67624193450011) (lf 67624193450011)) (node (lf 121510733373595) (lf 163848) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056895) (lf 1062931982679572502) (lf 1056895) (lf 1056895))) (node (node (lf 52228882915351) (lf 9371900836136794882072) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325151) (lf 9371864819434403758126) (lf 17114325151) (lf 17114325151)) (node (lf 1827025) (lf 134148203380748) (lf 1827025) (lf 1827025)) (node (lf 3359031) (lf 97866870046746) (lf 3359031) (lf 3359031))) (node (node (lf 33538124898341) (lf 9150422815860589019164) (lf 33538124898341) (lf 33538124898341)) (node (lf 130306155323595) (lf 9298122900026426048596) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407143362735) (lf 7305604285601620901902) (lf 131407143362735) (lf 131407143362735)) (node (lf 3424633) (lf 15838576676) (lf 3424633) (lf 3424633))) (node (node (lf 133602945179827) (lf 8043699237328807100446) (lf 133602945179827) (lf 133602945179827)) (node (lf 102762974726248130400632852) (lf 17248206870) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955258445950812216) (lf 137447141048340) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 8043492064049366286352) (lf 9076707920249398837318) (lf 8043492064049366286352) (lf 8043492064049366286352)))) (node (node (node (lf 47832447049751) (lf 9297870665461944008728) (lf 47832447049751) (lf 47832447049751)) (node (lf 138001528610987) (lf 9297942734051098345516) (lf 138001528610987) (lf 138001528610987)) (node (lf 9224371956382669815962) (lf 108856349065224) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293453) (lf 9002776802378071228438) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140627843104910) (lf 9371657643955939688476) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1450145) (lf 7822338320538517733428) (lf 1450145) (lf 1450145)) (node (lf 16577847527) (lf 801734195516096524) (lf 16577847527) (lf 16577847527)) (node (lf 3260743) (lf 9224434971037418749978) (lf 3260743) (lf 3260743))) (node (node (lf 61026049810471) (lf 8855364982673246896156) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967751) (lf 115459526115336) (lf 131405666967751) (lf 131405666967751)) (node (lf 9445818464107209818288) (lf 97866064740366) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3473789) (lf 8781451911086266007590) (lf 3473789) (lf 3473789))) (node (node (lf 134152768102578) (lf 7379472340983537303592) (lf 134152768102578) (lf 134152768102578)) (node (lf 119311441748119) (lf 108862456250404) (lf 119311441748119) (lf 119311441748119)) (node (lf 1702428837122097210) (lf 945853783786012692) (lf 1702428837122097210) (lf 1702428837122097210)) (node (lf 7379472327789397770256) (lf 8781713139655863271498) (lf 7379472327789397770256) (lf 7379472327789397770256)))))) (node (node (node (node (node (lf 40134926082057) (lf 8043555114444149587984) (lf 9224471026222716846154) (lf 40134926082057)) (node (lf 65424633258023) (lf 8043555127638289121320) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 129749620129825) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067032763) (lf 1125997771565187092) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 117659959230615) (lf 6715371531134182948888) (lf 117659959230615) (lf 117659959230615)) (node (lf 138001260044443) (lf 7527082324569524437036) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241869853) (lf 135247849357320) (lf 6241869853) (lf 6241869853)) (node (lf 3440913) (lf 97866601611286) (lf 3440913) (lf 3440913))) (node (node (lf 270361) (lf 7600815248872875294748) (lf 270361) (lf 270361)) (node (lf 1745101) (lf 7896134304032744914996) (lf 1745101) (lf 1745101)) (node (lf 15503777959) (lf 945853783786012684) (lf 15503777959) (lf 15503777959)) (node (lf 3162443) (lf 891803990382395428) (lf 3162443) (lf 3162443))) (node (node (lf 97318524510375) (lf 9371900838335818137628) (lf 97318524510375) (lf 97318524510375)) (node (lf 113813078204559) (lf 2416189452) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 115458251046926) (lf 16443662547) (lf 16443662547)) (node (lf 3408255) (lf 115459861659686) (lf 3408255) (lf 3408255)))) (node (node (node (lf 113811198713999) (lf 7527091316375616405520) (lf 137454926381166) (lf 113811198713999)) (node (lf 135801968320663) (lf 7379517376979811090472) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901705) (lf 909835987185123398) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672658419772) (lf 1098993765584617492) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3959676955) (lf 7600842268271616311320) (lf 3959676955) (lf 3959676955)) (node (lf 12685107357) (lf 9371783753541599313964) (lf 12685107357) (lf 12685107357)) (node (lf 16980353181) (lf 13556596744) (lf 16980353181) (lf 16980353181)) (node (lf 3359007) (lf 9076743922658138800150) (lf 3359007) (lf 3359007))) (node (node (lf 100067236446375) (lf 6715398554930970476572) (lf 100067236446375) (lf 100067236446375)) (node (lf 1646665) (lf 9371927874227233570870) (lf 1646665) (lf 1646665)) (node (lf 7315497005) (lf 1126015363751493644) (lf 7315497005) (lf 7315497005)) (node (lf 3539287) (lf 909824986230177828) (lf 3539287) (lf 3539287))) (node (node (lf 8781505959783715651726) (lf 6862963501421172195358) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436465169) (lf 801729253887852558) (lf 5436465169) (lf 5436465169)) (node (lf 1135043461982863572) (lf 891795194289242132) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 7895891089861657165840) (lf 115460130095146) (lf 7895891089861657165840) (lf 7895891089861657165840)))) (node (node (node (lf 936845490254913678) (lf 7896161305839299887120) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12416639129) (lf 9298059825442386935848) (lf 12416639129) (lf 12416639129)) (node (lf 52232909840411) (lf 115454223941640) (lf 52232909840411) (lf 52232909840411)) (node (lf 115457138711701987074490430) (lf 6567734527049943171094) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 33537051025421) (lf 8043618169236979400728) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341871) (lf 9371909854331165917228) (lf 8523341871) (lf 8523341871)) (node (lf 17114587351) (lf 1098956382188716044) (lf 17114587351) (lf 17114587351)) (node (lf 3244331) (lf 909811792090529818) (lf 3244331) (lf 3244331))) (node (node (lf 1342104577880981547) (lf 6863008536317934354460) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1053962173398221003) (lf 9298122893429356281928) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 140203907735787) (lf 6567716508253387145230) (lf 140203907735787) (lf 140203907735787)) (node (lf 3342703) (lf 945866977925742628) (lf 3342703) (lf 3342703))) (node (node (lf 11879686289) (lf 7379535385880762466334) (lf 11879686289) (lf 11879686289)) (node (lf 8855378520966094717072) (lf 111061479538708) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 136905775308983) (lf 91262015537172) (lf 136905775308983) (lf 136905775308983)) (node (lf 8855139796094808195088) (lf 8707809056576439468082) (lf 8855139796094808195088) (lf 8855139796094808195088)))) (node (node (node (lf 46731190542357) (lf 8043483061248158040088) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550665754) (lf 9371900844932887904296) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245001371) (lf 693636807732150280) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105597) (lf 6272640665065582018582) (lf 2105597) (lf 2105597))) (node (node (lf 52228882882575) (lf 6346391615862070296604) (lf 52228882882575) (lf 52228882882575)) (node (lf 499761) (lf 9371900848231422787630) (lf 499761) (lf 499761)) (node (lf 1777873) (lf 1098960780235292684) (lf 1777873) (lf 1777873)) (node (lf 3350935) (lf 111061009776666) (lf 3350935) (lf 3350935))) (node (node (lf 90673421238059478307651596) (lf 7896107269240841109532) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15906611405) (lf 10805583892) (lf 15906611405) (lf 15906611405)) (node (lf 9372022478413690945710) (lf 747675606019506190) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3187075) (lf 1071986461069115428) (lf 3187075) (lf 3187075))) (node (node (lf 133053390684339) (lf 8043735266125826129950) (lf 133053390684339) (lf 133053390684339)) (node (lf 134705007206611) (lf 801729254693158938) (lf 134705007206611) (lf 134705007206611)) (node (lf 1153058410315284696) (lf 11140382740) (lf 1153058410315284696) (lf 1153058410315284696)) (node (lf 7527028265980833103888) (lf 135253218738246) (lf 7527028265980833103888) (lf 7527028265980833103888))))) (node (node (node (node (lf 42334217805837) (lf 6862972500923845558288) (lf 135254024044626) (lf 42334217805837)) (node (lf 101717107957927) (lf 7527055300772736909352) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571270) (lf 891803996489564198) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 138004481663163) (lf 1071965570347876372) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 84628054252200188107210772) (lf 7822176175558769311768) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227824150619963546) (lf 8043591158634331406380) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389369933) (lf 11140382728) (lf 8389369933) (lf 8389369933)) (node (lf 3391763) (lf 9224173760060007530518) (lf 3391763) (lf 3391763))) (node (node (lf 1319065) (lf 9297915703657241051164) (lf 1319065) (lf 1319065)) (node (lf 1468220762757857351) (lf 9371900851529957670964) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15906726091) (lf 1062958370958917644) (lf 15906726091) (lf 15906726091)) (node (lf 3293515) (lf 1062940778772611108) (lf 3293515) (lf 3293515))) (node (node (lf 131403519221903) (lf 9371909845535072895004) (lf 131403519221903) (lf 131403519221903)) (node (lf 131406606491847) (lf 108862456250380) (lf 131406606491847) (lf 131406606491847)) (node (lf 16577880243) (lf 129751902421006) (lf 16577880243) (lf 16577880243)) (node (lf 3539327) (lf 134151559610406) (lf 3539327) (lf 3539327)))) (node (node (node (lf 113261375783055) (lf 7822257235954015617040) (lf 9076897092324469669996) (lf 113261375783055)) (node (lf 9076626847213796245654) (lf 8855256902879259574312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384969) (lf 945866983227408458) (lf 14564384969) (lf 14564384969)) (node (lf 139105067245805) (lf 15972810772) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 102815008792731) (lf 7379508360984463310872) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091061) (lf 7896125292435443646508) (lf 16980091061) (lf 16980091061)) (node (lf 8523604059) (lf 1071972167417741320) (lf 8523604059) (lf 8523604059)) (node (lf 3522847) (lf 134150485868566) (lf 3522847) (lf 3522847))) (node (node (lf 126456052433063) (lf 7895990175650529263644) (lf 126456052433063) (lf 126456052433063)) (node (lf 14564270279) (lf 8043699252721969889338) (lf 14564270279) (lf 14564270279)) (node (lf 139104396091565) (lf 1099008059235991564) (lf 139104396091565) (lf 139104396091565)) (node (lf 3375457) (lf 1071954575231434788) (lf 3375457) (lf 3375457))) (node (node (lf 3288719405) (lf 7822203200455068467230) (lf 3288719405) (lf 3288719405)) (node (lf 5436416017) (lf 1071945231530573838) (lf 5436416017) (lf 5436416017)) (node (lf 1135043461982617780) (lf 1062931982679457812) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 6198808649475800924176) (lf 130853293113386) (lf 6198808649475800924176) (lf 6198808649475800924176)))) (node (node (node (lf 417813) (lf 9298122862643030704144) (lf 417813) (lf 417813)) (node (lf 16711622837) (lf 7896125290236420390952) (lf 16711622837) (lf 16711622837)) (node (lf 67626072694811) (lf 82464848642056) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578824415) (lf 747680004066017302) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 85837127663781805736280076) (lf 8855337958876459368472) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325087) (lf 8043591159733843034158) (lf 12819325087) (lf 12819325087)) (node (lf 17114587295) (lf 97859890479116) (lf 17114587295) (lf 17114587295)) (node (lf 3391789) (lf 1071941381091786778) (lf 3391789) (lf 3391789))) (node (node (lf 129205167055019) (lf 9297978754052024352796) (lf 129205167055019) (lf 129205167055019)) (node (lf 128657491869899) (lf 8043744298613848326220) (lf 128657491869899) (lf 128657491869899)) (node (lf 132507192058031) (lf 82472901722126) (lf 132507192058031) (lf 132507192058031)) (node (lf 3506545) (lf 1107996566926999588) (lf 3506545) (lf 3506545))) (node (node (lf 16174686353) (lf 7896044219945569435678) (lf 16174686353) (lf 16174686353)) (node (lf 1089990970954121427) (lf 2105364) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140204310192311) (lf 111055640756244) (lf 140204310192311) (lf 140204310192311)) (node (lf 6198817656675055681552) (lf 130853829984306) (lf 6198817656675055681552) (lf 6198817656675055681552)))) (node (node (node (lf 2080579607) (lf 6420178589958019465240) (lf 2080579607) (lf 2080579607)) (node (lf 138001394393267) (lf 9298239969427482083368) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003407855771) (lf 1062931982679457800) (lf 138003407855771) (lf 138003407855771)) (node (lf 3350935) (lf 8707610882799672016918) (lf 3350935) (lf 3350935))) (node (node (lf 105014032031887) (lf 6862900449926877265948) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564849) (lf 9371765743541136310324) (lf 1564849) (lf 1564849)) (node (lf 1925351) (lf 135247849357324) (lf 1925351) (lf 1925351)) (node (lf 3473729) (lf 130852219371546) (lf 3473729) (lf 3473729))) (node (node (lf 103365905588394) (lf 7822338307344378200092) (lf 103365905588394) (lf 103365905588394)) (node (lf 43435743043599) (lf 10804690952) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161132188794928) (lf 9529753614) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3277179) (lf 1126034055449444388) (lf 3277179) (lf 3277179))) (node (node (lf 93089501971846011145191444) (lf 9150566932148176764958) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 1157540563290570778) (lf 1761367) (lf 1761367)) (node (lf 1153058410180837560) (lf 945849385739436052) (lf 1153058410180837560) (lf 1153058410180837560)) (node (lf 8043537100045640073232) (lf 9076897071433748742214) (lf 8043537100045640073232) (lf 8043537100045640073232))))) (node (node (node (node (lf 25840603766799) (lf 9371729694952907980816) (lf 9224444009022999085138) (lf 25840603766799)) (node (lf 135802102669479) (lf 9371729708147047514152) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061472918) (lf 801734202965245994) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9372081034554964132026) (lf 13556596756) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 972878685320454294) (lf 6641602569237720039448) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8389107771) (lf 7822239236948668891180) (lf 8389107771) (lf 8389107771)) (node (lf 14832853197) (lf 909824986230177800) (lf 14832853197) (lf 14832853197)) (node (lf 3473689) (lf 111060741341206) (lf 3473689) (lf 3473689))) (node (node (lf 1368103) (lf 7379472334386467536924) (lf 1368103) (lf 1368103)) (node (lf 179226167328839) (lf 8043618185729653817398) (lf 179226167328839) (lf 179226167328839)) (node (lf 16040943787) (lf 1062960569982205964) (lf 16040943787) (lf 16040943787)) (node (lf 3457359) (lf 801734195516096548) (lf 3457359) (lf 3457359))) (node (node (lf 105015105904783) (lf 9371927859933582409756) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092566125297862) (lf 129749620105228) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007157) (lf 9003074035555431710734) (lf 2007157) (lf 2007157)) (node (lf 6346364587667236257808) (lf 7453286339975785627690) (lf 6346364587667236257808) (lf 6346364587667236257808)))) (node (node (node (lf 44531361898505) (lf 7600977371862391160848) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825655861) (lf 7822257249148155150376) (lf 3825655861) (lf 3825655861)) (node (lf 16711885013) (lf 17248698450) (lf 16711885013) (lf 16711885013)) (node (lf 139104664527037) (lf 1071986461069115412) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 102265185861787) (lf 9371756720948718764056) (lf 102265185861787) (lf 102265185861787)) (node (lf 1564735) (lf 7896134299634698403884) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 15972810760) (lf 6376054815) (lf 6376054815)) (node (lf 3162407) (lf 9003074039953478221846) (lf 3162407) (lf 3162407))) (node (node (lf 101166882300070) (lf 6862999529118679597084) (lf 101166882300070) (lf 101166882300070)) (node (lf 1486237360290627659) (lf 8043744288718243676218) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1135039063399415980) (lf 801718802353127438) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3490145) (lf 909835981346619428) (lf 3490145) (lf 3490145))) (node (node (lf 3288702993) (lf 7896017198347805163550) (lf 3288702993) (lf 3288702993)) (node (lf 16174948559) (lf 10804822036) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672243) (lf 1125982378402168852) (lf 140204444672243) (lf 140204444672243)) (node (lf 6715317483540607893520) (lf 9003074050948594499626) (lf 6715317483540607893520) (lf 6715317483540607893520)))) (node (node (node (lf 679959) (lf 6198808653873847435288) (lf 679959) (lf 679959)) (node (lf 9150418326558640242840) (lf 7896134297435675148328) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 121510733439179) (lf 108856348934152) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445881521099733975230) (lf 909809593067274262) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1302559) (lf 9371873814539030609944) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 8043618181331607306286) (lf 17114325175) (lf 17114325175)) (node (lf 106390194915959185433296928) (lf 163852) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391797) (lf 91269800181786) (lf 3391797) (lf 3391797))) (node (node (lf 128655344107691) (lf 7896044218846057807900) (lf 128655344107691) (lf 128655344107691)) (node (lf 100344827939109294114947084) (lf 8043735292514105196622) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773485263) (lf 9076473702282449567758) (lf 140203773485263) (lf 140203773485263)) (node (lf 3277175) (lf 1071972167417741348) (lf 3277175) (lf 3277175))) (node (node (lf 3691421747) (lf 9297996769550045495326) (lf 3691421747) (lf 3691421747)) (node (lf 133055538446547) (lf 765700457405693974) (lf 133055538446547) (lf 133055538446547)) (node (lf 9150697582724241866934) (lf 130849265975316) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 7526983229984559317008) (lf 9003074055346641010738) (lf 7526983229984559317008) (lf 7526983229984559317008)))) (node (node (node (lf 47832447000599) (lf 7600770210677578252312) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911276715) (lf 7527055302971760164908) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956933029675162) (lf 945840589646282760) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3514795) (lf 93468555034646) (lf 3514795) (lf 3514795))) (node (node (lf 7010483411371519295630) (lf 7895918118056491204636) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548449) (lf 9371783757939645825076) (lf 1548449) (lf 1548449)) (node (lf 958573) (lf 891803990382395404) (lf 958573) (lf 958573)) (node (lf 3162439) (lf 8781713113267584204826) (lf 3162439) (lf 3162439))) (node (node (lf 1433647) (lf 7822347314543632957468) (lf 1433647) (lf 1433647)) (node (lf 114912858300615) (lf 91270269943816) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057660081) (lf 7748380186566983991310) (lf 132507057660081) (lf 132507057660081)) (node (lf 3391869) (lf 8707628905994274553894) (lf 3391869) (lf 3391869))) (node (node (lf 134702591025331) (lf 6641602578033813061672) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215151126) (lf 93461307228193) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727731871803) (lf 1125993373518610452) (lf 68727731871803) (lf 68727731871803)) (node (lf 6641602564839673528336) (lf 129755928952906) (lf 6641602564839673528336) (lf 6641602564839673528336))))) (node (node (node (node (lf 1216014783430656015) (lf 7822230214356251344912) (lf 134156257230956) (lf 1216014783430656015)) (node (lf 135801968418983) (lf 7600869298665473605672) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401673) (lf 909824992068845618) (lf 5973401673) (lf 5973401673)) (node (lf 68727732084845) (lf 1126010965704917012) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 32437673631771) (lf 7895981166252251250712) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107757) (lf 7600896322462261133356) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 945864778902454280) (lf 16980353237) (lf 16980353237)) (node (lf 3391773) (lf 115458787917846) (lf 3391773) (lf 3391773))) (node (node (lf 161631833538599) (lf 7895981168451274506268) (lf 161631833538599) (lf 161631833538599)) (node (lf 117661570236615) (lf 8043699250522946633782) (lf 117661570236615) (lf 117661570236615)) (node (lf 9224444023324234301610) (lf 1062964968028782604) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490133) (lf 11408850980) (lf 3490133) (lf 3490133))) (node (node (lf 131403384938639) (lf 7527028273677414498334) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125265038) (lf 725164211931660302) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104933028053) (lf 82465788182548) (lf 139104933028053) (lf 139104933028053)) (node (lf 7379382255796850196496) (lf 108863060230186) (lf 7379382255796850196496) (lf 7379382255796850196496)))) (node (node (node (lf 82209907429036952849072136) (lf 9371864802941729341456) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825541145) (lf 7600959370658021179432) (lf 3825541145) (lf 3825541145)) (node (lf 16711884953) (lf 17248977012) (lf 16711884953) (lf 16711884953)) (node (lf 9445872510601273245884) (lf 1108019656671526932) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 119859250970779) (lf 7896026202248525037592) (lf 119859250970779) (lf 119859250970779)) (node (lf 8523341883) (lf 8043735273822407524396) (lf 8523341883) (lf 8523341883)) (node (lf 14967070927) (lf 1126029657402867720) (lf 14967070927) (lf 14967070927)) (node (lf 3309863) (lf 9224470997635414523926) (lf 3309863) (lf 3309863))) (node (node (lf 101166882300070) (lf 7822230220953321111580) (lf 101166882300070) (lf 101166882300070)) (node (lf 181425459019851) (lf 9371927876426256826426) (lf 181425459019851) (lf 181425459019851)) (node (lf 1957999) (lf 5682272792713718054926) (lf 1957999) (lf 1957999)) (node (lf 3244399) (lf 1071965570347876388) (lf 3244399) (lf 3244399))) (node (node (lf 11879702697) (lf 7600878300367170224158) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 93469293232148) (lf 14027432081) (lf 14027432081)) (node (lf 140204444672215) (lf 891797393312530452) (lf 140204444672215) (lf 140204444672215)) (node (lf 7600761199080276983824) (lf 9002902918560800620594) (lf 7600761199080276983824) (lf 7600761199080276983824)))) (node (node (node (lf 10109185075051814371348) (lf 6862891440528599253016) (lf 10109185075051814371348) (lf 10109185075051814371348)) (node (lf 32439015923739) (lf 9371873823335123632168) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066955) (lf 129749619998728) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056893) (lf 1071939182068531222) (lf 1056893) (lf 1056893))) (node (node (lf 34636696870927) (lf 8855401009271242670104) (lf 34636696870927) (lf 34636696870927)) (node (lf 516157) (lf 7822347324439237607470) (lf 516157) (lf 516157)) (node (lf 1826977) (lf 135247849226252) (lf 1826977) (lf 1826977)) (node (lf 3424567) (lf 8707664928194223816730) (lf 3424567) (lf 3424567))) (node (node (lf 24741897609229) (lf 9297996768450533867548) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832738507) (lf 9371909876321398472788) (lf 14832738507) (lf 14832738507)) (node (lf 9372026984762366017710) (lf 7453178238191565750286) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3449251) (lf 15972810788) (lf 3449251) (lf 3449251))) (node (node (lf 133603213631667) (lf 7822347315643144585246) (lf 133603213631667) (lf 133603213631667)) (node (lf 12544308438262711230484) (lf 1062938032812687382) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 13872528070710259286072) (lf 765703198936973332) (lf 13872528070710259286072) (lf 13872528070710259286072)) (node (lf 6346436645261274316816) (lf 115462009143366) (lf 6346436645261274316816) (lf 6346436645261274316816)))) (node (node (node (lf 118209782210711) (lf 9371657641756916432920) (lf 118209782210711) (lf 118209782210711)) (node (lf 138001528610971) (lf 9371729710346070769708) (lf 138001528610971) (lf 138001528610971)) (node (lf 1810525) (lf 111055640756232) (lf 1810525) (lf 1810525)) (node (lf 3326221) (lf 9224137731262988501014) (lf 3326221) (lf 3326221))) (node (node (lf 8191210140627843072142) (lf 6346436651858344083484) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9445588753034933305504) (lf 7896125296833490157620) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16040911047) (lf 909820588183601164) (lf 16040911047) (lf 16040911047)) (node (lf 3293511) (lf 9003083049351756234778) (lf 3293511) (lf 3293511))) (node (node (lf 61026049810447) (lf 9298086840443081441308) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858267791) (lf 1318920) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153054011731607728) (lf 108861181181966) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3506557) (lf 7748524314949199642662) (lf 3506557) (lf 3506557))) (node (node (lf 134153036538034) (lf 7527046293573482151976) (lf 134153036538034) (lf 134153036538034)) (node (lf 135804250415255) (lf 115459526115364) (lf 135804250415255) (lf 135804250415255)) (node (lf 1702429936633724986) (lf 11945787412) (lf 1702429936633724986) (lf 1702429936633724986)) (node (lf 7527046280379342618640) (lf 9003074068540780544074) (lf 7527046280379342618640) (lf 7527046280379342618640)))))))
set_option maxRecDepth 524288 in
private def p25088 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x42401f40eb820603aa332c66521fd199e33390f68cd319a485650db8cce43ea85bc10921d119ae33190da80930444024404582220112023c111008d034e08680d281ff042c07f40fb821603ea2bfc66b0afd15f6335857c8af719ac2bd45798cd615e204cc10f0131025608780948c7f199c31f45ef8cd217ba32dc6650cb517b633485ec8bd719a42f545e98cd217a22f3c6690bcd03e608580f881fb042c07e46598cca196232bc6650cad195633286548ca71994329463d8cce18f231dc6670c7518e633386388e770ac485b46f385d2135c39d86f2a29b3d247fbc4f91fed1ba637482e8a28f451c02e9008a2970ba437a86f2a29303b4016514789f2451602e8f52874313fc1c9832487370fc4225904c83570e8426e839a834b069417781aaa287161c27a5141832600ca89fc51b2123164427a470f867e17fc848870ea27b064c887513b832604ba89cc19309ea077c0975137806a007a89ac59509e9420e841811e8d0b1cb4342513387ea0c5a898c20304b207a2897d0f50171445e277846d222d44b610081e48eaf11b41a747438e861d5a3b7c7430edd44ae14081e8a2530c5c81f86c4a22f13c488b512789e213bc88b5121862e150c39f86fa8eab448418b473f8eaa1cfa892c6410bfd448e228833ea2431bec88fc6410eaa1cfc2a2511d82be052a88dc21d0111446637f8316a22f44341a6511581da02223b9c0ed017d1b3636685ff0dce1dca889c5f50be641a2888c6410a89443e0768032a21b0c1c1ea476b8e12151439ec76b0e79442e831811ea2130c0429a510786a6058c338c6710295204e4098837003a1f5a882c10500ce08fc0495103800606dc00487848b37166c27a5101856243d206ac4e909c20ab406a47458a860cec8288744a1ff130432d50fd843607a41678080a1f70ad431e50f98776125c276456d8cc615b287bc5a5093e18ea252c4a521eb043406a50f38b1e0f5a315c2a10c551cae21784c5076a13b21acc3a906b11abe07484530e561aba878c105053a002406850ef8d820472876c19302b1301627d8c04a1d7019c24690de8d171ce434550e983760ec401e4b3f8812020a4f9c4ef0645276624982a10c5a03343bf86a58e721a924b0c58309e923f64ec899712c202ac47e49d993e627640508b3ea1cf161c81e46798cf21aba837d06f0add27ce052809f13e54396132814aa1c7438c3e6800f1015438e005800d124919ce339871d07bd437e08390dea08b19a433390448ddb0ba404886ed0d2b1d7c34a50b98dda0ba23c2c1070126010438fc6950ebe1a1a33bc6770e3d1b763c286dc8d3342e406746898e721a6233ac6750d111cae33c872aa1c31d24353c7850d4d1a6e34d871ca1bf024c34f80d08d1b19e434650a1820a42820fac1f50dae1a4a34fc69f0ef21a4a3a5c6750e9543760a0812c8e071d3438150db83760ec42b750d98542124c2f0862d0eb61dde3bc8776a08b161c822469b8ebe1dea2b2c6790d35158e2b284ef0ac5435e14081e0a1ab164c14281e8a1a70a1405b50d189fe0c92830c0ed01711b0636090610629433e0e281409247433c14b82931245433e48a829f12bd433685c80d0a18f10bc86350b589ae42d41ef50c989ae432432150cb89ae41d4864c7830e5d431e1da8319066104fe0df8121027d43168599076a187006c00c886ea183161427a45818cd616025dccbb9176e0bfa453c877002e229a375c6eb05d142fe03e88ba8bb30ed42ec84eca17b0d041b450b3a1660ba22ecc32f073117562ea84f10bb142ee2c781e68e7719e439d475d8ce61d7285cc4d70d3e1de439846cf8ef21b3a85bc10d094a034a85ac7310e371de438d47378cee1cdc26b45b3846e16cc174907521671ba43c1c7850f0542c61a084749eb73d6c2268f508daf1de436b50af83ea0ba436b87790dd542b621d85eca157143429d50a984f60864853c59303d142960e290a3855605ba850c0d103ea1a8436cc75f0db1427e2c584f4a13b143484dc50709e9426615581c505fd425e28684f4977b2eec5de82fe9817302460582fe9edf3dbc27b8f6aa12b13dc7a54bc1977e2f0417f50938676414c0a54097821e025a07bc10b059e03da340c6810ed61c22848c72d0ee1423e01086830df5423681b8708a11713fc27a50898a3a13d2843c51709e9421628b86f8a107008435d86838eaa1a0a840c51d069d191e32e84b50c8d1be627e84f48cdb1be43368709067541fe32484fd0bb541f628d907c8dc31e14370507d8506056283dc51309e941e627f8f5ea0ef197425c8646a0eb197432350738ef21a7a838c6630ada41be174874b0e9a1bba3b6c7550ed941b62c784f48e471e143914671a0a60cf2269c6d70db219c433986eb0d420ba426980d08dff1cb437f506b82f60532337c66f0d9941a619f9067a0a60532832c66f0d81418e360831720c319bc380505f8ed61a0282ec4090111416e37c866d0e120cfa385c7550e1541662c984f4a0af05f40a447678306047a358c7670d6119ee3b3867aa0ab414419f50538d964146396870ea09f0db4826c33f20970c5c824d03f0e11411e2048324a08b0fa42d3504382fa40cc35cc6c50cda1ae408d401582ca0d4c0608014a08340e40a6503f8ed61be2363c7550d8d40f620483d6a077047c81cc6c5206f1dac35c503586da0c5a819c17d0299) (q (ReplayFast.packedGroup 6 0x18f2875c50121d549d631e85aca4e713f48fa52718982183432b526f8a3a0b6c1688158a46714741699232a4db0b5c32b526b83861602934c51d0696420419083250e5712f439552678992469a932cc3f0c51498e28b8154a4c3128487a525f885a105a92ec3c10afd496e280819f025d49661288080a4af141c09752458326145c280924521d94956235916ca4a705641528154a4a30f4c8d583d6a49f061c0e6812a8e5710bc395524d86e20cfa925c7430e8109ce0b6827302ad49261af832f05fd491e2838159248b04ac0aa82cb048a48e2921c15924720552920c2d500fe132407f523f85aa13340d5839d01fe141c1da807f064548f61b8921d867e1a0401045678a2e06542808567243a0b3c07f8155025e04ac10a9238a43b145c90e4567899a133c2b3523b8a3a055a91cc1c5054a07fa91bc4510bfd48d6095812709de48ce1658158a3a3042c08791d0a463042c0868281016d48be088810b245b064c015522b851602da914c59507a5489e29b8539055e128c31d5225a4460edc2bf83970356073c266802aa4470edc2aa81c30afd48862838320a43f13bc29d8537077a15fa90ec19502b1486e2169219898a0bfa875c55f0ace43ac09552178b26079a90ac2cf098602d407d52138b260792908c04903820552907c4310bd94836205858d07a5482e12985eea35f0d848d75209856614cc31e5207887e095404c5205839e0122901c43f08661752900c42f087a021a8ffc43f012d47f6860863e8d3f1a7c04751fb887e17ba8fcc8851442019c48051f788d60d328c9c58b0df1460624b849d07a92f3e5e79192a2e72f3c8c050f9979e45ca13fcbcf04fd1cae5e790f88deb2f3c39545d9979e1bd2276cbcf0bb10bfe5e784ec83ff2f3c17f41fd83fe0bcc0fe430f87e20c3a8fac57f0af2070c8f9c16b02a947c65e78155025604bc0b5824505fd47be8e989f092bf02844af51ed8a2a13d28f5c387069d47a60b18148a19312ec16490c8a3cf0b2432251e589760b2437948ed91ee01cc432485d91da01d442e51e38f0619128f0c46f017126b60b19092934f239c4d680a5134d477e00c801722c9477628d828702ad476e33a86a2a3b315b43a58760a3af09940a651d588a2416a8dcc51b23711036206822aa3a72cf404f8994a3a30874040475d8eba1cba8e7c46d069947368b580209377273c4dd807710e5472e00187848d33002c34c51c9840e442a833d0670675471e836828aa38b0dac88551c3840607ac0f251c18a1613d28b2d165067546fe2ca81e8a37b036401046cd8d9a05328ddc76f0d91411628884f4987f1ddc3784c378e9619aa602d0550d952f3e6028c3f208a30dc0288bcea3730a1c0ac51b7850205628dac78320e946ce28690c08e2f1c5c3c551b18a16157a8d7c50f069546b612485eca357125423c51a9834a069c0df812ca34f0b6407e51a58b2211bc1ea51a3806646860168bdd838201225edcbdd17b60bfa33fc67f0e21148e1b8817f0a45467e0408433013146763bb86eaa33701340298db0a3330fbc8cbc46f22d9465607d8032a3270aac0de82fe97df13fc1904b95972a2e4c17f4bed97de2fb417f51918b0a169430c518f877a16028c6c0810866103a8c5c75d0bc146260288dc2a30f073c1e28580a30b0edc1905183858e42ce8598644a2cb4594388452587d20f52291c5250a46149c2a181490cde1d1a8c0c59107aa0f4c1fc917286fb0df430b517f8c32184c16b8664a2d3186c30882a90c7d08ce27c823322d216441ea846f22fb3b2c8bdc04d1ba545a627b83e91ec108ce27c91691ea508be11982ed045d45e627b8e60a2ef164483d46af89621aba7acc4f71eb145d60258dc6a2e7116423084eca2e3186431f82eb0cb545be1f483d2a2db16441eb466d86da19b481a516b8d0a1b2a8b4c4f922b1459e104811e8a4b0cec3a287110a4a459633781488c2f0cb419046158c2e13cc30a516382fe05228b0c3eb06d20c22356c6ad05d1457e0bd811ea2bb40ec0a44ccf80a2333a8adc259016d45660288dd2a2af164c289908aa2ab05ec0a4515386de412c19d515181da00aa8a7c2450459441628091038a26430213fc27504fe0bfa87fc4a7056a43d287dc5130a02416287bc2d501fd004e01a8012a1d70edc0e68580a1d3067c09550d98b26433610e81e8a187087486a478d8e6e1e32856c593050a079a850c4f71f1d426627c8f8a93b30dbc18b48a78ad61de63a584d68b670b0c2d946af82061aba3afc10521991d361d791028e730a6c85047358cbe4362269c10509a51cce21290ea8e6304144ec472da186229a382c42522090d6624483588c57197c31546f5849642622f0c6610bc1177e33085de819f041406740cd820a0332068c10501a1190e32e86428c8b197432245dd8cc21772313c65f0c4d01060848040807b042401e456f8cc615ba049c1070125023e083808e8123041c04846298cbe18a2316c65f0c59189632f86248ad7198c2b546d58dea1b52373c7390e091ab639c86ac8cff1b9c33f467d8e5a19f238bc74d0e2d1c563a687148da31d3436847258ebe1c9238ec75f0e391b7e3af86de80bf1de402f47298ef21ca2389c7790e251b8e3bc86e289af1cd426b472f8e66135a378c73109ad1bbe39784d685d31bc4174468f8dde0ba202fc68f00bd03a608180e8807f) (ReplayFast.packedGroup 6 0x17ac2f745f7814618842e085df022220c401d92fb0bee0ec459c46218216274408682c9058223f41068b168b83043405189590216274417b84e505360a8457a85c123a517de08788c7021a256408589d109d2040417486eb0d121ddc90585eb166a123421280670de6037404745eb8b2e167c8e984930c51177e088883103764bec59c45dd89d20bec2df85ec8573042c08682b9057e270c10688fc8b83168431f455189d20bec2f6420d89d20bec2e085ec8147028c43d82fb0222042c080810d05ee139417e88f90f8a0af410689950c7e15442d0859f12862614148823d00d210945b381b9028224320dcc00103724a9c049455189ca0bdc086820d132a18fc08588f9057a21ec27582fd132616044c88551052605d44904551821a04443e281bb08560904330859705cb040412fd14b0eca1782106c10b021a23e415e887b052e08344c9861d048210ac12f86150cbe043408887c509be040427582fd05e216044c881bb0762452c3b285df20e216c429f865a84bf00ec620425d8b1e07a42e790f2841b187401d820d0c2a3102106c61d09d2137c17d82f1041a196c32b85eb0a26161430c420d852e197c30e810b021a23e415e81110f8a21ec01d810109d60bf408785b10b6e17042df894d010a01cc11c8be10c9218642be851b13222f5c0dd825f0dd21b74106403b89be042c08682f1021e17c497c86570cb213f412e85b70b8216fc042803b05ca099443d85dd013e26244a6807d0aa11776085810f010a270c4f480770aa3421c5eb42e58216043c27282f70be218f40888101021a13ac17e89d110622cf44ac88c7166e2c5c32f84930542108425b82390582160459c81bb07621bca01dc5f109be0bc432b85b10cb2139417b863d021604040878443089e1124172868d10be197c01d80a10ea226ec4e784210e5e1c941fb403b8cbe042c08780850222040408688ef0f72251c4ab807304720b0421083f717be1c9c39186230aca1ba4377803b01210b96085810d0aa1097697c84e505ee17c431e810b021a09741728551815602942fb88fa85cb17c426f82f10cae16c432c8111021a21cc17285dd0ea202843dc83b1074e256c2a889528bbb1a34215824109ca0bdc2f8863d10be197c22484430222040408684eb05fa1cdc3b185810bba1884379855301421ee40dd895a8aa7044408587d50376274a172c4e505ee17c431e885f0d1a137c17886590a7e195c2d8855305c921ce085810d13aa02844ae485f821604344af4553822204343a880a1058a1ee449483b10aa6256a3a8c11102161f541d883a713a615444e5468d82160434087885f014221ca172c2e305c20b9422484430216040408684eb05fa10ac39b87630e9e16042ee861f0ad6274c050895a84bb17c426f82f125f2196429f86570b62139417b863d0222042c08084eb05fa043c2c0930504ba27444188b3d118e2cec59c865f0542090421581bb07621d4434685652296037c06d89efa16e0304047425d8222042c080825b04ba21ec04f89ef13e21f7498189eca60b0444080810d021e25644ca89930f8a219c4c8825b04ba4c0e32f8241085606ec1d8914b0ea31d943a885dd0c3e15aa980c993013e27ba97fc09f092627c243dc10b021a043c43d809f10cd1d76330824108561d742ef52fd8b022ce297dc4eb05fa160297cc10b021a23f427282f70be218f42fa85f30216274497bc10d013a25622fac10b021a17e42fa91ee8be7042c08685f312bf257c4eb52f58b1e07a2979c24304614bc694382fea5df013402d8dd0a5db06f40ba52eb84da079a974cdf1009a3b62008c10502120042973c24d25cb10e404c52e3832604aa2b0c5170ac1150e0bf8542816302c424d80d2a5c301fc26480faa5bf093c2d185eea5bb071c02443ed87d60fb417f52db86c20d3296cc5170332056296bd0d10e562fba96ac22724b548761b8818324394b4e19183b506494b4615981bd02dd47368e6814ca59f0d341d9834ea59b14342c2862f0c314b2e2a692c9876e15fa963c28124754b163ab846d09e60f5a961c197031207fa960c5a7049e16b290dc1e7048607a28eac36d23aa40d28b6c3b30b2246042c8916d24360f5295fc515069d4af68d784bf0699103617d810b05e2043c040840d01054aee28081950ac14ae61f78082a55f4abc61452b78222042c01652b58222042c959c38700594ac65d5846d173d4abe2368be8a55b0bec17b82fd05e22e542368b84a55713e461c4b3f8216043c59f52a98222042c01546a7819a03a4353869ca54f1a5485c52a58d3e0342951c05517854a861508628a3b7033c8ed803ca53f076c040529d8b12079294dc1db03f54a66123812ca52f092c121812ca52b13cc15582af0a754a4e0c9819b05114a4607687730e3f02dc20cc49b21e905ce0f282a303d105c60b882f502e500fe120842b01221c7c01f44158832136c20a528f885e103a946c3ab09121cba09fc245027d4a2e2ca928d03d203de07b82cf01fa1014945528d8b2a0b5492080fd2517130c1eb528989e613bc097812d03ca07a416681bf049607e40ff5287886a10b4191528589b2138c1ce528385ae131c2e7865a8ccf0abc3335281870e0d2a8c2d25d230a15fa93fc1c32446497491050e98a0243a284fc505213d49f628a838d069549ee111812ea4f312fc1cf52778932))) (q (ReplayFast.packedGroup 6 0xaf401c8553021e219c120842b02221f1433085970a42040417281b703760d5449085b50ada14c431389730eee0eac24786f085cb1984172425b8216043401f803b0aae4b34055826311fa256447c82bd0072154c0878867048210ac33085970202096c2fa825f06ab043408887c512b200fc01d81b70376248429785b484c7137c1788354815700ec2ab92cd007e137c085810d05e202ac13185f911fa0d5632c86570573160c09f42638076155c9668c40815700e401d85570b2e00fc2908111021a1a34439842b048202ac3dc8263057225442f0875b0ec21ddc3a5866b12b614b442f84850c490ae6085810d11de12c408887b90d1a0904215866102020eac24187370ec61782131c10b021a02ac47784b102221ee401f868d007221cc21586610076148408084510886098c4a883ab0de21c4c1aa4263807e110c085810d015623bc25881110f721a3401c8873085619842ab85970076148408082630eb61d8c3bb87370762256c296853110be248c3164263807e1a3401c8873048210ac2ab85970bc102ae01f868d007221cc120842b0cc200ec29081110216040405084870faa02ac42f826308a2112415c89c90a5a274c1d887790cd50ae61d5800b0de21c4c1ab4263821604443ea803b0aae4b342cb803f0a4204342f087610e9619ac4e9852d0a5e27244d3800d173502ae01f868d007221cc120842b0076155c2cb85210e6900e601d8557259a00fc085810d04c602ac34682b9014215f447e80390be615442ee89cc8aa3042c2d189b500ca2f4a01cc10b021a00fc01d92cd01560ae4050857d11fa12bc32e81110faa121c34685970202167c2d089cd136a1094033823d00710ae601f80ab0d1a00ec96685970a4204440858101021a1ee4477857d096223f432e82b90b3e16844aa89370902109411e806900732f4c22783dd0e421c6c5c185650de200e404942b98216043447782c9096213a417d885f0be612142a88624815700ec9668597007e148427482fb0216043405280ab0afa23f42fc84af057e0ae447d82970c4e15463ba87830c8616c42f642b98216043c08688550b3e168447a88eb00d22f4a131c4e905f617b401f85c10aa216d4331887b0076155c96685970222042c080810d0b96027c14a87dd057206ec2be88fd0bbe17d4131859f0b42279c4dc8067047a17222efc10b021a00fc01d92cd013e15f447e82b9052a16c443d85970a4204042ef856d25fe18b43ba87810f06452c3218239096a270c2e389e88bbf042c2cf89e70bbb019c5e945cb8aae00fc2e085510b6a198c01d92cd022204343e281bb1882042c086803f00764b342be88fd11f20af443d85970202096c2fa82630b3e16844c28943047a01a42e4c6eb0dae07ca2a8c03b0aa2155a2dac10b021a264404f89ec8aa316d42a845c18216274497b803e8b6b13ac17e8583027e15fa2bec4df05e2196432b85bd0a1625822a9c03f0aa62cea2b6c03f021604348f74557987a13ec60145538216043498045258216043c04144ad8a0a13d2223c80700162482222c5870a490b1627e89608583163420383d6841b0e3495f41b98b1e04fe28586f881c71b1c0a640e1837615aa06fc52909e903760dd83b1114d036e32085b48193013c5da40bb847e06e2051c37102fe459201dc03b007f042c08680bb17e100ee01d80ad007d00ee088810b09d60bf405187d501ba4bec01f868d007621cc21581010216043405188ef090e036c06488fd095e1cdc3a78763048204443ea89d30bc213dc33540c9807e1a3401d88730216043405188ef090e137c08082f10192037c32d85b10eb9037e27582fd0b02042c051853f01b600fc346803b10e610ac08688ef090e040406487370e9e274c2a9856c819300fc08580a309be0bc42558447088a12b44e789cb01be155c2ad80e10192195c2e484f48193192406440e1870a30ca064c4e909be0bdc272840f0b22186406483d481bf137c178865b0cb2172c2e480df0a3213d206fc4df09d60e5c2038c2e8077036c08580a3007e043406f80e1007612ac25789cf0bba23f206dc10b014613ac17e866301b5038608580a3007e1a342128429139a0c144e340df821604443ea84eb05fa03761d880da807700fc085810d014623bc24381010e6e1bc43bf871b0075036e2c089d2807700fc085810d014623bc243868d007613a417d80db0b2e17ba06dc10b021a23bc17b84e52542275c31f859f139a019c1ef40c98b3618fa051c0a9007f028c27582fd007e4bf2063c4bb23cd00fe08780a3118e083459d842b048215f40868959022220c408589d105f6040417e81bb076200fc06280c3018e1e140008141147100fe08788c7022220c408589d101be036c16282c1007e2b5c58b8001027e28e2062c0dd076206ec37982e9018a03243458689216e036404740dd8376038c07080dd05d21a2c34489ee841b15f4051810f118e043408888310216274401d84e90b82177c11f8239047a28e458b8af525f6083459c88fd076212ec905810f118e04344ac810b13a204042cb85a30b422cd48e9848d084a49922bec0a30216274401d810d05ee13ac27282fd0cc6197432f8b6b167223f48e986010afa152c8fe45df814618842e085df021e231c0868959022220c408589d1007613a417d810105d21bac34487770bee28e40008705166a) (q (ReplayFast.packedGroup 6 0xb540f449b9805626e40174291852247ba8fec59503c947ee0ba851102b147de1e2857ea3e313c40f251ef84761ba28f3c21d024d479614081508dab1b543c751d38b1e42128c9c1cf008d462e2c383d4a2df10ec2f345ad8b0a16b42d3843b049e17b28b2c0990101453e29c8535056644de24f863a914f10b44535101892a10b425e82fea1e7090c12485a884ab10fc12a85eca1bb09642fe4f8982f605fc7c450db830644da2d9c4b50b65272e27f89ca81bb198c06e468d8cba1a32398c5190e610896282822492ab14044aa47658a2e1d92864c58d0eb5257628d895c8c57143c31545f3a45e17ca85bc0210882096406b80bea15705f46cc5091832a1404095507fa2764b8c87682170596453a838c58521391a269178688854b0a9414446118c5e184210bc505032648bc10b9070a0f714448765071a5c6064c11292428ddf0e1c377506f870e0c92826c62f21553e6e103915e9eef13ec7cd4d658c5e14da59cc5851671273628c89cc936314644d84d5f83ea024a6aec64102fa1512679ccf31e4214747a54cf38a22143c78d4225844a066c0974c4b8a2a0b1261ec583210912b62c184ac985f142c29d4be18c5e14d22fdc6410bf52f7e288816d04e2055a5e9c3510a752dae263865296cf162427a4b3d89e218bc9668613243e0bbc3324b3b8c821b3216ec2dd0cb5277631789dd25992ce631785ac966f081c3b34b2f8a32430258bc51112c12bb60bf814c947311741a649f182be19c238dc2f109ca0bdc146871a8b930d8c22e85c893df131c32c49ed84060212377c3210dde0c922b2c5650f1d19e63a180da81d741d407586790f1d1bbe95a83870dde4a024f4c51b02b1279e2c9907a93c34a5c5e749dd8c22275e168865a8d13064c34449d58b5a169c4e9c24f241d1d8628a876093a3146484849cf82c205221c8c39106fe0bfa4e6c4710699272e1c9819f21d2264c01749c9870e4ad4934467fa42a00ca00ac353002a19fc19e49c786de41324e1c261029926ee38e83dc9373133407d49b78c92186a158c2b102ad26d67bb816519e526ce1b9817f01b247324d8c471069d269e0bf83732241265609782450255264e0e58988842f085c09749918326097a4c4c12b025e09140a0495f886602524aec28302ad256e26c84e3072d255e0e081fe85b30b6407d4955832a04ba4a6c3f1062d251e2048322926f04d46264929a48202da491c2a3237d23f61c486568d1f0d2c25f84768207040c34748f985a62f3a477c6650c2523ae27384169157000440c40b3816622aa463c2cb03fd22ce17582f505e608b486e48ab854e034a453c34f259e486243dc21524b204b2439c2cd025d21c657689b300ea22aa433cd5f1aca0db46ae47dd8fba26dc03988b290bf091c04b47dd80fa01dc438477980aa013c6984765832a494a3b1c399097e131409e4761870a0d3c96b834a8ebb08740f2475b843e07923a8c495093a0d323a6c4370bcd1cd6141847a8e6311ac2f5916d069d1c9e220813c8e470a040f34721826a312a38dc47700711bbe395834e8dbb14448f8468f8cba47922d9c65d0b65037608480dc8177042405d468d82064322345c32d24911a2692392568ce710a43a6462d8b0e45ba315c361257918a627792728c4f144c8c94623832248d2310d2dd2421180632f8730836716840d940e1876203822fbc50f25b504f62ca83d6827704f417c813a8beb145c95d45f3a48a496a139c51b04e5159e08585668bd714648fb45df8b1641fa2eec281017d172e249862a8b9314741a6403f85a200fa2e0c2d525c116d615884a48afb10dc96f456d8a0e0c922abc5070645154e12a91fa8aa30f14902453384aa47fa247c2d124e11216251920888fb14740ac447b8b2a079a224c4a12201110e25390da86af11041f783d686ab0dcc0c1910a85cb0bbc17c8228852f09ac961426388fa136423d425f8a0a089c097425b8b1e08840f241b78b1216aa0d9c2af049e032e31d84e10bdd031624c863a818735fc6c8836d1b0502ae17c82f5253500fe30684c10cb100ee249862c807300fc01d811102160404086810f0aae165c96680390156154c330825b03662744463883104c610ac47e84bb018a0a7414d80cb01860a845528af5167a16942998b35165e19cc94640c58156042c0d989d1021a00fc01d8557259a098c47e82c90072154c08788c7048210ac08888310cc2165c08080c5154a06dc12f40c5815606cc080803f02162744088883104b6043c46380390aa61984120810d0076155c966826311fa0b2421580c5167212ec2cb85210a5e14c42b68b2f092618b41d58c3e8367096c01c80ab0aa6198401d8557259a165c01f85210222042c080810d09d60bf443d809f052a09043ee826311fa0afc14b85b505ca15b42fa92ff25421dd43c0857f0f06452c29f81b30c8a26c425c922313c10b9601f80ab020200ec29080390aa6096c14a887b04820444085809f0fba04342ab92cd04c623f415f82970b6a1984296852f13ba269c00581b717361a3c13286d102cd0a5e33081bb076241ba12dc0390156154c330803b0aae4b342cb803f0222042c080810d021e25643e2886711f210ac120826311fa12ec12d8293052e0a444908995128614cc2d28973130a462c946425b84b6042c08680ab11f200fc01d8557259a098c47e84bb12b2) (ReplayFast.packedGroup 6 0x1b1c8f48c4123ae46bc5f9409f971605ec8af86bb0d8e027a04ec60f00be4744293846b08da0bc417b828f174630245f18c1516ee0994088810b021a205c3ea809d0f71205e01a8b88901f30649578ba9185a09945fd409f88d60f2495691d71735017e30791d11762042c08780810406043404f805f16da2df40bd915f00b62dcc05b82592081027e17d82f705fa0bc460d80511781017e085860f05fa0bc48e881a1021a017c12c80b713b6027a3e9c03502be1fd204fc2fb0222042c08682f705fa0bc45d58b9517da05ec01a87b3013e1f4a02fc10b021e020461a80c900da0bec088810d05ee0bf41788bb517562e540bd80350f321ecc3e9880f091e205c030809d00be12ec16486a901d12ed6101805117a62e725d8cc1100a22eea4edc05100b62ed241cc7c3100a003c41c48138222042c086931d1026276c53b80091255276e00b801b13b5149e30784df02160434272852708ea434c239476388820cf419f836b2639149e6198b3f2622183c8e88441021613ac17e82f1021e149c60c8bb10ec606845d28c0f25724122607d31d17152ec617882fb05ee183c8e882fd18162cfc60c810b021e0204101808307de2ebe088810b005640fc01645278c1e474459f85270b2a0bf417892a903464adc2ac855d09e91c6e088802a8a4f2cfc307931123a2110427582fd05e21d8c0d085270e36303c99989c68e372cfc220817b0e362eb419e931d171d2eb63848711206e19bc8af906b173f080c12c91be8e3711041b7833f13da1c22293c527263e2e7a293c10b021a456c3078c2b2622474438d8bb11746149c9978203182e183a293c4410d8a1c243b4814b029a0cf42fe852702fa0d4430e8bad185e2eba60bd1d1174640dc08e8b6d026a2e8238dc10b23a2110408680b704b21c6c2924bfb981e2f4e8e2906a8e372cfc085810f07de271c607906b02f61b1481b932d023d183e98091e126021c6c98d80c9183e4c4460b844117f64c5c5c682590c0e183c0af91070ce22f4c612471b88da11c438d530987de032459f9308a66b016c610533387de1492915c91310b201a448e414f829e13d25eac10b021a02e2307c2f705e2183c14540c997aa0322824c36f13b2412419c4bd583a648ac8f0810b021a02e42368441167e0bec08882f1021e149404083ef081608ac916804f17a94cc609a811aa65f042c0878080a4570174915532d84060202915c04f17911c6e38d810b021a0bdc178922a8e37137c38d531789be042c08684e5262e00e22acc4df0222042c27583990ab200aa5ebd10717ad30d6085810f18692f5e5eb804b177d4c76088810b263a4cb4997800f0fa200743fa532f8222042c08687b3003a1eb2996c10b021a003400c800b11cd4c76995800b26394cae088810d1002003c3df532985f60bdc17e82f1178e41a45e04c3b86e205fc88843f387e60fd461d53278a024702987c05500ae308261ac221010130ae142846f0071309e61a8c27261e30aa61ac36f06e630d2992d155238b40e48af4bc580962f1289ad13523c140fe0bb91c493db042c087903f206e0c5c08f83ef13d94c8e00380050f314c86085810d016d4c7e0268b9ca63b042c086892d002e23ca98dc4df05ee1394178828b08e600e298cc11102160e4c01651e18216043417b82f123c248aa98bc0b708e94c5617884df0216043417b84e508e600e405c828ea627137c2728475050a11ca988c2f705fa05ba987c36d06e22ea2602cc0502914c3626f810b021a139405c80b7050e11ca985c227081d4c264e38c1c97ab2e745e389c717892ece5ea8bb300a62ed2983c373062d4c060649300a60b001c3d25303871a068a5eac04b009a2f52064c05901914c065e1804d17cd2f665ec92ff17652f6697f805117b14bfe02b804b17914bf626f8111021613ac015802d033e0e5a97dc4a721e94be6168828ea5ef138c19852f389e2048c0f251ef8b2a0b3c8f752f18866025a491c21f12464322970c4c102794b7e09e9265085a131420b44d38c7218fc22c849f24c907be26981eea5b717b4907843707a54b5e1b98544a57f04b40df812ea57b14348bf52bb8c7249dc1f3863c8ccb196c33284c702794a9e12691fc886710cc21c83d28eb7163c3ad52a18396012290bc57f0572160216ac2d3059a0bb4175820103f616240f440f985aa021c07c4c07810e03ea302c6050cad09be137921686eb0c341ba41c18382158a5cbc4ef0a692e1e5c38c0702be2e5a4abc2d312ad4a6e0e3816ea1774a6c85d81e7046213c40954b8782c2058c5c3529b845208b4282812aa3270f148c95261855a43d28c5c2ad24c10f9e1f3918a918f090c463495d82fa046a47cc24312ba23e483e528d8c5e143496686130982125423a45ffa22219042ff419d833a49ea438c58903cd1f763ee88709ac335846c084511b193d6e28b8501249e157a763c44f1daa3b242258ec6889f3d6c228844f1e8d48fe0d5923f099a469c92b51398a3a44e48765273a5e20e7a938c51d04ee06440ac52698432049a932c59507a9229e3a888a6a4b3125c1a08478a49314740aa5247892e11e23a0c40b044202222ffc5ff0ede1d028f8c20f10f648148f8524580ce19ca91ac58f043e14142ed522fa37e4bcc23d52198e12484639e911085630ac405b520986d646ba902c211049a02028ffc0b723df)))) (q (q (ReplayFast.packedGroup 6 0x52a01cc09d00722e042068b6c807300e402fc71b029500e602f809d02f200e427484df05ee0bf407381df082205bc0a587d10a1601bc1f940e7829600e427484df0222040408684eb05fa0bc498883990fa208a440980e701ca309c00c81a10a7e043c039850b082e16c409087ff0f621fe41d184910b8e173c40490e30cc210ac3c69076824316c428587d10296043c03981110202043417d87bd104e0a7409085c70b9e1f9c41e883f047e06d433090c485f716c417d81110202043417b800f0f6e04842e385cf043e1ebc3e490e303f608fc0da866120ee1ed43c782992295142e0a587d1021e01d4088810d1071043e088810f1136239c3eb405f8616017c2208b68881b052c088810f26222e7404588f0813b05e4085810d013a02e21f9c89b001a1f82114c10d101e4cac006800b123502760bc840d0882017c18584df0222042c275802d00560e5c2ae8559226a137c20684eb0882017c1858111021600b41cb802b0aaa027497e814b262200e427482fb05e2043c98a93130822181c114853d0bbe183c1f987d100de01e445f409da64205e202fc14b02f2026c02f809d00ae1f6204ec50b02f2017c0ef814b0f9e02743b1808b0d5a2f223b1c17903be4ad459f80350296015c0bc81df021a043c088879118361f4c3cb8163001e30e41b087a08a1705e402f81df029648c4987405f80be20dc28592ff0295142e0bc814b18564a8a272c407232d017e0a58b75178a052c02f804b02f248c4951814a80bf044417d82f705fa0bc49888837177e2dbc2728b8300be201c0af8bb889cb139441b931117062f1c0bc803905fa0bc499091e104b216545eb8bd10ec6141c84d850b13511d8e5ce8bbf05f60bdc17e82f103422ef43b1905320d52dd60bc814b0222042c9908259005a00ac1b5817716e6012c9944b7382f2052c9188b7180964a8a272c4df09ca11cc5b4cbd502f12cfe0a58057175527b6476894a93b70dbc19d49a9834e26224cdc3610a1e14d2478c89b0fae002c473c00f0f2d1f5e088810d021e226c42c800d0f211f463eb87d09137043408788630222043c44d80090f4120de025814a8faf0444085810d106e23c400487d6906f0444085810d001e00343d648178a06425a3e8c111021604344d488e700161f42407c111021a20dc555800912d91f86086810f10b2002c44d47d99852077c5f447d382864c423e7c14b00ae014c5c981df17091c6e0258b828d83142c84546ad80ae052a353c50f0a75149e0ca92628a4b057c0a4440d80722ecc0ef8bd8829700e40a541df88da2f520c0c065119505e601c8bb282970bec17b82fd05e22f6a09bc593050607a2064c283237d027601c8b7100ae2df202fcb83006a2e7201cc039009a2f3201cc03900be48c45f8405f80be2f54980405f80be03245e1930100a211b4610408d8d82047a02fc0c9171a00e40648111021602345d3922d081a017a046c08d0882032460f80390216043c09b8be7013a4c3209bc08d0882032460f84df02161394087809b08ea02769848082811b03245ea8be7011a2cfc99a408d8216032404e8c0d022200e49168ba717aa2f9c60f84df09d6023460e409d81922f545f38c1f09be13ac08b840d183a017c5d3808d87320dbc046803516f50236088810b021a1efc3ec80a11089017e01c84df0222042c27592b7005606641cb4039819202345c6814b013a042c02f91d1011a00e412c810f0a4a02041f78203026d052e085810d00be02e40468b3f170a016c5c94137971e2e245c88b8b0a4e2ebc5c0408d80be00e417b82f117aa0a248e88b7f1826060417e82f102f2068c17d81370216043c04e808d0102080c04183ef2622017c08680b9256e4c645d7836b17fa057c09a814a83030bf417881790346042c087808d0102080c04183ef05f60bdc6059319175e30620bcc10b0e3602320a5c03904b20444085810d140e266c47f87df001602848498bea811b4c4402f803904b2032403682fb0216043417e82f1021e02345d38b6d17422e948e8815f034204dc5d1814b026a1b0c503899b11fe22044fa86b1096202a4243817900c2045414d86a6811b4c4402f806d05f604440858101021a0bdc17e82f1021e205c0d0813703be2da46058b7917f204d401a87ef0f5e1e543e787e10fbe121c14e80a1096206bc0c086a701d2023435641df85fa0bec40b813705e20684407931102221f4c5fa8b7502f600d40ef87e08fa70444085810d02be1f4c5bb817b0fea2694488800b23bd1f4e08887d302f6304a40bc0c923a2308a407c09d18651f560af90928c1f08cc5cc452786de05ec83589ed0d89027e50687e10006220a04ec05f0072027c085810f010630d417884e909be043417b80b9051e14641a6834f013a0e14207830724c9077e09a8c02813b017c01c82f105ee042c086809f01720a3c28c834f021e02040ef8083013a137c275839f063a13d204fc05f0072042c08682f705e202e4144409d80be00e4088810b021a0bdc17e82f1005600b41c681a323a202e4949405f8222042c17e82f10c1e4744293805f00564c0c016405f8a4e017c1e4809d263e4ac204ec05f0c1e027499991d10a4e0f2459f846b0b2a11b417882f7051e07a4101880f0b2a11b417882f708d60a3c0f4820305f60bf404f87d517ca01345e047d582f6457c88586bb06d6) (q (ReplayFast.packedGroup 6 0x7bc19a82df93022d6452f823780d608ec3e441ef9a2e058467541e385322d6c4cb8b6114da214c1d1806b0476044c00d82df03dd04a609481e303ca0a2a0f1cbf903c608dc58c8b21164e2a745918ad5028a438c51dc33519fd08de11b8a53141228ec50b90e303aa051467e4237890e08dc5988ab315ba07540a281131e2d08de11b90e31266046467a8ce917fe07540898aa4926729fc4998ae7022601ac39c4bff99f233a419a811315752fe65128b03162a2bbc5688b0b21c6046419a8cf88b332ffc2f685e909c2166427a85290b0215e417a851317f12ffe17c85810a5214b427a859922de179c21b830897fb197415f91e30521120624084830912298a240ca5109022932574c2bf05862ba25fdc1070b652fe631d863d0b3247025fac4a30a5618f25f9c60724ed190e164864297e30ab42524bc392ae2f0a5f6cfad09f23c7a5f5c595043a2f540f2441189ba139c2084339a0960ce25f4c37f065a0c7a5f3c35b03bd2f9621b857d235a07925f1d1bf0bae175427e803e97b712fc261803297b318dc2d392950b5d18462c2850d0c212e8e2c68ba297af47f45eacbcf237d05e61bb817897a318ac1f6837b235d27be2eb85d305a227ba5e7d2bf025e4a5c41b4bcd8812017c9144bc987ae0f545e3c401178b0f940ef40ab815615625e1c5ab240e48aa5e0c4f30b552efe27885aa977b0ed41e1802c97770dec1a54bb987d2161c8868308976f41843b982a721e92ed604392070bad2ece0f281e704b2080c5e94bb18882271a5d7c4bd08f12eae1df8538975344541ffc08107fe02625d3c04d00a636aa3b5c76b24992e962618ba508ee098c014849706952e9626191a69723164c5c84ba38a06101c1eb8ba187a60c9496984bf092a4a1c0ef4b9d8dc6099a5cdc23900ee023a050c0a101992e6628891f28ab30a8c2ac469987561a625cac4bf0766077a42fc18b024d10e6978843910be4a9a2afc4fd0abd2e4e1b7831297230a0c5c7c1e7170a07a25c6c58d07aa0f4c22b83fb03bd2e2e236835b06be0f840ef8b890993132426692c4971302fc05c82a709492e16121847d247648cc17e41dd83b607748bf4b838a0e04b25c0c36124f91c96392878896ff01645bec05d009e3702407c02b101e00ca171c0b905c602f2143d1a508de4774143844901792dee09e85d924c91d0637a928b0e812de60f481e109e608a40ab4b77843a495a5bac1e724360bf226ac59321aa173c39144d189aa13449524b738552471a5b8c1cd048a068234fc067091a1a7c0664541895e197408282950a811b560e692172415157e32485130abd15062fc90b281d712ec00e854101d5061683a86d503092dbe16d865496db12fc1ce4b6987ca0c241e884e309c20c644dd4b3f8a6a4b4429c4a2d809a37824f0c4fb1f7d26ee1988308936f10bc0ef439985960e623c2c3af0852000c11e80650f0900ee150803a935712e41d28736935304142498c3f0b9526960e6925c9347108c85a41c1839e07024cec40907a1261626180fc92af23e444b8067151523e60358065113912460f3822a890f121c248896f090225ca248c48309122612243c48d0922121c5a542e3859e03fa16fc2e305be476a478c3bf25b921b643688f1112201f444348f180e601d4516486d934621b403b899c86eb12cc1ba460585a21812473c16102be343a3b0c23d0ec1231e1d990bc913701a444d48a780ea024244dc3af047a472a41ec58d08060f5a41ccd771f123dca41bc2a3059a0682413c3e103bd204e1b6817d20d1203e1dc92a090130164403c04d1b951fe617a82eb02ae054428b81a88fc303cc076802902b2494c146450ba24e4b3c20484eb070e0e0c1e887510a151bb632e8421020e0b2403a86ec8fb310ec1da81de8faf148c73747d3826a313a3e8c05d1bf11f3e14a829d05362a0a3e4c1130e711ede27d8fba81f303e407e478d84c237723b1cdd502c633323b0c06901251cbe0af8cfa84d3033c134816302be3daa023c2e90d4a0332013c0050081009625583cb083a26ec3974023808e008c01280271349008e4d5802314f11cc6283856d25a612fc0ef472b89e20f4a02fc083011210e402f471b81da020a37ac7410816043c05a813c8dbb130c264813c8d9b146c28b8658856309c415846ad86e2486419f42b58c8209940be86cc81a7129c15a80d28d17162c28989b68cc305ec8e6460fa0c6046a01cc03913c1177e01c89568bb300e445345cf807223e22aec0392201156601c88c68a1700e4939439180720e42276c0390e6113ae01c876087db00e41f6429780720a5a274c0392585137e01c872a885700e4944440d807245b21f9c03924850e6601c9238870b00e434542ff80721b7217ec039179d0bee01c917285ef00e487c427f807209fa178c0390de908a601c85d883ff00e427641df80720bfa0d0c03903fd05e61ad834a824300e41c1838505fe127c090414b80720d84184832f065a18ac3b085f705fe1264090c535022314ec0e4925c821f088497a410d8cba0b0c85c410b81e2468a080c0ed222a01be041805f848e026201cc03902f2052c085810d00ae02e405b806f00be4c4c5ff83612555017e085810d02f201bc05b82810172110412c814b0096017c01c835103be2f1c5df867102be2eda073c50520d90276286909e80732dcc01c406f96e2) (ReplayFast.packedGroup 6 0x166400584f30b06163c2c685b90b6e16ec012852d001e0bcc011c5ef086e10ec184400f807a15fc29f80250a5e14b42a981b30b6218ec062847f09c2127c253920b0bde0bb411a8047001e03440118859112e227c44e88a112ae032a011c107011e2b1c48f8a8d157a2b0c54c865d05860a6c4ab8425095e41d486580bb0f0e1e3c1d1880520e6452c05081b10045023e21080a51522244c54080cf12ae023a052c0a5123a248491580cb87960332052c4210536255c06680a5152e032c56040a5814a0f2c54d40a5884201dc5cd869f0d22026c3c1828d019e2b240528aa681a327dc50489f9140a23fc4408a0311f21074065c0cf011f15945cd400f804a14b429780c50c7611fc270849f094e011c11a82ed09b216c4065808f144a24045118a19144247e4442865d053a003c25a841d00ee0432047c08f121a242c4848857079601a4066cdd11c4e07b46fe408f853214fc290800f019a01ac068869d0d421a8c3c186950e2a0d64047888711222254067c2c30c8d023e212808f00da21b407f83a10662290c5cd8a26819b04145318a2b14c2299c44784af058601dc210865d00ca134486540cb804a14b429780c50c7611fc24f84a7008e08d429f8521036a032c32e80cf0532044c0668105001e05a436986cf0d4a1bac06882c300d6019445e40cd8226138426c89bb02960e848c980cd010e00341718ec70f89033e2d880cf1286250449f885b126a12bc20e83cb058601dc83a872507ed033e32e823505da16c4082829d001e04a406780d101360a3457481672296019c3c78b0d095e41d20b3c8b5014a22b2094c65d046a0bb435186a50da20ba40b38ae902862dca065c0cb162a2c3c5898945116e2bbc20e83cb09560a74007806700ee2f2c086c4d10ebd032e0da81130196265c4c3898f10d60f2c0348dd081970a6400781690da61a94068806b00ca2372023c04716a2294c4ba8b0315662d4c5a681130251011e11a853f01960d3402340cd822633b2065ca8712322ab455888f9155e0f2c710404781960334023893b12e2218c4a4829917f5011e082829d008e2bfc5758afd1162043420e80670d2a2e6a023c29d020a19740898185163a2d245a782c300d6113c0234185820a16cc58f8b1b025301ac1e58dd0819b293c50e8a29120a0a6408285b281970b9c0da8a4f143a28a45288a4d120a222c03b806b083a0f2c34f8e1508a238aa01ec2f505f2032a005c00b01be00962c082f50c71002e0d985990b62165c2f1859f242e1b5427a82ef035a0bd40e481c3039e14a45fa8579088649dc29f8547210a312c2a480250cba002c01e8a77150e24644ff8aab058e041414d823b218900f632e84870b620614257803d051e0a2c04d81d303ca171c066892b12de1ef44b68971058e04240ea40cd820a0a740f180cd0fce2934004812883c719745658aff15fa206c57d82c703ab10741d390ca819b0a74082865d0476044c0f886db0dae1a9437580cd058e01ac56d403d807a07520c2c48712e62c045288b4b0f9220ea01ec185007907565788a33165a25443e4882a830b197415f85f920ee1e1c3c190730dc6082c4828185127500f6525896d15f62cac11d82bf0a81002e24385b103e6002c01e81ef066a078c4168af31666254c0ea8a3483c70cd4257865d057e17e483a87870f0641cc371820b03c6061449e420b8526029413441ef83de003c00687b90f6a1ebc2fc81131ea100f6105803d057e0b1c56b403d8cba41dc3c3803d20e6256457a8b35106201ac878420b908a25ec5848a5916ae07560068236807b1e2c33a8783074607540c2890d0fde00f450a41d58746250c4118acf007b003c00d803c830b044c1488b8717ed002e32e85b1001624845528a8f140e2ae408282bf097246d4148400b8b6212bc00585c7030a0b7c0ea41858ff62a7c54989fb14e6006c16181190309075625782bf0bf241d43c387890e521b7c22a83351512280453c8a95047604640ea820a801712bc32e800b057e17e416f90750f0e1ca422a8453066a2adc1e58ab480172a8c3fd8a83122a2a8420e83ab0f9e002c035875e85bf12bc2fc80a5122623fc3d8810917f907ce24385b1051e0a2c04d81d324ca07942e381f305be0b842578447123a247c48d83cb066a344a223c65d020a111c5388a89151a2a2c16383a3083a432a223c29b019e04a434e8a7b0f060b1c83a42e192422afc547829b02510b7e16f8447066a453216fc91b001620020f9c1f3001e00343e087c30f8a1ed43d787bf0796044c19a8f4683e719740f78ced03e60b7c4a18b0d1622208c082829d083a12d434c42df8cba12bc19a893d160e2c1440e8105053a107434c41f38532044c0f1812914c60cd452a41e3921a0cd4483412980d6033c34e86a10f061b640f982e1047641d483b84b514ad009624381290b8e0f4416f81e300490b7e5298975107e2c0a012d0e305be009454842df90a607bc16f8335132e2d8411b8a6c83df07bc67f485395ee2c545688b0b028a28ea0f1c487051e0a2c04d81d303c62a445818b15161e2c4c4128945161610741e584ab02120a7419a8c310d31078e24381e314a625d441fc83f15662d343e4c23b022601ac39cc0090e71078e8718bed004a078c50b823b12650096405892515922b1c5608abb02120eac03583cb066a30c401241e383c6))) (q (q (ReplayFast.packedGroup 6 0x40a013c167018e009c4c6898f12ce219448f892f12f2252c47b829f035e040e1d282390205009e0828067119a238c47088d30cba18944d5877e801306b40e681c3039e003c0b38027168e2b144708a6b109e263411f800700120a7403390de804f197c312877b0efa1e0438e867507ba009c432891f121624bc083829f047e452c163898e804f019c466889f0f4e224400483af004d003e5ae800f16be2af45308ae511b2260c32f829f047e0b1c8ce85ca82d3093c28685850c224b3416882a3034215cc27a85bd0bda136c4ee4167891a122c4c640c787ba1c6433b87830efe18944f580c716c905962bf82ef23ea0a220b1c50d0c5e14dc247854b167905162de84f482732f24094c46303bd0436110840b0219044e864821f0a0a2f52086d1fd0b2a04f4914857d17c5037e25e841709c211e2069c0c90b9e1cd2068c281236e2dd40ab40cd83ee07e40d040cb88de4694856828521aa16948c8861505ae144c12e86648177130c60340b195da05fc90886c4815f16341eb40a583320554478802e814305ec35c91548127141c095408f92ba40e482b406b805a0b6401740698b1a04fa032c1351bcd0106461807d10fd00f61d786f0804701d403b89c0801f042408287c0801b0b2c439400b8c96193c2f682f90afd000e0058023025204e40d880030272008c094810d04aa13c427782ef035a0bd417c81c90386073c90785ed0bd2136c20d800d019e003c97d8597007a023c02088ab115d010611d804111321e7c430811300d6123439c404184760004034883510221ff432e82c70532044c857403d8b2e01043cf8819007a1ff2020c04100ca2be44578939047e0a74004873280cb044c628806512ca01a4430406580d60602020c899150a2aa453a8bc3122e1974163829b0175003e01182f90bda136c2f485970836138409c8255021a072490781c3000604a40078005008201940c284f109de31745e18113190a0554622816318f5019617a92fa8083000c0118255021a04a409c82f9241e073c2f684e109b6106c2f48597001e001417781c305ea13c427783090a5a15e431e83690a9a14044d8834f005e2fcc07c849101061f7463784f918d1003e17780cf0392073c00681c305ea06b4277800f047e001c050803d104a207c4068821096a0b1c020806725f61ed2020c65d01260104348881b0f060192050c8030fee1fd4402880b00d21d8432e84b5058e1a443c180410ffe019629685790c7a14fc0684041875212244d1403d847e0a64089803d102a357c03287c101a6055463d8145105e1814057884d0fb61bb4423403d80d207d43b0400f839e070c0e482f5035a0bbc3d3879b0f4a1e5c3cc823b0532003c29f854b0ae61eac31e84b5058e17c40da400f8af2196c29687ab0f42197425a82c707521224379400d8212041c3cd879702263002001c13901be008c094810d04aa02840d982f9039e483c2f685e909c2136c0018109020e1e52001c597039e070c0e482f905ea06b417781670082000c1a883a9001e059429085730cb6029401e8a2513ee197425a800d019900f601e80b0814b1e5405284b50fe500f6006803c816312241d48a091102197425a8069134500f624483a911360d6444a87130cba12d4378400f940a224451180cb0fd9000e17781ad05ea0be40e481c3039e01040018a051122293c511823d094a003a001c1cf0386072417a81ad05de059c0b2852d0ae62874507888b13fe1f9c32d823d00d20a641d7800314a619cc01e86ed120a1204058899e82cb15e431e853f0a96153427f85f102d205945058a1f144a07543f141658be2078c0b4816702ca28244fa87df058e000c32285650ec1078e0b4888d112a220c3ca81d5874a006c16383750e2e19120b2c29902ce08f403481d514be1fcc18680031136328c0b28c7c83ab05a42f881b5058e027c508830d18ad06d632e90b28083059c4478a131442280c530823d05320104526852d0af218f429f854b0a9a17c453381690cba460a020c7eb00060ebc510823d140600343c2804112121a1c06986950122229c0368077134228ac05790ba8367008c0948139036316040c2c52d061105a625984b514bd059e2118429111d04e6011843b0cd20be42bf84ff0661037e0e6857f0a02037a050c023021a09544448a1b020e08f40508a3d0a5a463c9358579035a0bd40e48a0d0a7e152c2a689fd149228fc14c865d058e1ba43c184a30c7a12e4068c5f10c8902860118255111204a45208425020e043424480d10b0215fc965852f0a96153c05041298b3e1d32086c24f0b4217a206fc253027102864fe8a3f1492283450d888909720e8c32e82c7035e08f405040d185de06b417c81c90386073c0e6920f0bda19a450689fd1486136c20d843f14361f94444823d053204241d5803d1492033e2a5865a807b197416384b50de5008e27e85030afe15e42968023007a178c2cf89ba819b122421184d70e2a0d62065c00d1135029621281070fc61f9c3f987e500d212241d4865d2169028614c86f2804713f42bc852d0afe0be43178022811f01cc982883280e7001400088ca808f21343ed87a510520b1c03980ea804b04d4649400f9122290c3f692451215002e2cc800b0b16003c17a82f9004a17bc27080df0c7d009600585990c5e189c2bc400f80161664313857e8017) (ReplayFast.packedGroup 6 0x1d2c07088cf168600043824027804e00dc3f28a471486291451f849301b900de01b8091075e197c01d89a90efa1d2c0708a690966296a01bc7ed0fd2025c3f84027920e240c3d789091216243c25983a5021200da007c5b52452074c01182ab0a1a14842f88475013643548dc82d703ba08a40d0853f0a024a6c0d6823100da009c0398109018e241c48189091216003c48740c781221804150803b0eea1df4370874b018e03840338892818f28dc50982bb04cd02465328a6b14ba29bc24680dc80e71ebc3ca87eb0fe2019c063402780ca009c08380730122198c05d87bf0f761f2c3e087c3096603aa05dc067108e2104425883309660412048c7c700ce2122039c23f0002024434886930d2e1b843bb87030e96038403983af065202ec4be830d131502ee2e5806716c501ce5948ad9017625a2013c119004e01cc00288d1119a233c464848b01bb12cc06e41198f4e1e443d1879f012e1ea2013c11911be239443488db11aa233c32f848b0b9612cc3bb802682330ec42b587490e9e1b84373832b118a229443080bb85760a541334075803a18bc00b8b390b0a169c4e9824f0a1a14d400480bb0c320d04081922909ea01d42ad917f21a9040e59c80090556161431781030b4d02ee00e85850c5e169c59c824f002e17b426d82d10cb6156c8e0401d8b0a2ce431785a7049e0024286801713a617b427084db0c26184405d801d05de05ac1529229133611d2075c3a5016502ee317850d0b0a184c59c80090556169c127828503f50106326801b8c2609ec0fd40179672161431785a700120aac127850d0a6a178c00d80170342193400ec00916720aac2c2862f0b4e093c0d0850d0c2609f40b7401b86ba0d8c0ef84650c96184200bc009037a157c0e381c502d60bbc2c2862f0b4e178c28684ad0b6214d459c836706ca077c32586130c2209642208469172a002c261873b054a076c83680890302140c01880bb0036005c0208077003a234c85f8876803b06bc0338b54802f01f4023806711e61efc00b892c803700c400d801d008201f4023806711d200643d9401d806201dc00e807d00ce011a00ec11910cd006e018801b01d6010200dc07d008e007400d80670f5903ae018807701d6022c03e8d630233030466140eb9942324c65b8c791366313205dc0eb10da019662e80651ba502ce20e80378cbe122c01b40758a1a186430984c108ea138427184970bda14d4324803d839215fa01bc6f10eee1892013c109083e00f2011c2db05f9003e32f848b0c4a12cc1d28c3e8017125c25e81de801341340058611092e110459c862f0a1a16143098259001214dc1de85a7049e14842cb85f1236601d42f68b9503be16c42568627242e1b5428185c50b8612a42618465035a070c0e78031004e0a0c05981810112008c007804100fa011c08383d907b6019c05d865f0c4a1dd43bd877f0f061a5439b80370f5a190c3e64037806e0e9c048823f120d011e023811913be005c56f41198032006c4d740479082011c40a407d8e5a1e8c3c9801d0f3101066a58d531a8635244098d44801f003c1ec83db00ee019c02088e311c2234c3d3865d02310106020865d028a01f4346879d074e22ea0a2c79310fa21dc08cc3a7135101de4f6885d00fa01dc42a402380ae03aa007c00f004621e403e88bc81d736c46d18da11b4e204c6d440c789160f7c34d8624817725fc4cc88fb1262253c16180ea80eb161431784db209a002c30884970a1a184c00483c9004e0a141b08474804f161431785a700162ce428681190c25002e826850d0c5e14dc1de85850b4e2ce400584970982077c2f1816309e9002e826850d0c5e14dc1de824f0b0a4b3415182d1034215cc005814513b900262868585001213d2005c4db00150026286862f0b0a169c00486190c2616f40b1400996720a8c12c85850c5e169c286853700120fbc82683bd049e14842f88169092e183405981652452076c142828304f606842b981cd0386073c0c080bb010a061401880271d3e0fbc436807500fa01dc2f6886f095a031a013c3ef017648a422085850c5e169c59c824f0a1a14842f8816710ba01d40ef85ed095211942568503004e06bc02088bd0f3a22ec460865d074e10744d441af80ce008a03ac41b087601d20c2c497097e42c20c0c43f0a66022426181de82cf48a405d8031010a35346d58ea31cea05fc4518ad300ce249a0b2cb390b0a18bc2d381198546040e12781fa80eb01d403e807710ee21d442a809710f901d642e8103096e01d402088b91176230432e8105874a26a2081c9bf137a271404bc4b3074a197c4d44009a09a14343178537077a16142d38b39049e14840b48441092e00245ca82f703be11a426084c3097a119430982a3016646cc2f685b1095a189c90b86d50a0617140d681c3039e059401882590be20a0c0448097001e009c0818067131e24bc4bc894b11ee0b1c47680ea820722a445f8891018f046441c40279bca37bc7128e0910263852004d04d0a1a18bc29b83bd0b0a2ce400482f5054615fc309854b09e9002659c85850c5e169c286853702d213d42c2862f0b4e178c218843b087e106c82684970a1a14dc1de8b39049e14842cb85f102c6184c059800903424b2c2ac88370afe0b3c29f802716ba2d7c55e8ae5168223644c18b55164a279415081af0926)) (q (ReplayFast.packedGroup 6 0x12c688f86ba8953110425444af8b260a0c2e781e6895708cc77644a987de04f2253c08124ce021a252c6790df90b7e85482de846b163c11a42d1819a21c2083c10705a1128e0c4815885c30a5c13b82e0893f14142c6920d044e02bc2ed84c12356182427a42d18ba60b4430586cd25f10ebe203840107f20fa41de83af03bd12762c38ba121cd12662ca849388122e8481e448f893211e2246c58d0581122e22c83e689130fbc31644878502043a061c0c3090e3fe41b78fe2890f0dcc1b88fd881c312f4070448380ba013c7134481897a26da23fc2a3051511d61fc839086b3057c1ac44658996194a22ac1fb0b55114e831811c889f13ec70240f981f2020a224c58d07aa176405743958a020e52223c75d179e429a21fc15f0141078614081e088733c74728903d1e3110ce2198094886b04d464e438f881201ba1bbc099012a091c82e432d871e4342190c32d06ee0c82088c111172d0f661ec91ce885316345c6845f07a9019e1668067051d109e1db91ae884b0fa431682f106110cbe287899b0bee0cbc29c44218a1e453a14ac37b05290cbe15980c482f30cbc0bc4321869613bc19043dfa59246bc2bd43d7880a03d402f43d18e5604aa0f9c59503e50eee21a842f2451011602283b9235d0e8622b8b6906910de628a834b069a0de411d434780be133426182bc865f0f84197830882f30eec0bc834704760e0c1d043bb878a13cc1e989f3065a10441eb408987be4a02037c06f011104a621083bb06020cbc09483d0884713c41ed85ed05e6093c93a43db89e22efc1ed85a68843125c24e83d0883f16341ea441d83960efc024441ba3de03ea208c3e104750fde8f583df89de41ba1eecd891b1a19046c543db855e18f21ecc4f307a90f3e2168bc487970fcc0aa925305de05d21e2c3c508020fe41d2837706322f1c18443c588020fe41d2834709de185c20083f9074a08ec1a4434782f208ec1a343bd8b0e275424c8444875f0cb418483b30c2d0eae8b4801722e10ea60b892ed13d10e9e035804917ba0bbc8ca43a586be2f9a04bc449012d0e8e287814b02f215742fb43a196d2077a1ccc309076a0d2a1cac58723810df68d0910e86eb0fa4002433b8b22077c17b840507ad0af681e840909e20c920f0c0ed0ee602dc0f082ad08310a4e0bd915d22be2f4c84182930d7e0af4828833f067612c424180e90d5e1aa402e8b9c83e7141c1e981f307ad0b0628282c1080e07cc1e94363a0ca19bc16c423b88be08ea1aec36306ba077a1b3c051036a015c6ce435982fa40ec82b434f85a60b2c17782eb23f6054219ac5110d110cae10e842a8047109c01142fd89f240220cbd27d041a0e3424b910f006603d423b414f8b2a495c0a781e8831306240cb82fd106e055a194c18704d60682186c1e703d248bc12182e985d60802173c45f08ae209c91442e184d62e640d042df819a0a6216ec59303d2186430a8513250509be26982af04dd0b6e14290ad139a11c45f880bc85b341ac898915e85af499423d918b01790b3e1b9912915d90b1e1b7839a857f081c1308bd28577120c35742a98c5a11141f78bb0854b16541e991fd0b5e09242e392da8417082c0f2429f849a0262122c245049647f212ec2ef04b907560ea81e4853b0dc40bf906885370dcc899429984de484c10781a0852b0e2c0ef429187c60fec1e7428984ca02c213dc32f07f20c8a134d16b003d09760e589b884a3094494c422d825e26544c482ef045909561768140847f4a5c100423da4de196204fc51d2102450490a90ec8003027c99188110002229211dc45703bd08e627f82378b0a470211ac75b043e082e5e781e880070f0400141f5844e02220f9c495250e1cc20f8d28d0009029628b80a483df165421c41ed86e21daa085c4dd02150426286810883c709e48ff41d58496433a0e1c3bb009106d602d8ba68367125c463414b8a1e052a0d8c4ff06f906be0c38f5a833b12fc92c4185848a0e620c0c39317dd05a61548bf282cf125c5ca41658a0206720b1c4cf05b905162f985668233143459e41098b0a2772083c5d7098e174a082c1871731040e93f809281d710442ae40e18862077a06ec4f91c31031e27b8f4c81830efc1b4408583fa021205dc37306de3ff2059c4df078214e204bd0ff0a7502461e28baa811f10bc1e181de801300b41ca8008810b04ec12b4077839e47da03ac4fb205101ce27d8cb880cf0bd40d14041826a00de0af808e804f1d8c0af816119b1008e8ec85e0803b1104827401b89f64012004c38103bd00160048b390556161431785a7049e00140e481a10a1a0074328801a803b00240028b390556161431785a7049e07240d0850d0afe139c02085ec802f131c4eb400f9b421f4c6cf400783ba45fc165822a800b040c03a8b390b0a18bc2d3824f0012007401180170bda106c26d85ad13a609542868535055614842cb85f109ea16d400782d103b60a1414182290cb6301c94d853f0a02009c0328005006e21843dd896912c6259c4b58965020e0ec425980b2800b0214002800700ce01dc6364067800e31240608c78800b00c408c807d000a3132007c62f0a1a14d40048b390b0a13d42d3801713a601d4127801d0bda106c26d84e10b5a09542cb86191336003a01bc0670cbe00ec01b80bb0f3d019e4688067168900de3bd877d0d2a) (ReplayFast.packedGroup 6 0x1034321856b040a013c6f882871c4108e600b840d0c8615ac11c82dd00ba0d5402a804f0c22164423784e5207a36d2308c05d06aa403c31386471a3a00dc805435582f63e6c02a86bb0d8e013c2928d1d0b2211bc81e8dac85bb0d5402a804f0c220b748cb461180ba3f7a1aac17b1f361aec36385251a1908e600b840d0c8615ac1028239050e0aee0278e20847301540278238840b017400b41d982f60dbc02e8055052608140ec906720d20aec33042dd9b4e102c70842399bd637bc6d18409232d009638f80be802f005c30285bd081a190c2b580cb05fa1034321856b21aa080c7fb85f1004a1a7c27c82dd0cb63f82012c40d0c8615ac26a8bec802f009400b8d7c819f14348268d6506a215a43a24017804a1aa420686430ad61b2c7e28287232e0fbc23785911f3205ec00b80cf09ca102c3458fbd1d0e09641b7910b00f24732067c675047218bc8e086111f7a194432780cf22a60d445cb401782f6465c1f7846f1f9e0dc400b84e508163ef47438355206a01e48474017802e19d2365c02508a701446ff40258d521034321856b019600942298d868d73057c60245e980ae353a229c6a9004a04660288d38804b1034321856b21aa080c06584d50b2614342f880251f4e05ec34f8fdf0d7213547d390d504060a142c9850d22ba056c27d915709ea04648064025881a190c2b590d504060a1426a85f10bd2015c34f836f1cee043c7d983f1004a114a2f4c6430bd201448ab8e0a8bd310342b590d504060a1426a85930a1a17c42f4810f0d5e0b747f186b98a0613d2357c0571ced17a6206856b21aa080c85684d50a1a17c40ee862f0b9e0b742f446a9881a3f0420686430ad6032c7f980511c2d1a9627c86a389f63f5a00bd2cd002e1842350c5690a851a7e1b7817b0526442c03d90828c6713e427d902c85bb0dc402b82928197465c23780cb215a435414282dd04860804319826e8d1b13e46a846438c861a3434ec4fb09f2364c1ba8d8e8d37014c0268d3086770f8419d46958b2240f4204846107a603e402f92e505da2612346c64301361a3402c804d0d2a0dbc0568dff01a64ba234cc05f07a51a56026805300b2026c6ff8e0b0d2a36b234bc4ff22ed1a36206868c8d2b4a2c5e6469388824932348c4fb1ff51a360268e168d131d9c846924c8d0f13ec7524677a0aa0b6233ac4fb1fa102b60bd80ad20be008405380a920d102b63628709015a41aa339c4f91f85198e27c84fb202502b6056833e8cbb13e427d8d968c9713e4325465ba2ae4072326c4f909f63ffa325c05d1f99190e02d86428c8f04d4656464589f64032321c04d1c4118fe27d8d928c33162c40b41f18b0a07c22f7c05b009a3822206c4ed081a18647a9440d8c3217bc23889b1139a10342fb82fc8bdf18642f784ed1dd118e602e805100ae3692312c37322320b6230cc05100ba186416d8dfe8c3301442f78dc2814b0e34052927c84e709cc0d084e91731182e0268dd08c1301346e640fd85da03f2302c4f91f99180627d8d228bdf016c02684ed1c4117a627d90248bc713e46f945e18d961afc0be90332262047a2edc46b0889176627c8eaa8baf13e471645d389f240ba16cc6bf0d960b622e7c4fb1f61172e27c8fb88b8b04d421f45bd89f2363a2ddc4fb1fc916e627d84f91fd516de5e880048b6b18bc10045b389f23f822d7c059009a014c6d245ad88d614645bd45a189f63f2a2cfc4f91f8d166627d90148b030664931457b83061ab22bcc54b1dd115ae2a591891dd1134e2a584d31d91152e24f856b0a06156c765854b098d15ae2ad8ecb099e131a2adcecb098e0dd42a744a385c2128c23d401d8c5a0074222455389f63bfa2a6d229003a4992294c1930459051613d9047071e051491f4187843a061c2538b8304a20502255d2e320fe44ec0c9821504460fca24fc49f096a127c2ad8edd095614bc0898ee8896b0154725401d87de007224fc4ab0a5e127c5be82351db912ae2a984ab0a8214a2255c4ab0a9a12d42bc857b098e15aa2bfc21d041515ae773852f1d8a3b5416384d11ab63b3c92d821d0ad515e625a83c90a5e16242bc84f4896b154c2a684ab0a5e162427a832b096a15f66e0804b1c9112d61f484b48af73c0427d8ed28af30cac1b3454d8aa61534297858921360cac2ad456b80ae390a2b3c5910925127e205849e888f164c10e84468acb0bfc83f44b597d612d22afd22d0326264c97142ff8a22064c93d925305fd032628d826f0e6a0774064455da40a08022adc0571c9514be8c48ee90a5e154e2638eca8a5f14bc2a685530a950a462c684e109b611e414845538a5e3b2c2c690970a9f13e4776454d9dd23b2c1d784c68a97111431684d708060fec198854989c611e2254c4a913b1151e27c8ede8a8301740288dbc8a6f13e472645358b1e27bc0f445338096013c72344af895e04da297ced71de614bc76e804f1b8514be255852f0792098c7658ee7098e13e477a8eed089612e42608eef1db219040be813b18f204d450a8b6f14d914be76584c70a533ba425584ce89af0fa45dc862d061212f492344d380a236e2268c36d0735133e1f4862d088a0ef45d744cb89ee3b42255cecb0956131e27d8ef0895746cc25544c389f63c021d7c3af0c5913062c49044897316248e044b5a4ca037c91444b38b0e411224ec4090939))))) (q (q (q (ReplayFast.packedGroup 6 0x1c9a041c0830362101c31641b1871e35f41c78083028a06c47e78fd31faa15942bd41b1871e020c2c38145022e0ccc27f849d073a394c02981b10a5d0e762c384ff238218120d8c27b03610e3e04186eb081218b2041c3770106051439d850301fa41e47b18f6506e2060c2588b3681fb13ec07cc04f1c61020e1bb80830b1a124c196408381fa051408b833301f2020c19683768107102424992d3128e411c2798b6d073a4a144ce84cd20ba020c123822b05d60bbc31d9185221103e607c83778cea3caa07cc33301f20cb602a81298d96396a07ec0fd0ebe0ccc3b0840925a6411c1ce84db099a0e3a07ec75f06661d8407cc409065a411c4a3840904f604a407c837701fa02623b0c50b1cb51d7e285852380aa3caa285c4f909f6407a0a2c1450a46142c2ca909d0ebd0a6610782190532068415781dc8ebf148c2858145019608cc28384991dda014c755450b828a1a543b1875f028a148c736850d0ec2142a3b1c75f0a46051406587630a16350c73887d71ccd1d8e0a280d30a451d862ca846f232e0a1486a92830c351d7e29184ff13ce05123adc3f90636108c09c875386ca0c223a7c17f24791d2628b80d08c2f185c7384347881248a42ca903d068e46aa393c595050244ac1a7922e8a471c9c29181448a6714cc3a445238a46141c2c89097075e1d3611986a38d463cb2291c5070ace164402a804f22ee44fc84d850d1b4634c46d885231b5d1d262d78dbc8e8b3a340258e048e2f1c5c747472d887a03e2393c1450a4a1a5620491970d29159622084448a17012c0298dba875b1cb40bf83ef0e4e1ab2083c4f3020d0b0626c82c080470eb401143bd86c210821a3c409068d0cbe1f483bc84bb0d8419741bf837e097215ec50b0579128e288856487331444251435b86b60e62194c19106511c661e186208d4f0f845e3414f8a0e053a2a0c46d17110a6685482988a670134299448d80b615021d0c3610d4d0d7e1af83a086cf0f241b343c18a3a2dea192c50d1ac903ae1e680ea8647141411a432186b60c82090c3b50241001e121800683ff145c1e04145866607fc24687190a0e1d142048325064604a40a292e88e8b1bac374c6e91d0d1cee31f8d6e8e331234389cf7b009e379a36bc7191e1914962928712891b07fc199848d1eea1b5c2a58739809a379a399c4ff210d1b5e2ca82810e46486c06884ef075e187e10082ab0ff1034689580d105a646da174c59509260ebc174922e891b16542838beb03e60fe424686d70c3e3b640d8c1b102711b5e28390868c3f014c73b448d8a0e2f5c107820303e649041f7848d17d6165419983af0e6e4114399854b0e4a128436b845101b61d643a990510eda49342fd8d930c3e363a39bc5cf1e3d1cce2ca82810e46177405b9045079a110c15689d504011c7687b80b68c2f012c6f441ff83fe185c7868d791f261c742ca83ef080e3e443968f8d09fe470484c472d86e21ccc5cf80b08c2f0ccc2838beb0e5a152c30b872b80a6396a30bc3330e5a152c2838beb0b2a0c2c395853f0e4a185c1b591230e2213e433790e502be1b42392c0531d65185e283872b0e5a0ccc2a581f307f22fac2ca861723822f24392844104ca014c67291071d551cae246872d0666133c2838bd7040607cc1f7848d17d61caa396c72d0a0e2fac39ace5b0096374a399c0db249630ea398ce630096376a396c50717ae080c0f983f907de12345f58595075e04e40d8872b89421b5c39280db0ea613ec39f8c3b1b251c96759804b1c691b5e758804b1c651286756804b1c5d04e609c845b17910b0622d84a124c907fe19982c10dae1c940ff872980b2152a0ffc4090ada155c28383330253102413d8129071e13340ff47258dae1024786871d8c5a1c6627d8f8e8daf0b0436b871580aa396a36bc2c10e2a141c1d786d68e2b0b04292c0551cd9128625082e287cf116c1f341ff83fe116c5b442c19e561c5416084fb1afa3f547e9817f06e21ab488884410e8e111433785251a111c5e0258e06858316341608f7a8e2b1c541d786748e2b13fc2838f7c8e2739a40258de08e0b08cc7b3470386e20a4a2b0c04b1ba10f0627f8393030206642b0802f02aa0f0496e46f38bc21bc6977856a8ddb0dfc30b46d780aa1b2a367c0590ad5005e37686d70d9e005c20680590ad61b6415d46ed8dae1bae02a804f1b591ba60258dfe8dc3032c37146d78dc237fc02586d68dc31b5c37086e781961034371c0530ad51b8636b86cf0dbf012c71046d988de19448d246d78db21b5c27c84fb1f9a0dd47e846d98dae032c206856b009a1b6436dc4fb1c611b661ba85d68daf1b5c3678fc48daf1b3c74f86cf002e10342f086d58d3e388219dc33b07a51b4e2d983750b7511665de837c8677164481e845908122fa419d46cf80ba015c36746d19a1a34a43608d2a8d9f114c00b840d00b615ac2f086cd80a236b2365c4fb1d5d1aa602d856a8d3f01342b5468b89f239e2330c4fb1cf9196e02a804f1b45194683084a1176d193e712804b1d45190e62d804b18d5184602880571b610df6076837c88d311a407880b88bc30a1485680ed25220ab4869435789f638ea1aac4fb1a2108e61b685e10dfe414481a8357067d081627c8e2283b313e47004017802e07640278d3883b3005c20686430be208e410281d905bb013c70b4205802e) (q (ReplayFast.packedGroup 6 0xf1c360c5f704ba117421383df007a0bd431d83a08d4f0c2c19983470d36143c1b091cf0d470164765469b86160ccc1a386979ec213dc0278dd48d2b150c3408f168d1311b42224681809e372233ac43d0e35047e0be811e8ca73da427b8f6c8bcf13dc79145038a0607a22bbc30b068d159e1b981830ea90a261b982888a870c2c291c1d308eb0ccc1a34433809a3b3a204c3730a85101e28783c6880345647a943f99bae01447ab43f784b243321f2c3df03920bd406283a087c71654171c503237d09b688b846d06762fac932813d05ae0b045c5826d21ea0d2426282e286f316541f181f70bca16aa1aec35d06f10f1e1b085f70c5611dc27084e30ea226ea1e2c25d084e47d21d7c34f1e710d1e1a38f4922b20eba182c0511bb5084e1098304875f3cac7a98515057a45f21d3c4f71cb90d1e8ac834686ff096c11080ed240a2ea21a7c0511b990d1e7a4917d1ea63cac79d833b08da04f41f783c105ae09647af8d6f059e3c7a19dc46d24ca04f421683e505f72e2c17d432d809a373a18fc3e906b610a218ed1af06c20fa431690c706110c6628484f48603143c14a835d06950bee14a834885cf3b04169c04d1b8d0b2e02e827e856b3d647aa427184e244ba13fc04f01063882123ce25057238a2115d24d06e205fc85b8aec83e71a0400f413985fa3d4a044d0991e19021622586ac81070214204808302720e1c8378089063e13c418083d282730214204862d0272053e3488f48827304e40428333029e0d1c042814f03e6020a0a7c0850812053c3168376829f053c08b822b06661ca2115c083010a2e8c20480ed0e364454123822b05de0b4c019802b06fe012213dc17d04fd07ce0768bcc829f0ccc09c80850812053c17d834680bf46ac076805e83631c6c88a8247069e08aa0a7c085081218b436b8083010a102431683330a0e09ec080854b00b20dda09cc083010a10242c8833a810b2e8c0428139095e159c094808505ce04e40a781b10347014c2a5414f829e07ca09cc0850106165418c82cb09de13fc15a80cb0ace0c3413682790a460be40b781a305f60fe418e8139005e024418dc7610096142c24e42fb8b2a020c9148be907c204e215ac2fb06320214173854b056a005c39542fb8632021417d80cb06590bee18c82cb05f60ad6042856705690bee36b808307d2122c31682fb08ea100418d806b077e0c22165c0850b2a020c13d83af0dda0c3409c8bc905ee0b2a18cc0850106165428381f304f61bb4200813917921a9c005830906320e9a1c1c04b1c390c160fb81e4829f020c2838193029e4b8c2af89890b8207148f242b58b2a0b2c1864093831606fc0494085860a0ba40428305002e0ad2042c305010602141c18f7a875713e465f430580aa0c142b381288723142c1c7cf5d09ee3d821c1c5070a510cb62b386d6860b101c042427fa076270a042c27f010a0dda13fc32d010b0e3c1c1830504fe021415ac56706ed09fe1c88383060a09fc1d58f7b1f9e3f4c1e28e471d060ad474743c582fa459c35d86c71dba475c7ea43ab87060c147bd801705d30ba472943919f320c161c18305010a159c19643058e5209fe041838706420f141fb845f074d0216041822f0b22465c23791a507f210044af86a7221a11141f283050bce0e4404286ed09de0eac04b80bd04fe15dc02183c6870b190491b43838706141c1d783768707141c1d7832c8477012c71641798b2a10ca041c083078a05e411d82e706c218b43b0805506ed020e0418f49070a0e0a2e7c667172d0e0e1c18ba30106005c3488567875e0fa4316832f07f2100418d81df0ea6108a1c1c08307060b9c2b38f4885cf0c841e282e702790e0e2b385cf078a05e411d83831e0a015472745cf8ace020c7a445678ace0e161e2817906c218b4285423b878a0c8411d84f1207a10441e943838aae15b41c183848acf020c7c280830a0e0ebc348449396d64b8432942bd88da2dea11dc40909264b4c4a3904709e60e0c15e846d0e5a08ea2b2c055009637ea297d2bf170609548d44523846244b2165c503059608c4179828e861b1654186450383ca05cc272c20105da0a3a06cc0d908a2487215ac451056913362678376893b376427b8dd489331a6c69f44399b460134722439d8a2203420a2c04b1c61034e0258e38815b1a8c27b8fd0810705140418017015a034c0a28083002e02b41ce86e71ad10e760a28083002e02b402a80d38d2a3502056c39d028a020c00b849d015a1a5472f40ad893a126404180cb251605142ad80170b220f241858371015a034c728843920ba11041018688893b020c3738499828a020c00b84990a0613942b3855b093a0164729449d89ca014c2ad4499828a020c00b8499099a127434a8e62899b1a54729449d828a020c1ce8499002e16442f883c90616081c24e80590ab611bc81e84390e06397a24ec083080f0a1c2034499802e148a203c0590ab50e7634b808285d3012c6e540839746020c19982e91ade13ec1ce8d9285d3020c19982e9073b165426783e9075e18b41f3875a871f13fc1d742e985d201d603a8f6285d3020c0a2838f05d20e747af8f1f075a3d921cec4fb0b9e40ac1d6902485d3165408b84ff0d8212643b08bed04122ecc5e9825903d2090c174438f822e0ccc0d883470a961cac02986ca8363165406884ef0932) (ReplayFast.packedGroup 6 0x45e2264c04b1cad12a60c985952256049c12281bf0281126e07684a8829b126c0a68f2e894b03cc146429385fe0a4a18fc3cb071d0bfe28e831e8527147418e829305fd126e252849a8953064c8a0922d101e0ee409584ef0c4112960f9801d1ba6013c1bb41d787fa075a24dc3f909231a5479343f983e6000c185851d07f20c342f543f985d20f642f543cb863a1d8a1e2c511063a0f1217fc30b05fd0c362368757239e4b3c1cf84c90a810bfe1f48587088a18b41af908908be105c172c43107b50a4e1f484450c5a0d7c1ad845f07fa077a108c2f90422106a0f2c1d30aed00e628e8038813f147493881e50326027c92491b713720dec96e4255894a40d211ac51d0326494c92490ed046a48cc10a828d034203b40e3922c846b14740c99253249243b410b875f024e0a340e2825483e707cc1fc41e5a4e244e40c9821d09e249248f3822903c907ce8a281f3000612bc16941f383e63d4a104c3f504121294899421b85fe0f2a0f9c0571cb607cc17282d30006163c110912b0d5107ce11a82e50e1e1ddc18682930e3e086c7a78f711e2635cc677844b030600d40f9924c84371c7c1f884a9062e086c37d8f1519e21a0c86d429380060c2c0f086a884370fc4268875a83c30a0407681e10bfe0ac405b8211043613cc24d9261092108d617280030526141411a8f351ca63c9c4c8825f089635a40bb89c7247a0fbc06b81f485271c3c149877685ff41ec0c982ff05c2479c12592f2852701441498dce879708740c9913b23ce13bc979824b07951dde79a8f3309a23c9a3b0c76125d900e6938821d01a246dc96390d709e200e23bac58901a11dae0638cf28ec746bc315825d084e0e7a3b0c51d05d60bd40d492528e3f0db41b98d6c856303b43b982b10e3d1d7e89e838b05ad1d6e2b38f088e1f1c3c72c4715897a11cc270840e8e1f398c73284d11cad12a63878d6c889b113482743e382f601641f191c8853b0d8c33b8701095102a605480a705390f8e8cc854a85d31c5417442cd8b2a09ec10e875d237e05cc1f181f7051e0bbc166814124d10996320845104c91d461fa87548e77074c1a34731a4ca497c09e472b96760964948847b0e4f0ab405b46518ca20f52075c21d223646fc1f780ea87b311b40768b890ca20f62351cbeb043a445c9458081a23647c404083fd01311a6e1b980b08bd720243518ec28837033494e432d939a11c45c4430d990217ac64442d781da463488a42d3a28a1a6a11ccbdb083600ca115ce5f0096375a001c0031ebd075e0ef8bbd0612069e1df8167229105360278dd68007000c78f40eb84b20b3a071c40b015d021e15483768007100400180eb0a9620242ca814d04720b4c2a5854d003a1cac2ca875d043a4b9c8df8173010e096410083ef048a40d48f386fb02ee038a0a6c32d0a95047e3168f4c81d7100439381d7034e08ac086811f088203ac09e411f8e760db419f8709206e204c5cf811e81d7153418583ef01d6053412c82d684571c9c20081a7003a075c115830d04b205341f7813d0882204c3988f12829b40d437d86c7029a05f439dd1751c9d1cc6827881307ea393a115c40103ae032c2498727034e15342ca836d00060c2c1158f711e2605f439881ab034a35cc5718bb32226199c570422b819615341b6830b0e621d4419f8441027a0fbc81a86fb0d061b1c39f822b0e751d46384873d0e762eb41d68f148e77359c6ae8d748e630f842ff83cd0201069e20081d701961c9c00e81a72192248c282821f0402093c29a41a7834e1cc43938401034e075c39d854d07c2032c18583f5209e110409e92df082e042c0258d33075a377239dc4010e4e069c00e8128834f10040eb85950e4e087413d875d237e05cc13c801d04020be412281a723cd075e0eb8f2a8e5b14142c6822708162ed2393c1d70aed1c6e06b83ef22351c3e2688d748ac3158472c426584ca1c3a237c05100ae367a149c3231bb6134402d8ddd218615aa13dc21d01da44548f8919e83fb0dcc0bf875483af3c7c38a914500061ca400191450e361c9c036830b003a11bc0d581a503a607f404d836d009e34cc6e3817f159a075c13d829288df1c9c185804f0bfe371c220846f0f1a204a393c7270e520db40278c511a6633340bf8035003e1a0c82f86fb0d8a40d44e183ef232e3772393c72901da0db4185804f0bfe1104237904f1bba0fbc130870f03ea19046ed471b80061a52381cf51057e3d3a376ce570096373a34ac04f1b9d17fe5db84e312b60df22f5cc7f09a2321a001c0030a8617fc1b086950d3617ac1e8469b9b96014479446958bfe000c8a283d108230d842f543d1863a0d848d785f704ba109c2088309218e269491183d08bff0b941c791450d121a8a2b4c0ed013201bc2b4838b081d15a6076810102164c2c04042e58a863caa0a3c3f101b5000e7af854300063c1434d8147063a017478541478112000e1858333068e1034001804f1bb9000e376869b063a143c185840d078e0c2c19983470d2a015413086ed0d360d840be840d0a8646bc2fb862b06d611042ff81470ad2109c1ef803d22420fb41cf82ef05ea0e841f783090516196494880031cc60b942ea414786c2143c4cd85390c3a056c2fe91bb028d1bb61858333068e1a8c34d868906160ccc8a383468d4f13dc796469b8d4e1a6c287830b081a))) (q (q (ReplayFast.packedGroup 6 0x504311427189f2015c75541fb80ae3ac20fac4f92045024e0c985f3227a03b44ad802b07720e5c25f8270801b07d4710800d03f6024c0fa869f04f6012c74f41fb801a07d413f8fc483eb00340fa80930d5207ec0fa42d789f639020fac05100ba37fa049c3a3012500360fa8fdf001a07d416b85ef0ad50b5e16b81f504f6014402b8da685af07d402887d083eb00340fa82d70da909961b6826485af00340fa86a88417016c24f41f583ea082c19192d50c7208ae166822a841707d410581cd05ae09ec28086df09f21a1c25c8ea085af07d40e681fb80ae09ec36641f583ea07ec15342cd80aa012c6fe42a78dbe3a7a115ce85009e36aa0fac1f5045507ee0fd832303ea18e20fdc00d045608b4145805703f60db4308428b80a2015c6db422d80ae3a5a0fdc39b03f508ae076800d01ab01bc06a8bb6841707cc92d822b1ba20b4c10e820a845707cc169925b043a11ba0e6d0e90a02067c4c4822d03964542006c00d0052073411384070b6507360e6800d080e04e2114c15f21c9073600684070399085627c9020839b00a400681e50117016c2a7400d8116003413d81a99d22015c7ef408b801a09ec045850f064600a42fb862b06c246bc36081cd088211741b5858917a2088c19387d90b4e18740d483130df61db4805900f0bf640420d4d1af06d617dc22080571d5a06a40fdc0511b6906a618786fb0eda17ec759408b827200a40f2802589f20144716400d805200340128fe28053140404540258352143c012850512c21b02012c1a90a1e18ac1b091af0d8207345e88223087600a45ec8215004a2efa0d4c00d03ca060e27c901c81170e340cf818324f900a69478674804b07ec1768243049600a4012400d8352003429f81cd09c2136c1148361235e1b045e884ad061208543ec84f10b562f640fd82ed0486092c04580298052049a114c6390271088e1f58308842b08b4459819b005200920e6c1cd07160a541d28a38839b042c1d2834a8353143c09c800d0c71012627d84f91d6d003603881cd01da003423381f505ae085411181a9004a0dec1a082f5009200ac9118b3f02722cfc32541cd81da0034277834510f606a60fa837d09ce15a20c1c02f083a04aa006c0bf171202e41a682a709de0034145402585160092080c47709ba0e2c8d140d58e2a11cc26d81008117035423f80b680df1364270840f00dd01c620080830a7e01c404584a90196182476240d9849605041148201039a0c92045c53f00e2100404184a91e8a08ac6b5808b1e0e060c762841308a203642bd8e550e823d0a0c1c401010614fc038822b1ad6022c7838183059a12a42ca81a922563cdc10183710ece420c35f80d720a21a4c2ee408b8802020c29f80711b9a10cc1668401010614fc038822b1ad63d146e684a90b2a0c3414083ff22563cdc0d5921b17d6086410f837125e2395432a8f430c82235c0458c7c859b1004041853f00e208ac6b58f191e8a3734254804b1caa1d047a183ad0a463cda115c2cd0802020c29f80711b9a08ac219441381061cea115c401010614fc0388dcd09520c7c11542cd8802020c29f80711b9a10cc29f80710802020c78c8f45059a3c1c0be853f00e210040418dcd095216540258e550ca203b437a84410e563d0a166c53f00e210040418dcd0952020c29f8071059a08aa0d4c281258e06a423e43ff89de13c406843af85022e3c27889c8870f0a0410e8b77170606460c88b788417012c72c408582fe02120e1c507043a14bc5bb40938646141c377906f070e13cc910820b085e08742e0841301264acc25e81c306910e8e19185070dde41bc1c384f32442082c217821d0216104a16ac50d0b26435414290ad041e45fc0dec2af0b6906a60de81a924660b5486b422783ca0eba04fc193013e13cc8db41038a0e040c0e6918482430e8c1b0814b0ada155c943812083eb1414076822703ea21ec1ff44a983ca0b4c24ec0831e4a013c6e6443789ee3cf2186c0830a3a0c32219c04d1d8909c613880be8457012c72a41e580e207cc11581e5086e35c4154807103e605342ca80031bae0784219443780e2375c21b804b1cbd10de038800303e6053418f8432845701c40a681f3000610dc07b822a886f01c40a68003043608aa1d3c4630e390c7e2ca82810e4603b43b980b708b64982108c2ed042107be21b85d0813f064c068912b0e464794277821904524b8a038c14d000612bc04f81f3029a1654001831f066601c400e81e10a960b9c029804d1a6637746cf818308a204343568dda83c30a04391921b0c3d01c6185809f063e0ccc0d5836d03e6053400180f70646124c2a6801d03de07846ee8d9f1bb619041fa88d700e209520f0c3330b2a012c0268e6103c215aa18fc09f074e0c7c6e743a7813e0e9c264831f83e6000c1858293063d0e9e04f81f300060c2c1d38dcf05260f2c24e43a7829a07cc086809f0b2a000c0a180f7074e3d447848d6d1e9e159c1f7862d0ed60134068856a874f150c0a640f78b2a08748df912b01ee020204fcdd3029a07940f98003003a165404f804b009a398472181e181a214441d3409f813e01340f041e583ca05320f0c14d03e60434001830b03c20cec1e284a91d9907860f0856a89530cec14984ca813f000c0f9814d013e086c254820f07321bb42bb801d009612722bbce5d003a) (ReplayFast.packedGroup 6 0x37f2149c4ed05250c3e18e8096861b14048f642e58a0214548a142d5809e01646e142af86de448a155c4fb0b7a364c1ba8d86829b0164027805d029a3702146c28d044b3ef41468224830b145c0ca909112aa149c0c28158851b0b2c0418fc50596114a143c05d1b0d048628783610296266c2cd8420819f14342838120814714341b8817f019e056c8b180a30d8a0d4439e86a117c109fe88285ba84fb01c46eb4225809e382a0e6c51b0b22111431683e906ea12b44ea86310c0e0ea40ab414d850e156a07ac055009e369a057c00d011602bc313814d039a03d4282858d212e012c0ec41cd801a022c39680af0c4e053407a85050b1a13e484b8e88815f0034045872d01ea14142c680af2382181417440af801a022c07a80af029a1cb40e68fcf003a012c22741cd9d1613ec00e8e8c815f02bc07a80291e4e003404585050b1a470433940af815e0034045872d0b5d02be07a800d01161cb405785651d0502be006808b044a14140e680f5029a02bc2368546815f163441e80af07aa44341e7837b069103d6006808b0a0a03d44e886cf00aa022c07a8627029a027400691a5001a1cb41f4804881eb03d4006808b0e5a09f402a804f00d207ba13ec0f50116003413e872d009e01546d8801d09f636ca13ec00d01161414027805501ea08943968da9039a07be27c8dae839b1634287844908ae117c180865909ce0fec0f7842881eb022c0f292d505d1024e2d981088117003404181cd1f7a00340458237001a073407a8092830713ec0c18375204907360498333001a022c394800d0283020c8cb91a50db210b420b84c50215022e045800d01063ef40498333011600340a081cd099905060458093001a03d61bb801d1f9d022e04580f509361baa07ac00d01260ccc0a085290abe12ac89d80f50b8213cc928427580aa013c6db42539bee012c73f408b8126022c199825284e713ec815408b8126022c199800d04ea09f404185bb04e63a440258e0a84fb024c045800d09f6013c718801d1c5d09d604580930666003411dc51f0a16161c0eac1d509e908d61b69110829f13ec27c90308117024c19980590ad6003404181cd0115024e00680930476053c11a83750d2108d6049823b1e91053e049823b1f82024c11d800d046a0e540a74235801a024c11d8275001a020c348823484eb09cc02a8e9684e7111431684bd07d20ff4267832f01da077c5de875284d703b405b423b801a13b4006802907a1024e049823b09f6425211dc029001a020c27d83f9086d024e049823b1e9a13e47ff423b801a00a4041823b0d4a003427c80551d6e0f6402c8ef884770fe47a04235829a3cda049c23b012608d47fb423b812608d400680831e6e079411bc50122ed08d6276800c812708d404980291fed08d604980291e9107562c383e907a60fa419782e50845024e0498ff7001a07542c383e906be0f6c21185e525b50756006858709ea025e1f48587088a18b41a189d506124aec157842f05e617b45e04093801a020c045c14d02110036006808b0a0e024c2869059001a022c04b81d5012641c413f85a0812f0034049850d0116141c82c808b001a024c838805d06ed024e006808b0126025c302850703bb111c0dfc4f904763aaa04bc2cb0115024e04589cb001a01c4382408b801a022c2f98097037e0774049864483bb022c04b85f3046d03662dd8f3a8127064c28d90ed04fa09cc049907d095613c4929862f21e616a406c8126812f022c006819320fa46e4246408b812e022c13582350019022e04581bf001a09ac04b81dd0c8909ae135809721f60032135c08b046d08d62808593238107ce7d7844d1f41022e04b800d03e614042c991c1011507ce04b81f3001a022c11a832300b60b542b541dd8a1a0c8c854859305be001431782f517ca16a40ee80d910bd08d600685b705b6016c263422b89f6174a045c09703e6022c138800d21861aa2045c09703e6003416d808a83e73cec0f28501001a025c4f381e4812f07cc04b822b1e52003428091030b4108ae04b819f001a08d404b822b04a7073436742358b1614048e08234812f025c282800d0b16425c129409783e63f140f981bf04a61914006809716fd094e0f9823785fa06fa0f9c05d04a607cc1bb8501046e00320f9c22b00ba094c0f9826b09f60144702426b801a143425680970d51094e02e800d04a644143a642358a2608d2129c05d0c0a07ce0f98f24821301c479f40978c5e00142c2850d060e025c8268be108d207240b7810905d609d447742358c9243aa115c22b05a6003402c83770b6e181201ec3a1007a266a115c2d3001a08ac2a785b7098d08ae169800d08e20cb42fb80ed0c0a11c42fb822789f20154755421b80e23d5a105c2612239081627d8ce683ab09fc79441bf83e63ce20a8c4bf0215024e1298249024d0036006809f0be6024c0a881559c0601447e4409382a2003404f809300e20cd43024151801a027c1658092813f064c04f821b02a213bc27890ed02aa494c13b89b9038e068410781d5024d054610d809f032644ec9718995043206fc1f981a109e609ac0f382ab02a1024e00685f3044e024c146820b0ad60504251804d0409082e049800d02820a341054093812608ac31c8093801a08d40494141832613bc0a090ec851b064c28e847d0283494c14682ed05de)) (q (ReplayFast.packedGroup 6 0x49c1d6804b1c25049e041804b1bd502f62ca828122561c8c1609261074e02f2090c00101460ccc0d14105820a0002054c0a90b2a0dc40bf874f239a110412c926508f6185430d85a50a1a09ba082c0830da5028e051800101063f6400080831d22039e35180fc8103087404040a381fa000404186e70146039c0898fdc81cf01b407e8001020a014c073410581fa445c236926502064324491821f0a6a093c2d18200820711b4932808325be2e2c1a440e78106044c77240a381fa000405180c381063f62051c5b100da020c05180b188da1cc496f83490dba1502051c08300a6012c6df40458096388a01cc51d00720112042c5892111011610e804509e22e3c3ae80c3010a092c09340858232087493880c307e6049a022c119043a04bc09684a704a249c408140358a3a1dd2012c5890c8900060128187004a021405180011b0e03f419180451f4e402c0588cb31a4a00d413440b181ce03f41b986450b12404474f83f70161039e0bf80e7009638a2073c3730ea2012c715404585560bf47d3900b01fa011474f809582fe0dcc86c8259239a1c6c167404581fa164c04e80530ad643541428121257900060128d87004a028c042814f020a000480580fd0a1e039c1858fa70c5646bc16a839f0b12109c1ad899b0cce079c3ae900f04b21a6c7544001829e402c03680fd0a1e039c02283610616058c0bf862b235e0b541cf84e7084e0ed404a899b167e14e431b816f038a0004321416386e60c2c03684151f5632447d48d010c820fd401a885108ca210a0a7c2fd007a0486317864481470094042830b01fa041428883230146053c6c48d811b160db40908d8d02c604648db8d4d02ee1d420b1c3dd1b1a36046c4836d1b160c2c0d580fd0ad6098c6b091d516b60fbc1fa8163223635320a7c30b014603f42888323029e05941ff8119236e13040bb868709f6406c80a901906261d420b2c30b01461b520a7c28309aa43645d3856a814703f45c880a2824303f414184d521b215ac0298d4c82330ffc1408190818708740614105804a0bf2061c329049a129a012c105004a046404280250186140407e814f097201d499385930a0212e40908690829f030c07e814f220a140410a8ff702430b1c090414f81fa43ec115864d058e053a08cc0fd0a02070a061c0fd061643ec0c6850b0b120c32012c10502ca02140ba81fb023200940f8852107e20c2c07e805b00a2015c2b580c31b5a253486186fb0d061cfc0ca8ff9058e409a0f8c3f1061603f406181f31f420e6c2b586af21863ed20cac17f134e007c01085450cd612ec16490e101d105d6042830b01fa05d40ca84ef09e2014402b85d706c200f46d6821d0eba199c184835b24020cc20cac175061603f40ca80570bb2142c2c4857e832b03f428784f50b120b520bac0fd05b6016c8c4416581fa0c8c042830b01fa05940ca8517095e05d48db86a882cb05940f881f503f7014471941f5810a07d41968d8283eb03f402d80570ad60a041ff81f5032308740968191025d07d675982c71d2d07c607e84d50d510596042830b01fa2e440518024810b02146bf808502ca141c07e81c38c7e12e42de4165810a05946c381c30bd1059607e85070b7a130431f408582ca021428080fd035f16ec25c85b2831b140407e84b905a905d607e81950a2e056413b85270eca46dc28083c702ea493c0d788fd0be905960428165030f140407e82fd097219120b2c08500ae140407e84fb030e2ddc0c68165043a106c0eec0511c61061e09484b90bb104860fa84b904e5041619180fc810b0214067cfdf00a2382a051c51d01fa49c416a83c7020a0a04168408581fa0c8c06780a3024202140e182a6810b070c0fd81c30c22015c74b8eb3010a39da090c0fd02420bf428384c10c890486090850701fa061c26080570251061e13881218a0e03f45bb8387030d033e05180ce82070ca45bc40cf8206141c09080cf05fa141c0a181c30206048413841c3838603f2067c1030a0e04845f6850701fa42242c481030a0e048428540a3814609fc8ab80fc8147033c07e81dd03e20a342d98fd901463f8a146c1dd0b7507c62dd8f9f050613540f885b283bb03f42c98507212e0772067c0fd21f6033c146862f00790a360678b2f0a0e16ca067c50b019e16ea01ec99b084e00f207ec3b901fa0e8c6b4828d059a021c79342cd81fa0e8c1dc828d03ca0b9479886a707720a3407e81e5046e0b321dcc0fd05a50d4e1a989ac874703f41d0c04f1ba50b3614680fd03ca0b9418582d4850f333c68341d98c720b3474240fd81fa35f414680fd050e0764154838a83b30a1c07e81d907421a247e043a181fa0e2e2298fc486833264192c05118a90b76282858d20890a1e07e837684d3057c13440fd89f20b7419280fd051a0a1c1a08395068700746c84341809e34ea196cd951b0e13446c84287850e0c9607e828d064a0aa416ec0fd064a076434482dc864b013c02e8e2086270dcc1b7900285ab0c943b141d985aa0a340ec856b065a123476d858706260cd42a34313861a3b820ecc2d51afa0cb416a828d0626076402682a91bf5076616a832d0626013418e81d886270b5418940a782fe0dcc1678317014e423a19ac53f061610441e5432d85aa0dda134c37302fe09a48b143258a0246bc12e85730aaa2622189c05b009a) (ReplayFast.packedGroup 6 0xaa42f3406d80da01ec03c82a90e6d01ee041834680f3007c043406d9e120aa436b403f810611d200fc36f0b2a0a72000c01f0002020c00d80fd022600fc07e8501000201b44f38595061a1654993850117d63d2c03c80c680db00fc07e8001046e0ccc2808beb00f201b201fc0fd000200fc2ca9327061a14045f580a300db1654993838e807339640418e54803f00047a9800122b1006e0f281088003049c07e8001003e14045f58595264e00e418680a30036197201cc03901fa000400f850117d61654993801b014e03f40008595061a007a01cc001046e007e01c80fd0002006c054806d00f6007c0588d83028602ec0408d5309f600746aa40818b2a2fac10e875d010213bc8df8173016a4994222910d0cce080429d80bd85f2428a05dc001007201b403d8143047502c600f807b00da02a401c801b000204842a58d571aa6352c1328d588153006c000806d003e360c27d8343009634f203dc00100361a72036c01b01fa000405485bc8073006c01c806d1af6006c07e80010b2a03dc058406d80da006c6bd801b01fa000407b868c807301b400d800101fa09b401c80e71a8900e601c849880db006c03d806d009634d2036c0fd0002165499380a900da006c058c39d095e01e431f40a98b5a04b2053c0790cb9007e000801b003d01ee00d85bc803f020c6bf401b81fa000408980fd0002165400d801f061a14045f593270146012407e80010036007c2808beb0b2a0c34993807b0147020c1f384450c5a118c04dc417012b139c1dd916080f713ec27c80d280f3020c054401f803603f40008595264e007c11b84cf0a1500fe08980fc803f006c07e81050001006e05180fd0002006c03c809b012a007c5f580bd222e0fbc05384fb204a0aa47fc401f812a000407e80790036028c00f821f007e46fc1f7825900f5007e04d810301620dcc0bf80a707de48a409e844109f613e405d833f247a07b438484b7059203a482f873d0d56007c61b840881770fa474e40a782fe0dcc98386fb0d061b1c39f89cf0329025607e80010146006c03c8095014e046405d40bd843a46fc09e80b5223502ee39b82a91f41029e07e80010146006c03c8095014e39ec74d80bb07de02f205dc0fd027a118c91484950b2a0a0489581630e45029e00d80a3000203f403c8095014e0fbc27d813d08c618b473e8595050244ac391921b21ee1c9c10040a789f613e40538e73003a39f2053c59507fe411405e8e98812b0af488b851d0a1e2fac345407b859e3ab203cc0fd0002044c07e80012516006c051807900f615ac04a80a7024202c674d84fb05523ae2053c0eb010613ec05380a9888a037c31640a79d7e0a2475e4095814601ec2b5807901fa000400d81832152199404a84fb0152029c2448e9c80f701e407e80010036028c03d80b101ce13e40968eb481634a2c07580b1025a14da058c0a707de04b4316804880f71654854846b0a324954332861b07de0964167818280f303f4000928b0036028c03c856b00f602c40908ebb1d3611444e383ef09f618b475c40b18002028c00d807901620484739801d0cc102c607e80010146006c94580790ad601ec07b80b107de18b409440b1a60e1bec026870b1b6e0abc6d4407b80f6020421c407b8a3604dc141913f053204940a9816b019101e600084ed0036028c000812d000203f427d84f900f2039c73c407980720a4c75b401b81fa000408980b100f2028c07e800101760fbc1fa813d0882006c0258e3c80370fbc31683f5003601ec3a740bb80f202c400080fd0176026c05180e51ff20aa4025835681cb074c1b9817f260e269c16786fb0d061b1c39f8021003e458c4e7854501ca05740af812f04ce07f42fc904f1a3104be1d881bb0dca1d2c2b740bb8dc602c603680fd0002020c0588079014603f400080bb07de0fd4029862d098502ee2d680bb00a604b427c8ef681770dcc0bf93070df61a0c36391bd139e02ec0fe83351df900fe10f91bf027a00fc91a412781fa044c000407981fa0c8c05180fd000201e4093812f029e3e9415487b6829f01b42ca828122561c8c160814f07de04f42318163a1ee498405b414f817a0e0a097c6e3024f01e400080fd024e0af428e850f0b95049e000807909da000427c8053017704b477d40798146000404180fd07ea02ec19981ab024e1b8c05e808300da0fd44e384410e621b742498253009637d41fa825500f2053a05ec595225602f44e341278dc203f205dc12f09f2049c05180fd000216540b180bb073a012c6f640bb87ea02ec7fe90011f4644cc89586fd040619e20b1c4f9024e1b8a0a7c3730c82278a097c4f9024e03f43708000824f028c03680fd0002020c27680b107ea04b4093812f05361bec37e84fb0eda1d0c06d8203237e09648928441078211147db412f9dee013471b412d81060f2a093c0531df903260e680c88147000407e80a30a02020c0d741058b2a0c3205ec441027a49042ee40a3800203f4051811301063f9a051c00101063f8c08280a301fa000404180bd1fd20eb47cf412181fa4a2c04040bd800203f409081190179048605183330002152c1b8810501fa16c42498121010606ac07b8e950c8211445ad80df09f618b47494121824203f400081130106012c708412180da0414051800101fa048405e81270106012c70741278106)))) (q (q (ReplayFast.packedGroup 6 0x9403a900f054e04f4076806f176e1104805817d06b244c459d4075802e34946938c47026a13e468f8361235e49f41b58d2102fa12c44ae407380e601d40c38017008a015c6d6407580a201ce00b82a7008a388402fc04d1dd1011607680d48073003c004847500720114379846e808b0d3c237830525de01442698ddd1b9e03b41cd806f06d62edc08584728073182c269856101da178406a400f8012017c23a80391896050c2068073008a050c20680731896045c02b80510c223324007803680e7163c12d8221021e0dfc0fc92f9051e43f4901829e808b16c43218045026a026c0258ce3006e060201cc40d028601d401c80728193015c0f7403984b6043c01c815280eb17dc12e81b907c9017e004805f019201d2022c4f9008a3a82064c0170192163c0a180f704b60884087837f03f24be414790fd2406026207bc1a901ee04fc02b822d002e1844145805102fa0db422586b9199104fe15c827081ef163c17e813f0c8604d404d804b19c600dc751409b9c4a00dc66a40758036189c162858f028601d412d8221021e07e41bf80f7051e481c87e407588de158202fc0090286017c03a80170136096c08781538546139204dc367032101d600d858f09fa47041c8405f822e00e402f80750136014402b800f09f605fa04dc64f0c8604d401b860080eb163c27e91c100e7198c02b86ca80bf006c2c784fd238200e423782b48073096c08780ed05461572004c05f00e6002401c840d00e900e601c854b100e005c26740398b0e021c374400980e6017c0048017007201d6187807a8073050c00b80390a7e18b422284bd08820fbc1f48587022e133c4ea80870136187487f8637082e14840f183bb06f2195c91781a10446096490a835102ba0dac03a86d10faa3f6203ac31706721bec363876d223a17f468d4039822e18b422284bd07d2161c267850902a60cbc4ea84f50a56109418483bb011e452420b40098b0e11d400d80090792133c03a808700723732004c3e9088a18b42c3848b01960dd44ea86310c06181c8df847b0b8207dc04a82f700120e042a885df0ac5026e3168445097a161c1f38087013501d600d858708ea18b422284bd08820fbc1f48117068e133c4ea808721fe105c0f183bb086248bc32b8223036e48541a880cd02c60ce2039c37700e601d423a415187c20c2203ac40d028616540d782e3040613ec26381ab197101ce0a8854b00e6005c8bd407382a2152c2ca814305c6080c0398075035704d408e84fb0d7601343638cdd04523902039c073190505460a88595010e05120bfccdd006e38ea0a2c6cb09f605120a8c5950e6a021e32880ed02a2116c34c83cd03ad017e02f808707d2483418e840d035618b2043c58d035e05fc043801b06be034c90683d707c20c0435241af86be11b41ea83e105f505fe043840d0676050c2c682e30406043400d817f06b2006c0da8ccb009633820bfc01b2336154a02fc05f015b005c313801a80bf06bc02f83e9241a006c08b80ad02fe00dc09a8065009631b20bfc17f009633920bfccd3003a3342056c3e9241a128202fc1af003602b402f817f09f61d120bfc01b02fe13ec0dd8037026a31c40258c60837708140258cdc82ff006c2d884fb02fe012c71d41b580a608120d7c4fd0b1a470402f80ad0c5a0fa40d5c4450356181479541ab8882038c12c81bf068e33b48838f5c81c716348df847b0b8e07e495d85a6815b06ac056405fa41a102c07183d700bd06ae086831a834f063c2ba804303a1068e02e8e2880f3117c03c419580a23f2a0c8c1b50af9060e0c18c5a831b0a040ab41018a2a04f4106927d032e125c5d28100830f016c6e14183809a31da077c0ef0055060675381b91d4505fe75c81b91d7905d694880ed253d05960268dea82c70dac0aec18f038200c20a9c51f063104de0938136829f37e40258e80827b0e3493e820d01d60df2092c48d024904de0278c5a825f03b40c0839308b1049e02e8324824b0494027804d1db504966fe80591b8104861be83bf2291047e0bd90aa823304d46504109826a329a083cc970b8a3412082c03d24ba0bd431d4103a072082a07ec0571d1103de277810681d7139c0d340e981061cc2073c50d17c103960068f8681c309d438b40df81064b7a069c53300b212d2064c5830425031e0068f0a815f02bc000408b81160002006c00d000102ee28b8587058a075201fcd6f22b200fa058c5890e6502a6275814b077a0f7c01e82f5226d029e8fa825c807f00fc7a940a386de112c33b40818b1e034201cc04b007101ee18e808080db1634041813f021100fe01f80831e7500fe036840d03ca01b428a803f010201ea043c5150b1a1be2040c58707d2111427a835b06be0f6c070862c80f700fc1c740798712420201fc03f03a60794036851506c2473c2f5403f807e01b61d0806d00f60aa403c859506ed01e60f283770e9201d68bd854a80db000403680750b1a079427e91c100f23d2c02a8e5709ee102c08f40798b1a079427e91c105521a5a03acf4900f201d40408bed06de0f8c7b1408184663c3a03cc0750102028c03c82a90ca60afc7b7408180ea3c0c7848f0f1e2a0dbc130835319d101d60408695010e0dd4340836f07c601d2043c08701471c0c78d408785521a0403a82bf1ec902060278dc680db000403640799e42) (q (ReplayFast.packedGroup 6 0x38ba00ac0151c6a0054035804b1d6501ae035801507d24834085808b065601ec267406b81363e4c00ac09b0bb60dd41f491a5010601ac08f80c1064e2ee42b5800108823e141548014818301ac08f85db06ea0fa48d280830c5a11141f784410ad600047c2801506de416c188406b89da0fa48d28587088a0f4c245856b08c20304178808f00d600bc90680e10e7100567c18cf71bc6005478340c189da0fa4184848b06ea030422281b3005e4694230806b241a03840bb8351088215ac06880f1095e0352078cf8502860cf4388866f029201346ef40e18116062c16f40d18106006c0cf82e68137161c1f48083022e026c8d28375081a043c00b80ad003604ec22283d3091611844ea86310c0e0ea4068830901820da40d9802d034e01ac07985c1083617aa068c481177a17ac2e090a68137020c04d80e101a23f540278e3481a3161c1f4808303a600249149265097a2754068841704224b6c0db81f925760c74267839d1f6903461f492290b0e0eec2188309036e07e495d8bf5027e03447da40e187d2020c906872501c2074c00480f081c30fa490680e081e33ed414981330ad502fe23180f1017d02a6287831d01520c74287836106be2eec315825d03be0414080414b863a1b5a0a1c9b502c21cba09fc31d09ad04be097803f023e020c31f8d7f027b020c3168445052612f409883fb026611e497b84d6826718b41f48587073a0a0407141318c5a0fa42c389d5099e43fc8958281125104be0e980011af200446bd412d8ef234dc0258d46815302a41b091af04ba0edc037411f800235e4087c017007d00a601480008217042c006872d0115042e13d8000820f017c4f3410186c2054207ec0fd05c205b4274847c81fb492414b923a81ef0b840ac818903cd03b60008217013e022a06bc0711e2103562b5814d14590326057809f0001028e02f910280b3005c0f2803f066606648dc805909a502860e9801080bf017c02880a100be13fc051805d001237c205cc0091b91028e02f805d00b60e2c27887491b85028602f850100a2379a02fc5011f0e0aec27784f11c423f140088fa701a2017a04dcf3b002e3fa204cc19925b202641c6820d032e19fa04cd27d071a08340cc85810c1a158c0178531230d01be1a69279069501a6347834c80831bfc31683ef206900ee20883c480730c84054862b07da052a01bc01109fa163c8e08bec804301a48e98bec803b091c7114011803a00dc01080110012020c0288287024e171469b4037804200440048083091a07641438127025e04d401b8154804300240418fc4803b0024008801d0072008401d8135006e0144717403b80a2335a01cc05118b9008627f84fb00a2175c25c8e30803b0024008801d0106191c01c8037004100e6041900a8043020c68e401d89f613fc041813909724032008d1590012020c7a94009801e0074004803f0022340c2e28c94803b00440078009007e005c27c80210072143c00e807b050e17141a040399c0201440268fc71dbe1a243524021801200fc008800f003a0e2c1548106803b003c1bb4011801235f4007c00f00120074008803f0042335c2e28c5c8043014468e85c51959004601f80170022008409688e709f202842dc8e0d026a1a240268c748043145415e8e0b009a3b8a008c35f0b2a05ec01f80170286045c1b182d917661d1c33e84f909f600840d2812d02e2498401c815f087e00449928911026604c410191bf02e64aec53e803b05421e04020865f2295010615b82c3051e4b5c3448632807316546968d2f09121892010c4fb0a2a01ec15e84c7003f0134718401d803e00fc020831d0c7d003e004800f019e35fc01f84f9003a342c21a843e803b16545d685bb088a110492686d10b8a3282007c009001e00fc01c801d002e01bc02d80511b8a387c010858905ad01be00b9010807300fc00f80390b1e1624322805109f638fc1638e1a807300e403780a31c2d01be66a85c518b500e6028804d1dd23fcc010c2d90d0a0d8c3888701176605ec4ed836f17260d440108677064e035c2208309231602e200fcd3900a2361a007c03f002e003c00e801f1a361714655401d807e005c6ca400f807e003c00f8d150b8a329a007c06f007e13ec01c800f0132364400e8721006d0266660801d1989003e01f8cc71b0a047c6cc815f02921b14007873d046900e601f8595002e06e46c98cc30c5a0fa4267815f13aa24dc87f8039223a096449491be80df00fc020801f09f2345c2e28ca8808316f401f400f9b36003c3a0804b1aa9003e70d801f1a790026004800f00de02640208017071a04048d7859f09f203f204cc0990083026c0aa8051050e010462a409b9f92326409a80371a0d02660ec8099002e011409240998c0a0ae41bb406f8012003c16940398d8a1b0c81b86b1023a470c08a400f8012003c037803880e713e465e406f802e01cc0378099013606a4028810118ae0104707409b80a2334204cc0170132014404d8e2f02fa00dc09a84f918c6319462f83f124121d5204dc017071a04048d780c8813301446218cdf026a0fc427c8cd906c246bc93e836b19b605f43074075813205d2037c06f18b604d427c809b1702388a037c07500de03b400b82a702020352076c037026a060a06ac04d1dd501be03a8017009601bc7548cb5027a04d401b901680df) (ReplayFast.packedGroup 6 0x33d46458d790286004a030c027004200640418060808f009c00c8083015e3ef2013c021004e196c0138041005a18b401080150be2161c20283fd088a46040ef816708f20d94090803f009e178a013c04106a200b431680150be2161c1308047080a0ff4222918103be059c220847906ca048401f804f004e19c406e4047802a09840208351005a0064174804f00aa11146d48cc9088227c2020c01907d2020c02080af01164834021c0f5029d01063168445097a0fa4184842f0106010420b802d0042006400a85f1065e431c267808f2292010c023802300c300447ca82a91af5011e041802d009e385c70582a91a71010e1f48445008200542f8802d099e18b418490c7097a10bc0418417065e023c8a480431f0901061f480210032483437580378a4a00447cc402d803200542f883e9063a1a2403d8097241a034a011c0111f2d008601b802d0046006404580210a4900de0168023002a17c42c383e90106061428b807b1f0a18b401b8445097a0104184842f082e021c021cd7905523e02020c62d0046111425e80150be202ec197802d030a00641b281df07fa1492016c62d005a020c00c8224805b00b4011858707d2275422284bd0882187419780150be2145c03d80bb00820d9424281df0b02498c0ab83fd007e05dc12c80430bfa1da481b81090235010e00c82a90259010601680230b0e0fa44ea8037088a12f400a85f10a2e01ec05d8637065e0fbc041801906121094193842f06621c6418a84170ae24524380803f20ca010417686570ac605dc08d8135126e0aa465340418cd2115201bc0150be2145c03d8023099d00b608b8037004300b42c383e907a610142228023002a17c4041850913aa42242218021257605a4159826b0ff100b60118083005900de08b8037004600542f885870106142484484ce806f008c2c383e901060f9c344844507a612f420b84e7085e0c241b4802d8a1212ca011c019002a161c1f48083241a30f4011841f07ce118c1e9844107de0fec00d81df005a12cc28882dd06ca170c2928309022216ac19380b30c3a07ac0ad8037062a046408a86b30d6a40dc3b6811b02ee43740ac40378dee1ac408a813519360154636402d87d2020c61e801b241a089c041801b00321812011c0150be20bfc14884d70c5a100c18180150be20fa404184450a9226ea010c0150be2123c2224019802a17c400c802105fe04cc03f40218032008c0fb81f907d248a400a85f10b0e2754197863d063a0e64098401980420fa401181f9245200542f885870106006419189d5065e18f418e807f021600b40258e90805b0fa4914801906460cbc00a85f1004607e42c389d50c7a0c7403f9265097a020c1ca810b082e139c1cb80010832078c066818b006602d48df820300420fbc01680371d5a01043ac80db1d6100de0258020805b012c74b401983a600dc18e802d006e0c7403f8065004607dc0fc83e924520aa4097801907fa01d200cc065006e011c2c382a9025e008c1f4926503f2106418e807f03c603341f38021245212f40bc806107f6077c1b2804306121094193801880c3008c0fc83e924ca48a425e80150be2161c04189d50a12105c27a83bb17ea0c22023c587055204bc01183e924ca07e420c831d00fe078c06683e7088248a425e80150be215cc0dc818f13aa195c04385630c3a48bc1b5842504b20d440358336805b3e140088fa08033161c0f19265245212f41f78083082e0ae400c802f005a05dc05a91bf040602347c2854d0c2d00669329229097a04bc07f81a5003201f201bc3e9004607e491481d3002a17c42c392bb0b4e27542e184f5008e147c01b80888033018c03088f50f8200644bb404787d248a42c3802303f200542f892bb13aa483493280e3242a169c2e184f50b62171c2df8431240e008425e86890a2a0d1421483a500ce0c2411c83c3008d01960e9808300ca0ccc18e85b3068d0196032807f87d2499491484bd002a17c404184cf09ae11e414892f680cb020c0e9806500420fa403f920d03a6020c7cf8011009639aa03fc3e924ca008c0fc84190b0e078c9148095237e48bc03f80b6812b0fa4914858713aa187401181f724ca110425e80150106096405580b5012a0eec18483510bfa1dc4828833c812b459420b4047825e01f4031804680d71c343b785fc80cb3e140088f9c80470fa491485870b5647f421882490b8e17b2010c1d3002a17c4041802104064a740fb802300ca01ac01f801b1b8e02e41cc80ba80d7074c00a85f11bce00446f8813d0732175a032c0831c15008e1f49265245212f400a85f101060c8c215832f00f611e4085806b1c1500860418e0b07d2499491484bd07de00542f885870042483410883fd13aa0cbc90781df036e07e431e831d06ca133c184810b064e01948778de68043074c041802106660c742eb8346804301ac09d806507d2499491484bd002a020c01184170042385c2a68e2e8043499491485f1187a0ae40b880e302d20a9405589f9004e0082011c13b02f20fa49329229097a00542f885870b2e020c27083bb07f610c404a8479061227540db83790a5a14ac87f84f503c6142406682310a7e06b45138887146228bc120802280d70fa49329229097a0fbc00a85f10b0e020c191841713aa0cbc1dd8431061206dc1a881f90c7a0e5418e8e170cda))) (q (q (ReplayFast.packedGroup 6 0x3464740078002013c0d14003801a0006020800b0026001c2ca800f264e000410e80070b2a002401691fd02e6140c5eb802b017a00ca000c0070b2a003c9938001005a0514001400f800e003c05086d68027001c00780a10b2a002400f814a80030004041802d000e02847cf4001808e004c1998029000215ac009800708f6002412c8083022616540059327003600641aa911d0d9213ec3b78fed1fe20e147f74019805a020c0b24001800e020c00081f901b10006023800b0052001c0898009005a006401b90a500024a6c0b7802f03160bbc0e491e700722e5c018819d01bd00de11f8501006700240038019243e0be4100402f800204ac94b804a8053001c2ca8009005a00a4000802f05f20bcc122820f083605bc8748bd723fa006490f402f800e1654009833300564bac0fc808301b100ae0038595000209ec014811301060684025802f08f600dc019802b01be071c231880f000243a409584ef01220e5a01bc6dd242a03a2017c007000200dc13d81130012076c05f803b21d204ac2778043005e071c0e7800b244d010e0038009010648941cb80550766173c914403b8012001c00080370226076c05f926d0b2a09ec014802d0106048c8528b71039600bc01d91b1072d00ee0038009010601541d992290cce14f201bc27b022646fc42f81cb101e00bc90a80de805309e402140138026030a00fd3270151004e00480290151003e005802d0e6d001e007802d0016001c01d80530dad003e003800b010602bc01d89e0800f001c0578037000f001c01d8f7a800f00b4041803b000d00260028009002617aa004c00503a60f242768579005a020c00f801300b23c64007800880b3013402c4013803e005c009401f8b22002c1e484ed000a15e40419327003613ec00f405980d6371a02ac4dd11d5014e0088f768097062c0cd81a08077013c01d8dd280731b7407d402d805a014c030402d879200b41998039007b01342bc4039809616541ff90450072043401e404b8016019402980f88073012c01c800b0091014e27d8038807b1654895803d04860a0400a81170016080403182eb063e48ba025c053009601a2029c02d06660f2402a85950e92014c2bc4055809601546ff403d8b2a1c8a01cc00b00da0154094802d002a00f4036805903ca145c01f819924a64b6401c807107021f84310802a80e3443c252803280db00e4032403d893a00e6041801b0b2a00b41e483330e9245ec2bc402d805a00e401e803f014a079201ec03b007a01960058376807b00e401e807900820d741dd8100807b008401c403b89f6013c030403980161a44248808303a60d1c0058690805b020c0168f3709f6002c7ed402d8042029401f84fb0106002c7f24021881a00b40108039003500860378077006a00ec01084fb0329008601680710a3a00f403e84e723ea00b4038803d00fa136c27385c917be00540368021006a045c28e899b0bee46bc1b086210a72088c0b584810fb210f4284813b00ca4114117859d04ae13a407781a080fb172414a830108ce420201ec035024a00ee01d802c806b00b403880fd05e6103401d85f7006a031401e4021805a01c4036851d081a46bc315837b047a029c8d7837b06c2147458b8bd10c520c244dd8539085e10ec0b58bbf00421752038c02d081a00e40384077809e01ba038c40d00ee01c4037800b009e0e2a038c02d00e2002c01a407180e2103403bc763005901c6016806d881a00e2016c07700e201b403d802c80db005408b806c80f70134037407780ee024a038c06f00e2013c302407180e23d7a03bc391001601d417e81e480eb0144037c27d0bae01d413e84fb00d238c401a8dff00ba01ba03ace1700d2388413e85d704fa13ec02e8dff066638c428887750d5101be710806980161b6c13e4043843207a200ac0150002064c04f808b04be003404180c90085005603480150d521c4c04483ff09821b5a034c01301c9005600a806f00ea3e2a00ac06f002a01a40378f8680eb01a4072814b00df1474076406980d20f24006406d895e00e4275851d031a46dc1d7876080d301747bd806d09f63e3c1e4808500be022401ac0350b1212bc28e803906c217dc03484e3092a18d403792c101ed01b61e4803f0132035a035c30b0171019e0e9813680cb022c0d8406380020782030c00b1c61011e0418f808083002c1c8403780da022a016c54f00e23b3a013c05f210d008e02f8508804315645c240198cce03149324009818e020c783400780123c5a002c0070032008c01382cb000a008402e8f7e804f001c00c80231ef500160028023802e001c01082d2800b001401080070032143418586d7014614248604005800e0064002810f1ef6001c00c8021000a043c02e8f86800b186400380190c4e001400d80171f01001631381e5002e162c84b80070032008c0028307209a039c0e492cb00ee45242924023800e006431381e5002e1b5a010c0070032020c0058021028202b436b4021821e004a00cc09d0115001e00380cb0019001e06590ad21aa090c28682850b26425c08381bd000e1734309401580164282009c6d70017009c01680210032011c00580231ef1002e020802d0c5a00542f8858707d2002c26b84df07a9002e023802700820d44316802100321114220833d0e0e19ec01b83fd00160d94075803f00c2) (ReplayFast.packedGroup 4 0x15c02440158002005400584af00420a04040818d236e4b640ad817703ca01bc99884fb026a1adc35d86bd0d621cfc3a1811503d6435c101802300a2166480c82352035008e000900720063fd40a390048043002c010869f0db50086000800b0de1007e2c48013001a00540f28135003e01bc005869e803f162400a82810e4644ac90d81eb03f2080c274811d23ca1adc0ad86b10229004e0008026800b006400581d3000a004c243856b0002016c0c140138002004c321401b89d6008200cc01900023e9a00cc0511be1003e6f3805100020392006c001019d0026000802100be0212002c00d191e003c0048c9b1942001465b925b043a004e02b8c6c800b32ec653805b000a09ec63c400589a2016c02b8c6718e600141198c6e801f00040068003191900360008011001a3244000800d00123264000800f095e32040098caf00be145c27d8b671961004e0008c5b196a327c659836d009a08242bc804518d5003e0008ca4801b0024006805118b10036004800d001e004c093801b003212bc14092d903ca0eac26880728037144400d401980b6006200dc05700a2016c00c82810562313a00cc001022e008c24f401380a2315a007c01100a2314a006c05118c5002e000800a801300240008c9b1926026401a400b81320082004c0110002)) (q (ReplayFast.packedGroup 3 0x5c005400f80060284002400d8006004400240038006003a005c00108010026000806706810016004800b000200147e2400b8012013c0008e2080130174000838b000b006400480750032001400481ff016200fc27d81dc80130064002801b001a15e400581ff01620022005c00b0002009410d400d8032001403d80b10032001403d81ff001300fc0008644800b006400285890012004c0378075007a1624005c39d000204e2002c005007e13ec71884fb000201448064005801a0064002801f0002005428b81e50a2213bc0058021093e016c33140218002005428b81e50a2213cc140872324360804156866304d6) (ReplayFast.packedGroup 2 0x22004c007800100060034002800b00ba013c7158009000e04d41038cd502060472009c00b001a000c0028001002a04d400985b109f213ec00b8261009e120c821801c802f00440008013202100560008cad0027017400640118006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25088 : (runProg 6 (evenMask 217) (s25088,get4 s25088 0) p25088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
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
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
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
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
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
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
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
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h50 h52 h66 h98 h116
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s25088 := ⟨⟨⟨⟨⟨⟨Z158,Z4805,Z7811,Z158⟩,⟨(R (R Z1359 u74 74) u82 82),Z5319,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2226,(R (R (R Z6377 u52 52) u82 82) u116 116),Z2226,Z2226⟩,⟨Z3133,(R Z7243 u74 74),Z3133,Z3133⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4937,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1509,Z5431,Z1509,Z1509⟩,⟨(R u48 Z2349 48),(R (R Z6799 u68 68) u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3384,Z7344,Z3384,Z3384⟩⟩,⟨⟨Z777,Z5075,Z777,Z777⟩,⟨(R u98 Z1749 98),Z5620,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2614 113),(R Z6975 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3651,Z7486,Z3651,Z3651⟩⟩,⟨⟨Z1165,Z5171,Z1165,Z1165⟩,⟨Z2013,(R Z6030 u70 70),Z2013,Z2013⟩,⟨(R Z2892 u116 116),Z7145,(R Z2892 u116 116),(R Z2892 u116 116)⟩,⟨Z3879,(R (R Z7599 u52 52) u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4832,(R (R Z7835 u52 52) u116 116),(R (R Z326 u3 3) u5 5)⟩,⟨Z1402,Z5345,Z1402,Z1402⟩,⟨(R u48 Z2249 48),Z6506,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3165,(R (R (R Z7272 u52 52) u74 74) u116 116),Z3165,Z3165⟩⟩,⟨⟨Z622,Z4961,Z622,Z622⟩,⟨(R u32 Z1535 32),Z5457,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2387 112),(R (R (R Z6850 u52 52) u68 68) u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3454,Z7378,Z3454,Z3454⟩⟩,⟨⟨Z967,Z5097,Z967,Z967⟩,⟨(R (R Z1814 u67 67) u97 97),Z5679,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2734,(R Z7018 u70 70),Z2734,Z2734⟩,⟨Z3715,(R Z7507 u82 82),Z3715,Z3715⟩⟩,⟨⟨Z1195,Z5201,Z1195,Z1195⟩,⟨Z2029,(R Z6114 u82 82),Z2029,Z2029⟩,⟨Z2985,(R Z7175 u74 74),Z2985,Z2985⟩,⟨Z4742,(R (R Z7661 u52 52) u116 116),Z4742,Z4742⟩⟩⟩,⟨⟨⟨Z379,Z4876,Z379,Z379⟩,⟨(R u32 Z1432 32),Z5375,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2295,(R (R Z6670 u52 52) u116 116),Z2295,Z2295⟩,⟨Z3222,(R Z7291 u74 74),Z3222,Z3222⟩⟩,⟨⟨Z676,Z5000,Z676,Z676⟩,⟨(R u32 Z1578 32),Z5493,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2430 112),(R Z6893 u70 70),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3506,(R Z7398 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u116 116),Z5121,(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R (R Z1041 u68 68) u82 82) u116 116)⟩,⟨Z1899,Z5768,Z1899,Z1899⟩,⟨Z2807,(R Z7054 u82 82),Z2807,Z2807⟩,⟨Z3822,(R Z7536 u82 82),Z3822,Z3822⟩⟩,⟨⟨(R u96 Z1235 96),Z5251,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2073 112),(R Z6188 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3032,(R Z7195 u74 74),Z3032,Z3032⟩,⟨Z4761,(R (R Z7706 u52 52) u116 116),Z4761,Z4761⟩⟩⟩,⟨⟨⟨(R u9 Z460 9),Z4911,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨Z1484,Z5397,Z1484,Z1484⟩,⟨Z2333,(R (R Z6761 u68 68) u74 74),Z2333,Z2333⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7317 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z739,Z5045,Z739,Z739⟩,⟨(R u32 Z1628 32),Z5564,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2477 112),(R Z6917 u70 70),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3589,Z7440,Z3589,Z3589⟩⟩,⟨⟨Z1102,Z5147,Z1102,Z1102⟩,⟨(R u98 Z1956 98),Z5846,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2836,Z7075,Z2836,Z2836⟩,⟨Z3862,(R (R (R Z7554 u52 52) u82 82) u116 116),Z3862,Z3862⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5287,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u98 Z2164 98),Z6290,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z3078 u52 52),(R Z7216 u74 74),(R Z3078 u52 52),(R Z3078 u52 52)⟩,⟨Z4785,(R (R Z7782 u52 52) u116 116),Z4785,Z4785⟩⟩⟩⟩,⟨⟨⟨⟨Z261,Z4810,(R (R Z7818 u52 52) u116 116),Z261⟩,⟨Z1380,Z5326,Z1380,Z1380⟩,⟨Z2230,Z6402,Z2230,Z2230⟩,⟨Z3145,(R Z7258 u74 74),Z3145,Z3145⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4942,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1513,Z5435,Z1513,Z1513⟩,⟨(R u48 Z2359 48),(R (R Z6805 u68 68) u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3395,Z7348,Z3395,Z3395⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5081,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5627,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R Z2626 u116 116),(R Z6989 u70 70),(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3663,(R Z7493 u82 82),Z3663,Z3663⟩⟩,⟨⟨Z1177,Z5178,Z1177,Z1177⟩,⟨Z2017,(R Z6050 u70 70),Z2017,Z2017⟩,⟨(R u113 Z2928 113),Z7154,(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3883,Z7614,Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z346,Z4842,(R (R Z7840 u52 52) u116 116),Z346⟩,⟨Z1407,Z5354,Z1407,Z1407⟩,⟨(R u48 Z2260 48),Z6574,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3181,(R Z7276 u74 74),Z3181,Z3181⟩⟩,⟨⟨(R u9 Z631 9),Z4973,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1549 96),Z5472,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2401,(R Z6858 u68 68),Z2401,Z2401⟩,⟨Z3462,Z7382,Z3462,Z3462⟩⟩,⟨⟨(R Z984 u81 81),Z5104,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1840 u34 34),Z5713,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2762,(R (R (R Z7022 u52 52) u70 70) u116 116),Z2762,Z2762⟩,⟨Z3735,(R Z7515 u82 82),Z3735,Z3735⟩⟩,⟨⟨Z1199,Z5213,Z1199,Z1199⟩,⟨(R u48 Z2041 48),Z6134,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2994 u114 114),(R Z7180 u74 74),(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z4749,Z7671,Z4749,Z4749⟩⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z4885,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨(R u96 Z1446 96),Z5381,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2311,(R (R (R (R Z6725 u52 52) u68 68) u70 70) u116 116),Z2311,Z2311⟩,⟨Z3248,Z7300,Z3248,Z3248⟩⟩,⟨⟨Z680,Z5013,Z680,Z680⟩,⟨(R u32 Z1582 32),Z5502,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2434 112),(R (R Z6901 u70 70) u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3522,(R Z7404 u82 82),Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5129,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5796,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2816,Z7059,Z2816,Z2816⟩,⟨Z3826,(R (R (R Z7540 u52 52) u82 82) u116 116),Z3826,Z3826⟩⟩,⟨⟨(R u96 Z1242 96),Z5259,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2083,(R Z6206 u74 74),Z2083,Z2083⟩,⟨Z3037,(R (R Z7203 u74 74) u82 82),Z3037,Z3037⟩,⟨Z4765,Z7714,Z4765,Z4765⟩⟩⟩,⟨⟨⟨Z475,Z4917,Z475,Z475⟩,⟨Z1490,Z5404,Z1490,Z1490⟩,⟨Z2337,(R (R Z6765 u68 68) u82 82),Z2337,Z2337⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7321,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z747,Z5059,Z747,Z747⟩,⟨(R u32 Z1642 32),Z5587,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2483 112),(R (R Z6946 u70 70) u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3614,(R (R Z7468 u52 52) u116 116),Z3614,Z3614⟩⟩,⟨⟨Z1121,Z5153,Z1121,Z1121⟩,⟨(R Z1974 u70 70),Z5907,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2840,(R Z7084 u82 82),Z2840,Z2840⟩,⟨Z3867,(R Z7559 u82 82),Z3867,Z3867⟩⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5298,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u98 Z2170 98),Z6314,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z3100 u116 116),(R Z7223 u74 74),(R Z3100 u116 116),(R Z3100 u116 116)⟩,⟨Z4791,(R (R Z7786 u52 52) u116 116),Z4791,Z4791⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4816,(R (R Z7822 u52 52) u116 116),(R (R Z268 u2 2) u5 5)⟩,⟨Z1389,Z5332,Z1389,Z1389⟩,⟨Z2237,Z6422,Z2237,Z2237⟩,⟨Z3152,(R Z7263 u74 74),Z3152,Z3152⟩⟩,⟨⟨Z590,Z4946,Z590,Z590⟩,⟨(R u32 Z1520 32),Z5442,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2363 48),(R Z6822 u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3432,(R (R Z7364 u52 52) u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5088,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5638,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2714 113),(R Z7006 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3670,(R Z7497 u82 82),Z3670,Z3670⟩⟩,⟨⟨Z1185,Z5183,Z1185,Z1185⟩,⟨Z2021,(R Z6070 u70 70),Z2021,Z2021⟩,⟨(R u113 Z2936 113),(R (R Z7159 u52 52) u116 116),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z4733,(R (R Z7621 u52 52) u116 116),Z4733,Z4733⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4854,Z7847,(R Z350 u69 69)⟩,⟨Z1411,Z5360,Z1411,Z1411⟩,⟨(R u112 Z2274 112),Z6603,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3191,(R (R (R Z7280 u52 52) u74 74) u116 116),Z3191,Z3191⟩⟩,⟨⟨Z648,Z4982,Z648,Z648⟩,⟨(R u96 Z1559 96),Z5476,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2405 48),(R Z6866 u68 68),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3488,(R (R Z7386 u52 52) u116 116),Z3488,Z3488⟩⟩,⟨⟨Z990,Z5113,Z990,Z990⟩,⟨(R (R Z1869 u68 68) u116 116),Z5724,(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨Z2776,(R Z7037 u74 74),Z2776,Z2776⟩,⟨Z3759,(R Z7519 u82 82),Z3759,Z3759⟩⟩,⟨⟨(R u32 Z1206 32),Z5230,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2050 48),Z6166,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2999,(R Z7184 u74 74),Z2999,Z2999⟩,⟨Z4753,(R (R Z7675 u52 52) u116 116),Z4753,Z4753⟩⟩⟩,⟨⟨⟨(R u9 (R u1 Z415 1) 9),Z4893,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1456 96),Z5385,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2315,(R (R (R Z6750 u68 68) u74 74) u82 82),Z2315,Z2315⟩,⟨Z3252,(R Z7308 u82 82),Z3252,Z3252⟩⟩,⟨⟨Z697,Z5019,Z697,Z697⟩,⟨(R u96 Z1602 96),Z5520,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2462 48),(R (R Z6908 u70 70) u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3531,(R Z7408 u82 82),Z3531,Z3531⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5139,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1924,Z5806,Z1924,Z1924⟩,⟨Z2821,Z7063,Z2821,Z2821⟩,⟨Z3832,(R Z7545 u82 82),Z3832,Z3832⟩⟩,⟨⟨Z1250,Z5263,Z1250,Z1250⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6214 u74 74),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3046,(R (R Z7208 u74 74) u82 82),Z3046,Z3046⟩,⟨Z4769,(R (R Z7720 u52 52) u116 116),Z4769,Z4769⟩⟩⟩,⟨⟨⟨(R u9 Z515 9),Z4924,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨Z1500,Z5418,Z1500,Z1500⟩,⟨Z2341,(R Z6776 u68 68),Z2341,Z2341⟩,⟨Z3331,Z7328,Z3331,Z3331⟩⟩,⟨⟨Z765,Z5064,Z765,Z765⟩,⟨(R u96 Z1646 96),Z5599,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2512 113),(R (R Z6958 u70 70) u82 82),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3618,(R (R Z7476 u52 52) u116 116),Z3618,Z3618⟩⟩,⟨⟨(R (R Z1144 u70 70) u82 82),Z5159,(R (R Z1144 u70 70) u82 82),(R (R Z1144 u70 70) u82 82)⟩,⟨Z1993,(R Z5966 u68 68),Z1993,Z1993⟩,⟨Z2869,(R Z7091 u82 82),Z2869,Z2869⟩,⟨Z3871,(R Z7566 u82 82),Z3871,Z3871⟩⟩,⟨⟨Z1329,Z5305,Z1329,Z1329⟩,⟨Z2203,(R (R Z6326 u52 52) u116 116),Z2203,Z2203⟩,⟨Z3105,(R (R (R Z7232 u52 52) u74 74) u116 116),Z3105,Z3105⟩,⟨Z4797,Z7795,Z4797,Z4797⟩⟩⟩⟩,⟨⟨⟨⟨Z309,Z4828,Z7830,Z309⟩,⟨Z1397,Z5340,Z1397,Z1397⟩,⟨Z2241,Z6458,Z2241,Z2241⟩,⟨Z3156,(R Z7267 u74 74),Z3156,Z3156⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z4956,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u32 Z1530 32),Z5448,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2377 112),(R Z6832 u68 68),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3437,Z7372,Z3437,Z3437⟩⟩,⟨⟨Z941,Z5093,Z941,Z941⟩,⟨Z1796,Z5662,Z1796,Z1796⟩,⟨(R u113 Z2724 113),(R Z7014 u70 70),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3707,(R Z7503 u82 82),Z3707,Z3707⟩⟩,⟨⟨Z1190,Z5192,Z1190,Z1190⟩,⟨Z2025,(R Z6082 u70 70),Z2025,Z2025⟩,⟨Z2973,Z7167,Z2973,Z2973⟩,⟨Z4737,(R (R Z7637 u52 52) u116 116),Z4737,Z4737⟩⟩⟩,⟨⟨⟨Z366,Z4870,Z366,Z366⟩,⟨(R u32 Z1419 32),Z5368,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2281 112),Z6634,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3206,(R Z7284 u74 74),Z3206,Z3206⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4992,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1573 32),Z5483,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2409 48),(R (R (R Z6871 u52 52) u68 68) u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3500,Z7392,Z3500,Z3500⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5117,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5743,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R Z2783 u114 114),(R (R (R Z7047 u52 52) u74 74) u116 116),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3763,(R Z7532 u82 82),Z3763,Z3763⟩⟩,⟨⟨(R u32 Z1218 32),Z5242,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2065 112),(R (R Z6180 u74 74) u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3028,(R (R Z7188 u74 74) u82 82),Z3028,Z3028⟩,⟨Z4757,Z7680,Z4757,Z4757⟩⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),Z4906,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1466,Z5392,Z1466,Z1466⟩,⟨Z2327,(R (R Z6756 u68 68) u74 74),Z2327,Z2327⟩,⟨Z3261,(R Z7313 u82 82),Z3261,Z3261⟩⟩,⟨⟨Z735,Z5036,Z735,Z735⟩,⟨(R u96 Z1606 96),Z5547,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2472 112),(R (R Z6912 u70 70) u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3566,(R (R Z7428 u52 52) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5143,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R Z1950 u34 34),Z5822,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2829,Z7067,Z2829,Z2829⟩,⟨Z3856,(R Z7549 u82 82),Z3856,Z3856⟩⟩,⟨⟨(R u9 Z1266 9),Z5267,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨Z2140,Z6266,Z2140,Z2140⟩,⟨Z3050,(R (R Z7212 u74 74) u82 82),Z3050,Z3050⟩,⟨Z4776,(R (R Z7770 u52 52) u116 116),Z4776,Z4776⟩⟩⟩,⟨⟨⟨(R u9 Z524 9),Z4930,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨Z1504,Z5423,Z1504,Z1504⟩,⟨Z2345,(R (R (R Z6787 u52 52) u68 68) u116 116),Z2345,Z2345⟩,⟨Z3339,Z7338,Z3339,Z3339⟩⟩,⟨⟨Z772,Z5068,Z772,Z772⟩,⟨(R u96 Z1652 96),Z5610,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z6963 u70 70),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3644,Z7480,Z3644,Z3644⟩⟩,⟨⟨Z1159,Z5166,Z1159,Z1159⟩,⟨Z2006,(R Z5982 u68 68),Z2006,Z2006⟩,⟨(R Z2887 u116 116),(R (R Z7101 u52 52) u116 116),(R Z2887 u116 116),(R Z2887 u116 116)⟩,⟨Z3875,Z7580,Z3875,Z3875⟩⟩,⟨⟨Z1340,Z5315,Z1340,Z1340⟩,⟨Z2217,(R Z6354 u82 82),Z2217,Z2217⟩,⟨Z3121,(R Z7239 u74 74),Z3121,Z3121⟩,⟨Z4801,(R (R Z7804 u52 52) u116 116),Z4801,Z4801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z4806,Z7812,Z159⟩,⟨Z1360,Z5320,Z1360,Z1360⟩,⟨Z2227,(R (R (R Z6378 u52 52) u82 82) u116 116),Z2227,Z2227⟩,⟨Z3134,(R Z7244 u74 74),Z3134,Z3134⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4938,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1510,Z5432,Z1510,Z1510⟩,⟨(R u48 Z2350 48),(R (R (R (R Z6800 u52 52) u68 68) u82 82) u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3385,Z7345,Z3385,Z3385⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5078,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u98 (R u66 Z1751 66) 98),Z5624,(R u98 (R u66 Z1751 66) 98),(R u98 (R u66 Z1751 66) 98)⟩,⟨(R u113 Z2615 113),(R Z6983 u70 70),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3656,(R Z7489 u82 82),Z3656,Z3656⟩⟩,⟨⟨Z1167,Z5172,Z1167,Z1167⟩,⟨Z2014,(R (R Z6034 u70 70) u74 74),Z2014,Z2014⟩,⟨(R u113 Z2921 113),(R (R Z7146 u52 52) u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3880,Z7600,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z334,Z4833,(R (R Z7836 u52 52) u116 116),Z334⟩,⟨Z1403,Z5346,Z1403,Z1403⟩,⟨(R u48 Z2253 48),(R (R Z6510 u52 52) u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3167,(R Z7273 u74 74),Z3167,Z3167⟩⟩,⟨⟨(R u9 Z624 9),Z4967,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1546 96),Z5458,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2388 112),(R Z6851 u68 68),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3455,Z7379,Z3455,Z3455⟩⟩,⟨⟨Z971,Z5100,Z971,Z971⟩,⟨(R (R Z1815 u67 67) u97 97),Z5686,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u50 Z2746 50),(R Z7019 u70 70),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3716,(R Z7509 u82 82),Z3716,Z3716⟩⟩,⟨⟨Z1196,Z5202,Z1196,Z1196⟩,⟨(R u48 Z2032 48),Z6118,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2988,(R Z7176 u74 74),Z2988,Z2988⟩,⟨Z4743,Z7662,Z4743,Z4743⟩⟩⟩,⟨⟨⟨Z389,Z4877,Z389,Z389⟩,⟨(R u96 Z1440 96),Z5376,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2305,(R (R (R Z6714 u68 68) u70 70) u74 74),Z2305,Z2305⟩,⟨Z3234,(R Z7293 u82 82),Z3234,Z3234⟩⟩,⟨⟨Z677,Z5001,Z677,Z677⟩,⟨(R u32 Z1579 32),Z5494,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2431 112),(R (R (R Z6895 u52 52) u70 70) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3517,(R Z7400 u82 82),Z3517,Z3517⟩⟩,⟨⟨Z1042,Z5122,Z1042,Z1042⟩,⟨Z1905,Z5770,Z1905,Z1905⟩,⟨(R (R Z2810 u51 51) u53 53),Z7055,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3823,(R Z7537 u82 82),Z3823,Z3823⟩⟩,⟨⟨(R u96 Z1236 96),Z5253,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2074 112),(R Z6190 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3033,(R (R (R Z7196 u52 52) u74 74) u116 116),Z3033,Z3033⟩,⟨Z4762,Z7707,Z4762,Z4762⟩⟩⟩,⟨⟨⟨(R u9 Z463 9),Z4912,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨Z1485,Z5398,Z1485,Z1485⟩,⟨Z2334,(R (R Z6762 u68 68) u74 74),Z2334,Z2334⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7318 u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z740,Z5046,Z740,Z740⟩,⟨(R u32 Z1629 32),Z5565,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2478 112),(R Z6925 u70 70),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3591,(R (R Z7455 u52 52) u116 116),Z3591,Z3591⟩⟩,⟨⟨Z1105,Z5149,Z1105,Z1105⟩,⟨Z1958,Z5848,Z1958,Z1958⟩,⟨Z2837,(R (R Z7076 u52 52) u116 116),Z2837,Z2837⟩,⟨Z3863,(R (R (R Z7555 u52 52) u82 82) u116 116),Z3863,Z3863⟩⟩,⟨⟨(R Z1302 u81 81),Z5291,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2165,Z6298,Z2165,Z2165⟩,⟨Z3081,(R Z7218 u74 74),Z3081,Z3081⟩,⟨Z4786,(R (R Z7783 u52 52) u116 116),Z4786,Z4786⟩⟩⟩⟩,⟨⟨⟨⟨Z262,Z4812,(R (R Z7819 u52 52) u116 116),Z262⟩,⟨Z1382,Z5327,Z1382,Z1382⟩,⟨Z2231,Z6404,Z2231,Z2231⟩,⟨Z3146,(R (R (R Z7259 u52 52) u74 74) u116 116),Z3146,Z3146⟩⟩,⟨⟨Z567,Z4943,Z567,Z567⟩,⟨Z1514,Z5436,Z1514,Z1514⟩,⟨(R u48 Z2360 48),(R Z6807 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3397,Z7349,Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5082,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1765,Z5631,Z1765,Z1765⟩,⟨(R u113 Z2708 113),(R Z7001 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3665,(R Z7494 u82 82),Z3665,Z3665⟩⟩,⟨⟨Z1180,Z5179,Z1180,Z1180⟩,⟨Z2018,(R Z6054 u70 70),Z2018,Z2018⟩,⟨(R u113 Z2930 113),Z7156,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3884,(R (R Z7618 u52 52) u116 116),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4850,(R (R Z7841 u52 52) u116 116),(R (R Z347 u67 67) u69 69)⟩,⟨Z1408,Z5356,Z1408,Z1408⟩,⟨(R u48 Z2261 48),Z6586,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3182,(R Z7277 u74 74),Z3182,Z3182⟩⟩,⟨⟨Z634,Z4979,Z634,Z634⟩,⟨(R u96 Z1556 96),Z5473,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2402 48),(R Z6862 u68 68),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3464,(R (R Z7383 u52 52) u116 116),Z3464,Z3464⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5106,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R (R Z1844 u34 34) u52 52),Z5717,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨Z2768,(R (R (R Z7023 u52 52) u70 70) u116 116),Z2768,Z2768⟩,⟨Z3741,(R (R (R Z7516 u52 52) u82 82) u116 116),Z3741,Z3741⟩⟩,⟨⟨Z1200,Z5214,Z1200,Z1200⟩,⟨(R u48 Z2045 48),Z6142,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2996 u114 114),(R Z7181 u74 74),(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z4750,Z7672,Z4750,Z4750⟩⟩⟩,⟨⟨⟨(R u9 (R u1 Z408 1) 9),Z4887,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u96 Z1450 96),Z5382,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2312,(R Z6740 u68 68),Z2312,Z2312⟩,⟨Z3249,(R (R Z7301 u52 52) u116 116),Z3249,Z3249⟩⟩,⟨⟨Z681,Z5014,Z681,Z681⟩,⟨(R u96 Z1599 96),Z5512,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2435 112),(R (R Z6902 u70 70) u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3524,(R (R (R Z7405 u52 52) u82 82) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5132,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5797,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2818,Z7060,Z2818,Z2818⟩,⟨Z3829,(R Z7541 u82 82),Z3829,Z3829⟩⟩,⟨⟨(R u96 Z1244 96),Z5260,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2084,(R Z6207 u74 74),Z2084,Z2084⟩,⟨Z3042,(R (R Z7204 u74 74) u82 82),Z3042,Z3042⟩,⟨Z4766,Z7715,Z4766,Z4766⟩⟩⟩,⟨⟨⟨Z478,Z4920,Z478,Z478⟩,⟨Z1497,Z5406,Z1497,Z1497⟩,⟨Z2338,(R Z6772 u68 68),Z2338,Z2338⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7323,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z749,Z5060,Z749,Z749⟩,⟨(R u96 Z1643 96),Z5589,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2485 112),(R (R Z6951 u70 70) u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3615,Z7470,Z3615,Z3615⟩⟩,⟨⟨Z1125,Z5155,Z1125,Z1125⟩,⟨Z1977,Z5951,Z1977,Z1977⟩,⟨Z2864,(R Z7086 u82 82),Z2864,Z2864⟩,⟨Z3868,(R Z7560 u82 82),Z3868,Z3868⟩⟩,⟨⟨Z1307,Z5301,Z1307,Z1307⟩,⟨(R u98 Z2176 98),Z6318,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3101,(R Z7229 u74 74),Z3101,Z3101⟩,⟨Z4792,Z7788,Z4792,Z4792⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4817,Z7824,(R (R Z270 u2 2) u5 5)⟩,⟨Z1390,Z5333,Z1390,Z1390⟩,⟨Z2238,(R (R Z6426 u52 52) u116 116),Z2238,Z2238⟩,⟨Z3153,(R Z7264 u74 74),Z3153,Z3153⟩⟩,⟨⟨Z591,Z4948,Z591,Z591⟩,⟨(R u32 Z1521 32),Z5443,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2364 48),(R (R (R Z6823 u52 52) u68 68) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3433,Z7367,Z3433,Z3433⟩⟩,⟨⟨Z894,Z5089,Z894,Z894⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5642,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2718 113),(R Z7009 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3672,(R Z7499 u82 82),Z3672,Z3672⟩⟩,⟨⟨Z1186,Z5184,Z1186,Z1186⟩,⟨Z2022,(R Z6074 u70 70),Z2022,Z2022⟩,⟨(R u113 Z2937 113),(R (R Z7160 u52 52) u116 116),(R u113 Z2937 113),(R u113 Z2937 113)⟩,⟨Z4734,(R (R Z7622 u52 52) u116 116),Z4734,Z4734⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4861,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1412,Z5364,Z1412,Z1412⟩,⟨(R u112 Z2275 112),(R (R Z6606 u52 52) u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3193,(R (R (R Z7281 u52 52) u74 74) u116 116),Z3193,Z3193⟩⟩,⟨⟨Z654,Z4985,Z654,Z654⟩,⟨(R u96 Z1560 96),Z5480,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2406 48),(R Z6867 u68 68),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3489,(R (R Z7387 u52 52) u116 116),Z3489,Z3489⟩⟩,⟨⟨Z991,Z5114,Z991,Z991⟩,⟨Z1871,Z5725,Z1871,Z1871⟩,⟨Z2780,(R (R Z7039 u74 74) u82 82),Z2780,Z2780⟩,⟨Z3760,(R Z7520 u82 82),Z3760,Z3760⟩⟩,⟨⟨(R u32 Z1209 32),Z5235,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2058 112),(R Z6170 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3018,(R Z7185 u74 74),Z3018,Z3018⟩,⟨Z4754,(R (R Z7676 u52 52) u116 116),Z4754,Z4754⟩⟩⟩,⟨⟨⟨(R u9 (R u1 Z417 1) 9),Z4897,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1457 96),Z5389,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2318,(R (R Z6752 u68 68) u74 74),Z2318,Z2318⟩,⟨Z3258,(R Z7309 u82 82),Z3258,Z3258⟩⟩,⟨⟨(R Z721 u70 70),Z5030,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1603 96),Z5525,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2463 48),(R (R Z6909 u70 70) u74 74),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3533,(R Z7409 u82 82),Z3533,Z3533⟩⟩,⟨⟨(R Z1090 u81 81),Z5140,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1934,Z5810,Z1934,Z1934⟩,⟨Z2822,Z7064,Z2822,Z2822⟩,⟨Z3853,(R (R (R Z7546 u52 52) u82 82) u116 116),Z3853,Z3853⟩⟩,⟨⟨Z1254,Z5264,Z1254,Z1254⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6230 u74 74),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3047,(R (R (R (R Z7209 u52 52) u74 74) u82 82) u116 116),Z3047,Z3047⟩,⟨Z4770,(R (R Z7721 u52 52) u116 116),Z4770,Z4770⟩⟩⟩,⟨⟨⟨Z518,Z4926,Z518,Z518⟩,⟨Z1501,Z5420,Z1501,Z1501⟩,⟨Z2342,(R Z6778 u68 68),Z2342,Z2342⟩,⟨Z3333,Z7335,Z3333,Z3333⟩⟩,⟨⟨Z767,Z5065,Z767,Z767⟩,⟨(R u96 Z1648 96),Z5600,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2515 113),(R Z6959 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3619,(R (R Z7477 u52 52) u116 116),Z3619,Z3619⟩⟩,⟨⟨(R (R Z1146 u70 70) u82 82),Z5160,(R (R Z1146 u70 70) u82 82),(R (R Z1146 u70 70) u82 82)⟩,⟨Z1996,(R Z5970 u68 68),Z1996,Z1996⟩,⟨Z2870,(R Z7093 u82 82),Z2870,Z2870⟩,⟨Z3872,Z7571,Z3872,Z3872⟩⟩,⟨⟨Z1330,Z5306,Z1330,Z1330⟩,⟨Z2204,Z6330,Z2204,Z2204⟩,⟨Z3108,(R Z7233 u74 74),Z3108,Z3108⟩,⟨Z4798,(R (R Z7797 u52 52) u116 116),Z4798,Z4798⟩⟩⟩⟩,⟨⟨⟨⟨Z310,Z4829,Z7831,Z310⟩,⟨Z1398,Z5342,Z1398,Z1398⟩,⟨Z2242,Z6466,Z2242,Z2242⟩,⟨Z3157,(R Z7269 u74 74),Z3157,Z3157⟩⟩,⟨⟨Z618,Z4957,Z618,Z618⟩,⟨(R u32 Z1531 32),Z5449,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2378 112),(R (R (R Z6833 u52 52) u68 68) u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3439,Z7373,Z3439,Z3439⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5094,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1799,Z5673,Z1799,Z1799⟩,⟨(R u113 Z2725 113),(R Z7015 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3708,(R Z7504 u82 82),Z3708,Z3708⟩⟩,⟨⟨Z1191,Z5193,Z1191,Z1191⟩,⟨Z2026,(R Z6098 u70 70),Z2026,Z2026⟩,⟨Z2978,Z7170,Z2978,Z2978⟩,⟨Z4738,Z7640,Z4738,Z4738⟩⟩⟩,⟨⟨⟨Z372,Z4871,Z372,Z372⟩,⟨(R u32 Z1424 32),Z5372,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2285 112),Z6646,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3207,(R Z7287 u74 74),Z3207,Z3207⟩⟩,⟨⟨(R Z668 u69 69),Z4994,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1574 32),Z5487,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2411 48),(R (R (R Z6872 u52 52) u68 68) u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3501,Z7394,Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u116 116),Z5118,(R (R (R Z1038 u68 68) u82 82) u116 116),(R (R (R Z1038 u68 68) u82 82) u116 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5744,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R Z2785 u114 114),(R Z7048 u74 74),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3764,(R (R (R Z7533 u52 52) u82 82) u116 116),Z3764,Z3764⟩⟩,⟨⟨(R u32 Z1221 32),Z5247,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2067 112),(R Z6182 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3029,(R Z7189 u74 74),Z3029,Z3029⟩,⟨Z4758,Z7685,Z4758,Z4758⟩⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),Z4908,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1476,Z5393,Z1476,Z1476⟩,⟨Z2328,(R (R Z6757 u68 68) u74 74),Z2328,Z2328⟩,⟨Z3262,(R (R (R Z7314 u52 52) u82 82) u116 116),Z3262,Z3262⟩⟩,⟨⟨Z736,Z5038,Z736,Z736⟩,⟨(R u96 Z1607 96),Z5552,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2473 112),(R (R Z6913 u70 70) u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3569,Z7437,Z3569,Z3569⟩⟩,⟨⟨Z1095,Z5144,Z1095,Z1095⟩,⟨(R u98 Z1951 98),Z5831,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2830,(R Z7068 u82 82),Z2830,Z2830⟩,⟨Z3859,(R Z7551 u82 82),Z3859,Z3859⟩⟩,⟨⟨Z1281,Z5277,Z1281,Z1281⟩,⟨Z2143,(R (R Z6270 u52 52) u116 116),Z2143,Z2143⟩,⟨Z3051,(R (R Z7213 u74 74) u82 82),Z3051,Z3051⟩,⟨Z4777,Z7773,Z4777,Z4777⟩⟩⟩,⟨⟨⟨(R u9 Z525 9),Z4932,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨Z1505,Z5424,Z1505,Z1505⟩,⟨Z2346,(R (R Z6794 u68 68) u82 82),Z2346,Z2346⟩,⟨Z3372,Z7339,Z3372,Z3372⟩⟩,⟨⟨Z773,Z5071,Z773,Z773⟩,⟨(R u96 Z1653 96),Z5617,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6966 u70 70),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3645,Z7481,Z3645,Z3645⟩⟩,⟨⟨Z1160,Z5167,Z1160,Z1160⟩,⟨Z2007,(R Z5986 u68 68),Z2007,Z2007⟩,⟨(R Z2888 u116 116),(R (R Z7112 u52 52) u116 116),(R Z2888 u116 116),(R Z2888 u116 116)⟩,⟨Z3876,(R (R Z7582 u52 52) u116 116),Z3876,Z3876⟩⟩,⟨⟨(R (R Z1354 u74 74) u82 82),Z5316,(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨Z2218,(R Z6358 u82 82),Z2218,Z2218⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7240 u74 74),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,⟨Z4802,(R (R Z7805 u52 52) u116 116),Z4802,Z4802⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z4807,Z7815,Z160⟩,⟨Z1371,Z5321,Z1371,Z1371⟩,⟨Z2228,(R (R (R Z6380 u52 52) u82 82) u116 116),Z2228,Z2228⟩,⟨Z3135,(R Z7245 u74 74),Z3135,Z3135⟩⟩,⟨⟨(R Z561 u73 73),Z4939,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1511,Z5433,Z1511,Z1511⟩,⟨(R u48 Z2351 48),(R (R Z6801 u68 68) u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3388,Z7346,Z3388,Z3388⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5079,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u98 (R u66 Z1753 66) 98),Z5625,(R u98 (R u66 Z1753 66) 98),(R u98 (R u66 Z1753 66) 98)⟩,⟨(R u113 Z2616 113),(R Z6984 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3658,(R Z7490 u82 82),Z3658,Z3658⟩⟩,⟨⟨Z1173,Z5173,Z1173,Z1173⟩,⟨Z2015,(R Z6042 u70 70),Z2015,Z2015⟩,⟨(R u113 Z2924 113),Z7149,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3881,(R (R Z7606 u52 52) u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z335,Z4837,(R (R Z7837 u52 52) u116 116),Z335⟩,⟨Z1404,Z5351,Z1404,Z1404⟩,⟨(R u48 Z2255 48),Z6514,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3179,(R Z7274 u74 74),Z3179,Z3179⟩⟩,⟨⟨Z628,Z4969,Z628,Z628⟩,⟨(R u96 Z1547 96),Z5459,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2389 112),(R Z6856 u68 68),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3456,Z7380,Z3456,Z3456⟩⟩,⟨⟨Z980,Z5101,Z980,Z980⟩,⟨(R (R Z1817 u67 67) u97 97),Z5687,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u50 Z2747 50),(R Z7020 u70 70),(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3719,(R Z7513 u82 82),Z3719,Z3719⟩⟩,⟨⟨Z1197,Z5208,Z1197,Z1197⟩,⟨(R u48 Z2035 48),Z6122,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2991,(R Z7177 u74 74),Z2991,Z2991⟩,⟨Z4744,Z7665,Z4744,Z4744⟩⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),Z4878,(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,⟨(R u96 Z1444 96),Z5378,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2308,(R (R (R Z6717 u68 68) u70 70) u82 82),Z2308,Z2308⟩,⟨Z3235,Z7295,Z3235,Z3235⟩⟩,⟨⟨Z678,Z5002,Z678,Z678⟩,⟨(R u32 Z1580 32),Z5497,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2432 112),(R Z6897 u70 70),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3519,(R Z7402 u82 82),Z3519,Z3519⟩⟩,⟨⟨Z1044,Z5126,Z1044,Z1044⟩,⟨Z1911,Z5772,Z1911,Z1911⟩,⟨(R (R Z2813 u51 51) u53 53),Z7056,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3824,(R Z7538 u82 82),Z3824,Z3824⟩⟩,⟨⟨(R u96 Z1238 96),Z5256,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2076 112),(R Z6198 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3034,(R Z7201 u74 74),Z3034,Z3034⟩,⟨Z4763,(R (R Z7712 u52 52) u116 116),Z4763,Z4763⟩⟩⟩,⟨⟨⟨Z471,Z4915,Z471,Z471⟩,⟨Z1486,Z5401,Z1486,Z1486⟩,⟨Z2335,(R (R Z6763 u68 68) u74 74),Z2335,Z2335⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7319 u82 82),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z741,Z5052,Z741,Z741⟩,⟨(R u32 Z1631 32),Z5566,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2480 112),(R (R (R Z6926 u52 52) u70 70) u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3594,Z7459,Z3594,Z3594⟩⟩,⟨⟨Z1114,Z5150,Z1114,Z1114⟩,⟨(R u98 Z1962 98),Z5862,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2838,Z7078,Z2838,Z2838⟩,⟨Z3864,(R (R (R Z7556 u52 52) u82 82) u116 116),Z3864,Z3864⟩⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5292,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u98 Z2167 98),Z6302,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3094,(R Z7220 u74 74),Z3094,Z3094⟩,⟨Z4789,(R (R Z7784 u52 52) u116 116),Z4789,Z4789⟩⟩⟩⟩,⟨⟨⟨⟨Z263,Z4813,(R (R Z7820 u52 52) u116 116),Z263⟩,⟨Z1383,Z5330,Z1383,Z1383⟩,⟨Z2235,Z6406,Z2235,Z2235⟩,⟨Z3147,(R Z7260 u74 74),Z3147,Z3147⟩⟩,⟨⟨Z579,Z4944,Z579,Z579⟩,⟨Z1515,Z5437,Z1515,Z1515⟩,⟨(R u48 Z2361 48),(R Z6811 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3399,Z7350,Z3399,Z3399⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5083,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1770,Z5633,Z1770,Z1770⟩,⟨(R u113 Z2712 113),(R (R (R Z7003 u52 52) u70 70) u116 116),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3666,(R (R (R Z7495 u52 52) u82 82) u116 116),Z3666,Z3666⟩⟩,⟨⟨Z1181,Z5181,Z1181,Z1181⟩,⟨Z2019,(R Z6058 u70 70),Z2019,Z2019⟩,⟨(R u113 Z2933 113),Z7157,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3885,(R (R Z7619 u52 52) u116 116),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4851,Z7843,(R (R Z348 u67 67) u69 69)⟩,⟨Z1409,Z5357,Z1409,Z1409⟩,⟨(R u112 Z2269 112),Z6598,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3184,(R (R (R Z7278 u52 52) u74 74) u116 116),Z3184,Z3184⟩⟩,⟨⟨(R u9 Z637 9),Z4980,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1557 96),Z5474,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2403 48),(R (R (R Z6863 u52 52) u68 68) u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3465,(R (R Z7384 u52 52) u116 116),Z3465,Z3465⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5107,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u98 Z1845 98),Z5718,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2774,(R Z7027 u70 70),Z2774,Z2774⟩,⟨Z3756,(R Z7517 u82 82),Z3756,Z3756⟩⟩,⟨⟨Z1201,Z5217,Z1201,Z1201⟩,⟨(R u48 Z2047 48),Z6150,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2997 u114 114),(R (R (R Z7182 u52 52) u74 74) u116 116),(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z4751,(R (R Z7673 u52 52) u116 116),Z4751,Z4751⟩⟩⟩,⟨⟨⟨(R u9 (R u1 Z411 1) 9),Z4888,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1451 96),Z5383,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2313,(R (R (R Z6742 u52 52) u68 68) u116 116),Z2313,Z2313⟩,⟨Z3250,Z7302,Z3250,Z3250⟩⟩,⟨⟨Z694,Z5015,Z694,Z694⟩,⟨(R u96 Z1600 96),Z5513,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2436 112),(R (R (R Z6903 u70 70) u74 74) u82 82),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3525,(R Z7406 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5133,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5801,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2819,Z7061,Z2819,Z2819⟩,⟨Z3830,(R Z7543 u82 82),Z3830,Z3830⟩⟩,⟨⟨(R u96 Z1245 96),Z5261,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2110,(R (R (R Z6210 u52 52) u74 74) u116 116),Z2110,Z2110⟩,⟨Z3043,(R (R Z7206 u74 74) u82 82),Z3043,Z3043⟩,⟨Z4767,(R (R Z7718 u52 52) u116 116),Z4767,Z4767⟩⟩⟩,⟨⟨⟨Z512,Z4921,Z512,Z512⟩,⟨Z1498,Z5411,Z1498,Z1498⟩,⟨Z2339,(R (R (R Z6773 u52 52) u68 68) u116 116),Z2339,Z2339⟩,⟨Z3320,(R (R Z7326 u52 52) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z761,Z5061,Z761,Z761⟩,⟨(R u96 Z1644 96),Z5592,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2487 112),(R (R (R (R Z6953 u52 52) u70 70) u82 82) u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3616,(R (R Z7474 u52 52) u116 116),Z3616,Z3616⟩⟩,⟨⟨Z1130,Z5157,Z1130,Z1130⟩,⟨Z1989,(R Z5958 u68 68),Z1989,Z1989⟩,⟨(R Z2865 u52 52),(R Z7087 u82 82),(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z3869,(R Z7564 u82 82),Z3869,Z3869⟩⟩,⟨⟨Z1316,Z5303,Z1316,Z1316⟩,⟨(R u98 Z2179 98),Z6322,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R Z3103 u116 116),(R Z7230 u74 74),(R Z3103 u116 116),(R Z3103 u116 116)⟩,⟨Z4793,Z7791,Z4793,Z4793⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4819,Z7827,(R (R Z272 u2 2) u5 5)⟩,⟨Z1394,Z5335,Z1394,Z1394⟩,⟨Z2239,Z6446,Z2239,Z2239⟩,⟨Z3154,(R Z7265 u74 74),Z3154,Z3154⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z4951,(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨(R u32 Z1522 32),Z5446,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2375 112),(R Z6830 u68 68),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3434,Z7369,Z3434,Z3434⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5091,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5646,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2719 113),(R (R (R Z7010 u52 52) u70 70) u116 116),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3675,(R Z7500 u82 82),Z3675,Z3675⟩⟩,⟨⟨Z1187,Z5185,Z1187,Z1187⟩,⟨Z2023,(R Z6076 u70 70),Z2023,Z2023⟩,⟨(R u113 Z2939 113),(R (R Z7162 u52 52) u116 116),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z4735,Z7634,Z4735,Z4735⟩⟩⟩,⟨⟨⟨Z354,Z4867,Z354,Z354⟩,⟨Z1413,Z5365,Z1413,Z1413⟩,⟨(R u112 Z2279 112),Z6614,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3201,(R (R (R Z7282 u52 52) u74 74) u116 116),Z3201,Z3201⟩⟩,⟨⟨Z660,Z4986,Z660,Z660⟩,⟨(R u96 Z1561 96),Z5481,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2407 48),(R Z6868 u68 68),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3491,Z7388,Z3491,Z3491⟩⟩,⟨⟨Z992,Z5115,Z992,Z992⟩,⟨Z1873,Z5733,Z1873,Z1873⟩,⟨(R Z2781 u114 114),(R Z7041 u74 74),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3761,(R Z7521 u82 82),Z3761,Z3761⟩⟩,⟨⟨(R u32 Z1212 32),Z5236,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2061 112),(R Z6174 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7186 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z4755,(R (R Z7677 u52 52) u116 116),Z4755,Z4755⟩⟩⟩,⟨⟨⟨(R u9 (R u1 Z420 1) 9),Z4904,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨(R u96 Z1458 96),Z5390,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2319,(R (R Z6753 u68 68) u74 74),Z2319,Z2319⟩,⟨Z3259,(R Z7311 u82 82),Z3259,Z3259⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5032,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u96 Z1604 96),Z5531,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2465 48),(R (R Z6910 u70 70) u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3543,(R Z7410 u82 82),Z3543,Z3543⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5141,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R Z1945 u34 34),Z5817,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2823,Z7065,Z2823,Z2823⟩,⟨Z3854,(R Z7547 u82 82),Z3854,Z3854⟩⟩,⟨⟨Z1255,Z5265,Z1255,Z1255⟩,⟨(R (R Z2134 u73 73) u97 97),Z6234,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3048,(R (R Z7210 u74 74) u82 82),Z3048,Z3048⟩,⟨Z4773,(R (R Z7722 u52 52) u116 116),Z4773,Z4773⟩⟩⟩,⟨⟨⟨Z519,Z4927,Z519,Z519⟩,⟨Z1502,Z5421,Z1502,Z1502⟩,⟨Z2343,(R Z6784 u68 68),Z2343,Z2343⟩,⟨Z3335,Z7336,Z3335,Z3335⟩⟩,⟨⟨Z768,Z5066,Z768,Z768⟩,⟨(R u96 Z1649 96),Z5603,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R Z6960 u70 70),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3620,(R (R Z7478 u52 52) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z5164,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z2002,(R (R Z5974 u68 68) u82 82),Z2002,Z2002⟩,⟨Z2876,(R Z7094 u82 82),Z2876,Z2876⟩,⟨Z3873,(R (R Z7572 u52 52) u116 116),Z3873,Z3873⟩⟩,⟨⟨Z1333,Z5313,Z1333,Z1333⟩,⟨Z2209,(R Z6350 u82 82),Z2209,Z2209⟩,⟨Z3109,(R Z7234 u74 74),Z3109,Z3109⟩,⟨Z4799,Z7800,Z4799,Z4799⟩⟩⟩⟩,⟨⟨⟨⟨Z320,Z4830,(R (R Z7833 u52 52) u116 116),Z320⟩,⟨Z1400,Z5343,Z1400,Z1400⟩,⟨(R u48 Z2243 48),Z6498,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3158,(R Z7270 u74 74),Z3158,Z3158⟩⟩,⟨⟨(R u9 Z619 9),Z4959,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1533 32),Z5453,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2385 112),(R Z6848 u68 68),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3451,Z7374,Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5095,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1808,Z5674,Z1808,Z1808⟩,⟨(R u113 Z2726 113),(R (R (R Z7016 u52 52) u70 70) u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3710,(R Z7505 u82 82),Z3710,Z3710⟩⟩,⟨⟨Z1192,Z5196,Z1192,Z1192⟩,⟨Z2027,(R Z6102 u74 74),Z2027,Z2027⟩,⟨Z2979,(R Z7173 u74 74),Z2979,Z2979⟩,⟨Z4739,Z7652,Z4739,Z4739⟩⟩⟩,⟨⟨⟨Z377,Z4873,Z377,Z377⟩,⟨(R u32 Z1425 32),Z5373,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2286 112),(R (R Z6662 u52 52) u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3208,(R Z7288 u74 74),Z3208,Z3208⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4995,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1575 32),Z5488,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2428 112),(R Z6874 u68 68),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3503,Z7395,Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u116 116),Z5119,(R (R (R Z1039 u68 68) u82 82) u116 116),(R (R (R Z1039 u68 68) u82 82) u116 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5745,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R Z2786 u114 114),(R Z7050 u74 74),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3820,(R Z7534 u82 82),Z3820,Z3820⟩⟩,⟨⟨(R u96 Z1229 96),Z5248,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2070 112),(R Z6184 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3030,(R Z7191 u74 74),Z3030,Z3030⟩,⟨Z4759,(R (R Z7699 u52 52) u116 116),Z4759,Z4759⟩⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),Z4909,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨Z1482,Z5395,Z1482,Z1482⟩,⟨Z2330,(R (R (R (R Z6758 u52 52) u68 68) u74 74) u116 116),Z2330,Z2330⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7315 u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z737,Z5041,Z737,Z737⟩,⟨(R u96 Z1608 96),Z5558,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2474 112),(R (R Z6914 u70 70) u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3572,(R (R Z7438 u52 52) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z1100,Z5145,Z1100,Z1100⟩,⟨Z1953,Z5841,Z1953,Z1953⟩,⟨Z2832,Z7073,Z2832,Z2832⟩,⟨Z3860,(R (R (R Z7552 u52 52) u82 82) u116 116),Z3860,Z3860⟩⟩,⟨⟨Z1284,Z5280,Z1284,Z1284⟩,⟨Z2159,(R (R Z6272 u52 52) u116 116),Z2159,Z2159⟩,⟨Z3075,(R (R Z7214 u74 74) u82 82),Z3075,Z3075⟩,⟨Z4779,Z7774,Z4779,Z4779⟩⟩⟩,⟨⟨⟨Z531,Z4935,Z531,Z531⟩,⟨Z1507,Z5429,Z1507,Z1507⟩,⟨Z2347,(R (R Z6797 u68 68) u82 82),Z2347,Z2347⟩,⟨Z3378,Z7340,Z3378,Z3378⟩⟩,⟨⟨Z774,Z5072,Z774,Z774⟩,⟨(R u96 Z1655 96),Z5618,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2612 113),(R Z6971 u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3647,Z7482,Z3647,Z3647⟩⟩,⟨⟨Z1161,Z5168,Z1161,Z1161⟩,⟨Z2009,(R Z6002 u68 68),Z2009,Z2009⟩,⟨Z2890,(R (R Z7122 u52 52) u116 116),Z2890,Z2890⟩,⟨Z3877,Z7584,Z3877,Z3877⟩⟩,⟨⟨(R (R Z1357 u74 74) u82 82),Z5317,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨Z2219,(R Z6366 u82 82),Z2219,Z2219⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7241 u74 74),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,⟨Z4803,Z7808,Z4803,Z4803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z4808,Z7816,Z161⟩,⟨Z1375,Z5322,Z1375,Z1375⟩,⟨Z2229,(R Z6381 u82 82),Z2229,Z2229⟩,⟨Z3141,(R Z7247 u74 74),Z3141,Z3141⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4940,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1512,Z5434,Z1512,Z1512⟩,⟨(R u48 Z2352 48),(R (R Z6804 u68 68) u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3394,(R (R Z7347 u52 52) u116 116),Z3394,Z3394⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5080,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u98 (R u66 Z1756 66) 98),Z5626,(R u98 (R u66 Z1756 66) 98),(R u98 (R u66 Z1756 66) 98)⟩,⟨(R u113 Z2617 113),(R Z6985 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3661,(R Z7492 u82 82),Z3661,Z3661⟩⟩,⟨⟨Z1175,Z5177,Z1175,Z1175⟩,⟨Z2016,(R (R Z6045 u70 70) u82 82),Z2016,Z2016⟩,⟨(R u113 Z2927 113),(R (R Z7152 u52 52) u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3882,(R (R Z7612 u52 52) u116 116),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z336,Z4840,(R (R Z7839 u52 52) u116 116),Z336⟩,⟨Z1406,Z5353,Z1406,Z1406⟩,⟨(R u48 Z2259 48),Z6570,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3180,(R Z7275 u74 74),Z3180,Z3180⟩⟩,⟨⟨(R u9 Z630 9),Z4971,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1548 96),Z5463,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2390 112),(R (R (R Z6857 u52 52) u68 68) u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3460,Z7381,Z3460,Z3460⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5103,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1818,Z5701,Z1818,Z1818⟩,⟨(R u50 Z2753 50),(R Z7021 u70 70),(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3724,(R Z7514 u82 82),Z3724,Z3724⟩⟩,⟨⟨Z1198,Z5211,Z1198,Z1198⟩,⟨(R u48 Z2039 48),Z6126,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2993 u114 114),(R Z7179 u74 74),(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z4745,(R (R Z7667 u52 52) u116 116),Z4745,Z4745⟩⟩⟩,⟨⟨⟨(R Z403 u70 70),Z4883,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u96 Z1445 96),Z5380,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2310,(R (R Z6724 u68 68) u70 70),Z2310,Z2310⟩,⟨Z3236,Z7296,Z3236,Z3236⟩⟩,⟨⟨Z679,Z5007,Z679,Z679⟩,⟨(R u32 Z1581 32),Z5498,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2433 112),(R Z6898 u70 70),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3521,(R Z7403 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5127,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R Z1918 u97 97),Z5777,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2815,Z7057,Z2815,Z2815⟩,⟨Z3825,(R Z7539 u82 82),Z3825,Z3825⟩⟩,⟨⟨(R u96 Z1241 96),Z5258,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2079,(R Z6202 u74 74),Z2079,Z2079⟩,⟨Z3035,(R (R Z7202 u74 74) u82 82),Z3035,Z3035⟩,⟨Z4764,Z7713,Z4764,Z4764⟩⟩⟩,⟨⟨⟨Z472,Z4916,Z472,Z472⟩,⟨Z1489,Z5402,Z1489,Z1489⟩,⟨Z2336,(R Z6764 u68 68),Z2336,Z2336⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7320,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z742,Z5058,Z742,Z742⟩,⟨(R u32 Z1633 32),Z5571,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2481 112),(R Z6929 u70 70),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3613,(R (R Z7462 u52 52) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z1119,Z5151,Z1119,Z1119⟩,⟨(R u98 Z1967 98),(R Z5887 u74 74),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2839,(R Z7082 u82 82),Z2839,Z2839⟩,⟨Z3866,(R Z7557 u82 82),Z3866,Z3866⟩⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5293,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2168,Z6306,Z2168,Z2168⟩,⟨(R Z3099 u116 116),(R (R (R Z7221 u52 52) u74 74) u116 116),(R Z3099 u116 116),(R Z3099 u116 116)⟩,⟨Z4790,(R (R Z7785 u52 52) u116 116),Z4790,Z4790⟩⟩⟩⟩,⟨⟨⟨⟨Z267,Z4815,(R (R Z7821 u52 52) u116 116),Z267⟩,⟨Z1388,Z5331,Z1388,Z1388⟩,⟨Z2236,Z6414,Z2236,Z2236⟩,⟨Z3151,(R Z7261 u74 74),Z3151,Z3151⟩⟩,⟨⟨Z588,Z4945,Z588,Z588⟩,⟨Z1516,Z5438,Z1516,Z1516⟩,⟨(R u48 Z2362 48),(R (R (R Z6812 u52 52) u68 68) u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3403,Z7352,Z3403,Z3403⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5086,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5637,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2713 113),(R Z7004 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3668,(R Z7496 u82 82),Z3668,Z3668⟩⟩,⟨⟨Z1184,Z5182,Z1184,Z1184⟩,⟨Z2020,(R Z6066 u70 70),Z2020,Z2020⟩,⟨(R u113 Z2934 113),(R (R Z7158 u52 52) u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3886,(R (R Z7620 u52 52) u116 116),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4852,Z7846,(R (R Z349 u67 67) u69 69)⟩,⟨Z1410,Z5359,Z1410,Z1410⟩,⟨(R u112 Z2273 112),Z6602,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3189,(R (R (R Z7279 u52 52) u74 74) u116 116),Z3189,Z3189⟩⟩,⟨⟨Z647,Z4981,Z647,Z647⟩,⟨(R u96 Z1558 96),Z5475,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2404 48),(R Z6865 u68 68),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3467,(R (R Z7385 u52 52) u116 116),Z3467,Z3467⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5109,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u98 Z1846 98),Z5720,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2775,(R Z7028 u70 70),Z2775,Z2775⟩,⟨Z3758,(R Z7518 u82 82),Z3758,Z3758⟩⟩,⟨⟨(R u32 Z1203 32),Z5228,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2048 48),Z6154,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2998 u114 114),(R Z7183 u74 74),(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z4752,(R (R Z7674 u52 52) u116 116),Z4752,Z4752⟩⟩⟩,⟨⟨⟨(R u9 (R u1 Z414 1) 9),Z4892,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u96 Z1452 96),Z5384,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2314,(R (R Z6748 u68 68) u74 74),Z2314,Z2314⟩,⟨Z3251,(R Z7307 u82 82),Z3251,Z3251⟩⟩,⟨⟨Z695,Z5017,Z695,Z695⟩,⟨(R u96 Z1601 96),Z5516,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2437 112),(R (R Z6906 u70 70) u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3528,(R Z7407 u82 82),Z3528,Z3528⟩⟩,⟨⟨Z1083,Z5136,Z1083,Z1083⟩,⟨(R (R Z1923 u69 69) u97 97),Z5802,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2820,(R (R Z7062 u52 52) u116 116),Z2820,Z2820⟩,⟨Z3831,(R Z7544 u82 82),Z3831,Z3831⟩⟩,⟨⟨(R u96 Z1247 96),Z5262,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2130 u97 97),(R (R (R Z6212 u52 52) u74 74) u116 116),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3044,(R (R Z7207 u74 74) u82 82),Z3044,Z3044⟩,⟨Z4768,(R (R Z7719 u52 52) u116 116),Z4768,Z4768⟩⟩⟩,⟨⟨⟨(R u9 Z513 9),Z4923,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨Z1499,Z5413,Z1499,Z1499⟩,⟨Z2340,(R Z6774 u68 68),Z2340,Z2340⟩,⟨Z3328,Z7327,Z3328,Z3328⟩⟩,⟨⟨Z764,Z5062,Z764,Z764⟩,⟨(R u96 Z1645 96),Z5597,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2511 113),(R (R Z6957 u70 70) u82 82),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3617,(R (R Z7475 u52 52) u116 116),Z3617,Z3617⟩⟩,⟨⟨(R (R Z1142 u70 70) u82 82),Z5158,(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,⟨Z1990,(R (R Z5962 u68 68) u74 74),Z1990,Z1990⟩,⟨(R Z2866 u52 52),(R (R (R Z7089 u52 52) u82 82) u116 116),(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z3870,(R Z7565 u82 82),Z3870,Z3870⟩⟩,⟨⟨Z1328,Z5304,Z1328,Z1328⟩,⟨Z2189,Z6324,Z2189,Z2189⟩,⟨(R Z3104 u116 116),(R Z7231 u74 74),(R Z3104 u116 116),(R Z3104 u116 116)⟩,⟨Z4794,Z7794,Z4794,Z4794⟩⟩⟩⟩,⟨⟨⟨⟨Z308,Z4825,Z7829,Z308⟩,⟨Z1395,Z5339,Z1395,Z1395⟩,⟨Z2240,Z6450,Z2240,Z2240⟩,⟨Z3155,(R (R (R Z7266 u52 52) u74 74) u116 116),Z3155,Z3155⟩⟩,⟨⟨(R Z616 u68 68),Z4953,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u32 Z1523 32),Z5447,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2376 112),(R Z6831 u68 68),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3436,(R (R Z7371 u52 52) u116 116),Z3436,Z3436⟩⟩,⟨⟨Z936,Z5092,Z936,Z936⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5658,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2720 113),(R Z7011 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3684,(R Z7501 u82 82),Z3684,Z3684⟩⟩,⟨⟨Z1188,Z5186,Z1188,Z1188⟩,⟨Z2024,(R Z6081 u70 70),Z2024,Z2024⟩,⟨Z2946,Z7164,Z2946,Z2946⟩,⟨Z4736,Z7635,Z4736,Z4736⟩⟩⟩,⟨⟨⟨Z360,Z4868,Z360,Z360⟩,⟨(R u32 Z1414 32),Z5366,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2280 112),(R (R Z6632 u52 52) u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3202,(R Z7283 u74 74),Z3202,Z3202⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4990,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1572,Z5482,Z1572,Z1572⟩,⟨(R u48 Z2408 48),(R (R (R Z6870 u52 52) u68 68) u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3498,Z7389,Z3498,Z3498⟩⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z5116,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5738,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R Z2782 u114 114),(R Z7042 u74 74),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3762,(R Z7531 u82 82),Z3762,Z3762⟩⟩,⟨⟨(R u32 Z1215 32),Z5241,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2064 112),(R (R Z6178 u74 74) u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3026,(R Z7187 u74 74),Z3026,Z3026⟩,⟨Z4756,Z7679,Z4756,Z4756⟩⟩⟩,⟨⟨⟨(R u9 (R u1 Z421 1) 9),Z4905,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨Z1463,Z5391,Z1463,Z1463⟩,⟨Z2326,(R (R Z6755 u68 68) u74 74),Z2326,Z2326⟩,⟨Z3260,(R Z7312 u82 82),Z3260,Z3260⟩⟩,⟨⟨Z724,Z5035,Z724,Z724⟩,⟨(R u96 Z1605 96),Z5537,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2471 48),(R (R (R (R Z6911 u52 52) u70 70) u74 74) u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3564,(R (R Z7417 u52 52) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5142,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1948,Z5818,Z1948,Z1948⟩,⟨Z2827,Z7066,Z2827,Z2827⟩,⟨Z3855,(R Z7548 u82 82),Z3855,Z3855⟩⟩,⟨⟨(R u9 Z1257 9),Z5266,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R (R Z2135 u73 73) u97 97),Z6246,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3049,(R (R Z7211 u74 74) u82 82),Z3049,Z3049⟩,⟨Z4775,Z7724,Z4775,Z4775⟩⟩⟩,⟨⟨⟨Z522,Z4929,Z522,Z522⟩,⟨Z1503,Z5422,Z1503,Z1503⟩,⟨Z2344,(R Z6786 u68 68),Z2344,Z2344⟩,⟨Z3337,(R (R Z7337 u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z771,Z5067,Z771,Z771⟩,⟨(R u96 Z1650 96),Z5607,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z6962 u70 70),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3642,Z7479,Z3642,Z3642⟩⟩,⟨⟨Z1148,Z5165,Z1148,Z1148⟩,⟨Z2004,(R Z5978 u68 68),Z2004,Z2004⟩,⟨Z2882,Z7100,Z2882,Z2882⟩,⟨Z3874,Z7573,Z3874,Z3874⟩⟩,⟨⟨Z1337,Z5314,Z1337,Z1337⟩,⟨Z2212,(R Z6353 u82 82),Z2212,Z2212⟩,⟨Z3115,(R Z7237 u74 74),Z3115,Z3115⟩,⟨Z4800,(R (R Z7803 u52 52) u116 116),Z4800,Z4800⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4831,(R (R Z7834 u52 52) u116 116),(R (R Z323 u3 3) u5 5)⟩,⟨Z1401,Z5344,Z1401,Z1401⟩,⟨(R u48 Z2247 48),Z6502,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3163,(R Z7271 u74 74),Z3163,Z3163⟩⟩,⟨⟨Z621,Z4960,Z621,Z621⟩,⟨(R u32 Z1534 32),Z5456,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2386 112),(R Z6849 u68 68),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3452,(R (R Z7377 u52 52) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5096,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5675,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2731,(R Z7017 u70 70),Z2731,Z2731⟩,⟨Z3713,(R (R (R Z7506 u52 52) u82 82) u116 116),Z3713,Z3713⟩⟩,⟨⟨Z1193,Z5199,Z1193,Z1193⟩,⟨Z2028,Z6110,Z2028,Z2028⟩,⟨Z2984,(R (R Z7174 u74 74) u82 82),Z2984,Z2984⟩,⟨Z4741,(R (R Z7654 u52 52) u116 116),Z4741,Z4741⟩⟩⟩,⟨⟨⟨Z378,Z4875,Z378,Z378⟩,⟨(R u32 Z1430 32),Z5374,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2287 112),(R (R Z6664 u52 52) u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3210,(R Z7290 u74 74),Z3210,Z3210⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4996,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1576 32),Z5489,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2429 112),(R Z6877 u68 68),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3505,Z7396,Z3505,Z3505⟩⟩,⟨⟨(R (R Z1040 u68 68) u116 116),Z5120,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5746,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2787,Z7053,Z2787,Z2787⟩,⟨Z3821,(R Z7535 u82 82),Z3821,Z3821⟩⟩,⟨⟨(R u96 Z1232 96),Z5250,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2071 112),(R Z6186 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3031,(R Z7193 u74 74),Z3031,Z3031⟩,⟨Z4760,Z7702,Z4760,Z4760⟩⟩⟩,⟨⟨⟨(R u9 Z429 9),Z4910,(R u9 Z429 9),(R u9 Z429 9)⟩,⟨Z1483,Z5396,Z1483,Z1483⟩,⟨Z2332,(R (R Z6759 u68 68) u74 74),Z2332,Z2332⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7316 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z738,Z5043,Z738,Z738⟩,⟨(R u32 Z1627 32),Z5559,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2476 112),(R (R Z6915 u70 70) u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3575,Z7439,Z3575,Z3575⟩⟩,⟨⟨Z1101,Z5146,Z1101,Z1101⟩,⟨(R u98 Z1955 98),Z5842,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2835,Z7074,Z2835,Z2835⟩,⟨Z3861,(R (R (R Z7553 u52 52) u82 82) u116 116),Z3861,Z3861⟩⟩,⟨⟨Z1293,Z5285,Z1293,Z1293⟩,⟨(R Z2162 u34 34),Z6274,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z3077 u52 52),(R Z7215 u74 74),(R Z3077 u52 52),(R Z3077 u52 52)⟩,⟨Z4784,(R (R Z7776 u52 52) u116 116),Z4784,Z4784⟩⟩⟩,⟨⟨⟨Z557,Z4936,Z557,Z557⟩,⟨Z1508,Z5430,Z1508,Z1508⟩,⟨Z2348,(R (R Z6798 u68 68) u82 82),Z2348,Z2348⟩,⟨Z3380,Z7342,Z3380,Z3380⟩⟩,⟨⟨Z775,Z5073,Z775,Z775⟩,⟨(R u96 Z1658 96),Z5619,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2613 113),(R Z6974 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3649,Z7483,Z3649,Z3649⟩⟩,⟨⟨Z1164,Z5170,Z1164,Z1164⟩,⟨Z2010,(R (R (R Z6006 u52 52) u68 68) u116 116),Z2010,Z2010⟩,⟨(R Z2891 u116 116),(R (R Z7139 u52 52) u116 116),(R Z2891 u116 116),(R Z2891 u116 116)⟩,⟨Z3878,Z7598,Z3878,Z3878⟩⟩,⟨⟨(R (R Z1358 u74 74) u82 82),Z5318,(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨Z2225,(R Z6374 u82 82),Z2225,Z2225⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R (R Z7242 u52 52) u74 74) u116 116),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,⟨Z4804,Z7809,Z4804,Z4804⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25088 ok25088)
