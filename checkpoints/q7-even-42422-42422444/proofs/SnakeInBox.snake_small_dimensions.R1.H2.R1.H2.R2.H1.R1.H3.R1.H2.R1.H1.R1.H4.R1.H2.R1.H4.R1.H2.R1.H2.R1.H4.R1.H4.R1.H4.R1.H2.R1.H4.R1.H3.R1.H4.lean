import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
private def s29316 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7600977371862391160848) (lf 1108019656671527020) (lf 57349)) (node (lf 133053390684339) (lf 747686057956655112) (lf 133053390684339) (lf 133053390684339)) (node (lf 52232641470535) (lf 891787497707880456) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130805) (lf 747687700647411738) (lf 16712130805) (lf 16712130805))) (node (node (lf 44531361898509) (lf 8855274910680699322396) (lf 44531361898509) (lf 44531361898509)) (node (lf 67624193450011) (lf 747686058896179222) (lf 67624193450011) (lf 67624193450011)) (node (lf 8389369947) (lf 108856348885004) (lf 8389369947) (lf 8389369947)) (node (lf 1056881) (lf 747687705345048612) (lf 1056881) (lf 1056881))) (node (node (lf 50029859659795) (lf 9371765736944066543656) (lf 50029859659795) (lf 50029859659795)) (node (lf 2105521) (lf 141298385125414) (lf 2105521) (lf 2105521)) (node (lf 958533) (lf 882787994900283406) (lf 958533) (lf 958533)) (node (lf 3195187) (lf 891803992932794406) (lf 3195187) (lf 3195187))) (node (node (lf 97318121824393) (lf 9298122883533751631926) (lf 97318121824393) (lf 97318121824393)) (node (lf 43435743043599) (lf 115459526328402) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161132188794928) (lf 137447141638158) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3277175) (lf 1107993268392116292) (lf 3277175) (lf 3277175)))) (node (node (node (lf 4764852231) (lf 8043492068447412797464) (lf 4764852231) (lf 4764852231)) (node (lf 12685058213) (lf 141297310679052) (lf 12685058213) (lf 12685058213)) (node (lf 135804653068487) (lf 9224110701968642834440) (lf 135804653068487) (lf 135804653068487)) (node (lf 139105067163867) (lf 91266713174042) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 5570256915) (lf 8043537107742221467678) (lf 5570256915) (lf 5570256915)) (node (lf 4094009373) (lf 1125988427595989014) (lf 4094009373) (lf 4094009373)) (node (lf 6376087639) (lf 882795691481792524) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 882795694166409252) (lf 3416479) (lf 3416479))) (node (node (lf 34636696870927) (lf 9371873825534146887724) (lf 34636696870927) (lf 34636696870927)) (node (lf 14228717765) (lf 1071954578654478386) (lf 14228717765) (lf 14228717765)) (node (lf 16712081609) (lf 945846087204503566) (lf 16712081609) (lf 16712081609)) (node (lf 3547567) (lf 9003083055948826001446) (lf 3547567) (lf 3547567))) (node (node (lf 1532079) (lf 8855419042361449857082) (lf 1532079) (lf 1532079)) (node (lf 7583965257) (lf 1157560360137310318) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867093) (lf 7231862349700968775702) (lf 68727597867093) (lf 68727597867093)) (node (lf 3416479) (lf 9224480030123436720196) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40134926082057) (lf 6641539521041959993372) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617327796375) (lf 135250735710220) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973286937) (lf 882780301003620360) (lf 5973286937) (lf 5973286937)) (node (lf 68727732019293) (lf 1071964470836232218) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 47832447000599) (lf 7896026205547059920926) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341883) (lf 130852689133594) (lf 8523341883) (lf 8523341883)) (node (lf 14967038111) (lf 97863783038988) (lf 14967038111) (lf 14967038111)) (node (lf 3522833) (lf 1107975676206071844) (lf 3522833) (lf 3522833))) (node (node (lf 1319069) (lf 8043708253324154880046) (lf 1319069) (lf 1319069)) (node (lf 12101460473106039078920) (lf 1157555959272161348) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 62129722466349) (lf 945853783786012686) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195219) (lf 9224263847445717893170) (lf 3195219) (lf 3195219))) (node (node (lf 131403519221927) (lf 9372062994310682837068) (lf 131403519221927) (lf 131403519221927)) (node (lf 1522263958689046546) (lf 945830694041518088) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 1117027414004367540) (lf 801723204292198422) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 8043465042451602014224) (lf 9003083073541012045894) (lf 8043465042451602014224) (lf 8043465042451602014224)))) (node (node (node (lf 42333143965709) (lf 8043555121041219354652) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639541) (lf 108862456250382) (lf 8120639541) (lf 8120639541)) (node (lf 52232909840411) (lf 1107960283043282952) (lf 52232909840411) (lf 52232909840411)) (node (lf 115457138711704186634747966) (lf 1098993765584617498) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 117659959279767) (lf 7600977379558972555294) (lf 117659959279767) (lf 117659959279767)) (node (lf 516153) (lf 90170758889508) (lf 516153) (lf 516153)) (node (lf 1810641) (lf 1107994367903711244) (lf 1810641) (lf 1810641)) (node (lf 3440925) (lf 9224480012531250675748) (lf 3440925) (lf 3440925))) (node (node (lf 1324083581899038726) (lf 9297996782744185028662) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 181424653697099) (lf 1126008769299300422) (lf 181424653697099) (lf 181424653697099)) (node (lf 140203907735759) (lf 1098987168514752526) (lf 140203907735759) (lf 140203907735759)) (node (lf 3514795) (lf 9003083062545895768114) (lf 3514795) (lf 3514795))) (node (node (lf 11879686313) (lf 9372026971011221946454) (lf 11879686313) (lf 11879686313)) (node (lf 134704738771155) (lf 1098953083653832712) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204310323415) (lf 9076689879462610255894) (lf 140204310323415) (lf 140204310323415)) (node (lf 8043537100045640073232) (lf 1108019656671526986) (lf 8043537100045640073232) (lf 8043537100045640073232))))) (node (node (node (node (lf 872488965) (lf 9371873810140984098832) (lf 9224480053213180903534) (lf 872488965)) (node (lf 33538661834789) (lf 891801246032773128) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426780905495) (lf 1107960283042889736) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056315) (lf 90164919828506) (lf 2056315) (lf 2056315))) (node (node (lf 82209907429036952849072136) (lf 7527172387765978988572) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 138001394393267) (lf 891801246972297238) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241820701) (lf 738672804676943884) (lf 6241820701) (lf 6241820701)) (node (lf 2105585) (lf 7231925407792333471780) (lf 2105585) (lf 2105585))) (node (node (lf 10404369013426366930962) (lf 7600842279266732589100) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 46734412161093) (lf 1107976778603741222) (lf 46734412161093) (lf 46734412161093)) (node (lf 2023655) (lf 90162369609742) (lf 2023655) (lf 2023655)) (node (lf 3326259) (lf 9224263840848648126502) (lf 3326259) (lf 3326259))) (node (node (lf 11342766217) (lf 9371927874227233570870) (lf 11342766217) (lf 11342766217)) (node (lf 131406606491847) (lf 1157559258746617938) (lf 131406606491847) (lf 131406606491847)) (node (lf 16846332147) (lf 1108019656671526926) (lf 16846332147) (lf 16846332147)) (node (lf 3424633) (lf 9002956971651933814852) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1122313) (lf 7527091320773662916632) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 91270269943820) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 747672312182259720) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204578660539) (lf 891810587452260378) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 12080873624) (lf 6862972508620426952734) (lf 12080873624) (lf 12080873624)) (node (lf 12685107373) (lf 141298384551962) (lf 12685107373) (lf 12685107373)) (node (lf 6376054863) (lf 90167201529868) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 9224254832549881741348) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572614550765582) (lf 9372080991117006307372) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 47834057990151) (lf 1157560356110778418) (lf 47834057990151) (lf 47834057990151)) (node (lf 136355549855944) (lf 1107975676205760526) (lf 136355549855944) (lf 136355549855944)) (node (lf 3211591) (lf 882803388466102322) (lf 3211591) (lf 3211591))) (node (node (lf 128655344124076) (lf 9372026955618059157562) (lf 128655344124076) (lf 128655344124076)) (node (lf 14027448521) (lf 1157562559563251828) (lf 14027448521) (lf 14027448521)) (node (lf 8389566517) (lf 738672809508896790) (lf 8389566517) (lf 8389566517)) (node (lf 3539325) (lf 1098987168514785350) (lf 3539325) (lf 3539325)))) (node (node (node (lf 79791760605869319544422404) (lf 7526983236581629083676) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 135802505322647) (lf 88520752545806) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885015) (lf 9224254817156718952456) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672121417788) (lf 108856617779226) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 47832447049751) (lf 7527109338470707314718) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341855) (lf 141303753916442) (lf 8523341855) (lf 8523341855)) (node (lf 778329) (lf 107757106135052) (lf 778329) (lf 778329)) (node (lf 3326231) (lf 9002956954059747770404) (lf 3326231) (lf 3326231))) (node (node (lf 29139809902597) (lf 8855419035764380090414) (lf 29139809902597) (lf 29139809902597)) (node (lf 110514274869385) (lf 1126007669787672644) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826572574799) (lf 1107983372787269646) (lf 69826572574799) (lf 69826572574799)) (node (lf 3342675) (lf 1098976173398507570) (lf 3342675) (lf 3342675))) (node (node (lf 131404458746023) (lf 9150548944137946316878) (lf 131404458746023) (lf 131404458746023)) (node (lf 133605092925651) (lf 1107960283042775048) (lf 133605092925651) (lf 133605092925651)) (node (lf 69827109511255) (lf 9224173760060007530518) (lf 69827109511255) (lf 69827109511255)) (node (lf 7379400270195359711248) (lf 115455969345610) (lf 7379400270195359711248) (lf 7379400270195359711248)))) (node (node (node (lf 9887797121270329483268) (lf 8043564128240474112028) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12416639157) (lf 115459526115342) (lf 12416639157) (lf 12416639157)) (node (lf 67626072694811) (lf 9224317867551502254088) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578889919) (lf 135247849947162) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 10330573028833030774792) (lf 8855364983772758523934) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1564861) (lf 1157560355171254308) (lf 1564861) (lf 1564861)) (node (lf 2105561) (lf 135247849668620) (lf 2105561) (lf 2105561)) (node (lf 3522847) (lf 801732000385220646) (lf 3522847) (lf 3522847))) (node (node (lf 100067236446375) (lf 9298077847537477845046) (lf 100067236446375) (lf 100067236446375)) (node (lf 59928551710789) (lf 10805411914) (lf 59928551710789) (lf 59928551710789)) (node (lf 140203773485231) (lf 7248363534) (lf 140203773485231) (lf 140203773485231)) (node (lf 3260783) (lf 9224471013028577312818) (lf 3260783) (lf 3260783))) (node (node (lf 16174686377) (lf 9372063014101892137072) (lf 16174686377) (lf 16174686377)) (node (lf 14832804051) (lf 6124994647185017716744) (lf 14832804051) (lf 14832804051)) (node (lf 9372063017957968363702) (lf 1107967979624677398) (lf 9372063017957968363702) (lf 9372063017957968363702)) (node (lf 7600842263873569800208) (lf 1098993765584830546) (lf 7600842263873569800208) (lf 7600842263873569800208))))) (node (node (node (node (lf 4630618117) (lf 6198808653873847435288) (lf 4630618117) (lf 4630618117)) (node (lf 134702591025331) (lf 1071945231127920648) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804250415315) (lf 7231862342004387381256) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827243499579) (lf 1098968476816801818) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 114359947894920) (lf 8043708243428550230044) (lf 114359947894920) (lf 114359947894920)) (node (lf 16845889723) (lf 1157540563022135318) (lf 16845889723) (lf 16845889723)) (node (lf 16980353243) (lf 90162369609740) (lf 16980353243) (lf 16980353243)) (node (lf 3227907) (lf 801730900873592868) (lf 3227907) (lf 3227907))) (node (node (lf 51129237069837) (lf 9371765739143089799212) (lf 51129237069837) (lf 51129237069837)) (node (lf 4899512325) (lf 882803394304573490) (lf 4899512325) (lf 4899512325)) (node (lf 16040911047) (lf 7247970318) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 1107976775717699622) (lf 3359035) (lf 3359035))) (node (node (lf 12416524453) (lf 9372080996614564446262) (lf 12416524453) (lf 12416524453)) (node (lf 130856783577295) (lf 1157562557281550418) (lf 130856783577295) (lf 130856783577295)) (node (lf 16577880275) (lf 801723200399687702) (lf 16577880275) (lf 16577880275)) (node (lf 3539321) (lf 1098986069003436100) (lf 3539321) (lf 3539321)))) (node (node (node (lf 40134925950983) (lf 8043699234030272217112) (lf 40134925950983) (lf 40134925950983)) (node (lf 65424633159703) (lf 141300398063628) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 7231925392399170682888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372081034555501134010) (lf 1071954575231434778) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 116560313417880) (lf 7895990176750040891422) (lf 116560313417880) (lf 116560313417880)) (node (lf 12685058205) (lf 141300398063642) (lf 12685058205) (lf 12685058205)) (node (lf 6375989279) (lf 1125990074983677964) (lf 6375989279) (lf 6375989279)) (node (lf 3178765) (lf 8781541981979301953572) (lf 3178765) (lf 3178765))) (node (node (lf 122058542678175) (lf 8043618181331607306286) (lf 122058542678175) (lf 122058542678175)) (node (lf 1468220762757849094) (lf 107762944655428) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 136355549610152) (lf 91264431472654) (lf 136355549610152) (lf 136355549610152)) (node (lf 3342663) (lf 9002893911361545863218) (lf 3342663) (lf 3342663))) (node (node (lf 12684992677) (lf 9298086866831360507980) (lf 12684992677) (lf 12684992677)) (node (lf 16174948557) (lf 675614712372756488) (lf 16174948557) (lf 16174948557)) (node (lf 139104664576181) (lf 9224110709665224228886) (lf 139104664576181) (lf 139104664576181)) (node (lf 3473791) (lf 8781596043866528170054) (lf 3473791) (lf 3473791)))) (node (node (node (lf 110512261243017) (lf 8043492070646436053020) (lf 110512261243017) (lf 110512261243017)) (node (lf 9076653869361651925142) (lf 90170758299662) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368537) (lf 8781541966586139164680) (lf 14564368537) (lf 14564368537)) (node (lf 1153060609606975676) (lf 1098987168514752538) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 100615985504407) (lf 8043618172535514284062) (lf 100615985504407) (lf 100615985504407)) (node (lf 17114325179) (lf 882795691481792545) (lf 17114325179) (lf 17114325179)) (node (lf 729121) (lf 1098986069003108364) (lf 729121) (lf 729121)) (node (lf 3490073) (lf 1098968476817391652) (lf 3490073) (lf 3490073))) (node (node (lf 99517413531813) (lf 9372080992216517935150) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512009) (lf 945864784204152902) (lf 13490512009) (lf 13490512009)) (node (lf 1648386740367253582) (lf 107759387836430) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3359063) (lf 8781596032871411892274) (lf 3359063) (lf 3359063))) (node (node (lf 7583703085) (lf 9150566958536455831630) (lf 7583703085) (lf 7583703085)) (node (lf 133055269994707) (lf 747672307484442632) (lf 133055269994707) (lf 133055269994707)) (node (lf 1684412239320891446) (lf 882787997585014806) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 6346391609265000529936) (lf 1126015363751493706) (lf 6346391609265000529936) (lf 6346391609265000529936)))) (node (node (node (lf 43433863667727) (lf 8043600157037493141532) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416622761) (lf 141303216979982) (lf 12416622761) (lf 12416622761)) (node (lf 1126021967399051474) (lf 1125974681821478920) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9445881521099734106334) (lf 1108019656671526938) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7969822190145161576584) (lf 8043735266125826129950) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2105535) (lf 882796797234806822) (lf 2105535) (lf 2105535)) (node (lf 9445732885817342951584) (lf 135247849947148) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3260711) (lf 7748515307749944885286) (lf 3260711) (lf 3260711))) (node (node (lf 126456052433063) (lf 8855364996966898057270) (lf 126456052433063) (lf 126456052433063)) (node (lf 120960239378628) (lf 141303216980042) (lf 120960239378628) (lf 120960239378628)) (node (lf 9372026984762366017742) (lf 137447141359630) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3408241) (lf 8781541999571487998020) (lf 3408241) (lf 3408241))) (node (node (lf 11289668611578937106450) (lf 10805583946) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 14564368581) (lf 675614715862499336) (lf 14564368581) (lf 14564368581)) (node (lf 9372058511608756486326) (lf 1071939182069121046) (lf 9372058511608756486326) (lf 9372058511608756486326)) (node (lf 7600878292670588829712) (lf 9076870056433054236754) (lf 7600878292670588829712) (lf 7600878292670588829712))))) (node (node (node (node (lf 2617319431) (lf 6862900447727854010392) (lf 2617319431) (lf 2617319431)) (node (lf 134702322573477) (lf 1125988426656464904) (lf 134702322573477) (lf 134702322573477)) (node (lf 122609976631447) (lf 738665112927502344) (lf 122609976631447) (lf 122609976631447)) (node (lf 1702428837122097210) (lf 882796790993436698) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1812127763) (lf 9298140883638609985564) (lf 1812127763) (lf 1812127763)) (node (lf 4094124061) (lf 1098966829831716886) (lf 4094124061) (lf 4094124061)) (node (lf 14832803997) (lf 7247970316) (lf 14832803997) (lf 14832803997)) (node (lf 3293443) (lf 9224173767756588924964) (lf 3293443) (lf 3293443))) (node (node (lf 1302559) (lf 8043699245025388494892) (lf 1302559) (lf 1302559)) (node (lf 11953868503918762827780) (lf 97867340005426) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15503777959) (lf 801730896981164046) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 1071947978162143270) (lf 3440961) (lf 3440961))) (node (node (lf 12550791341) (lf 8043708259921224646714) (lf 12550791341) (lf 12550791341)) (node (lf 5436465229) (lf 141303753916524) (lf 5436465229) (lf 5436465229)) (node (lf 16309182643) (lf 1098960780235325462) (lf 16309182643) (lf 16309182643)) (node (lf 3277179) (lf 9076870048736472842308) (lf 3277179) (lf 3277179)))) (node (node (node (lf 40134925950981) (lf 9372080980121890029592) (lf 40134925950981) (lf 40134925950981)) (node (lf 135802102669491) (lf 141301337702412) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973401625) (lf 9002812823478508863496) (lf 5973401625) (lf 5973401625)) (node (lf 9372076526007534436538) (lf 891820483057057818) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 17044108140551) (lf 6862999530218191224862) (lf 17044108140551) (lf 17044108140551)) (node (lf 16980091037) (lf 115459526115354) (lf 16980091037) (lf 16980091037)) (node (lf 17114587355) (lf 1098969576328445964) (lf 17114587355) (lf 17114587355)) (node (lf 3293455) (lf 945846087204814884) (lf 3293455) (lf 3293455))) (node (node (lf 270365) (lf 7600977388355065577518) (lf 270365) (lf 270365)) (node (lf 126458200129735) (lf 107759387836449) (lf 126458200129735) (lf 126458200129735)) (node (lf 8389533805) (lf 1107976775717404686) (lf 8389533805) (lf 8389533805)) (node (lf 3244363) (lf 7748524321546269409330) (lf 3244363) (lf 3244363))) (node (node (lf 61026049777679) (lf 9298140910026889052236) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 801715503818178568) (lf 1728595) (lf 1728595)) (node (lf 136905641074869) (lf 7231925400095752077334) (lf 136905641074869) (lf 136905641074869)) (node (lf 5829855753602429288464) (lf 1071965570348187718) (lf 5829855753602429288464) (lf 5829855753602429288464)))) (node (node (node (lf 109962438312073) (lf 9371657643955939688476) (lf 109962438312073) (lf 109962438312073)) (node (lf 3825655833) (lf 97867339808782) (lf 3825655833) (lf 3825655833)) (node (lf 1794139) (lf 945830694042025992) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 7248363546) (lf 2089087) (lf 2089087))) (node (node (lf 100066162573463) (lf 9371783745845017919518) (lf 100066162573463) (lf 100066162573463)) (node (lf 12819226783) (lf 1157533966891794468) (lf 12819226783) (lf 12819226783)) (node (lf 1827025) (lf 945864778902454284) (lf 1827025) (lf 1827025)) (node (lf 3277083) (lf 9076870031144286797860) (lf 3277083) (lf 3277083))) (node (node (lf 12081004709) (lf 8043708256622689763380) (lf 12081004709) (lf 12081004709)) (node (lf 13490495625) (lf 1157555959406379078) (lf 13490495625) (lf 13490495625)) (node (lf 140203907735787) (lf 1126007667169984526) (lf 140203907735787) (lf 140203907735787)) (node (lf 3408225) (lf 1071954575231909938) (lf 3408225) (lf 3408225))) (node (node (lf 11879702701) (lf 9372062995410194464846) (lf 11879702701) (lf 11879702701)) (node (lf 64327135158341) (lf 74771756859400) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204444672215) (lf 9224254824853300346902) (lf 140204444672215) (lf 140204444672215)) (node (lf 7600770206279531741200) (lf 137447141638218) (lf 7600770206279531741200) (lf 7600770206279531741200)))) (node (node (node (lf 9961593105864873598982) (lf 7600896313666168111132) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16711622825) (lf 141303753916430) (lf 16711622825) (lf 16711622825)) (node (lf 137453719216338) (lf 9076897037348888281096) (lf 137453719216338) (lf 137453719216338)) (node (lf 2105473) (lf 7231871364596804927524) (lf 2105473) (lf 2105473))) (node (node (lf 32437539397651) (lf 9298140884738121613342) (lf 32437539397651) (lf 32437539397651)) (node (lf 1515697) (lf 91270270238758) (lf 1515697) (lf 1515697)) (node (lf 16242262246) (lf 1108019656671526924) (lf 16242262246) (lf 16242262246)) (node (lf 3457321) (lf 9076680881059448520742) (lf 3457321) (lf 3457321))) (node (node (lf 10920724719606218145800) (lf 9150539923744552026166) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14765629636) (lf 135250735710282) (lf 14765629636) (lf 14765629636)) (node (lf 9372026984762097385646) (lf 1126015363751493646) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3506545) (lf 945863679390859332) (lf 3506545) (lf 3506545))) (node (node (lf 102816619602099) (lf 141296371073032) (lf 102816619602099) (lf 102816619602099)) (node (lf 9003002018649834406084) (lf 738665108095582216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13872528070710259515480) (lf 9003083047152732979222) (lf 13872528070710259515480) (lf 13872528070710259515480)) (node (lf 8043618164838932889616) (lf 9224480037820018114642) (lf 8043618164838932889616) (lf 8043618164838932889616)))))) (node (node (node (node (node (lf 155653) (lf 9371864802941729341456) (lf 1126034055449444460) (lf 155653)) (node (lf 133053390700723) (lf 801729253485199368) (lf 133053390700723) (lf 133053390700723)) (node (lf 65426781003847) (lf 74771756957704) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130745) (lf 801730896981164058) (lf 16712130745) (lf 16712130745))) (node (node (lf 26939175854089) (lf 9150422815860589019164) (lf 26939175854089) (lf 26939175854089)) (node (lf 67623924949019) (lf 801729254424723478) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241869853) (lf 4966170636) (lf 6241869853) (lf 6241869853)) (node (lf 2105599) (lf 9002758795676143108132) (lf 2105599) (lf 2105599))) (node (node (lf 50031738740763) (lf 8043618178033072422952) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105505) (lf 1157555957258895398) (lf 2105505) (lf 2105505)) (node (lf 958501) (lf 82468338319374) (lf 958501) (lf 958501)) (node (lf 3227955) (lf 8781541983078813581350) (lf 3227955) (lf 3227955))) (node (node (lf 11879653543) (lf 9371909859828724056118) (lf 11879653543) (lf 11879653543)) (node (lf 61028197556239) (lf 141301337915474) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175194321) (lf 1099009158747635726) (lf 16175194321) (lf 16175194321)) (node (lf 3309943) (lf 1126007667170033732) (lf 3309943) (lf 3309943)))) (node (node (node (lf 2617434119) (lf 6862945483724127797272) (lf 2617434119) (lf 2617434119)) (node (lf 16443220149) (lf 10804740108) (lf 16443220149) (lf 16443220149)) (node (lf 135804653068439) (lf 6567788562548890320904) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204578857147) (lf 1098969576328445978) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 5570453523) (lf 6862963501421172195358) (lf 5570453523) (lf 5570453523)) (node (lf 8389107757) (lf 1157562553255018518) (lf 8389107757) (lf 8389107757)) (node (lf 6376087631) (lf 891802890870751244) (lf 6376087631) (lf 6376087631)) (node (lf 3449251) (lf 8781532974780047196196) (lf 3449251) (lf 3449251))) (node (node (lf 52231030431771) (lf 8855419034664868462636) (lf 52231030431771) (lf 52231030431771)) (node (lf 14228750533) (lf 1157555958064201778) (lf 14228750533) (lf 14228750533)) (node (lf 16712081577) (lf 90167201529870) (lf 16712081577) (lf 16712081577)) (node (lf 3178821) (lf 9076897053841562697766) (lf 3178821) (lf 3178821))) (node (node (lf 15772115119) (lf 9150566947541339553850) (lf 15772115119) (lf 15772115119)) (node (lf 5436416017) (lf 1126030759531855982) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867061) (lf 7305649325995941199894) (lf 68727597867061) (lf 68727597867061)) (node (lf 3441021) (lf 945864778902487110) (lf 3441021) (lf 3441021)))) (node (node (node (lf 79790579942186610048679940) (lf 6715326497336932417564) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 135801968418983) (lf 141303753916428) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901657) (lf 8781532959386884407304) (lf 8120901657) (lf 8120901657)) (node (lf 68727329366109) (lf 1098986069003108378) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 30238650327059) (lf 8043600158137004769310) (lf 30238650327059) (lf 30238650327059)) (node (lf 4228309023) (lf 141303216979994) (lf 4228309023) (lf 4228309023)) (node (lf 17114587343) (lf 1071954575231434764) (lf 17114587343) (lf 17114587343)) (node (lf 3211543) (lf 1125990074983989284) (lf 3211543) (lf 3211543))) (node (node (lf 1319065) (lf 9150512897748741242926) (lf 1319065) (lf 1319065)) (node (lf 114912455614661) (lf 1098986072023400516) (lf 114912455614661) (lf 114912455614661)) (node (lf 8389501005) (lf 97863783038990) (lf 8389501005) (lf 8389501005)) (node (lf 3227987) (lf 945853783786209330) (lf 3227987) (lf 3227987))) (node (node (lf 12819226791) (lf 9372081008709192351820) (lf 12819226791) (lf 12819226791)) (node (lf 1522266157712302098) (lf 74774038544392) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 1135041812513849524) (lf 8781451902290172985366) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 5829873768000938803216) (lf 9076870049835984470086) (lf 5829873768000938803216) (lf 5829873768000938803216)))) (node (node (node (lf 42334217707533) (lf 6715398554930970476572) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825541145) (lf 141300532297742) (lf 3825541145) (lf 3825541145)) (node (lf 67626341195803) (lf 1125974681821200392) (lf 67626341195803) (lf 67626341195803)) (node (lf 115457138711704186634616894) (lf 1108000964973576218) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1253401) (lf 8043699237328807100446) (lf 1253401) (lf 1253401)) (node (lf 516145) (lf 141298250907684) (lf 516145) (lf 516145)) (node (lf 2105565) (lf 7248363532) (lf 2105565) (lf 2105565)) (node (lf 3490077) (lf 7231925408891845099558) (lf 3490077) (lf 3490077))) (node (node (lf 1324087979945549830) (lf 9371846809433940754486) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 181425459003467) (lf 1157562556476244038) (lf 181425459003467) (lf 181425459003467)) (node (lf 140203907735727) (lf 1107994367903711246) (lf 140203907735727) (lf 140203907735727)) (node (lf 3539297) (lf 9076870038840868192306) (lf 3539297) (lf 3539297))) (node (node (lf 11879686289) (lf 9372081014206750490710) (lf 11879686289) (lf 11879686289)) (node (lf 14564368595) (lf 1107960283042791432) (lf 14564368595) (lf 14564368595)) (node (lf 140204310323383) (lf 82470620446742) (lf 140204310323383) (lf 140204310323383)) (node (lf 7379472327789397770256) (lf 1126034055449444426) (lf 7379472327789397770256) (lf 7379472327789397770256))))) (node (node (node (node (lf 2483101701) (lf 9372026932528314974224) (lf 2483101701) (lf 2483101701)) (node (lf 64324987412517) (lf 88519813447688) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215151126) (lf 1125974681820807176) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827377979483) (lf 945846087204503578) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 82209907429036952849055752) (lf 8043681221830785957916) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16845873339) (lf 1157533965952270358) (lf 16845873339) (lf 16845873339)) (node (lf 8389369885) (lf 882787994900283404) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 7305712384087305895972) (lf 3162371) (lf 3162371))) (node (node (lf 10404369013426501148690) (lf 8855220876281263800364) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 5167980613) (lf 1157560355305472038) (lf 5167980613) (lf 5167980613)) (node (lf 1892551) (lf 97859890528270) (lf 1892551) (lf 1892551)) (node (lf 3391797) (lf 91266713468966) (lf 3391797) (lf 3391797))) (node (node (lf 97318121808009) (lf 9150666024534118629430) (lf 97318121808009) (lf 97318121808009)) (node (lf 1071978771065200838) (lf 1108000967859552338) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 16443662547) (lf 1126034055449444366) (lf 16443662547) (lf 16443662547)) (node (lf 3449251) (lf 9076743947946906239044) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13745036271623) (lf 7600878297068635340824) (lf 13745036271623) (lf 13745036271623)) (node (lf 30239992635415) (lf 97867339808780) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571222) (lf 9002758780282980319240) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 138005018534075) (lf 97861501337626) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 14228357272) (lf 7379481342685233922078) (lf 14228357272) (lf 14228357272)) (node (lf 12685107357) (lf 97867339808794) (lf 12685107357) (lf 12685107357)) (node (lf 8523604055) (lf 1071946878649925644) (lf 8523604055) (lf 8523604055)) (node (lf 3178761) (lf 891802891139465252) (lf 3178761) (lf 3178761))) (node (node (lf 104464343359638) (lf 7600869301964008489006) (lf 104464343359638) (lf 104464343359638)) (node (lf 1468220762757857351) (lf 1157562555134066738) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 136355549855912) (lf 1125990074983677966) (lf 136355549855912) (lf 136355549855912)) (node (lf 3227975) (lf 7748515314347014651954) (lf 3227975) (lf 3227975))) (node (node (lf 1417261) (lf 9372026963314640552008) (lf 1417261) (lf 1417261)) (node (lf 16174948559) (lf 1126035157578367094) (lf 16174948559) (lf 16174948559)) (node (lf 68727329169461) (lf 8781388851895389683734) (lf 68727329169461) (lf 68727329169461)) (node (lf 3359103) (lf 1107994367903744070) (lf 3359103) (lf 3359103)))) (node (node (node (lf 92919001391241) (lf 7600770212876601507868) (lf 92919001391241) (lf 92919001391241)) (node (lf 135801968320663) (lf 141297310679054) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384921) (lf 891787497976676360) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792886373586534460) (lf 945864778902454298) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 84022336846697872777953286) (lf 7600896314765679738910) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819325111) (lf 137449758998554) (lf 12819325111) (lf 12819325111)) (node (lf 778321) (lf 945863679390810124) (lf 778321) (lf 778321)) (node (lf 3408153) (lf 9076743930354720194596) (lf 3408153) (lf 3408153))) (node (node (lf 3557105701) (lf 9371927869829187059758) (lf 3557105701) (lf 3557105701)) (node (lf 14027399367) (lf 1157562556342026308) (lf 14027399367) (lf 14027399367)) (node (lf 69826572574767) (lf 891820483057057806) (lf 69826572574767) (lf 69826572574767)) (node (lf 3391829) (lf 1107983372787466290) (lf 3391829) (lf 3391829))) (node (node (lf 1071961176731410598) (lf 9298122896727891165262) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 133605361377491) (lf 1125974681820692488) (lf 133605361377491) (lf 133605361377491)) (node (lf 69827109511223) (lf 7305793441184017317910) (lf 69827109511223) (lf 69827109511223)) (node (lf 7600761199080276983824) (lf 1071972167417741386) (lf 7600761199080276983824) (lf 7600761199080276983824)))) (node (node (node (lf 25840603766799) (lf 6863008536317934354460) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639145) (lf 10805411854) (lf 12416639145) (lf 12416639145)) (node (lf 67626072629275) (lf 1071931485487726600) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578824383) (lf 137447141638170) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10268893321) (lf 9150512888952648220702) (lf 10268893321) (lf 10268893321)) (node (lf 1564857) (lf 1125990077601628196) (lf 1564857) (lf 1564857)) (node (lf 1777825) (lf 115455969345548) (lf 1777825) (lf 1777825)) (node (lf 3162407) (lf 9002812839971183280166) (lf 3162407) (lf 3162407))) (node (node (lf 1035927981531660455) (lf 9371864823832450269238) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 42336231399437) (lf 17247862858) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773452495) (lf 130849266286606) (lf 140203773452495) (lf 140203773452495)) (node (lf 3285391) (lf 891820483325509700) (lf 3285391) (lf 3285391))) (node (node (lf 16174686353) (lf 9372081028500401651824) (lf 16174686353) (lf 16174686353)) (node (lf 134704470319301) (lf 6567716504954852261896) (lf 134704470319301) (lf 134704470319301)) (node (lf 9372063017957968232630) (lf 1125982378402594838) (lf 9372063017957968232630) (lf 9372063017957968232630)) (node (lf 8043564121643404345360) (lf 1108000964973789266) (lf 8043564121643404345360) (lf 8043564121643404345360))))) (node (node (node (node (lf 4630814725) (lf 6862891440528599253016) (lf 4630814725) (lf 4630814725)) (node (lf 12685058227) (lf 1157555955245629448) (lf 12685058227) (lf 12685058227)) (node (lf 119311441748119) (lf 7305649318299359805448) (lf 119311441748119) (lf 119311441748119)) (node (lf 1702429936701104218) (lf 1107975676205760538) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 114361021759633) (lf 8043744272225569259548) (lf 114361021759633) (lf 114361021759633)) (node (lf 16845856947) (lf 88520753250326) (lf 16845856947) (lf 16845856947)) (node (lf 14832853149) (lf 91262015455244) (lf 14832853149) (lf 14832853149)) (node (lf 3252619) (lf 8781451909986754379812) (lf 3252619) (lf 3252619))) (node (node (lf 10478164998020239958042) (lf 8043618180232095678508) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 5704884293) (lf 1157532868319674418) (lf 5704884293) (lf 5704884293)) (node (lf 16040911015) (lf 134148203429902) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 1125991174495617062) (lf 3350935) (lf 3350935))) (node (node (lf 11342749833) (lf 8043681238323460374586) (lf 11342749833) (lf 11342749833)) (node (lf 1071978771065200838) (lf 141303216980076) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 16577880243) (lf 882787994900316182) (lf 16577880243) (lf 16577880243)) (node (lf 3187075) (lf 1107993268392394820) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13745036271621) (lf 7896134288639582126104) (lf 13745036271621) (lf 13745036271621)) (node (lf 93696104730989123407855638) (lf 108862456250380) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401685) (lf 7305712368694143107080) (lf 5973401685) (lf 5973401685)) (node (lf 9372081034555501002938) (lf 1098976173398310938) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1237015) (lf 8043564129339985739806) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 108862456250394) (lf 16980091061) (lf 16980091061)) (node (lf 8523603999) (lf 882796790993436684) (lf 8523603999) (lf 8523603999)) (node (lf 3244301) (lf 9002902910864219226148) (lf 3244301) (lf 3244301))) (node (node (lf 999903581619609750) (lf 9297996778346138517550) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 118211393167559) (lf 141300398112836) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846282987) (lf 91266713174030) (lf 16846282987) (lf 16846282987)) (node (lf 3457353) (lf 9076680887656518287410) (lf 3457353) (lf 3457353))) (node (node (lf 103365905588388) (lf 8043735291414593568844) (lf 103365905588388) (lf 103365905588388)) (node (lf 14027432081) (lf 74768535617544) (lf 14027432081) (lf 14027432081)) (node (lf 134706483601589) (lf 7231871356900223533078) (lf 134706483601589) (lf 134706483601589)) (node (lf 3506559) (lf 9002956972751445442630) (lf 3506559) (lf 3506559)))) (node (node (node (lf 92369178460297) (lf 8855148809891132719132) (lf 92369178460297) (lf 92369178460297)) (node (lf 9076626847213796245654) (lf 141298250317838) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885001) (lf 9002902895471056437256) (lf 16711885001) (lf 16711885001)) (node (lf 9445872513900345000124) (lf 1107994367903711258) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118208171548823) (lf 8855274911780210950174) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819292335) (lf 882795697723179044) (lf 12819292335) (lf 12819292335)) (node (lf 106390194915959185433296928) (lf 1107993268392067084) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522841) (lf 1107975676206350372) (lf 3522841) (lf 3522841))) (node (node (lf 98967590600869) (lf 9371765743541136310324) (lf 98967590600869) (lf 98967590600869)) (node (lf 14027399365) (lf 1157540566243360838) (lf 14027399365) (lf 14027399365)) (node (lf 1648379043718479918) (lf 1071964470836232206) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3424599) (lf 9002956961756329164850) (lf 3424599) (lf 3424599))) (node (node (lf 3288670225) (lf 9298140911126400680014) (lf 3288670225) (lf 3288670225)) (node (lf 133055538430163) (lf 801715503818194952) (lf 133055538430163) (lf 133055538430163)) (node (lf 1684415537855774774) (lf 8781532967083465801750) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 6862900443329807499280) (lf 130849266565194) (lf 6862900443329807499280) (lf 6862900443329807499280)))) (node (node (node (lf 9961448981879765196806) (lf 9371765730346996776988) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 12416622745) (lf 134151224066062) (lf 12416622745) (lf 12416622745)) (node (lf 122060556427474) (lf 9003083039456151584776) (lf 122060556427474) (lf 122060556427474)) (node (lf 9445881521099733975230) (lf 1126034055449444378) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 17044376608787) (lf 8043744273325080887326) (lf 17044376608787) (lf 17044376608787)) (node (lf 1548473) (lf 1157532867514368038) (lf 1548473) (lf 1548473)) (node (lf 1925351) (lf 137447141638156) (lf 1925351) (lf 1925351)) (node (lf 3309863) (lf 882796793678037030) (lf 3309863) (lf 3309863))) (node (node (lf 1384489) (lf 9150512902146787754038) (lf 1384489) (lf 1384489)) (node (lf 120960239378628) (lf 134148203823137) (lf 120960239378628) (lf 120960239378628)) (node (lf 9372026984762366017710) (lf 115455969345550) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3441009) (lf 9002902928456405270596) (lf 3441009) (lf 3441009))) (node (node (lf 1378131176279400466) (lf 17247862817) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 16443449557) (lf 675614718144200712) (lf 16443449557) (lf 16443449557)) (node (lf 2039929) (lf 1098960780235997206) (lf 2039929) (lf 2039929)) (node (lf 7896026197850478526480) (lf 9224444009022999085138) (lf 7896026197850478526480) (lf 7896026197850478526480))))) (node (node (node (node (lf 4764803079) (lf 7526983234382605828120) (lf 4764803079) (lf 4764803079)) (node (lf 16443154611) (lf 1157562552315494408) (lf 16443154611) (lf 16443154611)) (node (lf 135804116164807) (lf 8781388844198808289288) (lf 135804116164807) (lf 135804116164807)) (node (lf 1702429936633724986) (lf 891803990382395418) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 3422740499) (lf 9371927859933582409756) (lf 3422740499) (lf 3422740499)) (node (lf 8389107771) (lf 1157559254720086038) (lf 8389107771) (lf 8389107771)) (node (lf 16980353229) (lf 134148203429900) (lf 16980353229) (lf 16980353229)) (node (lf 3318163) (lf 7305793448880598712356) (lf 3318163) (lf 3318163))) (node (node (lf 17044242358287) (lf 9371864818334892130348) (lf 17044242358287) (lf 17044242358287)) (node (lf 117111747322053) (lf 945853789087875122) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175128777) (lf 882795691481792526) (lf 16175128777) (lf 16175128777)) (node (lf 3473729) (lf 1098969576329019430) (lf 3473729) (lf 3473729))) (node (node (lf 1433773) (lf 9298086856935755857978) (lf 1433773) (lf 1433773)) (node (lf 5436465169) (lf 137449758998636) (lf 5436465169) (lf 5436465169)) (node (lf 9224480056519836713138) (lf 1107967979624284182) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3309947) (lf 9224444001326417690692) (lf 3309947) (lf 3309947)))) (node (node (node (lf 22541666230281) (lf 6198817663272125448220) (lf 22541666230281) (lf 22541666230281)) (node (lf 101717107859607) (lf 17247862796) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901717) (lf 7305793433487435923464) (lf 8120901717) (lf 8120901717)) (node (lf 2072701) (lf 107757106135066) (lf 2072701) (lf 2072701))) (node (node (lf 30238650343447) (lf 8043591150937750011934) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228341815) (lf 141301337702426) (lf 4228341815) (lf 4228341815)) (node (lf 14967070879) (lf 1107976775717404684) (lf 14967070879) (lf 14967070879)) (node (lf 3440913) (lf 90167201841188) (lf 3440913) (lf 3440913))) (node (node (lf 270361) (lf 8043699246124900122670) (lf 270361) (lf 270361)) (node (lf 126458200178887) (lf 107762944933956) (lf 126458200178887) (lf 126458200178887)) (node (lf 7584194637) (lf 882803388063301646) (lf 7584194637) (lf 7584194637)) (node (lf 3260747) (lf 891810590002561074) (lf 3260747) (lf 3260747))) (node (node (lf 11142328850567662002190) (lf 9371927886321861476428) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 50033618231379) (lf 882780298318807048) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664330421) (lf 7305712376390724501526) (lf 139104664330421) (lf 139104664330421)) (node (lf 6198790635077291409424) (lf 1098987168515063878) (lf 6198790635077291409424) (lf 6198790635077291409424)))) (node (node (node (lf 900812294652559497) (lf 6862945485923151052828) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8120639543) (lf 141299189956622) (lf 8120639543) (lf 8120639543)) (node (lf 51133398212635) (lf 74774039052296) (lf 51133398212635) (lf 51133398212635)) (node (lf 69827243729007) (lf 134148203823130) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 117658348617879) (lf 7600959365160463040542) (lf 117658348617879) (lf 117658348617879)) (node (lf 17114325167) (lf 90170758610980) (lf 17114325167) (lf 17114325167)) (node (lf 2105567) (lf 108858899480588) (lf 2105567) (lf 2105567)) (node (lf 3293467) (lf 9224443983734231646244) (lf 3293467) (lf 3293467))) (node (node (lf 1368103) (lf 9298086853637220974644) (lf 1368103) (lf 1368103)) (node (lf 14027399305) (lf 1157559257941311558) (lf 14027399305) (lf 14027399305)) (node (lf 132507192090831) (lf 108856617779214) (lf 132507192090831) (lf 132507192090831)) (node (lf 3440993) (lf 1098976173398786098) (lf 3440993) (lf 3440993))) (node (node (lf 11879702697) (lf 9372081009808703979598) (lf 11879702697) (lf 11879702697)) (node (lf 12544308438262711230546) (lf 945830694041534472) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140204444672183) (lf 891795194558070806) (lf 140204444672183) (lf 140204444672183)) (node (lf 7895918111459421437968) (lf 1099009158747635786) (lf 7895918111459421437968) (lf 7895918111459421437968)))) (node (node (node (lf 1187857) (lf 7822257242551085383708) (lf 1187857) (lf 1187857)) (node (lf 16711622809) (lf 137449758998542) (lf 16711622809) (lf 16711622809)) (node (lf 137453853434066) (lf 9224470989938833129480) (lf 137453853434066) (lf 137453853434066)) (node (lf 1056895) (lf 7305658340891777351716) (lf 1056895) (lf 1056895))) (node (node (lf 50029725442067) (lf 9371927861033094037534) (lf 50029725442067) (lf 50029725442067)) (node (lf 1515681) (lf 141298384846886) (lf 1515681) (lf 1515681)) (node (lf 958573) (lf 1126034055449444364) (lf 958573) (lf 958573)) (node (lf 3506473) (lf 9224254833649393369126) (lf 3506473) (lf 3506473))) (node (node (lf 10920724719606218129416) (lf 9371900852629469298742) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 120960239378628) (lf 141303753916490) (lf 120960239378628) (lf 120960239378628)) (node (lf 9372022478413690945710) (lf 130849266565134) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3539313) (lf 107759387885636) (lf 3539313) (lf 3539313))) (node (node (lf 133602945179827) (lf 88519812956168) (lf 133602945179827) (lf 133602945179827)) (node (lf 1761367) (lf 747672307484540936) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950812216) (lf 9076870023447705403414) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 7527172381168909221904) (lf 1099009158747635820) (lf 7527172381168909221904) (lf 7527172381168909221904)))))) (node (node (node (node (node (lf 155655) (lf 8043708236831480463376) (lf 1126035154961088620) (lf 155655)) (node (lf 1482805) (lf 882794046778015752) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 74774038659080) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114361) (lf 882795691481792538) (lf 16712114361) (lf 16712114361))) (node (node (lf 44531361898505) (lf 9297996768450533867548) (lf 44531361898505) (lf 44531361898505)) (node (lf 11585104751533025091634) (lf 1157522970835828758) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6241820749) (lf 7247872012) (lf 6241820749) (lf 6241820749)) (node (lf 2105597) (lf 9076545771971115532324) (lf 2105597) (lf 2105597))) (node (node (lf 50031738707987) (lf 9372026945722454507560) (lf 50031738707987) (lf 50031738707987)) (node (lf 9445588753034933305504) (lf 1098969579348983846) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 565285) (lf 82470620020750) (lf 565285) (lf 565285)) (node (lf 3277107) (lf 9002902911963730853926) (lf 3277107) (lf 3277107))) (node (node (lf 101716168335497) (lf 9150566945342316298294) (lf 101716168335497) (lf 101716168335497)) (node (lf 61028197523471) (lf 1157555960211685458) (lf 61028197523471) (lf 61028197523471)) (node (lf 1153054011731607728) (lf 1108016358136594446) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3375481) (lf 945863681135755332) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4764917767) (lf 8043537104443686584344) (lf 4764917767) (lf 4764917767)) (node (lf 16443154597) (lf 17247191052) (lf 16443154597) (lf 16443154597)) (node (lf 135804116066455) (lf 7231871349203642138632) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204578791643) (lf 1107976775717404698) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 14295670937) (lf 7527046288075924013086) (lf 14295670937) (lf 14295670937)) (node (lf 8389107741) (lf 90170758299674) (lf 8389107741) (lf 8389107741)) (node (lf 8523604059) (lf 90164919828492) (lf 8523604059) (lf 8523604059)) (node (lf 3482023) (lf 9002893903664964468772) (lf 3482023) (lf 3482023))) (node (node (lf 52231030431767) (lf 9298140892434703007788) (lf 52231030431767) (lf 52231030431767)) (node (lf 1630279) (lf 1157559256599134258) (lf 1630279) (lf 1630279)) (node (lf 16174882985) (lf 1071946878649925646) (lf 16174882985) (lf 16174882985)) (node (lf 3342661) (lf 9224471006431507546150) (lf 3342661) (lf 3342661))) (node (node (lf 1925295) (lf 9298140900131284402234) (lf 1925295) (lf 1925295)) (node (lf 7583965201) (lf 1157562559160598638) (lf 7583965201) (lf 7583965201)) (node (lf 8121131093) (lf 738672807227195414) (lf 8121131093) (lf 8121131093)) (node (lf 3473789) (lf 108858899513414) (lf 3473789) (lf 3473789)))) (node (node (node (lf 79791760533807327459983364) (lf 6862900449926877265948) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 135801968418967) (lf 137449758998540) (lf 135801968418967) (lf 135801968418967)) (node (lf 14564384981) (lf 9002893888271801679880) (lf 14564384981) (lf 14564384981)) (node (lf 68727329366077) (lf 1107993268392067098) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 47830836371475) (lf 9371765731446508404766) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228243487) (lf 134151224066074) (lf 4228243487) (lf 4228243487)) (node (lf 14966972575) (lf 1107983372787269644) (lf 14966972575) (lf 14966972575)) (node (lf 3277079) (lf 945846088949710884) (lf 3277079) (lf 3277079))) (node (node (lf 1319057) (lf 9298086850338686091310) (lf 1319057) (lf 1319057)) (node (lf 119310502125765) (lf 1157559257807093828) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792233005) (lf 1071954575231434766) (lf 68726792233005) (lf 68726792233005)) (node (lf 3277139) (lf 97863783235634) (lf 3277139) (lf 3277139))) (node (node (lf 16040452263) (lf 8043744299713359953998) (lf 16040452263) (lf 16040452263)) (node (lf 1522266157846519826) (lf 1071931485486940168) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 1135043461982617780) (lf 9002812831175090257942) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 6198808649475800924176) (lf 9076897071433748742214) (lf 6198808649475800924176) (lf 6198808649475800924176)))) (node (node (node (lf 42334217805837) (lf 6862972507520915324956) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639529) (lf 10805133326) (lf 8120639529) (lf 8120639529)) (node (lf 67626072694859) (lf 945830695786921992) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138711704186097745982) (lf 130849266565146) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10330573028833030774806) (lf 7896134291938117009438) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 466993) (lf 1157555957124677668) (lf 466993) (lf 466993)) (node (lf 1810593) (lf 130849266286604) (lf 1810593) (lf 1810593)) (node (lf 3359007) (lf 7305712385186817523750) (lf 3359007) (lf 3359007))) (node (node (lf 1324087980348203014) (lf 7600977392753112088630) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 181425459019851) (lf 115459526115402) (lf 181425459019851) (lf 181425459019851)) (node (lf 132507191861423) (lf 1126008766681628686) (lf 132507191861423) (lf 132507191861423)) (node (lf 3211631) (lf 9224443991430813040690) (lf 3211631) (lf 3211631))) (node (node (lf 16174686381) (lf 9298239996915272777818) (lf 16174686381) (lf 16174686381)) (node (lf 121510330785989) (lf 1125974681820708872) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204310192311) (lf 1071939182068842518) (lf 140204310192311) (lf 140204310192311)) (node (lf 7379481334988652527632) (lf 1126035154961088586) (lf 7379481334988652527632) (lf 7379481334988652527632))))) (node (node (node (node (lf 4630585349) (lf 9372080975723843518480) (lf 4630585349) (lf 4630585349)) (node (lf 11363716799950966136868) (lf 945844441561317384) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 103367511432038939215052822) (lf 6125057697579801018376) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827377979451) (lf 90167201529882) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 114910844559497) (lf 7600977378459460927516) (lf 114910844559497) (lf 114910844559497)) (node (lf 12819325107) (lf 88520752971798) (lf 12819325107) (lf 12819325107)) (node (lf 14832853205) (lf 82468338319372) (lf 14832853205) (lf 14832853205)) (node (lf 3195139) (lf 801730898591891492) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 9297942734051098345516) (lf 1286173) (lf 1286173)) (node (lf 42336097181701) (lf 1125991177113255974) (lf 42336097181701) (lf 42336097181701)) (node (lf 1892519) (lf 107756703137806) (lf 1892519) (lf 1892519)) (node (lf 3424565) (lf 1071947978161864742) (lf 3424565) (lf 3424565))) (node (node (lf 11879653541) (lf 9372026953419035902006) (lf 11879653541) (lf 11879653541)) (node (lf 122059751022790) (lf 1157560358258262098) (lf 122059751022790) (lf 122059751022790)) (node (lf 16443662515) (lf 1126035154961088526) (lf 16443662515) (lf 16443662515)) (node (lf 3473785) (lf 9224317900536851087428) (lf 3473785) (lf 3473785)))) (node (node (node (lf 40133315338247) (lf 9371765728147973521432) (lf 40133315338247) (lf 40133315338247)) (node (lf 65424633258023) (lf 141299189956620) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076770979996205891734) (lf 9076545756577952743432) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 138004481663163) (lf 945853783786012698) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 14228553880) (lf 7527055295275178770462) (lf 14228553880) (lf 14228553880)) (node (lf 16980091067) (lf 141299189956634) (lf 16980091067) (lf 16980091067)) (node (lf 6376054815) (lf 1098968476816801804) (lf 6376054815) (lf 6376054815)) (node (lf 3211529) (lf 7748524313849688014884) (lf 3211529) (lf 3211529))) (node (node (lf 122056529404054) (lf 7600878309163263246382) (lf 122056529404054) (lf 122056529404054)) (node (lf 1468216364308684806) (lf 891820489163980868) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 131956832010408) (lf 882796790993436686) (lf 131956832010408) (lf 131956832010408)) (node (lf 3260743) (lf 882803390747803698) (lf 3260743) (lf 3260743))) (node (node (lf 59926403915789) (lf 8043708269816829296716) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448465) (lf 1157562559697469558) (lf 14027448465) (lf 14027448465)) (node (lf 7852433461) (lf 9002749780780306956310) (lf 7852433461) (lf 7852433461)) (node (lf 3383707) (lf 1126008766681661510) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110511187435657) (lf 7822131141761518780444) (lf 110511187435657) (lf 110511187435657)) (node (lf 7010591510958326464662) (lf 10804740110) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368585) (lf 7748524298456525225992) (lf 14564368585) (lf 14564368585)) (node (lf 139105067245789) (lf 108858899480602) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 84023517438318590189256710) (lf 7822257243650597011486) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819325103) (lf 141304022384666) (lf 12819325103) (lf 12819325103)) (node (lf 761945) (lf 107759387836428) (lf 761945) (lf 761945)) (node (lf 3424537) (lf 9224317882944665042980) (lf 3424537) (lf 3424537))) (node (node (lf 2751766533) (lf 9298239972726016966702) (lf 2751766533) (lf 2751766533)) (node (lf 114912455614601) (lf 108862456283206) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856700463) (lf 107757106135054) (lf 62129856700463) (lf 62129856700463)) (node (lf 3424597) (lf 1125997771565383730) (lf 3424597) (lf 3424597))) (node (node (lf 3288719377) (lf 9371909873022863589454) (lf 3288719377) (lf 3288719377)) (node (lf 1089990970954121427) (lf 675614712372772872) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 66528440148023) (lf 882787995303313430) (lf 66528440148023) (lf 66528440148023)) (node (lf 8043483056850111528976) (lf 1098993765584617546) (lf 8043483056850111528976) (lf 8043483056850111528976)))) (node (node (node (lf 43432789811215) (lf 7600878299267658596380) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639129) (lf 17247862798) (lf 12416639129) (lf 12416639129)) (node (lf 138003542139091) (lf 1098953083654602760) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578693311) (lf 1099009158747635738) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 12416393353) (lf 9298086841542593069086) (lf 12416393353) (lf 12416393353)) (node (lf 1564849) (lf 1157562554194542628) (lf 1564849) (lf 1564849)) (node (lf 2105553) (lf 1098993765584617484) (lf 2105553) (lf 2105553)) (node (lf 3211559) (lf 7305793449980110340134) (lf 3211559) (lf 3211559))) (node (node (lf 126455515512999) (lf 7896134305132256542774) (lf 126455515512999) (lf 126455515512999)) (node (lf 59928551710733) (lf 130849266286625) (lf 59928551710733) (lf 59928551710733)) (node (lf 140203773452463) (lf 134148203823118) (lf 140203773452463) (lf 140203773452463)) (node (lf 3309935) (lf 7748524331441874059332) (lf 3309935) (lf 3309935))) (node (node (lf 1466419) (lf 9372081032898448162936) (lf 1466419) (lf 1466419)) (node (lf 14295916741) (lf 7231799291609604079624) (lf 14295916741) (lf 14295916741)) (node (lf 9150697582724241866934) (lf 945838392368316438) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 8855220860888101011472) (lf 1126015363751706706) (lf 8855220860888101011472) (lf 8855220860888101011472))))) (node (node (node (node (lf 1006706695) (lf 8043483061248158040088) (lf 1006706695) (lf 1006706695)) (node (lf 134702859460787) (lf 1157559253780561928) (lf 134702859460787) (lf 134702859460787)) (node (lf 122609976631495) (lf 738665110645800968) (lf 122609976631495) (lf 122609976631495)) (node (lf 1702429936701104186) (lf 1125990074983677978) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 936845490254913672) (lf 8855419025868775440412) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 1126004373065261234) (lf 1071945232067444758) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14832804045) (lf 107756703137804) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 9002812838871671652388) (lf 3260675) (lf 3260675))) (node (node (lf 10478164998020239958028) (lf 7527172396562072010796) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 5167947781) (lf 891810593559330866) (lf 5167947781) (lf 5167947781)) (node (lf 16577781959) (lf 135247849275406) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 945847188461338662) (lf 3375425) (lf 3375425))) (node (node (lf 11879653513) (lf 8043699252721969889338) (lf 11879653513) (lf 11879653513)) (node (lf 130856783569094) (lf 134151224066156) (lf 130856783569094) (lf 130856783569094)) (node (lf 16846315731) (lf 82468338352150) (lf 16846315731) (lf 16846315731)) (node (lf 3219847) (lf 1126007667170312260) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40133315338245) (lf 8043744270026546003992) (lf 40133315338245) (lf 40133315338245)) (node (lf 101717107957927) (lf 10805133324) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401673) (lf 801715505429102600) (lf 5973401673) (lf 5973401673)) (node (lf 9372081034554964132026) (lf 1107983372787269658) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 17044108140563) (lf 8855220868584682405918) (lf 17044108140563) (lf 17044108140563)) (node (lf 12684992669) (lf 10805133338) (lf 12684992669) (lf 12684992669)) (node (lf 14967070935) (lf 945847186716147724) (lf 14967070935) (lf 14967070935)) (node (lf 3211535) (lf 9076689887159191650340) (lf 3211535) (lf 3211535))) (node (node (lf 1318945) (lf 9371783754641110941742) (lf 1318945) (lf 1318945)) (node (lf 1035945575865450695) (lf 945863684692525124) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1958123) (lf 1071947978161569806) (lf 1958123) (lf 1958123)) (node (lf 3539273) (lf 9224254840246463135794) (lf 3539273) (lf 3539273))) (node (node (lf 1433647) (lf 9371900864724097204300) (lf 1433647) (lf 1433647)) (node (lf 14027399313) (lf 738665108095467528) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028053) (lf 747680006481952790) (lf 139104933028053) (lf 139104933028053)) (node (lf 3539327) (lf 9076743949046417866822) (lf 3539327) (lf 3539327)))) (node (node (node (lf 109961364504713) (lf 9150296715071022415900) (lf 109961364504713) (lf 109961364504713)) (node (lf 9076653869361651826838) (lf 91270269943822) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564270233) (lf 9076689871766028861448) (lf 14564270233) (lf 14564270233)) (node (lf 1153060609606779068) (lf 1126008766681628698) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 118209782161559) (lf 9150422816960100646942) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819292319) (lf 1157532867380150308) (lf 12819292319) (lf 12819292319)) (node (lf 1827037) (lf 1126007667169984524) (lf 1827037) (lf 1827037)) (node (lf 3195163) (lf 1125990074984267812) (lf 3195163) (lf 3195163))) (node (node (lf 11544101029) (lf 8043618184630142189620) (lf 11544101029) (lf 11544101029)) (node (lf 14564270277) (lf 141300532609094) (lf 14564270277) (lf 14564270277)) (node (lf 13503584177088541343790) (lf 1098986069003108366) (lf 13503584177088541343790) (lf 13503584177088541343790)) (node (lf 3318163) (lf 9076743938051301589042) (lf 3318163) (lf 3318163))) (node (node (lf 7583703081) (lf 9371927887421373104206) (lf 7583703081) (lf 7583703081)) (node (lf 133055538446547) (lf 882780298318823432) (lf 133055538446547) (lf 133055538446547)) (node (lf 140204444672243) (lf 9002893895968383074326) (lf 140204444672243) (lf 140204444672243)) (node (lf 7379409277394614468624) (lf 134148204101706) (lf 7379409277394614468624) (lf 7379409277394614468624)))) (node (node (node (lf 9961593097067841052678) (lf 7379535384781250838556) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 16711622837) (lf 141303619682318) (lf 16711622837) (lf 16711622837)) (node (lf 1126021967399051474) (lf 9076870015751124008968) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9445881521099197104318) (lf 1126035154961088538) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 32437673631771) (lf 8855419026968287068190) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548449) (lf 891803996489564198) (lf 1548449) (lf 1548449)) (node (lf 1990887) (lf 1099009158747635724) (lf 1990887) (lf 1990887)) (node (lf 3326247) (lf 8781532975879558823974) (lf 3326247) (lf 3326247))) (node (node (lf 26940786663461) (lf 9298086854736732602422) (lf 26940786663461) (lf 26940786663461)) (node (lf 13960323268) (lf 134151224066122) (lf 13960323268) (lf 13960323268)) (node (lf 8855513644349823500462) (lf 1071972167417741326) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3457393) (lf 9076689904751377694788) (lf 3457393) (lf 3457393))) (node (node (lf 1378133375302656018) (lf 137449759055994) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 14832804037) (lf 8781325793804024987656) (lf 14832804037) (lf 14832804037)) (node (lf 66528440393817) (lf 1107967979624955926) (lf 66528440393817) (lf 66528440393817)) (node (lf 9371765723749927010320) (lf 9076897078030818508882) (lf 9371765723749927010320) (lf 9371765723749927010320))))) (node (node (node (node (lf 1543626759) (lf 7600770210677578252312) (lf 1543626759) (lf 1543626759)) (node (lf 12416622757) (lf 10804641804) (lf 12416622757) (lf 12416622757)) (node (lf 118211661586583) (lf 9002749773083725561864) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204713140467) (lf 91264431472666) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 5570224147) (lf 9372026939125384740892) (lf 5570224147) (lf 5570224147)) (node (lf 4094074909) (lf 1107974029086474262) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 747687700647411724) (lf 14832738461) (lf 14832738461)) (node (lf 3326211) (lf 882795691884707876) (lf 3326211) (lf 3326211))) (node (node (lf 34636696870935) (lf 8043708252224643252268) (lf 34636696870935) (lf 34636696870935)) (node (lf 116561924391109) (lf 1157540564901183538) (lf 116561924391109) (lf 116561924391109)) (node (lf 16711999657) (lf 891802890870751246) (lf 16711999657) (lf 16711999657)) (node (lf 3506497) (lf 1107976775717978150) (lf 3506497) (lf 3506497))) (node (node (lf 1532077) (lf 9371873833230728282170) (lf 1532077) (lf 1532077)) (node (lf 5436448841) (lf 141304022384748) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 6125057705276382412822) (lf 2007157) (lf 2007157)) (node (lf 3342715) (lf 9076897070334237114436) (lf 3342715) (lf 3342715)))) (node (node (node (lf 40133852274697) (lf 6346391615862070296604) (lf 40133852274697) (lf 40133852274697)) (node (lf 105015642841255) (lf 141303216979980) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385241) (lf 882780298721918984) (lf 5973385241) (lf 5973385241)) (node (lf 68727732084845) (lf 945863679390810138) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 47830836387863) (lf 7527091324072197799966) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341807) (lf 10805411866) (lf 4228341807) (lf 4228341807)) (node (lf 14967038159) (lf 882803388063301644) (lf 14967038159) (lf 14967038159)) (node (lf 3457297) (lf 1071946878650236964) (lf 3457297) (lf 3457297))) (node (node (lf 270353) (lf 8855355985369596788782) (lf 270353) (lf 270353)) (node (lf 1646665) (lf 107760797450308) (lf 1646665) (lf 1646665)) (node (lf 68727060930637) (lf 891810587452260366) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293515) (lf 8781541989675883348018) (lf 3293515) (lf 3293515))) (node (node (lf 11879702695) (lf 9372026965513663807564) (lf 11879702695) (lf 11879702695)) (node (lf 1522266157846528083) (lf 891787497707765768) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1135043461982863572) (lf 801723202010497046) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 6862873421732043227152) (lf 1107994367904022598) (lf 6862873421732043227152) (lf 6862873421732043227152)))) (node (node (node (lf 15944059559941) (lf 8043537106642709839900) (lf 15944059559941) (lf 15944059559941)) (node (lf 3825639465) (lf 107762944606222) (lf 3825639465) (lf 3825639465)) (node (lf 67626206978075) (lf 1071931485487448072) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827243663423) (lf 135247849668634) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 963870386419859607) (lf 7896107270340352737310) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 17114325151) (lf 945846092506480676) (lf 17114325151) (lf 17114325151)) (node (lf 1826977) (lf 1071965570347876364) (lf 1826977) (lf 1826977)) (node (lf 3326235) (lf 9076897052742051069988) (lf 3326235) (lf 3326235))) (node (node (lf 30239724216359) (lf 9372026952319524274228) (lf 30239724216359) (lf 30239724216359)) (node (lf 7969930299079227113608) (lf 1107994370789785670) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507192090799) (lf 945864778902454286) (lf 132507192090799) (lf 132507192090799)) (node (lf 3473761) (lf 1107983372787744818) (lf 3473761) (lf 3473761))) (node (node (lf 11879702673) (lf 9372026969911710318676) (lf 11879702673) (lf 11879702673)) (node (lf 12544308438262711230532) (lf 74774038560776) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 136905775308983) (lf 891795196839772182) (lf 136905775308983) (lf 136905775308983)) (node (lf 8043492064049366286352) (lf 1108016358136594506) (lf 8043492064049366286352) (lf 8043492064049366286352)))) (node (node (node (lf 9346855575561) (lf 7896044218846057807900) (lf 9346855575561) (lf 9346855575561)) (node (lf 1531963) (lf 141304022384654) (lf 1531963) (lf 1531963)) (node (lf 6241869909) (lf 90162369511436) (lf 6241869909) (lf 6241869909)) (node (lf 1056893) (lf 747687703063347236) (lf 1056893) (lf 1056893))) (node (node (lf 50031738724379) (lf 9372026940224896368670) (lf 50031738724379) (lf 50031738724379)) (node (lf 2105529) (lf 945847192018108454) (lf 2105529) (lf 2105529)) (node (lf 892997) (lf 738672804676943886) (lf 892997) (lf 892997)) (node (lf 3522857) (lf 891803990651093030) (lf 3522857) (lf 3522857))) (node (node (lf 92919941079177) (lf 8043744286519220420662) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695823) (lf 137449758998602) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 134148204101646) (lf 1974385) (lf 1974385)) (node (lf 3211639) (lf 1071964470836281412) (lf 3211639) (lf 3211639))) (node (node (lf 102266796671155) (lf 88519813054472) (lf 102266796671155) (lf 102266796671155)) (node (lf 48934106587207) (lf 801715503818293256) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872528070710259286072) (lf 9076897045045469675542) (lf 13872528070710259286072) (lf 13872528070710259286072)) (node (lf 7600959357463881646096) (lf 1108016358136594540) (lf 7600959357463881646096) (lf 7600959357463881646096)))))) (node (node (node (node (node (lf 141838207991812) (lf 8855364976076177129488) (lf 9224471046013926146158) (lf 141838207991812)) (node (lf 31339638579237) (lf 1157532865501102088) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426781003799) (lf 1098953083653931016) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445854497302812229816) (lf 891802890870751258) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 82209907429036952849072140) (lf 9371783744745506291740) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685107379) (lf 882794047717539862) (lf 12685107379) (lf 12685107379)) (node (lf 8389369941) (lf 134148203331596) (lf 8389369941) (lf 8389369941)) (node (lf 2105593) (lf 9224119724561060380708) (lf 2105593) (lf 2105593))) (node (node (lf 10404224882845128286226) (lf 9372080988917983051816) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1613893) (lf 1157559255793827878) (lf 1613893) (lf 1613893)) (node (lf 1958119) (lf 1125982378402168846) (lf 1958119) (lf 1958119)) (node (lf 3309875) (lf 9076689888258703278118) (lf 3309875) (lf 3309875))) (node (node (lf 12416524455) (lf 9298140897932261146678) (lf 12416524455) (lf 12416524455)) (node (lf 131405666967751) (lf 1098993768604794962) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577896691) (lf 1126030756914511886) (lf 16577896691) (lf 16577896691)) (node (lf 3408249) (lf 8781596042767016542276) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4765048839) (lf 7600842268271616311320) (lf 4765048839) (lf 4765048839)) (node (lf 9002857885867424759972) (lf 90170758299660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571270) (lf 7748380183268449107976) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204578791611) (lf 882803388063301658) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 14295670941) (lf 8043555122140730982430) (lf 14295670941) (lf 14295670941)) (node (lf 12685107381) (lf 91270269943834) (lf 12685107381) (lf 12685107381)) (node (lf 6376087583) (lf 945846087204503564) (lf 6376087583) (lf 6376087583)) (node (lf 3514795) (lf 9076680879959936892964) (lf 3514795) (lf 3514795))) (node (node (lf 86441664234464075638292494) (lf 9372026947921477763116) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 47834058006599) (lf 1107983375673507890) (lf 47834058006599) (lf 47834058006599)) (node (lf 16711753897) (lf 1098968476816801806) (lf 16711753897) (lf 16711753897)) (node (lf 3162439) (lf 7305793456577180106802) (lf 3162439) (lf 3162439))) (node (node (lf 1925307) (lf 9371927876426256826426) (lf 1925307) (lf 1925307)) (node (lf 14027448525) (lf 1157560360539963508) (lf 14027448525) (lf 14027448525)) (node (lf 8121131061) (lf 7748371183765775745046) (lf 8121131061) (lf 8121131061)) (node (lf 3506557) (lf 1071965570347909190) (lf 3506557) (lf 3506557)))) (node (node (node (lf 79791760605864921497911300) (lf 7379409283991684235292) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105015642742935) (lf 141304022384652) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384969) (lf 9076680864566774104072) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672658288700) (lf 1126007667169984538) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 30238650327047) (lf 7379535385880762466334) (lf 30238650327047) (lf 30238650327047)) (node (lf 8523341871) (lf 141303619682330) (lf 8523341871) (lf 8523341871)) (node (lf 17114587295) (lf 891820483057057804) (lf 17114587295) (lf 17114587295)) (node (lf 3293463) (lf 8781596025174830497828) (lf 3293463) (lf 3293463))) (node (node (lf 1351717) (lf 9371873826633658515502) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 1157560357318737988) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 1098976173398310926) (lf 1957999) (lf 1957999)) (node (lf 3293523) (lf 1071954575231631410) (lf 3293523) (lf 3293523))) (node (node (lf 16040583343) (lf 8855401038958056620110) (lf 16040583343) (lf 16040583343)) (node (lf 120410953392339) (lf 1098953083653816328) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 9076599807470062682134) (lf 2023543) (lf 2023543)) (node (lf 6862891436130552741904) (lf 9224471024023693590598) (lf 6862891436130552741904) (lf 6862891436130552741904)))) (node (node (node (lf 9887797112474236461060) (lf 7600842270470639566876) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 8120639513) (lf 17247584270) (lf 8120639513) (lf 8120639513)) (node (lf 50033349713947) (lf 9002956938666584981512) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578889967) (lf 134148204101658) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 84628054252200188107210760) (lf 8043708244528061857822) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 96718788214909369626001440) (lf 1157559255659610148) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777873) (lf 134148203823116) (lf 1777873) (lf 1777873)) (node (lf 3408159) (lf 7748434242956652068902) (lf 3408159) (lf 3408159))) (node (node (lf 100617059377319) (lf 7896125297933001785398) (lf 100617059377319) (lf 100617059377319)) (node (lf 1679437) (lf 141301337702474) (lf 1679437) (lf 1679437)) (node (lf 140203773485263) (lf 115454224449550) (lf 140203773485263) (lf 140203773485263)) (node (lf 3244399) (lf 9076897060438632464434) (lf 3244399) (lf 3244399))) (node (node (lf 11879653521) (lf 9372026973210245202010) (lf 11879653521) (lf 11879653521)) (node (lf 134705007206611) (lf 6051207670890045292552) (lf 134705007206611) (lf 134705007206611)) (node (lf 9372063017957968363734) (lf 1098960780235718678) (lf 9372063017957968363734) (lf 9372063017957968363734)) (node (lf 7527055287578597376016) (lf 1071972167417954386) (lf 7527055287578597376016) (lf 7527055287578597376016))))) (node (node (node (node (lf 2483134469) (lf 5829873772398985314328) (lf 2483134469) (lf 2483134469)) (node (lf 12416622771) (lf 141296371859464) (lf 12416622771) (lf 12416622771)) (node (lf 119311441748167) (lf 6567779555349635563528) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727731871803) (lf 1071946878649925658) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 96767761850504) (lf 9371864809538799108124) (lf 96767761850504) (lf 96767761850504)) (node (lf 138001528610995) (lf 945844442500841494) (lf 138001528610995) (lf 138001528610995)) (node (lf 14832853197) (lf 1071939182068416524) (lf 14832853197) (lf 14832853197)) (node (lf 3219847) (lf 7748434241857140441124) (lf 3219847) (lf 3219847))) (node (node (lf 33537051025421) (lf 9371729710346070769708) (lf 33537051025421) (lf 33537051025421)) (node (lf 5704851525) (lf 1157562554328760358) (lf 5704851525) (lf 5704851525)) (node (lf 16577847527) (lf 108856348983310) (lf 16577847527) (lf 16577847527)) (node (lf 3359031) (lf 1098969576328740902) (lf 3359031) (lf 3359031))) (node (node (lf 101716168319113) (lf 9372062982216054931510) (lf 101716168319113) (lf 101716168319113)) (node (lf 130855844044998) (lf 1126015366369067090) (lf 130855844044998) (lf 130855844044998)) (node (lf 16846348531) (lf 738672804676976662) (lf 16846348531) (lf 16846348531)) (node (lf 3506553) (lf 1071964470836559940) (lf 3506553) (lf 3506553)))) (node (node (node (lf 40133852209159) (lf 8043618169236979400728) (lf 40133852209159) (lf 40133852209159)) (node (lf 65424633258007) (lf 107762944606220) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061472918) (lf 9224119709167897591816) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9372081034555501134042) (lf 97863783039002) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 14228553884) (lf 7600842271570151194654) (lf 14228553884) (lf 14228553884)) (node (lf 12685058221) (lf 107762944606234) (lf 12685058221) (lf 12685058221)) (node (lf 8523604047) (lf 1107975676205760524) (lf 8523604047) (lf 8523604047)) (node (lf 3293449) (lf 891802893421166628) (lf 3293449) (lf 3293449))) (node (node (lf 999903581619609750) (lf 9371765740242601426990) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1468220762355195910) (lf 1157533969039278148) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 136354878521512) (lf 891803990382395406) (lf 136354878521512) (lf 136354878521512)) (node (lf 3293511) (lf 8781532982476628590642) (lf 3293511) (lf 3293511))) (node (node (lf 11879686309) (lf 8855365009061525962828) (lf 11879686309) (lf 11879686309)) (node (lf 14027432137) (lf 74767730311176) (lf 14027432137) (lf 14027432137)) (node (lf 139104664576213) (lf 9076536757075279380502) (lf 139104664576213) (lf 139104664576213)) (node (lf 3441023) (lf 945864780647383110) (lf 3441023) (lf 3441023)))) (node (node (node (lf 110512261177481) (lf 7895918118056491204636) (lf 110512261177481) (lf 110512261177481)) (node (lf 9076653869361651925158) (lf 17247191054) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885013) (lf 891787500258377736) (lf 16711885013) (lf 16711885013)) (node (lf 139105067245757) (lf 1071965570347876378) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 84023517546408279781031942) (lf 7896044219945569435678) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819325087) (lf 747687708901818404) (lf 12819325087) (lf 12819325087)) (node (lf 1056857) (lf 1071964470836232204) (lf 1056857) (lf 1056857)) (node (lf 3473689) (lf 1071946878650515492) (lf 3473689) (lf 3473689))) (node (node (lf 3557072901) (lf 9372026949020989390894) (lf 3557072901) (lf 3557072901)) (node (lf 14564270279) (lf 141300532330566) (lf 14564270279) (lf 14564270279)) (node (lf 69826438094895) (lf 945863679390810126) (lf 69826438094895) (lf 69826438094895)) (node (lf 3490133) (lf 945853785531105330) (lf 3490133) (lf 3490133))) (node (node (lf 3288702993) (lf 8855419053356566134862) (lf 3288702993) (lf 3288702993)) (node (lf 119861130461395) (lf 738665108095483912) (lf 119861130461395) (lf 119861130461395)) (node (lf 69826975031351) (lf 7748515298953851863062) (lf 69826975031351) (lf 69826975031351)) (node (lf 6198817656675055681552) (lf 1108000964973576266) (lf 6198817656675055681552) (lf 6198817656675055681552)))) (node (node (node (lf 43433863553039) (lf 7896026204447548293148) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622839) (lf 130852689133582) (lf 16711622839) (lf 16711622839)) (node (lf 138003676356819) (lf 1107960283043561480) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204310388927) (lf 1108016358136594458) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14563877001) (lf 9371873817837565493278) (lf 14563877001) (lf 14563877001)) (node (lf 1564833) (lf 801732003941990438) (lf 1564833) (lf 1564833)) (node (lf 1712289) (lf 134148204101644) (lf 1712289) (lf 1712289)) (node (lf 3227943) (lf 882796791396335654) (lf 3227943) (lf 3227943))) (node (node (lf 126456052383911) (lf 8043708257722201391158) (lf 126456052383911) (lf 126456052383911)) (node (lf 59928551661581) (lf 130852689133642) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773255855) (lf 135247849668622) (lf 140203773255855) (lf 140203773255855)) (node (lf 3342703) (lf 891820485607211076) (lf 3342703) (lf 3342703))) (node (node (lf 32439284441139) (lf 10805583886) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443416787) (lf 7305586267904576503816) (lf 16443416787) (lf 16443416787)) (node (lf 9372063017957162926262) (lf 8781596017478249103382) (lf 9372063017957162926262) (lf 9372063017957162926262)) (node (lf 9371729694952907980816) (lf 9003083080138081812562) (lf 9371729694952907980816) (lf 9371729694952907980816))))) (node (node (node (node (lf 1543577607) (lf 6198817661073102192664) (lf 1543577607) (lf 1543577607)) (node (lf 12148170917) (lf 1107974028146950152) (lf 12148170917) (lf 12148170917)) (node (lf 135804653068499) (lf 7748371176069194350600) (lf 135804653068499) (lf 135804653068499)) (node (lf 13946306041455445753914) (lf 801731996492808218) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 936845490254913672) (lf 9150566931048665137180) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 4094124085) (lf 1157555956185153558) (lf 4094124085) (lf 4094124085)) (node (lf 16980353237) (lf 108856348983308) (lf 16980353237) (lf 16980353237)) (node (lf 3285391) (lf 9076599815166644076580) (lf 3285391) (lf 3285391))) (node (node (lf 120958896832669) (lf 7600977387255553949740) (lf 120958896832669) (lf 120958896832669)) (node (lf 5704818693) (lf 1157533967831318578) (lf 5704818693) (lf 5704818693)) (node (lf 16577781927) (lf 747687700647411726) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 9002956955159259398182) (lf 3408193) (lf 3408193))) (node (node (lf 6789194545579406164104) (lf 9298077849736501100602) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1712209) (lf 141303619682412) (lf 1712209) (lf 1712209)) (node (lf 16846315699) (lf 82470620053526) (lf 16846315699) (lf 16846315699)) (node (lf 3244411) (lf 9003083072441500418116) (lf 3244411) (lf 3244411)))) (node (node (node (lf 40133852209157) (lf 9372026936926361485336) (lf 40133852209157) (lf 40133852209157)) (node (lf 101717107957911) (lf 115459526115340) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901719) (lf 801715507710803976) (lf 8120901719) (lf 8120901719)) (node (lf 9298289549712696230074) (lf 1125997771565187098) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 30238247673875) (lf 9371729702649489375262) (lf 30238247673875) (lf 30238247673875)) (node (lf 16980091053) (lf 17247584282) (lf 16980091053) (lf 16980091053)) (node (lf 14967070927) (lf 91266713174028) (lf 14967070927) (lf 14967070927)) (node (lf 3244303) (lf 9224263839749136498724) (lf 3244303) (lf 3244303))) (node (node (lf 270367) (lf 7600959373956556062766) (lf 270367) (lf 270367)) (node (lf 126457663258823) (lf 1157540566109143108) (lf 126457663258823) (lf 126457663258823)) (node (lf 2056427) (lf 1098969576328445966) (lf 2056427) (lf 2056427)) (node (lf 3195211) (lf 891810587720859698) (lf 3195211) (lf 3195211))) (node (node (lf 26941189316623) (lf 8855419052257054507084) (lf 26941189316623) (lf 26941189316623)) (node (lf 16174948497) (lf 747672307484426248) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028021) (lf 747680008763654166) (lf 139104933028021) (lf 139104933028021)) (node (lf 5756068777307456864272) (lf 9224317901636362715206) (lf 5756068777307456864272) (lf 5756068777307456864272)))) (node (node (node (lf 109962438246537) (lf 9297870667660967264284) (lf 109962438246537) (lf 109962438246537)) (node (lf 9076653868811560468630) (lf 141298384551950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711884953) (lf 9224263824355973709832) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609204125884) (lf 115454224449562) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 118209782210711) (lf 9297996769550045495326) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325175) (lf 891802896977936420) (lf 17114325175) (lf 17114325175)) (node (lf 1827033) (lf 108856617779212) (lf 1827033) (lf 1827033)) (node (lf 3244315) (lf 9003083054849314373668) (lf 3244315) (lf 3244315))) (node (node (lf 12080971941) (lf 9371864822732938641460) (lf 12080971941) (lf 12080971941)) (node (lf 119310502109321) (lf 1071965573770756166) (lf 119310502109321) (lf 119310502109321)) (node (lf 1648386740299874350) (lf 1107993268392067086) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3375457) (lf 9224317890641246437426) (lf 3375457) (lf 3375457))) (node (node (lf 7583703057) (lf 9298239990318203011150) (lf 7583703057) (lf 7583703057)) (node (lf 1744981) (lf 891787497707782152) (lf 1744981) (lf 1744981)) (node (lf 136905775538391) (lf 9076680872263355498518) (lf 136905775538391) (lf 136905775538391)) (node (lf 7526983229984559317008) (lf 135247849947210) (lf 7526983229984559317008) (lf 7526983229984559317008)))) (node (node (node (lf 9961593105863934074886) (lf 7527109337371195686940) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12416524441) (lf 135250735710222) (lf 12416524441) (lf 12416524441)) (node (lf 137453853442267) (lf 9224443968341068857352) (lf 137453853442267) (lf 137453853442267)) (node (lf 9445881518900173848766) (lf 6567788577942053109796) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 50029859676187) (lf 9150566932148176764958) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105533) (lf 1157533967026012198) (lf 2105533) (lf 2105533)) (node (lf 1990891) (lf 1108016358136594444) (lf 1990891) (lf 1990891)) (node (lf 3424553) (lf 9002893904764476096550) (lf 3424553) (lf 3424553))) (node (node (lf 22542605918217) (lf 9371873831031705026614) (lf 22542605918217) (lf 22542605918217)) (node (lf 14765654221) (lf 141303619682378) (lf 14765654221) (lf 14765654221)) (node (lf 9372026984762365821102) (lf 1098993765584617486) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3482023) (lf 9224263857341322543172) (lf 3482023) (lf 3482023))) (node (node (lf 1378133375436873746) (lf 88519812939784) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 16443416773) (lf 9002686722688942260232) (lf 16443416773) (lf 16443416773)) (node (lf 66528440393785) (lf 1125982378402873366) (lf 66528440393785) (lf 66528440393785)) (node (lf 7600896307069098344464) (lf 9224471030620763357266) (lf 7600896307069098344464) (lf 7600896307069098344464))))) (node (node (node (node (lf 2617368583) (lf 7895918115857467949080) (lf 2617368583) (lf 2617368583)) (node (lf 134702591025317) (lf 17247092748) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164759) (lf 9076536749378697986056) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204713140459) (lf 945847186716147738) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 3422773267) (lf 6862945487022662680606) (lf 3422773267) (lf 3422773267)) (node (lf 8389107765) (lf 1157560354231730198) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 801730896981164044) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 7748515306650433257508) (lf 3350935) (lf 3350935))) (node (node (lf 52228882915351) (lf 8855364991469339918380) (lf 52228882915351) (lf 52228882915351)) (node (lf 13691846853) (lf 141299190431794) (lf 13691846853) (lf 13691846853)) (node (lf 15503794345) (lf 90164919828494) (lf 15503794345) (lf 15503794345)) (node (lf 3522881) (lf 1125991174495895590) (lf 3522881) (lf 3522881))) (node (node (lf 1925293) (lf 8043735281518988918842) (lf 1925293) (lf 1925293)) (node (lf 7583965261) (lf 1157559260625666158) (lf 7583965261) (lf 7583965261)) (node (lf 8389599349) (lf 6567779563046216957974) (lf 8389599349) (lf 8389599349)) (node (lf 3391869) (lf 9224471022924181962820) (lf 3391869) (lf 3391869)))) (node (node (node (lf 40134926016521) (lf 6420178592157042720796) (lf 40134926016521) (lf 40134926016521)) (node (lf 105015642841239) (lf 141303619682316) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901705) (lf 7748515291257270468616) (lf 8120901705) (lf 8120901705)) (node (lf 68727732084829) (lf 107759387836442) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 47830433718279) (lf 7600878300367170224158) (lf 47830433718279) (lf 47830433718279)) (node (lf 4228341791) (lf 17247862810) (lf 4228341791) (lf 4228341791)) (node (lf 17114587351) (lf 97861501337612) (lf 17114587351) (lf 17114587351)) (node (lf 3490065) (lf 1098968476817113124) (lf 3490065) (lf 3490065))) (node (node (lf 1319071) (lf 7896134300734210031662) (lf 1319071) (lf 1319071)) (node (lf 40136939708425) (lf 141300398391364) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930605) (lf 97861501337614) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342667) (lf 9002902918560800620594) (lf 3342667) (lf 3342667))) (node (node (lf 16040468655) (lf 9298276018015710412876) (lf 16040468655) (lf 16040468655)) (node (lf 12470404365078758055954) (lf 74771756843016) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 1135043461982863540) (lf 7748434234160559046678) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 7895891089861657165840) (lf 1126008766681940038) (lf 7895891089861657165840) (lf 7895891089861657165840)))) (node (node (node (lf 24740957921293) (lf 7379472334386467536924) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825639449) (lf 141300398063630) (lf 3825639449) (lf 3825639449)) (node (lf 52232909905947) (lf 1098953083654324232) (lf 52232909905947) (lf 52232909905947)) (node (lf 69826975227999) (lf 115455969345562) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 117659959230615) (lf 8043681222930297585694) (lf 117659959230615) (lf 117659959230615)) (node (lf 9371806279240076607646) (lf 1157540563961659428) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1810649) (lf 1098987168514752524) (lf 1810649) (lf 1810649)) (node (lf 3391773) (lf 9224471005331995918372) (lf 3391773) (lf 3391773))) (node (node (lf 10846928735012546469894) (lf 8043618185729653817398) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1486237360290627659) (lf 1157560357452955718) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 140203907735783) (lf 108858899480590) (lf 140203907735783) (lf 140203907735783)) (node (lf 3490145) (lf 1125997771565662258) (lf 3490145) (lf 3490145))) (node (node (lf 16174686383) (lf 9371927891819419615318) (lf 16174686383) (lf 16174686383)) (node (lf 119311307530437) (lf 1071931485486956552) (lf 119311307530437) (lf 119311307530437)) (node (lf 135805995245751) (lf 8781541974282720559126) (lf 135805995245751) (lf 135805995245751)) (node (lf 6862945479326081286160) (lf 1126030756914511946) (lf 6862945479326081286160) (lf 6862945479326081286160)))) (node (node (node (lf 26939175854093) (lf 8043618171436002656284) (lf 26939175854093) (lf 26939175854093)) (node (lf 67624059232283) (lf 88520752578582) (lf 67624059232283) (lf 67624059232283)) (node (lf 6241869901) (lf 107756703039500) (lf 6241869901) (lf 6241869901)) (node (lf 1056889) (lf 7748380198661611896868) (lf 1056889) (lf 1056889))) (node (node (lf 32437673615379) (lf 9372080983420424912926) (lf 32437673615379) (lf 32437673615379)) (node (lf 1450145) (lf 1157540564095877158) (lf 1450145) (lf 1450145)) (node (lf 892965) (lf 747680004065902606) (lf 892965) (lf 892965)) (node (lf 3359023) (lf 7748524314949199642662) (lf 3359023) (lf 3359023))) (node (node (lf 11342766245) (lf 8855401025763917086774) (lf 11342766245) (lf 11342766245)) (node (lf 61028197556295) (lf 141304022384714) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323012656) (lf 135247849947150) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3252619) (lf 1098986069003157572) (lf 3252619) (lf 3252619))) (node (node (lf 133053122248883) (lf 738678858701897736) (lf 133053122248883) (lf 133053122248883)) (node (lf 48934106488855) (lf 882780298318921736) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872528070710125068344) (lf 9224470997635414523926) (lf 13872528070710125068344) (lf 13872528070710125068344)) (node (lf 7896107262643771342864) (lf 1126030756914511980) (lf 7896107262643771342864) (lf 7896107262643771342864)))))))
set_option maxRecDepth 524288 in
private def p29316 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5c2860d0c105cd43362c385e8868b0d141c645eb8bd613d42f750cb8b260802864c6a90ec5431e0b3824ca18b17f4861c6a30f111d7e353875f09a5430638a87ab8f5a1eaa361c7950d8542fe76684671d8542f61e190bb82161d0c36bc77f0dad42e656a8ad306090a3e147823d0b2e080a576caeb15da0c1285bc143213613a418250b58b1e13e2859c58920a942c60a890af855e089a856c51909f142ae24d8656a153143427c50a79e8a429627d8f48a14714cc84850a19dbe13ec76a509f9d7e13ec75d445188a2426a84ec217015111560a1845501e1426e0a180f0825704fc167812a8d6b1ad43ca8736a13316943a150978eaa1e6a84ac079210e1caa849d0170e6d424628884f8a11f14d427c508d8a6a4212845c07921131bbc843c77f0d6d421628784f88d1f1ca434790838e6e0d82388c7ad0e21420629984f8a0ff141c33385f08d271adc34986ef02c141f6340857f20f70b9c3ba87770e3541e61f683d28d2f000c08586d90d2e1cec1b250778e861e5e3bf8796a0eb0d1c19a50738b2613e23a8c7ad0ea141c611281588d8b1dac36249bf88d225da381c591137d07c6342868303e214cc381906f8b2e0a4c318505ba0b60cb2836c7550e5d41ae82386d68d37001c34cc69b0d31403e81b832c8d3f1a7c37a4abf8dea0cc4521c69f0e611c0e0f8853302b61a1434184e309b61c0c2c7850f0c5e26fc23946d58132046c08580790daa26063ca86b492f3290c0b24739883a0382381c1f10a661a243418979157e07c429986890d0a1a0c1be89810c6a18bc13e84f50b1216542b9900f036a06648358b8d15922e9c5bd846706ca1ce4349870303ea413c102815915d141ae116877d0e021a3c3768165003e29d427d8a6ca0d3009c34486870a5214ac19e8173065a058482dc72f0eaa1bca82bc5070a51406680c832c930307c429984e309b62604239501d8e521a3c39b8364957f07c4299906b155b16244bf498b878a26264978330930316544bfc50709f125e6283857092ef100c1989011125f1ca43ca87408b4b1dfc39c41f18d0a1a0c29b81f10c6a18bc27a85890b1e16542cb901d0b4a028c0508aac8b4b09f42d287470d361c1c49784fb17321df458f492f964a2e9c3bec22d03ed16962d2877d164a08b45d3477da0d208b482b45a584fa25e4178815b05fa093c82d892f07821df42d290688efb25fc5cb45a583ee1c04347877d0b4a1742497c6890d0a1a0c4c0898b0b9226244c68977132215344978199122214fc5b58467157d260627684db072125e60ad82f105fa093c5618b23170a2e7c5d0809f045a07dc38087070d1e1a6c3be874712f226041fd840316b22d061a3833893032e145d086890d0e1a1427484db0ba20f042d089810a520d1c2134979970a2e7c343868309d2138c1fc8b4107b20f044bc85c912f507c627184db03e211ca835cb2520d313ec58f49718a9e152c4b850678b461684832c1f515ce0f0a831c7550e8d41863b5874493171a243438683131e262c2a48972a0bf0d1c294497f974e1a24343868509d2136c27e8b450a520d1c2138b5b080625fc29c8980a0bb009c0b1505b974e415e27d8b98a0ab14dc27c500f8146403a81ac3c503ee2b9e3a387550e0d2b1e00f81b902c907c629b859503e213e24dfc6870d060bf417885e70bd2107c12641f18a6e1a1434185950c620a4c0f88b1f09f6413459241f18a6e165434286830c6211644df904d03e2027c27d8ac683e307c410285370b2a1a14341863108b226fc82c8ae6a05f058c521c6ed0d1e1c040fb41f18a6e165434286830c620a4c8268459206a26fc573905507a209f427684db034206741c8815502e6416c82b841d083e290c11681f10e021a3c3768163004e40ba82dc22b03e21c043ca80230dda058a82bc4fb1535415622c9035137e2b9c1e3905720aa41660ce8158a0af06740aa5055840a09f4343868309da136c18182f102e606841c8813120aa14542f5822903e21c0434786ed02c6007c0138a62a0ab056c17e82f1049e0384521822d03e61c0434786ed02c6007c0118a4a9487138c276837716f629e4521838303720db449c505384562a7a573d04d09f613fc57349bf96d609f44df836714760dac8228b3e937f1a1c34283630e721a4c3819051157e027c4df8b970b7e08140fa49bf8d0e1a140fa85a70b5226fa828c4ed09c60dda827c20b03e91ac63c986b0a06b40d45c9504d8d0e1a141f785bca06b1a1c34290348e0b1dac382504b86c641260038739208f1dfc348504587da0c8a821c5cd13b125363438685043216fa486c6890d0a253448650418eaa1cf281fc36906c540f61bf903b86ca40e61989037a0521cda391c7930e4540d627d8b9f0b7a0fac27e8b40a06713ec5cf503186360dc24a6c6890d0a15042a2894c966713f4599490d921a14f4485502fa04a2d6a4a4c6890d0625244a5854906c940b610d85bea05713cc344868706020bf427e84ff15aa14a42958359032d40a63ca8728a04f2b0c5b884671709409627d8b5492571a1c342892b1286168c4a2502393aa152c4e750218bce0914214501f883a0f524f2c5410a8a279280ecb8909f62e0a80dc32f20330cf429450178f2a1bb280ac37f0661404e3448683038a15ca808c0a10789403e04f8abaa01b009c0b2500b8146026c57f824b1521) (ReplayFast.packedGroup 6 0xfbc0e884e909b60bf41788427049e04944ab887312020e824abc0eb01bd254e0c9815692031a2434386831201249e14f882c918b249c59f488f911e13a4276835d0d121a1c34285310a52200c27a90e8911f074434486870d0a0bf4178850b0a561c2c4ab8953118a16fc2c38b47111e1d2c127839f15e5223e4478b3e918b142c34486870a560bf41808953167e0bdc178822509fe42e2416c6890d0a1a0c41688c513d5254e0e886870d0a254c2df8225124e223e18082f7036620b444749538b0e1c2c27e895292af1c2c0e88b1f12ae2c4a385c6870d0a1c2a4abc36f1459254e1d0817f124f141457143a1963e2e6417e82f10741246e5a3836916f52406480853d13d224462e689e092031a1c342868313da17344f148c58a8224a2447c6850d061a244f584ed06060c0417b80970366203449480630a8228ea416c6890d0620b2439cb2920a62c2a416c53d0a8a249a401c6890d0e13b4274830105fa065c1ae850d0a511fd61fb83228f430d6418f479f8d121a1c28681890a551c2e2c6902c83a31c2c341868513861a244de84e306060c0417b81b312361e2440181d1022e223a3c4c30109da0c0c04947758d521b023b9c6790f0e17fa399c53520251c2e343868313821a144e18689137a1ccc4ab87750e1605443b9891b111e14fc5cb80a70b4226d2385c6830d0e270434289c30b3e1a24343852b0d061dd439989570e16085c59247758d061ccc11289568ee71a0c39989570d0a270c34489bd09da0c0c18081510326246c04b81d110051d2e34486870a1a05fc29547338d0e1a0c4e0868513861a2417e82f1040a168c3998b97129a16fc58f84f50b0e14ac5cc817f07430e8458047338d061a144e186890a7226f2385c1ed05fa0bc42868509160e2e9c1d0c24f073f08b409243098dbe1e8436542a38d4a1dd214fc30105ee06ca0e8c53f00be28ea092c6830d1226341cf896307421a1c4c7868513221c2c488853f0cf207442c087750d4a1d7438d87730d461b341518b970b46254c14f882d04ce04ec184843f014e039409288728e171a0c343898f073e1a144c8830105ee1c2c2d1895303661a2434381510a611c2e3418687131e0a7c416826705461a244c6839f12c610fc1d08685132219e427684e3172e17fc29e878d12d61a94399870b0e960d02385c683053e20b41cf8963005200f487a87f4853f0c243418687131e0e7c4b1843f0d0a264433c830105ee1e7c3c480a512a60a7c13085ff0f0e06cc35081470e151e2618486830d0e263c342878913211e7e15183090d061a244c68687131e1a144c889110a7e2e5c3c4c5a3014a254a151c3090d061a244c68687073e258c1d08685132219e42ce852909ea16fc3c4891103a214fc15185810ee21a843cf864b0916029c43947898d0e1a14344839f0a5213d42df85310af30c0417b878886130e7c19086850d0626444bd8689131a0e7c4b184ed09c60c24882448789ea14a2184c53d06122cfa1cfc683090e25ac1cf802909da0c0c18080970af21fd23a5c30706e1121e243874b172e13b427190310d061a1c34284e909b617142de85870b162e645c188c5167e0d1c5aa84270806260a462c505044a2b8a3a5c6830d0e263c342899109da138c2d0903112f5121e27684e306e21a0c342899112021a1c4c78679060e0c6c4bd85a10876121c2ff87870d421d2c1ee45798d061a244c68685132214f4271830305ee28ec030811710e5049605986850d06264433c84db06060bc424582a509a60b9c092812f11890e7e3418689131a1a144c884ed09c60e7c29e896b0af243fc1bd49018d061a244c68685132214fc4888687131e0c0417b826504c224044a9878982a206ca2bcc6830d0e263c4bd868513221684344898d073e14fc488830105ee1e2450a85c50b7a13d42bc81b28f131a0c34289910d1226341cf853d12d613b4271835906f50e7e3418687131e1a244c68685132219e4507835922060e7c3b986a30f1243dc4f9897b0b42440621d85fe93e71a0c343898f141e43dc1ac8689131a440c1cf87730d461bdc59f89f3088620b402889010a0a05ea87bc26504ce2404028882c93e7283c1ac86830d122634881839f0ee61a8c3c486cd13e61a1c4c78685132219e42ff85fd0b4644044a980e721ed0e7e3418689131a19e427684e30b020e7c882c37b12d5440e0ea81d71202013c3fa51018166171c34184e909b60d445aa842f0812260a87fc6830d1226343428991063625ac29e8359141d43f62358b66a1f7075c1d28580a1f31e843cf50f7814a20b287ac4ed06060c0404b50f38b16413228fc51f09f11b4e35486d28af3054429545778af213cc2bb50f196c60dfc5d2494d8b1a253281ac0a32069290e1e28745800e1d143b586948f27143c2b846eb808e1bac355c7930d551bd637a8a43065d43be20e833aa1db11941e150eb8d0e1a14874c2250b7d439e34184c309e143961678130a1c707840a88196a1af0ebc86b50e185e2136c09850c589a643143ad50df89a6198c3d587568e171c2c10650dd8a0e14d483950db91b611ca86cc58909f1435e18d835ca1a71ca41974345896e434c1a250d5945e28c418250d3891a123c19150d18a6a15ca49bc71705cd0d161d4834509e1236e1e783d10b2a11da455c8db00de01b445548db91b601ac49b50cf8a1a)) (q (ReplayFast.packedGroup 6 0xd040ea830105e21a0c34284ed0606012c04a880d09b60e4c4ed813111fe01b414f434183aa0d04286873286831a0c34284ed06020c0c0258095101a1a2434382fd0d46065c4c841d58d061a1427683010606012c04a880d0d12136c3a586a30a0e14d41c68570809f0d0436087210e69012e34286830d0e27b402585b30096013c1ac81d50d061a143c4880d027a00a435487610d7e022404585810ef61c8437e86d10d0e27b4365890700a220e422180e88b03013434286830cf213b4271857f0b021a9c2e68b2e8d9705cc344868702f2056c4c886a28d531a0c3428789101a012c0ea804f00521a1c4f6804d0cf21bec3bc857f0a8e1a8c0ad8189120e09940bc41d58d0a1a0c026830309da0c041d280931019013e02686850d0607540eb8907009e2032353c6850d0613b426d8547070a0e4c4ed404b8d061a1435388390d0e1a2429881890096203482b86a389da136c18082f10d451a9e071878900a90a7e52986850d060a7c4948a6d035a287a351c39303961a1434189db009a25442a686850d06276c34489510aee01bc53846a18ec21afa315c1d7074a021a2efc6870d0614242f345cd86de0dec4e145b384ca099c4838051107115e61fb843f86b20c8221dc587086f142427c43db883a036a040c08103a10c261a4831e84c3161c43983d70b79096e3d387610dc508362c384f8810b021444d888702062162042c08511b203dc4d3412f8b16045628584f881a7162c80f40d18d521ba204bd07b0b01021607e80f511f5020e1a3832080ff13b427183770b650136344868309c60c0c17b804d022e2272026c6850d061a244f5868713d213b4181830105fa0bdc178804d016601fc04b90b7101620dc82881d100c227e401d89050b6628fc2d1895d0af202064168a3a80ff1a0c3448029010a277404088370d0a27ac24582a500fe1a1c4f4844301a1020603f86850d061a244f582a5091604e434389e90cf213b4271830105ee260c052895d02261b8437186a30d4e1c343d380810c96051c0d9808280ff013405986890d0613b427184db06060bc409788fd01ea03dc4d489e708ee11cc316862b00fe20dc4c1904d07da28fc5a28b7706e60dac0e84085809a02cc34286830d1227ac152848b0d0e27a433c84e309b60c0c17885a10876034c09788fd01ee279c23b84730c120ee432387a30d460212069c6830d0e1a244f4843b0d0a27ac2d082a5091604e433c84ed09c6044c37086e30d461a9c3a687a707ba192c183837303a216cc1b78a3e81a304e413380e90612044a042c74d07b501fe341868905e2136c02680b3060604bc47e84e9017a02ec4f08125078e10ac28485df09f1013627184ed06ee0744042804d0d421b7c03f40858d121a0c276830306020184049880a81070ddc41681d08103168c130820c80ff1a0c344868513d60a94245813902290136341868902721a1c4f486cb009a20dc221826701c90136341868900fe25743c3868713d21a1417e82f1009a260c0528a9b13ba086c21d808104b6049412885870b79020617e898315360bc434186870d1227a433c85fb0b8e094409290f31221013634186870d1213b418183010102202c04b804b009a14c2040c6830d0e1a244f4808313c210dc3ac86e70d0a27ac24581390cf2034c170825b024a034407588fd095a134c0948085010227e2069c7870d061a2434389e90106278421b80d30e2e1a144f582a5027219e417389830bf6173409280d111fa0b1415f894f034226a2069c2e50d061a1c34489e90cf2260c2ff40838d061a2403f895d0f0e1a1c4f4867901aa049412d8983014a44044ee407f8e2e1b9c36586850d061a244f582a502721a1c4f4867909da0c0c18085a304c2278c41b8773099210dc21d843f13c227744d5896301a6035447e812505860b9c049880b00fe020a4b1ca9b0b660fdc4b1407f8d121a0c27482fd05c6074c03f89050252014447e80d32135020e34186890d0e27a43b9843f135610dc4f084c90d96278c41b82610e2e1b9c34289eb054a04e433c8a2101a6035447e812505860b9c09481d30106241402889f88ee71a0c344868713d2098434289eb0b461dca4f1c2610272110c07247778d0e1a0c28b82430b2617a237cc7770df1270634386832199244634186870d1227a427484db153e10ac48849bd8d0e1a141f5858b0b791b363c586cc8e331c6417349b58d121a0c28890d09323141c295498f827603a4045898d8d9a1e2c35d474f8d4e1d3a4c1c6850d061a244f5868713d216842d189dd014a2572387c7ad0e1d258e27684e306e5249e3b086d09203035484d488f8dca1d5a35ec6cd0f161d6a352c6a50d791b963d686e48b6716cc34286870b8a08943fa88c50d0a16cc34385c5044a249c0e845b38fea223c3cf85b290e7028c34386850d06161c2f385e90b7e0fec11482050e170f0457381f28b671c2c4b183ef0fea223c0e884e306060bdc4bd81251306161c2d983a110e603ac08b80a890e713a426d842b120221ca4c1c96312f643ac4c186870d0614542f4498383a2249c1d0497b8d0e1a0c17e82f1049a093c2c38515084a179a4b1c3ef0fea223c0e886890d0e1a14341879f0e16258c2c385090bd216fc2958229040a08940b9829f105a2c045aa8b83163e009c0b180a312d71bc438281f292c71c2c3fa888f0f3e) (ReplayFast.packedGroup 6 0x138c26d860908e213b44d7838b0ee61e26488837f14cd1dce3b987a30d0a1a0c3c449b7964608b45d049b180fa01da4d7c0810d061a2429a84ed0ae2136c1c649aba0521c024d4c08120d1269e23483c2933b11a41e2499b8b3213e24cbd08b02c91ae63aa86b8932b102419849918b2640842f449878d0a1a0c837498388d240424b9c8c100da1fca4b1cb0b03722e82404c8ef00d620224b0c6870d062584821812492c317242e789728d231a44003494392c21fda496c92d0d0e1a0c4a385cb128525862e4897292bb0cc42e8872d0f031dac3c047998ed61e62447c88f1399254603780710fb5253e26d84e308ea13a421386890d0e1a0c0da894f1256242c4e889cf13aa17242a58ba0929f20044a78ba492572d8c4958bac9297252c585493f95ee0e145814911927e24445ac494f89c6136c23a890692972bdc2018afe927f0e0c1c28b4e9257100c5c8492989b613b41c98ba516b22dc448b891d8702241a48bcb5908062e12488c38116e1242e48590fd1575242e2348465156d0e7e1cf8a7c8fcf1f9c3d18685024a1f9c3068986921302843a29010920f1a1434189cb139a182c4e24905804e416c80648ff970a101454b489b91360cc23b3c77f0ecd23f623389c4916b1a243418ba116f62e341bf8465116923a647490f116fd23ee824836491d32c3c5d68b91159a2dfc013846712ed236632d861a916f11ac1b248b5a0462502457c1650d33001c34c86f28fef009c3fb489d975213ec5ce489b8e56223632d877f0ece155a443c22d013e0a0c4bc485990b222345af4859910e2162400c6890d06200449f488f92da172c4e4488d96a6101c545488788061024548487384820382433c405004a20b242ccb8d080a2a7a41cc61b20ee0f121cfc2f105fa093c5388a5714f2296c32d839e906f02640128409105b0cc4406c0070e521e54346480b8f2a434a403c65b0aad20064e6854b138d1ff639b85570ecb1e543b247f7957e05923f7caff045a2c723f6c3fb06611fae5808b99045a2c7a3f3c685024a257c30589608f471844307804a8f131dcc4ea860d13a51dce342868313322674305899a8ec31a140e889970c16265239ac90b0a92242237ec22902c91b7e489860d124915362a7854d00990666561846b1749020627684db01021b7c1c84081833207c4040850d15f5020634184f509e61a140cc863103421a242bb81f1033a1cd427684e306ee0c0c870830101261bf43a68761147628f4040890d0706152c403476186020c0c276809321c21a0c27a84f30d0a066431881a109c606741bb81f10e6a1bf43a6836d0a1a2c023a6c7e7100201c43eb46fd8d0613d42798685033218c40d086890aee07c40ce873509da138c1bb830321c21bf451d8a3d0e9a0e0c3b9890c8dfb1a0c27a84f30d0a066431881a10d1215dc0f8819d0e6a13b4271837709b618bc23982930606438417b811700fa1d840aa878907061bf4035893900c2219a3c4cb0302fa284a3b0c6890d0615dc17e82f721e6089c3b08b93172e0e0c495877380d61bf23b0c36d20661d361c186e08e6b13b4271837709b6287c5338a5714da144c28c836d072229c4531837f0dc1066628381988e1b2d8c5ce838106da26b444680f711c10dce27684e306ee136c23b86890d0a287c5338a4f14fa29b4235836d0dc5066627184db08ee0c0c87082f7022e0c0427680930d060bc41c88199156e2dfc5338b7106e606840e580850a2e196c5bd43738d121a0c1b9870d15f606e43f687e90a921fba386c6830a32145c5a78b7b070a196c40443738d121a0c386806d00de22d42a488b68333138c26d84770606438418084ed01260bc40cc837307060e045618ba516b211ac28c81cb0e671c5c3ee80710fd51c5e036806f11650dce341830105e229c45278a7d06fe11ac53185190a2a072c53c865b009a15344a5419989b613b41c884e308ee0c0c87082f7022e0c0404986850d060dcc5618a3d14e22e9423589d31122275440288e70c1a017c0358999123a06644a0437389c6136c23b830321c20bdc08b830109da024c1b98a7d159a1c5c0cd819d0dfa1c343fb80f50f951c5e52384ed09c60ddc5ce836d0dc11c3637e806b10ce03dc4a046fd8d121a0c47788e90a9622ba1b9c4f50dfa11ac2328abb20f211ac512868509da138c1b98ab106d6074430589b08dfb1a243428683139e274c4ea854b0c1a25040d089988deb1a1c341804b0b3e2762374c46b0cb62752373c0a107851b8e4dc89b70a7e2462370c1d10d121a144d78549122e14fc4d846df8a220e32368c8ab0ff91ade04c811b003a01e400390470d6d1b2e09c826301d116be2d784f883c7078c04946c1897219da35fc23f04060b3c06c4095876e07ac04a46bd875e123c278457f8d0215fa354c3b50125194e2dd84970ca51a9e34282750b6e181a324c2a50c911a8e26a84d906ed19e622384bd075213c22efc137073201c42e6c4d3111e04a2083c00720d6041a2c0c58b07de0f4a14fc2670886134c35e80e483ab1bd40b1407f8a16417a025c04b03aa012c03f8347053e29d42808a5e853f012c1a386850d061604276830106060a7c04a880d00fa01fc5188501147d160614f804b0b0216ce1a381d48b0301fc50a8501140d0d062c885de84cb09940bd429f80960d4402581d58d121a1c28585288097))) (q (q (ReplayFast.packedGroup 6 0x3c45ac8b6316be196c0258199137a2d6c31e8b5481e3136c27689af072617bc18184e305ee049427b80f1034a0f2406b81a7033e11dc1b9811706ee24443b9870c8793138c26d847707a906961cf8081024a06940b840f18dd20bf4178825101e106663a580810d121a1c295879f100504961cf86e909b613b44d78393024a1e240cc83fb0e9617bc04086890d0e0bdc17885290a561e7c27c8803067a0f2c1e4832b06460a5439483670ee61e548418b7e833317bc3a580810d121a1c27184db0a561e7c40183ed11b5049626d84ed135e0e4c5388911135e1d2c5728b71164617bc27184db05fa0bdc8798227173e082c23b819912b103c61cf84db09da26bc1c980810d121a1c18184e905e210bc09989e10dda1e244478bad16f62a7c48380f108b20d9439b87950e524062078c30309d20bf409280c101921e7c078881c8ddb136c2768393174229c4488888e8dd30e7c3a585ef01021a2434384e909b61664295879f1006272c101824107da10bc1e8439f935e1a0c27684db06020bc41cf8b5916c62d7c57b865b0716298c0e589110372251a1cfc5ef135e020434486870d0a13b426d830105fa0bc41c586ed09ee14a4295833d02e61ba412787a30f5a11640e5839f0042244445a832d0e5e1d543798801111e24b432d83c703721bd42de8b0690032c2c4b181608f5b26bc37487a30dda13b426d838b073e24440d387728dd3138c26d84770dda17bc04086870d1214ac0b98529067a13dc27689af09b60e2c34183d507f61eb411481d516162c3c5818afb1552295c49f86e88f5b1bb427b81a704051c365bf8acd0e1a291a376c4ed135e136c1c585ef01020c0417881cb0dda0e7c48887a30f5a27644d784ed09b60e2c17882fd0dda093c1cf8911100122d60108ba116e2258481d47ad80420bc417e824f0d0a1a0c09287ad10020fec19887290f2a1cdc45a8b7b12c6251c4a4860b128922d6040892d0cb606e437a8b0710b3162c27c48018102223c585896320d11eb64db8b02824b1a1409289750c1625ba3d1c2f105fa093c4a146ff8f5a1bfa376c99b0bdf1a1434184e309b617bc29b86ed0b1e11cc31746ed8bde1bb429b8081204a43645ad474782ce14aa376c4db09c611cc4d786ed0bde14dc4c387470f1213b426d838b0e9613a421380810d121a1c342868306060bc431785890262216429580e102ce200448e8403174e140c5744747922e17ba376c5ef0dda07c457b46ed8bde18244d788e913bd17be2f78a6316a61bb44c88b1701462d8c4d78b590d121a1c34284ed09c6136c1c58b4f08e2119448889e30ee6273c4e889d304fa152c833894116b6068c21d46ed8bde26bc5b18b5916be196c026804b0a722d520eac02703a917be45a86ed13221d2c4d780810d0e1a0c18082fd05ee0bc43a3824b0bde05bc1fd81890f462e945c88b2b15da286c53e878901460054005882c8f47020445a86ed0e8e092c3a589c109c6136c23884ed135e0e4c4c882f705e21e8c485491d95be140c5c4490b85ee0bf41138b23170a2dc45388b9f15ca11941c088ff841625623a3c4e309b611c427689af116a0e4c4c880810d121a1c34184e905fa0bc421485eb0a5214ac19e8173218e1d1c5d28b9115461e2420288008e8f1a1c34184e909b610a42f589e109da0e4c4c888ff0f1220043b9832d04fa1ca439787950eaa1c043798747163a101454248ff96e229c447f891c8ddb26bc3768ba5161e29f43c4890a8ddb26bc17888b513220bdc37687a3852a1e8a47ec0a307811d1e11481f702c6402a376c0810d121a1c5818b23170a2dc401380a308ca1bb41fd83c50e821e54394901a8ddb028c04086890d0e1a0c2f385eb0b0e08a42958b9f02e6058c37986ed0eaa1e543a38701078616b40f948b5916a26bc47e89af12521e2427184db08e213b41c982f705e224ae14a8772916b22d44d7892912e223f2494c4e309b611c4274842712522e82485c1b9135122d64d782f10602072c26d84ed072613a421388b5174a24ac3c48800916b138c26d8471135e0bc418081cb09da0e4c2748427121622d4494c929138d250e5878b2b175a08b44a1490b89b613b44d7838b09d2109c4a5890b13ce0dfc4a749e796f6100c5b3494f89da26bc26d838b0102253c83449e396c62d4c34184e309b62d3c238891108ca27524f0c0250042292a4c8c0810d0e1a0c27484db1321271629b89dc90b3136c271847309d2109c17e82f104a2216444789c5171a2dec2338ac891fb13b426d838b16fe43c426d84e308e613a42138b7f172224ac47e8acc922f26bc5d08537130e2c8c48b8b85014629c40108911204e262a4efc4ed135e136c1c5808109d20bf41788b0316162bec587837f0a6e261c127888f084e27762ca84f8911f25843438683111d266e040899a93b7008481d473d8c36425c39e49078d06273432d8b7b14f2008448349d9879613e2483c9070662116480e49cb8b32020427484e309b611dc1ea842f048206840b849c980420e144c5494b89c6136c304847109d2109c4a58afb06fe241a34ac695000d25c627484db084e26bc18184ed0716242c42c824121c20382485c4e309b618242388683120e0dfc5bd890b0cb6277a4a1c125174a1a2434384ed09b60e2c5bf897121e2250a474c15b03e223a24e3c9af14e1270e13e90348f47) (ReplayFast.packedGroup 6 0x16cc4624aff81e216cc59f850121e62e5a130c0810d0e1a141304afb97060da459b4af788d6407249cc38312712bb604d822b03e528ee0788b6b0b662cca4dcc425049d1d864d280f511311b8e34281d1137218343b043018d121a1437142fd86020bf417b82f114760db486a836914772cfc1b58a3a95d3090406c404d88ce0f0a025c04d0a7a012a41cc65b10711b5600e86d495cb0cf456f4ae38c8a0e3a56fc38100422b668078360959b08b43fb4ac982fa0552561c0a320c9292e0b98a4a9577046c03c4ab784a205ba49ec70703ed24860dc801f02c11c3687c870c923f0d9c487c3d706451c6e34486830e351ec615187b08e6b152449e471b8e361cd4487471b8a9a1a24341891f0a962482172c13d0e361c5435286cd01120b940744ab1812602440f380589553045c15880ac9547126454fc2ab022d2a6e2468476952f165c10b820083bf077c2c24a9185b204c2545c80d06592a1619e852c8ba317cc2e84a7d86fe0d8253cc4c30715297e0518a5e93f3191c87c8936933708a44cd41e583260d444fc8155066e07944c84a758a4e1702538c53312fd29b6117809b03ed299e2628130855f08940ab41d9855e07641824a39813607ca4e9c6390c6212444e94a37947228dc1824a6395762ae41824a5f845a07ca52dc4fb19a1295e1b683691979294e1b683691965293e0f28584949708140ab4a4789f63eca51fc7810de128562868a14947b08a40b14a318c8a12041c742578042095a516c02302c52896201893e944313f450fc4fb1f11286e27d8ef6942b05fc0b64a13a1821992507c21903fd281e1d981e293f3064c1a8852c93e7003460649ed86fe1b2a4f4c41d21de0ce41d489e893d7003400b8690932b006c4ca49e9867226d41a7846e93cf1c1434a49e38b2a0f4c1e8840f08dd278604c869c93bf18dc31882d70d8127660b3853093a70acc32b426f84de181a3abc38706960cda12bc3810ead094e12b82eb04a51d5e3ab832c939f13ec6d649cb868e0c7a4e3c3e907a527061f58322937b11641fd89b484f309e4303446f88da11bc27849b787d60f424dac59507a926be0c3816c935314340c3823b02dd266e10281f2932b005468e4991875616124c3c36512e342641e1496f8e0a07da4b1c4fb1a4d258600d832e92b714cc86c49598a1a07040c1816c8eef119c3bb494f8e8a0f024a5c4fd1d452526118802302c9251e1a483208c6b142c1a383368c6718d427b8632928b142c5a0432b86fe0caa4a1c4fd1a3524fe013832e925b0fdc190492b89f63a0a494c52d0a5209e448ec4490c0d245e00a8c24922313f473c490b81d60162483c01300163092474c20b03e5236e19e83d7064122d61598676913b00841c0903906c1223e00a869a90171a6c38381f290071cfc1b048018b1214cc31c86370cd6193c18247ad88ae02b2110c22102b11e1e3c390f90c8d01a603e80688f470094197479f97ce00346d047958806101c6d1478b86ca1e261fd837d06751dfe233833706720df41fd877786ca426438f4773802e1a6a3b5c2b70cad1ace00a807d00121a4435980688ec7165c12082028ebb14cc28890d88bbf0b142ef475b81d602aa3acc75f0f650a7e13e829e8eaf0d843aac33d06ce0c7a3a9c80b0d191c4e01087128e5f0db41b0472983ee1c86384873e8e3f119c808471387020cc214fc5d3078a196422c8638827704ec14f46cb804a2652324c43d0d9517fe33e86488bfb19fc2ff45f98cfe17f209cc67f0bf1044e09c81128cc719ec33146658cf61992330c67b0cc117ee33f85fa811704f40454087827a021a074c13b01d1039609d80e481cf04ec07346478cfa191a325c67d0c951a76389869c8e131c4c38446dd8e261b72364c7130d911b6e3aa86da8d8f1d5436346af8eaa1aba38ec78b0ea51b663b586d88d671dfc35946ad8f2a1ab2269c76309a51c6e3ae84d28e2b1d6c269470d8eb2134a381c75709a50b9e38e82e68d171c6c17340078d16001a34ec69d000d1a363468006824f04dc0934089827a0222094c13702511b0634186c08ca71a1432941e3828a078a354c1450d5118ae09e862a8def1a0487d46f5889a435a376c13f21c91ba613890e28cef1a14855467584e242c2048c1450121023e0a2808e8127051404941178282045a099c13f0265161634485848caf1a1432b46738d0619da303c6870c0d04b609f812c826304fc09846718d0619d232ac6830ce5194634186708bdf1a1432a43cb8d0a194204ac14501290f264da80f0873f02044e043958f161bda1c7c2e709a6432438f437389fe3f221a0c71505cd066617387210e3d0016201846503320014181c365034b42641e241998806119481d4125872a13641c740f1810217bc078859120aa06945b185ef01e226bc34284ed09b60bf417b838b024a1d2c3bb8ad9162e43cc5aa8b5b044e082c31e8a631222256a092c1a501e202042f78703024a2d5427d819916b5069607885ef135e13b426d838b034a1d2c3bb90f306061e2444e84e309b60bdc178847712550c0e17b82fd044e13b426d838b0d0a2e945918a7115ca2e4c5cf820b122218f44ad41a58d0e03c404086830bde16442f4822906820fec3448703024a14a4295833d02e6075458084fb160e06664a6902a824b17bc07880810b2213e2078c5ef010227142f789af073e)) (q (ReplayFast.packedGroup 6 0xa8c21889a10ac22664258839b0ebd074627282f50c1217bc0a2813f028213bc0a180850cf60bc430588d10ff2269443f882f0966122c2a4859f039e075c0e981cd0dbe268448181d1149e148c29285651346264c4cc8443007a0e8c03682e48b3f050443f84e505ea18242f789a509160a9409f88d109660b240a1882f028a1fe433d81350c2206643c8868b1342167c4d1852113260e8c220838e8b3f139417a86090bde26940a1882f0886167c2fe468b826a06643bd814508621fe2308c13f11a212cc0a1882f028a1fe433d813504c6099c48189a30a4626841d285270afe264c3bc84410ebd152627282f50c1217bc09f8141010a0bc430584dd09de0bfc2a38585134215241c8899881130224352868a85e304fc0a086110c1a0bc2305c13f0282182c130c26111ad2d8e13482548e7b0a0c23588b70cb61cf2347cb4f004e1cc4196432b86fe0c84191833d06ce1a3c1954b5f85b615b40e585170ce52d6e25a8428819b02640664b598caa1a143394b55813e1a725a9c0a314852d3e013869c8d6b0e0c0dc86b496970ce41d4833a8197000c000811b019526764ce846921752d1e2478376968b03f40fa4b43802a0e0c47d4b418e7e0d92099c2cb02b204cc0ab4af786fe2bdc80a4b3f878641dc30c4b378a160d1c29649b985f604fc177814301b226e406d47938cce1e4a599c513038a15d2597ca8709fa2a4a40ec4072069030609f8143103a03044724b2b8a0213f45ca4b299686140c5694b25867a05cc2974b2389f62a4a58fcb8709f62e0258ecb870a022cd2570c50509fa2b821edc13f02860f6a58bc6010b7d2c4e2828adc961f1b3438c4b0b854a191a583c4eb09ba145c28c842e960718042974b018b1a07fa57fc06b14a12bee4f381f68c4f189c3384af384e209a40b74ae9842e055a17ec48d096a0bf21dac351066d078e0298059076a078a4c6c021070220b226bc05900a6111c1da83c88863075c1d2857e81cf099c22180e7131a0222216c43109ae10b22fdc447084d04a603582c502510b3e13385fa81af166406b8203025704ac167813108322ba206bc59905aa035c0988ae989760f524d3c0a1134d2b5627b84f302e205bc0ff8203059a076c138821506092b26226844506712ab628c847908ee12dc20a833a9477135427083908ca70acc3294577867615d42bb85330cf127e61b68362848f091c0b849e9880a0f020bec17d0a1a28540ab8ac9009705bc1698269009527961e5865709aa12443398638936726cc4f1c9e307060e1479b49e39e8e0e0479e49d785ba131c09849c3892217ba4d9cd451a7a0dfc69f498782fe09d40ab49858a120e7a4bdc6330c72162432b496989860b5c32a44db896a136a4a6c4c1152124d623289868e1b1c3432341e58a16064c0f2815500ae1d5c0f1418f831e055a499c445085d249624a83c8924711941e24379874e0e421bac37909c20dd248dc4c30ce1246613b80d8921b14640b8430388ca0c0a462c4030eed025604a81eb0b0a144c453c18902d9228e29a85130af5136e22384da85530e0c1b2413384d60aa206bc2d501ae1304099485f85aa13140928391026614641d480d7067120ce1c186b586ca1ad403c48018a6a071428988010e360b540984801898a131c2bd42a983c20aa418247ef82fe143429747e7828a050c3f347eb827e050c57447e782fa014a3f1c141028642723e4c29308e9153628a854c8f7f05040a180aa8f63051409f814310661efc036881e8e9716641e847358a320cda38dc1c50a2605c2376c4c102591b2606783310d921cc2371c50f0cce179a370c59704011af62cb81fe8d1308ac04d86878d32058a342c5331559134626684cf09a2183416089f88d07107c2c883d08cf312fc16b85e50ca9173e15b85ee8b93172403080650fc5172642f80630f9116ce2ae85848a3716142f7851b0a6616c686c86568a9b109419d454589821bb22a0c5b1056613e429985ee89e303bc1ab805483b3163c842404b80960762276c04b13d113a6025880089c7012c4f1446f809611ba26dc04b0d790fe60258678868b012c1a243c9809613c2182c04b06090e862e7855685ef008419642f18ec223e2130c0f71109074649989350c1624c2078c7b10afd02060b98156809703c40e8905100961a24342868309da138c26d808108e618cc0ce81a105e20f24813839105ee1c6c37085450a82275a0f8c4b30592437a078c1d104c203c40f84081810227121cfc58f20a90dc63d58664860320f445380fd11450bf61e3847285ef153448686890a9a1cd20f8c4fd169503c62d980f083a303c44628261173a1d2c0f88b008097012c0e842f18d121a141788919124a14f449142f183561a2434289e50601098607882f104c216cc17b84ff15a90bc613082f109fa03c42d984fb16890bde27e826085e3098487980f10e9625344bd839f09da138c2d983710c1228ec34284db08e20bc42328afb171a07443f7860b12d10bc6078874b129a25ec1cf84ed09c616cc1b88a3b05e21b8c3f3836912362bcc1168b1285e3253430482f705e20a52130c60901e228ec34384e309b62bfc2388b8308ca2c0c3a582fd129a2c7c4bd826117321fac1d089850fce17244e142fd94762e0c23284e30c12136c23880f10b662cfc276837109d22e5c1fc83d905fa26ca581c0f1118b) (ReplayFast.packedGroup 6 0x4ec08fc123023e0b9c49380e482770a9424583a503ae110c133838f023a04ea0ddc1d30112050c417814110fe05143fc813f11a2074427582fb026a0bd427282bb0376098c12c825f1206257c4aa85230a72268404283a509660a6432b86070a4e1d842e38993091611040f84299828620bc0a0887f027e234409a859d0b7216dc4cf8761091210f438641d3811204fc46881d102820bd427784e505fe1a0433d867d13ea268404287610c3e16142af85b08377022417082bb0376050c417814110fe05143fc813f11a2074409a82f509ca0bfc17389370e32249c13290f9072a264c14c8903007619244cf81d30cae1d84290848b0bfe05ec4d081470a7e06cc489429981120b8415d81bb05310b8609f88d102820b2416180850a72257a15dc141011221fc09f88d105ea139414e82a512aa176c3b04299828620bc0a287f9026a0b9c13285271325099649384410c85074e2ce85b50ec2122c32341bb828a1fe40e981d71206148c4d0408983a2051409f8135028215240dd80f505321f7404484c9099e133421e84390882110c47888f311be23dc13282a3010a0aec170819903a6075c450852511e90b8609f82630a4e228215dc4eb05f604fc3da87a90cc6171c303859d0b6a1982151c4eb09ba0bec17785d9050b2d643034265827e050415d82c1118614e40424089827e06ec07a81450fba0a642a4813502820a14450803b03a6098c1518085011223d434083a505c20aec461853911ee263c13181d3007604fc0a082f505fe017c18080e903661b3c0a386f904c90b86131840a8113051409f87dd026a13bc17f85850ac212bc47388b307361c5c15e89ef01110a8e2a48263028a04fc07a87dd053204d433d82c108150a1609f81bb01ea05143ee854903a204d40a082f509ca190414282e104b2099c12f88c311ee22ec29188f5074a14e404282a30b8e177447984ab0cc61ecc3af859f0bb716dc32b42a3827e050407a8539010a05143ee83a5053213ac09a86a704de167c47c86330b3a2eac32387a50f4e0a8c3af865f086114e627584dd05de176c5ac826e850b06ec07a813f03a2050414282bd05760b0445988c3010a059c25788f50cfe23e42b185690a72195626e82fb05de195412785970c6d14e633385391735158e26e82ef0ac519fe17a84e50bde16ce0e786568ac719cc338858f046512be27782ff0ac61612142c1bb01ea19040a2813f0fba074409a814105ea13bc27282ff050a07340eb88b311ea16cc2c285250a8e15942b188df11ce02144bd83a3095e17bc332859f0eb10a160dd80f50c82051409f87dd0532152409a87190d9a190c46f82850a4e23da330c64711f10a160dd80f5027e15240a287dd026a190414c87190d9a190c46f852511ea0d0438881990f521e4417a84e5050a195c2ce85fc850b06ec14c80f503a204fc0a0859f11f217fc32385a30a7e167445d83010cea07b41424643807a03a2320c13f0d0219fc47a852311ed18fe2db85b50161102e01d81d3161e03a20ddc1410376226427282f50bde195c2c481cf057f14dc31c41cf89ba0bbc30f843b16b106ee09f814110a20afc0a287cd0a9213bc31d829b0816225c13384430c8218cc0dd81cf039a075c4308869112a158c52741bb8c7618cc22182670cfa05040a287cd027e214426e813505de06641a087910ef61bfc2fc85c70ce6151c31f907d112a15842b1889110d201b40dd4641828204fc0e884dd05de2e6c3208655010a04fc0a08851096619f40a287cd026a198444a81d7074a06641c787910c8617f2330c13f02822144259867d028a1f3409a84ef05fe16142a386650f5e1ecc3da90c3033217f40e6864310d21d7c2b2839b1121190633e8141028a1f340e8813f026a13bc2e385f90f0a1e443d58199039e07340eb886110d2225452785630a8e1984042440b8c761524205863303a205040a287cd0c1e286401e803b1116149c42e460f828a050c2ea852700a517560a2814300a912b602d803b1431102e31d84eb09ba0bec177840b0ce6195430385330b1218da205c63b027e0504428854903a2050c2ea85db0bb221c406e80bb154208ce29b863683a31374177860903a21954338850f0466175484742818e2a1c74205423383a2139417a86090bde04fc0a082330502040c07e860f10ad0a0630484dd05de19542e38671028a05042f28281095a03dc3e383a5073622042b0887885030a041724611828a04fc3e981d711a5179609f814111aa03dc4414261827e050413044ad828a04fc3e983a50736234c2b088ca85cb04fc0a08143102603dc40c428188c6117413fc13505e108ce30484dd05de074432a85c70ce2139417a85ef027e0504172828304fe0a043088233112e03d447b42338a92171c0a28135028219fc13384430bf21e143c687910e1e0a8c0cc864105e21a2c07a84b1095a047c3e68891112608cc0e6856f0bca218a345c547028a04fc3ee8431039a23d42b188b28c83151c0a2813f0c7e03d43ee8431073623d42b088e68c7f151c0a281410f9a10c41cd88950ac22242308c4e505ea18242f7813f0282167c44c863f0c822e54305c5350875167e07a848b11f1152609f81410286208407a881485e319fc133844321890b962a38145027e04d40a0814311a21fe44d2887f105e268c33e848b04ce110c2fc878d0f1e)))) (q (q (q (ReplayFast.packedGroup 6 0x15942908085107e215416081cd04ce284a015c08903a2051409f813502820bd427784e505fe0b9401588450fa6048c03685e504ce021c26583a507360e8c46988cb118e161407285650a36151c04288a904c20b1c0e682a51425021e04482e500da17942218267024604fc0a0802b108a120c0a287d3026a021c04284a509a61b4c07886430242231c01d8525113d03c604482e500da17942218135027e050401588450906048c0438085094a1d7c3bc878f04ce05143e988d30bfa13ec37b408781120b9403685e5027e050401588450906137409a82ef01e2021c33985c705e1021e091808905ca01b42f28443027e05040158845090604d407884d30da61dd43af878f04ce05143e9813b119604a4257810f115217f413081cd00de16843218087119a04744634129827e00ac2a3812301120b9403685e5088605044228483026a03c43af8779025104ee2a3812301120b9403685e5088604fc0a0802b108a120c09a80f10ebe1de4072812991a618442bf41218da603a2088c67309ba13bc1c5841b16c903c6015813f0112128c46580e50942233c172806d0bca110c13381450fa6137427782ef01e219cc2e385f90f1e0994463833314f103c6015813f11a60224172806d0bca110c1338141108a120c0a287d303a2151c283810f086209843b882a521f204442ff85a10b4614f429f88cd11722324078830081cb13bc17f85610b0901b6091813f005602240a080e5024201b425084a5119e0a8c0424123827e00ac0e8814105ea139433d867d13ea02142d988d6824304fc015814101120b9421e84390882233446788c70546021408e85210c2204fc46980e5028a1f4c17f82ef0a4e227c01d826301161aec35083950ef205e42bf815b0a8e152c0e588a8823b04fc0a287d30282211427784e500c240c446440e5827e05143e983a50746234c29088c680db022409f81410056211424181450fa60b9409a875f09a61e9c37d86d300da234c2918521113e231c131864280db022409f81410056211424181450fa60b940e884eb05f60bd427784e50afa075c036859d0cae181c13085090bfe14f429f88c90602039446680f11172097c3219031118d03c617a84ef09ca0bfc0d9837b02a20c6c29640e5827e05143e982f505fe16ac45c81b3028e054444f803b04c605ea036c13f0282211417a84e502862c2c46b863f0cad00ae044814105ea13940a1802b0cae01b431f85e480db050404480f701ca129c09f806d010a19ec27282f50056195c2ce85ef12f60b94133844309e617cc0a281410f8e22041d2813509de139429485fd0f1e1d7c23f847d10ee40c443d402b828a050404480f70f8e039444083a503ae04fc03680850cf600ac25382e503a204d4130863309022e6c07885e504ce110c1c7875f0c8a1e3c2fe40f1828a05043e3860f143200f401d88750a4e216a073c0f10cc9039609f814100da021433d802b028a022407b87c7094e0b940e884ef05fe050c2c28547021e199413086330f5e1ecc3da84811736430c07285e50a461484256885a81cb05140a087c7026a099c22185fd0ebe19141cd819910f207342b2886480db00ac0a28141011203dc3e384a703a213ac17d813509de0bfc03688810b0a12bc2af85610ab2043c4328879023a09840e6806b073629ac53d867d0cce1a1453b860714e617942fa85f715c501b60a0808901ee0b940e884eb09ba0bec09f82ef028601b407285e50a720a8c43580dd01762a84333828481cb151c0a2814101ee1f1c1d281d70d02129c1728135088603940a08481021e2212036c08901ee05040368865005605143e384a705ca137417a84e505de19cc33880e70b8e179422181210902221432b861f0b3a047416785e10bc61e1443e886b0dca0324094406d8056022407b84dd02820bfc177806d0ce619c42e380e70bca048424088850c3e2d7c08e412181120b940a2814101ee1f1c1d284a704fd039e26e82ef0ce605140a080f70f8e0e940eb8681094e0b9409f813505ea13940a18539054621ac06e887d0176096454984390c02195c54c8a3104c101b60a2814101ee1f1c1d28681094e0b9409a85470ad215b42b7887900da047407385e50a720a8c435887d017610e42e640e78886039a08ec14105ea1394240847d110a21ec2d7865681cf05140a087c7074a075c340813501cb1d7c3bc857e805705140a0808901ee1f1c08082e503a204fc17182c90242047416282c3010a219443584af0a7222042f283a501ce00ac01d80330d36216c379867f02ce057c2b18b0d0ad2199c32a4089827e050404488d101ca268409182c9058a0214257893082470504044887f027e234427782ff01ca26842c2810f0ec20a942458547028620bc0dd89a30886099c0e981450ff2074409a8123010a12cc33287b30f6a1d7c0cc839b039a26642b28930824713bc17f8585028a1fe409f88d1026a12bc2b0893113320734258839b071d04463c385fc821f0bd427285ef0d0a195a072c143011220bc0dd89a30886099c0e9814110fe05143fc813f11a204d417a84e503ae0e9409187610bde195c2c4811101ca0a74150810f12aa244c4c780290076240c374811f8a1a4152088c13f11a2050416481cf0109039608f83a503ae0e3c17381110d42249c315811b01c9047e0eb811e8247075c2218267054a) (ReplayFast.packedGroup 6 0x11ca2fec01d0d3917e608580c903ed17de36c810a8beb0d443bf45f3a0c61e0a2f2c11b2179178e00e8b548bc308ac56345dd8bda0b5c48d45db845e03a22ecc467207d173e1c085cd8a922d020dbc38113b5022e202871e80eb046c03c8075036e022a194c3290e3d13b6012880d09d901361ec804c8b6f00845aa85b58702200a2d9c73f14f916c600980111949158608d85608b5f0df43f645a38cce18e22a5c54b0be1110e276892f088508360f3820c8b43014c354805889d308a4274459f838a06622bfc96b02c515de4c080748adb042c36d87068ad7008484a832c8ad3102411781f08ac70e140dc86b68ac31024067455f80421a6a2a5c6590aad1526010869c8a8b26241e04541845a075229fc403065d14f600d833f065914e6384879c8a47009429142f188ce0bc2198c405004a0cc2291c4051312110a28dc9e513bd0efe23389e10e920efa276c4050f4513a60e2817089a7100c19844d1896e2a6a267c3fb0509133619e83fb04cd132e20e83388993089c15880aa8213043408444b3854e098a257c09d095b1014012898a81cb0094072416b848605aa255c63d0c31129e57383c085db0bb417c8183156d129619f896089470d3402a423b847624640b74489897604b2241c37f1ad112060a1814101510d3e207834f04cd11fe16d867081a303443c8447d871a12dc25e82c488f719642f4447988ce1b9a230c46706c511460e2816c888702744f4443d848607fa21cc20b045e28e2218c20b15d9102e1058a5e8093038c02443b588260f421d4c29304c10e961a883388747119c825439b884a0ce21cac1f70c3608a432c85f0871f0a0c2349034871711d4015431b850611a456143018152114405742f18e8a0f0a173c1cd0351025e09e809685cb008c34441f1804a1b2209bc13703e10b8e28584ec85c314442bb42cf81422672164c02b09d1074e1d381d2858f162c4db4069801201a20ecc53303b102561db8094810f142404340858a120212162c59907a90b0e29a8b32857b14cc3c942bb8b1e41fa15bc58f0dc50a8e0e288a28543009c0b0429d8a221d5a14cc48b0bfd059e1688166850b146419d427f8a160ed2133c519067105f63f3817c84cb126c2e742638b32080a130c5990401097e22c83fb07a908361d6809283af0adc24b85ee83a70ea418f41d1870a06e43fb41cf88f6135423c41c18a2607040b841cd81d6255c2a280d8837706e45638557034b1d9c37741998a2e092c0b8417b8b2609140ff41798b1a17020b3c62902bf12e4338413b89ba0bbc28485070ce5048601e83a30242134a04bc1d7074a025a09ac01b080604a62338b528247145c27c411d8c3a13e2088c145027e239c402806b1281043e00e88fa81fb143c10640f18b22106c1ea40e98cb6174a073c58d04360802072c09b0d3502260c9805280db064c0aa402b80562af403684fb09fa2b143fa8aae810f180429440858c0214aa036c4ef09ca0dda01dc1a506c500ae0a2813f02820744044802b020603f43e1803b10a6075c1d2806d010e151c07280850582039a072c0870a8e01b40a080890056040c0a2813f01fa1f0c01d8853074a1a0409a82f509ca039428384310ef21d7c240847d10ae21342f786570c3e16ba043c4dd05de021c27980e901e210ec33940f181d2167404384f300da0504044802b0206051409f80fd0f8600ec42983a503ae1a040a1880f03a204d417a84e5010a25ec16085ef10ae120414d86470f4e1ea4286850b0ebe06645868b6108721104131825903a903a6043806d028202240158103028a04fc07e87c30076214c1d281d70d02050c40781d109d60bec17a84e50cae03a442b808509020a6c16080f1088614243038854810f01b40a080890056040c0a2813f01fa1f0c01d8853074a075c3408143101e074417a84ef09ca021c32b885709020a6c07480850c660b045cd853d109203c421e8441109a40c442340f1827e050c0a0880f09d604d4381838f0f5609641338663108621542e3826e81d3139417a86570ac503960a0813f0286203c21c8443109e0a8c42a408780da0504044802b0206051409f80fd0f8600ec42983a503ae1a040a1880f03a204d42ce808710ae120414d86470f4e1d7c21e84390886213442788550b720a8c420808504be1342043c4e505ea17bc043853712f5021e27282f50bde162430f84f880db02240158103028204fc07e84dd05de1284252846108be128c4278085109604440a08089005603f4081813f0946212c252808505ea13942b5806d05360a5c42b88410a82195a036c02b0112040c07e813f0282129404284a3109615bc41f82bd0a8e050c40784a1109e0a8c42a8267028a1f0c01d8853074a075c09a907c8077022401580fd020604fc0a084ef05fe161401d84a5094602142b0884a80770224015810301fa021c036813f028213bc17f8585021e215c14d84810cfa05143e18143101e074427582fb026a1d7c26987a70da6191c2ce803b108e00f407288550a46181c02d8a190cce18ca072c13f02860504407826701d100ee043813f028205143e18143101e148429288551076099c01d80e8810f04fc0a18141101e110422188470a422152036c02b027e022408180fd028213bc17f8585021e215c14d867d0a8e05143e18143101e074409a84cb07360e8c425884701ca)) (q (ReplayFast.packedGroup 6 0x1be47ea8985087211ea042c7971f510136026831b0a1a02141a590b301660ee4083850d02a61dec29c801d0bf1054e282850d016607b40a98ec30bee347a1a5c31b09fa14147d2877b002e213a042c31b009a19542fa8685010a18ec1a54655809a161c18d84fd0a0a3e9432a884e8637013418d86e90a1642cc3b8850b0ef6008c00b877f0a720d44617477b81460bc418983a28ee31dec78887711e251dee05188570dce0a0c7f246e9863613f442a88571e010c6e026850906360e7c2fac4390b0e13f4305863b1fb219546384439814621821a5c58709fa141460c86551d750c6e026898501461dec3e3831b1f59013628084fd0a0a01342fa84390a1a02cc0f686e90c121e1c0a9c17f142a05bc16981c504a22bcc4c381530fde14ac1a58a4e8dd3214429c9002887317d421c804c8beb013428085050bea143441f885302fa217422485390dd1214e76f85391d7d17d6280827789fa3eea026c501009a09dc2fa8853080e215c0948f0e84ef3c1442b8fc4809b1424026839f0a0213f428282771fa9013628485011f520e7c026478781461e1c3e68edc8873140421c8fc490c311a418d485d9ada17dc41f8fe2908308ac012840501461a545a988410dcd11264f08298820f143413f83a506a2062425e852f089210aa066c5e7020e03340fa45f7814617da42dc50d031205ba21cc407045e028c3448439002e04a46ad44399ac210e45eb817d1a39215e05180230ee5215678380231f56278439f85d91f79214e7f089e10e7e176480045f58a16008c2fa8f0e8bcb028c23482830bca269c3e987490e1207dc1158d388e1b028c760870d1d8521467f087711fc51c3614186648cab180428480a3002e1c3409482f10e0e0fec1eb85ed13361952427ceaf02fa313a3cbceaf1072313a2fac023002e17d22fcc01717c914e623380a305060a6436e8709018e278213bc0b3014614e42fc83d71e4a3b7c011862b0252081411080ad015e0fec0ab8277074a1a9684d84df022d17e623380a305061b9c2fc85f58bea30aa29cc46701460f0c17887430e92008c36b8709109e3c9218dc31b07ae14e2026c46701461dec35283d9009a0bc43a1874900461b5c384884f1e111dee2c3846701461dec1eb8655040a18ac7848539850614e2315c0230c551dee051831b05e2008c78446a59f8e1dec78240858c0228540bf87ef010a0d2c0ef463b8a1209fc1a886a48c2f180415b447b80260034761883918c50c6e3008587050611a428480a3134e0c6c3a18749040a1e5c384880f03ee18ec114847b0c2d179614184690146179229cc5870caa1fb4102863b03ea14e430c484f8506031a3acc7590f19087e2338403036d063e10f818e909b038c06e484786fe23120f7c72d0e621c1434f8a5f03de1df23c6c0272052405c196878d0541207628690b289db2074012840509da253a421c11b037215aa420c6c50206033a40ac025102920fe28b839e9077142485a44a78806129c1e087410e92405c38481ef14bd20e60c982ae905f08ac0f981f703df08140f781570cfb05cc82e44a78806129c3be46158cf619f430a44ad88ca0dfc25648218a5e07a42c2481d862e0c4422144ed861e13b240cc4fd1e3d20563a2808a9027100c41c480f8b0e2c5a3fcc0110d391fde27e8f1a80971434025463f87ae18fa3f6c5870c0216f23eec4fd1e7518fe382879903ea18fc30c41238b0e048a3e9c22f10391f3611784070d111f1e23484671f591ed62348fac89d3144c27447b38de624823d5c4fd0f551ebe28085051d291eae2808f5a8f5305cc58147a588ce0d923d1c4bf0ca11e4e2c684f88f2314e430d478f93ce1df23c6c17315091e2e13e877c8f0f34ac8598d268f0b09ac127477b85061b9a3bcc4fd1da51d860068c1e8873101c1ec876108711dd62808e828ee7101c117869516a61b1438280cf020629b23b8c22f080e0e3a3b0cae711f91d7e2808edc8eb315f42a94757803e1a645634751a02e2b1a38ec22d158d1a8620388fd04561a821e2c46501d217cc1e2471989fa3c2a38bc36b196d1c5639e878910711bee27e86fa8e231404693470f8a023b7a386c00d0ee51bfe08d810a8df7141476246f988ce25c423046f7a0c6269a374c01718f51b9e011822b15f517e600b89eb0d2a2d4c36b87050bf1031e0fb80c7021510363a8840c8dcb14047f446e38a0235f236fc5011fc51b4e27e8df68d9f13f42808df28d9b13f46db438b85de139417a829507151b262328b428d771bcc0b146b7897e19c2354c53313b91a2600e811b0d121a52353c63b0c3117de23482830bcf007408d85f70d2917762ee85e68d4b1804043852f03d22642350c7410e92405c3848a2d0d17292c52f46898d8a033a33fc78101d108860d882208ccb101c2538a6c8cc73a142c38e828cc3161c32a465f850607da32ac6010b81193630085e68c93165c840464788d60d8a0f2c35103c9075e30081590b82075c2df46458b2e4152025ca1502fe055c02581548c8708c40b14641802a2d5231fc63b0c7d17462e885c08c7f08142e1463d804608ac457456f85b615bc48d462b8456202a314c1b900f118760088ca68c231a64490456d87063ec22aac56d03ed0a6623387490e7e1e2c38f425b84b60a62086c6590aa90336102810d077602c407180cc8c1f005c5e745ff8c9a) (ReplayFast.packedGroup 6 0x4ec3f5806b15fa1f8c45c88a280d704fc0a188c702fe00a44408325027613ac277893f03aa1cc40bb869f201a0654197806b06ba22e43f2406b828a04fc3ff806b11b90cbe09d847b14d106560bf8699064a04ec27584dd084e11ec275832509ba1a64213893f0e621a7c80681b502fe00a409d84ef11720d7423e86d082ff1a6419288a102fe27ec0a1813f0276036c1fd87eb113229520bfc13f0286231c0bf819513ee004445c8a04832b04ec3f588991452004444b8af082ff008419787270e460c9409d84eb05ea13bc27282ff032a27dc3f188b903660d741bd817e832b04ec3f5889706de065444c8a2886df2264578419582760dbc18c83d7032a2b821b7c36b06de2da2463c3fb01b522be11480d8913f14d44bf48818d320c9427584dd027e050c1dc889e8fb31f8c45747cb8012288a3a1c13b0fd62a9c57e898316191a66442813a8b93009c34c82a0827704ec515813b14b21d0c22c813b1632137409f84e5028611cc2e480da8e8704ec58c813f02862aac3ec8aef01b629641fd87cb07b62c6c233871f0e8616944028b21038a04441be87a4900b0e0c3d247cb828604fc09d87d915de296406c824b15562c6426e84ef162a22841c683810f9601f450188b9110217523ecc13b15562c6426e813f09de050c0ad89b9162a29641c683810f9601f450180d901b608a41fd88988f97051409f81410f961f6407b88049187007c521448183f21202444c5070c9111ee3f188b914a211ec52e48838a1241ca3fdc06b00de23823f2c7e315b9014e0a2814300a517261fd813b07b61f92029c0530a3e17520bfc1450282172444487fb00be245209dc13b02fe04fc0a08143110518be26e84e508ed04ee0bf81ed05ea0bbc01582950b2a14dc82a813b0c5e0bd427285810cad22fe2ca811e910313ac0a284ef028622041ae48bb96ea140c56d48b98282050c1f680aa91670e04389870ba06e0d7a0bfc17f0e162c7a349c69300ed02260a28143011122be0bb8aa491570e7c1c548a986fe2b62451cae115e105fe0bf8325114207b41c585092165228627584dd027e050c44fc42701b505fe0bf870b8282050c055848107ae0814051813f0286036406d822907f61c2a44ac9e703e905fe5a8817f166a2c743ea8b128c5b18b486c417f913e225428c81ed09d60bec0a082f50286120405583f70c0e089c1a3817f0a5d0e2e26e838a913f07b44dc4899828a050c029805502e60cf40ea4897828a050c1ac80548ab3143c2f485590a51221609f81431109225609f8143084a036a449c40508122e2a3d8c4dd09de0e3409f87330f6225b405d88e491231ab4346488b845608c45934885848a0362399c733169a22145ab473387020e145b740c1827e030445f4111828a04fc3998110910b0dfc1c18a609107036c1e380aa9103062402947e5836e2c522f3c0990bcd1f365408aa7013229545408aa715de2bf43e68b088bf302742fc47d5844a1202368c145027e1b42315c09b0c551b4645586d10fca01c43ea46d1828a04fc368487f87e20fd41e4487d8b1a283a43dc4bd085505e610c8178896711642c0439b848612cc1cd486989720b120b5c51702d5125e28b824303b50f2e1e5865708da125c42841db82de076c0b846c18796270c43485ee8ce719cc36084bf058910f62c9843c90ef34c469a837f1a5d05460a885c2825b0b5406f812c85130a2437047b590ea39243da8fa290eb21d47db846b1c9521d623384651ca914c61658254876f14c40f5c3b703d5062e0d7818b02a921c600f886b0d751e5e2c682190f2d1e1616a878490d7007c34d486987ce1e1a1a0c0a10d35091e403865b068108e611c820f03fd07260e4824683c703ac0f14865849605ba386c3ef0f0e162c1e88661096a1c34217457f82b2055410281730afd126605480ad0932045a2a0c4030a81218e2c68200832b16641e885e515d2085c05681910f8e112c480408d811a06541ad805a8dff026437f4861968a0f0a066c1c70199217642e885f90be119c2348f8290bf3e342358f7890bb391c71e84651c75215e42b8e151c1611947044857a17e11ac2348eb890ab049442f84c515222432429c795080a3ad2428c59907a5077e1d5856503bd1da6341841f048a05ec05280dc8683186c3cc876884e708d411d82730681213e2c982430a2e17c23e9c26316c6098214bc7370eca201a139c23704e6036212ec29704b91f1e2cc81fe8f5b164c101449f893e045a1a0c4f503fd097612e834082d309040b441eb83d6024a3cbc13304011e1e2c583d28ee305fc0ab44db89b60c82386c7ad0b811be61b583628c27119430946e98b7214ba32ac71f2132118226dc32309b60f4a31dc321063e111449245f988d2179a2fad087136117960c98ae88bbf0814561453989fa31aa276c11900f112c627e8bc288f70cfc0bb81d4887312c42ef43a581421be2176c50d05d9025e3408096826f19ec09b439b8b2210f21a5c50b074904f628a839a824304f4090431b87ae02b20dfc4fd1831054e0e2851302d9041e27e8eae819b06fc18240858146007434a87050d8a0f5c08d80cc809b028c276850509fa1404026800d01460c5c18a86f9010a3f5428590b3020e141427e8501009a028c18b83150df23f54386847b08d20a0c2f287d316f2012a083c4fd0a0201340518317062a))) (q (q (ReplayFast.packedGroup 6 0x137427284770b320f541fd802b0022014c09f8143022214d423880b7149a11ac4718831017202d205bc01100a60bd40a1847508f602dc0fc849888f726348488ab2816b014c09f814306c6238c418873f016a1a7223ac46b0bcd11c627e8b9a82231374272847700a604fc27782ef0ce20e440888a7b17462b2c1c1811b11c10446015802d05fe0bbc08881a303962c1c27c411182222934537846b137626b42a7893a8223051409f81110e9a11ac3fd893915810f6e2028a4285fb14242f8403d86de03a451782fd155e2d24598846b00790ef62038a4280c3051409f8141114a20f403087d085fb003c17e43938fc6289a1b7c27d0c5e00aa17ec7e315a5065601584dd09ca11d205bc053027e050c05b88bd016a20a205bc053027e050c06180b7103504ee2fa869081d3137417a84e505de0a5423b802a80a700b4029802d165d014e0298a9907ee03a41b3832281d300b40748a8c81ef086c1d440e981d200ac26e84e5027611ca074c02d149203a426e84ef071a139453f80f7027611cc0d08110827700b452480e915122a4c0298a99113a0fec16384fd150d03de01680531532116423380f681d300b409d80e9154200b4029817f153104ee016805315320d8c39b873b0eca1c1409d817f8a1642ca09dc02d154229240298a9909ba13bc177813b152a0e443388195070605fc54e419589ba13942c3851509f20cec20d84710056068c088417f828a04fc32d8809100d04ee01680531532137417d84e505de14d407e8511153a13e42c6858b1506094454784710e36028c015878b150103de2c08a8e81eb086c2e140e9805a11ac53f406b83721fa2029c02d164501062c785ec807f142c82a403d805a2abc52e85e7150d00de01688b9006a29fc04f8a82806b027404c8ab88063165c1498202805f0a4c131402d806200bc00f802d00a60cf42ea89fa805f04ec442813b006a0a4c015802f08b200b4029833d09ba04fc272814301b6282c23982fd13ee27ec1fd83db06422824502836b116500d601a8143027e036a01ac3fb005a014c19e80350baa285a01ac13f0286036401b80350a6a08a4018813b05ea0bfc01e8165036a1f8c0d98481035100f629a802d02761bcc831802f13fa28644c18a0d0b3225fa01bc13f02860364114802d00a60cf401b86f10f0203a42ea8a18806f04fc0a180d9045200c40168053067a05140b18ac702e6016c4fd4035805a014c19e85d5142100c609d87eb005a2804017c053067a1752016c05302761fac0a28143005200d40178031005a006c00c87bb00822bd201ac03502761fac01e8aa700d600dc01f406b82761fac01a803d00a60cf40ca8acf00d62bc44968503160901ae01a803d02761fac01b8afd00a62a9c17f82fb005206540cb806b027e050c06d83fb14521fe452187490d7500de029813b0fd60f6c45c8af5067e2bc201ac02900a604ec3f582fb028a0bfc0a18037006a00e423e87ba807b04ec07a803d0fb203da01ec05302761fac26e814509de0bfc17781430b320f6c5598a4d113e2b041c981cb070a06e4413803d0fd103de07a813b157204fc0a180db01b20fec11481630de6418c07b845900560a4c5658465156903de55c83bd07ae1efa07ac02900a604fc0a1817f07b60364114803f008201ac3434041827e050c09d80d907b61fac26e82fb09ca0bfc0cb850b0c8a11d401581f920b100fe029813b09ba051409f814109ca050c01f80410f6e1ee407b80f50f821f243de417f80a604ec26e8145027e0504272814308f60dbc01f80410f6e1ee407b80f50f821ef4149847502fe1f8c56b417f80a604ec19f817e86df00a409d87eb05f60bfc1b7847d8fc6065a1b7c47b027613740a2813f028213941b7805300d604ec09f8143007a205c3f18ad715fe172223dc05302ee0bfc09d87eb05f600a40a3819709ba051409f814109ca11ec01e836f8f8a1f3c07a80f70fbe0dbc3f0447b8276137409f814109ca050c408881701ea03dc411882506df0a4c23b406b827e05040a1806b007a2044079881680d7051409f81410f8a03cc3e7405385fe04ec3f582fb00a600a43f1819700d6051409f814108f6005423e869914662bd41b78ad700fa05dc02387c50f9e1ab4079868c8d3311f409d847b00a600543f187eb05f604fc17a82ff05de050c1ed80d904521a6451b8a29144e02840bb800b0d0d1abe44880468d3311ec029807d001204fc0a1813b01b208a406d83fb07b611f400a87e30fd61abc34c8afd01421a5452190610d77116419787428d3305dc34c46af828604fc09d80db07f60f6c56e80a114861164234802b05262baa34cc6eb02c511f6029847b002a04ec3f187eb027e050c5538a230f962a9403e817701b2011c11486af0d7511ee526813b0fc6014c03587eb027e050c5308a1d14aa29441ed8009003205dc53480d9068208a435d432f852600aa029c06b027613ac26e813f02860cbc504888501b6109c45c805300d604ec0a1813f01b207e4596850520b22b5a029c4dd09ca00ac23b813b09d613744428143027e036c21385990a6e014a197c06b08f60cbc09d8143027e036c1fd83db0fd627f45068a01141627ec0508467118511ee0ca836f065e27dc00789fe86df28cc0078ad6865f0d442ea41958fc604ea035c143027e22bc035417f8fc622e4569406b9102) (ReplayFast.packedGroup 6 0x28400486948adf1b2c204872d0f02176a2a7c09d10cd13be120890c89d7199c299857283bb0774049410f8706043a272c4ff1c99138e27f8e6689bb08b44054447888e02da015c02b10f9136e14880b488af162c1f783d0826312ec098427b84f6115c84d42cd854e0b3405a44d78a1a09042c680e909f11346051870520c21e640fa83c30b561862263c0a3014238aa260c0a3014238ca18dc20506351206279892888fb100c4e4447b801a00445da4471870a06e4349446f8ebe3a9a1e6c3cd1d29118e2828c3088bb36ec2018dbe88831304213442b898203642164387870e02da1fcc415016d04b60968130879b1404744413d86a204f21e4c5051dc50efe2828ef6874f028c0fa439392223a021c5ce5b1cc21194739425b8a0a3dea089c25b022504fe1f6813e86f702642fe42858a320a145a584b7016d0dbe07580a9056a12621a2c50b065f43bc20e80c905e90b7625d84c10589010612584250081099e26382dd0a6e14d433840418a2a0a14133817102de149c020856f0bd50a5e1c1829706c90c6607580da830b06040c280b4860b163c29985a285ff12f418f83a702650bee28284ff1c7d0bd61e884d107a90bbe2c582e387d604fa167c35100ad09662228426849b396427f8e08833b13fc702419b89fa3b120cac4fd1ccd05160518381060504fe09f83d082870c8c190836715c9050655f82a0805700ac3cb413f8056136a066c02b019904ce015863a824300ac43f404b8056012a088c02b09ad03d6015813281d300ac56a40c980560b8a060c02b09c502fe015846e817b00ac1fc40bb80560d1205cc02b21cd02de01583c8816b00ac182403b88ca00ea042c2450f5901961c080638042203417b40618806227202ec24501c1014e78f84fb1e4900de0b98042806b1a7439f838106c900ce2859074805b1a6c3838a6c805700cc029802d09d6137417a84e505de050c0318065085e00dc23b802b04fa0a54162803500ba2d745598b610f6a2d4420382cf148602e441a405d80a61374272803708ee018c275802d00ca10bc17782f500560a54162803500660094449805d15962ad455c84651485017626e84e5006e11dc03184eb005a019421782ef05ea00ac14a82c500a6224c09f814300ba20d447980bb090225f202ec06509ba139401b847700c613ac016842f05de0bd40158295058a09f40198111024100f61c08360806f00f445c803707ae019403184eb005a1374217803300a604fc2728143006a11cc02e8b5d16a22acc5a68407077e119c41a80b911e5017603180531126009401a80330d1a1a54814906100ba0f043898a6880bb0f045b2403780ca018c275802d09ba10bc019805305f613bc1778061005609f405a803500ba13d427b85970c4609441c68085004a224c01b869b0f621bcc2bd81c5036a1f34445816480bb014c03184eb005a1374032842f00c202d401a802b04fa00cc17d8145027e0bbc149905504a202140128893105a1a3401b897320520174389888b0a262be2042c053006a0194031803316ba2c545a88ab314c2021433240b58b2a0f32030c4dd00c200f201bc03700c600cc0298a5914ee29343b98a6880cb137401684eb00c6019421589450079018e03280b500c613742728473065d02d60318065032a14240d3907281130dfc45b4037806e00f2031c02d05f60bbc031824d0066014c27584dd00ca0e2c1cf858f211a1454214805d14aa29345308a6910822962032c8b90079018e01e8517117222aa02ec73309ba13bc1c88053028603043d880c900b9018627288b908e5017605e882a806700f4019805d001e002444b89fe80bb00cc01e8a270016225c4fb4033807a0bec17a82ff05de22e43f1805d145628dc019892d00c200f419083d700a613ac17d8a410c0e1a843f78a28806700f445c805d00a60d1c0198a230236287202ec0890fc600f445c8063001228345018053005a13ac26e82fb05de09442158a17080e08bc02e4063807a1f8c45c80618a1222aa02ec145028221bc02e87f280670bbc17d82f505fe28dc029802d09d613742148a33080a051c029802d05f6051409f82ef02861f6c40f803313ee0e4c3f38a2b049a28a411588c080bf16641f780f4807b1394277837b00be00f4149802b00c6017c01e84dd09ca11cc1d487e304362ca202fc05f00c20674015406180c62c44557805300be29740a2811b027e01843eb8a2f0282212402e85e30e7e2cc422c835f00de066c456406180c62cc4517836d1675017e0318a2f00be018c0298a5d02362aba02fc05f00c1018e05a8b2a80bf051409f814100c6212402f87d680c7051409f814100ca018c3e140b585ea0bfc05a87d5036502d68388ae0807b03a41b7803d016a02fc05b412194ca11ac53d40bf80a6291451a846b017e179c50e40bf80260e4a05bca23016b03a41b7803d09ba139423b8011016a0dac55a8a6502221f8c2c088ba816b137427284770022014c17d82f505fe0bbc05b8035017e2ad45658a4d14c6119400e80b4817f050c0888a6514f602fc23588308223014c0888b6508ea2e3a088c0530bce17e42338b7c817f014c5328a690caa02fc1d140b789ba139423b801100a6051409f81430b320f5442883fb07ae02dc4f88b7d156a299404c811b0bce17f4344881b0fae118c22e872504b20c642208120816f)) (q (ReplayFast.packedGroup 6 0xd8c84c90ec89a7251431a83fb06fa0c0a24fc02109a50b7616e8a9a85730ae424f40bd87d60b1c05e831c91bb0a0c0fa48d78b320a1230fc11b045615522bac4f509ee15d219ac3e50fce0bd419a448f879e0fb424784b721b517be32d861e84cb09942f782b302b10f3e1f683ce86870d0c190427584ea247246ac109015d234e1a387b691a3142c86c44199e6a196c79740bf8b2a02dc05f841907a9233e07580b0919b164409f42858a320f4414283d49193145c078841b050a0f42463c405036d0d261a4892c918713f470648c189fa3a4245ec4fd1b8122ee008800d176106760ce8e3e91730a0c2aa48b389fa4012457ce4309f638fa456c011001a2eba455c4fd20050a9e10182a703fd1876009861c8dcb13f437248a789fa3c52452c4fd1e9d0656280819490fb08c44a48a3f0ba5193e11886888c0b13f427d84ff1d49170e2e1800f001230422e1cca100162eea2dfc5051f1914c62838574843301f423841798b1a08640bc887d04021984302853081d316340748959046a08f405a821104020ab42e1448b8b12193c2df41138916044a451c4030e2522867468e091d7201346d2489d99aa32542358cc8837b06f414380b49133102457b484f878e213c86e8166912f0d0449e4893823607c21e5c41507ce02da144c3cb05660a22448c67912d20cea445c381000922161f6814291030b1c35b873387f61cca43fc1b90bc242244334849909207fa166c27105991af60c2816c846f0e14365420f8f8602d410782370d7921ee27e8da890df066c74f47798ef23a9a433c01d15752186005800f177120864308023104121864308cff00322f32430c01f003a2182431c46708d23d32430c01517d1208600e801717a1152e114854a8a532084294415f8c02188c2f682d702bd214e28a843d887a090c424c7c5040520f612580e0850b12345648284906b0f641e04693803e1a4a418c0a110c1158601285608c7b026c31e40b98a1202e21abc4e706ad15de00485768ccb0e0c3324471804e11c2417c0b310a51a2604c8688874702841d142f181420bc20cbc4d9032d1ad600f86b49057028c0f946438046190a311c5870c4520a611280f4904f143445341c98a26072203ac02300e9209604d882e894f028c2534555813e1552373c09b0dcd12fe30085870b7a0acc330444d8bda12fc2f440b9889a0f9c2c8841b0172188a411cef3103f13fc73c481b89fe354240bc4fb1d7d20461b684652095203625e84bf0af5202627f8d328e070e141c08fd28907120c6bd409181220152213c50317c1065e27381970492109a0f3c5051aa505062818fa88223009c0a040938e062f7a048c0b70896024c04881e702211ffe2808c388ffb34b43fdc5051a2d1fe61ad80b68fe7252c76747ef8a0a36e222ec22d046211723f5c45920791fa62818fe08fcf02fc4da470382ee34d2206c40d0e051f9631b84b90c611f8e0fc89df0596093a3f0c51508360cd202dc359087e254c0c9805a8f230914042841f02ce0bf62cc82fc885f12d421784df08ed114e1228593010a145422984f8842b02842338b428423084410a80b48163086c43183ef0b0202c42498a9e8c3f1e4453643bd813a0ef208ec61f02391f7e1d88a4e8fb716441ea405b814a016a3ecc01b067e0dfc54546cd8d9a36ca3ebc5051b651f562828d9c8fa3089405747cf8036002434d47cd845a058a227c50b068e14a422780828f97102411881d089e303ac02a43718806262a1abc35709e203bc049818100b106b6005888e80d306b41b68068858314146e9425d8cf60b041b8825c8f0f126c2f744298b3209040f4c78703fd065e26c84e70851021e30084f3010e14bc0f481968f9316441a244ad813a12b23c3c7c504c51ade1f5878685a317b42f482d10d6d1f160ed817115e60b323e1c21305110f9620a83e5016d1d0e10b87428f831cac2d283628f7f0ce443d83368f7b0fb40414133876204ca3ddc599027d1ee62ca813e8f6f0fac19047b581d603622fdc3ed06410e264ab80eb047210ac2fd8320870f0e241c347b1843605ea3d4c5090f511eb620183c08f2f0fec1a5478b84362c023b9c5930e861dc610b90ca8e9b13f42808c6c8e8703d40ff473388b206da0dfc00d002606fa393c315062e0e92391cc1909f6307223dc01308f614043918725844a1dc2391c00d09fa31b213dc22507de162c2e0827b01591bae2808bc68da3313c27d8c528d7708b40e846a18b2a29c234cc36d113919f62808ffa8ccb1ff4154464da0da410412b41dd831207722bbc01500fa15dc346449782320fec07042398b2608e421e85170486125c10182cd02e118ee28a841b0c4f0f54261c3d106762d2c25b848d159202da229c4f70a2a0cec2f884c305a2159c313444588a6181a0e9c34b087e0c2413f8445092a12f40e980b68c5f0d1c285841b0671188e284864c8bfb0f5c1b383a483bb14340b683590f42015c1d981dc89d7143c27542f787020bda17fc9450c6a0d1c17f45f98d9626ac53643b587c60ed2113c38306d60d820fdc269049e0ba411341f983f207ec4ef45f5847e0a340fe41e18442055c0ac81e1016901be037816082df14640b744c9815a09a426445e3845219f22edc0eb07aa0c6425d812c8993132405645d5837a02d22d5caa9015501be037804681730cec5a580b88b47) (q (ReplayFast.packedGroup 6 0x1e1c72888851a251e1e35b82c708b20fec68881b71c991d0e2d7819d023a381c4428d088b9b13fc7358e651cbe213c72643d3823a382c42b8bf91c1e34240fec0a3168505c60ce80ad05fe04740b88e031c6e38d47148d0b111638b4440812c82e3067404380ad023a0f4c392874302e2140c73885cd1cc105c64d4824103fa05c23a1c58d09ae227c272844789fe111c72f47259c2a384c7038d091116382a1e9c19d010e02b41e984908ce30024648443d8c0210f2301c3f7125a0c8c19e836715b117b61fd87ea86570dfc2a283d7065517761758e02863b0d9c1eb831c8b9b140c6cc81dd013a17321e9c3eb07a50ef600b83bc8b9b140c7288c070806002c00d891c8b5f0bfc0ce45798b2a0cba2a6c405028914b623288fa899f0df4151446d823a345447b85cc889f0a2c35e42b191f60ac452141df8312209c1a8827f03be14b2200c2b112450e6e04e8465021d080e4d4824109de07f60ed81c3037a02d410981fc830700741de416b84860e6c86e826304060a3430180b5037a060c0b543fd905a26f447d43db848600c217ec41f05f907fe2cb824103fe1d8a1e9c429099d0f2e4488572854311b44e340e9853a04bc1a788d7079603a2144c53705120ea40fc802e84cf00941ed41bb8b222462043c0870e8504e680b90290cce14cc013905d054208a40da82bb0b5e15ea093c43f11be1e82043c0870af20674271839f01a31fd41fb84bf0f0e1fb2043c3d30a9a04742bc819d073e0ee40e788571c06028c2278e150b8e16742c386010876021c3058e071c1e009c256837f13160fec1fe84010c4617b42ee865904ce08a44e881bb11ce04e406881268acf0d9c3fa454d919e1246271844e888f39ac73284ad1b2d0f4e0ce85790e4a2334338408783a60d1c04342d18b220fac3db87ed06a60b1c1e98491088d080e2c982d10405109630085871252161c08a854d084a159c31149298a9a10942ee4925862e01922d9cb4f0b65246620d815f01e10e9e10283a685bb107c16e488d883e0aea0b1c22902c51f0641d83ef0b0218843f647598eca1d622bcc5790e87113470045798af219fc7094579815a06743a1888d1232138c08e86e90af2119449683f7067a0c8c1b384ff1c9a1f0451245799caa24942bc8c0a924b38dc0bb8541067a24b248cc74309c6233e155819c911b1d0c446819c9187411420e848f21dd223627182ef0ce11dc62818e508e8702b40ce87431c2a047422786e90ee2381a374c3471259113e3748e1084f32cdc82f844f04f1213e1bf80048ee3222c6844769895a381a3a1c19d0e4b383439284fb1c211c961778e0a8dd313ec706467f89fe39a2056c0ad2166138e28184e28ce313fc72f40c186860302056ce0d09f602b22acc14b101514be0758ab109e1133e428842f0e95131e1b4803c88ff0e0429e444d89fe38821b7c41d01a5093644686ee841f1404738419d833a141446140ada1663842054c0eb06de02a40568aa30351036606c894d01bd047608e820e8093037c0b98048823b0474392824c859b145c0bdc865033205ec0428183059910f628b85e9089a11fc0b844238cfe1cb2175c59308790ac61be84ce84e3100c252411d919e131c08e820f044a0fdc330426d8b261d0c3b8426b81d60fdc0eac3230eb602b41588914823b382448c811d0af2233a08ec4231b2a38747048c0302ee131c3b48e2b0456075448c80878a12161c300843b010e14bc175826b04e211342f48559101e047433841d5919e3874136833d068e392420281d48847382446784c712320d56284892d07ee0d541a983230fda12fc24d8787016e0474211862288a7109422944c78dd2233c427826d1c3a39744928e2b098e07bc0e98e48924b213c2f286e8909f382437488cf087e0fdc48c46e99cba1ba442741ef83de24a2374c6e9041d17d610b85f503c11ba670e8c030032249471588cf1c3a09b437481730f9a1bcc836892905fe3922374c8cf1c3a09b40ab820514be1c0481489291c920d1c041850b0dd124a6253892791b62892492c2ab119d04461c281b9022124764a788db0ea5213e6018e091c3a05dc00c826d1cba233c3b48e2b0f9a1bc43828a5f0416396c496833d0a820d1c7244769919e382448c82ab8436039c1fb80af055624541914625845a202c34d82050de6055c0b987cc85fb145c2c8868304961f6c17e85f08b4312e43128a9a81eb085c07a42fd89722a6c31284f882cf0b143a5826305fa12e40b3866715350b76162874b0f2209143b482bb05b90be6121884f04c5093e18c80eb12ae0b5412782f90b41246e25d8318882713d409f426d84da083e72d84fb1cb1058e0139029202e24fc5928162811b104c05f820f01d602323fcc173055d1c361f387f884db395c2c5826d0e19233e1368e3a8e1b04fc71d44c3919e086c38640d38b16130c06949198a06396a0f4c59903d109b627e8e5881eb1f1c07a826084ab1f1c13082cb04aa09ac136805891931644464485b8496216a3e2c367067a22a20ffc7c503fd1e263c48a42922b127408b44b58a0a3cc2223c4b5088d244e2828dd09223375c2808dfc920714145ea49018a0a3c9a47cc027157e417247bcd150702397247ac4ff189d23c62828f2891c711942358e2c825b140c71940db825a036a470c2d5026116b605185a90b5a2cfa46fc36707ae) (ReplayFast.packedGroup 6 0x3de20b1c14102c602844be8b4f0e7e1d240ba87a506fe140c27f871f1afa35ec1fd861682eb25f401384670b9a13fc6bf4163828226a44d5802701421a34304816302ea163c28483d91082102c4c8813902e605dc03185031bce242c62f4063867a018c3a9837d07f60af429082b68817028408643d989fe3d120bac0a10a921d2439883d90fd202842af870708162dcc0ba41638142009c34685890dc21424300810d1322199c15b85e907f6058a370c6090f061a147ee8f4716da05d22bec5031fb50436284855f0eda009c346838503721d5c416878d04520fec2be810d0be10f667a586e11e963d241ec8f288f070284013868d1302152439883850372158c3ab882d093e01e46f484978452125a22fc11901c105d6050855f0f061c1c37980270806173422f81749357028401882290eae13fc4d488891fa526a605084670b9d1d661c281b90eb126961c087a4934313fc4d049a389fe37b24d0c5031fd1267e27f85031af92676282881a933714146a6499389fe140c7ea498985e20f5c1918367074518e62828f6a828305041c581410c720d540e9850b0c8a13fc00f8f4f18ca027c0bb869b0de60e7c3e68fea876f08a456341418c7205041db843c92fb13fc6b443b783a60d1c28583b700321dfc5ec43b789fe26246b441418c720edc0a0497383b233a21dbc01f06821c1c37981d3076e25cc0e9801f02fe26244c881d912fa05dc27f8f450f9a3f5a4c8c4ff1fa525ce050801f0d3a1cfc40281ad08db13fc62d43b78a1619120a0c6390142007c34e873f06821c1c4b983b702822014236899312da076479d8fbd08163eea1dbc01f0d0a0edc4c98cdc876f028400f869d0e7e20140d686111322312c0b9860106b20eda4c9cfa712da3ee24c8c0a1100a1d5c7d5822d1e6d25ce00f80a112e622244028fb912da33724c7c5031ad9262617883d70105261e51e803092ff140c7a4497d986a317c2058c6092e722247d381050ead18e628288750c72211627f8ccc8c73206c050801f0d3a1cfc31c884512da05fc4b8c5031f2125b61b683a2908b13fc7bd46399ed63dbc23389f884bb089c849892082eb08b438e87cd0efa297c2e9817504b90416114803081f71164082810101f618e431b89d7057221124b4c22b0d11258e27e8ece92c33b244afc4fb1d892566051809d1b3d1c463888d1a92ab140476b494d8a0a34ea4a5c22b0ead252643d8da09277041c74d49399d3601346d1493792c6348a182c27d060924c668d801118f924a67538011195d249e41d8e969233002465748f78a023aca471c1190631237e08c8319182d235627e8d22919f3acc27d8eae9103141443ac4ff1f091fb628287eb89fe37423dbc5050f6713fc79643bb81420f5c1dd88d480b30cf402c47438a0a1d0a06ec11901b91c9628287248f0f140c676477189fe3f9a3b4c4ff20011d0e2818f888e4b13fc7c946e1924e1eb235bc83b1e65073612281cc8cff140c5e3467187ae10fa327c22903a101be009802702ee14f419f806e87b30f643d645ed8812193a2eec22d11d10ede1db80568b9b100c48445bb89fe31022d7c019003e2f522a6c50509e7140c6aa44e580322f5a271c50309fe3eea248c5090a0e3f0a236c4ff19b5113628283d2888f13fc79d443d89fe357a1e9c4ff1edd0e2e27f8d7286ab13fc7d742fb8a0a3dc2175c5051ee90ba628282d18a063dca156c5031ea506b60bb81ad0f650a7e0dc829684a3094428a850f1c9d094673785111ca5067622c901e815b00d427a84f3023a143428485070a160944056844d023a00d427984f50a1a1424283850b04a202b40ce867f0a0e142c2e6419d8a1219fc285819d09ca141c08e84ff05f6399427f80271cbe100c80a87310d3e138c01383f7087e301471781770f99067628585070a12139428184ff05f63994734829309ea13cc01886e10452277c0ce8e611a2607f620181d0833b04742dd81431a2102b67008e131c16381c70780ad0806009c80a872d0e621c1483087810d3e0674701822d01460a7c3be419d806208a45638d0880bf017c2c080e7055a270a0bdc1b9100d05c616385ed0d6d04b62c085ed08ad02b670a8e131c16381c4278e0e810f1d2c2f68850806b05c4056819d023a04b401a817b05fe021c30581fd0ee204742818d991cc20e2c4638d1283fb38547058d8f1c0e15346844087815a00d40bd8087033a0bfc09681dd023a0b4422381fc85a3385470582e91b1d05ee0ce817105a2124201ac12d033a021c0ee8171015a04740bd85dd05fe0bac86e8bfd1c6e36447168e291a16002c00d88e3013a00d2175c2ff05d638dc6c88e2d1c5212b471842e98ed2383a0bdc19d010e05c405682d102d638cc2818e02825b067404381dd02e202b412582fd0b3e05ec09682e905da047428184ff1a2239841c58c071cda13040058b4285db161c21e42e9810e05c42cf82fd015a0ba2096c08702e205ec0ce85dd06aa04b2174c3d30ce22fe20b8c171015a0674043811d03ba16bc128872505d204747298e751cc630240518465001611b2174c1dd05d213fc6888e6b1116397a174ce551802392c6878e4d192e002c00a80a310210b2e1c080210c0507f66008e4f10ea392c687800b03f909463a185af0f0e06720d9c535038a0bb438d89af04a20ba416581b303511e1e08e850309fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27c00f81eb05ce165409f801f013e1a5438280bf056613f4175834b07f6106c4b48dd685d7165409f8dcb1eea10c43e08f7285670b9c2ca853705d60d2c0b1841b05663ff2175c5370b2a271428482b30921036e20d834a817f165409f8063068a03ac1da80bf09b2036c20f82ea85cf027c00f82d78d1a405c11685590f9904de04f813685ab1cdc15442bb870621fa159c09f003e1a3480b871d0bc204546f041eb87020ff2079c03d01e6004c0078595027e33220b1c595214503ce046803d0a6e058c079883b003e027c34a870503d60acc2f6843105763f72159cde91bca08b434288e91bcd07ae04f801f0d1a405c2b1871d1bd103ce04f801f0d1a405c031853703da16541da807b01e602fc1be835b121613c40b981eb0bb617243e6841f036a14c47ee41638a6e16540b182b30b2a04fc1a2863885771a147f040f3803e1a344c0838501e50ace08a8dda82c7027c00f868d202e17844b483fb06961a847d3408d807a058c04682b30576004c00183810a6e165409f807b1b72046c15e86b685770acc01e8163011a0e042ca813f057602643f7807b80c614dc2ca80eb076a16ac05f83ef06b613c4485807b0bb605cc34983fb036a23e405482290cea0b9a159c03d011a16541598013027e3ca2159c03d02c6023415980991b7a018c2ca83b5017e0d6c48584f102e601ec23882d485670b5c350801f0d1a260419289e31e8e03ce0dc84ed056502360b1803d01ae00c40798013001e1eec66483810452007c04686a11916333c08d81b9132d03ce01e80630f86045c14980d702c60c9400f80f307020ff407c86a1024903ce018803d02c6018c3e181170752086c114829301ae0c9404686a1024a03cc3ab857c81e7007c04c8de5070a06e4079899681f303cc42580f911950b5e6de856305ab1a847a342bd881208c40f842bb8702007c1fe42b3803e0e14416875707f60a8611480e0847f107418c4163807a165409f816284171f747934163807a165429b8115007a240429b859502b6035c1d482930062130c04689d305ae220c3e941498132043a046c0630b2a0232084c50b1389023607586bf011a0c62031c595054100f6031838b00c600f4005810904162f640b18bd70a6e052441d8be28293100c0a4871e82c7004c005816317a9082e031803d001e07440fc8c8283a3004c40d410980c600f4005801302122f4c5ea82ab084d0426031803d001e004c63f8359125a042409ccd4709f6350a084c889021104c62fe894680c700f40058063026213fc632413180c600f4007813106b224b43c34137823615a2098c01310e9043632686f2821310fc3d0849506b224b429b883b0b2e0a4c01887c30cae277a031c03d0016003c001800102b6018c08681390702119c09b8977118e04c44c583fb021207640e886850a0631e20e8c38103a21a140fdcdfd09f637d20e8c1ed001e09ac4ab831919f207ec0e841098a6e00041c0846712ee002c1058109107631d2105c537107637ea084c00f19ee09ac4ab83190b1e33d44eb88e1021209f415f4131918e04c444481d9198904c66478bc5198604c467b41d185aa238453388fe827300f409c81cd801611b209cc03d00c604340e681d1001e25cc01e8063021a04e40e641d1801e074429b883b19d107460058003080608b40a481d1078219c462e41cd807a003c03181cd111232fa0e6c20b047e323420281cc847f32fc67482450061082e20181cd997e339432780308273000c20181490ce20f02098c1cd01090436005800f0026000c000810d02720e042338137095e262c4bb83fb199e2eec66982bb0452322c18c8249023204c418285548273003c0098cc8821b003c00980010f660a4c664838108ce25dc4638cd3010a322a031c03d00c604e4086820b02c61444233800f002632f411f839f19a508fe005800f0026052480883fb06962eea105c10d007a002c0ba88f503f31e842fe843e82931d243848741202e00043e6814914bd04261058003209e2b0c38383d70db604243ad417580260f4a0b1c9cb0bfa020a086c10d007904e601e800b001e004c0868137199e0bfc6288359125a04e427d8fc082830d44285877e80c7018c01e8889021a04dc2cb800f002614dc1498031040207e466e8ccf043622d44e541399f1e31ac0e98fb8826f201439b9017029a2482086c00b002613fc7d28c5b03a63dea01ec163007a0e2a07dc8a51e5500f64c2803c80c71424322403d81f6043404f81630282018c7aa803d1ea229c42c482ac807b027c1c081b902721cdc1b2803d02020d9c2b5833d0a0a0c7c795410d81f605040b18063021a009c34a870514e2162427f8fe91e9e17747f5410d804e1a3480b8981131a0e043048137021a06e43b84137931a019421a80270d1a26045a7876f0e7e0e047f881b90b660aa403c8557073a116c09b410d87f6009c192900d00f208a422f845c81f705040b1806307020c940868537052600c4444859701f6080404c812513be0ae415980f30d6a37bc11f80e70a3503ce07f80f310f104e60dc83812052405c3b2871307422b1a086cb4f0e621cfc01882290eae141444482571f0d018e01381751e86027c34a868d0e0a405c15e8fcf0b1e14242818fcd021a3f2c03187a902710f662848b02857b027c116871d11d23f2c3428fcc82eb140c2828fcd0556) (ReplayFast.packedGroup 6 0x1ef41704427868e0c7c04181c3092a0ec41bb42e19df634b41708e18884b13f478f8d3305c23882069c10901a5102e27e8d2c87ff007c4cb415f8a12057a0ebc58703ad06ee28481ba87d70c3c49243e5803e18420b5c50d02d507be05181ee84cf027413342a58132158213cc50b0849070e285827882270a9408941bd838606f21efc3df07c9099624d826487a7164431d41df8a1a077a0dfc1bf0b850f2e28b88648793051c01e426984d21f8a1c4c24107110cee00687d8818f0d9447d873b0db21c1406343398eea39e20a4c22902670a0c39488b681a71ef406940bd8c5e142c05e4111868e04cc4e540e988d623ea069c14901d2044420e850b01a6061c2818392830f1fdc77b414981d204440a48d2d01d204443fd4149830e03a408881491d0e14d409785031e490cde2c8908c829303a40888149015a0a0c23a87d71b39052607481110291061e0748111015a1ff40c38efb0a0a3a1a0c3c46b030e052414184750fa905261e48e7682230bfc28580ad02221074197833b0672034c020834b09ee0df40d9885502921ce411483371a3234ac694873d1a490cde19b83d28367142c0e284510e3614941e54149883a0cec1be80d310aa1ce411483eb029222dc39d873f0e0a0ffc0d987ae87ff3a243208c1087d70cdc282834e866f22dc39d870505a206ce141809f03ed04460d983371192044468c8cfd1a5634a4692828308d617ba088c1b3066e04420a4c70f1d51044628581df07d6052408882e112910cde19b899c8367142c46481b2869f140c7cf43378a16077c2828336822311ac45e8099021e044219bc149066713fc7ca414988d60524141809f08ea2fb45a18dd282933cbc0a48db885c30a0c23a41e98a22423a074c599027e03a41c980e902dd061e77a8db3029234b20b7c50509fe3bca074c599068a142c46b88c903d20fec114889101d2061c19980ad02de2354344894882df36843448d1a81d3142c0f4834f1192235c2cc80e902de0b82199c0ad133a235c1fd850b03d208a43448599068a1fb2170c2e106660cdc2b289d8866f0ccc28c83370ab642b219bc4810ae50b8628c833705c21494856855d02d90b8628c874705c10fae75483e389fa3b521bcc9431a4509be00e860e830f14641bc416f8c0e09bc0c3816e87a714146ac4343928a18d41f5841506860e421bcc945017b18d420a8a3b06f20e441d580bd04f10236050808c87a3305c0048ca6857b046c15e43c18be61c7a1dac3fb08ad0e7604e881485032d3c3b78731004e0dfc2d9901511f62a2c1ce84a108b610d414086810cf615421d0c0a312390e5e172814b0c550d6e007801310890cd662284fb18810c2627f8fa4860b13fc2828f8e84b713fc12d42fb880610146eb42eb89fe2f72106c27f06a213c4106890a85cf242c2f1895685bb13fc2818f5a85a3140c25a42cf8a06351a160c4ff0a063fea01ec03d015904c60988308841734ec27e8d42807f00fc6ef41eb86fe1e92082c37f11f5023634e873f0f49013e1c18360807b0234013804f007a1654082813f0a0a07aa082c04f020a00f20f5c4f30b2a04fc342812d1aa504162ca813f133504061bf83fc811b00f4027808d00ea2672046c5950a0a04fc6a540799a0213f4682406f8b021ccc22b404f80de013c01e80130016165409f85ba80df013c01e806f013e01e404681010b2a05dc05f813f020a14143508f2e820b165409f83a90436140c28282d0820300f4037809f0202165409f88f0820300f42ca813f0752086c060c5030a0a3dfa046c09f003e03041c0808d0b2a04fc231408d8d42035c19280990b2a04940808bf505ba14dc1498031011a277a080c08707520a4c053c0a701f103062ca813f0415023615c80f880f301bc027803d0132165409f808d02ee030403c86a10b2a0bec1a282c080f3007c0dc838300f22482060c595027e0302065cfa7068a3792060c1090c71023604c8595011a1a84082408d8b2a027c04c80c1011a007c0dc8383019601e637986b9208201e408082a8820b31441a28bf48197041456340c197d60d14619408d98960d145f8406f809e00f406580c1003e1a3480b86ad0d3a1cc42ca813f059e05dc03787cd20ba0b9411481eb01190b463508f96811b3734046888d1f010b3e00f81eb08d90306065804f007a0304084801f0d1a405c0bb87cd035a12444e240f3870e1f82065c04f007a03cc00f868d202e1ab434e87310b2a04fc167806f019607ac79442cf803e07ac105c505187903ce01e804f0b2a04fc06080f30212082a09bcf2f022313f47ac40f3803e1a3480b80cb82ee261a060c595027e042461d84fd189d02fe49081110de60fec82083d508b20aa2046cc3d00f706b47be40758a161654317834701820fac1ef8279066a0ec44e5404f807a023407980bf001e004c04f81ed0052165409f80cb070201ec09b82cf023608ac0f883fb07fe0f441f187e7072e053451686f320da1ae417b804f00e90b3e2ca813f1bae1f04159c5031ba904de1c081370fd5032e2ca813f001e004c06582b3059e09fc1a5816306fa106c7cc887f1bad0b3e2ca813f1eea1f0416842b38b2a04fc1a28cc68197165409f8013003e08b4159817504fe0d2c0b184bd07220eb416784a302e6038c3e686f30d8e13fc0658dd08567165409f834502e902fe01e808d01e6)) (q (ReplayFast.packedGroup 6 0x30c17f81391d12082e0088c9e8273004c0078cbc818700fc3de80c3027207ee7548011196106764f98e78827324a411780b90159030e009800f19a608bc0078cd5015a227408d88b88173046c03cc28300f102060078cd280f311ac2aa403f80f202e41a18337007d01e605c80bd027100fe01f808100f102e62888081007e02e42c88163065e18bc680845b090102e62888081007e02e4469836f00f102e601f83df01e1020605c80f5010202f40618139807e03c60698d5109f63552069c4fd0dc5020604081e88187034c05c80c3007e082a061c7f905c90206069803f0172162c1f08138807f02044c280b901ea030c040859501a600fc0fd834301e208740ce809f066e366a0fdc03f018602042ca80d303f6067403a8250833b3d8c6e3819d0941094606980810b2a030c01f81fb043a0c9404f89110af2407c22c84a104a1087600f869d069e1cfc1a2804f1bea0da46eb41fb807e020403a80f18186034c078809b072903c600f869b0de60d3c2f084951e6500fe061808101a603c41a181fb066e00fc22e809f1b2e13f46c9403f8b2a007c192869b0de6117438e803e83f702cc06180b901a607ec04d83f909fa0f9a0fdc231003e189422840f1810201d40788081019204de367813681e3034c11880c3010202e4078807501361062078c075003e1a6c379875708a2123410e40c382c6020604080f5017102060fd845b018602040fd85150b22106c06982e3096606e407884590552199439b8659202e0edc2f844b38a2a1644197862f1ba50b8e04081fb025f145409741fb8186034c171841303f612cc19b84b489673cbc79a84a108b211ac25944b581a6030c0fd82e30a023da47b084a108d638ca259c49109ea407a250c1b9003e0aa435a87370232405c37e8738868b007c34890870eae031411481190e71087610e8f9883f70b8c19b81fb01860b8c20980d3068a027c2858491a1de12441be86ef0ece3904722817b1c8d124620e8b4b21de0e44262873904522b1c7204345803e1a6c34e873f0689104e20988c2868b1db43798491070606e438e8553009e14ec7c941fb85c607ec19bc58b068907ee06180d303f6007c34d86f3091a13f4280871d20010b8e061808101a60b8c6e38dc91b860e0c0dc88070eda410402783671b8222f427d8db913823712171c3370186020406984a10b160b8c6e98dd7049a3762250c3370186020405e8136866f030c04080d30da613f46f8824d1be9030e19b80c289031444097c591065e1b3a061c5110102030c09788d306de1172097c0c3025d10663d58434825f1eac24040c3825e02040618419013e128428888c3115d12861ef81368833030c0fdc09f0329030e06980b90102030c00f869b0de614440fd88c30832126e7ce84fb1f25106600f821c83f71bcc0fd821d89ba292c3e641379baa13ec6e840c38a22007c34e873f09fa1b3c280900321de0df445b8e668103087404080d3026e116c24d80f108b2030c31784191e5d126e2c8841b0a2a007c34d862f0eda1eac79783830372152c3ab44198a023d8209bc0810172034c10e84190b16126c09f81368937007c0dc849b0ff2058224dc6f3208212cc154449589fa0c1c22882311eb910660698081043a02cc3d587bd08310876069862b040a087405c44919f2e13ec7c7448d89fa19f2040c3370172034c04083e10a2214d442c848187be10d679884fb1e590f863158205043b055c0b982e481030cdc04085110a6a21643d5420f843a055a040c0d30172083c31582050dce0a0c00f809b0d361bcc04088b2841f034c05c85110a6a21643158205003e026c34d86f3041e0206040864281e7424c56340b9821202e2062c01f070618a205cc0c5086a03c420d874b0b3218bc218848d0836057c05c83e101e510d621a805f018911c6392877888db13f4800445b866e06ea062c0c508b606ec19b80c588da031468c848108b5031628580d308da11c422d836f068610642828e971d323a4c6cf865b018910667998db91e5e1064062c231070606e443e8757018a0ffa240c8d30f6d11b6285848108b611b41a1837906862672240c50b08b611c424080d306de0d0c4a4822b01361d5c3f9448186de034c1a185050902375c7cc81b90c79120600f82d70136374c6ec84b3053d11c622d812f8a6a04ba236c45b08c7162c847424d870606e4126871c81870aa435a873701861d42159c4630a0a0aca231cdad0a0236821e6c2d10799117e2a6871088bb22f46dc445b886a18bc21844518eae04da21ac435086202f605e8944886b10c41efc1c3010625142c183de8863181421289711d41109628085051da10a1e143826087f338bc04c8dc087cf36e404c8e26872b3d7427e8f32869f3e6427e8ffc85c311ac45b82830e761c143cc8394853b0d3c75440d381a603d4069804b05c20a7428583e709960d1c771809f1c310a7627e829c87cf0f9c3de8db287cf026c218429d81a6012c1708ee9013e38820bcc5990a1605e41f383e10c4e0a741fc42e1884a034c07a82e108631ef4771442589fa034c07a8ee905c3034c025850b138a034c170843108a210d4212445183ca0bfc48b8d2c886b142c21a84cb06de0d1c50d443585fe36ca218c0d3086213f40f28c29002a34ca218c4fd084b0b8434e873f0a1636dc78f8e2121de0df445b42e1884a) (ReplayFast.packedGroup 6 0x19046a843df8a6e234421843d383da04f42dd4351813e02b21a5c2ff07a5053e0a782d684ff0bfc0168880841b1c74849804e812300b41a5835104fe083425e87bf09ce024209ec13d03ca02b21cfc38312690ac623282b08123112c26f8090827b074c1ef813d1e5214140f28e8c827b04f41cf850508250f8600f88711496202a1cfc13d07ce0f7c1f08505073e0d2c0f2840f07f63b0c116838e873f0f7c09e853703ca23440dd413d87ce0f841ef83f90a2a0e7c7c183e9027a37321f4c22b07d10fe61ef83e107ce3e041fc822d07923e0c1f4c797071d0f9e1f383e8882b13fc785441383ca0f7c016813d1141103e0f28ec087f3079474e43e987be077c0f28e7c87cf14141ef81df1ddd0f860e983df005a3de41ef802d0a0a079475c43df83a605040f283d3805a0eb401686fa875b21d474f4391803e1c9c3bd436f86260e8a1a7c7090d3e1a2c3e640b9845602e2199c4e903ed09461c1873c83870a440e2844e837714042828ebe82f3027c46e41638026004464e412f801a0f82065ca530e2d015627f8ee8807f13f4614403d85262a5a016c02d01ea058a016c02d007a00fc1e98d6e807f00b401e8d3f0b8e00fc2098d03045e00b401e81630826340c04d81e50096234c4108d31038615fa01fc03d00aa00b63de803f007a032c0164109813e0a0c128402d805a142c01e8dcd06de0d32016c03f02c6012c01e80b3005a05e41c8402d807e00f401680cb83d2162c0b6402d807e04240b181e5007a3e0c61e8f2903d216446648f81001200b408e403f82c603d401f803d064a0eb409780cb0b1614047ed412f875a00fc0848333069e06ec097434f8a1600f46f4836f0a023f82199c33303720f7c1d6803f0a1600f427e834f0e3a1bbc3b3880706fa43bc6f143df875a00fc084850b007a37ac1b786de875b00fc199801f0212142c01e8f7d1f06373479481b90f9212444438f80807f058c07a803e87230d340b6c50109fa3f5201fc1630096079401e816d007e0d3e27e8f44807f00f40b181e500960ccc0b6803f01361784379828510d505b60598c3d1e520d3c0b6434d9ef613ec7bf433382c6012c01e82878e323bba142c00d00222efa0b1c7bd02c509563d188690ca1094600f878e849f162c218423f8a0a3bba11ec505066508d62828f82805b026c141802c84271c240fb41858a06401a0b6c09b1efa252c7774163807a02f401e825a805b007401640c99d1a39f42f08ebc817b3a7405bc4fd1d7502ae2d88cc9001e3a7202bcda5079236d202acd4d09fa35a201fc4fd1fa500f601e803f05de18bc1ef403f817a00f6064803d0b3207a401f81bf069600fc01e81bf0212035c11f8055082a015c1c8827e80af0f4c270834d08ee095442880a509460eb413f4055807a166428c88d71092103c20a823d046a01541c880b70e6a271c1f48493015602bc02882130baa05b202ac5990a32212411e84e1069a2ab439a8851075a015402b80a5050e061206dc11b08d61ad2064c0f50079017e07b805e818713ec77940759bae004c6d7403d8192030c01e85150af200fc31788c902c6120420d84b300ea0fe41f3407580ea00240068c950576333a03ac3e1057601d2064c0db007901d629c8c42807b030c03a80c903ca00f2105c6ed091226d201ec0c3007e093c128803d0026082a01ece89007a3b8a128c0c30b2a0942127c0c90186018c2ca824f050a103c20a80b7069a1cd41d6818900ad094628c9054849f03240618163007e093c0e8803f083a02b422883c91d460aec12844519cf2003c659441d8026004427e8ca88193114406180c9007e10741f3841d08ba030c2ca803f0096106c26584b30576125400481e9188512560f48cce883b030c01f80c907f20044006841b07c20b8c15d81631789030e1e984a10186104c20e8451890200fa20ec0c3092a104c0f28495009600fc061841d096a000c000832f076e115c26283e7045a1144265c3e100123252262c00d00221baa25ac03f09670b8c6128009196512562508494849f107412744a1818610741a5424f847e255c3c2824e892b030c209845d837e00fa13dc27b00260034607427b9d12002c618419d920e0672061c2ff08ba079422e80c304f603c2240c8ad18fe00245ea445d88ba074c061803f03a30744498445d818600fc3de845b88b62f3c0098bd488b7002c0068d1a843b0874005800f175d08765e7800918f9030e06181e504391146141846b0efa25e42aa870700e2410445b421d843a00fc3de841b9176322c0048bec843b030c0f282ff0186087420d8c3104f61ffa20dc0c3007e003413d843487f300340088bb887cf30c40048cbc843b030c0f2821c876f0edc624801117950ede004800d19a9087610e80c3007e000c000822b076e15fc46981c393960f7c3ef81c287c32ffc0088bb2876f09ec1db434f84f60d3a197c32f188e00445e443b7869e1d3419a439589f631121a7c009001a0d1666884fb1999087617f821c86872fec0048c9285c70034171421d8186079410e43379df2004465d421d843a030a197c009001a334a10ec21d007e0b8c0258c2485c7004423d8bb6843b00fc0068009009632ca061c03f018608720a7c003000208b40a6814f12d61f3210ec21d05fe09466d0801119110876009800b001e322c0e98bb082731d8475340c3807e))) (q (q (ReplayFast.packedGroup 6 0x12bc43d4085821a00c404282cd015a14040cd837f0a7215920cdc2450f163afa042c0b301e60212086c031033600c446083c5006223540868311062a2b7c05b410d8146008405b80650d3a0c2c40140c987d624d2062c4232029022e0cd8030810b0f8c18384fd08e2213c75d405d814616ea018c05d1d8e3a8c0458ebd010a36ac04e84051a4a0e041818edb006208a44498e0e810b3af469280c51db209140188e0f01420212062c40311461cb4830871f1c1d022e02e8ebd1d8e3a4c0518ea31a4a00841c08e0f08ce25dc76c8985010b3af41c085ab1db5017604580851d3e3a2474e8d1b0192346c74e8da101e63aa442784651d4e06dc15482cd07f61cdc73c8981018a046402e40858116021429b81a11d1e165c01883c51a4208a40568eb9021a369c08d809903e2102421b8eca821b08a41208e7f021a2b1a0d0c08b010a068401883c5045202b405080f3004a10142b581f10236347a079c0ad006208a40d181f9048a369467e8d9d01e607aa0fcc3c503f223140f58e8501e634a20fccd1f1cfa07f476041a3815a0a4c1ed87630bb9068604580851d1a14dc0fc8926810b06847668e8f1d7202146d38d21034639fc06d80ac834702146d380251d723b3411c80ad11323b2a042ceb906fe3b3419281251a42096473f81b904d63b2c2c9808510ae073c4a081a3086d09ae42b829e84b3008475c837f1d9a0b34765865b015a215c0e78af713aa0fec4eb887283f30dfc0d3c8c5015906860d083c510ae12ba0d0c1a103f2069c6d88da51b3a119412c8cfc834f07e41358593010a069c21b426b9d323a341bf83cb0b56346212cc2a90e6e14243ac41f9834202b429c80a1065506860d081f9059a090c176849483f33a646cf8e8d0332119468c81b5004206dc41983fb023220f20d0c57f03420c940568857014217542e182590a99068674c8e97109e3a32081d0730945022e0d0808b1d3e346c74e80c98ab63812045c1a1011634841c28eb9004a1542045c1a10136040c0f683c506621cb439890610d3e07e441f80ad0116032468f422f801232920fcc02501a2145c84f41a18206068474f8da11d3a346c01080ad100a119c2b583fb0e6e405c0fc8e790d6a2b1c08c82a083f300840cc855d036a046441941a1820626140f683c50342369c2b08db119fa16ac6d241a1878a06847668eb91a4200840568857194e027c1418af70b9e07cc34b83fb11bd06861928125015a215c0e781a110b607e4284843f1d8639f468f83d70eb21d044d341a1815a028c1e2853104d60a0c4cc81a1033208ba135cec3184207cc658422f8a1209ac29883c506ae11045e7822f182911061e2800908820b5468f44418eb21a321abce7d181a0b5623281f284d7329463e8c9d045f11943ac82d483e7002447d410384d60d5c0f984411d4e3a741bf810283e7026c0128ecb1d7208bc204837f13da25742fc872b0e5a09f42d287050f0207cc2e985a70cb23b242c482bf08b20d92220c09b004a110428b8ec088830f14081c09b095e15a42fc810301590f161bf83851a3d0d5e04d85e1080a11041ab822f1d520f1474e45e19d9a3b2c75c837f0add0d5e1ab84419dc212b476043578882026c01283850ade145c761426b84d63a7c7538e9d06fe2314702426b84d602b41ab8ecb1cfe3ae4690810d0e390d5e04f85c306ae14e4201856b1a3e1aec73e426b815a09ac75c837f1a42329c2f0800903ba305a2f0c021013e2a2c3aa85b684d702b404f81ed0bba170c135840306af3b040fc854c84d702b42e18001064a15ac68f8ca5070a00242a28c1507ae09ac07584c906ad170e2e184030a52211c68f45dd9b5e211c6d245db8a5220b41bf8d1e8bab11f422045c39a5226a476045bb88d20a0c409432b86563b847608d2906fe16ae49a858f87ae050a195c40308820cac76184771cf915fe2bf8da68743100c1d0457f9b5e36c44278da48883110468f456b88ce40f2058c78b08ae035405841a58e3a06940bd430d93020c342b543c7810e0c94092837f04aa104c6948409139a0f1c2c0845e8afb40f420482b28af3214449982c48377017c0dd456b8e6e29f22b2c727011908461088b008a5300841c2882c861f1a7439884030a7e0c3c4a7436f86de0bc21aec35d0a5115761fd883d0ab90f2e05080a31c0501261258049079515864ac8e8f0136369a2aece9f08063a9a2adc467118d1566010851a8857107c3ed43898a1a10a212cc241047203ac1c48957085609622aac7310e7e095a220c84f1a550d5e1ab87b50882255a2a8c60312c1153648c8c1e8657100c195454b8036146a29dc021004a33f20eac3ed01d6075229cc021004e345a298c02100362f3a28dc3ed06461f14190413b801204ea28bc4050655145684389810e561cdc12b44f3836a433a276c5892151137e268873a89bb1d144d344c58806247225ac24b05d9128e74a84fb1d21128631f89a68927124c7694495939e36a2249c4fb1db9124600d85cc891332a427d8cac88ef009c1c281b9113505ee1c2817a88bb0e1424f444f925e1eb2225c385151510761c28842882734ac32d8d28881f24ac74043478b32107c3c883d4863b028c34e87490e7e0d1c4a2863507f60df447e831d06c10fe617f83d287d3028c141871487cf00543c488fa87a714141e9800b0a1613fc1a580ad0532) (ReplayFast.packedGroup 6 0x306c5fc846905061b541238088851b00b405380a51a563b346588c21051a3b6c76180150012028c0a98173015a037c2668128851b00240168ecd1d860854056424b88ca4104831840106c9066e1a585190e3608a40cd80ac83333b6c6928057183504ae2808f3e81ab1c6c0a981c50a6a0bbc1f684c901aa42a41908323091e14942ba40a7814e04ac22340d98332092c06c42818db21c14140412b814e04ac21e42899f520bbc7b5423b9f8e0bbc7bb412b8256029c0eac4e305de1132095c351014e08bc05380a50256140c27f8505061207540058c4e83ab07546278faf002a223c3cd869d0e7e1d24232892321da23ec1b1843306fa121415183dd0cb21d3c309861b0f4e0a6c32541d58476005434e873f051207547d98f6d0ace0d82144c0150d3a1cfc23286c906c63dc42b38fc08477313462884650552043c39d8bef0db21c14830826f0159060634886d708d213741dd8a42814f08ec0c080a68503418413741818a0a0602139c7490e0e1b64137c0a3050611a44c1826f03ed060609e82ff0a3202941a580a3050209cc00580150302015c05185191efa1c6c01a82290506225a140c2ff0696028c09e80a504e6002c11e86c904b509ce1fc8c3c81bf005406f426f892e042a11dc2ff0f6d08be0ee844c8387144c4ad40df80fa1aba054c26f19f9029e1fc897c814b029c0528537015213b479f40a98a063a2a052c0a705fe14dc05240138026002c61d40a7838608bc11d8e9b0152029c75640a9845e08ec74d827301be144c70380a91271037e74d8d1d04e63aac75880ad0706028c49c8467100a1ddc075873b07f6037c382906104520f0c18d882a84e7028c7558c1308f6265434e873f1c0e1764757423b845e08ec45f8eac847708bc0ee8eab182626546098ca31c0e00244b68eae845f0bfc1ef4223845e30520eac56d1ab9070e0e182ff0446070c45f81dd0a6e075466c8c81177a02b466b8503042a337c66e851321b1088e0e182ff0612070c45f8503087a02b41aa81dd0a6e003c28690d918a600544b68fba8387070c31c85370a0a140c4688f7e83870fe422640a9838a200411d85370392070c35e80a90352088c857426b89fe04fc489408180260202134c37f0016006c1fe425985de0b72109cc491f36006c0964085810a3ac20fec58b215107e601881f18a261aa20eac00f00162ef20dec00f00162f020ddc5130c91068e2818768834319640d0419d98e606746fc41a188060f042e9419d8016099a0cdc2990506084a0c0cf8307a63cd20bdc44d1d3505a67618ee119620dac28086551dbe101c26b8db082cf140c27f9002827706fc74e8da118223a9c09d8ea880770dac01d413b88ca0ef209cc5031fc504ae27f8fbe81ff41048318341065222da07cc8631e96124461a40f79fe63e34634837f0a79036e28184ff1be502de29b85972159029e0168106814b23441e6408b991201046574089983e01045f34087802a04ea02cc43b1d69015e23283e68063015c0cd8ea30062021402f895480af00c4042859900ae00040dd837f010e022c044802f075208a40df81d101ee029405380b1017e06e40b98059120902c60b18e78814f0f6c1444089811606ec02b80010062021405380b1015a02dc0448af70e6e0fec80b812d01b6059c1148339158e117a06dc03100ae06ec000808b010a029c05880ad016e04b457b80f90566036c1e340f99b3a102474240b786fe34ac7438ea9016e36c2058c031010a015c0dd808b014e00041a381fb01ae02b42358af707f60c6422d819d053e04e2053c001010e029c0fd80ad08d62bdc1fd82c505f204b42be8928814f166412081fb04c604ac0b480ac811706ec02b80010a3600c202bc031010a0c9405882930752035c0568125078a022c29d80a71a3e068c73e856300ad022e018808501620f141928125005e08a405680d707520a4c29b8599068e09041348539057203e4045868d1a3e1d4473e40b18062066c0dd80b10a760682058c325037604941bf819b006202141a3825501ae02b405880890e6e40a43b280ff0a7a05a429c8af707f60c645e78c0d02f6307a0b4c599048209cc4398263054e0fec1468169016a2bdc0c0853081ff022439d879908d60dfc68d8ea70b9e196c46c80ff11dd06ee042819b006206ec74e40b19d5202c4387416982d209cc0de40a78202029c04341a3878a0a4c1ed87631d8220dc6d2419b80621eec04240c79d4600446554085810a1fcc0428d251d7a221401840b7837210741868866810b02dc042803111aa008406340b7816e0212063c4fd025a1092042c031010a031c3dc819a818f021401880c703373a7400081a0818f021401880c70002146a063c031119a02140188ec31d1a3b041e2856f1b4a329400481d5182902160188085018e3a24702809f1d3a0dfc1fe80211a35031e04287b90061021601883b9010a0dfc0cd85c703462b447448ea9015a027c2358283018e368414082fd1cf1068e466803083370214018819b1a3600840d0c12d0861066e1bf8031015a156468c8d290e7a34aa045c37f0116176a086c98d0117097c47d4085810a0d44746408580623a7475d8d1f0042176c1fd82c7102d00c6042896300610216042808a81e702840564085821a00c4042819b01e60f1429d80ad080a153c2b585b0833702140188857078a)) (q (ReplayFast.packedGroup 6 0x3fe07f80f88293100c2c7854481ff01040248031038603fc004848881ff0104024803103861c8a07cc351008203fc01080490d22169407c8ca7021a3b1207cc0ff01f2010207fc041009203fc7618eb9194a305405187cf0e0e028c09cc041009200c438d80ad0452197a07fc041004201240188eb907420764760404981fe01241ad41358702119c4c540ff8a0a012407f881a82473cac0508e26820b3df422e8f8081ff01243db80ff008201242828104821b0e04397410589fe3dec1a884310b16030207fc0410092096c44080f9935202b2024c1dd009103de38d82a3015a08a40d040eba082418c1a083290f49039634e855481b3180c02640d589fe35cc6bd8d81109e12b46bf84b51a0903061c080210219029e300858b0b7a12fc36040a59f0a14f4632406999d601f4632405d870214b2026c503009901260248861015a0124020805d00d234fc0528d4105de2532052cbd30036028405284671a8a173429a81231a9101a602482ce80bb0124020805d00d21eda04bc1c50a2614dc33384eb05460eac1c6880d0c4501a6177806901420b2c7a140698a921cfc03480a9103a26a47ab4069864a3d0c03489e30a6a070c07e80f880d33d0c2a48731093e3d2c41f860b096a153c6de405d80920b4402e804900d2026404b85031ec203546e240978082008428d804912fd01a602080690a06152439f8f491ec202a43508f6880d3010428185490e7e00847a480a902023da202ec04905a2012402e80a10559017602482ad008201242a4873f00ba01a404b859f03b2218c1338dbd0152372204bc73f00823d1c054883f1ec901a62a487310e9201a439f80211e960e0423382f1123e0d7a034c0210a7e236c3d6405d804202944bf404d89fe31b2024c049001e002c5d781bf0082012402680ad0016003c001805d0f722efc5e28bcb0702052438d405d8016003c0018001037a2efc5e2846707021c6c4bb8229179204cc0ec8bca809b06fc005800f175e0e14005800f00022efc301867e809302b404f8041009a0a0c034804900ba030404b86950e0a029c08281e68183010417780a70e0e039434d801b17be03545e640a783ee413c114871b1b050176053801b00b9029e141809f17be2f6c5ec871b01fe08a449e405d8506027c34a86d90e0a05e40fb820504521c6c6b58d7505e20eec094404980d2140c024899d05de35b42a58be0809318240608049014e006c5ed805d01a22f8a053c3f706460d9c496833d0c1222a46b380d100ba35ba034c283013e00842af85490d2a1c1c39887490e7e1b640bc81f7209e02a4103820904521c6c0348fdb18ba029c7e5845705de0fec2528f7c814f17dc1378de4812f006c481406980421a344c0855f0eda13fc2798096809b027c0208069009a029c5f28d710d2a1c1406c8d7901d6361c38d8105045223a46c540eb8676146c6ac40d9813e1a7439f81eb073a119c6c38d070b9a167c6c6404d80d2027c02080d90f7201340f881e6809b266c13489028093027c024890300360cec0528d4e8093027c5ec8d671a9a006c026833f0d1a1d4c68186ad07f6100c0248d6e81b314dc06c84ed131e03ac0ec850317c235dc09a8d8881d72f7c6ba801b0252100c41f8d8481b314dc27680c1813e263c2818be11aee006c0524069813e01042af85490e0e1cc403480c101b203ac07b810518ee3f7c23f8212820b144c23140f7827206141c0871b045223a47cf853d18f503ae1f682ef028604e206cc0d9046a26a42df40d9813e1524398802101b224b41fb833d06460d9c2db8fdf1fa214d407e853f1fc903662818fe313523fda060c09f004214a422583fb067a030422b85fb0a0a0a72060c021013e112c19e85470a921cc4060892d01b2029407b40d998c60cfc7c140c18a0631ec7f182151fed01a604f80410a921cc406c80690f7203ac28180c081d714dc0fe40c183e203aa034c04101b201a440e80c113521d0a034c53709da140c04f8021000e1ac408289a918ce33b40348fe8820b00847ed8fcd03b213147f040eb9fb63e5c23f8c7281b3010404f85490e7e1cc4010852908960fec19e85030a0a03642fd80ea81b320fc281833d020a207406c4105925a095c7f0845d1f9903ae22b81011efd036606c833f18ce07ac62f40d99efe3e2410a8c4481530e0445b409780420e142a9855700ee197404b40a78042006c5f240a588ce0412042c5490e621c4c042408b870a021a042c5291fb90106053804101160214651801103ba3a6a042c0a700823a2c0528eb71c0e0a0c04f808b1a3a3aac23a8da301d6036475a8251010a1c6c4008229063204cc33c84ce811701040538eab014a3adc703846b1d160a0c04f8c13132a347465181f300120e0c44780850e0e0cca020c0a7005a010474783cb014e00b40208e8f014a3a6474684651a3204f4607851907ce134c13d408983323af2020c13d014e0a34020834b0146146438d819b045200d468f8ca5182a0a0c00a896f0b45010602080a30695010614680a7014a091c1a5824b0f361c1c2328519015a0a0c14c861b03ee08a448681b50112022c692821d08260ac402080a881171b7405682830696119428c86410dfe002404583e9195502265e78c1b07060222123c28d014e0d2c68f8c15044602b400a85f70c821a6c34a82731b4902260168c17179e) (ReplayFast.packedGroup 6 0x47a012c513039209040ed821108dd00761dc80890036144c0098041006a007428981390a6a00946d281b30efd007600980ad0142022442b801b003a101c08d90110e821b0c27480ce8113025c00d40058036004c0448d211a52347c04b8d2b05fe3474002837d01ed022600d801300820bfc0448ead012b3b2c0dd8eb90272369c42b8409036d022600982ff01123ad400d80411c2602847608381037604e407f408985fe006c28980130082192404481390049022600d85130082192417f8013016620bc21680ad10ae073c08d880111e500966d18db11116369200dc01b004a004c1bc40258026006c01882ff1a39006e0098031004a006c7568eb51d623a6c703801300823aac1c185010eee3acc26b87948037077c01280130062006c7568eb11d36304c23d8e0700260854755401b8a3200940098041015a02247638e9f1d96305c75c847b002a006c6d384ef03fe06d442b82971d99006e1c1801b016e3b32044c5190082080c00980ad014214640128041016e215c0df813b02d2022404a839b03063b0204acda5042a2f9a012c0130062010417f82ab119d004e0128013133902160dd85130852166401681c50a6a021421780d70e95021601682c5101a15e2009c0850082025400940d785ea2a6c25c82a2810b010400980850712166413540858026010404283db02d50216009802d024a03a406c804101ae02b4282811b004222fc12a808507f61d2c1628459021e003c07c8ce907021a5c477827d0c1a098432988ec821f095408d809906f6179c39f827d04c2194c08780a91fba0e14477860d11d9043e7f2810f2011021608d80b3004200b4042800f01f233a41c0846b11ca10bc47340f99fca402428d8fa0810b026404240e981b2004c0168041081203a41c08713024a1cb436280f904aa1024059802d0082035c056811b054a23bc47282290b9610bc3e388eb10a216e413a40f9805a049420480b300820a3c10580ad0ce6046c15288ef11ca08a42e587c704c623ac13a85b90a1a18b442840e98a0a13fc0128f7a81b31414009804109fe00b42cc813f1edd02562898599211d01d63dd8040804b01043dd80138a0a004a00dc09901d1004e00d88810036004c02080751a9a02546ab802521ba354a012c2cd1a021014012856b1a1902566a681d1012a354c02080d91a0209040e481c10422117a06cc39d1a19025e0dd8040812b0dfc4628d0c80eb010411c80130036025404b80f9064a01044008139085a0bec42e80ad039e23cc08d80d900e903e600d8097012a004c00780030042217407c838106e2334a07ccf7d08fa3e0204bc01300360254001802100820a4c3b180ad05f604d405540958026006c04b809481b337644458dcc812b008442e80ad012a173439f8f8101523e8204bc04103760104149876305f6025c4c685291ef9025e050809d1b25006e009801b03ba025a06ac0030002113c29f409780160bac0058001039a0e0406c401b8026006c04b8041015a0e2c09c81bb21ba268c1bd87310e7e03541b940978036004c1c58041047202b404b804101f213fc4d084d71bd903e61bd87310e7e03547e582371f9d03561c080a90d963fe200dc1dd0035025605085488037010411c8013064a010400d8139085a02b404a85350a261e4c0d14095827206ec29a8513012a1e4c4cf4095880602840e28801004226342e6882d08d20df46f582c3023602540cd401b8026035407c8be31b0a35bc00d837f011a02b207cc04109fe3f5c1c0854f09fe068c26b8df481ab004c020850d0c8a03e427f899f01aa35a207cc01309fe03cc20180410a1a19144c680210e063f644df80ac802703e40c481a1045e004a0d0c00b03ba23d20cdc95111610666038810a83130bfc07c81df037d03e607c843d01f20bfc40d40f981f20d5407c844d0082062426b84e2831313fc6ee8fa5015a00744c44153802a262209cc2410e35047e00e809d056103e6020809705fe220407c801d013a08f4158825a81f31fb426b8430812f01042cb811e8083012404b88c10092025c0208d1901f23a244428e8c81f3012404b8e8f0082012404b8d19004200c474680ad07960e0423383711d2e167c2ad8d9e812f012404b88d50092025c68d81dd01f2025c10e40f98092025c68d80f91a420bbc49b40f983ba012402085310092025c68f8041006202b41ce846719fa17342cf8d28812f03e40568097027103e6001809701f2010402480310e3608a405680ab03f60e04099405d8042017204bc041009200c40f8804901f2025c74f861d012e010402480f91d723a7c01080ad16aa1cfc2638ec4812f066c04b847b008201240a98030812f02b40cd804100920624020804901f200c4192809708610626018819902a706240a9419980621a140cc419b8082012407c8e9d033602b41c080a30042119c1b88ea7006207142cf88270ab61e7a0cdce9d0146008434e873f134a02b20ccc0a300422d543af87490e6209c42018835183903e60ee80f8830b0e042d540f9808202b4024818501f204e4442822282730104024809f0abe1524383873f027232c4761810d1da9061607c8041009207e20a4c3810042052207fcee11b5e101418140f98082012401880f907a203fc1118185001232c40a2888b080a15342cf8c88830b00c46108145111610142a6859f17cd)))) (q (q (q (ReplayFast.packedGroup 6 0x13ec6b640e989f6362a06bc6f30e0e2092045c01b01ba022c06b82ff01be040c27d8fe11f5207bc7a440d781ba016c17f80df0b36227c06b80f70aaa03a427d869f1fea3fbc38e8f5281d3016c07b84fb01fa222c7b340df8442016c00e82170bea0c0424c891508aa0c7a045c01b01ba037c07482ff021e040c00d80dd01f2028c00d805b09f63f6c7d48c5f19ce06e404540f984421424136801d0a6a033408e8469050603e40d780b50cde15ec2b983ab071a1a8c18f83230a4a0f5c2ef8156821f09b4852410389f63f32074c0df01ba09b407440ff84421194051850904da007429a80cd01f206bc05a866f0ae615ec2c1837d071a24d4351890e81f314d4284815902aa06a4102827d052a2b0c33783d70ae6149419040e980b60bfc07b84fb0aaa03e407e8c671cc2027c074854881fb028c0c240f99ea613040c240f781b2291c00f80a309f6314c66f80f380122042074c00919d9037e06f80e781ba13ec7f140df84da035a02dc7a100da281c02d40d781ba007c06f80d709f63fdc7e380a30702050c2aa83d70d3a148c6ff8cfb06da002456f8c7b067a064c48540df81ba079406b84fb1fee31ec18e800919f503761fb892d055e1fd4112852704ca171206cc4fb1e7d035e27d8f68819f026415e40cb805a08ea064c02d0511024e18380ca8123142c04840138026024a063c58702bd02de01687be809b013439140b38012037a058c99f126d025e0b390a0812b068c249407989960c1c097407582c61142039c02d098501660a383f88093001473f4025828e012200ec191041d004e0a380128037006c691801d004a34841778942804b006c01280591a3a00c4342801c80b300740bf8025804a006c695801d06f200c429a80050036345c49680fd067a34a42018a250e5a41844c18d08804b006c0128d1c80771c9c1b74025804a006c1bc40258dd2007649b801b804a006c437801b003a009403a8eac804b0164002802500e600740bf8e7a804b001402c8e7d000a016401280791d0e007473d8465012a39e4058803b027a303400a869d0e7e0d8c1b48e808077007402c802501ce02b413e821b000a3a1c03c8465012a39e464e836b00761be41d2873b0db20eea04ace7b0fea0d241b38c0d06c6005439f869d0012327203cc0a11c0101ce02c8005081d016603c8025003a025404b8eb10a6e01cc745893b1d561fd41b3820d00b1025e00e8079004a1a1404ac0951d623aac75b80971d1609340838eb501a23a6a04bc78b0452381c1558ac701423a6c3798757062e1bda04aceb7012a3a2c75580a30a6a03f475a822d006a381a04aceb7003e039c10d827d1c0e0aac0508e9b194600440c0407980f205fc01240858506187a03cc075017a006c0128079010a04f403a81bf003e02540dc8383012e119429682970146256413c8e96812f04f474c8c210146021c6584095803e3b6c7498ea308ca028c348869d0b4a1d241b1831321d90216042878b04520aac04a81fb018e2b1c3799063015a3a7418b89a6812b3af405680a10ead0216073878b04fa08a4056885705560224063808481132b1c8498804810b028400f886b0d22023437986d70332059203cc07900ea02f203cc02500f204f40428075037d021600f80850d3a144414c80ac810b0f2c03cc58d03d101d6374802480e31194093402588620bfc0124045813a134a012c8cf003b006c0028031004a00743428e7f1d720b2c74f80451d9a0e047058857015202640db87371b4e0fec814901705ee14f419e82e7182d01161658e9f1d9a382c42b80a90b9e1cdc814831105ed010e56f831500c900760128005003a01140218e7700e23a1420181b708ce3802038c78b048a02b42ad8d9c8087001400e802500e201141c980a3006214cc07e804280e3007401280051d0e01141c0888b08ca3a141b2873b0f3201c473b80e7043609f4353880e80e301141c08031000a00744458e850a1e00942ce8663014605141fd82e11c01011600e80051cf90076012801b008a007403840738526039a038c07101e60e04010807307023b8449a804707ae050c753407390ae0dc2038c60b0061011e1c080c8808b0094022801d8b120072022c0bd004a00c4022889f0b1a3a32022c02501a23b0c7608403045a0e3c05640258862006c0128960808705247424025804a010c0228381006207640d38492808b00c44448e8c8087028c012803103b2427c0a4849280830fec1148021000e1aac348908700fa01041938047008a057407180dd00e501061148009000e1aac03e80870aee057408c884d008500962188041213e009405181852141010600d8960804b00c429a80250a1e040a012c01b213e124c012895f11164282012cec911163b7a00dc01b05de009401688ce806b007c141813300f201c44bc4025804a3aec01884fb1d7e00be2c5889e804b221400d401d94e200c200dc02d1276093c44f8030800b006c020801d0472001200ec0750037004c1bc8013003621bc00e8013005a3a6c020802d00be23da00ec013006200740208085002600c400e801b012a010200ec01d0082090c00d8013004a00bc0b540258b26214c756401d8082004c86e80308037010411c801306f20ee400d85130026010400e80351c2600946d786491dc211a44948266806b144c75a8ec1004a36bc3248ee11252) (ReplayFast.packedGroup 6 0x6c003804f006600f40098985084e01da027c007006601fc213804e8117007c00c8bdc8107118448f8478809f01fc00380330026016c027808280d30a4429b85070cd6071c2b980690b060e3426a84b712f5013e051804e8107020c116808b0da203dc66d84fb19bd022e0878d5e81073f1427d8fbc80ff2614003404f9f6613ec7d7404582e601060f18154806716241fb892d055e089453a4013800e0f2400d805b003a14dc1108041002601fc1a9803306460f5c1fa81210792006c03880b50cda26142228353067a0a4429b80270cae25ec3f280bb097613d403485850a5605cc02786f320da418c19682f7008a0dfc0414033800e261400e8537008211141a980df064a1bd4019407f800e0f2400d8221003a14dc0208071016a0a444c28321063e0fc41fa860700fd020e23c8d7480ff1a8c1bb867708e60ec4243823280831624496851f055d004e00383c9003608844c28537003a01c405a82910026138426c84e706a611cc303831f0cee18dc1d884868027001c1e4801b023a037c110801d00260c7c19183d707ea04841e4801b00e202d43368985088a0a4429b865712f61f9422c80bb097613d402081550a56293c034c0cd0af5010619e8027064a05cc2928571009e1bcc8368041065a027c4d9404f804e41740b08229036a0b7a020d06d20c60cb41e18d67070a3f2a009c0070792006c00e80df130a016c19280130dea1114019c221003a01c405a82910a6e2d1c1bb86770c6e127431984f50cd60b6c2c281a90a5619d4057401386420fd41bb4007800e0fb40098321208a0ebc177803306ee1274057820507f60d9c07a802d060e0104027806900fe3efc27d80ca80ff019c03bc0d91e7501a672884fb1c99019e323872102f1013e0168fa509f60322020c00705de0fb4190833d208a0d9c49f872b0e5a169438280410286013c0748d80809f191c022cd1309f63442020c00705de004c07a811d214e004c0bc80e71fb100ce2fd9045075e41145a383ce8027001c1f682ef003600b44c9801b0162050c271400780260374003801300b6037c0a3808b1f9235cc63280331fce0e0c0dc801f00d201dc28a82ff1f5d00ce7f68f4f113e33ac2cd8e5f001200cc04f846b0b9e3eba003c04f0026016c06f8147011601340038367063e0c8c4e5833d07ae040c0208fa51f7e357c1cf8fb88083110c022806718e23d7c6c080411bed019e0418097012a06147a2404599c632140c28cf2800f013c009805b01be051c045807f008a001c7ec8c711b023ffc73580090429001e026805b000e06ac03386b305fe313a033cd6909a6357a003c05b02aa05640b9820505fe040c6af8c4f00120134059807d10d6001c34e833d0de61c1c35887490642248403383d71eb220c4732404580fe01340228fd918e23ffc00485b2808b009c0268045035605540b98097030a316c7e9800907c9025e6b4848305aa2f7204ac027008203f462d40839bc60614682407f99c633bc6608cf319321184232828309bd013e0098221003a037c03880b500b6051c04585350a0e227c066859b006619bc2b9857b009a013c2c1837d071a1a8c25e831f06460cf429083d70bd6092403f8fa51f7e03fc79d407f8d1e110c0048bf280e306bc0c68154809f227c0198ce3198203fc6794045809a01146be8d4317ba3444141846909a2168a026c0a3014238ba022c6b318da31ac61b8c05034a0a0c2348c6f0b5a14240fa87590e01004e009804500fe006c0268fcb05563d0c7e883f701a2020c7e78fa3034a359a026c3f7087e1ba4496833d0556034407c401380fe006c02280130fea0d9c496833d009a0bfc27f804f15be35ca027c7f506ce0aac79c8d5d041a03447da404d8fea0d9c496833d04fe0462009c3f7087e1fd41b3892d067a004c026846505fe040c27f804f1abe0dfc385832c809f11943fa8367125a0cf40278adf053e1cdc80b892102ee034462a404d80260aac1fb82ff09fe01340a18d80809b359462b8f41014606b2009c2ff125a0cf415583f709fe3ee40a18d45002615040688d84808b027404a804d00fe006c0228503012e01c40e980da80e301c46fc40db81b612b42714045809a01fc00d809701621194281804505521cfc34f892102ee05341cd8bf6808b11946fc819d008a3f02026c04d013b264c00d404d812a006c17f811f020602b44c4800b009901fe00d889f00fe0fdc068858d087e02740888fd11f9e3d0c62c800b1ace04240564111813a01fc1fb808300360d5400d84ff028635ca04ec07f125a0cf41fb843f0106227c2c680d10036027407cc11109fe03e2088cc4b1f56044479b409d80fe24b419e83f7087e227c2c680d10036046c0a184ff1a862f7404e8d7e823701fc44f858d01a2006c27f83f7087e020c6278fbd1e76044600c800b01460b5a03fc07f012b268400d407f8036264c00d811b012a025c05880fd05b900ce04183f107ea0e1c01984210bae044403f4103803e040a08dc11b0035025686e811b0a0613fc0b380b1012a222c7ea411f86b21e8429783b309e1046e17f84e282333ec456f8d7481f3316c7a28fd7013b05dc2a04071813a01c2020c0a300120f84020891c81ef00241f0408b8116006c06e80f901be03a417f805b020603dc27d8be1098203cc643410f89f63582081c02709c903e627d8d7681ef)) (q (ReplayFast.packedGroup 6 0x31e46038c7b045a027c01a400d8a02003419f8045045a065404f80a4808b3f84738809f00c9010e003801f002600f40168591211a010c0ca874d091a05b404f833a807b0fbc83882af0b0201142c58151056a270a01dc5a10be100de2c88436803f00dc2f28007007600f4795800700763e146a7801f006e38f4035807f1b9d01ae009800700763e34141809f012a1fe4510403d807600dc09e807f1072004c003834d01e204dc0318465118e027201bc04d0442004c003803b0b5e00f47958d4f1f1a30fc6658e3d013e01f400482830d1a225435682050932055c0718036807b001c01d85af002600f46188f35197a048c79480f31e5900f600980070076217400385af002600f403583b700f2106c042848080d7001c02b815702e60b946e88dcd1b2625b46454057800e0814112862b026d00f600385af002601b41db848100ae00f437882af00d605cc3e6832e80db028c34a80571f2a391c66a896d1f05015e051828117fe325471f80f3023900f600380a300260d1401e80630e0e015c03c8009050605e42d68c4480af001c03688ae807b03c41a2886b00120cd201dc03b0bca013401dc03b007a015a034c09f1129015e01d88a50dca13f483882af1cbe35cc6758c65035605cc04f806880a3043408e403d90721b9201dc03b007a013410b808f0ee608840ab85f520b2126410080ef00a213d405b404d842e088400e85f5007100f601d813d0442007401e8039040a089400380770d9e18ac3d5403d8076001c009813d00ee13f4026803d00d6142c045869d00ae3d1414c8e2e80af004c34e869b0d2a18943a487070db239a41379004807b00f4078874d02da142c02b4095845640ba01dc03b010f085c110801d0bea254c01c406d8506028c00f886b03021c1c1d340398072126201dc08700da001c081803b02ae05640b981ab00ee025427e804d061e3d747348d7f07223f5a04ac4fd189e3cec6af8cdb014601a2047c2f301da1262036c06d010f254c01dc007044a00ec021406d802601b40ac806b0356055c0b980070a0213f4078874d098201a46774077850a1c9c03c406d844a00ec2808f3f1ac239441c88fa8807705b401d819480d708940eb40698d660c2c05940639f3e13ec7ca403b804e00ea01ec501115500e63528300802700f407a803d00c600b40038221022e0114009803902563c9a01cc03d0072004c0318221022e0114027c02d0083001c0214039800e00f401680130d42261403b40138026001c01e80630442045c0228418802700e4020803d00c6088408b80450b2a001c350898501e21404009809f1cda39c464d836b0419004e00980c08083010401c404587de1f42020c03d008205b201cc007007a0104078803d009e1a844c28045045a0e04110801d008201c405a802d024a018c08b8609000e056c01c806d0326078c1ba876b026e094c4b28975019e21b42a181128073023c19a8381004e16540348ccf192a06e405f809f120a00e41fe406981ee01f404f87f11c820b4c0354045800e009c2ca8e451f32027c15d8101017e375c022832e809f00f4003811d013e332435089851efa35347c081b9070a1f2c1168acd010e0ffc6e683fb11c630f2020c59507de160483882af044a05442e086210a3a13e201ec03d009e010400380fa809f00f402780410a6e2344030404f809e01043d59071055e06bc0b98221003a064c05a8069012a13f46a18f5904ba330204acf371a7e32fc61a82191e8d013e0208007009e3ca2030c0070831013e00380411a763c9c7968a5700c210640578f328083013c0208007012a14dc46886e4812b3e1429b88d11441013e020804f130a02c40f6813d000e025c04a80110961025e4c280b1000e003404ac537014623440788095012d02c64c280a3016214dc00380bb1f2602546a840bb89f623447ce809501e102c64c2853703da04f4003832f01622eec620836d017608345ea40bb98861d741ca40b1801233344688a5a814b202c34d82050de6055c0b987cd012d013e02080a3000e142c0f28985216602942808ce71fc2013c6b640a59a9a332461e8f810012025611683e0809f08b404a4041844200740038041055e0894057817303260784027810300d201dc05287cd0de613f48208d5f1f72336c1138fa4814b358c6708fab04ba3f0a027c01d0442010411281e1055e064c0b98007015e009c2c48069009e02ec3e686f30de241b43c080b109fa35cc38180a4817713f46bf8c6f1ffa0864678404f804e02ec3e686f10f0202c47c38d4f1996086461f4041800e010402740779a963dac7b78f751ee2331c1b6820c8083007411081ed00e202d44c2800702b601a41ba80c903260104216825300ee025c372822d0806129c189896680ef01dc6eb834d1aae334c7c98f8b080a1a62064c0c901961b94013834f0e6209c43a640cb812e032624d807780ee009c1a7873101e201dc45181048177355c6698f990432311a058c22d094e100c1eb85d0815f0abc0c68193044a162400e85090cc2180405783f3056e122c33380b50bd209244148b5b059102be2c485090cc218041f9848b016a19a431185e9032e0d72021c04304ed02760218f72812f1404236409580220f8203fc06d0326078a03bca1f1f09013e02182771ee5010e28084fb1edd004e1888042800f001c3dc80070792) (ReplayFast.packedGroup 6 0x40458009001e014400a80310c160cda018c059013e3862014c009002a00a4045402b8012003c0478051002a022c03a8029830a01a2010c00f011e014400480150116017403440179dc6386401c8ef8801f000c015800e802326a4034400f80da006a004c00f00060aac004400f8006023c00b800f196a00440398ef0801f005c0478049001e32d200bc08f002a022c65a805100d2025c010836b1de20054072808a8013023c0424003811e02540018015064a014c03480370116002404387a50e7641842c7847880130054010803700060c9402a8031011e022c64985011c32005c2aa802900121a7402680508007015400d8037010e00dc00a808f0116020c0018029014a00244c48e21009a014426288111c4a076401f4003802a020c04580031312005e02d8bfa800701a401b805b002a022c00181490702023c1a18c2d1852015c3d2804d03b21cec611803f0f3200d200ac03300ce005c282801b0066019c0a3801500c1019e17f803280c3023c4538016806701f40478eff00c20aac77287f506ce022c70d8033074a1954230803f0e76019c14186d9040a0eea047c02d011e0244177806080fb01f47764091805a023c776802d00fa023e048802f011e024c0454091812200dc051809c81530dfc47d825f1059028e045808302590276048803705de3bd427e8f188123024404e4093910a01a2048c0830116146c0434083804201a203bce2109fa3862036c503006e1414155882280af0d0c2338c27001232d201fc819007e3bea012c0050049014e03b8876809f0034036403f807e01cc029403f9e3e13fc7434015802e015c00a803f033e045201fc58d009d00560d58069027a022c049802d002a0144041401585c6024c1d18015007d020e5fd86b31925015e00d9071009d005e285808b005a3bc400b8db300ae3b8c09e8083096630940168ef101460f9c0344057805a114c0548057012212ca054c08b1de2020e2338e1880af00b477880570142386202bc08b08a60244612802d1de20f9c02b4017810604f46128017005a3bc404584b308923862052c4fb196d025604a80368073161c01c409f880619545298ef281073bcc041802b103d027627d8f1880cf3b940338e1a812f15242da409589f63c52047c037010f1404061408389f600da027c501006f021c01b8f05027a30ac04a804f006e3c140168f17011601a47908383013900de3fb8ef7009e3c8404b808b01063c5c01b8e228107013c79080970a36022a027c08b01063c5c0168f05009e061a041c097010e3bac051808f0d221a742d28e230e92022c0418ef70bb23c6a04ec09701160234711408f811e3bdc0088cb8811f021c0458095185604f4782808f1e463bac051806903b20614792409780d2021c01080151e0a04f4615408f810e023c782813d185602560048cb8811f00040438eeb0146022c034805902923bda043ce23010e3a0c1df8cb90f763c5c0478c2b010e3a0c007808b02a601a2047c0871d06003c04580690f763c5c4d481311e09022e0458f0f09f63c2a045c08b082a39f2045c073050d00ce15580330d0a0092042c8a71de101f627e8f0080ef01dc77e83831e0501de1c283811e1900960128031806239ea038cd591aa635344278d5680af015c696807101a501a602b806880e301c402bc0571012006c039c03301b901c669685050056006a021c07d00e601e4038804300ed01ce039807d8b3200b403e8077001a040c00d85050a0613fc03c889f00ff00b46bd8d5f1aa205c46b4407d8096001203cc079001a012c69b407981e200140038d3680ef015c177806880af015c699407182fa0012012c051004901b600380aa80d70a2c26d4069881634ca032c00d0035018e00683c90035018678084fb1e0901661878311062e0352028c051013e028c70f40519c2e02847734025804a014202bc4fb1a6d015628184ff1e350146028898500a2140c27f816f01a23c6a028c147000a01540a3800500a2016402b85030dd23c3a02bc147000a016411f4051828e001427f8f1d09fe051c0028f0109fe051c0028f1909fe051c0028f0b09fe140c0a3800502de0dfc0278d33004205243018f16809f0bbc4428d36808b00340834043801a140c00d4041800e3a2201ec00d015900ee006843080730a0c23480a320c2128201bc37f03d61cdc39d902920c20cb446d8478806b0a0c255401f883e004e2c580c707a9003600f80f5006a00340098007003e00b401e809c801b004c0038035001a007c01e8434801b003401a801f0026001c01e807f026e035c82080f10026007c01e8007069a00e40548062806b00d400f8013007a1eaa01ac0350026007c016803d008100d6006807f0026007c01e84fd0a02009c3678cef0136035c008869a803b10ac341841f12362a6a006c013003e00f4030801d0086003403880070026007c01e802d020600d461d8f771ee63dac6638e3900120a0c2358b5500d21e7402240358026007c11080b5007a00dc0038013069a018c01a88ae807338fc0288c94806b027c01a846b0b9e08b41974037800e004c110801f0a1200dc01d834d0072015c09b8063017201e201dc591083e1a0c2158249007501162d48618801b0034021c013003e00f400380f0801b004c00f803d00860034027801e801b004c00f803d005a040c280800d18be))) (q (q (ReplayFast.packedGroup 5 0x3e6200cc4af118e0e147be40178012000400688810035005601e80008027000400380130a0a01140004013800200340bd400f81420064005808d05e224241d1814f0dce0e6421984a9090a1032004c00900be0012004c009002a003c03780048013008c012807905de0024282802a801300942828009004601e42c582ef0002003c0138025079200546ac8d57113e08b46a983b50189002601180790876009427f8029001214d427b8023002e000401283c9002637c400f8ffa8027005400780230002005c01283c9017e05dc0098c6d003a37ca009c025000205dc0b982ef0025002629a84f7001e000401283c9002a00b40178d431eb23d7c0048f5c805b008c012802d005e40041778724805f13fc012402d804a00b427f8028805b000401283c9005a08f41778166805b14d401280150002093416082ef060900a629a80230002003c013802500f2141403f40238a060092010c5050049005e00b859100020034010813f08610086177802100be1edc0124021805200041cb802480271644846802509fe1414000800d1882004c2184017805200040118025002a00b4018862b004200bc00b85050d3a140c398803305de3d9c79f89ed1ec100ce7998f2713da3cba00bc017005f000400680330022009401480010046140c282859900420054016805f05d202a47cb40218042000401480310c56009412c8001001a00bc1e640178002009400380168063000400680310067026405640178a0a000400a809b004600941e4802d1e663c9c79a8231081203147978535002d00c610280290002008c01285050d1a140c0a5901705ca1a1c32182290f8e3d9c1778f328027000401283c90026029c1ec841708221c32015c0431a7500a60088025002a00040068029133a01bc2184029804a00b40ba402580ca0002010c599113d005e283885905a1001600080070009005600a8505002a005c7bd82ef1325005e27f80158002003400a82ef213d0056000800d017900460038000801f0004003800d005a24ec01681d4801306e414b825f08ed001601d8000800735447c28f950d923e3a000c00300960002001c0050003000c007807300ee002400a808b0022000c007807300420004045800908ce000c0078017007e162429b8015064a023c259818b031e01ac03480530ab62314366833720760fec01281a9036202d43348249057e18c416f84bb0bfd00960e582d904920382010c003002e1a1401f400f8006005c01f800f011e005419286850049005e010808b002a0024007808f00a20004001802b005200c40458465064a01a4029804706ca005c39d402b800600ac0398003011e) (ReplayFast.packedGroup 3 0x8427f8c41000a000400681410159000e000800d015a004405080030002003400d802100f63532001c0090002003400d84ff0142002c00880630042000a002c001000e0004006801b133a002400280210002018c42e8015002e004c0138019135217347c040198002013c004800500420004031885d002a005c006801b0026009c1c089770101001686e8017000a000400980630042007400c8d591a9a354c25687b11a010066004801d002e0014000801300c6008400a885d00321e2c3d882291b9a02246e9401d802e0004006801b0026018c01080710012008400a885d0142007423e8f81010226a200ecf7d043e)) (q (ReplayFast.packedGroup 2 0xe8c04680eb0d2a225421984850f361b640a58615021610e42e440078002001c1ad400580060084000800d000a0102005c001000e005a002c0030002001c3db400380020034001801b0a6a141c00880210a0613fc3c98f90800700240088021000200341d68001001a006c008825b00060004006801b0022) (q (ReplayFast.packedGroup 1 0x41e480210022217c27f800b000a000c7bd823d16722cf41418007001e004c09e8c40800f001400a8283001611a400080071082009c05082f10252) (ReplayFast.packedGroup 0 0x2003400d8009002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29316 : (runProg 6 (evenMask 217) (s29316,get4 s29316 0) p29316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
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
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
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
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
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
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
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
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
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
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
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
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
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
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h50 h69 h74 h85 h116 h118
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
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
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s29316 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4868,(R Z7846 u118 118),(R u1 Z3 1)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5978,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2200,(R Z6784 u77 77),Z2200,Z2200⟩,⟨(R u116 Z3080 116),(R Z7398 u77 77),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z357,Z5144,Z357,Z357⟩,⟨Z1482,Z6242,Z1482,Z1482⟩,⟨(R u48 Z2351 48),(R (R Z6892 u70 70) u71 71),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7496 u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z631,Z5362,Z631,Z631⟩,⟨(R u96 Z1656 96),(R Z6432 u118 118),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z7058 u71 71),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3555,(R Z7600 u118 118),Z3555,Z3555⟩⟩,⟨⟨Z1021,Z5696,Z1021,Z1021⟩,⟨Z1990,(R Z6634 u118 118),Z1990,Z1990⟩,⟨(R Z2866 u52 52),(R (R Z7166 u71 71) u118 118),(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z3855,(R Z7746 u101 101),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4932,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u74 Z1350 74),(R Z6040 u70 70),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2232,Z6805,Z2232,Z2232⟩,⟨Z3139,(R (R Z7418 u77 77) u118 118),Z3139,Z3139⟩⟩,⟨⟨(R u1 Z424 1),Z5203,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u32 Z1533 32),Z6290,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2402 48),(R Z6949 u70 70),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3331,(R Z7526 u118 118),Z3331,Z3331⟩⟩,⟨⟨Z738,Z5487,Z738,Z738⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z6518,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u116 Z2671 116),(R Z7088 u71 71),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3620,Z7627,Z3620,Z3620⟩⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z5743,(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨(R u48 Z2047 48),Z6696,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2958,Z7310,Z2958,Z2958⟩,⟨Z3875,Z7768,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z161,Z5060,Z161,Z161⟩,⟨Z1400,(R Z6094 u70 70),Z1400,Z1400⟩,⟨(R u48 Z2260 48),(R Z6843 u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3166,(R Z7449 u77 77),Z3166,Z3166⟩⟩,⟨⟨Z522,Z5252,Z522,Z522⟩,⟨(R u32 Z1576 32),(R Z6334 u77 77),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2434 112),(R (R Z6987 u70 70) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3399,(R Z7544 u101 101),Z3399,Z3399⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5561,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1844 u52 52),Z6556,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2750,(R Z7121 u71 71),Z2750,Z2750⟩,⟨Z3699,Z7704,Z3699,Z3699⟩⟩,⟨⟨Z1181,Z5815,Z1181,Z1181⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z6724 u70 70),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨(R Z2996 u114 114),(R Z7348 u118 118),(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z4746,Z7791,Z4746,Z4746⟩⟩⟩,⟨⟨⟨Z262,Z5097,Z262,Z262⟩,⟨(R u32 Z1426 32),(R Z6134 u71 71),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2310,(R Z6861 u101 101),Z2310,Z2310⟩,⟨Z3233,(R Z7471 u77 77),Z3233,Z3233⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5277,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1628 32),(R Z6382 u118 118),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2478 112),(R Z7007 u70 70),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3454,Z7566,Z3454,Z3454⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5661,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6598,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2821,(R Z7142 u71 71),Z2821,Z2821⟩,⟨Z3763,Z7727,Z3763,Z3763⟩⟩,⟨⟨(R u96 Z1238 96),Z5859,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2165,(R Z6745 u71 71),Z2165,Z2165⟩,⟨Z3042,Z7368,Z3042,Z3042⟩,⟨Z4794,(R Z7815 u101 101),Z4794,Z4794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4882,Z7851,(R u1 Z36 1)⟩,⟨Z1312,Z5994,Z1312,Z1312⟩,⟨Z2209,(R Z6791 u77 77),Z2209,Z2209⟩,⟨Z3105,(R (R Z7403 u77 77) u101 101),Z3105,Z3105⟩⟩,⟨⟨Z378,Z5148,Z378,Z378⟩,⟨Z1499,Z6258,Z1499,Z1499⟩,⟨(R u48 Z2361 48),(R Z6918 u70 70),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7512,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z643 u5 5),Z5423,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1723,Z6442,Z1723,Z1723⟩,⟨(R u116 (R u113 Z2603 113) 116),(R (R Z7068 u71 71) u77 77),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3561,Z7604,Z3561,Z3561⟩⟩,⟨⟨(R u116 Z1025 116),Z5701,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z2020,Z6644,Z2020,Z2020⟩,⟨(R u113 Z2924 113),(R Z7170 u71 71),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3860,Z7751,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z141,Z4993,Z141,Z141⟩,⟨Z1360,(R Z6050 u70 70),Z1360,Z1360⟩,⟨Z2237,(R Z6813 u118 118),Z2237,Z2237⟩,⟨Z3147,(R Z7435 u77 77),Z3147,Z3147⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5224,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1547 96),(R Z6300 u77 77),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2406 48),(R (R Z6954 u70 70) u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3339,Z7530,Z3339,Z3339⟩⟩,⟨⟨Z749,Z5508,Z749,Z749⟩,⟨Z1783,Z6528,Z1783,Z1783⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z7093 u71 71),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,⟨Z3644,(R Z7689 u101 101),Z3644,Z3644⟩⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),Z5749,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨(R u112 Z2061 112),Z6708,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u50 Z2964 50),(R Z7315 u118 118),(R u50 Z2964 50),(R u50 Z2964 50)⟩,⟨Z3879,(R Z7773 u101 101),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z165,Z5064,Z165,Z165⟩,⟨Z1405,(R Z6106 u71 71),Z1405,Z1405⟩,⟨(R u112 Z2274 112),Z6847,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3182,(R (R Z7453 u77 77) u101 101),Z3182,Z3182⟩⟩,⟨⟨Z531,Z5259,Z531,Z531⟩,⟨(R u32 Z1582 32),(R Z6344 u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2457 48),(R (R Z6993 u70 70) u101 101),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3430,Z7549,Z3430,Z3430⟩⟩,⟨⟨Z897,Z5577,Z897,Z897⟩,⟨Z1848,Z6566,Z1848,Z1848⟩,⟨Z2795,(R Z7126 u71 71),Z2795,Z2795⟩,⟨Z3706,(R Z7709 u101 101),Z3706,Z3706⟩⟩,⟨⟨Z1192,Z5825,Z1192,Z1192⟩,⟨Z2112,(R Z6729 u70 70),Z2112,Z2112⟩,⟨Z3005,Z7352,Z3005,Z3005⟩,⟨Z4758,(R (R Z7798 u101 101) u118 118),Z4758,Z4758⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5110,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u96 Z1440 96),(R Z6142 u71 71),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2314,Z6868,Z2314,Z2314⟩,⟨Z3250,(R (R Z7481 u77 77) u118 118),Z3250,Z3250⟩⟩,⟨⟨(R Z591 u10 10),Z5288,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1643 96),Z6396,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2482 112),(R (R Z7014 u70 70) u101 101),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3467,(R Z7583 u118 118),Z3467,Z3467⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5678,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1930,(R (R Z6610 u101 101) u118 118),Z1930,Z1930⟩,⟨Z2828,(R (R (R Z7147 u71 71) u101 101) u118 118),Z2828,Z2828⟩,⟨Z3822,Z7731,Z3822,Z3822⟩⟩,⟨⟨(R u96 Z1245 96),Z5870,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u74 Z2169 74),Z6766,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3047,(R Z7375 u101 101),Z3047,Z3047⟩,⟨Z4818,(R Z7824 u118 118),Z4818,Z4818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4905,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1337,Z6014,Z1337,Z1337⟩,⟨Z2218,Z6796,Z2218,Z2218⟩,⟨Z3121,(R Z7408 u77 77),Z3121,Z3121⟩⟩,⟨⟨(R (R Z401 u70 70) u71 71),Z5167,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨(R u85 Z1507 85),Z6268,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2377 112),(R (R Z6932 u70 70) u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3321,(R Z7517 u118 118),Z3321,Z3321⟩⟩,⟨⟨Z680,Z5453,Z680,Z680⟩,⟨(R u50 Z1728 50),Z6494,(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨(R u113 Z2613 113),(R (R (R Z7077 u71 71) u77 77) u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3589,(R Z7610 u101 101),Z3589,Z3589⟩⟩,⟨⟨(R u116 Z1030 116),Z5707,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z2027 u71 71) u101 101),Z6652,(R (R Z2027 u71 71) u101 101),(R (R Z2027 u71 71) u101 101)⟩,⟨(R u113 Z2933 113),(R Z7296 u77 77),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3864,(R Z7760 u118 118),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z151,Z5024,Z151,Z151⟩,⟨Z1380,(R Z6064 u70 70),Z1380,Z1380⟩,⟨Z2241,Z6829,Z2241,Z2241⟩,⟨Z3153,(R Z7440 u77 77),Z3153,Z3153⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5229,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1557 96),(R Z6312 u77 77),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2410 48),(R Z6958 u70 70),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3372,Z7535,Z3372,Z3372⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z5537,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z6538 u101 101),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R (R Z7099 u71 71) u101 101),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3651,Z7694,Z3651,Z3651⟩⟩,⟨⟨(R u85 Z1126 85),Z5794,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u112 Z2070 112),(R Z6715 u70 70),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2979,Z7319,Z2979,Z2979⟩,⟨Z3884,Z7778,Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z187,Z5068,Z187,Z187⟩,⟨Z1409,(R Z6114 u71 71),Z1409,Z1409⟩,⟨(R u112 Z2281 112),Z6852,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3206 u118 118),(R Z7458 u77 77),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z544,Z5263,Z544,Z544⟩,⟨(R u96 Z1602 96),Z6361,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2467 48),(R Z6998 u70 70),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3437,(R Z7558 u118 118),Z3437,Z3437⟩⟩,⟨⟨Z920,Z5586,Z920,Z920⟩,⟨(R u116 Z1854 116),Z6574,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2808 u51 51) u53 53),(R (R Z7132 u71 71) u118 118),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3716,Z7714,Z3716,Z3716⟩⟩,⟨⟨(R u32 Z1216 32),Z5829,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6735 u71 71),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7357 u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z4769,(R Z7802 u101 101),Z4769,Z4769⟩⟩⟩,⟨⟨⟨Z320,Z5133,Z320,Z320⟩,⟨(R u96 Z1450 96),(R Z6156 u71 71),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2342 u101 101),(R Z6877 u118 118),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3258,(R Z7486 u77 77),Z3258,Z3258⟩⟩,⟨⟨Z616,Z5293,Z616,Z616⟩,⟨(R u96 Z1647 96),Z6410,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2487 112),(R (R Z7029 u70 70) u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3503,Z7590,Z3503,Z3503⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5683,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R (R Z1971 u101 101) u118 118),(R Z6616 u101 101),(R (R Z1971 u101 101) u118 118),(R (R Z1971 u101 101) u118 118)⟩,⟨Z2834,(R (R Z7151 u71 71) u101 101),Z2834,Z2834⟩,⟨Z3827,Z7737,Z3827,Z3827⟩⟩,⟨⟨(R Z1275 u17 17),(R Z5923 u101 101),(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨(R u74 Z2177 74),(R Z6771 u101 101),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3051,(R Z7388 u118 118),Z3051,Z3051⟩,⟨Z4841,Z7828,Z4841,Z4841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4926,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1342,Z6026,Z1342,Z1342⟩,⟨Z2228,(R Z6801 u118 118),Z2228,Z2228⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7413 u77 77),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u1 Z417 1),Z5185,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u32 Z1522 32),Z6282,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2387 112),(R (R (R Z6941 u70 70) u77 77) u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3325,Z7521,Z3325,Z3325⟩⟩,⟨⟨Z724,Z5476,Z724,Z724⟩,⟨(R Z1734 u33 33),(R Z6502 u101 101),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2617 113),(R Z7084 u71 71),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3616,(R Z7623 u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u85 Z1070 85),Z5727,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u48 Z2032 48),(R Z6684 u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2939 113),(R Z7304 u77 77),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3870,Z7764,Z3870,Z3870⟩⟩⟩,⟨⟨⟨Z157,Z5056,Z157,Z157⟩,⟨Z1390,(R Z6076 u70 70),Z1390,Z1390⟩,⟨(R u48 Z2249 48),Z6836,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3157,(R Z7444 u77 77),Z3157,Z3157⟩⟩,⟨⟨Z517,Z5236,Z517,Z517⟩,⟨(R u96 Z1561 96),(R Z6322 u77 77),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2430 112),(R Z6968 u70 70),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3388,(R Z7539 u101 101),Z3388,Z3388⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5551,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z6549 u118 118),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u50 Z2745 50),(R Z7105 u71 71),(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3665,Z7698,Z3665,Z3665⟩⟩,⟨⟨Z1167,Z5809,Z1167,Z1167⟩,⟨Z2083,(R Z6720 u70 70),Z2083,Z2083⟩,⟨Z2988,Z7343,Z2988,Z2988⟩,⟨Z4734,(R Z7787 u118 118),Z4734,Z4734⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5072,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1419 32),(R Z6126 u71 71),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2295,(R Z6856 u101 101),Z2295,Z2295⟩,⟨Z3211,(R (R (R Z7463 u77 77) u101 101) u118 118),Z3211,Z3211⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5267,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1606 96),Z6368,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2474 112),(R Z7002 u70 70),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3446,Z7562,Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5627,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u116 Z1860 116),Z6588,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2815,(R Z7136 u71 71),Z2815,Z2815⟩,⟨Z3759,(R Z7723 u118 118),Z3759,Z3759⟩⟩,⟨⟨(R u96 Z1229 96),Z5836,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2144,(R (R Z6740 u71 71) u101 101),Z2144,Z2144⟩,⟨Z3031,Z7361,Z3031,Z3031⟩,⟨Z4776,(R (R Z7811 u101 101) u118 118),Z4776,Z4776⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z5140,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u96 Z1457 96),(R Z6164 u71 71),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2346 u77 77) u101 101),Z6881,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3264,Z7491,Z3264,Z3264⟩⟩,⟨⟨Z624,Z5305,Z624,Z624⟩,⟨(R u96 Z1652 96),(R Z6418 u101 101),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R Z7034 u70 70),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3512,Z7595,Z3512,Z3512⟩⟩,⟨⟨(R Z1014 u52 52),Z5690,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R (R Z1975 u70 70) u101 101) u118 118),(R Z6622 u101 101),(R (R (R Z1975 u70 70) u101 101) u118 118),(R (R (R Z1975 u70 70) u101 101) u118 118)⟩,⟨Z2838,(R Z7157 u71 71),Z2838,Z2838⟩,⟨Z3831,(R Z7741 u101 101),Z3831,Z3831⟩⟩,⟨⟨Z1281,(R Z5956 u70 70),Z1281,Z1281⟩,⟨Z2183,(R Z6779 u77 77),Z2183,Z2183⟩,⟨(R Z3073 u52 52),Z7392,(R Z3073 u52 52),(R Z3073 u52 52)⟩,⟨Z4854,Z7832,Z4854,Z4854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4875,(R Z7847 u118 118),(R u1 Z5 1)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5986,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2203,(R (R Z6785 u77 77) u101 101),Z2203,Z2203⟩,⟨(R u116 Z3087 116),(R Z7400 u77 77),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z359,Z5145,Z359,Z359⟩,⟨Z1485,Z6250,Z1485,Z1485⟩,⟨(R u48 Z2352 48),(R (R (R Z6893 u70 70) u71 71) u101 101),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7498,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z634,Z5368,Z634,Z634⟩,⟨(R u96 Z1657 96),Z6436,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z7060 u71 71) u101 101),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3557,Z7601,Z3557,Z3557⟩⟩,⟨⟨(R u116 Z1022 116),Z5697,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1993,(R Z6636 u118 118),Z1993,Z1993⟩,⟨(R u116 Z2872 116),(R Z7167 u71 71),(R u116 Z2872 116),(R u116 Z2872 116)⟩,⟨Z3856,(R Z7747 u101 101),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4941,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u74 Z1352 74),(R (R Z6042 u70 70) u77 77),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2234,Z6807,Z2234,Z2234⟩,⟨Z3144,(R Z7420 u77 77),Z3144,Z3144⟩⟩,⟨⟨(R u1 Z426 1),Z5211,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1534 32),Z6292,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2403 48),(R Z6950 u70 70),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3333,Z7527,Z3333,Z3333⟩⟩,⟨⟨Z740,Z5499,Z740,Z740⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z6520,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u116 Z2672 116),(R (R Z7090 u71 71) u118 118),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3632,Z7630,Z3632,Z3632⟩⟩,⟨⟨(R u85 Z1083 85),Z5744,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u48 Z2048 48),Z6698,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2959,Z7311,Z2959,Z2959⟩,⟨Z3876,(R Z7769 u101 101),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z162,Z5061,Z162,Z162⟩,⟨Z1401,(R Z6096 u70 70),Z1401,Z1401⟩,⟨(R u48 Z2261 48),Z6844,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3175,(R Z7450 u77 77),Z3175,Z3175⟩⟩,⟨⟨Z524,Z5253,Z524,Z524⟩,⟨(R u32 Z1578 32),(R Z6336 u77 77),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2435 112),(R Z6988 u70 70),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3424,(R Z7545 u101 101),Z3424,Z3424⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5563,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1845,Z6558,Z1845,Z1845⟩,⟨(R u50 Z2751 50),(R (R Z7123 u71 71) u118 118),(R u50 Z2751 50),(R u50 Z2751 50)⟩,⟨Z3701,(R Z7705 u101 101),Z3701,Z3701⟩⟩,⟨⟨(R u85 Z1185 85),Z5816,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R (R Z2108 u33 33) u57 57),(R (R Z6726 u70 70) u118 118),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨(R Z2997 u114 114),Z7349,(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z4751,Z7792,Z4751,Z4751⟩⟩⟩,⟨⟨⟨Z263,Z5103,Z263,Z263⟩,⟨(R u32 Z1430 32),(R Z6136 u71 71),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2311,(R Z6862 u101 101),Z2311,Z2311⟩,⟨Z3234,(R Z7472 u77 77),Z3234,Z3234⟩⟩,⟨⟨Z565,Z5280,Z565,Z565⟩,⟨(R u32 Z1629 32),(R Z6384 u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2479 112),(R (R (R Z7011 u70 70) u101 101) u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3456,Z7578,Z3456,Z3456⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5671,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6600,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2822,(R Z7143 u71 71),Z2822,Z2822⟩,⟨Z3764,Z7728,Z3764,Z3764⟩⟩,⟨⟨(R u96 Z1241 96),Z5862,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u74 Z2166 74),(R Z6746 u71 71),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3043,(R (R Z7372 u101 101) u118 118),Z3043,Z3043⟩,⟨Z4803,(R Z7816 u101 101),Z4803,Z4803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4900,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1316,(R Z5998 u101 101),Z1316,Z1316⟩,⟨Z2212,(R Z6792 u77 77),Z2212,Z2212⟩,⟨Z3108,(R Z7404 u77 77),Z3108,Z3108⟩⟩,⟨⟨Z379,Z5152,Z379,Z379⟩,⟨(R u85 Z1501 85),Z6260,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2364 48),(R Z6922 u70 70),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3317,Z7513,Z3317,Z3317⟩⟩,⟨⟨(R Z644 u5 5),Z5427,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u50 Z1724 50),Z6444,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R (R Z7071 u71 71) u77 77),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3564,(R (R Z7607 u101 101) u118 118),Z3564,Z3564⟩⟩,⟨⟨Z1027,Z5702,Z1027,Z1027⟩,⟨(R Z2024 u101 101),Z6646,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R u113 Z2927 113),(R Z7171 u71 71),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3861,Z7752,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z146,Z4994,Z146,Z146⟩,⟨Z1374,(R Z6058 u70 70),Z1374,Z1374⟩,⟨Z2238,Z6815,Z2238,Z2238⟩,⟨Z3150,(R (R Z7436 u77 77) u101 101),Z3150,Z3150⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5225,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1548 96),(R Z6306 u77 77),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2407 48),(R Z6955 u70 70),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3351,(R Z7531 u101 101),Z3351,Z3351⟩⟩,⟨⟨(R (R Z771 u71 71) u77 77),Z5513,(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6532,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z7094 u71 71),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,⟨Z3645,Z7690,Z3645,Z3645⟩⟩,⟨⟨Z1095,Z5785,Z1095,Z1095⟩,⟨(R u112 Z2064 112),Z6710,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2965,Z7316,Z2965,Z2965⟩,⟨Z3880,(R Z7774 u101 101),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z184,Z5065,Z184,Z184⟩,⟨Z1406,(R Z6108 u71 71),Z1406,Z1406⟩,⟨(R u112 Z2275 112),(R Z6848 u101 101),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3184,(R Z7454 u77 77),Z3184,Z3184⟩⟩,⟨⟨Z533,Z5260,Z533,Z533⟩,⟨(R u96 Z1599 96),(R Z6346 u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2458 48),(R Z6994 u70 70),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3433,Z7550,Z3433,Z3433⟩⟩,⟨⟨(R u50 Z898 50),Z5580,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u116 Z1850 116),Z6568,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2796,(R Z7128 u71 71),Z2796,Z2796⟩,⟨Z3708,(R Z7710 u101 101),Z3708,Z3708⟩⟩,⟨⟨(R Z1199 u71 71),Z5826,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2121,(R Z6730 u70 70),Z2121,Z2121⟩,⟨Z3006,Z7353,Z3006,Z3006⟩,⟨Z4760,(R Z7799 u101 101),Z4760,Z4760⟩⟩⟩,⟨⟨⟨Z308,Z5127,Z308,Z308⟩,⟨(R u96 Z1444 96),(R (R Z6150 u71 71) u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2315,(R Z6874 u118 118),Z2315,Z2315⟩,⟨Z3252,(R (R Z7482 u77 77) u118 118),Z3252,Z3252⟩⟩,⟨⟨(R u74 Z593 74),Z5289,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1644 96),Z6398,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2483 112),(R (R Z7017 u70 70) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3498,Z7585,Z3498,Z3498⟩⟩,⟨⟨(R Z984 u81 81),Z5679,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1931,(R (R Z6612 u101 101) u118 118),Z1931,Z1931⟩,⟨Z2830,(R (R Z7148 u71 71) u101 101),Z2830,Z2830⟩,⟨Z3823,(R Z7733 u101 101),Z3823,Z3823⟩⟩,⟨⟨(R u96 Z1247 96),Z5871,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2170,Z6768,Z2170,Z2170⟩,⟨Z3048,(R Z7376 u101 101),Z3048,Z3048⟩,⟨Z4821,(R Z7825 u118 118),Z4821,Z4821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4910,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u74 Z1339 74),Z6016,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2219,Z6797,Z2219,Z2219⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7409 u77 77),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z403 u70 70) u71 71),Z5178,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R u85 Z1510 85),(R Z6274 u118 118),(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u112 Z2378 112),(R (R Z6933 u70 70) u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3322,Z7518,Z3322,Z3322⟩⟩,⟨⟨(R Z694 u10 10),Z5459,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u50 Z1729 50),Z6496,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u113 Z2614 113),(R (R Z7079 u71 71) u77 77),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3613,(R Z7611 u101 101),Z3613,Z3613⟩⟩,⟨⟨(R u116 Z1031 116),Z5712,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z2028 u71 71),(R Z6676 u118 118),(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨(R u113 Z2934 113),(R Z7297 u77 77),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3866,(R Z7761 u118 118),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z152,Z5030,Z152,Z152⟩,⟨Z1383,(R Z6066 u70 70),Z1383,Z1383⟩,⟨(R u48 Z2243 48),Z6830,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3154,(R Z7441 u77 77),Z3154,Z3154⟩⟩,⟨⟨Z512,Z5230,Z512,Z512⟩,⟨(R u96 Z1558 96),(R Z6314 u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2411 48),(R Z6961 u70 70),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3375,Z7536,Z3375,Z3375⟩⟩,⟨⟨(R Z775 u71 71),Z5540,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1796,(R Z6540 u101 101),Z1796,Z1796⟩,⟨(R u113 Z2718 113),(R (R Z7102 u71 71) u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3656,Z7695,Z3656,Z3656⟩⟩,⟨⟨(R (R Z1147 u70 70) u118 118),Z5797,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u112 Z2071 112),(R (R Z6716 u70 70) u77 77),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2982,Z7322,Z2982,Z2982⟩,⟨Z3885,Z7779,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5069,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1410,(R Z6116 u71 71),Z1410,Z1410⟩,⟨(R u112 Z2285 112),Z6853,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3207,(R Z7459 u77 77),Z3207,Z3207⟩⟩,⟨⟨Z545,Z5264,Z545,Z545⟩,⟨(R u96 Z1603 96),Z6362,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2471 48),(R Z6999 u70 70),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3439,(R Z7559 u118 118),Z3439,Z3439⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5597,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u116 Z1856 116),Z6576,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7133 u71 71),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3719,Z7715,Z3719,Z3719⟩⟩,⟨⟨(R u32 Z1218 32),Z5830,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6737 u71 71),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7358,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z4773,(R (R Z7808 u101 101) u118 118),Z4773,Z4773⟩⟩⟩,⟨⟨⟨(R Z321 u5 5),Z5137,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u96 Z1451 96),(R Z6158 u71 71),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2343 u77 77) u101 101),Z6878,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3260,(R Z7487 u77 77),Z3260,Z3260⟩⟩,⟨⟨Z619,Z5298,Z619,Z619⟩,⟨(R u96 Z1648 96),Z6412,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2511 113),(R (R Z7030 u70 70) u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3505,(R Z7592 u118 118),Z3505,Z3505⟩⟩,⟨⟨Z989,Z5684,Z989,Z989⟩,⟨(R (R Z1972 u70 70) u101 101),(R Z6617 u101 101),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z2835,(R (R Z7153 u71 71) u118 118),Z2835,Z2835⟩,⟨Z3828,Z7738,Z3828,Z3828⟩⟩,⟨⟨(R (R Z1278 u17 17) u57 57),(R Z5934 u118 118),(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u74 Z2178 74),(R Z6774 u118 118),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3052,(R Z7389 u118 118),Z3052,Z3052⟩,⟨Z4843,Z7829,Z4843,Z4843⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4928,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u74 Z1343 74),Z6028,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2229,Z6802,Z2229,Z2229⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7414 u77 77),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u1 Z420 1),Z5186,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u32 Z1523 32),Z6284,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2388 112),(R (R Z6943 u70 70) u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3326,Z7522,Z3326,Z3326⟩⟩,⟨⟨Z735,Z5480,Z735,Z735⟩,⟨Z1749,Z6506,Z1749,Z1749⟩,⟨(R u116 Z2660 116),(R Z7085 u71 71),(R u116 Z2660 116),(R u116 Z2660 116)⟩,⟨Z3617,(R Z7624 u118 118),Z3617,Z3617⟩⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z5730,(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨(R u48 Z2039 48),(R Z6686 u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2942,(R Z7305 u77 77),Z2942,Z2942⟩,⟨Z3871,Z7765,Z3871,Z3871⟩⟩⟩,⟨⟨⟨Z158,Z5057,Z158,Z158⟩,⟨Z1394,(R (R Z6084 u70 70) u118 118),Z1394,Z1394⟩,⟨(R u48 Z2254 48),Z6839,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3158,(R (R Z7445 u77 77) u101 101),Z3158,Z3158⟩⟩,⟨⟨Z518,Z5242,Z518,Z518⟩,⟨(R u32 Z1573 32),(R Z6324 u77 77),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2431 112),(R Z6969 u70 70),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3394,(R (R Z7541 u101 101) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5554,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z6550 u118 118),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u50 Z2746 50),(R Z7118 u71 71),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3666,(R Z7700 u118 118),Z3666,Z3666⟩⟩,⟨⟨(R Z1172 u21 21),Z5810,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2084,(R Z6721 u70 70),Z2084,Z2084⟩,⟨Z2991,Z7344,Z2991,Z2991⟩,⟨Z4735,(R Z7788 u118 118),Z4735,Z4735⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5077,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1420 32),(R Z6128 u71 71),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2304,(R (R Z6858 u101 101) u118 118),Z2304,Z2304⟩,⟨Z3222,(R (R Z7465 u77 77) u101 101),Z3222,Z3222⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5269,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1607 96),(R Z6370 u101 101),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2475 112),(R (R Z7004 u70 70) u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3447,Z7563,Z3447,Z3447⟩⟩,⟨⟨Z936,Z5630,Z936,Z936⟩,⟨(R u116 Z1863 116),Z6592,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2816,(R (R Z7137 u71 71) u101 101),Z2816,Z2816⟩,⟨Z3760,(R Z7724 u118 118),Z3760,Z3760⟩⟩,⟨⟨(R u96 Z1232 96),Z5837,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2159 u10 10),(R Z6741 u71 71),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3032,(R Z7362 u101 101),Z3032,Z3032⟩,⟨Z4778,(R Z7812 u101 101),Z4778,Z4778⟩⟩⟩,⟨⟨⟨Z353,Z5141,Z353,Z353⟩,⟨(R u96 Z1458 96),(R Z6166 u71 71),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2347 u77 77) u101 101),Z6882,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7492,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z625,Z5306,Z625,Z625⟩,⟨(R u96 Z1653 96),(R Z6420 u101 101),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7035 u70 70),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3514,Z7596,Z3514,Z3514⟩⟩,⟨⟨(R Z1015 u52 52),Z5692,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1976 u70 70) u118 118),(R Z6624 u101 101),(R (R Z1976 u70 70) u118 118),(R (R Z1976 u70 70) u118 118)⟩,⟨Z2839,(R (R Z7163 u71 71) u118 118),Z2839,Z2839⟩,⟨Z3832,(R (R Z7743 u101 101) u118 118),Z3832,Z3832⟩⟩,⟨⟨Z1284,(R Z5958 u71 71),Z1284,Z1284⟩,⟨Z2189,(R Z6780 u77 77),Z2189,Z2189⟩,⟨Z3075,Z7393,Z3075,Z3075⟩,⟨Z4859,(R Z7843 u118 118),Z4859,Z4859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4878,(R Z7848 u118 118),(R u1 Z9 1)⟩,⟨Z1307,Z5990,Z1307,Z1307⟩,⟨Z2204,(R (R Z6788 u77 77) u118 118),Z2204,Z2204⟩,⟨(R u116 Z3093 116),(R Z7401 u77 77),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z360,Z5146,Z360,Z360⟩,⟨(R Z1488 u21 21),Z6252,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2359 48),(R (R (R Z6896 u70 70) u71 71) u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7499,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z637,Z5414,Z637,Z637⟩,⟨(R u96 Z1658 96),Z6438,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R (R Z7063 u71 71) u118 118),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3559,Z7602,Z3559,Z3559⟩⟩,⟨⟨Z1023,Z5699,Z1023,Z1023⟩,⟨Z1996,Z6640,Z1996,Z1996⟩,⟨(R Z2890 u118 118),(R Z7168 u71 71),(R Z2890 u118 118),(R Z2890 u118 118)⟩,⟨Z3858,(R Z7749 u118 118),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4947,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u74 Z1353 74),(R (R Z6044 u70 70) u77 77),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2235,Z6808,Z2235,Z2235⟩,⟨Z3145,(R Z7421 u77 77),Z3145,Z3145⟩⟩,⟨⟨(R u74 Z501 74),Z5213,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1535 32),(R Z6294 u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2404 48),(R (R Z6951 u70 70) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3335,Z7528,Z3335,Z3335⟩⟩,⟨⟨Z743,Z5501,Z743,Z743⟩,⟨Z1765,Z6524,Z1765,Z1765⟩,⟨(R u116 Z2673 116),(R Z7091 u71 71),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3641,Z7631,Z3641,Z3641⟩⟩,⟨⟨(R u85 (R u69 Z1084 69) 85),Z5745,(R u85 (R u69 Z1084 69) 85),(R u85 (R u69 Z1084 69) 85)⟩,⟨(R u48 Z2050 48),Z6700,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u50 Z2960 50),(R Z7312 u101 101),(R u50 Z2960 50),(R u50 Z2960 50)⟩,⟨Z3877,(R (R Z7771 u101 101) u118 118),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z163,Z5062,Z163,Z163⟩,⟨Z1402,(R Z6098 u70 70),Z1402,Z1402⟩,⟨(R u112 Z2269 112),Z6845,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3176,(R Z7451 u77 77),Z3176,Z3176⟩⟩,⟨⟨Z525,Z5257,Z525,Z525⟩,⟨(R u32 Z1580 32),(R Z6338 u77 77),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2436 112),(R Z6990 u70 70),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3427,(R Z7547 u118 118),Z3427,Z3427⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5564,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1846,Z6560,Z1846,Z1846⟩,⟨Z2754,(R Z7124 u71 71),Z2754,Z2754⟩,⟨Z3703,(R (R Z7707 u101 101) u118 118),Z3703,Z3703⟩⟩,⟨⟨(R u85 Z1187 85),Z5823,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R Z2109 u33 33) u57 57),(R Z6727 u70 70),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨(R Z2998 u114 114),Z7350,(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z4752,Z7794,Z4752,Z4752⟩⟩⟩,⟨⟨⟨Z267,Z5104,Z267,Z267⟩,⟨(R u32 Z1431 32),(R (R Z6138 u71 71) u101 101),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2312,(R Z6864 u118 118),Z2312,Z2312⟩,⟨Z3235,(R (R Z7479 u77 77) u118 118),Z3235,Z3235⟩⟩,⟨⟨(R Z588 u10 10),Z5286,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1636 32),Z6388,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2480 112),(R (R Z7012 u70 70) u101 101),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3460,Z7579,Z3460,Z3460⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5672,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6602 u101 101),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2823,(R Z7144 u71 71),Z2823,Z2823⟩,⟨Z3820,Z7729,Z3820,Z3820⟩⟩,⟨⟨(R u96 Z1242 96),Z5864,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2167,(R Z6747 u71 71),Z2167,Z2167⟩,⟨Z3044,(R Z7373 u101 101),Z3044,Z3044⟩,⟨Z4816,(R Z7817 u101 101),Z4816,Z4816⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4903,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1333 u10 10),Z6002,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2214,Z6793,Z2214,Z2214⟩,⟨Z3109,(R (R Z7406 u77 77) u118 118),Z3109,Z3109⟩⟩,⟨⟨Z398,Z5157,Z398,Z398⟩,⟨(R u85 Z1503 85),(R Z6262 u101 101),(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u112 Z2375 112),(R (R Z6924 u70 70) u101 101),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3319,(R Z7514 u101 101),Z3319,Z3319⟩⟩,⟨⟨Z671,Z5429,Z671,Z671⟩,⟨Z1725,Z6446,Z1725,Z1725⟩,⟨(R u116 (R u113 Z2605 113) 116),(R (R Z7072 u71 71) u77 77),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3566,(R Z7608 u101 101),Z3566,Z3566⟩⟩,⟨⟨(R u116 Z1028 116),Z5704,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z2025 u71 71) u101 101),Z6648,(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨(R u113 Z2928 113),(R Z7172 u71 71),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3862,Z7753,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z148,Z5001,Z148,Z148⟩,⟨Z1375,(R Z6060 u70 70),Z1375,Z1375⟩,⟨Z2239,Z6816,Z2239,Z2239⟩,⟨Z3151,(R Z7437 u77 77),Z3151,Z3151⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5226,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1549 96),(R Z6308 u77 77),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2408 48),(R Z6956 u70 70),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3352,Z7532,Z3352,Z3352⟩⟩,⟨⟨(R (R Z772 u71 71) u77 77),Z5524,(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R (R Z1788 u33 33) u51 51),Z6534,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z7097 u71 71),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,⟨Z3647,(R Z7692 u118 118),Z3647,Z3647⟩⟩,⟨⟨Z1114,Z5791,Z1114,Z1114⟩,⟨(R u112 Z2065 112),Z6712,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u50 Z2966 50),Z7317,(R u50 Z2966 50),(R u50 Z2966 50)⟩,⟨Z3881,(R Z7775 u101 101),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z185,Z5066,Z185,Z185⟩,⟨Z1407,(R (R Z6110 u71 71) u77 77),Z1407,Z1407⟩,⟨(R u112 Z2279 112),Z6849,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3190,(R (R Z7456 u77 77) u118 118),Z3190,Z3190⟩⟩,⟨⟨Z534,Z5261,Z534,Z534⟩,⟨(R u96 Z1600 96),(R Z6348 u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2461 48),(R (R Z6996 u70 70) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3434,Z7551,Z3434,Z3434⟩⟩,⟨⟨(R u50 Z899 50),Z5582,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1851,(R Z6570 u101 101),Z1851,Z1851⟩,⟨Z2797,(R (R Z7129 u71 71) u101 101),Z2797,Z2797⟩,⟨Z3710,(R Z7711 u101 101),Z3710,Z3710⟩⟩,⟨⟨(R u32 Z1209 32),Z5827,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2130 u97 97),(R Z6732 u71 71),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3009,(R Z7354 u101 101),Z3009,Z3009⟩,⟨Z4763,(R Z7800 u101 101),Z4763,Z4763⟩⟩⟩,⟨⟨⟨Z309,Z5130,Z309,Z309⟩,⟨(R u96 Z1445 96),(R (R Z6152 u71 71) u118 118),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2327,(R Z6875 u118 118),Z2327,Z2327⟩,⟨Z3253,(R Z7483 u77 77),Z3253,Z3253⟩⟩,⟨⟨(R u74 Z605 74),Z5290,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1645 96),Z6400,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2484 112),(R Z7019 u70 70),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3500,Z7588,Z3500,Z3500⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5681,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1934,(R Z6613 u101 101),Z1934,Z1934⟩,⟨Z2831,(R (R Z7149 u71 71) u101 101),Z2831,Z2831⟩,⟨Z3824,Z7734,Z3824,Z3824⟩⟩,⟨⟨Z1254,Z5872,Z1254,Z1254⟩,⟨(R u74 Z2171 74),Z6769,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3049,(R Z7378 u118 118),Z3049,Z3049⟩,⟨Z4822,(R Z7826 u118 118),Z4822,Z4822⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4916,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1340,Z6020,Z1340,Z1340⟩,⟨Z2226,(R Z6798 u101 101),Z2226,Z2226⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7410 u77 77),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R Z404 u71 71),Z5183,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R Z1515 u77 77),Z6278,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u112 Z2385 112),(R (R Z6936 u70 70) u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3323,Z7519,Z3323,Z3323⟩⟩,⟨⟨(R Z697 u10 10),Z5464,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u50 Z1731 50),Z6498,(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨(R u113 Z2615 113),(R (R Z7080 u71 71) u77 77),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3614,(R Z7613 u118 118),Z3614,Z3614⟩⟩,⟨⟨(R u116 Z1034 116),Z5720,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z2029 u71 71) u101 101),(R Z6678 u118 118),(R (R Z2029 u71 71) u101 101),(R (R Z2029 u71 71) u101 101)⟩,⟨(R u113 Z2936 113),(R (R Z7299 u77 77) u101 101),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3868,(R Z7762 u118 118),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z154,Z5042,Z154,Z154⟩,⟨Z1388,(R (R Z6070 u70 70) u101 101),Z1388,Z1388⟩,⟨(R u48 Z2247 48),(R Z6831 u101 101),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3155,(R Z7442 u77 77),Z3155,Z3155⟩⟩,⟨⟨Z513,Z5231,Z513,Z513⟩,⟨(R u96 Z1559 96),(R (R Z6318 u77 77) u101 101),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2428 112),(R Z6964 u70 70),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3384,Z7537,Z3384,Z3384⟩⟩,⟨⟨Z777,Z5541,Z777,Z777⟩,⟨(R Z1812 u97 97),Z6542,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 (R u85 Z2720 85) 113),(R Z7103 u71 71),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩,⟨Z3660,Z7696,Z3660,Z3660⟩⟩,⟨⟨Z1148,Z5801,Z1148,Z1148⟩,⟨(R u112 Z2074 112),(R Z6717 u70 70),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2984,(R Z7324 u101 101),Z2984,Z2984⟩,⟨Z3886,Z7780,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5070,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1411,(R Z6118 u71 71),Z1411,Z1411⟩,⟨(R u112 Z2286 112),Z6854,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3208 u118 118),(R Z7460 u77 77),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z548,Z5265,Z548,Z548⟩,⟨(R u96 Z1604 96),Z6364,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2472 112),(R Z7000 u70 70),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3443,(R Z7560 u118 118),Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5603,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u116 Z1858 116),(R Z6584 u118 118),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2812 u51 51),(R Z7134 u71 71),(R Z2812 u51 51),(R Z2812 u51 51)⟩,⟨Z3756,Z7716,Z3756,Z3756⟩⟩,⟨⟨(R u32 Z1219 32),Z5831,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6738 u71 71),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3026,Z7359,Z3026,Z3026⟩,⟨Z4774,(R (R Z7809 u101 101) u118 118),Z4774,Z4774⟩⟩⟩,⟨⟨⟨(R Z322 u5 5),Z5138,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u96 Z1452 96),(R Z6160 u71 71),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2344 u77 77),Z6879,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3261,(R Z7488 u77 77),Z3261,Z3261⟩⟩,⟨⟨Z621,Z5303,Z621,Z621⟩,⟨(R u96 Z1650 96),Z6414,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2512 113),(R Z7031 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3506,Z7593,Z3506,Z3506⟩⟩,⟨⟨Z990,Z5685,Z990,Z990⟩,⟨(R (R (R Z1973 u70 70) u101 101) u118 118),(R Z6618 u101 101),(R (R (R Z1973 u70 70) u101 101) u118 118),(R (R (R Z1973 u70 70) u101 101) u118 118)⟩,⟨Z2836,(R Z7154 u71 71),Z2836,Z2836⟩,⟨Z3829,Z7739,Z3829,Z3829⟩⟩,⟨⟨(R (R Z1279 u17 17) u57 57),Z5951,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u74 Z2180 74),Z6775,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3055,(R Z7390 u118 118),Z3055,Z3055⟩,⟨Z4848,Z7830,Z4848,Z4848⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4929,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u74 Z1347 74),(R (R Z6030 u70 70) u71 71),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2230,Z6803,Z2230,Z2230⟩,⟨Z3132,(R (R Z7415 u77 77) u101 101),Z3132,Z3132⟩⟩,⟨⟨(R u1 Z421 1),Z5189,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u32 Z1531 32),Z6286,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2389 112),(R Z6946 u70 70),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3327,(R Z7523 u101 101),Z3327,Z3327⟩⟩,⟨⟨Z736,Z5483,Z736,Z736⟩,⟨(R (R Z1759 u97 97) u114 114),Z6508,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u116 Z2663 116),(R Z7086 u71 71),(R u116 Z2663 116),(R u116 Z2663 116)⟩,⟨Z3618,(R Z7625 u118 118),Z3618,Z3618⟩⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z5731,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨(R u48 Z2041 48),(R Z6688 u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2946,Z7307,Z2946,Z2946⟩,⟨Z3872,Z7766,Z3872,Z3872⟩⟩⟩,⟨⟨⟨Z159,Z5058,Z159,Z159⟩,⟨Z1397,(R Z6088 u70 70),Z1397,Z1397⟩,⟨(R u48 Z2255 48),(R Z6840 u101 101),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3163,(R Z7446 u77 77),Z3163,Z3163⟩⟩,⟨⟨Z519,Z5249,Z519,Z519⟩,⟨(R u32 Z1574 32),(R (R Z6330 u77 77) u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2432 112),(R Z6982 u70 70),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3395,(R Z7542 u101 101),Z3395,Z3395⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5555,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1818,(R Z6551 u118 118),Z1818,Z1818⟩,⟨Z2748,(R Z7119 u71 71),Z2748,Z2748⟩,⟨Z3668,Z7701,Z3668,Z3668⟩⟩,⟨⟨(R u85 Z1175 85),Z5813,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6722 u70 70),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z2993 u114 114),(R Z7345 u101 101),(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z4740,(R Z7789 u118 118),Z4740,Z4740⟩⟩⟩,⟨⟨⟨Z258,Z5083,Z258,Z258⟩,⟨(R u32 Z1424 32),(R Z6130 u71 71),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2305,(R Z6859 u101 101),Z2305,Z2305⟩,⟨Z3226,(R (R Z7466 u77 77) u101 101),Z3226,Z3226⟩⟩,⟨⟨(R Z561 u73 73),Z5271,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1608 96),Z6374,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2476 112),(R Z7005 u70 70),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3449,Z7564,Z3449,Z3449⟩⟩,⟨⟨Z941,Z5649,Z941,Z941⟩,⟨Z1866,Z6594,Z1866,Z1866⟩,⟨Z2817,(R Z7138 u71 71),Z2817,Z2817⟩,⟨Z3761,(R Z7725 u118 118),Z3761,Z3761⟩⟩,⟨⟨(R u96 Z1235 96),Z5849,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2162 u10 10),(R (R Z6743 u71 71) u118 118),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3035,(R Z7365 u118 118),Z3035,Z3035⟩,⟨Z4779,(R Z7813 u101 101),Z4779,Z4779⟩⟩⟩,⟨⟨⟨Z354,Z5142,Z354,Z354⟩,⟨Z1466,(R Z6168 u71 71),Z1466,Z1466⟩,⟨(R u48 Z2349 48),(R (R Z6887 u70 70) u71 71),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7493 u101 101),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z628,Z5309,Z628,Z628⟩,⟨(R u96 Z1654 96),Z6422,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z7054 u71 71),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3515,(R Z7597 u101 101),Z3515,Z3515⟩⟩,⟨⟨Z1018,Z5693,Z1018,Z1018⟩,⟨Z1977,(R Z6626 u101 101),Z1977,Z1977⟩,⟨Z2840,(R (R Z7164 u71 71) u118 118),Z2840,Z2840⟩,⟨Z3852,(R Z7744 u101 101),Z3852,Z3852⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R Z5970 u77 77),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2191,(R Z6782 u77 77),Z2191,Z2191⟩,⟨(R Z3077 u52 52),Z7395,(R Z3077 u52 52),(R Z3077 u52 52)⟩,⟨Z4860,(R Z7844 u118 118),Z4860,Z4860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4879,Z7850,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z1309,Z5992,Z1309,Z1309⟩,⟨Z2205,(R Z6790 u77 77),Z2205,Z2205⟩,⟨Z3101,(R Z7402 u77 77),Z3101,Z3101⟩⟩,⟨⟨Z377,Z5147,Z377,Z377⟩,⟨(R u85 Z1497 85),Z6254,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u48 Z2360 48),(R (R Z6898 u70 70) u71 71),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7500,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z639 u5 5),Z5417,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1712,Z6440,Z1712,Z1712⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z7067 u71 71),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3560,Z7603,Z3560,Z3560⟩⟩,⟨⟨(R u116 Z1024 116),Z5700,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z2009,Z6642,Z2009,Z2009⟩,⟨(R u113 Z2921 113),(R Z7169 u71 71),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3859,Z7750,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4971,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1355,(R Z6046 u70 70),Z1355,Z1355⟩,⟨Z2236,Z6811,Z2236,Z2236⟩,⟨Z3146,(R Z7434 u77 77),Z3146,Z3146⟩⟩,⟨⟨(R u74 Z504 74),Z5217,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1546 96),(R Z6298 u77 77),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2405 48),(R Z6952 u70 70),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3337,Z7529,Z3337,Z3337⟩⟩,⟨⟨Z746,Z5505,Z746,Z746⟩,⟨Z1770,Z6526,Z1770,Z1770⟩,⟨(R u116 Z2674 116),(R Z7092 u71 71),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3642,Z7688,Z3642,Z3642⟩⟩,⟨⟨(R u85 (R u69 Z1088 69) 85),Z5746,(R u85 (R u69 Z1088 69) 85),(R u85 (R u69 Z1088 69) 85)⟩,⟨(R u112 Z2058 112),Z6704,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u50 Z2961 50),Z7313,(R u50 Z2961 50),(R u50 Z2961 50)⟩,⟨Z3878,(R Z7772 u101 101),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z164,Z5063,Z164,Z164⟩,⟨Z1403,(R Z6100 u70 70),Z1403,Z1403⟩,⟨(R u112 Z2273 112),Z6846,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3181,(R Z7452 u77 77),Z3181,Z3181⟩⟩,⟨⟨Z529,Z5258,Z529,Z529⟩,⟨(R u32 Z1581 32),(R Z6340 u77 77),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2437 112),(R Z6992 u70 70),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3428,Z7548,Z3428,Z3428⟩⟩,⟨⟨Z883,Z5565,Z883,Z883⟩,⟨(R u116 Z1847 116),Z6564,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2787,(R Z7125 u71 71),Z2787,Z2787⟩,⟨Z3704,(R Z7708 u101 101),Z3704,Z3704⟩⟩,⟨⟨(R u85 Z1189 85),Z5824,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2110,(R Z6728 u70 70),Z2110,Z2110⟩,⟨Z2999,Z7351,Z2999,Z2999⟩,⟨Z4757,Z7795,Z4757,Z4757⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5107,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u32 Z1432 32),(R (R Z6140 u71 71) u101 101),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2313,Z6866,Z2313,Z2313⟩,⟨Z3248,(R (R Z7480 u77 77) u118 118),Z3248,Z3248⟩⟩,⟨⟨Z590,Z5287,Z590,Z590⟩,⟨(R u32 Z1642 32),Z6392,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2481 112),(R (R Z7013 u70 70) u101 101),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3462,Z7581,Z3462,Z3462⟩⟩,⟨⟨Z967,Z5674,Z967,Z967⟩,⟨Z1924,(R Z6604 u101 101),Z1924,Z1924⟩,⟨Z2827,(R (R Z7145 u71 71) u101 101),Z2827,Z2827⟩,⟨Z3821,Z7730,Z3821,Z3821⟩⟩,⟨⟨(R u96 Z1244 96),Z5865,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2168,Z6765,Z2168,Z2168⟩,⟨Z3046,(R Z7374 u101 101),Z3046,Z3046⟩,⟨Z4817,(R Z7823 u118 118),Z4817,Z4817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4904,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u74 Z1336 74),(R Z6012 u118 118),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2217,Z6795,Z2217,Z2217⟩,⟨Z3115,(R Z7407 u77 77),Z3115,Z3115⟩⟩,⟨⟨(R (R Z400 u70 70) u71 71),Z5164,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨Z1505,Z6266,Z1505,Z1505⟩,⟨(R u112 Z2376 112),(R Z6928 u70 70),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3320,Z7515,Z3320,Z3320⟩⟩,⟨⟨Z679,Z5430,Z679,Z679⟩,⟨(R u50 Z1726 50),Z6448,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u113 Z2612 113),(R (R Z7073 u71 71) u77 77),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3572,(R Z7609 u101 101),Z3572,Z3572⟩⟩,⟨⟨Z1029,Z5706,Z1029,Z1029⟩,⟨(R (R Z2026 u71 71) u101 101),Z6650,(R (R Z2026 u71 71) u101 101),(R (R Z2026 u71 71) u101 101)⟩,⟨(R u113 Z2930 113),(R Z7293 u77 77),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3863,(R Z7759 u118 118),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z150,Z5007,Z150,Z150⟩,⟨Z1376,(R Z6062 u70 70),Z1376,Z1376⟩,⟨Z2240,Z6817,Z2240,Z2240⟩,⟨Z3152,(R (R Z7439 u77 77) u118 118),Z3152,Z3152⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5227,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1556 96),(R Z6310 u77 77),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2409 48),(R Z6957 u70 70),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3357,(R Z7534 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R Z773 u77 77),Z5531,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R (R Z1789 u33 33) u51 51),Z6536,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z7098 u71 71),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,⟨Z3649,Z7693,Z3649,Z3649⟩⟩,⟨⟨(R u85 Z1122 85),Z5792,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u112 Z2067 112),(R (R Z6713 u70 70) u71 71),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2978,Z7318,Z2978,Z2978⟩,⟨Z3883,(R Z7777 u118 118),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z186,Z5067,Z186,Z186⟩,⟨Z1408,(R (R Z6112 u71 71) u77 77),Z1408,Z1408⟩,⟨(R u112 Z2280 112),(R Z6851 u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3191,(R Z7457 u77 77),Z3191,Z3191⟩⟩,⟨⟨Z538,Z5262,Z538,Z538⟩,⟨(R u96 Z1601 96),Z6350,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2466 48),(R Z6997 u70 70),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3436,(R Z7557 u118 118),Z3436,Z3436⟩⟩,⟨⟨(R u50 Z903 50),Z5583,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u116 Z1852 116),(R Z6572 u101 101),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2807,(R Z7130 u71 71),Z2807,Z2807⟩,⟨Z3713,(R Z7713 u118 118),Z3713,Z3713⟩⟩,⟨⟨(R u32 Z1215 32),Z5828,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6734 u71 71),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3018,Z7355,Z3018,Z3018⟩,⟨Z4768,(R Z7801 u101 101),Z4768,Z4768⟩⟩⟩,⟨⟨⟨Z310,Z5132,Z310,Z310⟩,⟨(R u96 Z1446 96),(R Z6154 u71 71),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2333,(R Z6876 u118 118),Z2333,Z2333⟩,⟨Z3255,(R Z7484 u77 77),Z3255,Z3255⟩⟩,⟨⟨(R u74 Z606 74),Z5291,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1646 96),Z6406,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2485 112),(R (R Z7028 u70 70) u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3501,(R Z7589 u101 101),Z3501,Z3501⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5682,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1943,(R Z6614 u101 101),Z1943,Z1943⟩,⟨Z2833,(R (R Z7150 u71 71) u101 101),Z2833,Z2833⟩,⟨Z3825,(R Z7736 u118 118),Z3825,Z3825⟩⟩,⟨⟨Z1255,(R Z5883 u71 71),Z1255,Z1255⟩,⟨(R u74 Z2172 74),Z6770,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3050,Z7379,Z3050,Z3050⟩,⟨Z4825,Z7827,Z4825,Z4825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4921,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u74 Z1341 74),Z6022,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2227,Z6799,Z2227,Z2227⟩,⟨(R Z3128 u57 57),(R Z7412 u77 77),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R Z405 u70 70),Z5184,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u32 Z1520 32),Z6280,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2386 112),(R (R Z6937 u70 70) u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3324,Z7520,Z3324,Z3324⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z5473,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u50 Z1732 50),Z6500,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R u113 Z2616 113),(R Z7082 u71 71),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3615,Z7615,Z3615,Z3615⟩⟩,⟨⟨Z1036,Z5723,Z1036,Z1036⟩,⟨Z2030,(R Z6680 u118 118),Z2030,Z2030⟩,⟨(R u113 Z2937 113),(R (R Z7302 u77 77) u118 118),(R u113 Z2937 113),(R u113 Z2937 113)⟩,⟨Z3869,Z7763,Z3869,Z3869⟩⟩⟩,⟨⟨⟨Z156,Z5053,Z156,Z156⟩,⟨Z1389,(R Z6074 u70 70),Z1389,Z1389⟩,⟨(R u48 Z2248 48),(R Z6834 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3156,(R Z7443 u77 77),Z3156,Z3156⟩⟩,⟨⟨Z515,Z5234,Z515,Z515⟩,⟨(R u96 Z1560 96),(R (R Z6320 u77 77) u101 101),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2429 112),(R (R Z6966 u70 70) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3385,Z7538,Z3385,Z3385⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5543,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1814 u67 67) u97 97),Z6544,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 (R u85 Z2725 85) 113),(R Z7104 u71 71),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,⟨Z3663,(R Z7697 u101 101),Z3663,Z3663⟩⟩,⟨⟨Z1154,Z5807,Z1154,Z1154⟩,⟨(R u112 Z2076 112),(R Z6718 u70 70),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2985,(R Z7327 u118 118),Z2985,Z2985⟩,⟨Z4733,Z7781,Z4733,Z4733⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5071,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1412,(R Z6120 u71 71),Z1412,Z1412⟩,⟨(R u112 Z2287 112),Z6855,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3210 u118 118),(R (R Z7461 u77 77) u101 101),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z557,Z5266,Z557,Z557⟩,⟨(R u96 Z1605 96),Z6366,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2473 112),(R (R Z7001 u70 70) u101 101),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3445,Z7561,Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5624,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1859,Z6586,Z1859,Z1859⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7135 u71 71),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3758,Z7717,Z3758,Z3758⟩⟩,⟨⟨(R u32 Z1221 32),Z5833,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2136,(R Z6739 u71 71),Z2136,Z2136⟩,⟨Z3028,Z7360,Z3028,Z3028⟩,⟨Z4775,(R (R Z7810 u101 101) u118 118),Z4775,Z4775⟩⟩⟩,⟨⟨⟨(R Z323 u5 5),Z5139,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u96 Z1456 96),(R Z6162 u71 71),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2345 u77 77) u101 101),Z6880,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3262,Z7490,Z3262,Z3262⟩⟩,⟨⟨Z622,Z5304,Z622,Z622⟩,⟨(R u96 Z1651 96),Z6416,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2515 113),(R Z7032 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3510,Z7594,Z3510,Z3510⟩⟩,⟨⟨Z992,Z5686,Z992,Z992⟩,⟨(R (R (R Z1974 u70 70) u101 101) u118 118),(R Z6620 u101 101),(R (R (R Z1974 u70 70) u101 101) u118 118),(R (R (R Z1974 u70 70) u101 101) u118 118)⟩,⟨Z2837,(R Z7155 u71 71),Z2837,Z2837⟩,⟨Z3830,Z7740,Z3830,Z3830⟩⟩,⟨⟨(R (R Z1280 u17 17) u57 57),(R Z5954 u70 70),(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u74 Z2182 74),Z6776,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3056,(R Z7391 u118 118),Z3056,Z3056⟩,⟨Z4851,Z7831,Z4851,Z4851⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4931,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1348,(R (R Z6032 u70 70) u71 71),Z1348,Z1348⟩,⟨Z2231,Z6804,Z2231,Z2231⟩,⟨Z3133,(R Z7416 u77 77),Z3133,Z3133⟩⟩,⟨⟨(R u1 Z423 1),Z5197,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u32 Z1532 32),Z6288,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2390 112),(R Z6948 u70 70),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3328,Z7524,Z3328,Z3328⟩⟩,⟨⟨Z737,Z5484,Z737,Z737⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z6516 u118 118),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u116 Z2664 116),(R (R Z7087 u71 71) u101 101),(R u116 Z2664 116),(R u116 Z2664 116)⟩,⟨Z3619,(R Z7626 u118 118),Z3619,Z3619⟩⟩,⟨⟨(R u85 (R u69 Z1078 69) 85),Z5733,(R u85 (R u69 Z1078 69) 85),(R u85 (R u69 Z1078 69) 85)⟩,⟨(R u48 Z2044 48),Z6692,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u50 Z2957 50),Z7309,(R u50 Z2957 50),(R u50 Z2957 50)⟩,⟨Z3874,Z7767,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z160,Z5059,Z160,Z160⟩,⟨Z1398,(R Z6092 u70 70),Z1398,Z1398⟩,⟨(R u48 Z2259 48),Z6841,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3164,(R (R Z7448 u77 77) u118 118),Z3164,Z3164⟩⟩,⟨⟨Z521,Z5250,Z521,Z521⟩,⟨(R u32 Z1575 32),(R (R Z6332 u77 77) u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2433 112),(R (R Z6984 u70 70) u101 101),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3397,(R Z7543 u101 101),Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5560,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1822,(R Z6552 u118 118),Z1822,Z1822⟩,⟨Z2749,(R (R Z7120 u71 71) u101 101),Z2749,Z2749⟩,⟨Z3670,Z7702,Z3670,Z3670⟩⟩,⟨⟨(R u85 Z1178 85),Z5814,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z2105 u33 33),(R (R Z6723 u70 70) u101 101),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R Z2994 u114 114),Z7346,(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z4745,(R Z7790 u118 118),Z4745,Z4745⟩⟩⟩,⟨⟨⟨Z261,Z5092,Z261,Z261⟩,⟨(R u32 Z1425 32),(R Z6132 u71 71),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2308,(R Z6860 u101 101),Z2308,Z2308⟩,⟨Z3228,(R (R Z7469 u77 77) u118 118),Z3228,Z3228⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5272,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1624,Z6376,Z1624,Z1624⟩,⟨(R u112 Z2477 112),(R Z7006 u70 70),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3452,Z7565,Z3452,Z3452⟩⟩,⟨⟨(R Z957 u17 17),Z5658,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6596,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2818,(R (R Z7140 u71 71) u118 118),Z2818,Z2818⟩,⟨Z3762,(R Z7726 u118 118),Z3762,Z3762⟩⟩,⟨⟨(R u96 Z1236 96),Z5856,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2164,(R Z6744 u71 71),Z2164,Z2164⟩,⟨Z3041,Z7366,Z3041,Z3041⟩,⟨Z4788,(R Z7814 u101 101),Z4788,Z4788⟩⟩⟩,⟨⟨⟨Z356,Z5143,Z356,Z356⟩,⟨Z1476,(R Z6234 u77 77),Z1476,Z1476⟩,⟨(R u48 Z2350 48),(R (R Z6891 u70 70) u71 71),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7494,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z630,Z5312,Z630,Z630⟩,⟨(R u96 Z1655 96),Z6424,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7055 u71 71),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3536,Z7598,Z3536,Z3536⟩⟩,⟨⟨(R u116 Z1019 116),Z5694,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1989,(R Z6628 u101 101),Z1989,Z1989⟩,⟨(R Z2865 u52 52),(R (R Z7165 u71 71) u118 118),(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z3854,(R Z7745 u101 101),Z3854,Z3854⟩⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5974,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2198,(R Z6783 u77 77),Z2198,Z2198⟩,⟨(R Z3078 u52 52),Z7396,(R Z3078 u52 52),(R Z3078 u52 52)⟩,⟨Z4862,(R Z7845 u118 118),Z4862,Z4862⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29316 ok29316)
