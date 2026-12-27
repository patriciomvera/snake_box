import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s31908 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391773) (lf 57349) (lf 57349)) (node (lf 33537050976269) (lf 83567178907672) (lf 33537050976269) (lf 33537050976269)) (node (lf 16577388711) (lf 1008922872817385556) (lf 16577388711) (lf 16577388711)) (node (lf 1777863) (lf 747685509006147604) (lf 1777863) (lf 1777863))) (node (node (lf 40134926082057) (lf 3195205) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811084653856798556166) (lf 113254932529180) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356244511) (lf 950356289404665892) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709890896033) (lf 855777398426681386) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 81605370723237347941498886) (lf 3187075) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 33538124849165) (lf 927828392710619166) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107132035269) (lf 6567707497755597504520) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 8560081975002093977638) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 123151745286179) (lf 1220629) (lf 1220629)) (node (lf 97318323159184) (lf 123153356161070) (lf 97318323159184) (lf 97318323159184)) (node (lf 44535523156041) (lf 936836692819181580) (lf 44535523156041) (lf 44535523156041)) (lf 1103514964915290292))) (node (node (node (lf 1204363) (lf 3326245) (lf 1204363) (lf 1204363)) (node (lf 105014166282391) (lf 819738703118647320) (lf 105014166282391) (lf 105014166282391)) (node (lf 34638710399019) (lf 1044951121154342920) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120967257) (lf 6494001592850987663380) (lf 8120967257) (lf 8120967257))) (node (node (lf 7379382255801213173892) (lf 3359055) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727649128485) (lf 954865381221548060) (lf 57727649128485) (lf 57727649128485)) (node (lf 4362592305) (lf 950356289807319082) (lf 4362592305) (lf 4362592305)) (node (lf 1892581) (lf 1044932980823097394) (lf 1892581) (lf 1892581))) (node (node (lf 44531361898509) (lf 89620399194136) (lf 44531361898509) (lf 44531361898509)) (node (lf 11611185293) (lf 1008898681950699560) (lf 11611185293) (lf 11611185293)) (node (lf 13893214411) (lf 8560027915313891016712) (lf 13893214411) (lf 13893214411)) (node (lf 7181262891) (lf 8781496949281563050026) (lf 7181262891) (lf 7181262891))) (node (node (lf 117108257235077) (lf 684626311284719632) (lf 117108257235077) (lf 117108257235077)) (node (lf 8929061901273753084066) (lf 837769594302578742) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6510223433) (lf 7231889365801174908940) (lf 6510223433) (lf 6510223433)) (lf 2015422))) (node (node (node (lf 4630814725) (lf 3359023) (lf 4630814725) (lf 4630814725)) (node (lf 1008894837821472912) (lf 774706000279355420) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 105015911276699) (lf 950349690858405902) (lf 105015911276699) (lf 105015911276699)) (node (lf 680011) (lf 9002812830075578630164) (lf 680011) (lf 680011))) (node (node (lf 11476885643) (lf 3539291) (lf 11476885643) (lf 11476885643)) (node (lf 11342749833) (lf 1008918473160097820) (lf 11342749833) (lf 11342749833)) (node (lf 8412670172896167502018) (lf 950367285460631602) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 6567788577942053109796) (lf 1876069) (lf 1876069))) (node (node (lf 97316511015049) (lf 107213658521640) (lf 97316511015049) (lf 97316511015049)) (node (lf 34637770743823) (lf 8264979109117012951084) (lf 34637770743823) (lf 34637770743823)) (node (lf 14027432139) (lf 7010609499510527197192) (lf 14027432139) (lf 14027432139)) (node (lf 16040943823) (lf 8560226095687728234544) (lf 16040943823) (lf 16040943823))) (node (node (lf 10671546503) (lf 756683906530738192) (lf 10671546503) (lf 10671546503)) (node (lf 11363716799950764785684) (lf 1008908577555349562) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1008921229322158224) (lf 7674692288364302270476) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3350935))) (node (node (node (lf 2617434119) (lf 3506487) (lf 2617434119) (lf 2617434119)) (node (lf 88255274414894044026257412) (lf 1008898681950502940) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738221977629) (lf 950363984912433172) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510321693) (lf 855774099891798052) (lf 6510321693) (lf 6510321693))) (node (node (lf 95117487743109) (lf 3375473) (lf 95117487743109) (lf 95117487743109)) (node (lf 102815948431499) (lf 810734798640676894) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729259987013) (lf 1099005866588143720) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 6936777502612443775012) (lf 15369543845) (lf 15369543845))) (node (node (lf 7674566190327676371080) (lf 100066497396790) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 35737416622097) (lf 98964099989550) (lf 35737416622097) (lf 35737416622097)) (node (lf 100948774286038799349235726) (lf 6936615359831718608908) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7852679219) (lf 8781695117560772362300) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268876937) (lf 900799095143661584) (lf 10268876937) (lf 10268876937)) (node (lf 9002857884217955877012) (lf 954876376337989696) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 1071944681774759950) (lf 121510330671253) (lf 121510330671253)) (lf 3440913)))) (node (node (node (node (lf 155659) (lf 3522845) (lf 155659) (lf 155659)) (node (lf 10478164998020038606860) (lf 711652308303462424) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9076653868811560468630) (lf 950349690455752712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023635) (lf 846764700808478740) (lf 2023635) (lf 2023635))) (node (node (lf 84122371432583) (lf 3342661) (lf 84122371432583) (lf 84122371432583)) (node (lf 1035927981128999074) (lf 837768490630152220) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 34638576148527) (lf 950367284521107492) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709823844512) (lf 1071950180540858410) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 87420906365063) (lf 89619861569552) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318390292621) (lf 774711502937882664) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668971721) (lf 747685508200841224) (lf 128107668971721) (lf 128107668971721)) (node (lf 66527500509225) (lf 8560136018197622521894) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 46731190542357) (lf 10939727936) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466419) (lf 837768494790950964) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 6493992581253686394892) (lf 53331750412361) (lf 53331750412361)) (lf 16577880247))) (node (node (node (lf 1597587) (lf 3260711) (lf 1597587) (lf 1597587)) (node (lf 720663361889681550) (lf 918817891968090136) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 34638576115755) (lf 950340894631034892) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901657) (lf 6936741465019331723284) (lf 8120901657) (lf 8120901657))) (node (node (lf 7379454317793767399556) (lf 3490127) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11342766245) (lf 112155286831132) (lf 11342766245) (lf 11342766245)) (node (lf 1614019) (lf 950367284923760682) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 882808891795603516) (lf 1876131) (lf 1876131))) (node (node (lf 26939175837705) (lf 4496818204) (lf 26939175837705) (lf 26939175837705)) (node (lf 34637904994347) (lf 810742494416715820) (lf 34637904994347) (lf 34637904994347)) (node (lf 15772246155) (lf 8560036922513145774088) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 8560226092389193351210) (lf 16040943819) (lf 16040943819))) (node (node (lf 954846693886673028) (lf 711647907975233552) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1482805) (lf 954863182198341686) (lf 1482805) (lf 1482805)) (node (lf 123709085573325) (lf 9002776796880513089548) (lf 123709085573325) (lf 123709085573325)) (lf 991297))) (node (node (node (lf 13221568645) (lf 3211569) (lf 13221568645) (lf 13221568645)) (node (lf 352291) (lf 900806791724777500) (lf 352291) (lf 352291)) (node (lf 855787295844221082) (lf 950362884998135822) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1007643) (lf 7231979442191768993812) (lf 1007643) (lf 1007643))) (node (node (lf 42333143932939) (lf 3440993) (lf 42333143932939) (lf 42333143932939)) (node (lf 15637815465) (lf 113257751363612) (lf 15637815465) (lf 15637815465)) (node (lf 8412670172895966150788) (lf 1098994319501459506) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564549) (lf 6494019616045590200356) (lf 7852564549) (lf 7852564549))) (node (node (lf 114910844559503) (lf 94568939716652) (lf 114910844559503) (lf 114910844559503)) (node (lf 61027123585063) (lf 927836086473326636) (lf 61027123585063) (lf 61027123585063)) (node (lf 14027432133) (lf 8781496930589865377800) (lf 14027432133) (lf 14027432133)) (node (lf 7449944145) (lf 7674692309255023198258) (lf 7449944145) (lf 7449944145))) (node (node (lf 1261021641035644936) (lf 774698308798349328) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 16443154611) (lf 927843785873408058) (lf 16443154611) (lf 16443154611)) (node (lf 1745107) (lf 7674701295563557027852) (lf 1745107) (lf 1745107)) (lf 3211529))) (node (node (node (lf 10134610055) (lf 3244349) (lf 10134610055) (lf 10134610055)) (node (lf 125906229469349) (lf 819749693805658140) (lf 125906229469349) (lf 125906229469349)) (node (lf 11658630518499585720364) (lf 116009483894820) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 15101305045) (lf 1098968479770247204) (lf 15101305045) (lf 15101305045))) (node (node (lf 918813498284261508) (lf 3482023) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8633913990596238000266) (lf 819742001653530654) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535120437257) (lf 6272523563778688778248) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 7231970443788607258660) (lf 7449927719) (lf 7449927719))) (node (node (lf 7674638256168252833928) (lf 102265520652346) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288703017) (lf 102258876825646) (lf 3288703017) (lf 3288703017)) (node (lf 114912858300559) (lf 6493920523659648335884) (lf 114912858300559) (lf 114912858300559)) (node (lf 1108019665060905138) (lf 8781695128555888640080) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 7969714099905612644488) (lf 1008885487811166224) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11437512784544503578662) (lf 116556286296128) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9003002018649834406036) (lf 6936741461720796839950) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3178773)))) (node (node (node (node (lf 1138821) (lf 3473695) (lf 1138821) (lf 1138821)) (node (lf 10551960965571011592206) (lf 7822176175558769311768) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12148088985) (lf 950357387037261832) (lf 12148088985) (lf 12148088985)) (node (lf 2023575) (lf 6125057704176870785044) (lf 2023575) (lf 2023575))) (node (node (lf 84122371432581) (lf 3457353) (lf 84122371432581) (lf 84122371432581)) (node (lf 1384489) (lf 98964099989532) (lf 1384489) (lf 1384489)) (node (lf 11732417495893935570990) (lf 1098994318561935396) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 876645) (lf 855780696961564720) (lf 876645) (lf 876645))) (node (node (lf 7600770206283894702214) (lf 107212047908880) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12684992683) (lf 92367030173736) (lf 12684992683) (lf 12684992683)) (node (lf 8560262142083443769540) (lf 846764700003172360) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108541542600) (lf 7231916403891613597738) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 83418980732527781374738436) (lf 112163273244748) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 92487031301390908245950482) (lf 954862082686713908) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750412305) (lf 7674584201973245181964) (lf 53331750412305) (lf 53331750412305)) (lf 8121131113))) (node (node (node (lf 1409359877) (lf 3244331) (lf 1409359877) (lf 1409359877)) (node (lf 855771350710796430) (lf 83570937298968) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 94905178124558541550600218) (lf 950356287794053132) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272265) (lf 6936768486617095995412) (lf 15101272265) (lf 15101272265))) (node (node (lf 2885804043) (lf 3424597) (lf 2885804043) (lf 2885804043)) (node (lf 97318121824393) (lf 8053587996) (lf 97318121824393) (lf 97318121824393)) (node (lf 46734412161093) (lf 1071972721200316458) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 1098981673909780540) (lf 1892515) (lf 1892515))) (node (node (lf 10035389090457605750796) (lf 123158389325852) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 26941189316623) (lf 94566053429292) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388872717) (lf 7674611221371986198536) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925293) (lf 7010609521500759752752) (lf 1925293) (lf 1925293))) (node (node (lf 2080579607) (lf 837748699420655632) (lf 2080579607) (lf 2080579607)) (node (lf 29140480991253) (lf 918834387595395126) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085573265) (lf 7231916387398939181068) (lf 123709085573265) (lf 123709085573265)) (lf 3187075))) (node (node (node (lf 11074183301) (lf 3227955) (lf 11074183301) (lf 11074183301)) (node (lf 1400995) (lf 1008893184392282140) (lf 1400995) (lf 1400995)) (node (lf 1548349) (lf 1071972719321268238) (lf 1548349) (lf 1548349)) (node (lf 1810587) (lf 8560226080294565445652) (lf 1810587) (lf 1810587))) (node (node (lf 42333143932933) (lf 3162467) (lf 42333143932933) (lf 42333143932933)) (node (lf 1400875) (lf 756691606870229022) (lf 1400875) (lf 1400875)) (node (lf 4899528711) (lf 1044951124644003900) (lf 4899528711) (lf 4899528711)) (node (lf 16443580645) (lf 8560054952304818077732) (lf 16443580645) (lf 16443580645))) (node (node (lf 97317584773261) (lf 13086752814) (lf 97317584773261) (lf 97317584773261)) (node (lf 1450033) (lf 7822320301741961707564) (lf 1450033) (lf 1450033)) (node (lf 14832738501) (lf 8560172030501967134728) (lf 14832738501) (lf 14832738501)) (node (lf 7449747505) (lf 9002947954557074407474) (lf 7449747505) (lf 7449747505))) (node (node (lf 1261056275853262856) (lf 1008885487811018768) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12685058197) (lf 927851479636181056) (lf 12685058197) (lf 12685058197)) (node (lf 1744981) (lf 8560226075896518934540) (lf 1744981) (lf 1744981)) (lf 3244301))) (node (node (node (lf 13356032135) (lf 3350935) (lf 13356032135) (lf 13356032135)) (node (lf 8412526040113757855906) (lf 1008900880973791260) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 103916399665325) (lf 116010423418930) (lf 103916399665325) (lf 103916399665325)) (node (lf 1810645) (lf 846768000148668454) (lf 1810645) (lf 1810645))) (node (node (lf 918828891648401540) (lf 3309941) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 33538393350187) (lf 900806791725056030) (lf 33538393350187) (lf 33538393350187)) (node (lf 99135754491495030974873608) (lf 7674476113383164837896) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15638257863) (lf 9002857874867945439268) (lf 15638257863) (lf 15638257863))) (node (node (lf 3422724115) (lf 107214866939962) (lf 3422724115) (lf 3422724115)) (node (lf 35737416572945) (lf 113254932676654) (lf 35737416572945) (lf 35737416572945)) (node (lf 131405532717199) (lf 9002677717688710758412) (lf 131405532717199) (lf 131405532717199)) (lf 66528305913909)) (node (node (lf 3959676955) (lf 7822320286348798918672) (lf 3959676955) (lf 3959676955)) (node (lf 12819292339) (lf 918844283200045128) (lf 12819292339) (lf 12819292339)) (node (lf 729159) (lf 7010609502809062080526) (lf 729159) (lf 729159)) (lf 3326229)))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 1138823) (lf 1138823)) (node (lf 86441664369572064459407374) (lf 83570937151512) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12215189656) (lf 936823494854443016) (lf 12215189656) (lf 12215189656)) (node (lf 5973385289) (lf 6936714443421567451156) (lf 5973385289) (lf 5973385289))) (node (node (lf 110511187435657) (lf 3440973) (lf 110511187435657) (lf 110511187435657)) (node (lf 26940786663433) (lf 1008906378532012060) (lf 26940786663433) (lf 26940786663433)) (node (lf 12819292319) (lf 950363986120392742) (lf 12819292319) (lf 12819292319)) (node (lf 942187) (lf 1071953479075741744) (lf 942187) (lf 942187))) (node (node (lf 927828394254614662) (lf 878304192119652376) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11879686309) (lf 900812289283194920) (lf 11879686309) (lf 11879686309)) (node (lf 8560262142083443769480) (lf 6493992579054663139336) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108541313192) (lf 7010609518202224869418) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 99516071190675) (lf 116561319755860) (lf 99516071190675) (lf 99516071190675)) (node (lf 102816485367955) (lf 927840487338524724) (lf 102816485367955) (lf 102816485367955)) (node (lf 44535388905489) (lf 6936723446222775697420) (lf 44535388905489) (lf 44535388905489)) (lf 1810621))) (node (node (node (lf 2483134469) (lf 3391789) (lf 2483134469) (lf 2483134469)) (node (lf 123705863905425) (lf 927825094175735832) (lf 123705863905425) (lf 123705863905425)) (node (lf 103916399648939) (lf 950373879980359692) (lf 103916399648939) (lf 103916399648939)) (node (lf 778333) (lf 9002803822876323872788) (lf 778333) (lf 778333))) (node (node (lf 13624254603) (lf 3359063) (lf 13624254603) (lf 13624254603)) (node (lf 128104447402121) (lf 1008916274136809500) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111747322053) (lf 950373882396278832) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 1044949473497514064) (lf 1990851) (lf 1990851))) (node (node (lf 88520417992845) (lf 107212987432990) (lf 88520417992845) (lf 88520417992845)) (node (lf 61026184060943) (lf 819749694476828716) (lf 61026184060943) (lf 61026184060943)) (node (lf 12248998395249496195084) (lf 7674638242969750470664) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1679533) (lf 8781496952580097933360) (lf 1679533) (lf 1679533))) (node (node (lf 10671562903) (lf 927820693310242832) (lf 10671562903) (lf 10671562903)) (node (lf 64325524299813) (lf 900822184887844922) (lf 64325524299813) (lf 64325524299813)) (node (lf 123709085524113) (lf 9002803818478277361676) (lf 123709085524113) (lf 123709085524113)) (lf 3252619))) (node (node (node (lf 1105927) (lf 3506485) (lf 1105927) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 837761893560287260) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 33539064504365) (lf 950350790772703252) (lf 33539064504365) (lf 33539064504365)) (node (lf 120960373571738) (lf 765702107344224292) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 81000834017446539126980612) (lf 3211625) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90067113590792198824411146) (lf 819741997224280094) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15503843527) (lf 1071972722542493758) (lf 15503843527) (lf 15503843527)) (node (lf 1876165) (lf 6936768495413189017636) (lf 1876165) (lf 1876165))) (node (node (lf 114909770817673) (lf 98966985769012) (lf 114909770817673) (lf 114909770817673)) (node (lf 3288719405) (lf 954857687056285740) (lf 3288719405) (lf 3288719405)) (node (lf 1695823) (lf 720654015100207116) (lf 1695823) (lf 1695823)) (node (lf 663601) (lf 8560172059089269456956) (lf 663601) (lf 663601))) (node (node (lf 10805780631) (lf 819734301314039824) (lf 10805780631) (lf 10805780631)) (node (lf 16443154581) (lf 927853678659469376) (lf 16443154581) (lf 16443154581)) (node (lf 102762089264516544363790356) (lf 792721504877281294) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3162383))) (node (node (node (lf 13745036271621) (lf 3506497) (lf 13745036271621) (lf 13745036271621)) (node (lf 1368103) (lf 102258474074140) (lf 1368103) (lf 1368103)) (node (lf 103916332548268) (lf 130856044986478) (lf 103916332548268) (lf 103916332548268)) (node (lf 778271) (lf 1098969579281874982) (lf 778271) (lf 778271))) (node (node (lf 43432789811215) (lf 3424633) (lf 43432789811215) (lf 43432789811215)) (node (lf 33538124898317) (lf 1008893184392560670) (lf 33538124898317) (lf 33538124898317)) (node (lf 128106595147973) (lf 6936615357632695353352) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 6494019617145101828134) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403111059) (lf 112163272884288) (lf 10403111059) (lf 10403111059)) (node (lf 91880723694654925561987088) (lf 109959216431150) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1071971074416656526) (lf 792721504743063564) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16443662517)) (node (node (lf 12550627475) (lf 927820696129224720) (lf 12550627475) (lf 12550627475)) (node (lf 12819292327) (lf 954875279242330188) (lf 12819292327) (lf 12819292327)) (node (lf 581655) (lf 8781496933888400261134) (lf 581655) (lf 581655)) (lf 3473689))))) (node (node (node (node (node (lf 90117) (lf 3440925) (lf 90117) (lf 90117)) (node (lf 10478020865789331144716) (lf 900803493189877784) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 105015642841255) (lf 950337595827666952) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023641) (lf 765699907515662356) (lf 2023641) (lf 2023641))) (node (node (lf 79790579942186610048679940) (lf 3227973) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120682653817520134) (lf 116553870065692) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738356211759) (lf 950357388916310052) (lf 35738356211759) (lf 35738356211759)) (node (lf 123709622460577) (lf 882798996190953514) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 81605370723245044522893318) (lf 3219847) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11068316686594672508940) (lf 954849990474891294) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 114912455598217) (lf 6936642379230459625480) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121032777) (lf 9002812839971183280166) (lf 8121032777) (lf 8121032777))) (node (node (lf 15944596496403) (lf 123156241842240) (lf 15944596496403) (lf 15944596496403)) (node (lf 11879678096) (lf 819754092523339828) (lf 11879678096) (lf 11879678096)) (node (lf 53331750412365) (lf 1044923083876270092) (lf 53331750412365) (lf 53331750412365)) (lf 2023543))) (node (node (node (lf 1335435) (lf 3162407) (lf 1335435) (lf 1335435)) (node (lf 105014166282383) (lf 837753097870065688) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064487979) (lf 1071972718918615048) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288921) (lf 6567788569145960087572) (lf 6510288921) (lf 6510288921))) (node (node (lf 7379454313395251101828) (lf 3408207) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727112224777) (lf 1008908577555300380) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362575921) (lf 950357389318963242) (lf 4362575921) (lf 4362575921)) (node (lf 1925349) (lf 1071954578587369522) (lf 1925349) (lf 1925349))) (node (node (lf 26939175854089) (lf 107212585238552) (lf 26939175854089) (lf 26939175854089)) (node (lf 12684992653) (lf 92367030321192) (lf 12684992653) (lf 12684992653)) (node (lf 13758980235) (lf 6494001586253917896712) (lf 13758980235) (lf 13758980235)) (node (lf 1958123) (lf 8560145027595900534826) (lf 1958123) (lf 1958123))) (node (node (lf 117110136316053) (lf 684626312492679184) (lf 117110136316053) (lf 117110136316053)) (node (lf 8929043885775664726162) (lf 900819985864589366) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436416017) (lf 7674611223571009454092) (lf 5436416017) (lf 5436416017)) (lf 1949886))) (node (node (node (lf 9463472261) (lf 3457327) (lf 9463472261) (lf 9463472261)) (node (lf 123156108083344) (lf 810734797835190300) (lf 123156108083344) (lf 123156108083344)) (node (lf 105015911211163) (lf 950350790370050062) (lf 105015911211163) (lf 105015911211163)) (node (lf 679963) (lf 7674692292762348781588) (lf 679963) (lf 679963))) (node (node (lf 13624500363) (lf 3318163) (lf 13624500363) (lf 13624500363)) (node (lf 15637749925) (lf 112158239719452) (lf 15637749925) (lf 15637749925)) (node (lf 7822338331541218279556) (lf 950373882530496562) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 6936723459416915230756) (lf 7852597349) (lf 7852597349))) (node (node (lf 114908697059465) (lf 1008913530189774888) (lf 114908697059465) (lf 114908697059465)) (node (lf 61027123585067) (lf 837764096744439852) (lf 61027123585067) (lf 61027123585067)) (node (lf 13758980293) (lf 7231970428395444469768) (lf 13758980293) (lf 13758980293)) (node (lf 16040911055) (lf 9002947953457562779696) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282224791) (lf 7822176171160722800656) (lf 12282224791) (lf 12282224791)) (node (lf 12685058227) (lf 102262634971194) (lf 12685058227) (lf 12685058227)) (node (lf 1008921229187940496) (lf 8560136003903971360780) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3514795))) (node (node (node (lf 9597689991) (lf 3359035) (lf 9597689991) (lf 9597689991)) (node (lf 99517413531813) (lf 92367030124572) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738221912093) (lf 1044951121959649300) (lf 35738221912093) (lf 35738221912093)) (node (lf 6241820749) (lf 882795697656070180) (lf 6241820749) (lf 6241820749))) (node (node (lf 112709673787525) (lf 3408241) (lf 112709673787525) (lf 112709673787525)) (node (lf 837764100167843978) (lf 810734802398773278) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 40136939708425) (lf 1099009165123027054) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 7010564478907416199204) (lf 1892455) (lf 1892455))) (node (node (lf 7674638247921714299016) (lf 107214598045750) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4362477615) (lf 837769590141796398) (lf 4362477615) (lf 4362477615)) (node (lf 100949364644900102929465358) (lf 7674485122781442850828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 9003056046445689634876) (lf 16577896691) (lf 16577896691))) (node (node (lf 14563877013) (lf 918813493921579024) (lf 14563877013) (lf 14563877013)) (node (lf 1499191) (lf 1008919572671742016) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 6936714440123032567822) (lf 134704470204565) (lf 134704470204565)) (lf 3457297)))) (node (node (node (node (lf 548875) (lf 3359007) (lf 548875) (lf 548875)) (node (lf 85837127663780156267462668) (lf 7526983234382605828120) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12282405033) (lf 950350789967396872) (lf 12282405033) (lf 12282405033)) (node (lf 1728663) (lf 936836693356052500) (lf 1728663) (lf 1728663))) (node (node (lf 92918464454791) (lf 3375433) (lf 92918464454791) (lf 92918464454791)) (node (lf 1035920284480454790) (lf 98960341893148) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 34638576148511) (lf 950373881590972452) (lf 34638576148511) (lf 34638576148511)) (node (lf 123709823778976) (lf 1098971778305130538) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 113809185431687) (lf 79169333723152) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879686315) (lf 810740295393460264) (lf 11879686315) (lf 11879686315)) (node (lf 119311039013001) (lf 765699906710355976) (lf 119311039013001) (lf 119311039013001)) (node (lf 108807751456828358694338600) (lf 8781496947082539794470) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 46732801155093) (lf 13087211584) (lf 46732801155093) (lf 46732801155093)) (node (lf 32439284441139) (lf 900818886352961588) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465225) (lf 6567779557548658819084) (lf 5436465225) (lf 5436465225)) (lf 2023655))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 855771900802187414) (lf 927825091357048856) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 94902964506261946789871642) (lf 116009215295500) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15101272277) (lf 8560054943508725055508) (lf 15101272277) (lf 15101272277))) (node (node (lf 1138699) (lf 3539279) (lf 1138699) (lf 1138699)) (node (lf 92919941079177) (lf 113254932676636) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630403) (lf 950373881993625642) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 936852087324147772) (lf 1925351) (lf 1925351))) (node (node (lf 44531361882121) (lf 13086752796) (lf 44531361882121) (lf 44531361882121)) (node (lf 26941189349391) (lf 837764092583591980) (lf 26941189349391) (lf 26941189349391)) (node (lf 8634004080183119200394) (lf 6494019600652427411464) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943787) (lf 8781695107665167712298) (lf 16040943787) (lf 16040943787))) (node (node (lf 954862087250813074) (lf 756683904920027152) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 33538661834789) (lf 1008906378532094006) (lf 33538661834789) (lf 33538661834789)) (node (lf 114912858316945) (lf 6567833600744187363340) (lf 114912858316945) (lf 114912858316945)) (lf 8120967233))) (node (node (node (lf 10000375941) (lf 3309873) (lf 10000375941) (lf 10000375941)) (node (lf 417827) (lf 918821190502694940) (lf 417827) (lf 417827)) (node (lf 855787295844155546) (lf 950363984509779982) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 104576584825608356753915930) (lf 8560145015501272629268) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 24740957921293) (lf 3473761) (lf 24740957921293) (lf 24740957921293)) (node (lf 128104984289417) (lf 116556286296092) (lf 128104984289417) (lf 128104984289417)) (node (lf 1630279) (lf 950363987596787772) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 6567806592340562624548) (lf 7852564517) (lf 7852564517))) (node (node (lf 88520417976457) (lf 107213927415852) (lf 88520417976457) (lf 88520417976457)) (node (lf 61026049777679) (lf 954857684640202796) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724033677) (lf 9002857859474782650376) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449944113) (lf 9002857882564526833714) (lf 7449944113) (lf 7449944113))) (node (node (lf 10330573011789929414664) (lf 819734300642885648) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 99517816152213) (lf 954865383637680186) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728707) (lf 7674728317161321299980) (lf 1728707) (lf 1728707)) (lf 3293449))) (node (node (node (lf 11208351879) (lf 3277117) (lf 11208351879) (lf 11208351879)) (node (lf 99517413499013) (lf 837764092583575580) (lf 99517413499013) (lf 99517413499013)) (node (lf 11658630518499585654812) (lf 116009618112550) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 15101305037) (lf 765703206855852070) (lf 15101305037) (lf 15101305037))) (node (node (lf 7527046280383705464964) (lf 3178869) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1053944578863022218) (lf 837756396404949022) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 57729259970569) (lf 6493884492663606050824) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 7674692301558441803812) (lf 6912794663) (lf 6912794663))) (node (node (lf 1204243) (lf 954870335869190202) (lf 1204243) (lf 1204243)) (node (lf 35737416605713) (lf 102262634922030) (lf 35737416605713) (lf 35737416605713)) (node (lf 131405666967751) (lf 6567707499954620760076) (lf 131405666967751) (lf 131405666967751)) (node (lf 2007157) (lf 9003056057440805912656) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 79172890787856) (lf 1269787) (lf 1269787)) (node (lf 11437512784544503578646) (lf 123153356161088) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9002984002601856041108) (lf 6936768483318561112078) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227925)))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 1204357) (lf 1204357)) (node (lf 10551960982613777399830) (lf 774702703086764056) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 100067639099544) (lf 950362884595482632) (lf 100067639099544) (lf 100067639099544)) (node (lf 1108004269683425430) (lf 6272631656766815633428) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 92918464454789) (lf 3539273) (lf 92918464454789) (lf 92918464454789)) (node (lf 26940786663461) (lf 837769590141796380) (lf 26940786663461) (lf 26940786663461)) (node (lf 105015911309471) (lf 950352991003951142) (lf 105015911309471) (lf 105015911309471)) (node (lf 942181) (lf 882802294725836848) (lf 942181) (lf 942181))) (node (node (lf 927820697673220230) (lf 89619862323216) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11611234445) (lf 810740296198815784) (lf 11611234445) (lf 11611234445)) (node (lf 7969930299079227113608) (lf 936836692550746120) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108541542568) (lf 7674638261661448142890) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 83418980840614172431630340) (lf 113262784872526) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 92487031319405306755432466) (lf 1008905279020466228) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5436465169) (lf 8560027917512914272268) (lf 5436465169) (lf 5436465169)) (lf 13872496543863466164312))) (node (node (node (lf 2483101701) (lf 3260715) (lf 2483101701) (lf 2483101701)) (node (lf 88521357598865) (lf 7822320290746845429784) (lf 88521357598865) (lf 88521357598865)) (node (lf 105016045559987) (lf 950357387305697292) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101272217) (lf 7010555462912068419604) (lf 15101272217) (lf 15101272217))) (node (node (lf 9597722763) (lf 3473749) (lf 9597722763) (lf 9597722763)) (node (lf 128104984289447) (lf 918844280247222300) (lf 128104984289447) (lf 128104984289447)) (node (lf 97926681079912863791333380) (lf 1098994318964588586) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 1044939577892864062) (lf 1990891) (lf 1990891))) (node (node (lf 10035389090457605750792) (lf 10939727900) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 61026184060967) (lf 810742495222071340) (lf 61026184060967) (lf 61026184060967)) (node (lf 51132458639373) (lf 8560054936911655288840) (lf 51132458639373) (lf 51132458639373)) (node (lf 15772262573) (lf 7231970450385677025328) (lf 15772262573) (lf 15772262573))) (node (node (lf 3691192343) (lf 79169132396560) (lf 3691192343) (lf 3691192343)) (node (lf 64324987412517) (lf 927841586850152502) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085556937) (lf 7674638245168773726220) (lf 123709085556937) (lf 123709085556937)) (lf 3195139))) (node (node (node (lf 13221666949) (lf 3277107) (lf 13221666949) (lf 13221666949)) (node (lf 1466531) (lf 86869471903772) (lf 1466531) (lf 1466531)) (node (lf 35738222026805) (lf 1098994317085540366) (lf 35738222026805) (lf 35738222026805)) (node (lf 1728715) (lf 9002947938064399990804) (lf 1728715) (lf 1728715))) (node (node (lf 42334217805837) (lf 3228003) (lf 42334217805837) (lf 42334217805837)) (node (lf 32438747504683) (lf 774706001621647390) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893181639) (lf 1071972722408276028) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 8781415881189735350308) (lf 15638241477) (lf 15638241477))) (node (node (lf 114909770817677) (lf 123158389325870) (lf 114909770817677) (lf 114909770817677)) (node (lf 26941189365801) (lf 900814491527741484) (lf 26941189365801) (lf 26941189365801)) (node (lf 13758931085) (lf 8560226073697495678984) (lf 13758931085) (lf 13758931085)) (node (lf 860241) (lf 7674701321951836094524) (lf 860241) (lf 860241))) (node (node (lf 1261056275853246472) (lf 79172890640400) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 16443220149) (lf 954873077803057216) (lf 16443220149) (lf 16443220149)) (node (lf 64327672045589) (lf 6493920524759159963662) (lf 64327672045589) (lf 64327672045589)) (lf 3260685))) (node (node (node (lf 7305658333200028598407) (lf 3375425) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8412490009117514285188) (lf 94566053412892) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12685107381) (lf 116011094507580) (lf 12685107381) (lf 12685107381)) (node (lf 1810637) (lf 936839992696242214) (lf 1810637) (lf 1810637))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 26941055131661) (lf 918821190502973470) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135754527527676485877768) (lf 8559919828922833928200) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257831) (lf 9002866882067200196644) (lf 15638257831) (lf 15638257831))) (node (node (lf 82814444134824463330082835) (lf 109962102112320) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362477609) (lf 116553870213166) (lf 4362477609) (lf 4362477609)) (node (lf 131405532684431) (lf 738678309214519308) (lf 131405532684431) (lf 131405532684431)) (lf 13724918087124272316468)) (node (node (lf 10671579283) (lf 900799098364952592) (lf 10671579283) (lf 10671579283)) (node (lf 12282388647) (lf 954873080219074632) (lf 12282388647) (lf 12282388647)) (node (lf 974937) (lf 7231970431693979353102) (lf 974937) (lf 974937)) (lf 3375385)))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 1204359) (lf 1204359)) (node (lf 88521357615247) (lf 810731500105793560) (lf 88521357615247) (lf 88521357615247)) (node (lf 12080971928) (lf 950373879711924232) (lf 12080971928) (lf 12080971928)) (node (lf 8120901717) (lf 7010501419716539875348) (lf 8120901717) (lf 8120901717))) (node (node (lf 110512261177481) (lf 3457357) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727649128487) (lf 100063611633692) (lf 57727649128487) (lf 57727649128487)) (node (lf 105015844192414) (lf 950367284655325222) (lf 105015844192414) (lf 105015844192414)) (node (lf 876611) (lf 1098975076840013872) (lf 876611) (lf 876611))) (node (node (lf 1187857) (lf 89620398735384) (lf 1187857) (lf 1187857)) (node (lf 12685025453) (lf 918826688061112360) (lf 12685025453) (lf 12685025453)) (node (lf 8560262142083443753096) (lf 6936714436824497684488) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108407095464) (lf 7231970447087142141994) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 117108257235091) (lf 123156242038880) (lf 117108257235091) (lf 117108257235091)) (node (lf 133603213615283) (lf 954862085102796852) (lf 133603213615283) (lf 133603213615283)) (node (lf 6510223437) (lf 6494019602851450667020) (lf 6510223437) (lf 6510223437)) (lf 16376365244))) (node (node (node (lf 4630618117) (lf 3457325) (lf 4630618117) (lf 4630618117)) (node (lf 88521290481808) (lf 8265096191712208519192) (lf 88521290481808) (lf 88521290481808)) (node (lf 103916399648923) (lf 1098994316951322636) (lf 103916399648923) (lf 103916399648923)) (node (lf 761931) (lf 6936777493816350752788) (lf 761931) (lf 761931))) (node (node (lf 10403045515) (lf 3424599) (lf 10403045515) (lf 10403045515)) (node (lf 11879653541) (lf 109959216431132) (lf 11879653541) (lf 11879653541)) (node (lf 125907840344261) (lf 1044951123838697520) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 1071984265401319528) (lf 1990819) (lf 1990819))) (node (node (lf 97316511015053) (lf 89620801847326) (lf 97316511015053) (lf 97316511015053)) (node (lf 34637770743847) (lf 8264961094718503436332) (lf 34637770743847) (lf 34637770743847)) (node (lf 12249052440094493458444) (lf 8560081958509419560968) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 128658162942124) (lf 7674701315354766327856) (lf 128658162942124) (lf 128658162942124))) (node (node (lf 10268893319) (lf 79172890492944) (lf 10268893319) (lf 10268893319)) (node (lf 64325524299797) (lf 918836583665762362) (lf 64325524299797) (lf 64325524299797)) (node (lf 1008921229322191048) (lf 8560090967907697573900) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3285391))) (node (node (node (lf 1006706695) (lf 3359031) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414894044227608610) (lf 92363272028188) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 33539064504349) (lf 950352989795991572) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810525) (lf 792723705108496420) (lf 1810525) (lf 1810525))) (node (node (lf 81000834017453136196747268) (lf 3309929) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 90068884532267570048622626) (lf 837756396002197534) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 13893165191) (lf 1044951125180874820) (lf 13893165191) (lf 13893165191)) (node (lf 1876133) (lf 7674638258362913259556) (lf 1876133) (lf 1876133))) (node (node (lf 114910844559497) (lf 1008913530995081268) (lf 114910844559497) (lf 114910844559497)) (node (lf 35737416622121) (lf 1008900882584829996) (lf 35737416622121) (lf 35737416622121)) (node (lf 61028331806735) (lf 6051171644292049518604) (lf 61028331806735) (lf 61028331806735)) (node (lf 1657385142991847472) (lf 8560226102284798001212) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10268893321) (lf 819734305072136208) (lf 10268893321) (lf 10268893321)) (node (lf 103915996881045) (lf 954875276826345536) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632852) (lf 801728704132038670) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3293455))) (node (node (node (lf 22541666230281) (lf 3522881) (lf 22541666230281) (lf 22541666230281)) (node (lf 30239724216359) (lf 4295344156) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564735) (lf 134154579869812) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 792727003643379754) (lf 1843297) (lf 1843297))) (node (node (lf 43433863553039) (lf 3449251) (lf 43433863553039) (lf 43433863553039)) (node (lf 33538393350181) (lf 86869472182302) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912455614601) (lf 7674485120582419595272) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 6936741474914936373286) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 113262784528448) (lf 12013723795) (lf 12013723795)) (node (lf 97318390276241) (lf 112158239719470) (lf 97318390276241) (lf 97318390276241)) (node (lf 1071971074416623758) (lf 801728703997820940) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16443547861)) (node (node (lf 12550627467) (lf 954842293893496848) (lf 12550627467) (lf 12550627467)) (node (lf 12819292311) (lf 1008918474770874444) (lf 12819292311) (lf 12819292311)) (node (lf 974871) (lf 8781587005880947834894) (lf 974871) (lf 974871)) (lf 3490073))))) (node (node (node (node (node (lf 90119) (lf 3473693) (lf 90119) (lf 90119)) (node (lf 10478164980977407000588) (lf 918817891967795224) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015642841239) (lf 950340894362599432) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777815) (lf 792721505279934484) (lf 1777815) (lf 1777815))) (node (node (lf 79791760605864921497911300) (lf 3260741) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120685952352403462) (lf 8053440540) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356211743) (lf 950362886474530852) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709823844560) (lf 936842191719497770) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 87420906365067) (lf 3416479) (lf 87420906365067) (lf 87420906365067)) (node (lf 11068316686594672459788) (lf 1008893186003435550) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 128107668906181) (lf 7674512142180183867400) (lf 128107668906181) (lf 128107668906181)) (node (lf 8121032745) (lf 7010609516003201613862) (lf 8121032745) (lf 8121032745))) (node (node (lf 46730922074131) (lf 123151745310784) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879645328) (lf 819754096281436212) (lf 11879645328) (lf 11879645328)) (node (lf 5436465229) (lf 1098966279404814348) (lf 5436465229) (lf 5436465229)) (lf 8121147447))) (node (node (node (lf 1597579) (lf 3211559) (lf 1597579) (lf 1597579)) (node (lf 105014032031887) (lf 837753101628162072) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064422427) (lf 1098994316682887176) (lf 33539064422427) (lf 33539064422427)) (node (lf 8120901705) (lf 9002758786880050085908) (lf 8120901705) (lf 8120901705))) (node (node (lf 7379454317793297612932) (lf 3440975) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57727649128457) (lf 102262634922012) (lf 57727649128457) (lf 57727649128457)) (node (lf 1441187619047702576) (lf 950362886877184042) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990885) (lf 1098976176351641650) (lf 1990885) (lf 1990885))) (node (node (lf 44531361898505) (lf 107214866432028) (lf 44531361898505) (lf 44531361898505)) (node (lf 6936768500368374268044) (lf 7822320299542938452008) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772278987) (lf 6936723444023752441864) (lf 15772278987) (lf 15772278987)) (node (lf 1925323) (lf 7674728333653995716650) (lf 1925323) (lf 1925323))) (node (node (lf 117110136283269) (lf 7822104113566684741648) (lf 117110136283269) (lf 117110136283269)) (node (lf 8929061900174174208146) (lf 918834384642506806) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6510223377) (lf 8560054939110678544396) (lf 6510223377) (lf 6510223377)) (lf 16510730430))) (node (node (node (lf 10000343173) (lf 3522863) (lf 10000343173) (lf 10000343173)) (node (lf 303139) (lf 819741997224149020) (lf 303139) (lf 303139)) (node (lf 102816351084699) (lf 950352989393338382) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007691) (lf 8560136008302017871892) (lf 1007691) (lf 1007691))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 128104447385737) (lf 954876376337989660) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412634141899923931268) (lf 1044951123972915250) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 8560036937906308562980) (lf 7047258181) (lf 7047258181))) (node (node (lf 97317584773263) (lf 94568939110444) (lf 97317584773263) (lf 97317584773263)) (node (lf 61026049810447) (lf 900814488306450476) (lf 61026049810447) (lf 61026049810447)) (node (lf 112713566560397) (lf 7674692286165279014920) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344877774) (lf 8781695110963702595632) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 6715326495144419672198) (lf 774698305040252944) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148170917) (lf 7822320309438543102010) (lf 12148170917) (lf 12148170917)) (node (lf 696403) (lf 8781496932788888633356) (lf 696403) (lf 696403)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 3391803) (lf 10134560903) (lf 10134560903)) (node (lf 95119098552453) (lf 94561087356956) (lf 95119098552453) (lf 95119098552453)) (node (lf 33538661785629) (lf 1071972719723921428) (lf 33538661785629) (lf 33538661785629)) (node (lf 6241820701) (lf 936838893184614436) (lf 6241820701) (lf 6241820701))) (node (node (lf 112711552868493) (lf 3441009) (lf 112711552868493) (lf 112711552868493)) (node (lf 1053944578930204834) (lf 6863008537417445982238) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57729259986953) (lf 5239505895649074839560) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 7674647265562168016932) (lf 7449944167) (lf 7449944167))) (node (node (lf 7674638256168252850316) (lf 1008913531129298998) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3288719377) (lf 100059853537326) (lf 3288719377) (lf 3288719377)) (node (lf 100949364644900102929432590) (lf 720657313635139596) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662515) (lf 8560226106682844512324) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805780617) (lf 927820693310537744) (lf 10805780617) (lf 10805780617)) (node (lf 34638307680295) (lf 113257751363648) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002018649834406084) (lf 6936723447322287325198) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3522833)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408159) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10478164998020038557708) (lf 711652312061558808) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12282405017) (lf 950352988990685192) (lf 12282405017) (lf 12282405017)) (node (lf 2023623) (lf 1044923084413141012) (lf 2023623) (lf 2023623))) (node (node (lf 110511187370119) (lf 3408201) (lf 110511187370119) (lf 110511187370119)) (node (lf 8486322021408760414342) (lf 927840484519739420) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 34638576082975) (lf 1044951123033391140) (lf 34638576082975) (lf 34638576082975)) (node (lf 123709555343520) (lf 801737501433020464) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 113810124972175) (lf 107212047613968) (lf 113810124972175) (lf 113810124972175)) (node (lf 95119232770189) (lf 92363272077352) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035209) (lf 792721504474628104) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608430249) (lf 6567833617236861780010) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 46732801187861) (lf 109964249989192) (lf 46732801187861) (lf 46732801187861)) (node (lf 92484965266054652776169490) (lf 918833285130879028) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 44535523123217) (lf 6936714439023520940044) (lf 44535523123217) (lf 44535523123217)) (lf 2023607))) (node (node (node (lf 1089541) (lf 3162411) (lf 1089541) (lf 1089541)) (node (lf 855771900802187406) (lf 954846689523925016) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 94905178124558541550665770) (lf 950349690724188172) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564368585) (lf 9002776801278559600660) (lf 14564368585) (lf 14564368585))) (node (node (lf 1006739467) (lf 3375445) (lf 1006739467) (lf 1006739467)) (node (lf 128104447402149) (lf 116553870213148) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663171) (lf 1044928579018317866) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 1044938478381236284) (lf 1990887) (lf 1990887))) (node (node (lf 44533509398541) (lf 112161125400604) (lf 44533509398541) (lf 44533509398541)) (node (lf 61026184060971) (lf 94562295332908) (lf 61026184060971) (lf 61026184060971)) (node (lf 1679437) (lf 6936741458422261956616) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 6936777509209513541680) (lf 15772246187) (lf 15772246187))) (node (node (lf 954862087049461892) (lf 774698303697944592) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 33538661834773) (lf 100063611715638) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709085573321) (lf 6936768482219049484300) (lf 123709085573321) (lf 123709085573321)) (lf 794689))) (node (node (node (lf 11074117765) (lf 3162419) (lf 11074117765) (lf 11074117765)) (node (lf 1351843) (lf 927828389891653660) (lf 1351843) (lf 1351843)) (node (lf 846779546229620890) (lf 1044913185855528974) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1810643) (lf 9002866873271107174420) (lf 1810643) (lf 1810643))) (node (node (lf 42333143965709) (lf 3514795) (lf 42333143965709) (lf 42333143965709)) (node (lf 15637749897) (lf 123153356161052) (lf 15637749897) (lf 15637749897)) (node (lf 5302198343) (lf 950367286131720252) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 6936741473815424745508) (lf 6778560549) (lf 6778560549))) (node (node (lf 97316510998665) (lf 102265520603182) (lf 97316510998665) (lf 97316510998665)) (node (lf 91277957943850287122169870) (lf 1008900880973955116) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832771277) (lf 7674701293364533772296) (lf 14832771277) (lf 14832771277)) (node (lf 909393) (lf 9002866889763781591090) (lf 909393) (lf 909393))) (node (node (lf 1261056275853262868) (lf 837748699420803088) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 134702322573477) (lf 1008908579166224442) (lf 134702322573477) (lf 134702322573477)) (node (lf 1990867) (lf 8560172032700990390284) (lf 1990867) (lf 1990867)) (lf 3326217))) (node (node (node (lf 13355835527) (lf 3309885) (lf 13355835527) (lf 13355835527)) (node (lf 125906229502117) (lf 94562295316508) (lf 125906229502117) (lf 125906229502117)) (node (lf 11658617006051033448476) (lf 116009886548010) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1843421) (lf 792724804620124198) (lf 1843421) (lf 1843421))) (node (node (lf 918828891648401546) (lf 3228021) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1417261) (lf 7822257243650597011486) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 6936606350433440595976) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 8560136017098110894116) (lf 16040927463) (lf 16040927463))) (node (node (lf 1543675923) (lf 1008913531397734458) (lf 1543675923) (lf 1543675923)) (node (lf 4362477613) (lf 109955995140142) (lf 4362477613) (lf 4362477613)) (node (lf 131405666967695) (lf 6936642381429482881036) (lf 131405666967695) (lf 131405666967695)) (lf 66528306159701)) (node (node (lf 2080612379) (lf 7527172381168909221904) (lf 2080612379) (lf 2080612379)) (node (lf 11437512784544503480342) (lf 7600977402648716738632) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9003002017000365523092) (lf 7674638246268285353998) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3277077)))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 1335429) (lf 1335429)) (node (lf 10551960982613777399822) (lf 774702706844860440) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12215287976) (lf 950363984107126792) (lf 12215287976) (lf 12215287976)) (node (lf 1777753) (lf 6493992585651732906004) (lf 1777753) (lf 1777753))) (node (node (lf 110512261111941) (lf 3375437) (lf 110512261111941) (lf 110512261111941)) (node (lf 22542605918217) (lf 100059853537308) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819325111) (lf 950357389050527782) (lf 12819325111) (lf 12819325111)) (node (lf 876647) (lf 936845490254381104) (lf 876647) (lf 876647))) (node (node (lf 927828394321764490) (lf 107212048367632) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 103915728511141) (lf 7822230227550390878248) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560226109437932765320) (lf 1044923083607834632) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1049465172316979368) (lf 8560081977201117233194) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 83418980840616371454885892) (lf 1008922877850550356) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 102816619602099) (lf 98964100087860) (lf 102816619602099) (lf 102816619602099)) (node (lf 53331750395977) (lf 8781388846397831544844) (lf 53331750395977) (lf 53331750395977)) (lf 2007261))) (node (node (node (lf 4630585349) (lf 3309867) (lf 4630585349) (lf 4630585349)) (node (lf 123705863954585) (lf 900803496411463704) (lf 123705863954585) (lf 123705863954585)) (node (lf 105016045559979) (lf 950362884863918092) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564270233) (lf 7674638249566820237332) (lf 14564270233) (lf 14564270233))) (node (node (lf 10403029131) (lf 3490133) (lf 10403029131) (lf 10403029131)) (node (lf 11342766217) (lf 927851479636181020) (lf 11342766217) (lf 11342766217)) (node (lf 97926681115941660810297348) (lf 950362887279837232) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 1098982773421408318) (lf 1925315) (lf 1925315))) (node (node (lf 10035389090457605734408) (lf 13087211548) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 34637904994319) (lf 810742498980167724) (lf 34637904994319) (lf 34637904994319)) (node (lf 12249052440094493458500) (lf 6936768480020026228744) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1876173) (lf 7674692308155511570480) (lf 1876173) (lf 1876173))) (node (node (lf 3691241495) (lf 900799095143366672) (lf 3691241495) (lf 3691241495)) (node (lf 64324987412501) (lf 954863184614424630) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912724066449) (lf 8560081960708442816524) (lf 114912724066449) (lf 114912724066449)) (lf 3219847))) (node (node (node (lf 13221798021) (lf 3309875) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 92362064068636) (lf 1351717) (lf 1351717)) (node (lf 35738222026797) (lf 116009215361044) (lf 35738222026797) (lf 35738222026797)) (node (lf 1728667) (lf 9003056024455457079316) (lf 1728667) (lf 1728667))) (node (node (lf 80999653353768227677749252) (lf 3309923) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 32438747488267) (lf 8264916051025648255006) (lf 32438747488267) (lf 32438747488267)) (node (lf 15503794375) (lf 1098994320172548156) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 9002776810074652622884) (lf 15638241445) (lf 15638241445))) (node (node (lf 114910844559501) (lf 10939727918) (lf 114910844559501) (lf 114910844559501)) (node (lf 35737416622125) (lf 918828890037256236) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832738445) (lf 8781587002582412951560) (lf 14832738445) (lf 14832738445)) (node (lf 860209) (lf 8781505966376422457404) (lf 860209) (lf 860209))) (node (node (lf 88520954929301) (lf 810727102059282448) (lf 88520954929301) (lf 88520954929301)) (node (lf 12148056213) (lf 1008916274136809536) (lf 12148056213) (lf 12148056213)) (node (lf 64327135043605) (lf 747685508603494414) (lf 64327135043605) (lf 64327135043605)) (lf 3293453))) (node (node (node (lf 1122313) (lf 3408193) (lf 1122313) (lf 1122313)) (node (lf 8412526037914533249156) (lf 98959536537628) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12685107373) (lf 116011631378500) (lf 12685107373) (lf 12685107373)) (node (lf 794719) (lf 1044926383753330726) (lf 794719) (lf 794719))) (node (node (lf 43431850270731) (lf 3375481) (lf 43431850270731) (lf 43431850270731)) (node (lf 33538124898341) (lf 927828389891932190) (lf 33538124898341) (lf 33538124898341)) (node (lf 99135754527527676485861384) (lf 720654014831771656) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577847527) (lf 8560226089090658467876) (lf 16577847527) (lf 16577847527))) (node (node (lf 10403094675) (lf 109964249595968) (lf 10403094675) (lf 10403094675)) (node (lf 3288670225) (lf 123151745286190) (lf 3288670225) (lf 3288670225)) (node (lf 1071971074416656582) (lf 747685508469276684) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 13724904574675183108148)) (node (node (lf 10671579275) (lf 7600977371862391160848) (lf 10671579275) (lf 10671579275)) (node (lf 12282388631) (lf 1008916275747618888) (lf 12282388631) (lf 12282388631)) (node (lf 729111) (lf 7674692289463813898254) (lf 729111) (lf 729111)) (lf 3408153)))) (node (node (node (node (lf 1335431) (lf 3260709) (lf 1335431) (lf 1335431)) (node (lf 105014166282395) (lf 810731503863889944) (lf 105014166282395) (lf 105014166282395)) (node (lf 1531963) (lf 936823495659749384) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 7674584206371291693076) (lf 5973385241) (lf 5973385241))) (node (node (lf 110512261243017) (lf 3490125) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727112241161) (lf 102258876825628) (lf 57727112241161) (lf 57727112241161)) (node (lf 35738356260913) (lf 950373881725190182) (lf 35738356260913) (lf 35738356260913)) (node (lf 942147) (lf 846774597218435122) (lf 942147) (lf 942147))) (node (node (lf 9346855575561) (lf 107212584779800) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879686285) (lf 927833887450071080) (lf 11879686285) (lf 11879686285)) (node (lf 5302231115) (lf 7231862342004387381256) (lf 5302231115) (lf 5302231115)) (node (lf 1925227) (lf 7674692304856976687146) (lf 1925227) (lf 1925227))) (node (node (lf 117110136283283) (lf 123158389522528) (lf 117110136283283) (lf 117110136283283)) (node (lf 133603213631667) (lf 1008905280631341108) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750395921) (lf 6567806579146423091212) (lf 53331750395921) (lf 53331750395921)) (lf 16577847487))) (node (node (node (lf 2483200005) (lf 3506477) (lf 2483200005) (lf 2483200005)) (node (lf 123156108132504) (lf 954846691940007960) (lf 123156108132504) (lf 123156108132504)) (node (lf 103916399583387) (lf 950340894765252622) (lf 103916399583387) (lf 103916399583387)) (node (lf 1007709) (lf 7010564470111323176980) (lf 1007709) (lf 1007709))) (node (node (lf 11476787339) (lf 3473751) (lf 11476787339) (lf 11476787339)) (node (lf 97318121808009) (lf 927853678659469340) (lf 97318121808009) (lf 97318121808009)) (node (lf 125908377215173) (lf 950362887414054962) (lf 125908377215173) (lf 125908377215173)) (node (lf 1597603) (lf 1099005863165591656) (lf 1597603) (lf 1597603))) (node (node (lf 114908697059469) (lf 107212987891742) (lf 114908697059469) (lf 114908697059469)) (node (lf 25841409253391) (lf 819749698234925100) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249052440094493409292) (lf 6936777487219280986120) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1957999) (lf 7674728336952530599984) (lf 1957999) (lf 1957999))) (node (node (lf 12282175639) (lf 711647910256951312) (lf 12282175639) (lf 12282175639)) (node (lf 64324987297813) (lf 927843783054721082) (lf 64324987297813) (lf 64324987297813)) (node (lf 941365585509941392) (lf 7010609501709550452748) (lf 941365585509941392) (lf 941365585509941392)) (lf 3293443))) (node (node (node (lf 2617319431) (lf 3408183) (lf 2617319431) (lf 2617319431)) (node (lf 88255274378863047984037892) (lf 900812289282998300) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 33539064438813) (lf 950357387842568212) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510321749) (lf 801730904363253796) (lf 6510321749) (lf 6510321749))) (node (node (lf 81000834017453136398098436) (lf 3342697) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 90068884478223274941366282) (lf 86865713938462) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486430125394151096454) (lf 1044949469739245648) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 8560081973902582349860) (lf 16443547845) (lf 16443547845))) (node (node (lf 114910844690577) (lf 107214464286772) (lf 114910844690577) (lf 114910844690577)) (node (lf 26941189333009) (lf 98960341893166) (lf 26941189333009) (lf 26941189333009)) (node (lf 61028197523471) (lf 6272532573176966791180) (lf 61028197523471) (lf 61028197523471)) (node (lf 1990771) (lf 8781587031169715273788) (lf 1990771) (lf 1990771))) (node (node (lf 88520954912905) (lf 837748699823554576) (lf 88520954912905) (lf 88520954912905)) (node (lf 134702859460757) (lf 1008918473160097856) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974708232082422267924) (lf 846764700405825550) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3375377))) (node (node (node (lf 40133852274697) (lf 3547567) (lf 40133852274697) (lf 40133852274697)) (node (lf 88858040197222780681601030) (lf 109955994992668) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356244535) (lf 950350791846445092) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510288977) (lf 801734202898137130) (lf 6510288977) (lf 6510288977))) (node (node (lf 43433863667727) (lf 3473785) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941055082509) (lf 900806794946347038) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147913) (lf 720657313366704136) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 6936768496512700645414) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013756563) (lf 116559171977280) (lf 12013756563) (lf 12013756563)) (node (lf 97318323159184) (lf 113257751363630) (lf 97318323159184) (lf 97318323159184)) (node (lf 1071970524325265550) (lf 846764700271607820) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16443547829)) (node (node (lf 837756402512576650) (lf 1008885489422041104) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 16577454263) (lf 954876378753957966) (lf 16577454263) (lf 16577454263)) (node (lf 103367511432038938879508502) (lf 8781695092272004923406) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3522841))))) (node (node (node (node (node (lf 155655) (lf 3490077) (lf 155655) (lf 155655)) (node (lf 10478164998020038606868) (lf 83570937004056) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 105015642742935) (lf 116009215262728) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728711) (lf 801728704534691860) (lf 1728711) (lf 1728711))) (node (node (lf 79791760605869319544422404) (lf 3293509) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 819747502366670982) (lf 819754091852234780) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 35738356146207) (lf 950363985986175012) (lf 35738356146207) (lf 35738356146207)) (node (lf 1013430876934635680) (lf 1044928582776586282) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 113809185431691) (lf 3383707) (lf 113809185431691) (lf 113809185431691)) (node (lf 97318390292645) (lf 774711499179786280) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595131529) (lf 738678308946083848) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047028777) (lf 7674692302657953431590) (lf 7047028777) (lf 7047028777))) (node (node (lf 29139004497941) (lf 123158389325888) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318323159184) (lf 837768491032854580) (lf 97318323159184) (lf 97318323159184)) (node (lf 44535523155985) (lf 6272631652368769122316) (lf 44535523155985) (lf 44535523155985)) (lf 2023667))) (node (node (node (lf 1335443) (lf 3227943) (lf 1335443) (lf 1335443)) (node (lf 105014031999119) (lf 900803493190172696) (lf 105014031999119) (lf 105014031999119)) (node (lf 67624059232299) (lf 950337596096102412) (lf 67624059232299) (lf 67624059232299)) (node (lf 5973286937) (lf 6494019607249497178132) (lf 5973286937) (lf 5973286937))) (node (node (lf 7379454317793767399558) (lf 3457359) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318121824421) (lf 109955995140124) (lf 97318121824421) (lf 97318121824421)) (node (lf 565315) (lf 950363986388828202) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 855787294031331388) (lf 1876163) (lf 1876163))) (node (node (lf 44533509398543) (lf 10939269148) (lf 44533509398543) (lf 44533509398543)) (node (lf 26941189349415) (lf 1008898683561574440) (lf 26941189349415) (lf 26941189349415)) (node (lf 13893197963) (lf 7674593206973476683784) (lf 13893197963) (lf 13893197963)) (node (lf 1925291) (lf 8560172049193664806954) (lf 1925291) (lf 1925291))) (node (node (lf 810731505810817156) (lf 684626316250775568) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8929061901273685835922) (lf 927841584031465526) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858317001) (lf 8781415867995595816972) (lf 114912858317001) (lf 114912858317001)) (lf 991329))) (node (node (node (lf 11074084997) (lf 3178801) (lf 11074084997) (lf 11074084997)) (node (lf 319523) (lf 86865713807388) (lf 319523) (lf 319523)) (node (lf 855787295844221098) (lf 950357387439915022) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 614427) (lf 9002857866071852417044) (lf 614427) (lf 614427))) (node (node (lf 1155085) (lf 3408225) (lf 1155085) (lf 1155085)) (node (lf 11879653513) (lf 1008919572671741980) (lf 11879653513) (lf 11879653513)) (node (lf 8412670170696942895236) (lf 1071972721737187378) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 9002758795676143108132) (lf 7047258149) (lf 7047258149))) (node (node (lf 114909770817679) (lf 1008913530458210348) (lf 114909770817679) (lf 114909770817679)) (node (lf 34637770711055) (lf 918828887084367916) (lf 34637770711055) (lf 34637770711055)) (node (lf 13758980237) (lf 8560136001704948105224) (lf 13758980237) (lf 13758980237)) (node (lf 909417) (lf 9003056039848619868208) (lf 909417) (lf 909417))) (node (node (lf 1253401) (lf 8264916043329066860560) (lf 1253401) (lf 1253401)) (node (lf 12148170901) (lf 918836586618650682) (lf 12148170901) (lf 12148170901)) (node (lf 679955) (lf 9002857861673805905932) (lf 679955) (lf 679955)) (lf 3178761))) (node (node (node (lf 11208302727) (lf 3178813) (lf 11208302727) (lf 11208302727)) (node (lf 99517145063557) (lf 810742494416699420) (lf 99517145063557) (lf 99517145063557)) (node (lf 95507501207548606221221916) (lf 1098994317488193556) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6241755165) (lf 1044925284241702948) (lf 6241755165) (lf 6241755165))) (node (node (lf 774698310208405636) (lf 3457393) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1053936882281627786) (lf 819741997895434270) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 57729796874309) (lf 720652915320127496) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 9002812838871671652388) (lf 7047274535) (lf 7047274535))) (node (node (lf 7674638256168252850312) (lf 107214598504502) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 26941055115281) (lf 100063611633710) (lf 26941055115281) (lf 26941055115281)) (node (lf 131405666967755) (lf 6051198665889813790732) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880243) (lf 9003056050843736145988) (lf 16577880243) (lf 16577880243))) (node (node (lf 14563942553) (lf 954842291477413904) (lf 14563942553) (lf 14563942553)) (node (lf 11437260579116744491030) (lf 1008922871206674496) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8117540287063797563540) (lf 6494019603950962294798) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3522835)))) (node (node (node (node (lf 1106053) (lf 3440927) (lf 1106053) (lf 1106053)) (node (lf 1302559) (lf 756688304577249304) (lf 1302559) (lf 1302559)) (node (lf 12282306713) (lf 950356287525617672) (lf 12282306713) (lf 12282306713)) (node (lf 1630359) (lf 1098966279941685268) (lf 1630359) (lf 1630359))) (node (node (lf 110512261111943) (lf 3424585) (lf 110512261111943) (lf 110512261111943)) (node (lf 1035927981061849222) (lf 1008905279020367900) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 34638307647519) (lf 1071972720797663268) (lf 34638307647519) (lf 34638307647519)) (node (lf 843877) (lf 846773497706807344) (lf 843877) (lf 843877))) (node (node (lf 711647915559436422) (lf 89619861864464) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11611234469) (lf 1008898681950552104) (lf 11611234469) (lf 11611234469)) (node (lf 128107668906121) (lf 801728703729385480) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108474212521) (lf 6936768498711723900970) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 83417800140907063963435012) (lf 112161125761100) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 92487031319406406334308386) (lf 927840484519837748) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 6510223439) (lf 7231862344203410636812) (lf 6510223439) (lf 6510223439)) (lf 16577781943))) (node (node (node (lf 872488965) (lf 3195179) (lf 872488965) (lf 872488965)) (node (lf 855771900802154638) (lf 1008889885857677336) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 94905178124558541550665754) (lf 950352989259120652) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368537) (lf 6567833605142233874452) (lf 14564368537) (lf 14564368537))) (node (node (lf 2885787659) (lf 3391829) (lf 2885787659) (lf 2885787659)) (node (lf 11879653543) (lf 123151745286172) (lf 11879653543) (lf 11879653543)) (node (lf 1613893) (lf 1044951123436044330) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 1071960076145508412) (lf 1892547) (lf 1892547))) (node (node (lf 44533509398537) (lf 123156241842204) (lf 44533509398537) (lf 44533509398537)) (node (lf 34637904994343) (lf 1008900880973807660) (lf 34637904994343) (lf 34637904994343)) (node (lf 42336231399437) (lf 7231889363602151653384) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925325) (lf 9002812845468741419056) (lf 1925325) (lf 1925325))) (node (node (lf 954862087250813060) (lf 79167924437008) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 64325524299827) (lf 900819989085880374) (lf 64325524299827) (lf 64325524299827)) (node (lf 114912858284177) (lf 7010555458514021908492) (lf 114912858284177) (lf 114912858284177)) (lf 3162371))) (node (node (node (lf 13221601413) (lf 3195187) (lf 13221601413) (lf 13221601413)) (node (lf 1368227) (lf 954849988058529820) (lf 1368227) (lf 1368227)) (node (lf 855786745484361882) (lf 1044951121556996110) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810635) (lf 8560172037099036901396) (lf 1810635) (lf 1810635))) (node (node (lf 42334217707533) (lf 3539297) (lf 42334217707533) (lf 42334217707533)) (node (lf 8560081976655523119240) (lf 756691603112132638) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 6912811079) (lf 950373883201585212) (lf 6912811079) (lf 6912811079)) (node (lf 1908965) (lf 7674611236765148987428) (lf 1908965) (lf 1908965))) (node (node (lf 114908697043081) (lf 10939269166) (lf 114908697043081) (lf 114908697043081)) (node (lf 91277957943850287122137102) (lf 94566053576748) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432077) (lf 7674728314962298044424) (lf 14027432077) (lf 14027432077)) (node (lf 909361) (lf 8560226096787239862322) (lf 909361) (lf 909361))) (node (node (lf 10330573011789929414664) (lf 79169132544016) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12685058213) (lf 918844280247222336) (lf 12685058213) (lf 12685058213)) (node (lf 1728659) (lf 9002893890470824935436) (lf 1728659) (lf 1728659)) (lf 3178765))) (node (node (node (lf 11208417415) (lf 3162431) (lf 11208417415) (lf 11208417415)) (node (lf 6641602578041397330052) (lf 954857684640038940) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11658630518499183001628) (lf 116010289201200) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 14832804045) (lf 801732003874881574) (lf 14832804045) (lf 14832804045))) (node (node (lf 918828891447050372) (lf 3277173) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941055131685) (lf 837756400163045406) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485877828) (lf 7231754255613330292744) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577798375) (lf 8781496945983028166692) (lf 16577798375) (lf 16577798375))) (node (node (lf 1812111379) (lf 102265521111098) (lf 1812111379) (lf 1812111379)) (node (lf 3288702993) (lf 112155286831150) (lf 3288702993) (lf 3288702993)) (node (lf 131405532717255) (lf 8559955859918876213260) (lf 131405532717255) (lf 131405532717255)) (lf 66528306045013)) (node (node (lf 3959660571) (lf 7600959357463881646096) (lf 3959660571) (lf 3959660571)) (node (lf 93696104730988573316399126) (lf 7822338331533634011208) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778329) (lf 8560081961807954444302) (lf 778329) (lf 778329)) (lf 3293461)))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 1597573) (lf 1597573)) (node (lf 10551960982613777367054) (lf 83567179055128) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12215287960) (lf 950367282642059272) (lf 12215287960) (lf 12215287960)) (node (lf 6510288981) (lf 6567779561946705330196) (lf 6510288981) (lf 6510288981))) (node (node (lf 92919001391241) (lf 3391821) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727112241189) (lf 954863182198259740) (lf 57727112241189) (lf 57727112241189)) (node (lf 12819325087) (lf 950362886608748582) (lf 12819325087) (lf 12819325087)) (node (lf 942183) (lf 1044931881311469616) (lf 942183) (lf 942183))) (node (node (lf 927828394321764486) (lf 107212584484888) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 97318390243469) (lf 837761893963087912) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560262138234951729288) (lf 6125057697579801018376) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1049465172316979368) (lf 9002803834970951778346) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 83418980840616371656237060) (lf 116559172272212) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 133602945179827) (lf 918833288083767348) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436448841) (lf 9002749775282748817420) (lf 5436448841) (lf 5436448841)) (lf 2007229))) (node (node (node (lf 1409392645) (lf 3375405) (lf 1409392645) (lf 1409392645)) (node (lf 123705863954577) (lf 918817894920978456) (lf 123705863954577) (lf 123705863954577)) (node (lf 105016045559963) (lf 950367282910494732) (lf 105016045559963) (lf 105016045559963)) (node (lf 1008925627771322520) (lf 8560081965106489327636) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 11476770955) (lf 3539285) (lf 11476770955) (lf 11476770955)) (node (lf 15637749927) (lf 954873077803057180) (lf 15637749927) (lf 15637749927)) (node (lf 97926681115943859833552900) (lf 950367285326413872) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 1044942876427747396) (lf 1925283) (lf 1925283))) (node (node (lf 79724190736521) (lf 89620801388574) (lf 79724190736521) (lf 79724190736521)) (node (lf 61027123601455) (lf 6863008545114027376684) (lf 61027123601455) (lf 61027123601455)) (node (lf 100344237589254090412032012) (lf 7231916385199915925512) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1876141) (lf 8560136023695180660784) (lf 1876141) (lf 1876141))) (node (node (lf 10268893331) (lf 918813493921284112) (lf 10268893331) (lf 10268893331)) (node (lf 33538661720085) (lf 1008906380142968886) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709085556881) (lf 8781442889593360089100) (lf 123709085556881) (lf 123709085556881)) (lf 3227907))) (node (node (node (lf 7231862348606289805445) (lf 3391797) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29140078370853) (lf 810740295393411100) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738222026781) (lf 950349691261059092) (lf 35738222026781) (lf 35738222026781)) (node (lf 1663131) (lf 747687708834709540) (lf 1663131) (lf 1663131))) (node (node (lf 81000833945388945089052676) (lf 3342691) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58827831894059) (lf 774706005379743774) (lf 58827831894059) (lf 58827831894059)) (node (lf 13490512007) (lf 1044951124778221630) (lf 13490512007) (lf 13490512007)) (node (lf 2007269) (lf 6567833613938326896676) (lf 2007269) (lf 2007269))) (node (node (lf 97317584773257) (lf 13087211566) (lf 97317584773257) (lf 97317584773257)) (node (lf 26941189365777) (lf 927836089292013612) (lf 26941189365777) (lf 26941189365777)) (node (lf 8117504253868195217548) (lf 9002947931467330224136) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7047094321) (lf 7674728343549600366652) (lf 7047094321) (lf 7047094321))) (node (node (lf 10268893333) (lf 810727105817378832) (lf 10268893333) (lf 10268893333)) (node (lf 16443154597) (lf 109959216431168) (lf 16443154597) (lf 16443154597)) (node (lf 102762974726248130400632900) (lf 765699907113009166) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3326221))) (node (node (node (lf 40134925950983) (lf 3440961) (lf 40134925950983) (lf 40134925950983)) (node (lf 8412526040113556504708) (lf 100059182383132) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12685058221) (lf 127557510103144) (lf 12685058221) (lf 12685058221)) (node (lf 778319) (lf 1071947981517602854) (lf 778319) (lf 778319))) (node (node (lf 25840603766799) (lf 3408249) (lf 25840603766799) (lf 25840603766799)) (node (lf 24741897609229) (lf 954849988058808350) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614661) (lf 6493893499862860808200) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 9002947946860493013028) (lf 16040911047) (lf 16040911047))) (node (node (lf 12013707411) (lf 112161125400640) (lf 12013707411) (lf 12013707411)) (node (lf 4362477585) (lf 8053588014) (lf 4362477585) (lf 4362477585)) (node (lf 936862535504150670) (lf 765699906978791436) (lf 936862535504150670) (lf 936862535504150670)) (lf 16443662549)) (node (node (lf 12550660251) (lf 918813496874467344) (lf 12550660251) (lf 12550660251)) (node (lf 16577388723) (lf 927853681478058060) (lf 16577388723) (lf 16577388723)) (node (lf 974919) (lf 8560136005003482988558) (lf 974919) (lf 974919)) (lf 3424537)))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 1597575) (lf 1597575)) (node (lf 88521357582479) (lf 819738699360550936) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638710399027) (lf 1044909887320645640) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288969) (lf 9002749779680795328532) (lf 6510288969) (lf 6510288969))) (node (node (lf 6198790635083801870468) (lf 3539277) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786647049) (lf 927843783054671900) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362592317) (lf 1044951123167608870) (lf 4362592317) (lf 4362592317)) (node (lf 106994141370981130044981282) (lf 855781796473192498) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 26939175854093) (lf 1008913529116033048) (lf 26939175854093) (lf 26939175854093)) (node (lf 12684992677) (lf 954855485616947240) (lf 12684992677) (lf 12684992677)) (node (lf 7181279307) (lf 7674584199774221926408) (lf 7181279307) (lf 7181279307)) (node (lf 7449960491) (lf 8560136020396645777450) (lf 7449960491) (lf 7449960491))) (node (node (lf 99516071190661) (lf 684626310076760080) (lf 99516071190661) (lf 99516071190661)) (node (lf 6863008549520194945170) (lf 837769590544482358) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5436448785) (lf 6936741460621285212172) (lf 5436448785) (lf 5436448785)) (lf 2015470))) (node (node (node (lf 4630683653) (lf 3522861) (lf 4630683653) (lf 4630683653)) (node (lf 123156108132496) (lf 1008889887468552216) (lf 123156108132496) (lf 123156108132496)) (node (lf 105015911276715) (lf 116009215311886) (lf 105015911276715) (lf 105015911276715)) (node (lf 761883) (lf 7674647256766074994708) (lf 761883) (lf 761883))) (node (node (lf 13624270987) (lf 3391835) (lf 13624270987) (lf 13624270987)) (node (lf 128104984289445) (lf 954875276826345500) (lf 128104984289445) (lf 128104984289445)) (node (lf 117111478853765) (lf 950363986925699122) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 6494001601647080685604) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 88520417992841) (lf 92363473403944) (lf 88520417992841) (lf 88520417992841)) (node (lf 61026049810471) (lf 837764092986343468) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724082885) (lf 7674647250169005228040) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449731119) (lf 8560172052492199690288) (lf 7449731119) (lf 7449731119))) (node (node (lf 10671546515) (lf 711647914015047696) (lf 10671546515) (lf 10671546515)) (node (lf 11363716799950764785700) (lf 954865381221597242) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1008921229322190992) (lf 7231970430594467725324) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3318163))) (node (node (node (lf 2617368583) (lf 3424567) (lf 2617368583) (lf 2617368583)) (node (lf 88255274414891845003001860) (lf 954855485616750620) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738221977645) (lf 950362885400789012) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510321741) (lf 846766900637040676) (lf 6510321741) (lf 6510321741))) (node (node (lf 112709673787531) (lf 3285391) (lf 112709673787531) (lf 112709673787531)) (node (lf 90068884532266470469812234) (lf 86869472034846) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1646665) (lf 1044951125986181200) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 9002803831672416895012) (lf 16443547813) (lf 16443547813))) (node (node (lf 6493974569610265067656) (lf 878304194132918326) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3288719401) (lf 954862082686615598) (lf 3288719401) (lf 3288719401)) (node (lf 100949364644900102929465414) (lf 6493893502061884063756) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8255348851) (lf 9002947960054632546364) (lf 8255348851) (lf 8255348851))) (node (node (lf 10805780629) (lf 837748703581650960) (lf 10805780629) (lf 10805780629)) (node (lf 134702322458773) (lf 112158239719488) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771093) (lf 1044923084010487822) (lf 134704738771093) (lf 134704738771093)) (lf 3408145))) (node (node (node (lf 40134926016521) (lf 3178821) (lf 40134926016521) (lf 40134926016521)) (node (lf 88859811120685952419553314) (lf 112155286683676) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 35738356244527) (lf 950352990869733412) (lf 35738356244527) (lf 35738356244527)) (node (lf 12986944728738600517712) (lf 846770199171924010) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 81604190059559036492267526) (lf 3539321) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33538393350157) (lf 918821193455861790) (lf 33538393350157) (lf 33538393350157)) (node (lf 119311039013061) (lf 6051198663690790535176) (lf 119311039013061) (lf 119311039013061)) (node (lf 9076870068535266164902) (lf 7010555472807673069606) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7748434236364146507923) (lf 116561319460928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879678120) (lf 116556286296110) (lf 11879678120) (lf 11879678120)) (node (lf 1712209) (lf 882793497290637324) (lf 1712209) (lf 1712209)) (lf 16443416757)) (node (node (lf 33537051025421) (lf 756688302966538264) (lf 33537051025421) (lf 33537051025421)) (node (lf 12282290327) (lf 1008919574282502222) (lf 12282290327) (lf 12282290327)) (node (lf 1777875) (lf 738678309751390228) (lf 1777875) (lf 1777875)) (lf 3375389))))))
set_option maxRecDepth 524288 in
private def p31908 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x354c37990271a7e40ac68e8291205b1b3c389502b82da347c36586cd1aae353c3b284a91ef1409e8128d530de6205c0b68d1f00720914813826104b21b04814c2910e25409e8128d530de605b468f83b31aae0adc3688712a04b205c0b68d1f007209143638d1d04c20a8469c831b2039408e038828ca043014c7d3501d8752093c0b68d1f1a8a27bc1d583b91a7e355c1f987651b1d404616e800b0d3d40260fd81f900553fe61248421093a3fc27e4cfc91aa505b67fc816c8f5f1ebc0064ff780d60b9c355828e91db047c1bc47b38f660032475c7651aad230624e8468910723cc4344227844e043a426c79901711ff62e885d51a9e1d7e25485438aa61322299c4a70d92175425b43db849a01441ed82768a5f18b42f4446b8aa2150c32c416d91d634e4126816d05da1b6c1398271009a33c417f83cf1a8905b68088d452012355c7fb8013005a013467880551a9e01440b68d0482df2404426416d8baa1b24100846b11d634e41268c1d183205b4237846d093a10746a6816f1ff605c469f83c507e20e7a0b7c24d0eba1d8469f83c507e20e8a0b6c5d50d92129c43487b90fd6220c4768195032e12d425b877502da05bc31385330a5e1d7c32588c103a21f163e287fc9ff71dd40ca88f18f7e23c27fbd01d1a0a40446a290091aae11ac12686db04e609d418783c51a623fec69f824908461d840b883931fee407e42888f31061404e809884ca03b09341ea86db04e9104e0ef8412a03712a426450198dda1c4a80bc4a7096e1dd4442901591be23ba809c90110cd40461e786db049a0c7c138500f80d60a2a804d009061e402e36f824d2015402636f824d2012402e1eb8270a01334c436f824d063e3514804841d084634fc1e68fd5002609d2804c3d720113fee69888eb1a723ed41958ffb00d633ea804c32119e20c7c6a28d3104921b7c23588eb1a72093413a800f00a234147fd84a31fe13fee69888eb1a7209347da832d05161be46aa47b1849a1ec2235d0091ff611ac20e83a9049a402c36f8277002601447ea8d051a7e0eb43cb8d44a01740246ab900b1a8a0eec68283a9201b014446b500b875240247fd846b083a11e2804cffb08d609341878d31201634fc804841d075210846a683f107420e7c3b281771aae0eec682500b861e34c47fd846b0846402618f8d44a00f24044114ffb848e349c15482491a620ea412686db061e09c2235c3a9049a3fe423582ed0f631b6c138446b87523fe44758d39049a1b6c1388275063e0c84187801300a235146788d311a0a0eec1d682011aae34fc3b283a31ff63fdc41687b110ce11aa801c24d00aa1b8413a48278f72209a46bc24d20051f0634f87c111ad40163cb8d56a0071b6c13b5001895601b42b986f709b93f2e7e58d309fff1d546a94ffd8e4a19627fbc8eb1fee34e27fdcd311a723ed419484031a991fbe21c87ee9ff30b0c6a988eb0eaa34e2235c4a308d53fde7fb832119e13fde05782f305b123ae18c88ea9feb20947f9c903105d3f1e0b8838c90a70cec7e38d308f771eec4294fc786920d1c7e34ff1840202bc17c846705b23fac4334fef8952015437084c49fdb12a402a86e1098d1fbe39382e88f7f1efc3f74feb920220b27f4c7270e753f9e412884f9206213a7f2c24b000e01641c883e305193f8e0a88d129fc300641734fdf8c6a14627eec22304753f6e46187d49fb31f447ebc8f311053f563b283a491d70aec1268fd31a9e23ac008802d009a01446788d050db609c41d483c507ae0f3c69f8d571a8a092c0b887610baa08040ca87e90f6221341c9841d08460b8c69848eb85763f4c6a7824d04de09cc1d483d5078a0f5c1e786a30d82341469f8d571a8a05c42ea824b0ec21dd447587b1109a0e4c20e842305ca34c27e9c24d00aa1b841394fd191e6206a7e7c1451a253f3639680c305d13f2e21c8d449f931d2c6aa48d38f72234c34f4fc799f635547e2c0bd0e560b9a7e1c6690c561a1a7e0c7dd17db241c40541178bfa203c47d88ba822b045400c811693eb0f241f8841693df347c6a283b71a0927b64f785a30b2e27b24f7c9f513da16144f749f58b3e164c5f649ed93ea162c4f64fbf80ba1b9c1404fbd96121c1c5a94fbb818619627dcc0bd0e4e0baa595c2f108462caa47ec8fd1f6f23a44484fb59a4e34e41938d309f6718c42dc86868e371c6c35087189f63172431586129a430a6c1498d209f5f16a47d6c5210aed3eae28284f90c253ea639587448a3707d401545158a36180428a4fa78952178c36e84c89f4b1b0c3c8870a9f471ca432c4fa1920a22ba7cfc6650bb208147cec8b11f3723ec4014f998cc2081433f8f979002241446348a98a4e15f23e1c7c311513e4631885ad1f22193c3424f9589a614842d385769f27134c2bd4f9189a616b42bb4f8f8b663e3633586849f171cac1754f8983a23e1e40589070fe53e160f7845b085d3e0e21e80c105d13e060df81f304613dfe368871096831cbc39a86be94e32d04551845514e12d0622b846316813df61bb859f019a04c27bdc67903da3dba7bcc7310e6e1afa7bbc1f704553dd623e8f7387160faa7b8c60d0c06027428b4f6f890a3db231cc1e9012e10522f7c5c50bde18e42ed4f6d836a084a05cc0b5017219626c7c17707453476122825c99df347401c803319dd34766c7802f1a39) (ReplayFast.packedGroup 6 0xf4130881d11be1fb440d88f30fa2206448188d9102e2404468800104a60a4416482af0816354c69383a70dce004c014816b032a17442ea8d4f0ba61a8c38e84c9098e14b426f80db0e16002c3b6869e8ba717546a785d10dce08040b68d1f048a1b2c01e8261103623cc3e888191206236434780db0a5a130c26f8fa48a0b0f246ab83a9078e341400085050bc60b242e9468f815602bc3dc45e387520f1c68283c91aae141424885d38f22354a2a2c4d7005514163ae816d1a3e0914365803d04c2207446f88ef0ee5124635686a50e250cd66a7825b894e175425a40019a7205b468f80010526349c14883f304a60a846a986f30511040e36786be8007091417780b105b220c4479881b04c1000669c800100060fcc12981030bc610741f9825302da347c0078019003601ac1d18cfb07863514248881710322404481882d1092096c698832b016220ba12dc16d1a3e0bec21f8d4d066a12741bc811b023e4092081c3f304a61ab42e98288800700041f98d3904a605b468f8245000614142f0903505d634c434786ad0eba1d9414782891aae006c02c806b056e1b2c1cf8cfb1aa60ea41e180b104b6351440b8901105a1f64468882f0a8a10846aa8d4d09361d14107855902051a3e12983f3074e006c2f1c287051e0adc37c8fc88bc3094c35586b3051e006c1d345d3856e3ffa2a2c71f0dca4042282c3f300c3094c030406d840221ba001c2530006018600c8021051e1ab41d3400384a6000c147801b00d60e9c67d86b306561ee2001c6ab0df20bac6aa832d1a61000669c82531a4e00041988fb506660cbc67d8d551a9a02f4395843f05d500066938d3904a605b468f8245183601844808817092235141e185050a86097401680010006010401e80391a9e341467884a902ee069c0d681e303ae077c2f085d30d4a1d9c05c86130056135c03684c50a8a196421d81fd073e0fc411745d382ee094c0b68d1f048a363c1d283e3083a10e413e8d31104a3fcc16c454382da347c36590048a0b094c0b68d1f05da0bf417787ef19e112460b68d1f08a20bec2488d5704a61d943da83c902da347c1228c1b0dae141412c825d13de1b343638d8f1a9e354c1fb84a900a6178c7d584c68a0b1b5c0b68d1f005a010401e80391a9e341467884a90bc6150a248c2450d960ee412d40619a4e34e41c4825302da347c1228823105a124434783a9078e0f0c1e48d051a8a355c17d850516be34c48188427084210940b68d1f048a00f412c881d11be23bc3658c1d183240cc16e86950d321c8413f82810ee61dd403087850ba60fac325885d120a22fa819c16d1a3e1b2c1228005015e0a0467886970dce1dd46a985d50d9e353c02787fc96bf1c9c0b68d1f048a34e46a282fb007a096440d88f30fa22304678820110de33ec05e82ea918302dc18982e890df02b408f80d48a0b05b468f82451a720bec682803d04b2206c47988691a4e107481888c11a611246437882d1046094c0b68d1f048a0f8c28283f104fa1a543748d4d000a017c6aa8cfb16be0b74698872b017a0bac20e84391a8a12742484b5f84a605b468f82ed05fa0bec1778cf11a8a1fbe69880b70fdd1a3e6938d3904a605b468f868f073e0e8c3b28d57206605b468f86cb083a09148188d31087e10e46a68d45093a0ee45af825aa06320b441182db05b21a5400282809183107421f88c11a991a3e4168d3904a605b468f82450042004c014816b02fa05dc682803d0d1e40c41d086a50d661d743b28d570d960ef412f881d11be1fb481a903705d240f41888d44a07b05b468f83bd007a306c1898cf1040206542e885d52077353c81cc46b099140de0b68d1f007a09141de86cb04be207446f88ef105a34c416e80af19e21ff43ba503582da347c17682ef05d234c2818c16d1a3e40c4819c2fb05de3f2a818c41d02da347c682803d048a0b6c698843f087235346a289ef093a096440c881b120623cc424886906f2119c08d8201204b33c418980e68d1f05b468f81771a0a00f441688231a4e34e412286910d2a0a04002805f19f61a3c20e882f1a6210fc21c8d4d1a8a27bc17d849d04be2d7e40d88f3161721a4234482f848a0bbc16c468f82da347c0bb8d0502f6008412983a10d4a1ab43b387651aae0ef434782cf16151ee61758d308d1f05b468f83bd0e3a306c1758d310e3e35543a285730c261c447d5862d1a9e17545af450582da347c12283e307e6349c149827e89f302bc0b68d1f00723534122881709f20b7416c8691083a10842148d1d04c2351469f829107520c6c1298d3905420a4c6a98d270de60fcc146801b073d13e640b816d1a3e00e46a68245183620c43dc8851204a349c347826104b21a4c36086cb0d8e1b3414882931aae354c6a78d3906361c6c3898d4509f2141435686b10dde108430987b51a7e0f941c747b587920fd40bd83a28d1f4094693882f0f6a209440b816d1a3e00e43478d4ca05f1b4c20a841b07ea0fdc0f190279f56184c37887168d1f0ea40b68d1f048a409c6ab902f1a3a1a3c13f83e307ca34fc12987651b1e0e8423a89eea05f1b5c1d4816d1a3e306c1488293052e34e46a9831b1a8a27bc389871b07561ab435886f10dde34fc6c7878107ea40ae3168612a04f05b468f86cb077234746a28293063634e2812c81702da347c01c824f204a)) (q (ReplayFast.packedGroup 6 0x10ec22281f7088235146988d4d0d1e0bd400586e504c2205c480882d05b202bc0588cf119f60c7409d80e7001e043a372c16d1a3e00b402080391a9e33c42a9831d01dd104e12983c90eca0e8a005c3410676002c67d806b1a4d03160b580090002094c0b68d1f18360314296846b0732353c67886cd0082155438e86e5082635141e1843307461d9c3d0441380121c740b68d1f00821b34253816b048a1a3c20982610ba2207c25b876d9186221a38ec16d1a3e0bdc1808fca8dcb1074129816d1a3e091406d87d10f9e23cc480881b105a0974130829107521a3c1d18d450d5a10e42198d311a9a0b6419d82891a4d155605580af1a620c2c248c72705cd104e1008d051a260f1c0ef81aa818b05ac004841d000205b468f8245018a0bb418d830b063a35142258d3119e200e4057849105b20b7c38f8d550aaa354c075881b11e61f444348413055e0dec693833d19f61a3c23682011a0a344c11181df04751a3e129816d1a3e0ea41dc88eb0745104e0b68d1f00720004209868e8aab000416485298d9e4062248c16d1a3e00e4122883111e6206c0758d5309220ea41e4852889230004164816b04a612441d144138402341468983c708250316004825302da347c60d80c5087210fc3938d451a9a0b9c05b80c319e2196418080391a8a002420e816d1a3e1b943ca881b1aae23cc1dc849f16150b6e8038816818b05ac129816d1a3e34c406282f50aaa3512062c0c5005a34c4004841d000205b468f82450e3a0b6c69386e5102e24041bf8383052240c419e8fcf19f51b9600080eb1aa60b24360c6cf0e761aac38945299aae1b2c13042db855e0dfa062c16b04a6155406240eb82da347c36382450dc903160b68d1f01d6351469882f500021b04678802502d6094c60d8d1307060514062864f0a521cec35286d70db20e8c6ab83c71a0a17b416d820114dd1b0600083359fc603c2075cd3100020cd46788fe301d50cd60b68d1f00721c746a282f502d600041298c1b0d821cec35986b50e4a0e8c32c83c7079219c46828d5705b60cd453746c182d6002420e800104a605b468f82450d4a1b041d183a9078e0984682881b066a23cc434846c8dcb098412e901d0dc91c760b582530aab0f0c1d185058d4a1acc39d416b801205b468f8c1b0042004c0be816b05da15546a284391a620bdc282455585da05b468f8c1b0602141667880ef0733151c2aa865882d705b468f81771a0a00f4004839902fa05ac014801300421074000824518361c746a289ef066a14146ab86d708da21a4479881b0fd609840ca86cd0ba240ea282c16d1a3e00f412286cb0a090cd61008d13066a33c238ec16d1a3e05dc68280090732006c0008253087210cc6988d4d0016174e2e983bd20091b9614b8d268ba70c6c59442db983617442ea8d4f0db240e2005c33b1a4e0abc143400980020024005871d1a89002e0b68d1f0012094c37283a10eca355c1cf81771a0a0ef416d82450d9600f4130881d11be1fb40b585d3082e08040e38cf10016064a372c00900021b9438ec31b08f11b961f98d2707e235341fb83f507c60b6c004800104a605b468f8c1b1a8a1db46ab87651faa00840bb8d0513de00f4372871d0e32354a38ec16d1a3e091436386e7052e098438e8901102d1c66164841b0f0219c438c476d87e2353416d8009000235140b68d1f0772127c5c38b3308420c2c69847218096069a38ec16d1a3e0914411882d04fe00141a48d311f16355238cc62f204e179a372c16d1a3e091435186c10da209846a988170dce0a5c48088230e3a09fc19d8d308ba70b6c004825302da347c12283a1073e1d940b581771aae3414365803d077a1416130881d11be1fb40c781c7082d0b6e0b68d1f04a6000400482db1a620bd46a282ed08f10b6e17682db08f2351216dc16d1a3e0c0416d8cf080130004129816d1a3e0f0c6a2800906020bd43728cf0801305b468f83c91aae1b2c1e38d05007a0f0c6a283a90002094c1228261102e2404411882d0a0a00242e983a707c60fc41f98d4d1a4e0014372cd3105b70c2405b82e2800b0cec21082db05b21a5400282848ba700840098d13066b054418e80e6801717546a786d900261ff2004c50502da347c12283c91aae1b2c1d483c71a0a00f4130881f1186221c40e88df0fda206c47987d1078635141298c1b19e2080400586e51a4e002414b8d53066a0e9c009802902d605ec0ca85d10baa353c2e986d3098e3eac37786be8ba71a8c2e9852d09910cd60b68d1f0792355c36583c71a0a00f460d83f507ee1c6c26f8fab06691b9612983f3074e006c143400999e2002c1e38d0507863514100850502da347c12283c91aae1b2c1d4803d04c2206c47987d1102e2404411800104a60024372871d0dc61b9c3748d531aaa3ea41758527017a15dc26987188e3b094c0b68d1f048a0bac01080bd074e33ec1f1805f05051b966788d31015e1a3a004ccf100160f1c68283c31a8a0804282816d1a3e09141e48d570d960ea401e8261103a237c3f6881b11e61f4440b8901104600042e9852d00121a3e06a85e382360e12004c6b50d4605b468f803d04a609140028009015e065469885d10baa1cac6a78d5509921ba4009828307c60e9a2e9c0db015e1c9c698400b878e34141e18d45040214140b68d1f048a0f246ab86cb0752) (ReplayFast.packedGroup 6 0x6c40e6503d8b9219c481e507780f607427cdc1b11f3541d60f481bd082941ce33c848f1ed941c630781e8a0df20043ef50679f6e1fe21bec37d20ce41b245ac8cd116941b656b87a915a51f9643e87e4a0d740943f048a1920e2282833c1f720c6419c20c841b20d311cc6a65067a0c6124c20c44918086039a0e9c251092107260e985f50391419611b89c4a0c719b42f2c23520810df61be85e4a0c3192431e8206938f409443b437d938e0df27fbc5c50c3606343b886650bb512e62e484b89dff03342c38130904717244114b3b8e12189403f84cd0b1a13ca597c35b15ab120c25249c7892e1ff4239841491cf23a4473437d86fa179656a87ad15a50df624b81f70892094c77f8419092e41840fb844904a63bfc59d905f089606e44168231046602f47fb837c897b12f42f2437d960e271c1b8837d165d418682f849703ee11241298eff0f56106424b81f70892094c77f8b3d089606e44168231046602f47fb8b0713920dc41be8b30a0bf2d3482ec7a7169d3e6e0e681d10302061c0c4808116662d2c5a2852f8b9219c43bf852e9dff1e347cd901086fb0df4241827b1dfd40ee30e903a8347172433881a2908b21f4422505b84f60fb2421c8e9108541660c482069f8b3e9c0e64f9b892a07dc82b8fc508951fde33380cd0fee3e6c102419d834a06740155057838641560fb8230a0a71c0c279505183de116c0c38206a09f0334102504d8a421962825c18d0cca1dc446850498cca06240d888ee8bd317243bf85e8a08f15b408a50459f4223da044c091011200aa432c90510c9410e2e284b10bad216e483885aa08318cc34448b9920e22e42fe503f8f0e1e2c35f503d8c5e17a243dc87d10f5229e47488a6961301f40e846e58efe1b92583cb070f522c2281dc189039940e63c28f729f0b0e2c7c24f77892e3dda0d1c1a30bd140de0868f94a06b173432c5033817200aa818c6d504e1002e2e4800a902b21f440a502f8cd616dc343502791f6217a812c8fb0fed408e2fe87f3120e22e268fc67503e219fc46289070362123468f4d279a4e202a3b4c5cd0ed140761a28f38a023125c3d25005821a15da7ffc5c90bd112e625c85e49fc716ac29085569fc317242f24fd59016241c4398fcf86c612927e5c7230f713f260bb839e9f6b07bc22b82069f57081c7d3c8010fe93e960f681b110a6084a7c3cf870399363e0d88b5e8153135c30940a7814e003c0544d578cda1e6a6aac6cf0e29353e0c488d18b8a23426a6c3950891349e48388c49a3f202c1094d0583ea041411448ef8c3a17144774cfb919a21e2457c5c50c3a06c40c581cd0fe61fd44838905101622bc109863f0bb5307624981c31eed306e24a87fc9833134c28c4b5f8cf212040f88212965313d4585c8af13df241444648b191f622c2477c5db039a22bc48287f491d722bc482880c91a3176c45888fb1006081a460c6ed0f3d221e46688129003241440048838cda1a22435c80b120e21ca42ec1ed1ef6214e103882f9016241c3ff482d83723dda12ec04104b9208e33784b90bcd206e042882312021f1a37ec6fd0df6184a3fec78d0f411fee12786fd2045002612784150802184c37e80088fdf012c07747eb919a1fea3eac16f102d1ee6367873a82d70c8c0b547b58e4e230227cc6f309f11c7606086588e331c9c17240f18dae1e6a076c0ed002203c22aac8831035150e37c872b1fc20a3a27cc06b051d132636784458de60acc38944138de60acc807439d8c061e7a19ac8df10d503ae111849a801719a42f4400980e20a2a002c0bd05cd0006209800b07e6349c1f88d4d00120e741fb83f5072a0f8c0008253066a001469880eb05da1c7467880b7092103ae0028d3102da27bc6828d45083a03ac40d88f310d211144298b28888b0c24678820108d903ae0b68d1f1a0a00f44f78245183603aa002c16d1a3e341401e89ef1a8a091460d82f5000a240440b80eb84c203ac3658d530aaa355a19ac4131a8a002c1f98d2707e235341f1800102da347c122833505da0c2c18e8d3119e20cec002890109f10cd62098d45001205b468f8c1b0a86353c2228d3105ea306c00080090826150c6a784451a62002c1f98d2707e235346a2839507c605b468f8245000a240440b833501d6354c164902e866b05b468f803919e2154c19a444580a61b64254844508d613247d386e58ce21e6a2a1c4131a8a002c1f98d2707e23534004839d072a0f8c0b68d1f048a12bc36680410dca34c417a8543102e2404002c823105a00122a1cd4502da347c122826104ba03ac1dc82911aa6355c36785428dcb094c00583f31a4e0fc42098009072a000460d84450dca1c74678839906691b963938d4d10a635140b68d1f18360b9c59480c3077219643ca8d568bbf0b241c245438f021c4c38d85df08831bc4289433580960cd2209c00b07e6349c1f88d4d00120e5420e800104a6150c21c843b1a620cec20984408ba719c405c45558da21c62220c16d1a3e091460d831b0882174c67880390aaa0b64418883511e6230c40d87d504ba0a5c6a986cf0706046c06c852d0e761a3e3cc8ffc8ba70e640b5444182da347c2e98d0488270024000843b18360bb438e8cf1073221347f180ec82d7012c42680ee818b3fac40b400b82da347c0b584131aae1b2c004841d0002094c12280c503f6))) (q (q (ReplayFast.packedGroup 6 0x17a27cfca6d20be08dc5699087142606c47cf903aa17f19b485ec6310d093e7e0f687f317da3e7a858c6d30989421e5a590178cd218ac3424ff98f5e1fa27f8c0550dc209da7f2c51d0abd3f1e33090b89f7f014c2624fa58962427445b87c520753e7e1098b2d091e123459c8c1b167d3e662a086589a9f06cc81d4d218cca42e44648d1fa04a40ea483c0450092179a482c4d30a25240e29a855f11422252480c677216123ee391873a91f3199484348f38cf23e92474c6651a9d237e364901680070cac00148dd849e3f9246ac2491fe123362e28f9e8ceb19d47cc48c38c46347a457c679115d22fe1948ff884bb1b3412e471984a21c622a1c2510a8522f614c8d209177092c7e3487d853a3efa10ac679042909f6123827c8723092c1c8438f84960e3a1c9c24b07250e36125838c8503091c1404285848e0a1213fc24704fd0b7612482dc85b3092416c42df84920b7a259c4a7096512d625384b4896f129c25b45dd8b8a1772130c24504c1158633b85608bb717142ed45d78b8a175a10cc6790431084633c8210842f19e410b45658cee15922afc6770abd158e33b856284bf091412f4259848a09620b9c87d02e520fe43e883e900f2334403400d91e600323d9c9030f65220648188809033240c40c489b91d2226a41dc8e910751f8e47487e28f6f23ec3db489791f623e2325c9050c952226482889690af241442b4839920a20e2431c90710c52106483884090e321c446e47ed90e222223edc8c30fb51f2e46187ca8fcf237c3f647af92021eba3ecc9010fb11a7e46a869e8c9722fc32545fd917a17f23dbc8bb0bf905ce3f38172801b1edc00642838dce091c14150bb836a084e33c8212a173188c33fc6750cfd0fd61e4876502f60fd41d144b98c5a19bc25c4f6f8cf23dba25ec6710979429631a90a49f93094c7e44533807e14ca27cc24f09f100161288004a01f093c8074fb984a23ee27c5c6f91f513e0e1288f8a84ef093413b4275849a09d2260c4a90981131e25484c69a7f09447c1417f8b9e05fa138c24d04e109ce126827284df0934137428d849e0a32147c24f051d0b8e12882e28517093c1454289849e0a22143c24f050d17b62e485ec8bcf17242f345eb8b9217aa295c4ad0a55130e25484c2898b12a426244dd89561372175c25105d50b9612882e485d3094417442e784a20b9a000c0011a7d0e9612983a4874f094c1d343a384a60e8a1cfc253073d0e8612983a0a0cb18c483250578926415a85bc7870ed11ed612887b48827093c2094fcd84a23f327c7c6311f1d42d60db81e8a167135430950b18422191c2b050af89a616bc28c50ab83660fb225ec5c90ef612f2460c78b1181425e0c59096a0ff134c30950658cd616cc343505d911a1fd40e585f9036213cc56985a320c92276466889c93df27bc44b5045961613ba7ded0450f2533ee0828109005522460dc8f76905b3eac0e4480b846a20b21beccfb101622441be8b07215e3ef482e87a916b618c431590aaa0bb1ea450a4fbd91222c1c1b98cfb10161ea450a8b5b0cda220c342905d047616e40ac815d0e362d4c7de80811a7541ee33c81b104254176405905ca0db19940c48fb490172244405863320f540c6126903090172244858845703de1eb4583837320fe220c11a823920da19e424084a510e6241c40582150f52272407b8b30a1630df444890af8f522d0a67dc7ad1121223e47d888e8bb317140c48fb51f3a1762409c81319f61292856c85f0949202643e8808a1572d4c5ac8081215319940c481c91f4e3ed2853c4510f3542960dc8233013207a25a6c3d108f1214647988509677200c81281c891232c1c5a78b3b0f4e2d344488ad320bb428420c4b3ba0ba2b4c5a78b070f4e2d3433687050c661a2434282390afe27141ba90a7169203e459d8b451f1e2d1c3338eff0fbe241444b90a4967701fc59d50a7960e27141ba83870b5a16a438d8b4701da03346da505da0ba418c5a6500589a616bc80250a5819a428e28e853a834718bc0d150a189321ff284fc0e3005542762e285d8a1370334104437d86fa306c20c50998362061c33290978ee223ba84ac66511cb0624477485f900221d21bec37d11ca07b433c8b07212e17d42f9909518362cf47b78485101e23ec42f83ed04f62cc284bd0810c6619b4342857f0d1208e41be88e503da19e45838373212a272460d8b3d1ede1214405890710e61f7445684a508a211843cd8b350ed61dfc5ac85c50cca176c1008131026a03e403f8b570b5a2d4a84ac7a911c9423e71b8db504023cda7cdc1e51a752cee59d8133111e23ec3f048e5a1020df458388e5169e224650981b103da19e410786291f361fcc3fc890711d2202c448821308f6284c31487050cda423c849c6030f4142462288206a11f284c3448685047615fc2dc85b1168a2d2404084cd09e53db645087dc91cb42043198b4f11ca186c5a58c1b03461052472cb0721022d3c38286330cda0df40f686791106306c3428239167215fc4e2878506ea1054239879b0ed61e4c47a88f9120e23ec40588e51eda1d6c846c47b0e7a1e8a827c667209d422e11c8fb2a1130dcc25248d18cca2342843c18d11a1421625884eea10706341035081a0be41ee83d907f8f522d6a83ec80f204e0fb283dc7ad20bd1ef600688c30f79068e3bf81a2a0f3) (ReplayFast.packedGroup 6 0xbcc1788d8c91eb0bbc17e8da88f271ab43c046f180a2139636f827689c3188437841cf8b8a138445688b71f4222e43e288f7039e13943c945ef83623e1c83d45dd80a6406a271c51d219113862e285ef0bba138c0e787f30f8a22e447f84e089c7138c27588b911ea1e4a51dc1b503662832378c61b0c5228ea377c6f10dde184a8b3ca3d0c4630028acc1b11f0d455e331853b208a176a2aac55508dd45568ac9155075e455a8b1c6db22c5459604d82cea2c70c8413b5161836607328acceb122b23a928afc4b1213945760d88ae8a2b702c419582d8a2b30eac7345157877239728aace9d0766397a45ac31303a5216645a88589fe73fcc4244d599ab233d40948dd8a2a7061c0e64d27900208220d7cd27226106ae0d78013035545461c490b6a29f44242b2514d802202828a5c6192191452610988eb0bb5451e02680e6a28b0d9409951438ada17028a0d0f50ac944fe81281caa27b02dc173513b90b61fca89cc4ad0cb144de07e821089c313843c951318cba19fa834c36501ee04ca82fc61104613dfe24780f7042d36ee0f88d6f891a08525a7c1f720d11c3e386870f0d7d2d2e36b8b498e461afa25dc70f09761442596c0f9165a158a5a3c6470a752d1607c821091fb1fb441045e98bd2417c31988fd11052ce63a187410d7d2cce7ff8fe103422b4e36c84c494db1e143c949c58c221e8247ec5e920be18cc3368685226208e4536837d138a2d1c066866701da08d456981ed03b2077c208840f169e2ccc59c81b5226e2d242d68b450c4a1c0c47e84cb22722d2c2f38fff0ef63ec42628fef0eee1e2c0098f7f074635bc6c983b11b7544e6258818d119923f62f4905f14da2d3c319866d0d0a08e44e2823515a607b48988b470cce03341be840f167206d489b8b490b5a2d1438186250f0a104459981df0b3e44e45a585e71ffe12bc3b584ef11fa1e4a89cc18d1f4944de2cf851d01f244d6108880d2267222429d51318bd2417c536837d046a2b4c11c89c50c6619ac34285a9169203e47c78b45099a15fc0f68679081e2d3c59c86250f0a06d448082110f6e204432088a70ac144a63cf87a10e7a11ec8948564a25f07b4109512d89ba184a895c5d7208a14f2894c8ab102a0852893c7ff17da228487ed0fd042144965f68214a2471b7426051218166039a88fc60d0a3144763788f7ea237134c2ba51198c8a14ea88bc6030c2207a2261c04f098544562668fe4a2271b64263511180d60a3a887cd270cfd4436370901aa217167433f5109914e232a880d1010bb5441e84e91019f42231c33f50fd8bf21582876c48b03e242ea596c64704212ca626985be942711ec3d045e9a0be2cb42f489c51426168c2cf8b4520ca2d1a509d05f165a19b48768b2d20be2d3c3369101142617a44e28a6d169606248838b4500fa1c0c5948b470d1616a45a484cd09e6224c3e290fca20f2cb482f91058cda421a881c801040944065098629169d43fe2578536965312c43318b29213943c602784c4a1db18ac34450e39f42176a851c4cd01f2240444784f2a10f18c4344505d895e06042f34b3f8f1a12643d24b2d967e15fc2f489c51426438c340868321fe2d1c5a78629165a2d2c2e48a6d0cce033484390f1100a200444d90a3169216b45a2807d0e064172596ca13169e18a487f8b47167e438c34085e9138a198c596860914da03340c490f1100622c484e85db09621dac5a290ff168e2cfc87185ad169214745098a6d031217a44e280cd0cc61a042bf879b08a2083429d90a791362012596ca13169e18a487f8b4721c62cfc2bf85e9138a29b40668189165a2d1403e84b10e0643b2596d0e3214e29b42f489c521fe2d1c06680ed167e16b45a489c50f42088c596838306ca03ec6af50f1841a081422881eb21e143b6876905ca1ff2cfc87186830d0215fc2f489c5142616cc2d48b45169201f431384cd169e1c0c27988930f8a29b487e8b4b210e072287ec189039143ee03180a0a1f3125c3d050f78f421e7c23d873d042e158c87ac8a7102102a603480a8a1e7062c47750f18f36196436b87250e75429e2f4823a967f284c871866d169e18a42f489c514da08ec80b86851696180c318866503122d1485087a100fa1c0c59c849720ba06cc59f880111de07bc3b590a7040d43be10d8576a1db199c4008889040a43ae32385368f13012c07343978f120e5c3b450e98bfa3edc27950e78042069a585cb0b0bad439639582e69203203c4528900a1c717a412150e1a07e1e7a86fcfa30ae214aa86ec4d30aed436e0d981d09f3f13342b045e98bd215fc82f90c70bd215fc7cf50d9836207b410850d7918a2fb410850d5905e0842864c4b1213a14d4822c89b11653e9633190448bd33e9482f90c90b6e2d1c2dc8b450b622d245098627169e1c0c2f484cd14da199c86a90458962411484e45e9830219b45368189030e2d2c2f48b32a1ab2d2c869c62b1105434627789ef0a69414e2669052a19f06fc01550cd8dba1312865c5210ae943267d2905f218f19b434550c58e7e1592861c6470ac105fe0df817ea1833e8c3a24fa59f3e29b45098b4f0c52417c34082370b6e16e42d8868315a62d1c5a28b4903da06c428e84cd1f4a2d2c84381cd0fe62fb44508213211a157a843c181030e3ffc3bf8b329f4b199c0c48fa48d3f1ef434f45e98c56)) (q (ReplayFast.packedGroup 6 0x3b1414f8d289b2336446d1527d8886196293dc5991e2d45263329148a4df1e3493752799e6637cc1958f1a8c83197c2c1851d0c823fca465c89b119549de25484ab013218d42894dcf9b9e1e446e64f019a2e34ec76e82951e0149d632e91b91fe549ce15f9252a4db49b43d686bf24e3499c4c5526f837a184a7cbc45b03de081a109cfc71f2e41420d7c1af042545260c681ed229149b635f926ba4ce2672703c4611c0d49a6185873a838b07143094e07831a199442e4dff9c0e0ecc6ff52678f521e9c4c3526592f212c44bf4649820e149c2bb44e38cce189c0c484e2885b19a42f3442b885a192421548e98c3a23a2931c6331105498605e90e4a4bf1bcc816475f809e1b643af525d8a923fba08cc00f0022046245ac0b71169496e3b486be90fb091c43e47d58faa0e4a92cc3c3089d495e033809ea3ab01348ea5255816e0b8a929c6d524a3013413940c5818a0fa2927c145022949361fc86f30511492e3b08392a49307c483d5247812e08f2922c6d5058a48de023827285730ae491b5243810a49063e5881ea47f1aac39d52338d9648ca036c03700d948f6379828ca4772bdc2588af0a473031413052378de648d6033828ca46700e413052318df20a22917cfdb10d948b61e28448a45701ac143522996e203e44e75217806e080490b522780ce0a2a912c067050d488e379828aa4430f5c3cd521f823a016c041521da00e483a90dc61f17a5486636587610ee5485e7ed80d4a417017490552158df20a2a909c71f05b9484608d80e8a41f017c1a5920aa41b102c147520b8dd20a02904c0bd1f0544c60f6866104093fce30b913086f30cac7f983788bf71be480743e9807209621f3c3e90bf60f9a903c727061600128e9c7230df2474a902c0391a393fce7f982dca40700c42748533010a1f363f687cca40302bc19382dca3ff18cc11c902ea3fb1cfc2c78562880f18443cf87a10df2101c147519f808604dc8cf440582f610141d141438aea15f40a185c2a3f7141c3698049098d47e62ed8f9d209d3c5e30c8f16a3ef05d405d802aa3eb01ac8cb40918c5e02440d081e8a3e71c9c36d830f0e7547864b389231332264449a91e1133947c64b2891f126223944ca51ef8ce219cc80d51ed89be1c4275fc0150046039a691c70514b934663818a5c9a2f3464150829b054a345a68ccd1905460a5c6914d199d7e34628f5c6df07ae1e028f4d1e91e3e3bb41778f36a3d347a417882fb1da147a676e82f51e29479e8f38eed1b860bf479b51e7a3ce36d417d8d92a3cf0c0417f8edca3cb47946d191e723d20c043a98f1ea3d31d4c6d251e78ea63b428f2cd9123ca0be417a87531b2547968f287531dd9479617b87531b8536466c88eeb05ee37026c8c2f905ea36426d1cf1d1b460c0476751e38e0a3c028f0c59b036634828efc13b02aa15da8eec29705363b628edc21b0176043a8ecc01d003e40fa8ebc04723ab1b6c13951d38ada1d128e8c01f1ef1440630b9100835f185c0d751cf88b623e28e6c0cd0269472e2d48684a3931c8c8e3c2ed0e7547161768380a2ff06348bf51c3831245fa8e0cd7705ea35ca693cd27101946fe39186db235e09da8dec671234546ee3fa8801040546e67cb82089a7f3f343958d3f0cb146de39582e49d7f0a7475f4ec986a63b228c0cae323022ba28dacb9d179a0e2c5db51b38f321962825c02103593b2e05c85fd01cd362e7658d8b05de36aa786c61b20953b2e17b82f31dad36766ce8f0d05fa3b2a8d8c04b035946be00a8017207d46b636d919b04ed444633380d30415083637c91108407080c31f820ca35714441668512a353158c31d867ea34f0d5c73d51a5a07e468e3bd86d91fc1371e6e387911b854686027919f816603a28cec0510bd9466e02880550bcd46663518744a32f0a3c833c78b0df21e92320d133118d13d640888a7101e19e432041d18c521c0c03e81d120ce13d2320c0f9099a1edc3208560a207440c40641cd8c5207328cac78b1ef1464e37e828ea323183c0e085770a4e00aa8c7c6570461208e3168822a31b19c432c518b9b5e08047984e77866239da8c4c6ab0e2117f6025804f0bcd146e45385fc845b1b3c167422b845608bc11681c10a35022e049808b0055458e0269162a30f02cc08946a58d4a0e828c2ce8d1d1e108c73d518383ee08b2085c4db021615da6d4d1831b520ec41d68e5ea307381c74e83b71cb908ae0f981bf045546061c58aee91fb23f4259417f83e605fa4e2c9c5045d45fe30b86650b3a033433f8675118e191c89943c18ee23fdc0c6845b07160f027e2cfc520a145f62b685bea2f7010c074512b8a3a158a6cdcd9b225643b28aec1b322b9433e0e090ce89c7165c27151698cd645a242cc1890c3a07b442c51798b6228e28bbc1b5099a123c86451758c3618945195173836606c45225171a126220a8b7c88f0f2213ba8b6c6310b721a32874c677099a43a27dec61b1f7a176a472c665036623928b5c1ed20f545a62db868aa28318a403e90da9b3706d46cd512b910e2182864c0fd1f0f450410c4f178cc612c48954da99c120eac6ff4d9b891640e242cc1b51f0e42ea1e0c8590781361e6dc82f71e2d23de47b8da91b0e3c3c1808d9a9b530bbc17e82fb1b3d361e17a82f71b5923de47b8ed91b120be476448f791ee361c17f8ecc91ef) (q (ReplayFast.packedGroup 6 0x17ba9bec18911e54a9610b82150bea4df2596c8a117da2cb28d4c8112352229c2f88564a51f16149525289846e4a228afc61922bd40ae31a928e8bc31cb48154061880610fc03085e105d5073e31381cea3f319948fc4ecb8b923b2a599c671166513d62c684f4a32306fc8c853ad8f5a27aa9d5c7ad17c94ea607c80f716f94e9e242848716cd4e9610682cea7474b0419249c3938601f45924d639ac604a46f653a18b9e17341d1539781fa4e5a884d1090ac14ad629092b4a73f163c07e873f2352085a819c5a120654e764508bed01f2430e10b82150bf2430a9cdc1b1042d4e6636d82630e754c3607b930ca72f121c10b5395891a2e7a9c9c735167144e62e59138a72316842d289e0a71f1bdc3a2538d8b9a1e02442c7e711094e2e2a785470ae94e267ca8710a70f220446c4b2d81f22cb42fc8564a70b03dc8a24d6f83e235ba2d3c5210b4e446a9c1c2d3270308541a6884310214dfe2c8865f0cfe23145f688a126f5442e32f910aa06b40d435f537d8c7e19fa9bdc51d21fb03e487e51a990222fb445388c5235135be07b8d6ea6f306c494d537788ba2f02819c58f17a106ee30581bb20654dd624781ed21754dce2118e86a6e311742f4536f8312176a9b6c0b901dd4dae22e9336a64b026c1bd9324a6d33ffc2f6862d1fdd4d9e2d0859b179d4d9602881aca6c7230497753618ee222ba5b1c48516c543362f390cd1ffd4ca60da8485042d068631a81a126514d7e129824f08114d763bf800aa6b7102c106535983da061c2f753578532482a9aacbed16bd4d4e1298251088d4d4636c901aa64b16d4992534f82164022985c51d26154d3660d8a94a69742d4015505b836a123c82d507d836a123c839827b20f94d2602581a8a68b162c26680fd26894d1e39e91149f5b16ac7d650ff8a3a43fa9a2c48d0e7e3e1a9a1c73f0699431626690c49f1306c47c48210a683018c015533f819a12c4466533d8066097a889d1130aad4cee31d82088987152c2615339808a06a27e1c5b71f854cde33380d304114cd67e08132a5ef4bdc10a4b63890e2d8a999c6c704c11a4e1c9869304c14cc60658208a65f02e4295532d890e121453b532b88160a2a2ebc4b10bae44522fec5fd01d14ca625f89070bfa466c02b51158b0244524d0c37706c62682993c51d214e14da992c0e502d144968928872a64715ac309512781f21474893820893970ddc4e55321901222aa98fc7c310f14b8e38287031631175e97185d6a63b12c42eb53098a3a4c222ebc61b0cc6175a26bc1bb09ad3eee7dd8658a1671e3c859531b8f1a12543d25319a5b23d9298bc4d30b5e4a4a98ac77d0ef21afa989c0fd22514c4641387d0a10b165c84253038b3e033c98192f8a5e718c49794fbb9f76112c987c72d0a554c361b08130a617133486853098b0e1582983c6090f3d4c163508744801718ac005454589561512981c1310fca227a980d2eb13c94bfe3ee8132a5fb060421652fb8db21b3c28841d18b3e12c40e852f98b3e033c29d52f79f8204c297ac78d0f3d4bce2d68684a5e316c47e152ef8d9e1c4240dc87d00ba206a587c36306e62c3a976c77b1ffd3e4e2d78f92a5d7161407e92a4a5d3161407e821921ea4a92973c79b0eee3de2972c09b0a314b8e45388b28dfb1bf414652e18d521ac438852df8d4e1abc3884a118dde1c42087c063021d2696508807f1349443602a910ca5bb12c475b52db8e4e0baa96cc6d9098140b6460902ca5af0f5496ac05104e94b4e36b920089b7136c01552d18a1a1c6a967c0b3021d4b3635486b70e754b2e143828900de1bf2964c62b0016433421652c78a06241c262502b81860baa26bc4d7205514f61268251064914e629c863b0a7942c628090b0a58b05dc1e383a2a58703dc1b28130a5831b6c13a52bf80c6027a809d01308cd4af620183a6a5771b5c36c85eca5731b7c13a52b797da3dfa95ac4db0af94ace269902aa563123492452af81ee0d5c0984b298a2e2ca428a52ad81f244a22eec6d90bb94aae2bc857d09a6170a7ddcfbb08954aa607b8214a54f1164218c2d308614a9639f912aa547003c008810ea54318c42d68c18a0d741ac09a529f86e60db458351198c7a446294ec3a508114a6e33190969a4712ac2e586129a33348c3848d188ba717242e950b58c5e066c85a52998586140402b52978c0618443c68638a52b17fc30581e8a0e3180483852938a32144c369901aa52318d40f4809d0829192e2e286630c952c2e58584eea51f06ec04681e8a1bb16bc86e528d8f1a1e1c1d146878c6216b4343528b8c021a1a944c5b10d0e180430285770cae08a28afc66322bd426e333909aa2a706cc8a94fa58c323e92934c62914d948063939268a3970bcc90051018cba44028b3c4e122cd3dfe0da8f7e9a9b12546a645c78c52436a0b9c5c702e545d633591ca880f01bc2034b4f8c5245d212ec493169d0916122825ca20f185c32e9106885b18ac21646f187be1bc225ec62d09794a1e23986e4a50b0e6c85b502b8b9240aa941c4cd0abd4a062b78744a1bf196405f90de9207147448148cb8b3a14f44658ff2a4ff07dc3398658a4ef07dc114514580fa4512780c09b0b753b1631586691fc1368e25484ab0d5e1a9c31885b90a22144c04d87129a5316d493b42bd857a09ca68bc6370c2522f668b8f01117a) (ReplayFast.packedGroup 6 0x2d6430e849509322d0c3948ad6a877405c7d884cb0afe125424c879f16862b5c2b581f126262d5aa1cd0830ffe200442d886310ea0f9c215832709494c7e98f84a49dcf189c77352838b164a0aa1bc6671ff150d6372943387a24d72a18c667224e2d5aa17c7a915ad50b63d48b3ca8570ddc77043a188660f0c1d05429886e0e62858c54b2161509e10780fe8dfb184c20086fca67b0924058805b0f5d492e3178fe084df0fe4918425b807e096a0edc05107aa09ba032c06503b6027a438c01901cd20860b8924a8ee71b2c27582a3267a2074410901510e21dcc34b870a857b011c15e542180922b4a8ced19d1cb20c0473f519d85f20bdc72f4d7f87ae0aec3d84d659afe032c0678ac2957f3a1c17c8eac87b70bb4a0f8abf284e35dc36d942107b601540238d6505e6380c7418d0b02521e5c74585d5233a279a6bfc9f701a626ea6b2d41f157e509c6b287971b093596a0f8abf1aee509ca1080551afe0bb436d83db1aca1754a14836f13cd44ee3c8913aa8531dac8cec799233935dea148d7705de35caa14c2fd05e63962a13d42305fe50961798e7ea84735f41788d76a8430bb4a104abfa83e39ec6bc8abf05f21e647474abf9af20bdc72d82f91d1e1e5c17686db07b6381455f9421879e235a55fce9b233a015474985d513ce032c0678abea83f0bb4076533b98de0bbc6344ffb8baa00fc0b88761076a3fea87ec0f903da032c1b581310fbf1f743ef90fd10024cea4e3c9c7094910c622a84308e5312040f88728a187228c40690c2a33b01548ce51f5848608fc0dc905490b3121442c50698cca0624240845711e51f862d1906901ee1f743f08bed111e47d410b4f9b9f363a5aa0ec4cd0b1a1592a0dc84511555066231941786aa1292a0ac1892139504e31385eea6df19949b754118c8e455a59dc1871676080aa07c18126b950360c4861d23f1502e33585a90aad502633281890409501e8378202a80b2fb48974e77847239daa01c66d0d0950068568208a61b347c7e0930ca24f07b40668587224d4ffe94487fea55308e49314d1f890e4aa2394c18b0bdd14ae394852a8dbf347c40143df8dbe0f7a9ddc6c527754ff60fb849708954f0678f8f09067a37da2b0c51d27821582698cf2509d634c2677c03519dd4fee86981df00154fe647b83250bd14fde7e687270e3a0ba29fac4731aad4fce242848117414fc61298251089d4a7e164871a96c727ac1b28b7695cb4a7c2f4836906de270256dcd79023a343256ccb6315b62b9423f8ad895b711f42418ada96c712045b1532fa65e19629f7ce5b1cf60bdc6bc533d8d964cf29f6cb6915ba122c5b2538f8c263e8c9c741bb837a06e424d41b7836e06ea598cb3127d71ea42f453e9983646dc3cf53e581da19cc05c5387857e40c27c3c4cd0b1a03e47c353558bea4d543ff50838cca420a9b8c59316594c861198890a4ef08d473b524f8446493a89dc0310d8613ac2ea84b5270e1c2a866c1e703b2184a138c2bb04e1002696583ff001143260dc823524ed41f63c2907c93f7133486449e793f6279a81cc1ef08ba10c27e2d0392276454a4fdc7a913f53d2e99090509de3120c252886b27c93b9e0c38fc49dc3204c85d4907920e4332519c669120e4b224f8c45726e11f5634886990faa09824e1d2bb0bda3ffc2a9862d21e126964d289c3010201ec4f849a5934a28ca740c6d3098d39de319868c87eb1c6c36883f507921d9438986ef0c5a1e02037c60507fe01ba723c3b1076a39a2720ce191d4e107c2148e7e8d2720c47e888510d2509c618a83cf04e1386620f84231d013786326879a851b1b54379871280df1fec146806f0c2537566ea8e991cee37826eacdd506720d2c7364dd59bb20ccc6ea4e178032004405143b99c2e3d2c72383b90756390270bce171c323bc41da8ee09c330eb41dd8ee69c2f385c70c83af1c3d391e7a58e3b0766391a7a5c3bd076e0ec47a544b7807e12da284c5090e350e463b08390a26300d48988084a7cf1b1c12f51a1a342467c289516d846e45b29f2c0fd27c706d410b50bd8b7242f29bdc23920812c263138b08811b18d42a2802b011a144a993c1f304514a264508bed03da4dea478c66700163b140c084af264e080a442c5b12511064e0b885d50ec2064c4788774896f064c44284b691bf17543b088dea7c3437c3cf53df87e20e7a0c7c171031d4f7626a8516a7b705d40fe465d8cba197c3308abea263490412250d583da4354898420b8a76429c10553d9817a0baa7d9c2371f654f5e24b81f70f421e8c308926104611f363e684b2a7ab011c9e9c6d504e94f4605e82e2a5ab173c2e481ac87bf0f7c96a53cf80b600bc08e8084a79b1b1443e84b3110220929e5c1e5013d4f267fb818d116e20241014fbb892e07dc7dd505fa1be417a8fac5f50bf213ca8cbc1f72022498422541c1a32e47d40e08230a78f00dc10080d4a78b0f5c95c5205854248129e1c05f06620a027fcc18711e506467fc8190a1fb22845f690fc8ac714742c380fb0ac64f067b68efea77f05d40d351458b464512950c09d25414a260869289046e193c32885770c1e08a289ac51d0b0e03e433380cd03da44d29dec3f927694eee27584b2a77310fc7c153b7861e235a9dac2a9050d4ece08d93910b462f528e7c1ef239d1cb639682e6a7631c9c00253af8312))))) (q (q (q (ReplayFast.packedGroup 6 0x232481288c51142172c4c5823d12ae16444b381b316aa120c690895d283226644a584710ce23eea2c8d05701e644ac39e931a8ac324d449189911b46263427189c913310b2e052897112f612a400b84ab004a24546fd8591126a262c2c98377059625044c880e90c8215840668631127a35e460e8419058e0b2428b4941859625ec05289711bf6164448a8923002e009400f9065131a028403e8941127a044467a4941895a172c93f42cb814a25c46fd84ad0b9608ec93f8dfb047624544c5897b014a25c42c883770b2624d400b8025132203a406686410c620b2c3409138859712a400b84ab003e36cc28985110596027a320c935122a26440668017004a03a44bd8dfb0b26248c00f898d014216f44a045918b2224f448a899d12f602944b884ad0b9649fc89c8935132219c4066864113313be624b91828b2324546fd8923133a25ec2c880f9036224d40f690d71f8d37eea2f89151df224f44bd80f9003e009408886b50d5e255c4c5893506c207b468f8811114e1f8c77f89910e8a164c39f8dfb283a16cc4c64ef9814a25c4012801f12a2267408990c899eb03e467a4ecf8cc241624a0c07d19e1179e33884a9002e00a42f389411fc10d4e13d83531df13a9e78e8f1305f63b3a6fec2c325ad354631a926e983f03e43b949518cf6517a052d45f014a41e43d4841d0952005c0148935124619b459890a112ce06cc8928951133127262548017005225462168ec512831dfc0d34379846e45a216ac5cb095618bc93740a5814a244416a894113160de44ba807f0d4e1abc38b8709002e007c0518375070a34ea1bcc379014a24444c592671f1e418c8dc4379927207c40528911131610744bd8379130e18849bf8ea712f10de64c582d512820294488897b01f20de483c891c86f318a44e440a585aa25ec1bc8987014a24e4954891d0362368ca068974814b08dc4a0898b0952005c35786a7003e4aa48b6916921a624744ba8717014a499438480811aa10de64c5867b24cd0b5e3368b3085ab49c460f8911052210744bd86b5004a1abc87484df0b164b7c4a882eb0e8a1cfc7958f6905a60b5c16a85e906f63d141bc8dfd028e3aeaa06d34512a14f5621686f11d894d160f89344a1d3262c60f90e9122149c660f891113161c0c874c9751b46499a60fc98b083a25ec00b801f0236164c9389079123a18a43368b312142258c3c281b323723e3c96f8975014201f43818c1f21d146e620e866d166242844958979095a19b42e5865903d6247435a86a7082e50d439d897f08ee29cca065079883a19b48318b309d4f19cc5984e1983de19847e380cb08ba46e24a3cea71c323a7a4a1c3e1128e098c4a14fab83da3eac83c4993846a220a4bdc9930f5225ea89cc1f722710b1616293d4a8bf1ae435e86a70d6a1abc936545d88ba4cc23eec0f90fba3bfa109c6610425516e3388fe0a14706c485154598022004c0fe545781a649d2a2ac15301d9514e36184eb04b50c1e18382bca8a30b049e2544f957e360aa26c5a90d15512e08f8ce6a893342c68784231a2114de44d8536a88f07bc31384b1019a062446647c1848e1ba43e046a58d4a09d2a1dc2290cae4012a18c76b27e950be7d1903ea85b033478b43978ef20e5a7b9c1b31ee54ffe0c58771039d158607c8377226a17e42b04643912a14ea27ac4f50f6e190c5a253eb831641e298ec1ed27fe413a887c8b9115a4c7210cc1b101ee443c10c53bb8b6239da982c723260a23ea9d7cb531179428e313807d21454df63329058a5ff18cc8ba4d278cce03340f68d271edd49661118114961718642588581099a2c2a83bc1ed01ee41da880c18d220145be28685c2a21f3f048a250738cc207b48879072a24f45bc45251258dbe41b2854d2e90b0a17e48945081806a4eea83bc365019a4bda7b6c07d099a03ec2c681331eda15924e3c9c7161121ae252886b1ef53f5677e8deb067a3c3a7c4ce57054239d27c3c29f1cad392e37b85730e8917be0f885ee96b306cc5844b5783da18749d74b558c46454a0f1c1b320ed075e0f181d70c252d4e144923116871e2c3cf4b31804a00a40fe913894e71dac6ab437da7d60df23b9d12509490df63b9837d14e52cb607c8b2d25fd272603d81f11f111dcea1d87fd0ee5202e332937c8ee750ec840877316b2202c2f48b43285e50b43d086090f461cf422886330cda1a149bd85e9090a06d45988b551f1e1ea453989c916a62d5c0f68f8696ab1ea453989c928622d52724c667224d2cc62f4848508a2159c598865903d63f547b74b43a1021dcca1d841116852d66a1d90810ee6104423c8b438c6619b44418d570f421a140ef87870f461c8c36b87810e76152421647298c3a1ca24a4d25927f91dce20b85e9285a1ea4840943b0f421e8c39194350f1617a41d48949129640fc98a826927ea355c1e887a91292252c50a8b5914e62d0c81f81b30312425423e90a90db21b3c70d8e4b0ee63922a22cd4f1f4e41b2a1ec1ed0bdd50ee2f490812876104420587a92879510e9fa94418ed62392a1ec5e9167a2854539943d286a2d62a1ec1b311ca40ec3b587f5100241b49fa8b42a87742042f48b3108f650ec20b93eb166a2cf453984610cda418c9bd8ad7287a2722a1fc62509e950f60f683611dc150ee84085e91662103c1fd83fd0f5217a459a8a152876) (ReplayFast.packedGroup 6 0x12d660684b509be476c4f691fd195d27b660684b523b632bc26f91f5196112d66068033053e347440f87cb21ae311425a8c2f0252021402e8c9323a6451225acc0d053e00cc68e881f0f96435c622846f027a12d48be9144896b097c17684b488df303483b846f195e23f63aa8ca088df3284019829f1a3a207c3e58817200e481486b8c4508de32c48f88c93056e1bcc807446f853e00cc68e881f0f96435c62291390eda207419a825f05da15b49058c9300ba0214043811b0252071c617902318b611bc4f684b58a5a152c47e8ca888df097c176850119521b3412d84b5196606240c58f4507a63294251846ea4170adc2fd520589be32848fa8cb123fb1bb497751f580660a7c68e8817200e47c464982b70de635528f8c33326ad44e632685ff0d0941de606913905220b241578caf192601740198d1d103e1f2c12f86090c9a17fc342831d185e476c83b8084a3b7172426f84eb1952152496c5139a2720e1268ec25f05da347412c86cb0d8e0ea46598f45195d475618e8c2ea0ef41dc3d051978dda452a89cc64d0bfe476a80ac6d30a25130e2e484c2932b0fe491244a1828a31b212fd197194a475436584a10b9a18243d083a119460ecc89c837f05220b2412f8caf103a1e4480a8994983b13ac60e51d599661e5c6529197894247541be8301232e30ba8edc68902ba1a128eac383094147463a38cb0a32f05446364f458b9a17247a2477583ca31b2250cca1232e12843cb8cb2894332841be82fd185e128414882a105260a7c6578c93181a1bcc91344a18eea12828dcc5d518b51dd61d483bd2122316a250d1390d96465c12f881d202a17243af8ca909420f0c1e88ca318b61d842ea8774894317243af8ca90b9a424462d85d50eea2e443b08ca3074212846535197994a0bec1be516da78603ac622514b8b9a172c3678b48a28b1d3c65851398b92010401c8ca90ebe30ba89bc32506f9443e3918744a1d3057463644c389be13ac2768ca9098632aa86bc05b02460212864c3230a9e5152848c04b25a941e60a58c6ca0ef04740948c4518da15a46505043a08631b282cc0430b96173c059934093db16f44f68caaa08717242e781dd0351408e2e485cf26913f0e2ff86588d03156c907882b0fb604022b4cfc32046088c9278145047e1a04304823b0c660e0c2b4878b0f0e476c00e91d0a047088c0a28fc3208e1e7a7fdc61920853f0e11181451f8608fa7fac60d0f3a15d27e3c59f20ed3f0e111814505953da6165823e924b2a444928b9716c2275c83b8ae29e8b1b443c045698cb215a43424f2b8066096492080869e274bd424d4effa5fe08ea77cc71f067e482c7fa82dc9c170ac44984d779aee4fba6fdc31b0705368e0fb844884bb0dbc12e4d2989d612d22aac55504c101be308806e99eb2b649f64cef892e465a60ec0352799237e1da88de91fb010447e4b55805e487a5a2c6c91ff52c2e3318b0a96671874a0a4a338c5628ca4e4c78d27d126561d99218931b0bf49024821876a20821d0c3f10741261e03a8cee92f718749b7425b8d92096a4b8c2b7249925b6023945092d70c5c939496786424752061c0c3261d1cb6061872c800b403c355800492cb0dbc9814963859a4a62465c65f1195257e3178b3292b7198c8a549539bb24f4473d495183ca0b3a4a1c463266124e616193c491fb1b3447e82449263019c90a4925972e167c4eb491f85fa0df2115c2510022009405e822a923339c474783331d5d23367bb86112021162607e848704290fae30d85c50cee133488742d78e7217a2165c66d014b1a2ca0186330475007e46682d7014a007c165897b130e24ac46281eb0cee306c4b18785036a0fac48892a91b46272448e897512fe2d3c26684938b8a408c6a743eb968a44d44bc8f8f287e25d216bc7a7059509760658130814b007c10780a512a20b5c4b6401f814a24e44a8801f04ba25b44928919095a172c33689c9214225ac32c895f0cca06240f58d4f11ca1fd43b588012122355a12ec951003e162448f89390596005c35c80290d4e24c44a08995035206244c383eb183a124c82b825d048605144ad87810ee239342508e3887d724c448f8941132a062400b8029035218a44b291f10f0a06cc8b0876b0ee21fcc812895b10b621dc239895309060fb41f5941904f60e244a145898b1224e24aec61121f1007e49c895d0372009400f84972642044c82a495d92722544052906312d9252e3c281b3117125063389138927b47d48c14939927223363d482ca918b12b42e5866d0cb116460f682148b1319b489c458381f645122b0d0cd04790b2e05284ad0b9625c42b082cb24fe24f2165c9350b12160c49181b10ac20b2c2548017095a00a40f68951133a16dc817866b1f86419430a8557133206a44c680c703122334a048e0b100613a489f45898b06248c1078561059625ec49a823d03da12a425685b70cd6155c4c580c701ca252c23185890ffe2fb432089568b1312a4a04899925fa080a2c1c0a512e20b2c2b091ff133a25ec694898d0b12187c49a86610cfe23145f6898b1ef6306c4b34561a8be158495482ca8ac325ec4c8851d059602944b889230ac226742c189351f8e23145f688a10b22255c320893d23fa03cc77c4641836207b489b4591924626444bd80a512e20b2c2b0899d0b0624d47e388cf10f6)) (q (ReplayFast.packedGroup 6 0x2d142ea84eb13e22f120cbd0131175021e131837c80a300f46508ca5185e0bfc022803318fe0144007826b008e099c58385e9181a0a9414c849d195e324c65383f9247901462e485cf00a206a4043418f827e4afa043cca5185e316c1008045006631fc2e483c507ae328c6598b451952443404382c101bb1ce47e940878b9200cc63f8ca518b619546178201008a0f14651844d07ae32cc5a28ca9221a14b47f6876102e2092c01b803d19420bfc1d48c0d025203743e887cf10a20e4c1c8841f07c6329c04380eb18d9021e01e8ca1185e30340948c4500b602b43d7890b0b6a058a028c03d1942329461782ff008a0ea40198c7f0caa182c2ff81c700a2316c01b8201078a0f5c2068ca3089a32cc0b8818f0ec21fa43f3816f0fa60e4c437841f188a329c3ba80eb03d101460198c7f07aa01162e785cd0caa0114043844c808b0a0c2e7803318fe17249b28c2f194a17342e783a519460114653841f18b608041d68a88808b17342e783a51946329401e8ca1006631fc02283e3050630bc17f83f91926065c0238051181a316c14c8201075a299c1328a56832f30bc01e8ca1006631fc96083b7058232bc6068129005e065a022c045050630ba1dbc2c327a50ebe2e486070bfe145c28c854b22190a0e019916318fd01160198c7f008a303412fc04703b70b049604045818e17342e783a51946329401e803318fe097c649804505520a0c02893a303b50a0e0198c7f055200f46508ca505fe031c62d820114ce295c9d182a5001e48f465742718b92173c9b24045806631fc154804484bf00bc01e8ca1025232942e685cf074a328c0198c7f0b92097c1d791eb1965097e01e8ca1053201d40198c7f0b92181c2ff825f04e244347f685490a3109c665786e7007a328414c805d195213ac04287c718da401c8b6425f806631fc2e486d504be0b0c7a292d719522c548dc8cb284bf00cc63f824d0b9a172c2e4910d1fda3fc480187330e1d065e01e8ca1053201740198c7f0b920a0c41587cb010a137c2758fed1951050626f8fec810f0e8c1f8844a807b00cc63f8319007901160198c7f075a0ebc62d83df196500f60198c7f007a402c01982bb18fd00f60198c7f196600f415d803303b631fa01ec03318fe316c15d8fd3195200f465786d524a64e1c1388c2f078a32946518201168900f662d803318fe0aec7e98ca90baa00f460686070c1617fc38084eb0a2e01140f4808712ce30ba043c5c916a2194c32680c7010e2fbc2ab815d070d021e0698ab6808b181c2ff803d0e02145c6068ca909d6194c2e4864d134a31b40a8815d185e32ac2ab853117dd00f60198c7f007a1b6c15e403d80660c6463f40338066011462d403398da00cc01e82c702ae0e1201ec03303ca05046228087196600f41db8caf04be095465081970542010c0a58d1d102e401c2378c93056a495a237c6e7278505060438cb3076e32bc47e803304aa097c0a082c7070905060a08137032f1e5c192409f80924d42043c09f04be0bb401e83b7195e1b1c1de8261103e1db40198087094232a412d84e7195605646364087813e021c019409f84be0bb401e83b7195e1b1c1de8261102e401c01981971952027c64984a1058e11ba250c3b7195e00cc02485c919421b6426385030eae32aa237c3b7195e1b9c14b846f188a4f0c1c28ca088df00cc02484a0813f00cc02482b500ce1dd404f419784be0bb401e83b7195e1b1c1de8261103e1db440e87e7102e401c01982550b9a17242e785d50a66096c4f384df032e0a4416382b51942324c37393c3188a11bc87d8043185e03340ca800702e20a0c65183e307460f0c192446f80660ad416383b704aa254463641978a5a17240cb89e6876f00cc12f82ed0b920b348fd8ca900821b34237804518b60edc25a8cb30baa279c1de8261103e1db43df853304b614b426f8197814e385c0e38197019a45ec61744b587a63d12022c033008a410a1dbc46f00660b341db8cab0a1a1dd405343b780660b341db8ca10a523a02250c775257d0ede2bf825f05da00cc2e491fb195201043668ca5076e098440f876d08de194c326831d185e155c1008531136e168c259446f806611bc2e491fb195231b412a825f0066128462d8c2f02360104176815902ae04fc6558325188a14c43cb80ad196603647ec8532894317242e781e1267111be83c8032810f055c636403388de32ac60684a1188a049402d8033096a137c04392431a39021e0438c0d0c120a5464989710f4112d604384b5253e3282250c4b51942128404384b50bbe3282237c087096a32841648385096a43a46504087981a32bc04384ed23b632aa043ccaf08de32ac04391d088df130c60684b51942097c09591d4810f32bc261811b181a00cc1518d1d103e1f2c23785c1188a016c0438c6d038e090a2e0ccaf0986046c23786070bfe15b48be85c10a92145a261cc0d00660a8c68e881f0f963f6c25a8ca108de097c176874919561d1c65884c3010a016c02e8c4519260abc2fd44c3981a137c2618c2f13da14b406c80ad188a05248a149ed89be43a42e1474989da021402d805d188a324c15785fb0e9232c225ac4b5195627b4740c751196127b625a8cab13da1d5c65749ed981a12d4655812f00660a7c68e881f0f961724376914b049e0054649805d010a137c2748e811951) (ReplayFast.packedGroup 6 0x1c8c1a885cd0b9626b4484832504c609b48cb86bf1356331437c829b1929011608d811f188e31c41119046801b00dc17980af001a207c7ed804510de036c06a8c470a5a046c0968129198630442b685bd0a1a1d54662404585e600dc057800d103e3f6c2e486070bfe01140288cc3025a0364296935125b2005402491970a31014602285490e461b6423b873a808b0bcc1e78c83006e0ea466086cd04c2205c40f876d0f9601141e98cc8808b129c63880370b92175429980cd0a62279c6618159028e3044623829f267a060c5aa4003808a0f3c0228003000e0bcc05780c5198e317465e8c95007a00dc1008831106a209c7ed91f1278e21bc6088c710236311c0318050818b0f14022c003000e0bcc1688351018e0ea402283c3226d011617980af198e3254641803d05260312001c2550006001c17980af075200dc02283c507920f0c6698c8519aa00f43659238808b0bcc0578cc7197a00f44188fd1001b0ea41e783d3190601146644003800e0bcc057800d093a095401b82010006331c65f8c71007a20d47ed93c710de04a46238c1103ca0a12001c201006e1274228827905e60b441a880c707520b7c66c82ab18f2100c20e83c507920c946478ce314d21b2c1f3800310c2314444382232652290216fc20108a20bcc1688351018e0cb41e2832514c9095600382f3015e0ea462e8c65007a0f141e4883118ae319c7e89232808b1b2c130400d800e0114379800d18ca1d2c631400d875222fc12a841d055600343a58cc485b30fe491542ab8b9a173c1ae4255840200dc22882f3015e0b441d4865508ce095446a886910ce21b42268395065a0cac7e88feb1fb6314416f93c724561a44094826118460aac64740458caa114400382d10752011416c841d089a0e5446a832d06560a3c0358c5085b30ea445f85cd0b9e0b64196835d998e4af466c42d98402114417980af05a20d44063800d198e00f441a8fdb278e04a46088a65031e0c92022c2f3015e3194196803d1fd6211c022800718ba0bcc1ca828f051201ac14888ed187901160038c5d001b17342e783f3074d001e00684230caa031c22882d10712113412a82f306a2001c62c824f0a961be402285cd0b9617a49fc826d169101162a5800d08460bcc057865508a20b441c4844d04aa001c62c835d05b220d43ed849d008a31822a5c00d0846195422882d10712113412a838f8e9e31921aec32d065631941db8c3c84ab114417980af05a20d4406383a9040229ac192826314b209541ae835b278e0e36917846684ab0bcc05782d911aa20d41b89216800f19541688389001a114422680c708460bcc057835107520c9c16c88351fb6001c10088d5278e29ac1b8832504c62962003c3a905e6003421180af064e0b644188851104e001c1f2825518c10a16111813f047509561d4800d08460c9c17980af05b220c44288827000e0f8c0638255023604a408f8c05187a31540f28fdc800f0e341c780070d2e0a1212ac423064e0b6441a87db0caa0b441c48451089a095461e805f01fe083c24d42558caa0b441c48451089a108c1a885cb0b9e2cac4a689cd09360c941358cfa808b02bc13786f907f20ad41db828f0936301461e8059041e04a419580fe801b003412a82d106a2031c2a583250089152e17984c388ee0df225ac6f9051d12862e685cb1695063e1559226801b0bcc057818f0942003438f803d106220d47ed82f3015e09241d485c9079e0f5c1548c5f19aa00dc0b884b5199a443429680d90a9204b466744b58ec2214425386c90f7a234c37188dc801b003421483cf0552332c1378cd28943063c0068429190e25c4194c7551919063e304818f18fa32143cf832705e61d54646919708ee251213fc29b1919063e0068429083a0bcc05783a9079e0f5c62f8c9719aa05c4193818f07c6102c1c887bb105220cc01e91cb19a61a54294827f053633420c7c3cf192e0c9c66582f3015e0ca401e8831106a209c3ed91f1063e31cc02382c103ca063c624849b023e017ca134329849a334c0edd1970eaa3342006c2f3015e00340ed8329079e0f5c62f8c9719aa0c9c225c821203e0b62194cc7d190a315c19383d305b2324441888511041076e17980af0752095401c832902e2076a006c00d05e602bc1d481db006e05c4194844b190a20c41e9885110423242225d15b18820edc01e8c8e876f1be49ad900e86531f5434982de83b70bcc05783a918be315c1e9803918ce1b2c13088171fd6076c01e8c64801b00341e78c5e801b0bcc0578249006e05c400688550f7620cc16f82d90d360ca43de8059276a0f3c1fc8cca801b05c401b82f3015e09241d4839311761a7434c82df1062003415483e300b20a1a18fc3cf18250a0e135837c84cb0c7c1be41db9fd605bc16f82d922b61a64193838f07260f8c0b88c3d041a3162022c2f306f900f61969212806700cc63f803d008e01141e781da80a3011c16093ca807b01140198c7f007a00cc63f8045079e0b0c18f9030807b0c7c657803318fe01141e786070bfe3fc428b8797201a32cc62d8c0d006631fc02283cf1fe232a4275803d19420a942e485d528a62c945a8887f0552401c5e98c9306aa21f2022c03318fe01141ea8c5b00a20114652803318fe19542e4832112ce1d7c65483c507ae0b041618ca3089a32cc6068caf075e))) (q (q (ReplayFast.packedGroup 6 0x130a0a0c6ab201d040e028810281ab014402282fd01a901461e7864d244100e6001803300a2095401c82930207011406ac74f191d014617f82ed00720a641498291000600cc2e480d9000e315c0a08c0900a20f0c1e98c83192247ec64480d511bd03668eb831e807300e406c810305fe0f3c64b410381b2000c12a803281b300e414885c918fa0bf4150829f193e302c8fd8c9b01b214c49688c9c81b30ea463e8c59006e1b34130881f0eda12cc036c4df0e3500e6001803300721bcc12885cd0b9601b206ac52d0e4e0c443dc403986d203640c1810301aa00dc14880450752063c1508c7707860f4c0f28cc5007233840b8881702de0e441f18418831f060c1488c69031e0fe430487a4831f079420c410381b203541d4805102061bcc0cb820103060a440c79224832f32141508cd0831f0f8c0cb83f307f2320c0c78c86832f0f8c15083f307f2331466b818f883e12740cb418383060a8414f8c20830730241528c8c8207036406a8291008a489c14481030402063c1fc8182831f12740ed818f191d076e14f8c23031f0cdc53d4103820632120c1cc87053e3052081c29f18250366001803301b203fe12885cd0b961c9c36d86be81b3035414880030066172437980d9054a0f5c1e78ce119a20bfc100830f1fa629bc2ea8cda81b3035414880030066036418f82ff04020f5c612830f0b923f4c53785d5182d0366148800300661a8407f40d58522000c01980d501b21a843798c63054a301407fc047061e09ca06cc0030066035412885cd0b96063c60282a518c61b5439386be81ab09442e685cb18ae0a8463186f300db1c9c081404580da011462b80d505220a4c14f8c591262301206ac003006601b4003804518ae0bf407f8c3d0e7a09441d4860904b2205c40f8819200e1f647ed884901b2316437c80d5030611c417084a107c24ee43d040ff875201b40228c57000e0bf41db8c590526096440e8335000600cc930920908e2317c20e84a308d101160018033008a03fc1289261241211c40ed40ff808a08040368003006609449309209232e001c176841d076e03fc0a083a908da21a47e883e906510506149827e81ff0ea407f8c7d04b2207419a84a308cd03fe14885fb04d50116036804508a20bfc10080ff02820a441258c4118860a7c37c92271805092e0368007000600cc43787d11fa20a4412891970496128437c826b98fa0a8464f424b87520f8401c8c7d07e648c20a0c0ff05fe11440368007000600cc3958251075217342e5814110de1f443e98fd1066a0fa463e86f903061afc20e86d708ce0f8424e8061190d0506228872b04a20ea42e685cb1882310c12c86f90306207435f841d066a1b5c23383e1093a018462540ff800600cc12891970e7a01b400382ff000600cc12880ff05260ea412c88191092207c7ed8817200e1f6406c8c4f0d8e0ea4251855481ff0bfc620886f0fa2209c8cb8c8d053611ba022c06d000e000c0198045028203fc1888c8481ff0bb439e83a90526096440b881f1032401c3ec8fdb109203641888c4881b302b408f833100be4f0c43780d911da09f407f81010dd63dec28e858521ea157a0a0c04500da001c0018033062205020c1c6f91f060064906828a82830bb43958251075217342e58c85192e1be48cb86bf0942334401c86d907c2335440f8ccd07e61db4a298289056a304a022c06d000600cc02280d5123e31f206ac6f921ca150c00c932a808b01b4003800300660944022829305360352022c251008a247c06ad197191901161d486e701aa0f0c1e980451882311c62982fd04b2205c0b78140808b011437393c3104a2064427898d190632440a0c821083a46da06acc8518920bf412c82db278501b600180330e56094406a83c507ae0f3c036818304f232f466a8c5f19a2325c1258171006e0a6c3738141189202b4198805f2786209442787b3104224fc20e8263236d050601b82510e56035466885cb0b92173c05e9261241209ac20e802b104201640318855063e1db43e5812928a602140a08ccc84f3000c019826d85fe0956187837c83070aa4137406d879e0f5c1e280030066094439580d507521954304860b0892482412a840903060bfc0368c9918b23254621849d006e080420f838d10dd01b617f8655089201b41368c5d061e107c1f28b3680db312c66b806d05364c44237426d840209b4623841f07ca2a4a136c32f093a080401b82ff10de1f4c7ed83351096119c476841f053633120c1ccbd19aa317c6688ccb1892060c64b42558e5609442e685cb0df21afc13691b6830705c41f2829b08de3f9c1c840d58b9a172c37686d50d7d01b66658c6100da312a062c20108cd014617e82ff190900e699982610d963382003c039006e315a001c0030786001a006c5c90c0e17fc00640458d8e1b0c648400da6a24b640248518800f000c17980c706fa0b441a883c50649000e001800705e60b441a880c718ba00340228cc306fa0c9412691970eae3312022c00707523174001800d197a22fc65f8201006e0bcc05780c7008a4f1c3e88fd718ba0b4402880c50b6a14b42a48cc10a66332436b80d5198a4204608815918e103563768710818b0b441a880c5198a465c1268325259903167e883a9018a4ccc64140c58e4617342e5824d0db64e6435f86f9192a0c9c14d8a5480a3) (ReplayFast.packedGroup 6 0x1a2c8b48bfd099a1cf42bf8fe5109125fe4148999132e22941f687b70cda2c0c0f68f6f090a20445f688a710e62dfc1b19419094a0df422884610f362e6c39887370e721de481f88490f3e4bac59c8bfc929b07dc33684970f4211b43d186030c121e2c8ba90c0914b0fb445288d58f5228f2452c3ed10522ed44528c1b1795229645290a11605229622b84811b1e2fb44398fcf16fd22764248f8f17e520a63d483ec8f6f0fb4279c84f0f5230021f6ca2d17d220a45d489310cda13cc42483ed08da2bdc0f6889d13ce08ec3db908717a5227633690bd17a61c0c44e880f26ea2dca44ec629112e4094934915312fd0fb6279884917d224c44148ba9145a2efc0f783ed13ce1edc4a68bd28f6f1c0c8a087f50f8a200447f909b24d2114453943ed977e21243368be90f0a06cc31490bd17a64d8c381889d046e221444191710d262f842ff860508f62dcc39e8677099a341488a8f830a56229432c90270f6e08941f68c4d067a32b244ecbe915ee43b446a880d101e200444b890924d20df43b584771aad13ce5f4893110522ea45168f8f17a64d8c38184f30e7217a444e89e7228201f42d180cb06de41aa44eca2d0c52227457b8b7326ea123c407943d112e09e4934897fa8622e42279cbe91f1e2f4c381866d175218a45df897f13ce450403e85a30fe61fe45f68fb721da20f42798af717c2132c2d485211f5e1a2c66f821b0cb125fe2db9169280608dc4bec60312bb126c3d0494d93ce19b49798be116e6251e1b28562928b1cf4349493197d21e9c5f34829945a213c5f387fd1836428497a847b16e62efc57b8931128a279c414825910912516924880d100206c439e866d12fe25f485e8bd3268a2f842d887430e82500c30089471092199c484905106fa25145c849478e723ebc2f480f306b24e0a4a2c477262a355a44ec2371eee181481744bb8b4e134c25d8b38905328b44f3820f047641945e9882916e5190697590f50c8120f6314807d20a520de069845d05a60d641818837107a218c44e91191175190e06686670a3a4a24321482781ee209c961493f891e3f1a358c6b10d6e1d12498c1ed03de2bb248fd2ab0b7d242e327879a921307bc9b548fd8e720df2476c0f9099a163489448df8b461334a0e88a51156223c3f284f30eaa04ca46ed06f0269235657b8b911b362fa2469c8631f0922fe0f7945c9177122481c488781fa431243ec57d003d21be0d88487225d21b606f909e90d30b3c1e7922c90a74f5c9fe48518196080a427c7ad0f4e2fa21c0c31d0701212e4ae8f76909321245ed446d83ee125c87c846d0f45194e04c865290931ea45fc484788c23b82419c1ed030e504a414c5a301ee4e14413cfc121b12096061927c850b030c32c4279850a09e4500481d821614843fb481b8ee646c23e9c65108991f4675387d305ea1f423e9c7d31dd520661de8f2e900f362c6ce47f7801e006407747ef9bc63b641958ecc86733c8419c8de88fd33c546da82f91e6d1f9e7998db105f23c423edc2f305fe3c7a3eac05d0a62480a3e9cea705e23b6a3e8cf1d05de3cd23e7c7bb0f9e0bd417d8e7a8f9f396c1788e588f77397c73f82ef1d1d0ba605b82e88f731de420b47b38cc63fea3d7c62926b11e9633887770f351dd65e58aa512f628923b9c021002603ba3b6c3311df51d262e4918c8e671ab43c7929c8dd7006c00781ac86a72d4c1a946cb8c5e1b2a371c69727b51b4e2cb84b10a711b4617193d1018208a2365c67123591b1e33885ec8d3b365c1798ed48d37008400980e68d33231c85c46978022412a2cac4b10b2a441a34ac351025e048c6b14179803605e48964693873a220a348c61720e5158e39f85628d0f03ec94742df928e390416f84211cf9194e31a90ae8c3f06243fb903a8093195c32880e30b5604342ab804902c1172e0668807113a43ac84d45c181ee03ec2aac7a91601152e856894288a7152c23084531549152e5488457171113869f98ae908fa2bba261c2e70e5a0b940fd8658893b07b4786447195b233d42388489091e2baa238d39515cd11be05c87ee88db182482f44698ce24bb2214cec51f7e002a201c461031a420c1f4cf9d22bd0f9624b8da287c33a5468981291b010f2636d8319057a152418c8fed1fa60afc28c42dd8e3e0cfc16e43b78d4248fa1d3c0af052a0bdc77c439585ee31a21c8c02f10350e3e12893b924b50cd619a838d96ea1ea45c0435d8cda1a1a113c3fb0c2501a60348226866f1b5415f8712866b1e9c3d68b76865319cc2ab4325a2ce138430b861d147d0c7e80a871a85bf390474e42dba242003c8c342ab8ffe17d4a02428b83de214c6b7403980723492142c18d030e28b213fc01121cd09f60ef83b884f3062c556426b8da61b447f042618c3e16848394259891a3f1a125c07f0fc108c607b8772807300e4784422d811207a20edc56b09b9065e0c38e3b085238a20c7d0bd0475060e19e83451e15040e19280d591ee0df2062c6db045902ae1b18ad480a3070c11840459a6a0a7479b403985463b0a003c7071d59000e0c180450006128c0cb4003808a0e3c1d4803900a2001c06a810304b2207419a804500061074062819680070ea40018033008a00e406a8051000e040c12c8727103e3f6c7dc82eb0156063c08f93c7032f1d3c669418f808a1d3c628418381aa)) (q (ReplayFast.packedGroup 6 0x277a055c36306ee274a028c431064a28740c68869144a115c0f780ab00a242845068a2d0ed619b46ab818f08f228d439c8403146d0c96218886901561e340288325141a19b41cb818f146a1e7c50c8a2503de248449184f914722ce43a1877d1aae1b6418887371682285451b82d30b2e034c2588f251d0651546d044f981fa13342c59128886302ac218886908a6428427c87ff10022fb443a885915be183c7e744318c3a02ac3c680510cca0c94434866d072e1ff43cf8b31031e11ec39e8775101613e449d8aef15be2bf43ff81ef0bb2218c45084b115fe1ce45a0837d0e8610c4580864525051dd602885d108a2115c6ab8aef0ed62164475877490d3306c0554859a0d221bc5b5460f95be11fc57744f983121994836820703da2bba192d0a10157105c0558a2100a20c9451284f9141a28ec336818f146a126c50c87a122e24d14301823b147216c4a0144f9815628841928a2508fa115c0f78921124601443328a1909f2269c3078a372136167c40288370fc628547be847701f6355c51c877d0ef22ce4452460f8cca014427c89a70cda3e3c51a860f147214842d491751f861a2c30090ee8c1f0d8c22b873f01f627b227cc66d046e22147d9916909f21a2c51c8a35146e228c2bf851d0962222429a44f98cda08dc4428fb322d21a4c51c8a35268e28da192c0ab1442248449180510cca25345068f7b101a20447d088a7143219b49fa818f0ed61de451a8ffb146e2d043c5879f0e8628e418dc58b110d02ae02880ab063645742708859101613e218dc0ab00a2510c5748b67064a21bc228880d1f42355c3b5897a81570144307885910d202ac5d081ef11d219b43b5879b063637ec11b888522d24c14349486980a2183c42c80ab17422d9c0f7906d06c623a4402876b1076355c23b8311167a0b4c73d8303046e032c4ed40ab831218740d99161224a40945b58877015521662288457174229cc472460f929a014227cd12515dd0c96243880a80a30144533832508f62d5c12d43258ffa01441e18a6710b2096e3d68b0480a3428427c83251836014420b41c185ce00441394051892e1e8c028849703ee070420c886912324fc42e8825b0126183c7d4878b0f41183e08690552306183c0ac89a523c2464248cc49703ee2522028c051109b428420b405180a2213459f84f9119a29ac0a28242909b014419284f90932070c164871b070a2b54086918f200913e652a83c3288a299a1e1c7ad176d0cc623f847d16cd0c964258243028a29ba028c051160e14a4028c2c300a2090c2e8832506622cfc46683c314aa115c4268e991d1e0cd448c80f309f239b419f847712a5246674c8dd91baa0d143798e7b051e178495a92aa909b26840c4906d100640948b089ca878701441218331119a007c1e1884d06230c4438c484d848611dc3cf88c106fa18243c38d7707b62134073801516810f0e1988b3f00a2090c46689c508ae0f0c4b88919066927165d08a2517922f340d9858f1a410f0e3d18331a1420144534825b066248242b88243041a0f0c11289c508ee46cc1be933b0065271652a84571d1e39fc738832706690f0e376805114d2096c198920925de1b3c2b68573138a424c1e983c3235642dc25482e5167127162e8909323561d7c081433180a229a412d86ed0486271436792ef1f2a23ec23b8a5508ae3774747833512e20cc473849c580a2090c4e2425b8486212a082cea91c12096c7584051820a1c6c581810d200a195c58a849900a12c56082841895ab1bb456a4b03820a2c0c583cb3f083129ae535901096071bb40828ad5a3324062082c2e5020a2b540868f9316864bba172c7ad1335041600f82e505861b3c56a88a5020a1b3c0e98b3f09f20df42318b030f321e7c3d18609207e08947fe4b0391ee0cd409c891885cb007c1728ad50d9e2292172c6cf15aa2c0c393903f20220b92581cad50d9e1e8c1be846316061e7c3cc8609207e3ff410e89711baa0cd2581c33506aa2bb66f5901d1e1d2b6624b87a295ab1744534810d15aa093c00a802704a224844aa81a903120d8c5324ad594d204343a086ed25de1b3c8028f950c9e12b447d931508ee1e6a537d0f914d7125c308905494d31bb48874a678f5a28fa532cdd31c4e0cf47104a57892e07dc2274a558f5a2f32321c5870c8523e67368e97053a3432155c1ed21060aac47c46b38d5a1aca520c31b06f928f632a822890bf3ed442f8b2e945b07b4332820726aa23424f6d31f2839273623d84a493970d8c4e549b7a15a420a4d6c2d31cf51ace3598744934b04347d649998b6e3e3236fc1b103da062433286df040d265e28e80fd225217e487b498da15a3e5a4bfc0fd215124c6066940087db0fb449884f320c62dfc5818be9090e07b431994030cda15fc9bd89e71f8e347c42488111f1e45d44538bf3110e2ff2279c93109e62fa2498c7a9126124f6084807292630fb4498863324c608d411c8af713ce2dcc49e884904b224fc5df8c1b175124f657b89e716e603dc1b294030b6645d45e99363022a1c0c6f788d58e720e0a452c73121c1227624b893c9053118c1be418f831e421a3dbc2cf079e48821f6c3ed11aa22943db83ed036620a44bf8b7f06c6120c4a68bcb03de115c252887310ea21dc4508801204a26344f38b09213622724c6c66d1f6608dc4428bf30d26) (q (ReplayFast.packedGroup 6 0x2e72409c00707da031c31785c9092e07dc9f8945f21f22b648de83e58ce250ba1e3c00707da068c063433186c62162063c7ad018e0cc451f8b05179a2e041b18d8f08ae12044094331800e0fb460d8311a50e105a063c0c70486001c1f680ab10960cd452a90a1082e1b9423b8dfb062226b41be40c78f5a28fc1e38bcd03de115c5c0836308fe031c5ce8187094a0cc4439863d0cce218c953817f97f61ce45ad40c7818e42845db40c7878e2f345c0847f06c6115c4cd899d000e0fb42e483e3094a1dfc439887510c6200441c83e50dca11dc5ad88bb05a62424830842b06062fec0c08389018e1b1c0bf846b0a9210640fa821d044a022c0b043e5800e0fb4338899b133a1e843d187230c0646921e3c817000e0fb41f18b8106c6120c20b849703ee172433884730cb20f949fe872d06160c4c8c583c71c65221e2428ee090df08e49784869a1ea445242fceb51cc20ecc74f4859902641ea420c47b1ff11dd64508f9e8bd711f4252833110e618f446945db897e17aa2e0c82f12bd158e2bb801e880707b40f78aee87d312c46d8435b819a0fa4101433188ae2632155c8dd117d0a2e3398fe280a316a486540078ac6001c1ad8453066201440f69083100221d414587fd01562732145c00706b6114c2b180511c0e0cc49f989db17420aac3b5882f0ee901461988563031a001c1ad845300a20a2c31986652806418c57789bf03de3e5c1bb87ff1142210497a873d15be216457f84030bb62bf42d685c090b318cc8ba8f8f16021704a0e8afc90830d6c57781ef0ac6001c22984e1136d158e003833113ae0d6c5c481ef08a60a2c028837720c62b8c240823116c10d6e1ad84610662306c2b181ed1c0e420c4ed87ff17da347c5b345638516306c1ad8461031a0cc4028839b137e2ba41bb856315fe0334101880110ea12942418ade8ac70144145839b066226fc165857f06b611840c686330e7245d456b8b010196080c40287e304ba03ec56f435b80a20a2c1cd800715c607b419889d70cca306c5c284851ede20344008943166a1ce4492433180a24aa4145c7ad1082158c230818d06b60cc43328b0513fa2f341458b8090831eb4420435b8f5a0cc400380510cca2e74582818d08c207b484187ff10062fb44588841179a28b45af876b0bea2e042c48bff06b620bc5fd4841800e2e741988b051c0e205e60d8bb686631eb4850856308c206345db833113fa205c5e6843103de0ddc4db481793fa227456c80f30e7a2e041b08483094a21cc43a884110020d3410182d101964ff423a8b5a8663158c00390a1176e01449908b8106622f348da8816905f19cc39c84790f35205e0f784612871176e06694071ef9158e00387ad1739001e028840d000d0d6e8af909d06b62fd2251c7a108f625fa1adc4af0c6a02642d78904800f0144003863324c608d411c835b0ac6128c5d08ae913b6176c3bacbb104b22d9a2edd4030afe45d439c8bb321fa0df2251c00700a2498c11a823906b6128c2b1c66d1662114422b88291aae25bc57789df0e721df43bc88a5178e190c59c8bc88947001c0289263046a0d6c270866d1662199425185db0eea3dec693880d178e263c40088bf0ac51dd63368b310cca24ec5778aff03de033484d88051136158c97c86d30a3a2bf49798b008bb71ce41be85db03da3dec41789428bb70ddc42c8aee8947001c0289263046a0d6c3368b31047218cc3328913137e277c0f68f7b036a20344008209094635942b1c37d08ee355c3be8731207e2572251cf8f22ea27cc4fc934513a50d6e00380510c66500c2bf9263047208d41ad8ae913b607b49d38b671f8e4c345d880cb0e722cf21adc0070cda4fd43be876b06b6014431994030afe498c11c8235102e128c41487390eea158c7bd880d1f42176c066893f0c863c5c5bc92f316f9176e0f687310cca263c4c88b7b114a40fc07b930d167208045fb85db0be244a240bc00708e6014431994030afe498c11c82350cca205c1bb885f0c1e158e33693f50ed62bfc0668adf1e2e2bf497985631601217ea0187390a9e0df406583831b59205e9fa877d06b6244c48a89bf0eea07b47bd837d13a6203440082091aca3e3c8ba872f13e627e481f84f88eeb1ce44898915137e27dc45281ed036a12144e98b3925d227e2307cf7b090a204a2ecc36306e62c422a5c619267d0e6e11a8890869f4cf440b93e6800f1eb40038051176e2c147bd8bed10e60d3c5e68457176e2c14242841121122c9a1a7cbb7000e2c147bd8bed10e62044421880f204e12141cd805106b62e042a584a30bb226744cd827b20b61e0c3cf873d069e03f45ff87371671152e5c0860f176d118e5f6887306da12921cdc37d0f5a001c5db8b051ef612145f6887328322e021adc7792509001e3d6846300a219944cd899d176e2e04241839b179a0d6c0f78457000e27f439c893117f5001e231899b133a0e6c5e6845700a20d6c23b8b81176e19942088007164e060442f439b88ee125c1f287a107364652003c233082242947478b2717ea4a7c003446380a219943d6837d08c62edc5c0877509060d545e681ef10d2152c4fe486986fa0b4c3ba81b904661b4473d841106fd21660f7854a8eeb11cc429460f965e17621adcb8106b61762198c3311742120c5b545d988222c9a218cbb708fa2f32192c9db08fa) (ReplayFast.packedGroup 6 0x12c45ea486b81f62aaa42ec86b10ba29e423e8a7690d72a7453d84891529217623f84831525216642c8a7b06ee26ba42cc36506c626ca42bc59f13d1211e4d18a2700fe283a420c841245203dc07e89e4908326f457a80fb15b920e641c89b901fa26ba41cc0f701f22a0238ec7270bc20bae38e82ea906726cc07c8aaa905f48ec5794817800e26f40668af2818f0bb4063862b0cd2405c869899902a605741768816905b16ac290934f209920a600380cb01a6278a411ceef1b8a0bdc790481791ee468c7f4425b8b92096a0eec1dd1465204e40989c101022782409c07d00f62c621adc18906b51dd60668b1a8e273abc19f8e7e8d8b18a47e244dd8a4216ac08584dc8d1316ac9c990ca870f10441c3466f9a6a04746f5463d89ee184a31dc091269515f6076866f1d9508be25584ad003e348c086857d0f3a08ba307c26b0e2514fe008853e8baf175c89391148bfb034c18145eb80ba3caa2ecc80d0402438a2e0c7311ef21c3c9ee45398baa14e22afc237109514fe291911289e343fc216435586aa3bc2270cf4b2229127e60d841688d31dfc20b41938b0e4c72055c0ab16c500fe01f819288c31b146944457829245f2037c60b00dd10c62c39288885f0c646bf44038cca2cca1eec06b27790f0e02790b083271b240c943bf8b464e120b5d09102d50e9e314894a8623163485142e59ab22b6c091944a84b702e42fe417990460f7425c413583f6148c81a40c79fe24f52003c7a9000d00263158998800f001c1f6817906ee04d40bc80c721a60b9411a81a30622100c229825b0012138480b857f0cd218ac234888715fd096e18882e5034620bc3b580c70c5645d47c78311026a05e486982e5046a068c20184530786002427090170afe0ddc252887310ea21dc5f6885b10c6228442b888f1ef6460457e825b16022b8c1df83e7085610bc2f5863d0c8a0604a00855f085a0e9c3a384af09e10f0e4098aee85cb05e408d80c721a608ec17284310efe434c334862b0b92355c8de8477064b1cec47d8ffd043a1e8a172c0c70bb210c20bcc1350622031c869800902f208e411a81a308a60b920bcc311018e434c004846102f208dc4ef832513ee115c33380ab094a21d44008fb503024d741e141798622031c0bc853f08a505e6063853f018e405c869823b0b6204d451d8669031e0c4400484e10afe127c2e086670c1e3dec42e880d030205e4444842d0a3a12bc29a460f941a2bf47738ae28b832bfc51b8bf110662e5a24fca25178e2e24a1b8aee88c3031c09a8311202e16dc4ef85d908ae275c1e180ab0bd504d618880c7202e15fc86980091742115c0f7846113b60ddc24f8bb1019a426c40287e31efa04d42e08235107117064ed8669144201f45d78b6725e603ec5d9449f801211844ed80c70c560c445d081ef08ae405c2bf90d31f1e45d42ec8baf1766127c11a84e1183e2ba224fcb8513b6288403e8187105a07245b3863b0fe603ec3ba4461862200245d08457018e434c80b8669046e16dc9bd84e10a7e2ba45d88a21286e2e12218c009082d0c46063843108c220a424f831102364a1c2e0873907362492188c43108c2031c869831104724a1c4eb4431818e1a2408d85c10736046c06380ab102e20e430780c7202e15fc334862b00122b7c57f843108d3199c0668469094920e60048bb116ce2ba42188fc6902f046c334862b22ea1ce408a837d1d960e0c0658d5f27522b7c07d8b008b83434c334862b047617042364813890a50aa344c0c721a6002418882390736276c172c0ab05c90c4600483108b8325342e045d9a02e1dfc2a48ec48b9703cc1a644dd90da058a234c87510f220042e5905d0405002600383ed0012031c31590a109ba11a22e0c883133208ea26ec0c713321372234d0a1018e0024234853f107111a68508009018e11a429fc77f1d8a4d740d2866d031e2b4a234c0c700124284315846914322b7c5bd8b610ffa199c4204469818e19b423484dd102e0d8c29f8ae3172e190434285b1173114fe0c384a510e621d45f6880122d62bfc3338c1b0806081a26ec0c70cda08ec34444698cda28dc50688830f1a07b411d8685094645e21e1c9a7030e275a0bcca39030e2e62004c0c70c5600242e0882320c610b4336868522ea14fc31585c90cda306c3c6926f25ea196437b817909ba00640fe4009818e418c1e180c70b82418c0d188390cda211c2ec862b08d2002c21685c90d0a204c963840f070a400c004885903da121c118485995a249bc45e84f72239211e315840f211608e448390749073306c22943c38cda4dec4df891513ee244c4e98c1b0f1a07b425183c313f1205e23d87fc9027255c56f895516f6306c1e18e4916f9176620785d88b83031c31581df11050b964df82e510d508b60dc82331a0a08b223ace7f064e39c2218c483090e2ba21e3c47506f90b964ed8485137d096e58084cd15f905fe25584ad10f9031e1e3800707da031c0d182e528be18bc2e487ad02fe096c19a8817176e49bc97a86f7221e0f0e97a878d037a18bc8de81a30b9241fc59c87770b8105fe00383ed018e068c3d68b9d078e295422b81ef0c5e42841e18431236a0cd41b185eb094a060443988750c72218c40089fd0856426c169817e8c7306e41198638878f0f1c409825b18360f0c19a8817890a07b43d68363108e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x196207fc15711f619cc3cd87230e8615b425084c31341031604981570e720c3c8be89a08127055c3918147012603fc50e409382ae1c8c0498a150206051c47d9261236e03140b28853248d03fe0ab87430126040c1288723028e1cdc4ed85cd0d721e1c3d080ff020e15c41c78795137103fe4fb81628127051c0ab8723143a1b6c1268147066a055c3918743012615c407f86730e720a2c3cd89ab09524c5207fc157066a051c3a180930ae6043436d824d0e4623ec4ed85cd0f0e0b042b081688127093425581630656024c8f9830f01fe19cc41691b6828f055c39181590e8a1bb40a38a151e020b3a0a3c1570e4605643a286ed066a1bd43d084e50656051c4ff8e8e89cb1c8c8f9830f0ce61504173879b13720044378818309c9056619a81570e8616ac2b685af06564bbc8f982cf02b24bbc4f64a1d8e8a286637689de942b040c339873906fa0bf426149fd93fa1e9c9d649fd93d21ea44fe4a0d97d6001c566499ba7821d4c4cd8f068d371a6c0fe493b8eb224ea4ffc7551e120c9c78f49f99ef21d242e68d1682f705ec1cf49f7859a277a2b4c37d057627121a3c569068d26ae7f8832911f525be4d5896e93e73d6c6a284eb1ead27b675687551d1d277e4ef87590ea63cda3b4c7691ef1277e79a87551eb522a669682f71a350d2678f82f71dd9047e1a4811f115109d64a18045008e09d23b6c13f0eda3a3a327c2f31b81158e0038982837f06fc99344ab895612b42b143498c9e35820abc1570e4e09441a480bd03a61e7c3c3878b13b71cdc93643498692055c0bf872704a21e7c81f86cf0e9d275e393825121c122a66f581211e690d260ab82510e4e0c2c903817f13ae4c1c3cf837f066a074c26186030c1a40fc33988a90db20b1c28b85bb0691275e36790e093a71c9c261464f9b5a049c6e043498c9e0d224d7c0192299255e009839e924326bc747411f825a047c6fa42fd990a32d417e8c3492331ae493649139226246479a89211a892466095812d1a69244e6d6892119d9011602289131df9060e48c8cb482af060c0ab874f8e9e3ce43a38f368e9f1d3c3aa8f6092270114489415792ae055a489c9131a4900fe7af8e43007e3d223ddc10301ca1eea0abc9d30306040c0ab89a1027a04e409b93070f3e0b3c06292f50c0618443068a110a261d7c2a9804f23de1b943cd841720424a423ddc7bb06f9274e98381830206268405987a30f3e18344e9872f0e6a0e649c591d9044a04424e9c183020626840ab89d3233e0b3a4e9c6cf0f3e060c08189a1016603b439891af01d1247e30191a0920f09044838e8e8307060c19a464f8ea61d347b040f1923e274c32780f093a71cec392891e93a33afc5a080ec939b321465a82ef0065272e7768dc305ee3c7a285c54f0a1527168ce8d7c82af0bac0ab902d1285268619583349287250c77e91dd1e6d229639b88a4865b0cb457648dd91ba3b6469a82a31e6d254e76c8d351e6644c479984eb1e6d22ee45d89531a6924c6498820c933b26846884713933a1c4a48ac78d16a521c600788708cdf245433749bf816e0c348a349b98cb249f40608f82936f2f7c8bf8b94935f047c6ee49ad8c6a090a4a9c9531e69252e796894b1db10ce619c8e8e935726ac19d8d9f02563c724d5cf53025636f24d3c9cf000e26ba4d0cd7d023a37724cec99d1b8204746fa499d825604946b0499b9bea0cf478e432b86563f524c7c2ed01cd0116022829b0532351a017c05d005d25fe8668242868f34446be812b1d5509e613c8a1a82af25fc01cd02d05d600e40ab8346931b3664692812b1e0d25fe4c682eb205a25fa4c6c98d05d70bac0038b210f4e2c8a4c6d02d007125fe448834692e3274c3d389d092df34b419d8d408e273514676812119f10d264b78f0686870d247ac84ed1a850d061a083428693139c2748d46868f397c73882971d590d160198c49067a325a1a0c3411bca0cec6f44341868e0d0477d43439be23c1419e8f188307060c1a18569068900e601c8349052e0a7468d43499dda351c14a8f08868b1c4c7384343868a0d0c785833b1e410d1678c8f55067e3c121a1c34906863bea0c1c1831e163bec1a28de4830725c40c1833f1bf125c6790834b1bd125be7ae834b1be9257611e8e8e92af0b0c81649558f522a6a337c66f1b59254e0928dea92970ec47184825955e1eae3d38ab085d7298c52d87ab14c1030e061882505d5252686684169287250c149829b1dd9250e76182a11e1124ee78e83271e0d24c660d9208924b27242a1476d9d5a0a6c738432b865637a41938de486570cac3b6492399f20cac6964921825e04a46e04907920e344245dc8bb1a8a049c67c433986723772028c0510c0245d2017c02f010924660018c34922b2454676811f19f1245609181291ac1244e15282991e11241e0978eaa8483088c120490599aa33342ea8c5e8673048c688432d86720cb41958df880cb019c021814f00c9237646e8d1b054a3bb246ec2a1053e351a469c4df0b791bee3cf86fb051d131626f84c4917704bc0918df491631c8c18584c286131cac184913c9123079412146fda21a1b947f8450b82aa0c7407644fb8802184a032c065014613ec28586fc857b1b6c18c82bc910f1b64878487d935627fc03e8a5c84f72eac5ba827b164121e65878b2106be2dd2436cbdd17ce) (ReplayFast.packedGroup 6 0xcb43d48aa506ee428454d8339836611f44e3432d88e62132195cf8f06210c763d48a0686271ea44dd43118f522aea113caa7140226cc5588aab044e291a155c0cb05550c3e4bb800712590ac657b8007149d0a3e4ee8007136109d64de8007135109165788007149109064f08007136908262cf85a3179d056e10482030cca056a113c703062108360f68aea83cf13bc2668a2a838b391c75283bd1cb90706351918882ff343474b82a31cb50596930918282b7503c1f641598366055e0c491bb2075051e3c290aa81eb06cc23e838b1eea0f9c21585f30bee436c0f193091fca03d477c413d87fa089a09ac38307b5043e3c28f7281ff049c0968ce481e304ac6af40bd87da2ab2051c9eb17ae16645ef404189be1c5a01cc6cf11f61bb49c4910e8033010400c80390bf602f201cc039055e006201cc019008200e42fd80a280730064020806b007203c496790a1041a1bea078c041007204f407f4039808200e40818fb900324ec40358737183624c44eb86af051d020e1a189f28083006402080830562382c05e4083803201040338083244e488c37c874e8107006415a80418082020c4fe80f107020104041801924be27f408782ea81e30e14337408380320abc09a80410032093c07887230df21d144fe8407067222ec2a780830ad6051ca2a40f1916a010400c824f02fe0cb40788970828f276c2e68787135a184a09ac019055e010433789fc81ff03fc4ef411f87fe13ea087c66f12ce2372083cf7913a103c645d88a50a9e03c207fc2b70031020e2a785c28083020c0208019017b24543cf40b38e4e0c3c36d81c08147497c3a7408380320104918878d04de1e82020c019055e0102038cde905ee378a02cc8a919d9011668d8d03076234f201ac03508c1010602080450031010600c86f90e46093c2038745056a010445a892502be058c39b85af0ace15ac05189db207e173404790cd0ca227e2020c019056a0aa415b87230df21d14148824f02060cd405180410f421e343c3828f13b62d043fb40418032093c39186f90146040c203811b0f3a0fe425a801b00b201c426e87f70fde040c00c86f90e46093c17689db0b9a1e94309875f24f2254c02082451246207c89887cb09be020c0e3863681471a9c48c4045856e1d3a01cc2a90033006402283850032011401c831906fd02562cd869080c7158c49740458032055c3918095205a0bac4a180450db6011c13a82730dca1ce4187910d134245f403192bf014618d47258510812b006481682eb008a1db400c902d05d6250c36d8045008e09cc18789a0811f17344dc87a08033023c00c831d012a04ec1c14095811e006418e8095029a0e0a04ac08f00320c741c18157011e00641848151016614b42a98095017902ce0ab850b063a0c247e5899b066900fe0aa83828033023c0ab8019240e00fc1c1873908ae0b1c059403f811e0064903837b028a15a200cc08f058e00fc047801907060c2c04a87131336269a01fc08f058e055c047801907061ce42df856b06160cd44fe8341068a26743ce897e8033023c16380190956023c1bd809502ae1c8c07f825121ca46dc396801101821d2401f86730e6a04d48898fc30dee146201fc08f06f603fc396815721ca03043a491b710a6004400c81610236025414888fb260a47cc9a886d70aee183411e87a1038e077c21f83b9020e1d4c01f8f56820f3d6c7848dc31c8a351c7ac87d51ec503fe19a8019012a266a00cc1570032023c1bd93050ce6057407f8c73116103fe04a808f02b605740ab837b00324c142968549017b37747568e7f1ce234447548021867a307200cc08f02ba056c1bd80950522055c2d5856b0b5e23ec28286d90dae1e6c328833500320d048db89c908924b1407f4019812a0df40ab88fb0db61b5c3cd86710c9a1b64148879d138a43948db89c90032008442980bd08221a5c07fcead1ce234447548eb11c121b9c89d40bd8c6e0712059c33513fa26341a3896e812b0b24047409393121e9c4c1408f82ae025450c809513be02cc339808f0e720df40ab8723012622d44e680b9073202543a280bd01fe4bbc19a89fd06ca3bf4787833b1e621e74034822520fe043c31a890681ff04e43dd40bd82ae1c8c3a28f9525dd02ce04a89df02ae1c8c3a2808f01fe025405e92ef066a22d42b981070166247c3d040b38ae602cc3ce806904824acc0f3875f2355041e7388e8f064e39fa05ec0bd011d03fe04a89df02ae1c8c3a2808f116a024c04a82910d9e3f2c17680e1066a0cac09c8137021a15cc97784df01fe071c208840f0c6a46ac98b91ef0f4a42d43cd83a3204224ec77e8d351db2252c2f540ff88ea2572062c0070f521eb45664093849a1b6c8b180930ce61e6c3bc926c812b023c2a78157012a45f405ec8b5134102560ab8723011e153c049813d029e0b3c7e583131341024e9cc9162811f055c0478a19012a040c1288157011e024c062920924c202f40ab872313fa276c489878721f2043a062c08f0126047c4fe40958586277c047c09302ae1c8c0628103142a09442df917d0b861d0c2b389fd0cde45bc04a808f01fe1e6c36b84a111f61c7432c89db0d72402207fc9fd0cde1e5444889211b5a371c05540c58126055c391824d0db6031447d86730a8203fc00f903f0f42139419a89fd06560d9408a8cb5044a)) (q (ReplayFast.packedGroup 6 0x6cc06786290cee14744b292f9112a226444f8889074e409441f88e30aba171c0e681e306060c143ad8079030a0d3a0a3c23508ee03ac07683250626051c18e43258cda172431591bd0649051e23b837d06d642842398451028e25540d9885d138e0c420a3c47706fa0dac1ff80cf214211cc2288631280615fc42e8383094a21d43cb83d10f5222246dc8d690a722b2a07cc62b0efe03e2099c0fb0b0e171c3f987f910b622843f1814722560ccc09943ff81d62b0c3d48aa88417199c069820a87fb22cc323853686af032c1ab407b80f621f403f8a0286af0d5c6bc43e7800e2e3c7248ae087b7001c5138a23117e429c369438f8a3a13342c088b9112a14d21c0c1e5183101ee0e3807b10f90d1e0f7834684f31744003818904f10d5625883478312100c7ce9110868b133448142d795522a2c5568a4726f22802113c0cd0da5062e57093c90561055e4248b8d093a2bca07cd1bd085103ae07c8007031619ac075937b13d603e4003818b01d618cc8ba8be501f2055c003866b01d618cc342857f08a20d1416b415781f2001c0c5866b01d6179457d40f983162ac40c580eb0cd64dec4dd818b01d618cc8ba8ac902ae0d1c0c580f91f1e2aec552832b1509055e0c5866b01d64dec4dd818b01d618cc8ba8ac918360d1c0c5866b01d618cc342857f08a2055c1bb8873044e2a6a1a3c18b01d619ac2f28a52831703ac31991750cd617949bd8f8f0316001c9b1834704821c0c39c85e9134e04541c1884106b237ba1a3c38103160d1c33580eb0c661a142bf917526f63e3c228800703da4d8c39c85e901960dbc1a28b8f17a23c34381835507d90e060c5834703da001c33580eb0c661a142bf917526f63e3c228847708e6068c2f483ed0b8a186c1c0824113ca0a3c266811713b21e3427c89a6822f19e40da8785022e43b21c0c1a307da19940f6800706de032c1a2815b177a2f443ff82ab17da01fc8768b1d081e2e9a1a3c18b000e03ac319866b0bca4dec7c78451048a1c0c9b1834715c2001c4de87390bd20dbc06593c915ee0d5676583831b690d1e07586330cd63e3c2f282450316001c9bd89bd0d0a15fc23b8473034617a457582b106de1994155807f08222b3a1a2c0f903da032c3ef825c831719ac07586330d0a15fc8ba85e526f63e3c3d489b3148e2a9c555883303162a543c68c1b11da07260f88a9c831713343128679036a1e1427a890082af4e74846937081d703ac0ab8a07000e28c20abc0eb02ae45a411b85b7202e11440e4818b000e0fb45048343893a286a0e4c0eb02ae26643019169046e3e3c239818b000e282451381ed0f421cd424d879f123624741cb8b39142e13e4515418b81d61ea450040eb82ae266430a9169046e16dc80b845101d60cb40c581c9000e19940c48fab15f507264cc861522d208dc5488ab114a61ca49f58aa5204a1ce443b837d18362a149d39416831726643019169046e114423b847306fa062c003866503122bec50988f2831745a411b8ab1154a294c6c7848108c503ae0ab9169046e16dc80b845101d6062c1f68343183607221a1c665000e1b7c5708ae70ee2073e0d990f2831703ac0c581c98e7211e20c5c1570b6e405c07589990c0617fc8b482370cd63e3c39c837d039202f45458a47154e062c3b886790362073c3c2934c8393114460d87a108f610dc82681c906864d8454b8a8306aa2b121a1ca8714ea0d5454641c9a2e6091452182b1148a072452640eb82ae266430185ff22d208dc2db90170cd63e3c228847708e60df4075800707da19940c4879f0f422cc439a8d3f08f64d8c405824515d624dc0f78703040e200c8128d4f15ce0e5c59c8add15ea0b4c2c58f2881d7055c23991691332180c30082371f1e1ea44958a9d124e291c55381f10f3e1e8439a834315563ebc59c839701d50d0e27c8a7a865b0fb4565432b863643d46dd4227890a12920e4c7850cee4ffa0abc66b02ae16a48ba868b1ed218043018faf04461e820abcf8f044e001c0ab82cb047615fc44186030392268c5138a2b141213340f692ac8393089c00381570476434c05e88830c2a3e3c22891710d2611ec39e880b137a2bd4578807d1082237a0abc227000e3e3c0ab8a31144e1c0c8509363082e001c51589a308ee17a41b780cb142e0e0c6da80fb05b637ba0abc227000e3e3c0ab824113d6189c85089d90366072405e832d134e0a3c24494351f8a27520e4c007214227643c281b313ca133433b86270925055e1138007068a42840ab81c90179055e0038bad08a2055a0e4c0071f1e2f5c03e85a308a207245ca8343167507260e4863f000e11cc23b832b17850d16113800721420d141a380bd07022e9c8a08785129a2dc43f99433177a122442d8f73171d0e062d18007107a224c3e287e52282160c5b24347800e11441a38157174d0d1e2e285a3000e114433b84cd107a222c44683a710023e849be8ff703de2e0c2398b9e868b428411380071f1e11445d181b302ae02f41968b6d17721224a1986c51715055e0d9800702ae0d0e06582d6865717a41b782aa8393001c228847726ba17a40c080cb03923e9c0ad42279f1e0cac5558aa7140226cc55882270b1a20f403e88930f8a42842e38a9486570c741958f8f06260b2c2bf823b0f522aec5648a5300fa0ddc4a28b2c86570c7418984510656) (ReplayFast.packedGroup 6 0x15fc336937b000e1e343fe92f524de11ec39e84cb0ad61bdc2de88410e8a13dc7d1842d03d606040e88667040e1ffc5f688a10b223f9457a41d193c62bcc9568bd8831703e431980790cda4dec07a80eb08a2418ca018157000e2e344ea83e702b716b40acc79712bd055e00383ed02b207b40878f0d02ae275484d83e7100a16b444d8227171505660038afb102e062a07cc66d00f203d4075845101f242f40ac901721a616c411b8417000e1e3460d87fd25ea11ec39e815b03a2199c0f38ff915d609142708af483cf001c5118a091456285c0f784a283a3001c5148bdf0f5e2bca0adc007171a2b845ae8b8f03da128a0acc66d217a0fb44268231169e105c13c8c1b0ffa11ec0ac8771000e23448e7820c82b3001c570880b143503e607a8079000e03ac22880f90476434c8b883ed08f60564118880b068503e642680f580f2001c075845101ea19b4239847706fa2f7c5e1815b03de4dec85e8a3101f22f5c1aa83ec82b711dc1be847301ea01e400380eb08a22f7c4f5810f1786167c57d90a1175a20dc5bb410f83da001c5ef89eb019a167c84d88050fc64b0c5bb40f580f2043c03c80f503da001c07584510cca0744319866d08ee500c9bd837d0afe20a40ad88050fc6226c0f386d30a76147410192f313c24abc5b6420393ca4abc5b841e793c64b0c5b741d18c36174403c80f5041e001c075845103a219b423b818f06fa4d8c10180d30dbe289c2cb84b10e061b4c18e88990b62223c0f34203800e1b7c51441d180f2199407a820f000e03ac228823b0cda11cc23b9171210e0df423d8829101628a41ed89a281eb01e407a810fa8660fb207ac0f5255203ac03c800701ea043c57985d108a22824336847308ee063c575837d105e0d1a087c237110a074207ac0790cca001c075810f15e609d4336847308ee2bac1be88bf100a226c11392f9048a147407a415984ea001c579823b14120d6c8828244821f418c03c800701d6114423b90a106fa20a408789a302b22762087c47706fa4284239866d062201e4003845104064bcc087820a840711dc1be90a108e60c4403c80070406082e50f8a171446167c41b420381d601e423b837d105211cc33284510312043c1018631100a500c44d857f168e4cdc4019025000e06246a78ba70a3a082a188c079000e03ac2288a2908ee42841be8ba51052056216bc1ed000e392484d8ba716e24adc3ff4157800e055a118c00715f61b7c518410f800e0d6c5dc8ba303de06cc30f40f5a5e62bd2076c6a10f2501e6076866d26f601e407580f5021e2ac454e84170cda42f4553937b140242845238a7b03624d1455585b1202e0b5a087c0f501da01e4228810f0cda051e9bd8416821f19b49bd90a10ffa11ec0a387a9140e2a9454281f1066103d6076866d26f601e424f40ed821e26ec0878ab108a203ac03c810f01da0f1c07a8a53154a0ddc0f8848104622a1207ac9bb06222b0c5588a9120c619b45528a070b3e0ddc23e84a5067221cc43b8abb10b6218c450902525e603d45644311a1422a6a087c31300f20c4433680eb0f522aa45458a9d0b3e043c1658a4703e2366c54a878d25ea29ec8238d6f01ee265c4088aab0fc64bcc2b59363154e1c0c1df8c4f1bbe2804341926e821f2a2c8508a9520c628040d98a9d0cda217453d810f10c21fac3e18b09154e4bcc3438aaa86230f1c076c31113760bb403c80eb08f20c441ff80ed064a21641c18ab1019e30c4176807908f2306c33680eb265a36bc21b8433118a36ac3cb83b70a0a4b347fe8db90d7e1b6c6c483b315210c96336846d14a50c4618883138f5226ca188c2ed00f203ac23c8c1b07fe03b406787a915160dbc1c184170f2e4fec6dc8771155904d62588619099a175a03cc3ff01d601e4869866d110611cc23b8693210e1a2c2ff837d0e7a34fc2bf81350b620c4418981cd15961ea405e431395561ea456441cd89620732188c311154d01e61ff80eb0cda0c4c11c90bd01f24d8c03c8a0115622ab455386290cc6165c38184b1063a16c49858aaa863b1c0c2cb931880f319b418990bd01d601e4239823901f20ffc18e83250b620ccc39e879f0f061ea433c8acb140e2b2455d85c50cc618740d884b1071d0cce3d48a07154a2b2455d88691b1d0c96107897d28050c76189847706fa01e423982390ffa11ec228836d094a21cc5f687a9140e4924552431388ee0df42398079041e0ffc165823b03461034189857f13662a7454a8aad019e0dbc0f8848b21da4bdc4068833111216b43698aa6862711dc03c820f047603ac16581a3062616b496c838700f2083c11d847706fa0db407580ed03460ffc3d48acb1aca0fa455d431380f2083c11d8477070e03ac03c820f059611dc11d8683081a11cc336831308221b02189c5bd041e08ec0d1831d260e1e7c306823b03ca0c4c28b873b203651647fe431d841e08ec47d83138db61b6420881e50a2e1fec45e87a914c50c1647587b283c746dc3d141cd8cc60d1203cc0790cda1a2c0e685b103a311dc34980eb2609073603c88830bfe11cc23b866d0d2634fc075813506f906160d9878507d501e603c8237030901e603c8185948e051e3d48a5280f311dc1be866d07fe0ea40758451046a42840a38ab1125226cc5008a9503660c94556807915564bcc0e88aa680f3198c2e2836f0b3e))) (q (q (ReplayFast.packedGroup 6 0x151449e4089837208cc68286f7200208a40f98089045a46c437581db02c10d3e086943a869b116c00c43479e8a1e6a1a2d22b147a4b2a195c7a717290c4e7c083a4860711944284263909a0c0c131867b000e0c444fe8739051e0c948e183ec84c70c4c00390a1051e0fb41989441000e0c4c18180f90e720a3c1f68189064a165419590a10666242c3989005003e22943a288c10df21064131837b22c90cc63d38bac86571e9c5eb4313800e0c42181c0f910a6001c2f480f90cf6006422e8342855b16748e64165919a05949fe415986ca056209ac58102690a36156828c85c702d434d4065856a019216bc619210905ae07c816a839b16040e640c780f2031a155c81d10e10a760d186ca851f03e4372427581f23532105c0f908f1081e2a9888683eb03e4848417980f2355a06cc0d90f61056e14e839082af0f24886411791ea1a72087c2e311ed03e6087807901f2042e0628aae809314842d5810b209a07d40f980490055043e23b80070bd203e403c810f03462f9c33284731782045c4f488bf100a20ec228838d000e17a44f4836f01960b4c1814117821e045c03c80f908e6001c5e084770bd2055c57c815b17ba24243ff8bed21da10345d5415b81f201e4003810f022e055c57c8473178207bc23b85e9071a0b4c1ac848d02b64e0439e820a82b703cc07e8f9517c5045e07c800700f2043c0d18be70cca11cc5e084770bd22f540ad807901f2001c0878beb17aa1c0c0d18be70c3617142398bc108ee17a4228838d05a60d641038bdd02f22be424681e317c614842d5840d175643b408b88110996210c86585770e7a172a0f1c0fd065505e60dc82330da24d8c743415b93d20dbc9d982ab00fe1044590410f88ee001c2f4847301f201e45e0838d05a628bc0f7845106b2081c5ee810f047a056c0bc8be726fa200c81290a11a9e2eaa0adc07901f2001c22884770bd211cc5e0838d05a60d641038bdd0ce6056c7e691b705c60304983865882b701e407c8007145e0e34087823d2142114423b85e908e62f041698359040e2f745ea8beb0e0619cc9b18bab091200cc0f18f2317ce08745a683d308d617b2087c07901f2001c22884770bd211cc5e0838d05a60d641038bdd03de09d40ad817917ce4df40c487ff17da4ac457c810f169a380a13ac0070bd22f0416989e90706469c92a8356840f24242fe883b1009056e003807901f22f541c684770bd211cc5e082d300c649ac228820715f2123492481b1101620349a28be710ca2f8c3bf842b22a2056a103c00700f203e45ea838d08ee17a42398bc105a6043c5f593630e063a1a0ddc61103761e820f1c00700f203e45ea8a2f08ee17a42398bc1071a0b4c1ac818917d61c0c20c8b4d1c4e0b2471540f98f5a03e20acc0fb268503e63d580f908e60d0a07cc1ef02b203e40d184770bd211441f683250b36515a07cc1590346213c30b87a701f2081c03c87350ce611cc598833303de11dc2f4833505a612341ac8275175a126c83987a103c615fc2d083130c061e1c16b84bb17ad09d61cb92f50e7a2ce49c080fd2755081e3d38afa82b71a2426c8b4082b3056419283310621056607c8079047a0c4407c84770bd201e419a82d302b21ffc5f687a702b5056633981ef0cc211dc2398451040e05640c085c90efe05e436393f726c6152474387531d09056e0ad8afa81f311cc1a181ef04ea068c23b85e900f2114414783ed01f227f2147c27508ee17a4239807902ae08cc2068335021e0b4c3cb93631d163a1c3c88753051d09d6239827506871e9c5e14275862211dc2f4807904ea27f42d28e1884eb0cc413a832486671e9c4c443318cc211dc2f489091002166c34c43258f4e2f7a13ac4770bd201e419a82d303de1984228867304ea42e44638801040e05640c085c90efe1b1c7ff89d30a9211ac3018e85063b08743d042758ce611dc2f48275206e0c4e3d3858f17c909d68509033134a148430686070cb21e840fa821d0b4209d2188c7a714610b5e1bf835305d50a3e14784770bd20b4c0ab8bad17ae0d64244831101e604349d584cd0e7e0b5a188c15726c6262c4c481b91a0a11dc11481f3011210441e7837f275e2c8a16bc34d2836159213ac1f3174625d44b98275179e269402484da851f01e419a42758b3620da118cbab000e2a62113caf9000e2942105c5a70e7e2f8a101c35906d22c320f3c617243507460f681ae834b1754749418b84a6094452b896882b30564427415ba5622dda0acc1ef1d9d055e1e890a4821f46dc36886110f3d03e606585a524e903d60d2862d0bb503ae0038a0905622bd4271824480f319b403c80f501d6114407c863320c64deca01815702b2114407580790cda03e49bd815b021e079c07a90630c66500c0ab81d10316001c9798203041639244ec8d9b051d082e5de8d9b174d080e33692f308a201e40ad80f903ce4dec0f6866701d603d483186332806055c0e8857f000e0f1c4149337100a226c29d851d05ae27920adc0f90c6601e4336937b01ea03ac22890632806055c003820302b62bd2101c07901ea03e4831845101d619b49bd86332806055c40b81e70afe1e5c47841e788a203ac03c80f501f2418c336937b0c66500c0ab81d1031615fc0038bdf13c62e945798d9b03da2eec1e3882906de2dbc07b848f25ed07462e486332806) (ReplayFast.packedGroup 6 0x451a25ac2ed27ed036617680d885b70bb416d400585da0012257c2ed15c912b6176903089570bb4a2a44a985da4ec224ec2ed260912561768ff089270bb49c3448b85da33ba242c2ed27ad1206176872c88fb0bb446b447985da1c6223bc2ed0a0911d617692cc88e70bb4922446385da494a230c2ed237d1166176912088af0bb43d8444985da1bc221fc2ed0a8510b61768fd288571cc41be432186420df218cc31906f909de1768276862b0c541be432386460df2186c30d06f90c5e18b837c86170c2c1be440785da29c2139c2ed04e50dfe176837e87070bb41c140ef85da03ba173c2ed05cd100e39b837c84170bb410540e181c20df21ffc1c321650da61b4837c87df1b643bd8ec481cb03941be43eb8ed641221f4c635013241d21f3cf431c6a0ef476d42ef80660f9c17882ef19090f9e65a82f519010f96176900c87a70f4c17f82f119d10f4e1e98cea87b71c6c7c786c087a70be469543d19f1e1cea116c72b06b5005e00b822c8317005c0c54049802e01221e7c0170ed1041e00b81068793005c41643bf802e18ea1d5c0171149022e00b808a874f005c98a43a5802e433a0dbc017036d023600b808c8723005c8fb438f802e40221c5c0170e1d0e1e00b8b38833b005c0ce437b802e40fa1b6c01716810da600b8f7886b7005c35f402b802e00aa1abc76b1f790cce1488d190e0e2aea13ecaf3000e292a12ed03317aa162c5f141ada7224ecc4f441a7862e0a9c92841979c260bcc6b341179da60c046d340e989d6056a050ce2d05ee35c2022cc8b0cb1009e1eb91628047045c6c38ede803b008c199801c80471eb400ec01d000e1ea4499401d8d76093435482531306256403c8023121e249c013801d035a24dc13e82cb008a25a4050896105aa1e02050cd9b131101162bf81ed00f2306c9a9896108f642ec4a7881101ee1f8c49f825d11fa25da013c07912b20934013801504a6069c6d4801d0475008e4c18023130601e44ac825104a603a402280a108f6111c4b440e9847206b2050c959124e116c1288027002a094c48d81a7032e011648d8959124e1ebc4c44023926e00764ac8027002a06b411a81a7124e01e4126801504a6007411b8235121e246c0c380231f1e25cc050807d008a33fc1d58d008047093400a802304a60c3c07480cd1ace35ac1d58d6c835b434c03c824d004e005412981ad06ae0ee206ac251049a14f406a43578d761aa43c0435594ea001c5ae40e79726001c547402986023b4200bd45f0952005c31590d3085a077c2f3402588f61ff4238401f8cda4bca00bc029003e005c35a86b90d7a009435786a724da19b41ab83550b521ce407383690d150d5e4c887a912f100a635386af0d7a1ae435a926d003e19b4979871106da001c4c589750e06165c01483ed02f24eec3b5942d06ad00a62548017005206a41ad83ed031212c4727436d926a1ea4495436982a604e4255435b923a001c48b4357921a001c4884355803e12a4256940a86a73b5c76f83b51c290d3e2a78f8c869b19aca2642d58b9218bc937878d037a0a2416a935f092a1264013802303fa1d2435b92810f3d0d165ee800715810d0e0038abc85ab1e343cf82d50b9218bc937828918361c8c3a284d30c5e46f435f87a50eee082c39c895e86632f0c0038aa485c32e4c22d8bc0855b119422c845f15390a260de85c90c5e1e3c30986f70f3d0a1e8ce91c1138907ee0fd82e10899098e3a1852a846707b4881916a845f07b433280f71ade176497b422d8ce24b9a0edc62f2006466c95c924a833f186c3b8818d23f1066e99a939a82ff255c352410982fe042468382a51ccd0666700829b1c19062e81f87a082d71d9c962401b85120a1c356801b074504c614d8d08821305fc150829f1a2902463b881b5091e4522044c08904c6001c0c5809103ee125c08485c90c5e1e8c87c91bd12820f92084c3ed0c2e042433d826301224c8444e80f3000e19842d2867f119e1f9412e85e90f4e1ce40cf89b68213098c048867b264227f2048c089000e0d0a044c0070666022408d867b033242840f7800706560cc422d838b045a0c94066859d21361ffc402880110b6218c3f188c7221617d42f98621066a02ac244813108560cf41f740898cf6066404490a104c618bc0ed81b9000e0cac4fe845b0466341411780910c7200640cd81e1082a00ac1bd810902be03940b541998112068c13140898332022433d81db000e0fb4195917f0e720c92044c67b083a06640ed82630372001c0448635214227f431c8233013208bc7e48415264a0cac1a687970bba42dc2e040898f4e022400389ea811306648508661000e2fa45ca8bd7175a2ddc0c68089091208b45ef915f096222b4459886311363e143228534845b19ec39c81db883a082c4f8801883331e9c33d80f9003227c40cc819f8236098c330867b000e2fa439c8bdf019a067c30b910b0c6a233c20887e505d640b41ba82ad00ea2ca425788ca833f2f7c5f4867b03ce4ecc33f88c711121b4c5eb41998cf603e400c89f104c6066433d89fd021b06e4119834f003e04320ccc73901f219ec00c800717d22f7c5eb859b1fe605862ca88c704022224369410d8132429431a81b904663414208819f033210341a281608113098c003857f20664d9c2d0810d0a4215e44d2897512e6180404441618056)) (q (ReplayFast.packedGroup 6 0xbbc171839884930554a0f419185f60bf417f8301190103ae075827c82af147407e858521ed04fe42080071071036609f93a48103268c003899e805b00b415d8966805b0aec016807788ae0c62016c2bb0b9203747f68655075203e41ea83c507ae0c640598033089a00b4003834700ee33344828c35197a317c06c86c9163e034c0b88bd3010212da03bc0070b920be422e8c37185217545df402d8db609cc01686550b9203747f6824905a211340ab8ccd120a30d465e8c5f01b2129c55b8a5f015e05c403b80810321055e2e482f9186e30a461d8c330baa108c55040dd8b92037407c825f092a12b206ec25f0b9244340ab82c301b9055e12f85c9221a181c2ff8505092a10b420882c104e20ebc28c81570b66090a282c25f0b9212b647e910c84e3181c2ff85b525c9097e12f83d704e1060e07c818284e3097c07c8de084bf097c138434798ce30ec1008cd484e309c42ff86070a2e19341a3427786e60d7c53d42718bfe181c28b851304e2458c0bd86d504ee258c2564459985230ec1da8c32860f0b0428241a78066069c61a82f11861069e17c82f31969055e2e486070bfe30ac63982f905fe00cc63786db02ae0c1c9038c07187e04740d382bf2389069e6038c750c0e17fc63b851709d60902010c5c9283e14b429e804d137e1164019875f0db6458c61f8c7501f231cc1788c6f12d60af40d38c77180e0084635453d98d214f407381f518aa0ef43cb8c7a8a7b14f445a80328a7b14f463942fb85f60bf22d5c7e705e60bfc78d45a78fce0bc46d043f79b4a0fdc6e1459d8b3a169c1788dc30e9637122d3cda70e9636922cecdb50e8e36da17dcc3105f630b22cccd851ae60ecc6bd42f59e3a193c79a41179046045c17c82f51b2916463e8875323d116361f992348b0713b42748dcc8adf3a1475582f51cc901ce30586070b9e01ca038c0710add14f617a8c688053272c01482f90a7915c636b91c88adf35746ad82f51ac114f617a8d9289b71b5c0bc44b5890249f425a446f8e1234ea228c66d1f86500a1fbc2f11b690fa60df8a8a805300a46d243e78a9e507a1e7c1d300224eda1e5d15f208a1b4a0dfc0070f522a42045cd05037e022a116c251045907ee1e381fa82d70fdc0b5425384a61d941ad408f8f0e023a1e0cbd100fa28aa109cbd1000e2ad207fc86b14f501ee08d80ff000e01ea0b6cbd7000e2aea039c073005504861e583e481ff204c42340f181e205b407f812119ed03c610980f0873f342468682931a0d0e3e1c7844c81ff03fc34a816c86a72ac40448bea864b001c53f4035910200d2191ccbb0cb103fe34a80fe845b1bb41164165892e0592156c2ad0a86117422a8a8a84c7098c237427f9756022454a426593d202244d942638ce2136a118c37b0f3d08a620a841703c20b3a093ce7d07663a2a090c127024233aa109c1250a7903c66b1812f01e105f611f817c838b0d4c0e28e2f076638e20e2c3b1103106ee2c8858c835715242e1401b87e6006a0bec1c51bfe383a035c06b232505ee07c801d0f2e1e641e388fd080610ac1d5837b0f4206ac3769197079e1d141f8849b02fa05ec9f091b3045215bc4a441ab8f2e06ec13283231482039c03c82130356077c0f0816913fa0cd41b283e10ea63a5a0d5c0f9003a100c215837b0f420eac47e83c70f2e06ac13f85c9082e08c41f893db079e098c8d9421384260f9c3a98e371e8e0ef476e42138eb21d541cf8582837706ec14880f9083603e400e840308560dec3d08291075609bc47e879704ca290403c84150a520fc445e83cf03c207943a185bb07d216fa0ddc5450856100c1e387990f2e23f419280e700f2084c1c68539155e2c8433381bb145e41443ff8bed2562089c118c0f9109906ee03c8aaf0a7203e400e80e7081e2fac118837b03760f041f685c9249618bc31e895e842710ac20183c70afe23f4192865f0f56039c22880890ae2061c31182131f562baa2b8c08901f2007403c82eb06f61e8424d840f06210c962b88599000e0c922ccc7ad155116562a68f98873f3dac1de8e5082fb03e421d817d073d10263c684088b23164477983b51dc516461de83b11e99163671e8e1b076639322c0c5811dee3b941da8e1c8b0316047a883b11ca5160e77a87551db516061d983bd1c7d15f62cd88568ae7165c5ea457180f223f41a245658b36163c1a1857087b7097400383da8ac715c42b185850ac915c62cd858f17b115a603c854504b9159603c854517c5158e03c854517b9158603c854513d1127e10580f9093d15767638e11076a3b022a2c7ad000e01e43d48acc81cf03e403c80e701f21eb419545439512001c5c3453d8d2a358c08e8db28a732f040038aa2874b0e9449e802a880f101c9bb8aae8a6f1cac17343db87b62b1c2c58ab887b716842c78ab487a312149fe42ed85da0f421bec2ed07b50ba617682e8807f0bb401f41fb83f60df2087c2ed021d005e00b837c8a6b0bb48d6416585da059201cc2ed007112461768490879f0f3c1be451185da274a282c2ed246d13ee176925085c70bb417144f985da249227ac2ed1f9513be17686fc853b0bb414e44e585da1e22270c2ed0af90eae1d5837c83a70bb40e944dd85da4db226dc2ed10351366176877285570bb415543b785da0eda265c2ed27c911be176846e89870bb49ea44bb85da) (q (ReplayFast.packedGroup 6 0x19f45588b77275607b498940f98046083c39e898917d600640da8bad18362ac419883b308b623f45ca8bdf0ef2166c1c380a081cf2fac30b87a108f61dac0738b9522922ac2073c7a108f61e7c4c48779070e039a078c98906f616ac3d0879f0e8611ec073cb77273e4eaa03cc0230f9d01ae0448a7c805f0064011c17b004603e401787a308c21e82017c17b0416008c36d80f9003a306c24b8437005e4c1c3478230805f1e5c0bd802301f211f4009810b216e115c154849507ca1b1c02386db22c601ac0dd801d01ce01e48e48387023203c42ca803308b20cd401782f314c9042e07c928d045210cc3d040d98362425a050c33117d62bec5f28b7701fa1702035c023062a082c60d802305760ada011c02302f500be07380790389008e03587990f2e00bc0dd80f9003a039c1058c1b082e03643c3878b06da11b405087a3086605f494b90c902ba008a050c799041603e400e80d90f0e1e2c1b6846d1836105c15b817700f203140f083ed01ce0b040358797005e06ec8e484f50db23dc42e1929721920574050843b0045036607c820b1836105c15b817700f203140f083ed01ce0b040358797005e06ec3d0879f21f210cc21b817d012e02842a785950046057494a40a180f20cd40f0879701ce13d424e86530ace07d48d9877118cd01ae10580f902161e3403c801d018a1e2c3c3836d0c1a180c3cc879702ee00bc0dd80e708da01ac3d182fd09ea4bec06c83a309b20cd40f082c103ea02843b883ec83c301e441240a18142387a06cc7a300f2031407c878d082e0adc306802f0376039c227858102fa195c2b192970aee051406c406b8f3203e400e810b0f161e1c1b6846d00f203143c68417056e183430486110c061e5c01780e70f3a0e8421b858102fa1a3c2b1929706f615ec367814500d62542085c79702ee00bc07c801d01ce01e43d0879f018a078419a820b183643e4219810b02fa105c85b858105820fb41c386cf0ca607d43b887531ca907d657d83b1175a09840b641e18f3e1e843cb802f01ce01e4062849f03c20adc10590f9086605f48878581012e230437b8fdf04b9078603c80c5081e306c12b4177805e03e400e80e70ce21e5c81e8fff0bda105c95d86030c5a4bd43d083f1216e0e1c8e485690a921602017c0f9003a082c01781f504c650a439a82fc805f1e5c017412786f64e3a017c0f9041605dc60d841703be0b4c0f08079018a042c08d8c1b056e0a440dd80e700f235dc2cc8127072a0b2415780d305ee151419a8e691cce341c19d802f0f22217c7318bdf086e11aa169c0e7065e1664065810a84af06ec073807905d6095c19a837f05a63b22085c07902150b4e03c833505a612da1d8c07917d50cbe1058c1b0a250ade07c8414837706ec0bd422981f24a349ef87a083771e5c0dd41c5818a0b0441241bb841607148f981ba838b06ec21a85be8377306c0dd418b8e56062a0ddc1bb078e10d407c8415082e071415b8229087e1e8a15bc439086a1e8c24284f902fa025c16741c5838a10e415b848502f90ade21a80f90f461e8494b85370c1a1e2c0ae86491f510716240843d086a03e43a486970a6e1e8a0ddc0f90a0a0f1c07c8415056e120421e8439086a03e407380790f461d2429b8697037607141d8832f06691386301911e88bb49fc11d40c78c5619b403c828f018e14d427083bd8706040a1d9c33108ba11545584127824e3962017c6c3005d0ec62ae83b3077a0ec478143b39c4a0ecc711417d81ce01e40be45c1a35236ea2dfc6db049a1cbc0c545ab8eee1dec1ad45a78b9219c425a45878d4613ea2b9c25f1bce0be46f543f787ee1f6c3f445618ac215cc17f82f91cf515cea128e8e8ac3508c6bc454b985631bc17f8c728a8b395c73783b31cf10e561ca8c2a858306341f640358b3615ca017c4eb058200bc3b880350f9108362e4938c839307240f7820c83930724523453d8f4e2aba116c79f045a1784047417781f205dc219928d0f4105ae0b591168a27144c073440989321022078c0e702c603c4289c54504c90c4e82b83128813070c204450585921052278c7751381065e5ef80071585064e2c381928047008c0e2880707660ed40cb42c189d61b9c160870a896f0cc43d38bc08217042c06287aa821701e408544ad800e50245174469800e032c181820503da2b821fec0cd0cce152c8af84b107f90f8e08b874700510b5e36989ef05ad0ebea0f850b02a21a2a1a3c71d226d0bee2c985a317a109964ec89eb05f6279c13287a70ac1099633881c7137a27ac0da89b304ca44bc4078811112e229c3cd876b139e0d1c312862113c227a47c792f32602278a1a3c1c7137a27ac4d98671036a07b4536870313fa27849798f8f13ca4ba44f142fd8f461e84391837a84cb071c13289bc85f7071c4de89eb13b206d44d987710c364524132c48f139d071e0e382651366418c17d41c784ca18ac0e389930101071e0e390a113b1071e13281c707c611a40bc42fb93ce27f404081790ed625ec4568bed11ca276460d90a1139e277495889bc85c70e5c1b441938cce03340c984310302225427842d18b56169a067c829019d0a261448780819f26cc0678aa8858313ac46c88db11021f2c84080cf005d0926124854f049219ac345815107050926124941f02a2431a12fcd5f1ac20bc46ae410f821e) (ReplayFast.packedGroup 6 0x8c78d431580463cca189c0231d510c460118ccc8607008c6a442ef80463712176c0231bf10ba60118eae85b7008c6c642d380463ba2166c0231cbd0ade0118cb48563008c66742af8046340a156c0231a790aae0118c128513008c624428780463d6a13ac0231e6d098e0118d4a84c3008c79a425f8046370212ec02319d9095e0118d7c8493008c775423f8046351211ec0231bc908a60118e708417008c692420580463a3a0fac0231a2107ae0118dac83c3008c69a41cb804637da0e2c0231bc5070e0118d60836f008c223413b80463c82087c0231bd103e60118efa81c7008c6cf40df804634b204bc02319f1024e0118ddc80d7161c1744063804619cc1b687790f35012601187350e5e012447e86730f361de403188c126c60db417680970359018e01188fd00c601ac2c84063803223f404981ad01be008c07180290f4e1d4c03185b71b21038e0a89169012d037e04981ad0e6a1cbc47e92e105da025e3d380628127008c39780490ce61e6c1d3877900321cd447e837b0f3e23041c380930a9e154c0a6815104921454062825d0add024e01180490e5e19cc3cd83a7118223f40f0802311fa00640ae91e48033024c47e8019070603e200cc023012e153c04988fd27fa0e0c3e889fd00321694203409780460ef447e4093804623f41de80930a9e0b2a049c67301261a2ca0185ff0c06008c47e87a1070608741cc8102812723f41c1806a80e7008c755406b8046153c0814049804623f433980490206153c397873500e601ac04980230206038c00e837b0a9e0bbc3cf8019055a0f243a288c10b21024e73b841680d7008c03580490206153c47e82cb01f101ce035804900e6008c08188fd0126306c08740738046012439a81030a9e23f40398c1b02f2032c80b8999055a04e43c0860103d501ce47e8c1b00460712035c02311fa0124177810307324ff4156872f003a1cd41bd854f0ce60c74345802e8093008c47e88d506fe0abc164806b012e072c0e1801d0ce60a1c06f80e302aa04ec2a38553036e15bc039851507320f6c15583c923be01241df86e320e101ae03584168397008c0e188fd03964ff40e241cb838608fc47e806b004605440ae8d91082a0b243a98028838701ac47e838323fe105a035c8fd11aa072c102873500d608f460d81790012266415687810c0207d2035c02311aa08140a8872f11fa05746c8837f059200a40a282af058e08dc9fe8499167e070c2048f81055a1ccc1a0831303ea01643a2838d0c0213b4857806a840b23f446a80cb004623f41bf82af058e0b240e588d5003a19cc10280df01c6055409d80730ade0e642a993bf0a2a082c12e83c90389082e0118515000e06fc6d4845f07e2020c1a08a7c840b078447e41f5828a07ae011878d21421e8478980191f5e1aca0f0c023050d032e0658692839723f4207837e838b0ab400c41bb962e001c52c41af8d421ab414441ad9312001c49941ab805a14420c1d0f5272d05f616692d082f70aec8e2831682ef13a429887cd279d059615d8272824b017c1a5868080370f1400d411988c60c32085c0071565033e01190170031031e2e48511018d032e8b4857102f1008608c80cb019e08fc01084cb09760e0c45a80f8819f507c33981f7113a049482682da8197008c1e881190216001c11f8165019e032c20884af238a35e20b2c119047e19cc01183830a960592065c023023208fc00389fd019635f4232832b1725059601183830a22158208cc10b0c660e6ca0183e7022b008c0bc838300961b5ca01800701aa04542e69307041a060c8238387108230f41008c26822b008c1c1866d02f21b5c00381150a22007c8ba9363019e47242ce41158046001c1c18841022a144412f857301960d644d3410b8046042c08c820f047619b40bc82cb11061a4c8b886d70bfe12d48e483830a9e1582092c023092e182c304848b20a90466011810b000e306c0bc83d10ed608ec5048ae721a606cc84a82b08217008c12189fd02ca046411385a50cc2001c50480cb2172231c400810b024a062494382b0824b198485c88c9204a188c003867503d609d48b08ae6823304640038311145d04664fe80cb0486001c0bb817b024a06040c4818717ce2e4c338877f023105ee3148bea824b05dc4fe812502ee27f40658007104e2dd2092c1ed0196001c09284ad0606413c5f38b9317ba1dfc25c93b2824b06c43ff880317da409486c8125039505de0d881ed13fa032c330862302ee081486a86751006049489f4177800e061c195818902eb001c14780bc823314bc2f689c3035a06ac6c0410b800e2b840c38468811b11ec5ab89e68097008c224804b020606443ca85108097112436b804b0f2a02341db810b09b90236224808d09ca024e01180b7016a0bbc1cc408d8f2a112445a802301be153c2a982ef0fa20e640ba811926f6012c062809300560234155825c82331c8414793488217008c2e682ef04a21c9c1ad40f9847e01e2078c0231d59039e3b58beb01ce1cd43be877b17be2e545f4859b22022ac2073c023131200641a98afb01e21aac55880e717d21dfc00b84651729039e1a98afb01e2042c3cf80f901cd042e57d8ab103da1c8c3c68bad036a18345f587a308f606bc2bf859b0b1e2f7c86593aa81e3008c4c4837b0f3e2fac07c80e717d21e9407883870be2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0bc88fd0e6a080c1bf804b19760e6c28884fb0091031653187a914b5028674d81a51c09026e13081e109d20c52047c07d0782073451440358cf60082013d3670b3616840854021806a23f4047804900420a3c14e84171836026a010c035011e0124339833b0e6a1cbc04a837b0f3e23f404d80c5104a008401391eb07ae1acc24a828a804f19cc013833a813700d4339833b11fa00bc06280e70f4e101a047c09b006a1cd4397809506f61e7c3d08673067623f401784811372169c45a82e70b9e0834008808f03220dfc1c18271082214fc0ae80c5104a06a422682011855023e01a88fd0e5e1cd404a837b0f3e19cc3d0833b0902023c2d391ea813700d439a872f012a0dec3d0867311fa23041b685cd0136120493e822c813700d481682c3009102561268251009100d6062803481234c1c3cf8ffd06f500d60488beb104a022433080950e7a024401a8bdf01ce0cd457d859b089e0cec1f6864d0c2e41cc5d68c1b1786028446184d31aa228c204ac0910f464bd423d882517be0d4c5d6859b089e2bec0da81d107d902463d3853d012a2be40f68bdd1306024401a802f16ea026c4f4810d175606d49ba848f25d220345f18fa10b5e050c5c984651fee1ebc5f38a2f002e230432941438ef21df41c3911b0a4a08c2086c1ed130600bc60d878d25ea14e4251845b17c62e4c3a080c98e860e9a04dc259127e14e460d8baa812b260c048876b0a7a00d4850827f01360fb40648b9316ea050c08689fd06ca1044175902d16a609ec04a414391ca28ba068cad9092e062c1df40c98a7a0244017845b0a721e54236409b805e0a3c3388b9308da116c29c4095870a478a048c53d067619c41f6865b005e1e9c4c18bdd012a28bc0c4809113fa032412180cd080610ac1bd87a108f608cc11390a104fe212c0d9853903de187a048c53d067619c41f687a7012a28bc0c4803508722f7430d809115f207b40d88b750c822f8c86e80f322b20842048c53d067619c41f687a7012a28bc0c4802f006a10e4326865b01222f744c190a104fe40146a781b317c623bc3fa87f9253614743c8888911ce2e4c29d80d3075610ac39e87450eb6230437c835110f2026c9cc82ce812b00bc01a853d08720cec326865b0ce21e9c0488bdd130618d404a8227037203445f181432642043417041438a3a260c19d865b0a7a00bc4fe80cd0a76225445080c907561cf489580fb16e90346802907f0f0e1e2c0648368812b1e9c5ee833b0c9a10e429e8035012a034426990dd1aa227f45d5893f16e9034601780350a7a10e419d864d0cb619c43d3809117ba260c5f1814302c203420a1c0350f4e2f7429e8be3005e10e419d864d0cb619c404889830e7a050c0b0c0fd0719050e28e81ed0285025629e81ed005e00d421c833b0c9a196c33887a701222f744c180f3012a2f8c28e80d10e7a050e89588a31156222440a853b042a034c23d840305f9034628e833b0cb61e8c1d5847b01a644cc861409581e614f40f687a713060cec33883ed0c9a10e401a802f09a635445d581b5042220347d08ff71726025488d83ab0b5e03260108406812b0cec326803509a635445d58bdd0ada2dd4068893f13f902465ee83ed0c3615fc2be858517c6134c86e911b200a2dd40798af9019228bc6a880d11756024404a40c983da436440688011f420324a0440d189a618d432992fb08224062064c5310402427201ac0350f4e0324062882507da00d432e81e7005e2f7c5eb936702c219fa064c671067600d406287a701cd00d6062802f1306209422b8035051e10245c9846507561d0c1b44035828603144368be725b2115c5ee88250cce2fac5ea8703006a260c01782d70bf217dc26884cf030208040ff80d101a603244ad851f07562fac5ea8625213a22dc38189851302260c3a1835725de0da47b3875d216e1dbc34f838902e506065ea870317ba00d478b83cb0da61dc40c48889172628bc471875b082221e20a1c0c510da2f9c96c8457104a2f7401a8bd513062fac39e87a30f3e18343c584591e2e0f2c3b58181031210e451783ab25de3fd40a191170956373a22cc73d018a20945ee898301a60eaa16bcfa504020b5a22bc0c517ba20943338beb17aa1c0c312803517c61474266845710da434222bc0c517aa2f8c26686770b7620945f587030c4a2f7401a8983005e1724147867117264d8c22d846519ba14e41d58c1b077a1cf45d58af9222a1e140da851a812b2d745c98b8d07d22b845c880951705113e33880e706751136614830118ad1126024941e810719ac8ba85a90a4218ac88940238046020a1f1c02307c5111e011856080e3008c03841a78046069a08bc023022d0fde01183f6868f008c1a341918046064217ac02305e90b4601182d08053008c01440598046016221fc023289d10f601187d2871f008c1c7443b8046461206ac02301a9005e01180168873008c485434980460d2221bc0230cdd10d601184ee820b008c082443380461132204c0230f490b7e01182de87a3008ca2443c980462afa1e3c02323390efe01193fc8773008c1dc43bd80463eea1d9c02323cd0ec60118d908207008c08143a1804645521cdc023211d0e660118d98872b008c761435b804630d21acc0231b850d060118cd08677008c3cd432f804636fa195c0231be50c760118d42862f) (ReplayFast.packedGroup 6 0x3cec65c84d30c6603ec03a9293063e19a430790190dde446c293806881f70224047802100a2001c54289bb00960d841c281970b3e028c11a8a53090e039c2d681e51a71039e00483330495028e0258e950b5a1c6c1998e96811301440038a8501460224506848701fa163c39f91a9042e162495285f90c8e4422044c0fb00a2001c54280a301ce065c2d9808881cf0144003810d13762a1405192eb11562054073410d81f601440038a85014616e4044c0090112078c0da80c681f701440038a850146121c07e80fb1cee281c0d8939b0112204400488a71f1e4a3c0cb40fb8146083c16540e79ade3dfc063c33118362a6a051c051000e2a1439f802100a2001c52980a3018b08dc8828000814703140a180a2818b014400389bb0b262a1407d941d22560312051c051000e2a144dd83631156211443d88a30cee065c28e866d08da4284198885d02b212942298425084e0a3c325832c80a3028c4f580c700a22bec1a985b900010146028808f16ee1cfc028808f16ee03f455881ed018e15fc05189eb021a28342dc80e6821b07b433091a9042217d42fc914f0cfd031e028808f014627ac5bb8ab1004219b4a01868b217a180c11b800915f613340f6858b2625014605189eb004216c40288ab102c22bec73b8a31018e20347d0811512f5031e5588b7726ea4ac408640518042028c4f58051001216bc80b832c80a30cb405189eb00a228c4437802080a3189c028816115f62ddc5588139141a198446180c68273028c4f585b1202d01460b9816d0afe028c4f58ab11cee405c518832d031215fc80b80090b2e1d4c3ac81970cd614841a68f8d00a218043a18577028a04e42ab911325de014c71b417382da00242d08a0c82db0084051810b13d5058605189eb110a0d4a051c0a30041031e839810c81472ac45bb80a3011e251c0cb80c715f6050e7c78000818f2ac45bb80a3011e251c0cb873f018e07b47c780e7801245dc0f1810c81472ddc55880e715f6028c0cb8259127e04361988c1b1759028e08d80a31dfe039e063811b01462ac40008f8f032e03347c880011f1e134c2d6863116ee4684111821f1872372483f878d175a12244a68330818f167c2d180c5832e02ae7c780088147046c5bb8ab121a60cb4055808f069a0d740cb800901460ff40c482c114622e54000840d15f624fc5d640ab82362ddc06281970cd64194055904100121cfc7b68a30818b2ac44a38b76811f2b240038be4811710c43ee408983060c6a02bc3a702f10066208804a8003008406381790dae19b483190a1000208dc44280cb06f245c444186930856448c2ff86010c0a1ac435987451a0a1e0437c852b0cb207cc11280190116106200ccd05074a038414183d900ad00060629063018e02f40bc90a10112107400481c7021a039c00088fd08f200643dc91ea80030bec336936320c605e420e8009224616f4a01868b0bfe180c38e87a10f3e087439e8659011e14ac4d780011aa608fc2118d30821b246c4938095288e0c3a073c1790dae418c33690a10f720e1c34987a3043a0242063c1790dae19b414790d3202e102400e8237018e039a068c3870755022604480c58f520312044c00901a2071c0868a9d011214e411b8885214205e4198926321a645a45de8b9f0ed6288c05e81851775034600480d1129a0082068ca9d011214e433690a102f20cc45cf876b0bca288c8a087c50e0623fc93440c5800e002401a81ad159a42840bc906315361b5c50380d1150a03144dd823722d2221434990d315862b2439e81cd1595031619881790ed6001c1b08b5906721fd422a84531f4223f43bf8ac30f662b2a053c277009500260b687a90012289c062824125520082004c0c504822db40108aa7014e2f4c00490d3202e2f3c11b85b1048a190410940a7954e008405381790ed6050c824824482870314120810d8abe0082053cbb9154e07bc01080a71716116c0868bd311d204563b58178821b2a9c0c380c50482008400490d3179e05b411b86670c523eac12240a78042029c5e9877f0219029e55381890c3a2db40538245091a17ba053caa7004242840538178821b0fbc80b862b28b6152421440c5818a2bc408d8021154e25cc33690a102f2418c5d1876b144e06cc84a8bd3018e405c00b83ab11fa1d0c2de40c5804203145e9862b0cd2083c08d8973110605e40638f690dae1ddc073c3ab11fa0e1c2de40c596da03dc55380c5144e187486c818922b103165eb80210c662a9c0f6820f02362db4010897302f21b5c0628bcf033e190c5c582130ef20e1c97a893f1745031647e834f0229029e3b588e5174501ee0bc86d705f9012e010804b01ce03140038b2325c61c6c03d80a70cd20a3c9bd841a814f2c6458d8597163e12c40bc92d90ed63d9458585b1163901ee062800701ce2c640258b1b09e2270403d8b1f02f21dac93d407b80f60a3c16a841480f718ac33480c5000e270402584f101ce1c6c59192e300f6029c12d8cf281cf039c085c6310b72500a073c0c5000e039c589804b1636199c27889c10b3e19b40bc801f0dae2c74106851d0c8614ec567889f20c60ef44048a0f20a206ea073c04b018a18c40038b1b164619b40bc828f003e500c85e876b07da2c742bf84f11382186c28e864322ae2b3c0c49063141d012e7c7871b018a001c59192e30cd6)) (q (ReplayFast.packedGroup 6 0x5741468022812f0264153837e80bf05b406780df00b2097404b82ad0136017c15783d507c9017e131876100520c7436486db094e00ec0b883b500be175429680d3032a47243f883030e3e1f0204dc0cf00b210bc04c409782da033c02c80290132025c1e684930135025e067805902420abc0b686db01be00a418e825d04c6175402f852d01a64724181833f0d8e2a0a02fc029063a098c2ea811b015e1b6c01d80990a6621fc3f687d90fae035c0fa815d028a008c11f8097057e124c19e805f020209cc2c5855b00120c0c07a91c91f1e13ca0b6c0cf00b204b60688098820f0b248e240a982ba02a2067c2ab02c61442054c099005e45a496981788137008c0ae81f4805305b436c80cf238e041c054809b025a12fc00481c100a21c0c014412d825a033c0b1818915a505b621a80cf8a92033c054412d87060262083c0a902c6172428840a98db202a47f684c70982004407cc1d3009103be07c82f7073102a604d86d901521524280910d013248048e483e28137154c10383b708ee11d40b18189020d026604c809b009e154c3af85d301dd044628b80088137026c01740d58aca0d142c28be3000e2b1a05cd0bd0011026e05c809901360edc45a80488137035404d809902a6032a05cc09b0132013436d81110a9e16e48e380ef0012058c0e081910171044604c896700460354386936281ab008ca01863125dd026e017809901aa507c088809b015504461b7808081ab0f9c04c40a9a17e00ba04cc187020602640cb925d032e00240c380a907ee05b40ce84eb01a902a604c8111015202fe2dc802e815304440c3809902061b6c0e0812c8133061c08180a9017e044404c8187034a062c00441a585ea026c0ce84e901ab097417980de813302a427a818705ea03540cb800901360264274819d865e0bcc18b419b876e1c520cbc1110312058e336802e81ab02a40c38103017f0b0c21640a98222058c0c38103034e03540118055092a065c7f7910d09c218b4054852f0722067405f8748832f008c0c38103022215440178189202e3fb20c3c111030e12a40b1419185560c442758340830f061c3938111005e16e42db8009238e47cc36c83b30eaa05b20c5c673031342f401741878d9e1c9c08884a902c604b68e381298b6e00ba088c081086e12a40408437030e04a40c4812d0a9a150401785a90206111c0c586590176086c088800f07ae11f20c5c179005d06260408437031212a40814129856e04a41ad418988ee00bc21a8179098647aa0c3c36f03c1061628580c6830707d407884eb062505b60f0816d04e904b6096818304c204ac0f54183825e04a412f412d83c208fc096825c8303072c275832a82bf057c172808080f3259c03c4173864a2dba0b6c4eb0629058616682a101e1008e28a802300110566208823a829b0c648e2842d02b205540a681510a2a00240b0816d09d23ada0b6c319238a05640aa81511d71058618c91c502b205340a88d1482b30c6421682bd19e605846e8851502b1058618c91c502ba360a0acc583001104e62758008811b040c0c88510810f1064043841681030454046878d038e26f44d981ed121e008460d807b02f2277423d86d725ea0b2c4e7857f01020e5c1c389e5027217e49894081804204540e382cb011a4bd40bc86d7121e01ec23d878d00a226cc4de89d5041a1ebc0408633037a06bc991910e811b008408a89b3038e26f4487826513aa0564040807b02f21dfc0464159822a01444ec81c7137a26cc0f68159138241f44e74159822a099420889d4824f1c0438192a10011024631586690b92000403d8883097a08741108ffd003e049c04841438c62002209cc1f1268a4ba40048f8f13c504563d48050821b155457a40fb9f1e0082073ca05000e28a2068c2bb2389031e45e82cf0095028e1e984eb05a1027605a898e81330f4c0f087510605023e15d842c8113172406e8fec80fb02640044069953e001c5de405180a2001c0348a07004202240478a85035a0274336833b003e1dac004800114a601f44dd85b1202e500c196839d115e1d0c3a083a7037d01f61b1811b0b4601f204ec051000e2a1423f8483018d01f6107848701ee08ec0cd835d00fa0022034c0210112023c9dd8051000e26ec0108089011e2a14034857f0b5216b4004800114a6121c07b809d1b764f8c063409d804219b419d86d70ed6065c0288007137602240478a85035a20344088fa10fc61ecc961832d1aca102406840698112023c0108069013a4a8400080a2813b177c04e40a38596008204ec0210c6602240479175014601440038a8513760d840108633032e167c65c8e95046a294c07b8ded2546027400480e709620cb4334826b25920754508409d80a2001c54289bb06c201a40518701032e167c0108e95046a294c243809d00ea03dc6f692a30c66022404784d3202e4a4a04ec7e11a72027400440a380d201440038a8513760d8401086330112023c95080090b463d0474a823514a603dc6f692a30146065c07384b109d60cb40ee8d3881cf00242d18ad31e79028e010808922ea023a034c0210c6602240479175070a012c0288007150a26ec1b080210c66022404781970b3e028c11a8a53090e039c2d68381004201440038089011e2a144dd8361070a065c2cf80a3046a294c07b804b090e039c2d68ded2546) (q (ReplayFast.packedGroup 6 0x19045c180c9174d01562d98008804f00840068027010e443402a86e123de3fbc3168089049a01341ff818e809b003400b4049953a1ebc5114027804601543708089221a3fbc8f7802726d21ddc0d181db049a0034215831906420da41c584d5009240ac85a911702be00ac15480bb21be1bfa024d3690eee0934006836909aa1e2c86640438f16184a013c0550dc247bc810833a80475084281809f202e0082006c023012e0214006802701190036011800d008602dc24840438046010c0068081004e021403980950092153c2a98547009a132c4c7404d88e6181c06e803320b215dc004804d06d60bc417d82b0809b195465b8cb909ce0c8a011c04d0046003403187b50891018e010804d001a0214a0f854f0a8e0d3c34580a524ee17fc22e404d804e008c04c40299a1a0f840958d788047003401189bf004647cc0108f8f00460f3c0048021001a0204013804d06fa00a2026c2670106093413480630d56008c013808511820dec3db802f9f161e7a011c023004200bc02a84c3010a11dc8f5833a805f009c02680210db6069c126800d010a11f41398023238e3ff4017908700f608740ac402f811e00ba011c027009a008401183d30e5e3e3c004807701460b44275936307ed01de0108f8f001a021400080a4809b0084026800d283e153c2a3809d08a101ce006941e8053012c028836700fe11ba006c00d010a026c9b1400d817e01cc0a980290aa6013c006808509b900a605f80730296008c0a980270a2a002401482f100ee22d469884e709da34ba03bc023004e00a41788515001222d47948f2709d234ca014c515001201dc05680291a7102b627384ed1a6d01de28a80770011028e36c8549238d01ce01380730133021404640738042042c04b8021004e01cc2db91f3011e0fda039c009004e405c0288fed0e0601ca04bc6db060d023e01180091fde47cc0514073804601cc17f80779e8201dc69d407380e6160c679407789d23cfa02fc0850d160082017c6db23e6471c0e083f6805b15249a84027805a03ec1c18027005a45a40104027805e00b402482bd070605740a880d10012009c0478096805b02b401682bb00ed00b604280ad005a0edc04c82bd005e009c060805504ce4714025805f001235543838097029a05741e4405f815a030413391c500aa0af401085b900be1452060c0ad0db60592056c02f004e021401083af07620e0c0ae80ca805f22d404281ab015a008c1c18027005e057405fc0cb004100be0e980c1090202140178510815b0b1c1bf4099809a137204bc023012e01cc17c8d30812f0a1c6e882f91e51009e04c8009004e168c0404027815a02640048085012e136c0134097a38e1c948e4857f012e165c2c580bf0af215d40a2928a817f0d0c5ec40ad8e6a025404c857f010a02b432b802122d20de480b8151222614fc194801300aa07f4024844305f902b62bf80ad0a42114401040ad813202a42bf83db08a2148c21780f88153021419d409ba17a008204cc0210afe42fa04bc57f2392035488d80278012009c2cb8344810b19b401040739b9633c46e885150271016e2d6800880b308e404040458c6a002201fc2b5132900e6522800715cd00be61c8301008900a679e84eb1e81008e04c802f005200e44b5802302aa05ea01cc02f0052026401c8059007e008a02cc2b306fd00e604c802f00720c2402c86cf00b501660178029030a008a01cc02f0132016401c810702a20ba201cc029005e00e404c40598052026402c8023020e00bc04c81510e9a01ca038ca81000e2dc202cc02f0a16026201cc50b004500be0148059005e00e40428071038a0474056809b012e008c1d886cf01520e5402d8117024a0a4406940a98052025c01184c90131025e038802f013600e402c8085038a047404080970131026e01c8059010a00bc03881c5023a020404c80a900720164042802f00e2071408e808100520b4c12484e902c60624004407181320e0c03880990152026c014809900460b24025409b81320a441bf4071807200bc02c809900e20a8c14a8349099203ba038c03900b202140178071023a020417b8029062e1b344c3809902ee0ec404bc15d078d021604c9207007200bc1c18145078d00e601480990072070c0428413012d021604c8039038600a40428097804605241c1408580b200bc16d8399052a017404c80390386481c0718029065e261c04b82ef0dd20cfc140882b0f96041c08d8149010a13a412f40978d9e47241c186ed0516443a02dc049239100e604c803902360e0a01cc0990102025c02c802f00520cbc4c380990046097c27486cf00b603cc1bf844505220e6404280390f8e4874177409782ba095a017c029013204b401780d7004500be017805900520cbc07a835909d602fc004402f813200a402c80970136033c15f91c500be00ba068c2bf0e35033e01480990046033c09681490301033e36d800901a2046c0a485b50656072c11e9201239203a4087833f05d9026e02c86db012e00a404c811d0102033c06f802302ba026c00485b5239208a4080834b067a04ea080c11d02b610fa04dc099010200a404d802281eb026436d82bf017e04a40cd40df8132035e15f80d386fa00ba067c09902c606aa04dc15d0305017e15f871b066e16e4318844080b300a404c80cf00b205b402f820b03ea) (ReplayFast.packedGroup 6 0xfe00d8f871cd900f6002803700920a440368004806f220c010400398de000c615401b800a1b3c3799028800b00dc002803d1f12042400d8103007e0a8463480650eae399201fc00502060a440848037007a3e2463b80651d720114137803e808b00140848037007a3e240818c7700ca3ae4148806f0b1a1be401fc7511d7500f614d82931ccd006e0028109007e0a4400d80050212019c01b8161019600f404d9224807b032420f806a8037001408482910b1a018483340058522006c02289670db600f403c8005060e057a01ec29104aa01bc1fc83dd012600f2022c0370036027c4b680a1008e011414889670db64b0496b83070752066412a80b10536360c7438ea1015e0c9c211844a816339bc6ba8e6b0ec205c4057820108460e4c42a816f1fb6219c9e3837108cd006e01b8291078a006c04f80472581028673c829b1d79027e04f82a50261027e73a82991a290116114829b01e100de74b804511f239b414b8e5b12da3a6c0238205052202cc03c8e7b12ce1b6c9608d7925ae0ea41e280af1c0a3a3421d8171006e080441088551fb61efc06d81950a5a174404f80a081330f1410280c902fe10841f88e90808b081414880991d1a01141fc806f1d22107c06480b30212019c04dd2152635011614892252456011204cc29107e6026491281088127093c190815f00ce011c1c7404582be259c084403da456034c064803d0126108c6eb403d81a648c403c80c9087603541e8815f02460a9414f809b017e00f474380451cb100f621180b101e20ba4166803d0de60f0c36a92d7127220c40208fd70209035606482b901aa4dcc07840d5a46203543a58e8881ab0324211874b05d1034e0379231019210ec75182d901a61bcc3a58ea080df0b7c0db80c8808b1bcc36a92d700de0112069cddb1d1a01bc1fc92351a1e048c02582a5053e3a8472e86d525ae011620c8041008901ae035814127b101ae064806b01a600fc74f406b80963a34687815f053e01ac72e40d388f60b7c20e80d30802284a069c47b08e208ac96d40cb9d6639841508e908193032400080ca81a319b4051868b016e443a067c63300f605e400c87430ad6126c250926e8197045454e40c994f2001c5b44045808a01f40f440c58236234a061c11b0225030608d823a810305a404040bf82ce020203ec07d010102ee0728080817316dc04040b78b620202056c15d010102960a78080814708dc040409d826e020204dc0e1010101e603c844681330aa400d406b80d60c3204bc6d51bf90256006842a811f0034201408d89be1302004c519001102262808008810b140c004408389ee0022034c4fd0011012628780088057141c00440258a1a002200fc4ff0011006600683aa8003000401040178e0a005a000c0010f1a009400688fd02f2100c215879f00d206f431982d528060fb400c801f264600249b185cd00910066336806926f600043fe8025010600ac086813f003101a6000878d0f3e0034215840302f21dac47e866d004a020c0158007031e00249b18069072e1dfc1f68049021a2f6451587b311d64ac2024c38704a20124187406980a2020c336818f001218949b180010f1a1e7c006842b08061ff423d817911fa009420e801d041a1c7403487430b560fb4024827904fa50f4073404980a21c0c3b58597009250b40404069810600ac0038b8f14561ebc08640498e8616c41298f4f050e108c7944025810600ac0008007001a19b460d87fd11fa0144575806912d22eec78980250e863f1c17180810a864dec0244083a1420002039d063004100ae0158020807300242dc80808057014401585590002001c33680390096428439f858506be1c143ad88e111424a3c88a80b9108100e6336800d00561564000873f0f1a306c0bc87fd21421b5c2158f130d661d1437b803907da1e040e680090822063a01cc3fb1f6100ae03185590002001c187866d183601ec8508bbb04fa03f400c80e7031e06c49a28008803300043c6879f221e1bdc0bc876b2142306c01280510cda06f4319926305aa4dec309940324b20fb4040857f0512186c1b2822e802f049c02540018002008401c800d0cda23f40bc86d7085600642e4862b202e10243bf801d00f6005c1d5837b070e126c37b80c30c2610140fd843303f201cc0c784d7034200aa039c1470b79006602881790ed6003447e866d07da006400493630e0601cc93186930d1645c439e857f08f6020c2d8856d0102377ca16807701ee282a041c009000e03ac0f681b5209227ec515407387da006400480510c3605e43b5800d11fa19b4003807700e602049bd8a0901ce0c149ba407380121b5c3b5800d11fa001c08d82091ed216f4a16827d061e06d4247914907562e343bc8386803301440bc876b0cda007c85e818f0102006449f89470219006630d800d11fa001c13e81ed036a123c8a4907d00322e32000c0210072001c039808100023e3c831801f010601dc07389471455020e0bc8631110600342e4877f003a01ec00b822109aa010a03bc1b3000e05e43b59095017901ce062802080c7003447e40398072003400380210cda23f45d290bd003e02044a38ba6807300840318081000200e4006800712c223f403d8ba508f63f1a031c001007200340038961004219b447e817900f62e949bd83ab085611ec0288a1f0f5e)))) (q (q (ReplayFast.packedGroup 5 0xc000835500420094001801d00a218ac0008007003600ec01b80a300f6500c23d8039142e2b7431293588077006c01b80c10006213201bc02121a6009200dc01b004a000c00e803180420fbc20483870031006e01080250cd200a483180210002001c00d819315b9009600380050042000c01b817901da1dac1f68031019a0092018c02100a2000c00e80190cda0004003802901a200c201bc00300020d52012c001000e2dbc2cf80248063285c84c8adc80530164820402580a2063430d9411033d000e010803f007a00ec0188025005200840038041018228245148037000628ac025840b143e06d489a40418822012c010803b081a00f40a1888303ca02a481683d7275d00fe01d80aa807b00f4000800700c62dba01ec0290002001c56e80210076050c01e805b280500f61a880250116006a01dc0310002001c50b802508220144025870900fe178c03683751f3500de02d805e8057306c0644025804200ac02c8031000e0092018c0290002001c1478add00420fb41f581788057008402f80b70036008400080070056498c50b402b8042017c01c802b09c6434c1f6402b8042017c05c8007000900a60ba90a10002001c0148b650ba201dc0104029800e01cc012c001142d006e0008070800b2dbc0008aa880070a4400d800300ea00fc0028025053239cc0978967010100960028003007e01d4148896700510016012802b0192000c002803f012e3814018801b1cda017412380371cf60814148807912ce14246bc80af040200ec746843d075a05c41f4828307ae3a6c7ff8821005a215474984a70f7900ee0028003007e025c7028c6f040a0a441e283f507d20eec74d402b806e39ec001803f0522107404c843a804b0014001803f012e0a4400d8299045238044b38d750402029a001c005052201b4001802506ea00f4052802b0009009601e800502fa3a54012802b80921a34010402580060014367803d052200dc03c801b0b4601042cb809d01761bb46ea81728007001401e8291000601b401b8e7b1af202bc00d8e6d000a040c1488079005600947498e950a6200ec16e85291d3100ee01d80371cf602bc102829100f220c441a8fd71fb612cc06d86c904023a6c1ef8e0480070dd4002803d006e040c162829100f2025c1e2800300de01b4024806900fa04f4043403d852200dc00d80051a1601140fa8d0d1a120c9c1b9809719fa259c673820114f500de00d8005052200f40228119006e07d4686826d19cd00de01e8291000a006c0228119006e39b4114826d1ae900de01b803d0522001400d804502320a64284802980520202022c39f007f00fc14a82991cb5) (ReplayFast.packedGroup 4 0x1074067400f883a0722005c0250036078c01f40018002002c00a80210072016c041801f001e443c02186f511061e8411080c0801f006408a8040800317243048015004200e4009800b00b6007c185802d0066003c00880c3110605e43d08051018227d44a687a9019200041448423188d004e00a802100b602240428027018e004c30485c9005e0122009c015004200e404a866d0016016c02a801f004e220c00980c1068e040c0fb82848017005401080390112020c042801f004e002c02583750bc6011c45e4013809e484405a932e8017008400a805501060214013840f08220114005805303be408401181d702d60e82005c01d0106021400f805903d2002c36e820d219a1d8c3c080430099002e022800b07724e8486687670746004c016405983b2007c44140498ebe040a023c047197632041518c0e8047173c0114047823e4b2a011c5c925aa10440d440158042009c023854900461b6404a84c5011a0054029800b0b56000c1bd879f0df2031a023c6d900c60254262808d002a014c00585ab21a602b406287430461009e03180268003000407f404580020fa2020c001124d00fe0008aaa807b0004557403b80022a5201bc001140100960008a7a80370004523400780020ddc1b28a7a8003018c0004003918247b2000c007000a)) (q (ReplayFast.packedGroup 3 0x43c68021005642840a1800f0036500c01284a30039000600280410076001c010805120c6003403d81790032024401b809508f61dac39e80bd004a198c00080a3039e01141d388c10e861bdc01f81350266050c03a800880030014047800d00a2220c02f814300021c0c00192dc800f00840028007006e0104047809506f608c40bc80510076006c0da802502ae00fc3a18031074e02f494d8044800f006c01d80050cda00a42cf8095011e0104118873d06f601440da8025000e3dfc0ab8811007e239c00b875a803b016c01f4015816e00fa004c00900020442002c1150009004e0f8848d0431001603180048023) (q (ReplayFast.packedGroup 2 0x2405e92632142220c86380370036050c00981cd0029002600190d2800f1a4c001c0010f1a1e7c0018001000e4284005802a800f001c00087410e86002485080c08013001401a803d00a2001c01b80410146006c02680bd0cc6036402b8044800f008411a86330002000c020802b280600440054003800a) (ReplayFast.packedGroup 0 0x115004200040158005004a001c39e80030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31908 : (runProg 6 (evenMask 217) (s31908,get4 s31908 0) p31908).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 51] [40] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 51] [40] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h87 h92 h96 h118 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31908 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3452,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z688,(R (R Z4911 u78 78) u96 96),Z688,Z688⟩,⟨(R u92 Z1395 92),(R Z5854 u124 124),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2228 107),(R Z7174 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z161,Z3633,Z161,Z161⟩,⟨Z959,(R (R Z5108 u78 78) u87 87),Z959,Z959⟩,⟨Z1575,Z6302,Z1575,Z1575⟩,⟨Z2476,(R Z7324 u16 16),Z2476,Z2476⟩⟩,⟨⟨Z323,Z3866,Z323,Z323⟩,⟨Z1112,(R Z5295 u124 124),Z1112,Z1112⟩,⟨Z1875,Z6753,Z1875,Z1875⟩,⟨Z2628,Z7507,Z2628,Z2628⟩⟩,⟨⟨Z459,(R Z4569 u96 96),Z459,Z459⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R Z5578 u87 87) u124 124),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2050,(R Z6926 u16 16),Z2050,Z2050⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3496,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z756,(R Z4999 u124 124),Z756,Z756⟩,⟨Z1468,Z6010,Z1468,Z1468⟩,⟨(R u43 Z2248 43),Z7203,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z189,Z3680,Z189,Z189⟩,⟨Z1002,(R Z5142 u78 78),Z1002,Z1002⟩,⟨(R u64 Z1634 64),Z6402,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2506 113),(R Z7348 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z357,(R Z4110 u124 124),Z357,Z357⟩,⟨(R u118 Z1140 118),(R Z5377 u96 96),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u109 Z1918 109),Z6788,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2700 49),Z7602,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z500,(R Z4737 u87 87),Z500,Z500⟩,⟨Z1302,(R Z5660 u124 124),Z1302,Z1302⟩,⟨(R u56 Z2066 56),Z6964,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3536,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z828 u96 96),(R Z5058 u78 78),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1504,Z6110,Z1504,Z1504⟩,⟨(R u45 Z2306 45),Z7246,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3741,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 Z1029 92),(R Z5167 u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1778,Z6506,Z1778,Z1778⟩,⟨Z2522,Z7400,Z2522,Z2522⟩⟩,⟨⟨Z385,(R Z4276 u96 96),Z385,Z385⟩,⟨Z1162,Z5459,Z1162,Z1162⟩,⟨(R u118 Z1972 118),Z6848,(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u127 Z2827 127),Z7673,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4789 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1330 u28 28),(R Z5712 u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2100 u120 120),Z7003,(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3578,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z908,(R Z5083 u78 78),Z908,Z908⟩,⟨Z1531,Z6202,Z1531,Z1531⟩,⟨(R u45 Z2333 45),(R Z7299 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z285,Z3826,Z285,Z285⟩,⟨Z1076,(R Z5237 u96 96),Z1076,Z1076⟩,⟨Z1840,Z6682,Z1840,Z1840⟩,⟨(R u113 Z2558 113),Z7435,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z401,(R Z4474 u96 96),Z401,Z401⟩,⟨Z1209,(R (R Z5518 u87 87) u124 124),Z1209,Z1209⟩,⟨Z2018,Z6892,Z2018,Z2018⟩,⟨(R u49 Z2902 49),Z7788,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u92 Z605 92),(R Z4859 u96 96),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1358,(R Z5768 u96 96),Z1358,Z1358⟩,⟨Z2199,(R Z7065 u16 16),Z2199,Z2199⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3458,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z695 u16 16),(R Z4927 u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1412,Z5970,Z1412,Z1412⟩,⟨(R u107 Z2233 107),(R Z7179 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z172,Z3641,Z172,Z172⟩,⟨(R Z984 u87 87),(R Z5116 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1583,Z6322,Z1583,Z1583⟩,⟨(R (R Z2484 u111 111) u128 128),(R Z7329 u16 16),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩⟩,⟨⟨Z331,(R Z3978 u78 78),Z331,Z331⟩,⟨Z1124,(R Z5324 u124 124),Z1124,Z1124⟩,⟨Z1880,(R Z6765 u16 16),Z1880,Z1880⟩,⟨Z2648,Z7534,Z2648,Z2648⟩⟩,⟨⟨Z472,(R (R Z4578 u96 96) u124 124),Z472,Z472⟩,⟨Z1254,(R Z5605 u124 124),Z1254,Z1254⟩,⟨Z2054,Z6934,Z2054,Z2054⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3503,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z772 u111 111),(R Z5013 u96 96),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1477,Z6034,Z1477,Z1477⟩,⟨(R u43 Z2252 43),Z7218,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z193,Z3686,Z193,Z193⟩,⟨(R u92 Z1017 92),(R (R Z5149 u78 78) u96 96),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6422,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2510 113),(R Z7363 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z365,(R (R Z4151 u78 78) u96 96),Z365,Z365⟩,⟨Z1150,(R Z5418 u87 87),Z1150,Z1150⟩,⟨(R u109 Z1936 109),Z6801,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2719 113),Z7618,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4751 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1307,(R Z5666 u96 96),Z1307,Z1307⟩,⟨Z2077,Z6969,Z2077,Z2077⟩,(R u64 (R u56 Z3282 56) 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3546,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5064 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1515 u125 125),Z6134,(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨(R u45 Z2311 45),Z7265,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z256,Z3760,Z256,Z256⟩,⟨(R u92 Z1033 92),(R (R Z5175 u78 78) u124 124),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1782,Z6526,Z1782,Z1782⟩,⟨(R u49 Z2530 49),Z7411,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z389,(R Z4358 u124 124),Z389,Z389⟩,⟨Z1166,(R Z5466 u96 96),Z1166,Z1166⟩,⟨(R u118 Z1981 118),Z6853,(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R u56 Z2846 56),Z7699,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4810 u124 124),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 Z1337 92),(R Z5735 u124 124),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7010,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3601,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z924,(R Z5090 u78 78),Z924,Z924⟩,⟨(R Z1541 u62 62),(R Z6234 u16 16),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u109 Z2356 109),(R Z7305 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3830,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1093,(R Z5255 u124 124),Z1093,Z1093⟩,⟨Z1850,Z6718,Z1850,Z1850⟩,⟨(R u49 Z2588 49),Z7454,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z405,(R Z4514 u96 96),Z405,Z405⟩,⟨(R u56 Z1214 56),(R (R Z5532 u87 87) u96 96),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2026,Z6905,Z2026,Z2026⟩,⟨(R Z2942 u125 125),Z7834,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z613,(R Z4863 u96 96),Z613,Z613⟩,⟨(R Z1382 u28 28),(R (R Z5776 u96 96) u124 124),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2204,Z7098,Z2204,Z2204⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3464,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z746 u16 16),Z4946,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u92 Z1453 92),Z5986,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u107 Z2240 107),Z7188,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z178,Z3656,Z178,Z178⟩,⟨Z989,(R (R Z5124 u78 78) u124 124),Z989,Z989⟩,⟨(R Z1594 u63 63),Z6342,(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u49 Z2491 49),(R Z7335 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z348,(R Z4012 u96 96),Z348,Z348⟩,⟨(R u118 Z1130 118),(R (R Z5337 u87 87) u124 124),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1884,(R Z6770 u16 16),Z1884,Z1884⟩,⟨(R (R Z2675 u120 120) u124 124),Z7571,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z481,(R Z4640 u124 124),Z481,Z481⟩,⟨Z1278,(R Z5611 u96 96),Z1278,Z1278⟩,⟨Z2058,Z6940,Z2058,Z2058⟩,(R u64 Z3063 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3521,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z776 u111 111),(R (R Z5018 u96 96) u124 124),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1490,Z6054,Z1490,Z1490⟩,⟨(R u107 Z2273 107),Z7229,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u1 Z206 1),Z3710,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1021,(R (R (R Z5154 u78 78) u96 96) u124 124),Z1021,Z1021⟩,⟨Z1742,Z6438,Z1742,Z1742⟩,⟨(R u113 Z2514 113),(R Z7368 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4172 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1154,(R (R Z5428 u87 87) u124 124),Z1154,Z1154⟩,⟨Z1956,Z6812,Z1956,Z1956⟩,⟨(R u126 (R u118 Z2769 118) 126),Z7652,(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4757 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1315,(R Z5684 u124 124),Z1315,Z1315⟩,⟨Z2084,Z6975,Z2084,Z2084⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3557,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5068 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1519,Z6158,Z1519,Z1519⟩,⟨(R u109 Z2317 109),Z7278,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z265,Z3765,Z265,Z265⟩,⟨Z1042,(R Z5205 u124 124),Z1042,Z1042⟩,⟨(R u43 Z1793 43),Z6582,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2550 113),Z7418,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z393,(R (R Z4384 u87 87) u96 96),Z393,Z393⟩,⟨Z1201,Z5475,Z1201,Z1201⟩,⟨(R u118 Z1986 118),Z6864,(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨(R u56 Z2850 56),Z7721,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4821 u87 87),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1345 92),(R Z5754 u96 96),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2155,Z7022,Z2155,Z2155⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z931,(R Z5097 u78 78),Z931,Z931⟩,⟨Z1550,(R Z6250 u16 16),Z1550,Z1550⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7311 u16 16),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R Z299 u78 78),Z3848,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1097,(R Z5268 u96 96),Z1097,Z1097⟩,⟨Z1860,Z6725,Z1860,Z1860⟩,⟨(R u113 Z2604 113),Z7459,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4544 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1218,(R (R Z5544 u87 87) u96 96),Z1218,Z1218⟩,⟨Z2038,Z6915,Z2038,Z2038⟩,Z2962⟩,⟨⟨(R u45 Z634 45),Z4870,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 Z1387 92),(R Z5793 u124 124),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2212 43),Z7137,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z750,(R (R Z4976 u87 87) u124 124),Z750,Z750⟩,⟨(R (R (R u92 Z1464 92) u96 96) u124 124),Z6005,(R (R (R u92 Z1464 92) u96 96) u124 124),(R (R (R u92 Z1464 92) u96 96) u124 124)⟩,⟨(R u43 Z2244 43),Z7193,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z185,Z3674,Z185,Z185⟩,⟨Z995,(R Z5133 u78 78),Z995,Z995⟩,⟨(R u127 Z1617 127),Z6370,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u49 Z2499 49),(R Z7340 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z352 u87 87),Z4080,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u118 Z1134 118),(R Z5373 u96 96),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1888,Z6781,Z1888,Z1888⟩,⟨(R (R Z2679 u120 120) u124 124),Z7597,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z488,(R Z4684 u124 124),Z488,Z488⟩,⟨Z1286,(R Z5635 u124 124),Z1286,Z1286⟩,⟨Z2062,Z6950,Z2062,Z2062⟩,(R u126 (R u118 Z3204 118) 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3528,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z821,(R Z5039 u124 124),Z821,Z821⟩,⟨Z1497,Z6078,Z1497,Z1497⟩,⟨(R u45 Z2297 45),Z7236,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3716,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1025,(R Z5160 u78 78),Z1025,Z1025⟩,⟨Z1768,Z6470,Z1768,Z1768⟩,⟨(R u113 Z2518 113),(R Z7383 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z381,(R Z4216 u96 96),Z381,Z381⟩,⟨Z1158,(R Z5444 u96 96),Z1158,Z1158⟩,⟨(R Z1966 u54 54),Z6823,(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u126 (R u118 Z2780 118) 126),Z7657,(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4761 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1325,(R Z5708 u96 96),Z1325,Z1325⟩,⟨Z2093,Z6980,Z2093,Z2093⟩,Z3322⟩⟩,⟨⟨⟨Z88,Z3569,Z88,Z88⟩,⟨Z904,(R Z5077 u78 78),Z904,Z904⟩,⟨Z1524,Z6178,Z1524,Z1524⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z7294 u16 16),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z270,Z3794,Z270,Z270⟩,⟨Z1063,(R Z5223 u87 87),Z1063,Z1063⟩,⟨(R u107 Z1827 107),Z6618,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7425,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z397,(R Z4430 u96 96),Z397,Z397⟩,⟨(R u56 Z1205 56),(R Z5496 u124 124),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1996,(R Z6885 u16 16),Z1996,Z1996⟩,⟨(R u64 (R u56 Z2860 56) 64),Z7777,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R u92 Z597 92),(R Z4839 u96 96),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u92 Z1349 92),(R Z5761 u96 96),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2177,(R Z7056 u16 16),Z2177,Z2177⟩,Z3382⟩⟩,⟨⟨⟨Z152,Z3618,Z152,Z152⟩,⟨Z936,(R (R Z5104 u78 78) u87 87),Z936,Z936⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z6282 u16 16),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7318 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z309,Z3860,Z309,Z309⟩,⟨Z1103,(R Z5272 u96 96),Z1103,Z1103⟩,⟨Z1866,Z6739,Z1866,Z1866⟩,⟨(R u113 Z2614 113),Z7489,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4560 u96 96),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1222,(R (R Z5556 u87 87) u124 124),Z1222,Z1222⟩,⟨(R Z2046 u111 111),(R Z6920 u16 16),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u126 Z2979 126)⟩,⟨⟨(R u109 Z663 109),(R Z4886 u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u92 Z1391 92),(R Z5825 u124 124),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2223 43),Z7142,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3454,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z692 u16 16),(R Z4912 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1397,Z5958,Z1397,Z1397⟩,⟨(R u107 Z2229 107),(R Z7175 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z162,Z3635,Z162,Z162⟩,⟨Z960,(R (R Z5109 u78 78) u87 87),Z960,Z960⟩,⟨Z1577,Z6306,Z1577,Z1577⟩,⟨Z2479,(R Z7325 u16 16),Z2479,Z2479⟩⟩,⟨⟨Z326,Z3868,Z326,Z326⟩,⟨(R Z1119 u54 54),(R Z5300 u124 124),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1876,Z6755,Z1876,Z1876⟩,⟨(R u56 Z2645 56),Z7520,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z460,(R Z4570 u96 96),Z460,Z460⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(R Z5588 u96 96),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨Z2051,(R Z6927 u16 16),Z2051,Z2051⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z758,(R Z5002 u96 96),Z758,Z758⟩,⟨Z1471,Z6018,Z1471,Z1471⟩,⟨(R u43 Z2249 43),Z7204,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z190,Z3682,Z190,Z190⟩,⟨Z1005,(R Z5143 u78 78),Z1005,Z1005⟩,⟨(R u64 Z1640 64),Z6406,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2507 113),(R Z7350 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z359,(R Z4112 u124 124),Z359,Z359⟩,⟨(R u118 Z1141 118),(R (R Z5379 u96 96) u124 124),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u109 Z1925 109),Z6794,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7607,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z501,(R Z4741 u96 96),Z501,Z501⟩,⟨Z1304,(R Z5663 u96 96),Z1304,Z1304⟩,⟨(R u56 Z2068 56),Z6965,(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3540,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z829 u78 78) u96 96),(R Z5060 u78 78),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1506,Z6114,Z1506,Z1506⟩,⟨(R u45 Z2308 45),Z7259,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3756,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 Z1030 92),(R (R Z5169 u78 78) u124 124),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1779,Z6510,Z1779,Z1779⟩,⟨(R u49 Z2524 49),Z7402,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z386,Z4296,Z386,Z386⟩,⟨Z1163,(R Z5461 u124 124),Z1163,Z1163⟩,⟨(R u118 Z1975 118),Z6849,(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u127 Z2830 127),Z7676,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u107 Z557 107),Z4793,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 Z1334 92),(R (R Z5714 u96 96) u124 124),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R Z2101 u120 120),Z7004,(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z920,(R (R Z5085 u78 78) u124 124),Z920,Z920⟩,⟨Z1533,Z6214,Z1533,Z1533⟩,⟨(R u45 Z2334 45),(R Z7300 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z286,Z3827,Z286,Z286⟩,⟨(R Z1089 u87 87),(R Z5244 u124 124),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1841,Z6702,Z1841,Z1841⟩,⟨Z2575,Z7436,Z2575,Z2575⟩⟩,⟨⟨Z402,(R Z4476 u96 96),Z402,Z402⟩,⟨(R u56 Z1210 56),(R Z5521 u87 87),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2020,Z6895,Z2020,Z2020⟩,⟨(R u113 Z2921 113),Z7789,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u92 Z607 92),(R Z4860 u96 96),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1360,(R Z5769 u96 96),Z1360,Z1360⟩,⟨Z2201,Z7073,Z2201,Z2201⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3460,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z696,Z4929,Z696,Z696⟩,⟨(R u92 Z1441 92),Z5974,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u107 Z2234 107),(R Z7182 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z173,Z3652,Z173,Z173⟩,⟨(R Z985 u87 87),(R (R Z5117 u78 78) u96 96),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1584,Z6326,Z1584,Z1584⟩,⟨(R (R Z2485 u111 111) u128 128),(R Z7330 u16 16),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩⟩,⟨⟨Z333,(R Z3979 u78 78),Z333,Z333⟩,⟨(R u118 Z1125 118),(R Z5327 u87 87),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1881,(R Z6766 u16 16),Z1881,Z1881⟩,⟨Z2652,Z7536,Z2652,Z2652⟩⟩,⟨⟨Z475,(R (R Z4580 u96 96) u124 124),Z475,Z475⟩,⟨Z1255,(R Z5608 u96 96),Z1255,Z1255⟩,⟨(R u56 Z2055 56),Z6935,(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z773 u111 111),(R Z5014 u96 96),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1487,(R Z6038 u16 16),Z1487,Z1487⟩,⟨(R u107 Z2269 107),Z7222,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z194,Z3688,Z194,Z194⟩,⟨Z1018,(R (R Z5150 u78 78) u96 96),Z1018,Z1018⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6426,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),(R Z7364 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z366,(R (R Z4152 u78 78) u96 96),Z366,Z366⟩,⟨Z1151,(R Z5420 u87 87),Z1151,Z1151⟩,⟨Z1939,Z6806,Z1939,Z1939⟩,⟨(R u113 Z2720 113),Z7624,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4752 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1312,(R Z5667 u96 96),Z1312,Z1312⟩,⟨Z2079,Z6971,Z2079,Z2079⟩,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3550,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5065 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1516 u125 125),Z6138,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u45 Z2312 45),Z7267,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z261,Z3761,Z261,Z261⟩,⟨Z1034,(R (R Z5180 u78 78) u124 124),Z1034,Z1034⟩,⟨Z1784,Z6570,Z1784,Z1784⟩,⟨(R u49 Z2531 49),Z7412,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z390,(R Z4360 u124 124),Z390,Z390⟩,⟨Z1167,(R Z5467 u96 96),Z1167,Z1167⟩,⟨Z1982,Z6854,Z1982,Z1982⟩,⟨(R u56 Z2847 56),Z7703,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4814 u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1341,(R Z5740 u124 124),Z1341,Z1341⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7016,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3602,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z926,(R Z5091 u78 78),Z926,Z926⟩,⟨(R Z1543 u62 62),(R Z6238 u16 16),(R Z1543 u62 62),(R Z1543 u62 62)⟩,⟨(R u109 Z2357 109),(R Z7307 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z296,Z3842,Z296,Z296⟩,⟨(R Z1094 u87 87),(R Z5258 u96 96),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1853,Z6719,Z1853,Z1853⟩,⟨(R u49 Z2591 49),Z7455,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z406,Z4532,Z406,Z406⟩,⟨Z1215,(R (R Z5539 u87 87) u124 124),Z1215,Z1215⟩,⟨Z2028,Z6906,Z2028,Z2028⟩,⟨Z2946,Z7835,Z2946,Z2946⟩⟩,⟨⟨Z618,(R (R Z4865 u96 96) u124 124),Z618,Z618⟩,⟨(R Z1383 u28 28),(R (R Z5780 u96 96) u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2205,Z7109,Z2205,Z2205⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z747 u16 16),(R Z4956 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R u92 Z1460 92) u96 96),Z5994,(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨(R (R u107 Z2241 107) u111 111),Z7189,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨Z179,Z3660,Z179,Z179⟩,⟨Z990,(R Z5127 u78 78),Z990,Z990⟩,⟨Z1610,Z6350,Z1610,Z1610⟩,⟨(R u49 Z2492 49),(R Z7336 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4038 u124 124),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u118 Z1131 118),(R Z5342 u96 96),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1885,(R Z6773 u16 16),Z1885,Z1885⟩,⟨(R (R Z2676 u120 120) u124 124),Z7572,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z483,(R Z4664 u124 124),Z483,Z483⟩,⟨Z1279,(R Z5612 u96 96),Z1279,Z1279⟩,⟨(R u56 Z2059 56),Z6941,(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R Z3076 u28 28)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3522,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z808,Z5023,Z808,Z808⟩,⟨Z1493,Z6058,Z1493,Z1493⟩,⟨(R u107 Z2275 107),Z7230,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u65 Z221 65),Z3712,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1022,(R Z5157 u78 78),Z1022,Z1022⟩,⟨Z1754,Z6442,Z1754,Z1754⟩,⟨(R u113 Z2515 113),(R Z7372 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4178 u78 78) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1155,(R Z5433 u96 96),Z1155,Z1155⟩,⟨Z1961,Z6813,Z1961,Z1961⟩,⟨(R u118 Z2770 118),Z7653,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4758 u78 78) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1316,(R Z5690 u124 124),Z1316,Z1316⟩,⟨Z2086,Z6976,Z2086,Z2086⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3559,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5070 u78 78) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1520,Z6162,Z1520,Z1520⟩,⟨(R u109 Z2322 109),Z7281,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z267,Z3769,Z267,Z267⟩,⟨Z1044,(R Z5212 u96 96),Z1044,Z1044⟩,⟨(R u107 Z1815 107),Z6590,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),Z7420,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z394,(R Z4404 u87 87),Z394,Z394⟩,⟨Z1202,(R Z5478 u124 124),Z1202,Z1202⟩,⟨(R u118 Z1988 118),Z6869,(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨(R u64 (R u56 Z2857 56) 64),Z7770,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4823 u87 87) u124 124),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1346 92),(R Z5755 u96 96),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2174,Z7041,Z2174,Z2174⟩,Z3376⟩⟩,⟨⟨⟨Z139,Z3614,Z139,Z139⟩,⟨Z932,(R (R Z5099 u78 78) u124 124),Z932,Z932⟩,⟨(R u126 Z1552 126),(R Z6258 u16 16),(R u126 Z1552 126),(R u126 Z1552 126)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7314 u16 16),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨Z1098,(R Z5269 u96 96),Z1098,Z1098⟩,⟨Z1862,Z6726,Z1862,Z1862⟩,⟨(R u113 Z2605 113),Z7466,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z429,(R Z4554 u96 96),Z429,Z429⟩,⟨(R u56 Z1219 56),(R (R Z5545 u87 87) u96 96),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2041,(R Z6917 u16 16),Z2041,Z2041⟩,(R Z2968 u62 62)⟩,⟨⟨(R u109 Z657 109),(R Z4873 u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 Z1388 92),(R Z5804 u124 124),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2213 43),Z7138,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z752,(R Z4981 u96 96),Z752,Z752⟩,⟨(R (R (R u92 Z1465 92) u96 96) u124 124),Z6006,(R (R (R u92 Z1465 92) u96 96) u124 124),(R (R (R u92 Z1465 92) u96 96) u124 124)⟩,⟨(R u43 Z2245 43),Z7194,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z186,Z3675,Z186,Z186⟩,⟨Z996,(R (R Z5135 u78 78) u124 124),Z996,Z996⟩,⟨(R (R Z1619 u87 87) u96 96),Z6374,(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u49 Z2500 49),(R Z7341 u16 16),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z353,(R Z4082 u96 96),Z353,Z353⟩,⟨(R u118 Z1136 118),(R Z5374 u96 96),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z1889,Z6784,Z1889,Z1889⟩,⟨(R (R Z2680 u120 120) u124 124),Z7598,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z489,(R Z4698 u124 124),Z489,Z489⟩,⟨Z1287,(R Z5640 u124 124),Z1287,Z1287⟩,⟨(R u56 Z2063 56),Z6959,(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3531,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z824 u78 78) u96 96),Z5042,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1498,Z6094,Z1498,Z1498⟩,⟨(R u45 Z2299 45),Z7239,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3719,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u92 Z1026 92),(R (R Z5162 u78 78) u124 124),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1769,Z6474,Z1769,Z1769⟩,⟨(R u113 Z2519 113),(R Z7389 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z382,(R Z4242 u124 124),Z382,Z382⟩,⟨Z1159,Z5449,Z1159,Z1159⟩,⟨(R Z1967 u54 54),Z6824,(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R (R u118 Z2783 118) u120 120),Z7661,(R (R u118 Z2783 118) u120 120),(R (R u118 Z2783 118) u120 120)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4765 u78 78) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1326,(R Z5709 u96 96),Z1326,Z1326⟩,⟨(R Z2096 u120 120),Z6987,(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z905,(R (R Z5078 u78 78) u96 96),Z905,Z905⟩,⟨Z1525,Z6182,Z1525,Z1525⟩,⟨Z2329,(R Z7295 u16 16),Z2329,Z2329⟩⟩,⟨⟨Z272,Z3799,Z272,Z272⟩,⟨Z1064,(R Z5224 u87 87),Z1064,Z1064⟩,⟨(R u107 Z1828 107),Z6634,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7428,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z398,Z4452,Z398,Z398⟩,⟨Z1206,(R Z5500 u124 124),Z1206,Z1206⟩,⟨Z2006,Z6886,Z2006,Z2006⟩,⟨(R u56 (R Z2863 u54 54) 56),Z7782,(R u56 (R Z2863 u54 54) 56),(R u56 (R Z2863 u54 54) 56)⟩⟩,⟨⟨(R u92 Z599 92),(R Z4846 u124 124),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1350,(R Z5762 u96 96),Z1350,Z1350⟩,⟨Z2178,(R Z7057 u16 16),Z2178,Z2178⟩,Z3388⟩⟩,⟨⟨⟨Z158,Z3619,Z158,Z158⟩,⟨Z941,(R (R (R Z5105 u78 78) u87 87) u96 96),Z941,Z941⟩,⟨Z1572,(R Z6286 u16 16),Z1572,Z1572⟩,⟨Z2435,(R Z7320 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z310,Z3861,Z310,Z310⟩,⟨Z1106,(R (R Z5274 u96 96) u124 124),Z1106,Z1106⟩,⟨Z1870,Z6742,Z1870,Z1870⟩,⟨(R u113 Z2616 113),Z7492,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4564 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1239,(R (R Z5563 u87 87) u124 124),Z1239,Z1239⟩,⟨(R Z2047 u111 111),(R Z6921 u16 16),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u126 Z2989 126)⟩,⟨⟨(R u109 Z664 109),(R Z4891 u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u92 Z1392 92),(R Z5829 u124 124),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 Z2224 43),Z7160,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3455,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z693 u16 16),(R Z4913 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1398,Z5962,Z1398,Z1398⟩,⟨(R u107 Z2230 107),(R Z7176 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z164,Z3637,Z164,Z164⟩,⟨Z962,(R (R (R Z5112 u78 78) u87 87) u124 124),Z962,Z962⟩,⟨Z1578,Z6314,Z1578,Z1578⟩,⟨(R (R Z2482 u111 111) u128 128),(R Z7326 u16 16),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨Z328,Z3875,Z328,Z328⟩,⟨(R Z1121 u54 54),(R Z5304 u124 124),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1877,Z6758,Z1877,Z1877⟩,⟨(R u56 Z2646 56),Z7531,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z463,(R Z4571 u96 96),Z463,Z463⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),(R Z5595 u124 124),(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩,⟨(R u56 Z2052 56),(R Z6930 u16 16),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u43 Z3009 43)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3500,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z764,(R Z5009 u124 124),Z764,Z764⟩,⟨Z1474,Z6022,Z1474,Z1474⟩,⟨(R u43 Z2250 43),Z7213,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z191,Z3683,Z191,Z191⟩,⟨Z1008,(R (R Z5145 u78 78) u124 124),Z1008,Z1008⟩,⟨(R (R Z1646 u16 16) u28 28),Z6414,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u113 Z2508 113),(R Z7351 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z360,(R Z4148 u78 78),Z360,Z360⟩,⟨Z1142,Z5384,Z1142,Z1142⟩,⟨(R u109 Z1930 109),Z6797,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7612,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z505,Z4745,Z505,Z505⟩,⟨Z1305,(R Z5664 u96 96),Z1305,Z1305⟩,⟨(R u56 Z2069 56),Z6966,(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3543,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5061 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1509,Z6118,Z1509,Z1509⟩,⟨(R u45 Z2309 45),Z7260,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z244,Z3758,Z244,Z244⟩,⟨Z1031,(R Z5172 u78 78),Z1031,Z1031⟩,⟨Z1780,Z6514,Z1780,Z1780⟩,⟨(R u49 Z2525 49),Z7406,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z387,(R Z4314 u87 87),Z387,Z387⟩,⟨Z1164,(R Z5464 u96 96),Z1164,Z1164⟩,⟨Z1976,Z6850,Z1976,Z1976⟩,⟨(R (R Z2836 u87 87) u120 120),Z7679,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z559,(R Z4803 u96 96),Z559,Z559⟩,⟨(R u92 Z1335 92),Z5719,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7006,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z921,(R (R Z5088 u78 78) u87 87),Z921,Z921⟩,⟨Z1536,Z6222,Z1536,Z1536⟩,⟨(R u45 Z2336 45),(R Z7301 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z289,Z3828,Z289,Z289⟩,⟨(R Z1090 u87 87),Z5247,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1847,Z6713,Z1847,Z1847⟩,⟨(R u49 Z2576 49),Z7438,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z403,Z4496,Z403,Z403⟩,⟨(R u56 Z1211 56),(R (R Z5522 u87 87) u96 96),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2021,(R Z6901 u16 16),Z2021,Z2021⟩,⟨(R u113 Z2928 113),Z7818,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u92 Z608 92),(R Z4861 u96 96),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1371,(R (R Z5771 u96 96) u124 124),Z1371,Z1371⟩,⟨Z2202,Z7086,Z2202,Z2202⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3462,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z697 u16 16),(R Z4934 u124 124),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u92 Z1442 92),Z5978,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u107 Z2238 107),(R Z7183 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z176,Z3653,Z176,Z176⟩,⟨Z986,(R Z5120 u78 78),Z986,Z986⟩,⟨Z1586,Z6330,Z1586,Z1586⟩,⟨(R (R Z2486 u111 111) u128 128),(R Z7332 u16 16),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨Z335,(R Z3980 u78 78),Z335,Z335⟩,⟨Z1127,(R (R Z5330 u87 87) u96 96),Z1127,Z1127⟩,⟨Z1882,(R Z6767 u16 16),Z1882,Z1882⟩,⟨Z2664,Z7567,Z2664,Z2664⟩⟩,⟨⟨Z478,(R Z4612 u124 124),Z478,Z478⟩,⟨Z1275,(R Z5609 u96 96),Z1275,Z1275⟩,⟨Z2056,Z6937,Z2056,Z2056⟩,(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨⟨Z35,Z3517,Z35,Z35⟩,⟨(R Z774 u111 111),(R Z5015 u96 96),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1488,Z6042,Z1488,Z1488⟩,⟨(R u107 Z2270 107),Z7225,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3707,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1019,(R (R Z5151 u78 78) u96 96),Z1019,Z1019⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6429,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),(R Z7365 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z369,(R Z4158 u78 78),Z369,Z369⟩,⟨Z1152,(R (R Z5421 u87 87) u96 96),Z1152,Z1152⟩,⟨Z1943,Z6809,Z1943,Z1943⟩,⟨(R u113 Z2726 113),Z7634,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4753 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1313,(R (R Z5669 u96 96) u124 124),Z1313,Z1313⟩,⟨Z2080,Z6973,Z2080,Z2080⟩,(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3553,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5066 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1517 u125 125),Z6149,(R Z1517 u125 125),(R Z1517 u125 125)⟩,⟨(R u109 Z2314 109),Z7270,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z262,Z3763,Z262,Z262⟩,⟨(R u92 Z1035 92),(R (R Z5184 u78 78) u124 124),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u43 Z1789 43),Z6574,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),Z7414,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z391,(R Z4378 u87 87),Z391,Z391⟩,⟨Z1172,(R Z5468 u96 96),Z1172,Z1172⟩,⟨(R u118 Z1983 118),Z6857,(R u118 Z1983 118),(R u118 Z1983 118)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z7710,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4815 u87 87),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1342,(R Z5744 u124 124),Z1342,Z1342⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7017,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3603,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z927,(R (R Z5092 u78 78) u96 96),Z927,Z927⟩,⟨(R Z1544 u62 62),(R Z6242 u16 16),(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7308 u16 16),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R Z297 u78 78),Z3845,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1095,Z5262,Z1095,Z1095⟩,⟨Z1856,Z6722,Z1856,Z1856⟩,⟨(R u113 Z2602 113),Z7456,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4536,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u56 Z1216 56),(R (R Z5542 u87 87) u96 96),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2032,Z6908,Z2032,Z2032⟩,Z2949⟩,⟨⟨(R u45 Z622 45),Z4868,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1385 u28 28),Z5789,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2206,Z7112,Z2206,Z2206⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z748 u16 16),(R Z4963 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R u92 Z1461 92) u96 96) u124 124),Z5998,(R (R (R u92 Z1461 92) u96 96) u124 124),(R (R (R u92 Z1461 92) u96 96) u124 124)⟩,⟨Z2242,Z7190,Z2242,Z2242⟩⟩,⟨⟨Z183,Z3671,Z183,Z183⟩,⟨Z992,(R (R Z5128 u78 78) u96 96),Z992,Z992⟩,⟨(R u127 Z1611 127),Z6358,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u49 Z2495 49),(R Z7337 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4040 u124 124),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1132,Z5346,Z1132,Z1132⟩,⟨Z1886,(R Z6774 u16 16),Z1886,Z1886⟩,⟨(R Z2677 u120 120),Z7573,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z484,Z4676,Z484,Z484⟩,⟨Z1281,(R (R Z5614 u96 96) u124 124),Z1281,Z1281⟩,⟨Z2060,Z6943,Z2060,Z2060⟩,(R u126 (R u118 Z3201 118) 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3524,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z810,(R Z5026 u124 124),Z810,Z810⟩,⟨Z1494,Z6066,Z1494,Z1494⟩,⟨(R u107 Z2277 107),Z7232,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3713,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 Z1023 92),(R Z5158 u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1755,Z6458,Z1755,Z1755⟩,⟨(R u113 Z2516 113),(R Z7375 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4180 u78 78) u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1156,(R Z5440 u124 124),Z1156,Z1156⟩,⟨(R Z1964 u54 54),Z6820,(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u126 (R u118 Z2777 118) 126),Z7654,(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4759 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1317,(R Z5695 u124 124),Z1317,Z1317⟩,⟨Z2088,Z6977,Z2088,Z2088⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3560,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z883,(R (R Z5074 u78 78) u87 87),Z883,Z883⟩,⟨Z1521,(R Z6170 u16 16),Z1521,Z1521⟩,⟨(R u109 Z2324 109),Z7285,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z268,Z3773,Z268,Z268⟩,⟨Z1056,Z5217,Z1056,Z1056⟩,⟨(R u107 Z1818 107),Z6594,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2552 113),Z7421,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z395,(R (R Z4410 u87 87) u124 124),Z395,Z395⟩,⟨Z1203,(R Z5485 u124 124),Z1203,Z1203⟩,⟨(R u118 Z1989 118),Z6871,(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨(R u64 (R u56 Z2858 56) 64),Z7773,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z592,(R Z4828 u96 96),Z592,Z592⟩,⟨(R u92 Z1347 92),(R Z5756 u96 96),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2175,(R Z7054 u16 16),Z2175,Z2175⟩,Z3378⟩⟩,⟨⟨⟨Z141,Z3615,Z141,Z141⟩,⟨Z933,(R (R Z5102 u78 78) u87 87),Z933,Z933⟩,⟨(R u126 Z1554 126),(R Z6266 u16 16),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7315 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z304,Z3858,Z304,Z304⟩,⟨Z1100,(R Z5270 u96 96),Z1100,Z1100⟩,⟨Z1863,(R Z6732 u16 16),Z1863,Z1863⟩,⟨(R u113 Z2612 113),Z7474,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4556 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u56 Z1220 56),(R (R Z5546 u87 87) u96 96),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R Z2043 u111 111),(R Z6918 u16 16),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R Z2971 u62 62)⟩,⟨⟨(R u109 Z659 109),Z4876,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u92 Z1389 92),(R Z5808 u124 124),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 Z2214 43),Z7139,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3493,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z753,(R Z4988 u124 124),Z753,Z753⟩,⟨Z1466,Z6007,Z1466,Z1466⟩,⟨(R u43 Z2246 43),Z7196,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z187,Z3677,Z187,Z187⟩,⟨Z999,(R (R Z5138 u78 78) u96 96),Z999,Z999⟩,⟨Z1627,Z6378,Z1627,Z1627⟩,⟨(R u49 Z2502 49),(R Z7344 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z354,(R Z4084 u96 96),Z354,Z354⟩,⟨(R u118 Z1137 118),(R Z5375 u96 96),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u45 Z1892 45),Z6786,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2681,Z7599,Z2681,Z2681⟩⟩,⟨⟨Z495,(R Z4700 u124 124),Z495,Z495⟩,⟨Z1293,(R Z5644 u124 124),Z1293,Z1293⟩,⟨Z2064,Z6960,Z2064,Z2064⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3533,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z826 u78 78) u96 96),(R Z5044 u124 124),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1500,Z6102,Z1500,Z1500⟩,⟨(R u45 Z2300 45),Z7240,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3721,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1027,(R Z5165 u78 78),Z1027,Z1027⟩,⟨Z1771,Z6498,Z1771,Z1771⟩,⟨(R u113 Z2520 113),(R Z7390 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z383,(R Z4244 u124 124),Z383,Z383⟩,⟨Z1160,(R Z5451 u124 124),Z1160,Z1160⟩,⟨(R Z1969 u54 54),Z6830,(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨Z2787,Z7667,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z548 107),(R Z4774 u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1327,(R Z5710 u96 96),Z1327,Z1327⟩,⟨(R Z2098 u120 120),Z7001,(R Z2098 u120 120),(R Z2098 u120 120)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3574,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z906,(R Z5079 u78 78),Z906,Z906⟩,⟨Z1527,Z6190,Z1527,Z1527⟩,⟨(R u45 Z2330 45),(R Z7296 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z273,Z3800,Z273,Z273⟩,⟨Z1065,(R (R Z5225 u87 87) u96 96),Z1065,Z1065⟩,⟨Z1833,Z6653,Z1833,Z1833⟩,⟨(R u113 Z2556 113),Z7429,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z399,(R Z4460 u124 124),Z399,Z399⟩,⟨Z1207,(R (R Z5511 u87 87) u96 96),Z1207,Z1207⟩,⟨Z2015,Z6888,Z2015,Z2015⟩,⟨Z2893,Z7784,Z2893,Z2893⟩⟩,⟨⟨Z602,(R Z4849 u96 96),Z602,Z602⟩,⟨Z1352,(R Z5763 u96 96),Z1352,Z1352⟩,⟨Z2179,(R Z7059 u16 16),Z2179,Z2179⟩,Z3392⟩⟩,⟨⟨⟨Z159,Z3620,Z159,Z159⟩,⟨Z957,(R (R Z5106 u78 78) u87 87),Z957,Z957⟩,⟨Z1573,Z6294,Z1573,Z1573⟩,⟨(R u64 Z2452 64),(R Z7321 u16 16),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z320,Z3862,Z320,Z320⟩,⟨Z1107,(R Z5282 u124 124),Z1107,Z1107⟩,⟨Z1873,(R Z6748 u16 16),Z1873,Z1873⟩,⟨(R u113 Z2617 113),Z7503,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4566 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1248 u87 87) u96 96),(R (R Z5569 u87 87) u124 124),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨(R Z2048 u111 111),(R Z6923 u16 16),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u126 Z2990 126)⟩,⟨⟨(R Z665 u78 78),(R Z4895 u124 124),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1393 92),(R Z5840 u124 124),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2225 43),Z7164,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3456,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z694 u16 16),(R (R Z4918 u78 78) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1403,(R Z5966 u16 16),Z1403,Z1403⟩,⟨(R u107 Z2232 107),(R Z7177 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z165,Z3639,Z165,Z165⟩,⟨(R Z983 u87 87),(R Z5115 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1580,Z6318,Z1580,Z1580⟩,⟨(R Z2483 u111 111),(R Z7327 u16 16),(R Z2483 u111 111),(R Z2483 u111 111)⟩⟩,⟨⟨Z330,Z3881,Z330,Z330⟩,⟨Z1122,(R Z5317 u96 96),Z1122,Z1122⟩,⟨Z1879,(R Z6764 u16 16),Z1879,Z1879⟩,⟨(R u56 Z2647 56),Z7533,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z471,(R Z4572 u96 96),Z471,Z471⟩,⟨(R (R Z1253 u96 96) u120 120),(R Z5598 u96 96),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨Z2053,Z6933,Z2053,Z2053⟩,(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3501,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z767,(R Z5012 u96 96),Z767,Z767⟩,⟨Z1475,Z6030,Z1475,Z1475⟩,⟨(R u43 Z2251 43),Z7215,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z192,Z3684,Z192,Z192⟩,⟨Z1016,(R (R Z5148 u78 78) u96 96),Z1016,Z1016⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6418,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2509 113),(R Z7362 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z363,(R (R Z4150 u78 78) u96 96),Z363,Z363⟩,⟨Z1149,(R Z5409 u124 124),Z1149,Z1149⟩,⟨(R u109 Z1931 109),Z6800,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z7613,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4748 u124 124),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1306,(R Z5665 u96 96),Z1306,Z1306⟩,⟨Z2076,Z6968,Z2076,Z2076⟩,(R u64 (R u56 Z3281 56) 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3545,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5063 u78 78) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1514 u125 125),Z6126,(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨(R u45 Z2310 45),Z7263,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z247,Z3759,Z247,Z247⟩,⟨(R u92 Z1032 92),(R Z5173 u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1781,Z6522,Z1781,Z1781⟩,⟨(R u49 Z2526 49),Z7409,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z388,Z4352,Z388,Z388⟩,⟨Z1165,(R Z5465 u96 96),Z1165,Z1165⟩,⟨(R u118 Z1979 118),Z6851,(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R u64 (R u56 Z2845 56) 64),Z7680,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z565,Z4808,Z565,Z565⟩,⟨(R u92 Z1336 92),(R Z5729 u124 124),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7007,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3598,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z923,(R Z5089 u78 78),Z923,Z923⟩,⟨Z1540,Z6226,Z1540,Z1540⟩,⟨(R u45 Z2338 45),(R Z7302 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3829,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1091 u87 87),(R Z5248 u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1849,(R Z6715 u16 16),Z1849,Z1849⟩,⟨(R u49 Z2579 49),Z7442,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z404,(R Z4504 u124 124),Z404,Z404⟩,⟨Z1213,(R (R Z5529 u87 87) u124 124),Z1213,Z1213⟩,⟨Z2025,Z6902,Z2025,Z2025⟩,⟨(R u113 Z2934 113),Z7825,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u92 Z610 92),(R Z4862 u96 96),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R Z1381 u28 28),(R Z5774 u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2203,Z7095,Z2203,Z2203⟩,Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3463,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z724,(R Z4942 u96 96),Z724,Z724⟩,⟨(R u92 Z1447 92),Z5982,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u107 Z2239 107),(R Z7186 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z177,Z3654,Z177,Z177⟩,⟨(R Z988 u87 87),(R Z5122 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1589,Z6338,Z1589,Z1589⟩,⟨(R u49 Z2490 49),(R Z7334 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4010 u96 96),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u118 Z1128 118),(R Z5335 u87 87),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1883,(R Z6768 u16 16),Z1883,Z1883⟩,⟨Z2670,Z7569,Z2670,Z2670⟩⟩,⟨⟨Z480,(R Z4638 u124 124),Z480,Z480⟩,⟨Z1276,(R Z5610 u96 96),Z1276,Z1276⟩,⟨(R u56 Z2057 56),Z6939,(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3519,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z775 u111 111),(R Z5016 u96 96),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1489,Z6050,Z1489,Z1489⟩,⟨(R u107 Z2272 107),Z7227,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u1 Z200 1),Z3708,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u92 Z1020 92),(R (R Z5152 u78 78) u96 96),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1731,Z6430,Z1731,Z1731⟩,⟨(R u113 Z2513 113),(R Z7367 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z372,(R Z4170 u78 78),Z372,Z372⟩,⟨Z1153,(R Z5426 u87 87),Z1153,Z1153⟩,⟨Z1950,Z6811,Z1950,Z1950⟩,⟨(R u126 (R u118 Z2768 118) 126),Z7641,(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4754 u78 78) u87 87),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1314,(R Z5677 u124 124),Z1314,Z1314⟩,⟨Z2082,Z6974,Z2082,Z2082⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3555,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5067 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1518 u125 125),Z6150,(R Z1518 u125 125),(R Z1518 u125 125)⟩,⟨(R u109 Z2315 109),Z7273,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z263,Z3764,Z263,Z263⟩,⟨Z1038,(R Z5198 u96 96),Z1038,Z1038⟩,⟨(R u43 Z1792 43),Z6578,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7417,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z392,(R (R Z4382 u87 87) u96 96),Z392,Z392⟩,⟨Z1173,(R (R Z5470 u96 96) u124 124),Z1173,Z1173⟩,⟨(R u118 Z1985 118),Z6863,(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z7718,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4816 u87 87) u96 96),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1344 92),(R Z5753 u96 96),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7020,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3606,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z930,(R Z5096 u78 78),Z930,Z930⟩,⟨(R Z1545 u62 62),(R Z6246 u16 16),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R u109 Z2360 109),(R Z7309 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3847,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1096,(R Z5265 u124 124),Z1096,Z1096⟩,⟨Z1858,Z6724,Z1858,Z1858⟩,⟨(R u113 Z2603 113),Z7458,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4542 u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u56 Z1217 56),(R (R Z5543 u87 87) u96 96),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2034,Z6912,Z2034,Z2034⟩,Z2960⟩,⟨⟨(R u45 Z628 45),Z4869,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1386,Z5790,Z1386,Z1386⟩,⟨(R u43 Z2211 43),Z7113,(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z749 u16 16),(R (R Z4969 u87 87) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R (R u92 Z1462 92) u96 96) u124 124),Z6002,(R (R (R u92 Z1462 92) u96 96) u124 124),(R (R (R u92 Z1462 92) u96 96) u124 124)⟩,⟨(R u43 Z2243 43),Z7191,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z184,Z3672,Z184,Z184⟩,⟨Z993,(R Z5132 u78 78),Z993,Z993⟩,⟨(R u127 Z1614 127),Z6366,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u49 Z2496 49),(R Z7338 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4052 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1133,(R Z5363 u96 96),Z1133,Z1133⟩,⟨Z1887,Z6779,Z1887,Z1887⟩,⟨(R Z2678 u124 124),Z7576,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z485,(R Z4682 u124 124),Z485,Z485⟩,⟨Z1284,(R Z5629 u124 124),Z1284,Z1284⟩,⟨(R u56 Z2061 56),Z6944,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u126 (R u118 Z3202 118) 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3527,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z812,(R Z5033 u124 124),Z812,Z812⟩,⟨Z1495,Z6074,Z1495,Z1495⟩,⟨(R Z2294 u124 124),Z7233,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3715,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 Z1024 92),(R Z5159 u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1756,Z6466,Z1756,Z1756⟩,⟨(R u113 Z2517 113),(R Z7378 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z380,(R Z4214 u96 96),Z380,Z380⟩,⟨Z1157,Z5443,Z1157,Z1157⟩,⟨Z1965,Z6822,Z1965,Z1965⟩,⟨(R u126 (R u118 Z2778 118) 126),Z7655,(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4760 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1324,(R Z5699 u124 124),Z1324,Z1324⟩,⟨Z2090,Z6979,Z2090,Z2090⟩,Z3321⟩⟩,⟨⟨⟨Z87,Z3564,Z87,Z87⟩,⟨Z894,(R Z5075 u78 78),Z894,Z894⟩,⟨Z1522,Z6174,Z1522,Z1522⟩,⟨(R u109 Z2326 109),(R Z7293 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z269,Z3774,Z269,Z269⟩,⟨Z1057,(R Z5219 u124 124),Z1057,Z1057⟩,⟨(R u107 Z1819 107),Z6610,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7423,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z396,(R (R Z4412 u87 87) u124 124),Z396,Z396⟩,⟨Z1204,(R Z5491 u124 124),Z1204,Z1204⟩,⟨Z1991,Z6872,Z1991,Z1991⟩,⟨(R u56 Z2859 56),Z7776,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u92 Z594 92),(R Z4835 u124 124),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1348 92),(R (R Z5758 u96 96) u124 124),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2176,(R Z7055 u16 16),Z2176,Z2176⟩,Z3380⟩⟩,⟨⟨⟨Z151,Z3616,Z151,Z151⟩,⟨Z934,(R (R Z5103 u78 78) u87 87),Z934,Z934⟩,⟨(R u126 Z1563 126),(R Z6274 u16 16),(R u126 Z1563 126),(R u126 Z1563 126)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7317 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z308,Z3859,Z308,Z308⟩,⟨Z1101,(R Z5271 u96 96),Z1101,Z1101⟩,⟨Z1864,Z6736,Z1864,Z1864⟩,⟨(R u113 Z2613 113),Z7477,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4558 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u56 Z1221 56),(R (R (R Z5548 u87 87) u96 96) u124 124),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R Z2044 u111 111),(R Z6919 u16 16),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u126 Z2978 126)⟩,⟨⟨(R u109 Z660 109),(R Z4880 u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u92 Z1390 92),(R Z5820 u124 124),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2222 43),Z7140,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z755,(R Z4992 u96 96),Z755,Z755⟩,⟨Z1467,Z6009,Z1467,Z1467⟩,⟨(R u43 Z2247 43),Z7200,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z188,Z3679,Z188,Z188⟩,⟨Z1001,(R Z5141 u78 78),Z1001,Z1001⟩,⟨(R u64 Z1629 64),Z6382,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u49 Z2505 49),(R Z7345 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z356,Z4104,Z356,Z356⟩,⟨(R u118 Z1139 118),(R Z5376 u96 96),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u45 Z1898 45),Z6787,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2694 49),Z7600,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z499,(R Z4733 u78 78),Z499,Z499⟩,⟨Z1301,(R Z5653 u96 96),Z1301,Z1301⟩,⟨(R u56 Z2065 56),Z6962,(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3534,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z827 u78 78) u96 96),(R Z5048 u124 124),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1503,(R Z6106 u16 16),Z1503,Z1503⟩,⟨(R u45 Z2301 45),Z7242,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3735,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1028,(R Z5166 u78 78),Z1028,Z1028⟩,⟨Z1772,Z6502,Z1772,Z1772⟩,⟨(R u113 Z2521 113),Z7399,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z384,(R Z4259 u87 87),Z384,Z384⟩,⟨Z1161,(R Z5454 u96 96),Z1161,Z1161⟩,⟨Z1970,Z6833,Z1970,Z1970⟩,⟨(R u56 Z2797 56),Z7668,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4781 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1329 u28 28),(R Z5711 u96 96),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R Z2099 u120 120),Z7002,(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z907,(R Z5082 u78 78),Z907,Z907⟩,⟨Z1530,Z6198,Z1530,Z1530⟩,⟨(R u45 Z2331 45),(R Z7298 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z277,Z3823,Z277,Z277⟩,⟨Z1067,(R (R Z5232 u87 87) u124 124),Z1067,Z1067⟩,⟨Z1837,Z6654,Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z7432,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z400,Z4472,Z400,Z400⟩,⟨(R u56 Z1208 56),(R Z5515 u87 87),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2017,Z6889,Z2017,Z2017⟩,⟨(R u49 Z2898 49),Z7785,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u92 Z603 92),(R Z4856 u124 124),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1353,(R (R Z5765 u96 96) u124 124),Z1353,Z1353⟩,⟨Z2197,(R Z7063 u16 16),Z2197,Z2197⟩,Z3393⟩⟩,⟨⟨⟨Z160,Z3632,Z160,Z160⟩,⟨Z958,(R (R Z5107 u78 78) u87 87),Z958,Z958⟩,⟨Z1574,Z6298,Z1574,Z1574⟩,⟨(R Z2457 u16 16),(R Z7323 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z321,Z3864,Z321,Z321⟩,⟨Z1109,(R Z5289 u124 124),Z1109,Z1109⟩,⟨Z1874,Z6749,Z1874,Z1874⟩,⟨Z2626,Z7504,Z2626,Z2626⟩⟩,⟨⟨Z455,(R Z4568 u96 96),Z455,Z455⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R Z5574 u87 87) u124 124),(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,⟨Z2049,(R Z6925 u16 16),Z2049,Z2049⟩,(R u126 Z2991 126)⟩,⟨⟨Z679,(R Z4905 u78 78),Z679,Z679⟩,⟨(R u92 Z1394 92),(R Z5844 u124 124),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2226 107),(R Z7173 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3451⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31908 ok31908)
