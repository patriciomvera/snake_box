import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s34238 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 205119) (lf 15964957601828) (lf 3589)) (node (lf 11817509) (lf 17070935568468) (lf 11817509) (lf 11817509)) (node (lf 17062196767) (lf 8738527338591262) (lf 17062196767) (lf 17062196767)) (node (lf 62245541) (lf 6695219449309192) (lf 62245541) (lf 62245541))) (node (node (lf 27022140041) (lf 201071) (lf 12943168136240) (lf 27022140041)) (node (lf 88621) (lf 7049675586696208) (lf 88621) (lf 88621)) (node (lf 54366919) (lf 8738254339730476) (lf 54366919) (lf 54366919)) (node (lf 121517) (lf 11291505739788) (lf 121517) (lf 121517))) (node (node (lf 10876099081) (lf 13423423281176) (lf 8317830725410876) (lf 10876099081)) (node (lf 10700453749739536) (lf 7049401782529048) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 54894281) (lf 7472855764734010) (lf 54894281) (lf 54894281)) (node (lf 31779385) (lf 7331837223405580) (lf 31779385) (lf 31779385))) (node (node (lf 9857679021583380) (lf 13424770706476) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 31752761) (lf 13768341875740) (lf 31752761) (lf 31752761)) (node (lf 65385113) (lf 12938073896972) (lf 65385113) (lf 65385113)) (node (lf 197903) (lf 8597925945964564) (lf 197903) (lf 197903)))) (node (node (node (lf 99979) (lf 213321) (lf 8600951750447140) (lf 99979)) (node (lf 24606232199) (lf 10877012555792) (lf 24606232199) (lf 24606232199)) (node (lf 34275686071) (lf 17475986561054) (lf 34275686071) (lf 34275686071)) (node (lf 64868007) (lf 6626087655197704) (lf 64868007) (lf 64868007))) (node (node (lf 40705675) (lf 213375) (lf 15968178829360) (lf 40705675)) (node (lf 14642600461) (lf 14175560046608) (lf 14642600461) (lf 14642600461)) (node (lf 5912387943877872648) (lf 7472853885685804) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 122575) (lf 6696319497816076) (lf 122575) (lf 122575))) (node (node (lf 28093784717) (lf 23128201244) (lf 28093784717) (lf 28093784717)) (node (lf 30700083) (lf 7472301445513240) (lf 30700083) (lf 30700083)) (node (lf 109141) (lf 8739493974675520) (lf 109141) (lf 109141)) (node (lf 128747) (lf 11703824700436) (lf 128747) (lf 128747))) (node (node (lf 7616011) (lf 13425310200886) (lf 7616011) (lf 7616011)) (node (lf 5658706694147429402) (lf 14594320924700) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 33609585818) (lf 28362956836) (lf 33609585818) (lf 33609585818)) (node (lf 218397) (lf 16240655521834) (lf 218397) (lf 218397)))) (node (node (node (lf 43324037) (lf 206161) (lf 12942094393386) (lf 43324037)) (node (lf 14103629321) (lf 6766276462525456) (lf 14103629321) (lf 14103629321)) (node (lf 17070641) (lf 6556822717099048) (lf 17070641) (lf 17070641)) (node (lf 33481412265) (lf 14311925772296) (lf 33481412265) (lf 33481412265))) (node (node (lf 23257750149) (lf 11222518873104) (lf 13080607617074) (lf 23257750149)) (node (lf 31855037069) (lf 13764315330584) (lf 31855037069) (lf 31855037069)) (node (lf 16108059722890) (lf 7260786921075766) (lf 16108059722890) (lf 16108059722890)) (node (lf 65923827) (lf 18805186572) (lf 65923827) (lf 65923827))) (node (node (lf 7614997) (lf 33328787484) (lf 7614997) (lf 7614997)) (node (lf 30689813) (lf 8953893374980120) (lf 30689813) (lf 30689813)) (node (lf 42567) (lf 8739907365280840) (lf 42567) (lf 42567)) (node (lf 33355375) (lf 8385170444404756) (lf 33355375) (lf 33355375))) (node (node (lf 81439) (lf 14182433463354) (lf 81439) (lf 81439)) (node (lf 33738815147) (lf 17483234322460) (lf 33738815147) (lf 33738815147)) (node (lf 58983) (lf 28366627888) (lf 58983) (lf 58983)) (node (lf 208167) (lf 11429457447972) (lf 208167) (lf 208167)))) (node (node (node (lf 39657095) (lf 207763) (lf 15965762908202) (lf 39657095)) (node (lf 15965644998792) (lf 6767238535206928) (lf 15965644998792) (lf 15965644998792)) (node (lf 100933) (lf 8950596987555880) (lf 100933) (lf 100933)) (node (lf 62248651) (lf 5780013988191244) (lf 62248651) (lf 62248651))) (node (node (lf 38084231) (lf 26210244624) (lf 16792815695928) (lf 38084231)) (node (lf 62738063) (lf 6766964731039768) (lf 62738063) (lf 62738063)) (node (lf 6020121941324106766) (lf 14592978753590) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 126583) (lf 13075507343372) (lf 126583) (lf 126583))) (node (node (lf 8138259) (lf 14182426123294) (lf 8138259) (lf 8138259)) (node (lf 13081309170838) (lf 22568521756) (lf 13081309170838) (lf 13081309170838)) (node (lf 111193) (lf 14522662278152) (lf 111193) (lf 111193)) (node (lf 201607) (lf 12251945788436) (lf 201607) (lf 201607))) (node (node (lf 42286737) (lf 14183106911304) (lf 42286737) (lf 42286737)) (node (lf 8740166173) (lf 7470927861274654) (lf 8740166173) (lf 8740166173)) (node (lf 8530729332999330) (lf 9638992943112) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 212277) (lf 12941289087012) (lf 212277) (lf 212277))))) (node (node (node (node (lf 4650039322884967428) (lf 213313) (lf 6909078220601380) (lf 4650039322884967428)) (node (lf 30781297317) (lf 5569595485728784) (lf 30781297317) (lf 30781297317)) (node (lf 25954186935) (lf 7261196016713758) (lf 25954186935) (lf 25954186935)) (node (lf 118375) (lf 21510516744) (lf 118375) (lf 118375))) (node (node (lf 7048439726935172) (lf 211321) (lf 16379155080240) (lf 7048439726935172)) (node (lf 14642600491) (lf 8738525459543056) (lf 14642600491) (lf 14642600491)) (node (lf 8106588688450694) (lf 12804928074796) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 17074802255) (lf 12940773193740) (lf 17074802255) (lf 17074802255))) (node (node (lf 9575649051678728) (lf 13214558224408) (lf 8601229849581628) (lf 9575649051678728)) (node (lf 5516420955310408722) (lf 8738251655375896) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 107209) (lf 14593515624506) (lf 107209) (lf 107209)) (node (lf 17144231350488) (lf 8388193027661836) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 21649239701) (lf 13426112888876) (lf 21649239701) (lf 21649239701)) (node (lf 8739115545) (lf 17066889341980) (lf 8739115545) (lf 8739115545)) (node (lf 63069) (lf 13487829714956) (lf 63069) (lf 63069)) (node (lf 216337) (lf 8600949602963476) (lf 216337) (lf 216337)))) (node (node (node (lf 68101) (lf 209227) (lf 11704603792422) (lf 68101)) (node (lf 31052353159) (lf 12801165244432) (lf 31052353159) (lf 31052353159)) (node (lf 50163359) (lf 8740314044999710) (lf 50163359) (lf 50163359)) (node (lf 16267923017) (lf 6274518809596936) (lf 16267923017) (lf 16267923017))) (node (node (lf 53302923) (lf 199041) (lf 16243326221360) (lf 53302923)) (node (lf 14645746189) (lf 7473262444452880) (lf 14645746189) (lf 14645746189)) (node (lf 28104297097) (lf 14591636576300) (lf 28104297097) (lf 28104297097)) (node (lf 62773993) (lf 8385169370662924) (lf 62773993) (lf 62773993))) (node (node (lf 14315164081292) (lf 25007256604) (lf 14315164081292) (lf 14315164081292)) (node (lf 13388309) (lf 7261744967225368) (lf 13388309) (lf 13388309)) (node (lf 6128983214411523092) (lf 17068231530560) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 66975419) (lf 13490531108884) (lf 66975419) (lf 66975419))) (node (node (lf 41760395) (lf 24470394934) (lf 41760395) (lf 41760395)) (node (lf 5660817756472759322) (lf 14183076237340) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 48719) (lf 14525353983012) (lf 48719) (lf 48719)) (node (lf 215327) (lf 25274906672) (lf 215327) (lf 215327)))) (node (node (node (lf 51714693) (lf 214357) (lf 15965762904106) (lf 51714693)) (node (lf 7661177353) (lf 7469963909544976) (lf 7661177353) (lf 7661177353)) (node (lf 50691260) (lf 7471891276133416) (lf 50691260) (lf 50691260)) (node (lf 65393353) (lf 7331286930716680) (lf 65393353) (lf 65393353))) (node (node (lf 23123270282) (lf 13423421184016) (lf 16791473516594) (lf 23123270282)) (node (lf 16241060825228) (lf 17062862796824) (lf 16241060825228) (lf 16241060825228)) (node (lf 14651005509) (lf 7050093003833398) (lf 14651005509) (lf 14651005509)) (node (lf 8813030826419378) (lf 14312462639116) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 28628560531) (lf 34124367388) (lf 28628560531) (lf 28628560531)) (node (lf 93751) (lf 12803044293660) (lf 93751) (lf 93751)) (node (lf 6165082517612825622) (lf 8953899817431112) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 6885977045520137278) (lf 6274520420209684) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 10069198377856014) (lf 13769707917376) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 8809175004832938) (lf 6555859302240286) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 124645) (lf 28369254448) (lf 124645) (lf 124645)) (node (lf 204075) (lf 11704335356964) (lf 204075) (lf 204075)))) (node (node (node (lf 3359904263) (lf 199017) (lf 6909079025907754) (lf 3359904263)) (node (lf 10488934528992266) (lf 7470925982226448) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 11428727301) (lf 7473265665678376) (lf 11428727301) (lf 11428727301)) (node (lf 62772907) (lf 5780426305054732) (lf 62772907) (lf 62772907))) (node (node (lf 41754251) (lf 14587878475280) (lf 16386402865208) (lf 41754251)) (node (lf 31988468878) (lf 8948395816800280) (lf 31988468878) (lf 31988468878)) (node (lf 32132404879) (lf 8739904949361718) (lf 32132404879) (lf 32132404879)) (node (lf 65400563) (lf 16236615331852) (lf 65400563) (lf 65400563))) (node (node (lf 41759383) (lf 17064349200414) (lf 41759383) (lf 41759383)) (node (lf 16930540702870) (lf 17477328719900) (lf 16930540702870) (lf 16930540702870)) (node (lf 31765065) (lf 18278543368) (lf 31765065) (lf 31765065)) (node (lf 207763) (lf 8386132517086228) (lf 207763) (lf 207763))) (node (node (lf 50676377) (lf 27700010060) (lf 50676377) (lf 50676377)) (node (lf 49641133) (lf 6767927609027614) (lf 49641133) (lf 49641133)) (node (lf 27576901) (lf 6694669693491208) (lf 27576901) (lf 27576901)) (node (lf 210231) (lf 15964957597732) (lf 210231) (lf 210231))))) (node (node (node (node (lf 83589) (lf 220481) (lf 8597928093448228) (lf 83589)) (node (lf 15690632610948) (lf 6554757911556112) (lf 15690632610948) (lf 15690632610948)) (node (lf 50691767) (lf 13765121708062) (lf 50691767) (lf 50691767)) (node (lf 29150759) (lf 11288260397064) (lf 29150759) (lf 29150759))) (node (node (lf 3938827) (lf 217465) (lf 26324529200) (lf 3938827)) (node (lf 8199099917) (lf 7261194137665552) (lf 8199099917) (lf 8199099917)) (node (lf 14112034313) (lf 7050091661656108) (lf 14112034313) (lf 14112034313)) (node (lf 25168269069390) (lf 16239308101644) (lf 25168269069390) (lf 25168269069390))) (node (node (lf 19499129481) (lf 14182424550424) (lf 19499129481) (lf 19499129481)) (node (lf 12806297306258) (lf 12802243720216) (lf 12806297306258) (lf 12806297306258)) (node (lf 43603) (lf 8739905486232634) (lf 43603) (lf 43603)) (node (lf 33484820696) (lf 10189556164622) (lf 33484820696) (lf 33484820696))) (node (node (lf 7610840062175368) (lf 26217584684) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 95803) (lf 24984450076) (lf 95803) (lf 95803)) (node (lf 63051) (lf 14521860114452) (lf 63051) (lf 63051)) (node (lf 214297) (lf 22053675044) (lf 214297) (lf 214297)))) (node (node (node (lf 18092549) (lf 216397) (lf 15965226033190) (lf 18092549)) (node (lf 7661178405) (lf 14175560022032) (lf 7661178405) (lf 7661178405)) (node (lf 8950050334534814) (lf 6556135522326568) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 12674634408839208) (lf 12937530990600) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 6047408653) (lf 21915272720) (lf 16244131530800) (lf 6047408653)) (node (lf 25412589221) (lf 8951418400057360) (lf 25412589221) (lf 25412589221)) (node (lf 7614145052117128) (lf 8739903607184428) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 32005804240) (lf 11701116228620) (lf 32005804240) (lf 32005804240))) (node (node (lf 13380115) (lf 26886311964) (lf 13380115) (lf 13380115)) (node (lf 16019989) (lf 14588952221720) (lf 16019989) (lf 16019989)) (node (lf 14872050501780) (lf 8951012525644864) (lf 14872050501780) (lf 14872050501780)) (node (lf 65923773) (lf 11289871009812) (lf 65923773) (lf 65923773))) (node (node (lf 12803069781130) (lf 14594749278262) (lf 12803069781130) (lf 12803069781130)) (node (lf 25685227163) (lf 27669338140) (lf 25685227163) (lf 25685227163)) (node (lf 110800) (lf 28364529706) (lf 110800) (lf 110800)) (node (lf 198949) (lf 32791128112) (lf 198949) (lf 198949)))) (node (node (node (lf 6907426824589445) (lf 210263) (lf 6626916852327466) (lf 6907426824589445)) (node (lf 14107828777) (lf 6415119933788176) (lf 14107828777) (lf 14107828777)) (node (lf 50690208) (lf 13216708067368) (lf 50690208) (lf 50690208)) (node (lf 8741766846058664) (lf 7331424369671176) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 10607664651) (lf 12803737941008) (lf 8598067411450930) (lf 10607664651)) (node (lf 50157223) (lf 6414433812757528) (lf 50157223) (lf 50157223)) (node (lf 5984586550283113540) (lf 8738942876680246) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 30722645) (lf 16786373238796) (lf 30722645) (lf 30722645))) (node (node (lf 28494080658) (lf 13423424854046) (lf 28494080658) (lf 28494080658)) (node (lf 5588619561984091174) (lf 14177439071260) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 111255) (lf 17070915889228) (lf 111255) (lf 111255)) (node (lf 34291178686) (lf 8315214016566292) (lf 34291178686) (lf 34291178686))) (node (node (lf 11016497343630) (lf 14182024780864) (lf 11016497343630) (lf 11016497343630)) (node (lf 96829) (lf 8737290388000798) (lf 96829) (lf 96829)) (node (lf 124647) (lf 16246163167282) (lf 124647) (lf 124647)) (node (lf 198961) (lf 6696735035905060) (lf 198961) (lf 198961)))) (node (node (node (lf 9804456457) (lf 207209) (lf 8597928898754602) (lf 9804456457)) (node (lf 10492234942923786) (lf 6767925729979408) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 15696547384002) (lf 8951421621282856) (lf 15696547384002) (lf 15696547384002)) (node (lf 121453) (lf 10189287729164) (lf 121453) (lf 121453))) (node (node (lf 74257) (lf 17061789074960) (lf 6909218880781372) (lf 74257)) (node (lf 6588486161) (lf 7048714587756568) (lf 6588486161) (lf 6588486161)) (node (lf 16383207115918) (lf 8953897401511990) (lf 16383207115918) (lf 16383207115918)) (node (lf 66973427) (lf 7331287467587596) (lf 66973427) (lf 66973427))) (node (node (lf 48053911) (lf 17480961031198) (lf 48053911) (lf 48053911)) (node (lf 14970393) (lf 13766999693340) (lf 14970393) (lf 14970393)) (node (lf 56994505) (lf 14519710525452) (lf 56994505) (lf 56994505)) (node (lf 198921) (lf 13488899518484) (lf 198921) (lf 198921))) (node (node (lf 20003) (lf 34124372003) (lf 20003) (lf 20003)) (node (lf 8740697655) (lf 7471615056047134) (lf 8740697655) (lf 8740697655)) (node (lf 30722629) (lf 8383519566338056) (lf 30722629) (lf 30722629)) (node (lf 220471) (lf 12254093272100) (lf 220471) (lf 220471))))) (node (node (node (node (lf 83591) (lf 202053) (lf 8176265381054500) (lf 83591)) (node (lf 10351220159693830) (lf 7258445358575632) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 66945727) (lf 8950595645378590) (lf 66945727) (lf 66945727)) (node (lf 61197991) (lf 8174062599686152) (lf 61197991) (lf 61197991))) (node (node (lf 37558923) (lf 201607) (lf 31972683824) (lf 37558923)) (node (lf 6588484109) (lf 13763242659856) (lf 6588484109) (lf 6588484109)) (node (lf 11966648841) (lf 8738941534502956) (lf 11966648841) (lf 11966648841)) (node (lf 62770895) (lf 11288797267980) (lf 62770895) (lf 62770895))) (node (node (lf 28089589385) (lf 17480959458328) (lf 28089589385) (lf 28089589385)) (node (lf 8527424342803602) (lf 8949632767390744) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 109267) (lf 8953897938382906) (lf 109267) (lf 109267)) (node (lf 32302651) (lf 12938336296974) (lf 32302651) (lf 32302651))) (node (node (lf 14864921995400) (lf 14594746656812) (lf 14864921995400) (lf 14864921995400)) (node (lf 8471209515) (lf 17479744648220) (lf 8471209515) (lf 8471209515)) (node (lf 128723) (lf 12939147638804) (lf 128723) (lf 128723)) (node (lf 211229) (lf 16789606033444) (lf 211229) (lf 211229)))) (node (node (node (lf 9710085) (lf 213327) (lf 7331290957248550) (lf 9710085)) (node (lf 6587436553) (lf 5921851526102032) (lf 6587436553) (lf 6587436553)) (node (lf 17071673) (lf 7259822969346088) (lf 17071673) (lf 17071673)) (node (lf 12674634408300584) (lf 16236078456840) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 10346576397) (lf 13420736819216) (lf 16248963387440) (lf 10346576397)) (node (lf 31859235499) (lf 11840162641944) (lf 31859235499) (lf 31859235499)) (node (lf 104011) (lf 8953896059334700) (lf 104011) (lf 104011)) (node (lf 62509264) (lf 8174475453420556) (lf 62509264) (lf 62509264))) (node (node (lf 40708755) (lf 27691621404) (lf 40708755) (lf 40708755)) (node (lf 30700053) (lf 8739900922829848) (lf 30700053) (lf 30700053)) (node (lf 48729) (lf 14595394672712) (lf 48729) (lf 48729)) (node (lf 65661116) (lf 6696320571557908) (lf 65661116) (lf 65661116))) (node (node (lf 9998691925767188) (lf 13426116558906) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 25416259227) (lf 14596199980060) (lf 25416259227) (lf 25416259227)) (node (lf 56729760) (lf 14526160865322) (lf 56729760) (lf 56729760)) (node (lf 208165) (lf 31717382200) (lf 208165) (lf 208165)))) (node (node (node (lf 10231303) (lf 210267) (lf 8315766725174314) (lf 10231303)) (node (lf 31317118601) (lf 7470651104317456) (lf 31317118601) (lf 31317118601)) (node (lf 38467) (lf 8950047231737896) (lf 38467) (lf 38467)) (node (lf 29152811) (lf 8317823746088968) (lf 29152811) (lf 29152811))) (node (node (lf 10611334663) (lf 13213484482576) (lf 8601228507404338) (lf 10611334663)) (node (lf 62750379) (lf 8736602387921944) (lf 62750379) (lf 62750379)) (node (lf 106063) (lf 7472855227863094) (lf 106063) (lf 106063)) (node (lf 65399509) (lf 8175025209238540) (lf 65399509) (lf 65399509))) (node (node (lf 6565395) (lf 13426109218846) (lf 6565395) (lf 6565395)) (node (lf 25683650215) (lf 11842310131740) (lf 25683650215) (lf 25683650215)) (node (lf 126663) (lf 8951426721556558) (lf 126663) (lf 126663)) (node (lf 100724800) (lf 12939141603348) (lf 100724800) (lf 100724800))) (node (node (lf 13078081645710) (lf 17068653080640) (lf 13078081645710) (lf 13078081645710)) (node (lf 16021021) (lf 6767240414255134) (lf 16021021) (lf 16021021)) (node (lf 120515) (lf 5216926054750216) (lf 120515) (lf 120515)) (node (lf 208177) (lf 8385584908751908) (lf 208177) (lf 208177)))) (node (node (node (lf 4758336132710927364) (lf 203117) (lf 8177090820087850) (lf 4758336132710927364)) (node (lf 31590275755) (lf 7471613176998928) (lf 31590275755) (lf 31590275755)) (node (lf 15696546595972) (lf 7049404466883628) (lf 15696546595972) (lf 15696546595972)) (node (lf 12814616116631596) (lf 7328538688497676) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 6581132809) (lf 17480957361168) (lf 8176268602279996) (lf 6581132809)) (node (lf 20899323729960) (lf 8737564460603416) (lf 20899323729960) (lf 20899323729960)) (node (lf 10892384785) (lf 7472306008916026) (lf 10892384785) (lf 10892384785)) (node (lf 64868023) (lf 8597924872222732) (lf 64868023) (lf 64868023))) (node (node (lf 7656975893) (lf 13426111840296) (lf 7656975893) (lf 7656975893)) (node (lf 16255315497) (lf 17065547159580) (lf 16255315497) (lf 16255315497)) (node (lf 127705) (lf 14522663326732) (lf 127705) (lf 127705)) (node (lf 208137) (lf 16375128551444) (lf 208137) (lf 208137))) (node (node (lf 85667) (lf 17070130262094) (lf 85667) (lf 85667)) (node (lf 17062723127) (lf 7049677465744414) (lf 17062723127) (lf 17062723127)) (node (lf 61196997) (lf 5780425768183816) (lf 61196997) (lf 61196997)) (node (lf 217403) (lf 8386134664569892) (lf 217403) (lf 217403)))))) (node (node (node (node (node (lf 5639) (lf 208191) (lf 16239836557348) (lf 5639)) (node (lf 11815429) (lf 17483252431956) (lf 11815429) (lf 11815429)) (node (lf 17062194719) (lf 8949633572697118) (lf 17062194719) (lf 17062194719)) (node (lf 64342725) (lf 7328538151626760) (lf 64342725) (lf 64342725))) (node (node (lf 5921439234722948) (lf 205711) (lf 13080607614000) (lf 5921439234722948)) (node (lf 6588487205) (lf 12801169978384) (lf 6588487205) (lf 6588487205)) (node (lf 60658375) (lf 8949360573836332) (lf 60658375) (lf 60658375)) (node (lf 62245549) (lf 11703822603276) (lf 62245549) (lf 62245549))) (node (node (lf 10884489741) (lf 13424765463576) (lf 8388199470112828) (lf 10884489741)) (node (lf 91699) (lf 12527365811224) (lf 91699) (lf 91699)) (node (lf 107215) (lf 8739493169369146) (lf 107215) (lf 107215)) (node (lf 16271069753) (lf 8316999649232908) (lf 16271069753) (lf 16271069753))) (node (node (lf 5047131659050690568) (lf 13217241782307) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 14963225) (lf 24447577116) (lf 14963225) (lf 14963225)) (node (lf 48733) (lf 14525079255052) (lf 48733) (lf 48733)) (node (lf 211217) (lf 8316588406111252) (lf 211217) (lf 211217)))) (node (node (node (lf 83603) (lf 214345) (lf 8390120394250276) (lf 83603)) (node (lf 48057991) (lf 11564209944592) (lf 48057991) (lf 48057991)) (node (lf 50165407) (lf 7473264323501086) (lf 50165407) (lf 50165407)) (node (lf 60657319) (lf 7329775102217224) (lf 60657319) (lf 60657319))) (node (node (lf 44899979) (lf 217471) (lf 16243057784880) (lf 44899979)) (node (lf 8199096845) (lf 14587878479888) (lf 8199096845) (lf 8199096845)) (node (lf 5912387943877871624) (lf 8739491290320940) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 34288293583) (lf 7329638200133644) (lf 34288293583) (lf 34288293583))) (node (node (lf 28093784713) (lf 26217568284) (lf 28093784713) (lf 28093784713)) (node (lf 16016933) (lf 8738938850148376) (lf 16016933) (lf 16016933)) (node (lf 15725791765) (lf 8950600208781376) (lf 15725791765) (lf 15725791765)) (node (lf 128699) (lf 21513658388) (lf 128699) (lf 128699))) (node (node (lf 15481371) (lf 13426115510326) (lf 15481371) (lf 15481371)) (node (lf 5660817894048293930) (lf 17068231524380) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 24422989) (lf 14523743364132) (lf 24422989) (lf 24422989)) (node (lf 220445) (lf 16790411339818) (lf 220445) (lf 220445)))) (node (node (node (lf 51712645) (lf 209233) (lf 13079533871146) (lf 51712645)) (node (lf 7663276581) (lf 7047751441333264) (lf 7663276581) (lf 7663276581)) (node (lf 17068593) (lf 8949360036965416) (lf 17068593) (lf 17068593)) (node (lf 65393381) (lf 15961199505416) (lf 65393381) (lf 65393381))) (node (node (lf 11839114384516) (lf 10877022256144) (lf 15966836650034) (lf 11839114384516)) (node (lf 31859235469) (lf 20421031960) (lf 31859235469) (lf 31859235469)) (node (lf 10891859525) (lf 7471893155181622) (lf 10891859525) (lf 10891859525)) (node (lf 64349875) (lf 12938067861516) (lf 64349875) (lf 64349875))) (node (node (lf 11416121877) (lf 33337176092) (lf 11416121877) (lf 11416121877)) (node (lf 10844766130430996) (lf 11566088993820) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 42519) (lf 8951013599386696) (lf 42519) (lf 42519)) (node (lf 33355327) (lf 8596276678510612) (lf 33355327) (lf 33355327))) (node (node (lf 10069194215795726) (lf 14594750326842) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 25145726619) (lf 17488066179100) (lf 25145726619) (lf 25145726619)) (node (lf 6381115388755739682) (lf 21786672) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 197931) (lf 11429459545124) (lf 197931) (lf 197931)))) (node (node (node (lf 43851399) (lf 220075) (lf 16240641863722) (lf 43851399)) (node (lf 31182900360) (lf 7048713514014736) (lf 31182900360) (lf 31182900360)) (node (lf 11428729413) (lf 14591099705384) (lf 11428729413) (lf 11428729413)) (node (lf 62248619) (lf 9776970865676) (lf 62248619) (lf 62248619))) (node (node (lf 41755279) (lf 14182422453264) (lf 15968447265848) (lf 41755279)) (node (lf 62750351) (lf 11565293129752) (lf 62750351) (lf 62750351)) (node (lf 6020685853485732878) (lf 17066889353270) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 33354359) (lf 13487825776652) (lf 33354359) (lf 33354359))) (node (node (lf 8138247) (lf 14590448019486) (lf 8138247) (lf 8138247)) (node (lf 16930540709030) (lf 14178781253660) (lf 16930540709030) (lf 16930540709030)) (node (lf 23374409) (lf 28355616776) (lf 23374409) (lf 23374409)) (node (lf 201987) (lf 6626913899537428) (lf 201987) (lf 201987))) (node (node (lf 50676383) (lf 14595423774792) (lf 50676383) (lf 50676383)) (node (lf 16013853) (lf 8737565265909790) (lf 16013853) (lf 16013853)) (node (lf 117349) (lf 6272457225279496) (lf 117349) (lf 117349)) (node (lf 214325) (lf 13078728564772) (lf 214325) (lf 214325))))) (node (node (node (node (lf 69253) (lf 215361) (lf 7331290688813092) (lf 69253)) (node (lf 11842341913732) (lf 5921439209238544) (lf 11842341913732) (lf 11842341913732)) (node (lf 50691771) (lf 7472302250819614) (lf 50691771) (lf 50691771)) (node (lf 29151847) (lf 13490527963144) (lf 29151847) (lf 29151847))) (node (node (lf 7048439728771718) (lf 213369) (lf 16791473513520) (lf 7048439728771718)) (node (lf 8199099941) (lf 8949631693648912) (lf 8199099941) (lf 8199099941)) (node (lf 102985) (lf 7260785578898476) (lf 102985) (lf 102985)) (node (lf 25168269071462) (lf 13490529011724) (lf 25168269071462) (lf 25168269071462))) (node (node (lf 9575653213215756) (lf 13426107645976) (lf 8600955240108094) (lf 9575653213215756)) (node (lf 25146779283) (lf 8949357889481752) (lf 25146779283) (lf 25146779283)) (node (lf 54891153) (lf 17067426224186) (lf 54891153) (lf 54891153)) (node (lf 33484826856) (lf 8319473550413836) (lf 33484826856) (lf 33484826856))) (node (node (lf 21649238665) (lf 13767023562796) (lf 21649238665) (lf 21649238665)) (node (lf 16257413673) (lf 17479207775260) (lf 16257413673) (lf 16257413673)) (node (lf 47643) (lf 16236615345676) (lf 47643) (lf 47643)) (node (lf 220433) (lf 8601224480872468) (lf 220433) (lf 220433)))) (node (node (node (lf 3412485) (lf 211277) (lf 6626366559638566) (lf 3412485)) (node (lf 8104935117636742) (lf 13213483677712) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 66944695) (lf 8951420279105566) (lf 66944695) (lf 66944695)) (node (lf 16267921993) (lf 6626362533106696) (lf 16267921993) (lf 16267921993))) (node (node (lf 72205) (lf 201089) (lf 16793084132400) (lf 72205)) (node (lf 5406433919755634700) (lf 8739899849088016) (lf 5406433919755634700) (lf 5406433919755634700)) (node (lf 31325522569) (lf 17065547175980) (lf 31325522569) (lf 31325522569)) (node (lf 62773969) (lf 8596275604768780) (lf 62773969) (lf 62773969))) (node (node (lf 14315164080264) (lf 26221245468) (lf 14315164080264) (lf 14315164080264)) (node (lf 30696997) (lf 7472851201331224) (lf 30696997) (lf 30696997)) (node (lf 6128982939130169364) (lf 17480549963840) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 65922747) (lf 16239310198804) (lf 65922747) (lf 65922747))) (node (node (lf 49102491) (lf 26220206134) (lf 49102491) (lf 49102491)) (node (lf 5660817893911712794) (lf 14595394670620) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 65119) (lf 16246159497252) (lf 65119) (lf 65119)) (node (lf 217375) (lf 26348652592) (lf 217375) (lf 217375)))) (node (node (node (lf 43330181) (lf 217429) (lf 16240641859626) (lf 43330181)) (node (lf 14107824677) (lf 8736601314180112) (lf 14107824677) (lf 14107824677)) (node (lf 25953925280) (lf 8738528680768552) (lf 25953925280) (lf 25953925280)) (node (lf 65393321) (lf 8175711867140104) (lf 65393321) (lf 65393321))) (node (node (lf 23122482308) (lf 12528860032016) (lf 8316454993688626) (lf 23122482308)) (node (lf 16243074880652) (lf 17475181230104) (lf 16243074880652) (lf 16243074880652)) (node (lf 10891856397) (lf 13218587115574) (lf 10891856397) (lf 10891856397)) (node (lf 125557) (lf 15961736372236) (lf 125557) (lf 125557))) (node (node (lf 28628560517) (lf 34142485532) (lf 28628560517) (lf 28628560517)) (node (lf 8470687271) (lf 13215362726940) (lf 8470687271) (lf 8470687271)) (node (lf 111315) (lf 14596199980108) (lf 111315) (lf 111315)) (node (lf 34290392767) (lf 11702189970452) (lf 34290392767) (lf 34290392767))) (node (node (lf 5155429569463331854) (lf 13770118172736) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8809175004832922) (lf 6766965536346142) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 117443) (lf 28369779760) (lf 117443) (lf 117443)) (node (lf 207147) (lf 6274522567693348) (lf 207147) (lf 207147)))) (node (node (node (lf 3359904261) (lf 201065) (lf 7331291494119466) (lf 3359904261)) (node (lf 10492234943190562) (lf 8737563386861584) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 5840188786643076100) (lf 8739903070313512) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 65918635) (lf 5991532539160588) (lf 65918635) (lf 65918635))) (node (node (lf 41754247) (lf 14594739316752) (lf 16386939738168) (lf 41754247)) (node (lf 31993713806) (lf 6415395885439000) (lf 31993713806) (lf 31993713806)) (node (lf 16383207118022) (lf 8951011183467574) (lf 16383207118022) (lf 16383207118022)) (node (lf 66974455) (lf 16786373242892) (lf 66974455) (lf 66974455))) (node (node (lf 48050839) (lf 17063668123166) (lf 48050839) (lf 48050839)) (node (lf 8668436843023510) (lf 12530044393500) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 23368217) (lf 14525346642952) (lf 23368217) (lf 23368217)) (node (lf 208131) (lf 8597238751192084) (lf 208131) (lf 208131))) (node (node (lf 50676369) (lf 28496930892) (lf 50676369) (lf 50676369)) (node (lf 50690733) (lf 7049402587835422) (lf 50690733) (lf 50690733)) (node (lf 27576869) (lf 6905775927597064) (lf 27576869) (lf 27576869)) (node (lf 213303) (lf 16239836553252) (lf 213303) (lf 213303))))) (node (node (node (node (lf 99973) (lf 222127) (lf 8316590553594916) (lf 99973)) (node (lf 15691169481860) (lf 6765864145661968) (lf 15691169481860) (lf 15691169481860)) (node (lf 25954184863) (lf 7261745772531742) (lf 25954184863) (lf 25954184863)) (node (lf 27037223) (lf 6625950216243208) (lf 27037223) (lf 27037223))) (node (node (lf 11278859) (lf 219513) (lf 27938287664) (lf 11278859)) (node (lf 14645746219) (lf 7472300371771408) (lf 14645746219) (lf 14645746219)) (node (lf 14114132549) (lf 13217244938284) (lf 14114132549) (lf 14114132549)) (node (lf 66969323) (lf 16376747056140) (lf 66969323) (lf 66969323))) (node (node (lf 21647138445) (lf 14590446446616) (lf 21647138445) (lf 21647138445)) (node (lf 16655125669538) (lf 7260782894543896) (lf 16655125669538) (lf 16655125669538)) (node (lf 42563) (lf 8951011720338490) (lf 42563) (lf 42563)) (node (lf 33484296408) (lf 21512085518) (lf 33484296408) (lf 33484296408))) (node (node (lf 14864921996436) (lf 14179340426284) (lf 14864921996436) (lf 14864921996436)) (node (lf 8471737907) (lf 14181197181980) (lf 8471737907) (lf 8471737907)) (node (lf 38427) (lf 11289883330580) (lf 38427) (lf 38427)) (node (lf 217369) (lf 12254120535076) (lf 217369) (lf 217369)))) (node (node (node (lf 5511685) (lf 218445) (lf 12941557526566) (lf 5511685)) (node (lf 5513169417) (lf 14587878455312) (lf 5513169417) (lf 5513169417)) (node (lf 98881) (lf 6767241756432424) (lf 98881) (lf 98881)) (node (lf 12673603213496360) (lf 13487288901640) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 10342375949) (lf 26222821411) (lf 15970863194160) (lf 10342375949)) (node (lf 23264578189) (lf 8953892301238288) (lf 23264578189) (lf 23264578189)) (node (lf 8177095005538440) (lf 8951009841290284) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62511336) (lf 6626363069977612) (lf 62511336) (lf 62511336))) (node (node (lf 13381139) (lf 26894700572) (lf 13381139) (lf 13381139)) (node (lf 30702137) (lf 17062862821400) (lf 30702137) (lf 30702137)) (node (lf 16796599297172) (lf 8740318608402496) (lf 16796599297172) (lf 16796599297172)) (node (lf 65919677) (lf 6274108103346196) (lf 65919677) (lf 65919677))) (node (node (lf 8194894349) (lf 17068650459190) (lf 8194894349) (lf 8194894349)) (node (lf 25416263339) (lf 28476217372) (lf 25416263339) (lf 25416263339)) (node (lf 56729760) (lf 14523744937002) (lf 56729760) (lf 56729760)) (node (lf 199973) (lf 23932727346) (lf 199973) (lf 199973)))) (node (node (node (lf 69127) (lf 214359) (lf 6697285597029418) (lf 69127)) (node (lf 14105727497) (lf 6555857423192080) (lf 14105727497) (lf 14105727497)) (node (lf 99907) (lf 7261197358891048) (lf 99907) (lf 99907)) (node (lf 29153899) (lf 7331836686534664) (lf 29153899) (lf 29153899))) (node (node (lf 10607664647) (lf 13425300239376) (lf 8319478650687538) (lf 10607664647)) (node (lf 44912271) (lf 6555171302161432) (lf 44912271) (lf 44912271)) (node (lf 5984022775292528652) (lf 8950049110786102) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 65399539) (lf 12250872046604) (lf 65399539) (lf 65399539))) (node (node (lf 28493292676) (lf 13425303909406) (lf 28493292676) (lf 28493292676)) (node (lf 5588619561984091158) (lf 14589757504540) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 108231) (lf 17483234322508) (lf 108231) (lf 108231)) (node (lf 34290130110) (lf 8596688995374100) (lf 34290130110) (lf 34290130110))) (node (node (lf 13078217176214) (lf 14182435036224) (lf 13078217176214) (lf 13078217176214)) (node (lf 17070651) (lf 8948396622106654) (lf 17070651) (lf 17070651)) (node (lf 118467) (lf 25254721592) (lf 118467) (lf 118467)) (node (lf 201009) (lf 7330053738222628) (lf 201009) (lf 201009)))) (node (node (node (lf 9808650761) (lf 209257) (lf 8316591358901290) (lf 9808650761)) (node (lf 49109675) (lf 7049400708787216) (lf 49109675) (lf 49109675)) (node (lf 14595424355460) (lf 8953895522463784) (lf 14595424355460) (lf 14595424355460)) (node (lf 14657821229) (lf 6624851241478156) (lf 14657821229) (lf 14657821229))) (node (node (lf 2285640201) (lf 17068640497680) (lf 7331431348993084) (lf 2285640201)) (node (lf 8737020433) (lf 11840171038744) (lf 8737020433) (lf 8737020433)) (node (lf 16383071587470) (lf 7050093540704314) (lf 16383071587470) (lf 16383071587470)) (node (lf 64874167) (lf 8175712404011020) (lf 64874167) (lf 64874167))) (node (node (lf 48049799) (lf 11842341328936) (lf 48049799) (lf 48049799)) (node (lf 31748663) (lf 23105394716) (lf 31748663) (lf 31748663)) (node (lf 65385173) (lf 21511579148) (lf 65385173) (lf 65385173)) (node (lf 200969) (lf 14313536385044) (lf 200969) (lf 200969))) (node (node (lf 22051) (lf 34124372035) (lf 22051) (lf 22051)) (node (lf 8740697631) (lf 8738252460682270) (lf 8740697631) (lf 8740697631)) (node (lf 26511909) (lf 11014210853896) (lf 26511909) (lf 26511909)) (node (lf 210235) (lf 6626916047021092) (lf 210235) (lf 210235))))) (node (node (node (node (lf 99975) (lf 209221) (lf 8177090014781476) (lf 99975)) (node (lf 48059047) (lf 7469551592681488) (lf 48059047) (lf 48059047)) (node (lf 34276212383) (lf 14177439094814) (lf 34276212383) (lf 34276212383)) (node (lf 64872167) (lf 8314800089090056) (lf 64872167) (lf 64872167))) (node (node (lf 40704651) (lf 213919) (lf 32779563056) (lf 40704651)) (node (lf 14642600485) (lf 7472850127589392) (lf 14642600485) (lf 14642600485)) (node (lf 14114132489) (lf 8950047768608812) (lf 14114132489) (lf 14114132489)) (node (lf 122599) (lf 6274107029604364) (lf 122599) (lf 122599))) (node (node (lf 28093784719) (lf 21918923804) (lf 28093784719) (lf 28093784719)) (node (lf 16020019) (lf 7050088977301528) (lf 16020019) (lf 16020019)) (node (lf 108227) (lf 13769685110848) (lf 108227) (lf 108227)) (node (lf 32298555) (lf 12938336301070) (lf 32298555) (lf 32298555))) (node (node (lf 79387) (lf 17068647837740) (lf 79387) (lf 79387)) (node (lf 8471205403) (lf 13769684058140) (lf 8471205403) (lf 8471205403)) (node (lf 128715) (lf 28363014180) (lf 128715) (lf 128715)) (node (lf 212253) (lf 22858981418) (lf 212253) (lf 212253)))) (node (node (node (lf 18106885) (lf 215375) (lf 8316453383075878) (lf 18106885)) (node (lf 14105727527) (lf 6062589015505936) (lf 14105727527) (lf 14105727527)) (node (lf 17071665) (lf 7470929203451944) (lf 17071665) (lf 17071665)) (node (lf 65393383) (lf 7330599735944200) (lf 65393383) (lf 65393383))) (node (node (lf 4830534739116168196) (lf 21915252752) (lf 16798721298480) (lf 4830534739116168196)) (node (lf 31855040141) (lf 12527360030744) (lf 31855040141) (lf 31855040141)) (node (lf 20748875) (lf 6768205708162102) (lf 20748875) (lf 20748875)) (node (lf 61984976) (lf 8315212942824460) (lf 61984976) (lf 61984976))) (node (node (lf 47000211) (lf 27700010012) (lf 47000211) (lf 47000211)) (node (lf 16009749) (lf 8951007156935704) (lf 16009749) (lf 16009749)) (node (lf 45639) (lf 17069305272392) (lf 45639) (lf 45639)) (node (lf 65657020) (lf 6907426805663764) (lf 65657020) (lf 65657020))) (node (node (lf 9998691925767180) (lf 13770116599866) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 33738290859) (lf 17070110579740) (lf 33738290859) (lf 33738290859)) (node (lf 52837) (lf 15971283161130) (lf 52837) (lf 52837)) (node (lf 197927) (lf 32791128120) (lf 197927) (lf 197927)))) (node (node (node (lf 18632199) (lf 212315) (lf 8597241703982122) (lf 18632199)) (node (lf 31317117577) (lf 8948394743058448) (lf 31317117577) (lf 31317117577)) (node (lf 101059) (lf 13766463885352) (lf 101059) (lf 101059)) (node (lf 28087851) (lf 8388192490790920) (lf 28087851) (lf 28087851))) (node (node (lf 9501844199707654) (lf 13426105548816) (lf 8601365946358834) (lf 9501844199707654)) (node (lf 62740111) (lf 8947708622027800) (lf 62740111) (lf 62740111)) (node (lf 14919441935) (lf 8739492632498230) (lf 14919441935) (lf 14919441935)) (node (lf 33484557013) (lf 8315762698642444) (lf 33484557013) (lf 33484557013))) (node (node (lf 8139287) (lf 13770109259806) (lf 8139287) (lf 8139287)) (node (lf 33199842983) (lf 12804386476060) (lf 33199842983) (lf 33199842983)) (node (lf 102039) (lf 8953900622737486) (lf 102039) (lf 102039)) (node (lf 197891) (lf 13076581081108) (lf 197891) (lf 197891))) (node (node (lf 25946308249) (lf 17480559688768) (lf 25946308249) (lf 25946308249)) (node (lf 8202770973) (lf 7048715393062942) (lf 8202770973) (lf 8202770973)) (node (lf 120483) (lf 11013942417416) (lf 120483) (lf 120483)) (node (lf 199987) (lf 8596691142857764) (lf 199987) (lf 199987)))) (node (node (node (lf 4758337232222555140) (lf 204141) (lf 8600952555753514) (lf 4758337232222555140)) (node (lf 49108619) (lf 8738250581634064) (lf 49108619) (lf 49108619)) (node (lf 101959) (lf 12530050165804) (lf 101959) (lf 101959)) (node (lf 121579) (lf 8313701114325004) (lf 121579) (lf 121579))) (node (node (lf 10876100105) (lf 26212317208) (lf 8317006091683900) (lf 10876100105)) (node (lf 20897309151248) (lf 8948670694709272) (lf 20897309151248) (lf 20897309151248)) (node (lf 10892382737) (lf 8738943413551162) (lf 10892382737) (lf 10892382737)) (node (lf 8953906156129462) (lf 8316587332369420) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 7656974857) (lf 17477338463272) (lf 7656974857) (lf 7656974857)) (node (lf 16255315481) (lf 17477865592860) (lf 16255315481) (lf 16255315481)) (node (lf 111257) (lf 28356665356) (lf 111257) (lf 111257)) (node (lf 198925) (lf 16787446984724) (lf 198925) (lf 198925))) (node (node (lf 87715) (lf 17482438736974) (lf 87715) (lf 87715)) (node (lf 17062723103) (lf 12803049026590) (lf 17062723103) (lf 17062723103)) (node (lf 61196965) (lf 10188748761096) (lf 61196965) (lf 61196965)) (node (lf 219451) (lf 8597240898675748) (lf 219451) (lf 219451)))))) (node (node (node (node (node (lf 9735) (lf 209815) (lf 16377276035108) (lf 9735)) (node (lf 5263725831013024772) (lf 17488084270200) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 11197297584794654) (lf 7050089782607902) (lf 11197297584794654) (lf 11197297584794654)) (node (lf 64342693) (lf 11703821554696) (lf 64342693) (lf 64342693))) (node (node (lf 7047339141565572) (lf 218023) (lf 15966836646960) (lf 7047339141565572)) (node (lf 8200149547) (lf 7260781820802064) (lf 8200149547) (lf 8200149547)) (node (lf 60661447) (lf 6768204365984812) (lf 60661447) (lf 60661447)) (node (lf 122479) (lf 21511561228) (lf 122479) (lf 122479))) (node (node (lf 10884489737) (lf 13425302336536) (lf 8319479992864828) (lf 10884489737)) (node (lf 15494707) (lf 7260508016634904) (lf 15494707) (lf 15494707)) (node (lf 54894225) (lf 8950599403475002) (lf 54894225) (lf 54894225)) (node (lf 31773241) (lf 8177086793555980) (lf 31773241) (lf 31773241))) (node (node (lf 9857679021583368) (lf 13217267744812) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 31748649) (lf 14180660309020) (lf 31748649) (lf 31748649)) (node (lf 47699) (lf 12938077042700) (lf 47699) (lf 47699)) (node (lf 213265) (lf 8598063384919060) (lf 213265) (lf 213265)))) (node (node (node (lf 99987) (lf 216393) (lf 8601226628356132) (lf 99987)) (node (lf 60649127) (lf 11839088900112) (lf 60649127) (lf 60649127)) (node (lf 66944699) (lf 8739901728136222) (lf 66944699) (lf 66944699)) (node (lf 8671741968485542) (lf 8174200038640648) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 53288587) (lf 219519) (lf 16792815695920) (lf 53288587)) (node (lf 14645746213) (lf 17061789079568) (lf 14645746213) (lf 14645746213)) (node (lf 28104298121) (lf 8950597524426796) (lf 28104298121) (lf 28104298121)) (node (lf 66969323) (lf 8174063136557068) (lf 66969323) (lf 66969323))) (node (node (lf 11014615144584) (lf 24470383644) (lf 11014615144584) (lf 11014615144584)) (node (lf 16016917) (lf 8950045084254232) (lf 16016917) (lf 16016917)) (node (lf 6128983214411523140) (lf 14182002497600) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66975475) (lf 12253580518420) (lf 66975475) (lf 66975475))) (node (node (lf 15482395) (lf 13768365740086) (lf 15482395) (lf 15482395)) (node (lf 5660817894048293914) (lf 17480549957660) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 24422941) (lf 28362960932) (lf 24422941) (lf 24422941)) (node (lf 210207) (lf 23932724272) (lf 210207) (lf 210207)))) (node (node (node (lf 39131781) (lf 211285) (lf 13491852304426) (lf 39131781)) (node (lf 6587435529) (lf 10877024615440) (lf 6587435529) (lf 6587435529)) (node (lf 11263474171670576) (lf 6768203829113896) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 61196969) (lf 6697968228399112) (lf 61196969) (lf 61196969))) (node (node (lf 19364385924) (lf 13421542128656) (lf 16241715605554) (lf 19364385924)) (node (lf 12942525941900) (lf 14176633763864) (lf 12942525941900) (lf 12942525941900)) (node (lf 14649955909) (lf 8738530559816758) (lf 14649955909) (lf 14649955909)) (node (lf 64874163) (lf 13075507339276) (lf 64874163) (lf 64874163))) (node (node (lf 22295061) (lf 34124351004) (lf 22295061) (lf 22295061)) (node (lf 10844766128850964) (lf 11840967949340) (lf 10844766128850964) (lf 10844766128850964)) (node (lf 36375) (lf 8740319682144328) (lf 36375) (lf 36375)) (node (lf 33353327) (lf 11427312061460) (lf 33353327) (lf 33353327))) (node (node (lf 10069198377858070) (lf 17068651507770) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 33737762475) (lf 6063278089326622) (lf 33737762475) (lf 33737762475)) (node (lf 118501) (lf 55341104) (lf 118501) (lf 118501)) (node (lf 199979) (lf 6626091413294116) (lf 199979) (lf 199979)))) (node (node (node (lf 52252295) (lf 207203) (lf 16378081341482) (lf 52252295)) (node (lf 31182899336) (lf 11839097296912) (lf 31182899336) (lf 31182899336)) (node (lf 13576213061) (lf 17065010305064) (lf 13576213061) (lf 13576213061)) (node (lf 65920747) (lf 6624438924614668) (lf 65920747) (lf 65920747))) (node (node (lf 27824824975) (lf 14587878458896) (lf 16243326221368) (lf 27824824975)) (node (lf 25546017934) (lf 7470652178059288) (lf 25546017934) (lf 25546017934)) (node (lf 6020685853485730830) (lf 17479207786550) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 31780407) (lf 14312462643212) (lf 31780407) (lf 31780407))) (node (node (lf 14433815) (lf 14594742986782) (lf 14433815) (lf 14433815)) (node (lf 16930540709014) (lf 14591099686940) (lf 16930540709014) (lf 16930540709014)) (node (lf 31765077) (lf 18278539272) (lf 31765077) (lf 31765077)) (node (lf 203659) (lf 6697282644239380) (lf 203659) (lf 203659))) (node (node (lf 25946305169) (lf 17069324955720) (lf 25946305169) (lf 25946305169)) (node (lf 25953662637) (lf 8948671500015646) (lf 25953662637) (lf 25953662637)) (node (lf 28627557) (lf 9638995040264) (lf 28627557) (lf 28627557)) (node (lf 219445) (lf 13491046998052) (lf 219445) (lf 219445))))) (node (node (node (node (lf 71301) (lf 217409) (lf 8175715625236516) (lf 71301)) (node (lf 15691170269858) (lf 6062176698642448) (lf 15691170269858) (lf 15691170269858)) (node (lf 25954186911) (lf 8738939655454750) (lf 25954186911) (lf 25954186911)) (node (lf 27577895) (lf 5851894024521736) (lf 27577895) (lf 27577895))) (node (node (lf 7048439728771716) (lf 214393) (lf 25248690224) (lf 7048439728771716)) (node (lf 6051088909) (lf 7050087903559696) (lf 6051088909) (lf 6051088909)) (node (lf 14112034373) (lf 8738529217639468) (lf 14112034373) (lf 14112034373)) (node (lf 25166254492750) (lf 14315162738700) (lf 25166254492750) (lf 25166254492750))) (node (node (lf 9575653213215752) (lf 13770107686936) (lf 8601230118017086) (lf 9575653213215752)) (node (lf 32664022707) (lf 6768201681630232) (lf 32664022707) (lf 32664022707)) (node (lf 54891153) (lf 17479744657466) (lf 54891153) (lf 54891153)) (node (lf 33484826840) (lf 8600948529221644) (lf 33484826840) (lf 33484826840))) (node (node (lf 29167530645) (lf 13770112929836) (lf 29167530645) (lf 29167530645)) (node (lf 16257413657) (lf 13219120837660) (lf 16257413657) (lf 16257413657)) (node (lf 42571) (lf 16795909023756) (lf 42571) (lf 42571)) (node (lf 211225) (lf 8601361919826964) (lf 211225) (lf 211225)))) (node (node (node (lf 5509637) (lf 212301) (lf 22294847526) (lf 5509637)) (node (lf 86569) (lf 13763241588752) (lf 86569) (lf 86569)) (node (lf 34275683999) (lf 8953894180286494) (lf 34275683999) (lf 34275683999)) (node (lf 14119375401) (lf 7330049980126216) (lf 14119375401) (lf 14119375401))) (node (node (lf 10342373899) (lf 205185) (lf 14319978842160) (lf 10342373899)) (node (lf 5408123594653062180) (lf 8951006083193872) (lf 5408123594653062180) (lf 5408123594653062180)) (node (lf 31327621769) (lf 17477865609260) (lf 31327621769) (lf 31327621769)) (node (lf 62771921) (lf 11701114131468) (lf 62771921) (lf 62771921))) (node (node (lf 75283) (lf 25812566044) (lf 75283) (lf 75283)) (node (lf 30696981) (lf 8739488605966360) (lf 30696981) (lf 30696981)) (node (lf 32939281045) (lf 7473268886903872) (lf 32939281045) (lf 32939281045)) (node (lf 65918651) (lf 16789066016788) (lf 65918651) (lf 65918651))) (node (node (lf 49100435) (lf 14180682603574) (lf 49100435) (lf 49100435)) (node (lf 25685227187) (lf 17069305270300) (lf 25685227187) (lf 25685227187)) (node (lf 48671) (lf 16383598451748) (lf 48671) (lf 48671)) (node (lf 218399) (lf 27959271472) (lf 218399) (lf 218399)))) (node (node (node (lf 51718789) (lf 218453) (lf 16790399770666) (lf 51718789)) (node (lf 14103628297) (lf 8947707548285968) (lf 14103628297) (lf 14103628297)) (node (lf 25953925280) (lf 8949634914874408) (lf 25953925280) (lf 25953925280)) (node (lf 61182633) (lf 8316449356544008) (lf 61182633) (lf 61182633))) (node (node (lf 23123270276) (lf 12526289710096) (lf 8597929972496434) (lf 23123270276)) (node (lf 8316454338906252) (lf 5921852599843864) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 12503521805) (lf 7261199237939254) (lf 12503521805) (lf 12503521805)) (node (lf 30729813) (lf 16236615327756) (lf 30729813) (lf 30729813))) (node (node (lf 20440228996) (lf 13422887981086) (lf 20440228996) (lf 20440228996)) (node (lf 8470160935) (lf 13765120637980) (lf 8470160935) (lf 8470160935)) (node (lf 111303) (lf 17070110579788) (lf 111303) (lf 111303)) (node (lf 34291182830) (lf 6626364143719444) (lf 34291182830) (lf 34291182830))) (node (node (lf 25677872795) (lf 25812572224) (lf 25677872795) (lf 25677872795)) (node (lf 8809175004828826) (lf 11566098436126) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 117411) (lf 32804497456) (lf 117411) (lf 117411)) (node (lf 208171) (lf 11704337454116) (lf 208171) (lf 208171)))) (node (node (node (lf 9804452357) (lf 202089) (lf 8175716430542890) (lf 9804452357)) (node (lf 10492233063875594) (lf 8948669620967440) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 5840189336398889988) (lf 8951009304419368) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 61707947) (lf 10189285632012) (lf 61707947) (lf 61707947))) (node (node (lf 54345359) (lf 17061789058576) (lf 16799258171448) (lf 54345359)) (node (lf 31993711758) (lf 6556133374842904) (lf 31993711758) (lf 31993711758)) (node (lf 14321487285390) (lf 8740317266225206) (lf 14321487285390) (lf 14321487285390)) (node (lf 65400551) (lf 6697968765270028) (lf 65400551) (lf 65400551))) (node (node (lf 41758355) (lf 17068644167710) (lf 41758355) (lf 41758355)) (node (lf 17068599) (lf 12804923349020) (lf 17068599) (lf 17068599)) (node (lf 31765017) (lf 14527762571272) (lf 31765017) (lf 31765017)) (node (lf 209815) (lf 12939141607444) (lf 209815) (lf 209815))) (node (node (lf 13215790084240) (lf 28505319500) (lf 13215790084240) (lf 13215790084240)) (node (lf 25819444396) (lf 12528171117598) (lf 25819444396) (lf 25819444396)) (node (lf 30726757) (lf 7327988395808776) (lf 30726757) (lf 30726757)) (node (lf 214327) (lf 16377276031012) (lf 214327) (lf 214327))))) (node (node (node (node (lf 71303) (lf 198981) (lf 8598065532402724) (lf 71303)) (node (lf 10347921624810502) (lf 7047339124469776) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 34276212407) (lf 7472852006637598) (lf 34276212407) (lf 34276212407)) (node (lf 64869095) (lf 6907425195051016) (lf 64869095) (lf 64869095))) (node (node (lf 11279883) (lf 221561) (lf 31165804592) (lf 11279883)) (node (lf 14641550861) (lf 8738937776406544) (lf 14641550861) (lf 14641550861)) (node (lf 10890807817) (lf 7261197895761964) (lf 10890807817) (lf 10890807817)) (node (lf 122603) (lf 16789063919628) (lf 122603) (lf 122603))) (node (node (lf 28089589389) (lf 14594741413912) (lf 28089589389) (lf 28089589389)) (node (lf 16654588003474) (lf 7471889128649752) (lf 16654588003474) (lf 16654588003474)) (node (lf 58963) (lf 8740317803096122) (lf 58963) (lf 58963)) (node (lf 128635) (lf 11289065703438) (lf 128635) (lf 128635))) (node (node (lf 14863981684872) (lf 14182429793324) (lf 14863981684872) (lf 14863981684872)) (node (lf 8471737899) (lf 14593515615260) (lf 8471737899) (lf 8471737899)) (node (lf 63003) (lf 14522665423892) (lf 63003) (lf 63003)) (node (lf 218393) (lf 22053679140) (lf 218393) (lf 218393)))) (node (node (node (lf 9705989) (lf 221517) (lf 15965226037286) (lf 9705989)) (node (lf 14103629349) (lf 17061789054992) (lf 14103629349) (lf 14103629349)) (node (lf 17071677) (lf 7048716735240232) (lf 17071677) (lf 17071677)) (node (lf 6489412817325690920) (lf 14311925768200) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 10346570253) (lf 33337176099) (lf 16245742149680) (lf 10346570253)) (node (lf 31855040165) (lf 10878086297624) (lf 31855040165) (lf 31855040165)) (node (lf 8177645701663880) (lf 8740315924047916) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 32005804240) (lf 6696731814679564) (lf 32005804240) (lf 32005804240))) (node (node (lf 13383187) (lf 42768412) (lf 13383187) (lf 13383187)) (node (lf 14961173) (lf 17475181254680) (lf 14961173) (lf 14961173)) (node (lf 8599858840176788) (lf 8951424842508352) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 64346813) (lf 11289873106964) (lf 64346813) (lf 64346813))) (node (node (lf 9996488740972556) (lf 17480967322678) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 25416263323) (lf 33317492764) (lf 25416263323) (lf 25416263323)) (node (lf 110752) (lf 28364533802) (lf 110752) (lf 110752)) (node (lf 202021) (lf 16241729263666) (lf 202021) (lf 202021)))) (node (node (node (lf 3936775) (lf 217431) (lf 6908391831135274) (lf 3936775)) (node (lf 22726658697) (lf 6766963657297936) (lf 22726658697) (lf 22726658697)) (node (lf 35395) (lf 7472303592996904) (lf 35395) (lf 35395)) (node (lf 28628523) (lf 8176261622958088) (lf 28628523) (lf 28628523))) (node (node (lf 10611335695) (lf 13213483681296) (lf 8600953629495346) (lf 10611335695)) (node (lf 62740135) (lf 6766277536267288) (lf 62740135) (lf 62740135)) (node (lf 5984586550283113484) (lf 13768342933558) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 64349909) (lf 6626912825795596) (lf 64349909) (lf 64349909))) (node (node (lf 28494080644) (lf 13215362729502) (lf 28494080644) (lf 28494080644)) (node (lf 5588619149531696150) (lf 17063668104220) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 126675) (lf 17488066179148) (lf 126675) (lf 126675)) (node (lf 33354305) (lf 12251944214548) (lf 33354305) (lf 33354305))) (node (node (lf 13078217176206) (lf 14594751899712) (lf 13078217176206) (lf 13078217176206)) (node (lf 8740173341) (lf 6415396690745374) (lf 8740173341) (lf 8740173341)) (node (lf 118435) (lf 13081955302460) (lf 118435) (lf 118435)) (node (lf 203057) (lf 8174478674646052) (lf 203057) (lf 203057)))) (node (node (node (lf 9808654857) (lf 199021) (lf 8598066337709098) (lf 9808654857)) (node (lf 61692587) (lf 12526292069392) (lf 61692587) (lf 61692587)) (node (lf 15694935983236) (lf 6556823253969964) (lf 15694935983236) (lf 15694935983236)) (node (lf 14656248365) (lf 6695219986180108) (lf 14656248365) (lf 14656248365))) (node (node (lf 6581132813) (lf 17474107491856) (lf 8316593774820412) (lf 6581132813)) (node (lf 8737018385) (lf 7259820821862424) (lf 8737018385) (lf 8737018385)) (node (lf 107089) (lf 13219123986490) (lf 107089) (lf 107089)) (node (lf 66973415) (lf 8316449893414924) (lf 66973415) (lf 66973415))) (node (node (lf 6414433838244998) (lf 13423427475496) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8739122713) (lf 14179318126620) (lf 8739122713) (lf 8739122713)) (node (lf 56994457) (lf 11288806443020) (lf 56994457) (lf 56994457)) (node (lf 201993) (lf 15962810118164) (lf 201993) (lf 201993))) (node (node (lf 26147) (lf 34142485580) (lf 26147) (lf 26147)) (node (lf 17062723131) (lf 8949358694788126) (lf 17062723131) (lf 17062723131)) (node (lf 62247653) (lf 6624438387743752) (lf 62247653) (lf 62247653)) (node (lf 212283) (lf 6697284791723044) (lf 212283) (lf 212283))))) (node (node (node (node (lf 75403) (lf 209223) (lf 8317827504185380) (lf 75403)) (node (lf 44387975) (lf 8736188997316624) (lf 44387975) (lf 44387975)) (node (lf 50165431) (lf 14589757528094) (lf 50165431) (lf 50165431)) (node (lf 62770887) (lf 8596275067897864) (lf 62770887) (lf 62770887))) (node (node (lf 44898955) (lf 210303) (lf 13494268229680) (lf 44898955)) (node (lf 8200149517) (lf 8739487532224528) (lf 8200149517) (lf 8200149517)) (node (lf 5912387943877872708) (lf 13767000756268) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 66969295) (lf 11288799365132) (lf 66969295) (lf 66969295))) (node (node (lf 21647137417) (lf 26213891100) (lf 21647137417) (lf 21647137417)) (node (lf 14968357) (lf 13214560583704) (lf 14968357) (lf 14968357)) (node (lf 124627) (lf 7261750335934528) (lf 124627) (lf 124627)) (node (lf 130811) (lf 8316450161850382) (lf 130811) (lf 130811))) (node (node (lf 8141339) (lf 17477875334188) (lf 8141339) (lf 8141339)) (node (lf 16525325867) (lf 25789759516) (lf 16525325867) (lf 16525325867)) (node (lf 104091) (lf 28364587050) (lf 104091) (lf 104091)) (node (lf 215325) (lf 12942120613930) (lf 215325) (lf 215325)))) (node (node (node (lf 37032581) (lf 216399) (lf 12254897004586) (lf 37032581)) (node (lf 7661178377) (lf 6414432739015696) (lf 7661178377) (lf 7661178377)) (node (lf 8740172337) (lf 8737566608087080) (lf 8740172337) (lf 8740172337)) (node (lf 61197993) (lf 12937530994696) (lf 61197993) (lf 61197993))) (node (node (lf 4830535840238408708) (lf 19344930832) (lf 16799258171440) (lf 4830535840238408708)) (node (lf 25412586125) (lf 12802238986264) (lf 25412586125) (lf 25412586125)) (node (lf 5948486421909898250) (lf 7049680686969910) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 30729779) (lf 8596687921632268) (lf 30729779) (lf 30729779))) (node (node (lf 47003283) (lf 28496930844) (lf 47003283) (lf 47003283)) (node (lf 30702117) (lf 8740313239693336) (lf 30702117) (lf 30702117)) (node (lf 61017) (lf 17481623705672) (lf 61017) (lf 61017)) (node (lf 64084156) (lf 7329639273875476) (lf 64084156) (lf 64084156))) (node (node (lf 5119330265992800268) (lf 25007265850) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 25684698795) (lf 17482429013020) (lf 25684698795) (lf 25684698795)) (node (lf 54885) (lf 16246161070122) (lf 54885) (lf 54885)) (node (lf 200999) (lf 16243071440956) (lf 200999) (lf 200999)))) (node (node (node (lf 37556871) (lf 215387) (lf 12942094397482) (lf 37556871)) (node (lf 22726396040) (lf 6415394811697168) (lf 22726396040) (lf 22726396040)) (node (lf 102083) (lf 7472853348814888) (lf 102083) (lf 102083)) (node (lf 62773995) (lf 8599298724896776) (lf 62773995) (lf 62773995))) (node (node (lf 9505144613903882) (lf 13763241608720) (lf 14318905096248) (lf 9505144613903882)) (node (lf 50155151) (lf 6063277284020248) (lf 50155151) (lf 50155151)) (node (lf 14918915599) (lf 8950598866604086) (lf 14918915599) (lf 14918915599)) (node (lf 64342741) (lf 8597237677450252) (lf 64342741) (lf 64342741))) (node (node (lf 6565383) (lf 26213914654) (lf 6565383) (lf 6565383)) (node (lf 25683644055) (lf 13216704909340) (lf 25683644055) (lf 25683644055)) (node (lf 126615) (lf 8953901428043860) (lf 126615) (lf 126615)) (node (lf 199555) (lf 16237689069588) (lf 199555) (lf 199555))) (node (node (lf 42286745) (lf 17480969944128) (lf 42286745) (lf 42286745)) (node (lf 17070637) (lf 11840976345118) (lf 17070637) (lf 17070637)) (node (lf 124611) (lf 5779876012365832) (lf 124611) (lf 124611)) (node (lf 202035) (lf 12254091698212) (lf 202035) (lf 202035)))) (node (node (node (lf 4758337233298133510) (lf 207213) (lf 8601227433662506) (lf 4758337233298133510)) (node (lf 61699755) (lf 8949356815739920) (lf 61699755) (lf 61699755)) (node (lf 20746823) (lf 7260510700989484) (lf 20746823) (lf 20746823)) (node (lf 62248621) (lf 8384069859026956) (lf 62248621) (lf 62248621))) (node (node (lf 10884489743) (lf 13421544225816) (lf 8387374836385852) (lf 10884489743)) (node (lf 20899323729936) (lf 6556820569615384) (lf 20899323729936) (lf 20899323729936)) (node (lf 10891858449) (lf 8950049647657018) (lf 10891858449) (lf 10891858449)) (node (lf 127609) (lf 8386956077071372) (lf 127609) (lf 127609))) (node (node (lf 9855475836790792) (lf 17480963652648) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 17068585) (lf 12806265531420) (lf 17068585) (lf 17068585)) (node (lf 65385161) (lf 18812268556) (lf 65385161) (lf 65385161)) (node (lf 203021) (lf 6909076073117716) (lf 203021) (lf 203021))) (node (node (lf 91811) (lf 17482447125582) (lf 91811) (lf 91811)) (node (lf 8471211551) (lf 7260783699850270) (lf 8471211551) (lf 8471211551)) (node (lf 64346853) (lf 10188750858248) (lf 64346853) (lf 64346853)) (node (lf 220475) (lf 12941289091108) (lf 220475) (lf 220475)))))) (node (node (node (node (node (lf 9739) (lf 211265) (lf 16789594468388) (lf 9739)) (node (lf 23264053893) (lf 10464695169040) (lf 23264053893) (lf 23264053893)) (node (lf 11197297449266206) (lf 13215365890078) (lf 11197297449266206) (lf 11197297449266206)) (node (lf 60132005) (lf 21510512648) (lf 60132005) (lf 60132005))) (node (node (lf 7048438653193348) (lf 203659) (lf 16241715602480) (lf 7048438653193348)) (node (lf 6588487181) (lf 7471888054907920) (lf 6588487181) (lf 6588487181)) (node (lf 60657287) (lf 7049679344792620) (lf 60657287) (lf 60657287)) (node (lf 17074804303) (lf 21511565324) (lf 17074804303) (lf 17074804303))) (node (node (lf 9573450028423176) (lf 13214557423128) (lf 8390123615475772) (lf 9573450028423176)) (node (lf 15492627) (lf 7471614250740760) (lf 15492627) (lf 15492627)) (node (lf 54894225) (lf 14181197191226) (lf 54894225) (lf 54894225)) (node (lf 6777679273082794040) (lf 8317824282959884) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 9857679021582344) (lf 13217242578988) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 31748633) (lf 14592978742300) (lf 31748633) (lf 31748633)) (node (lf 47691) (lf 13075512851468) (lf 47691) (lf 47691)) (node (lf 215313) (lf 7331838297147412) (lf 215313) (lf 215313)))) (node (node (node (lf 6836920372497540) (lf 221513) (lf 8601364067310628) (lf 6836920372497540)) (node (lf 60640903) (lf 12526286288912) (lf 60640903) (lf 60640903)) (node (lf 34275686047) (lf 8951007962242078) (lf 34275686047) (lf 34275686047)) (node (lf 119401) (lf 11700577260552) (lf 119401) (lf 119401))) (node (node (lf 44906123) (lf 221567) (lf 14319173532720) (lf 44906123)) (node (lf 14641547789) (lf 17474107512848) (lf 14641547789) (lf 14641547789)) (node (lf 31327621829) (lf 14179318143020) (lf 31327621829) (lf 31327621829)) (node (lf 66969295) (lf 8314800625960972) (lf 66969295) (lf 66969295))) (node (node (lf 14313150027912) (lf 26220194844) (lf 14313150027912) (lf 14313150027912)) (node (lf 30702131) (lf 13764316401688) (lf 30702131) (lf 30702131)) (node (lf 6128138514200037396) (lf 14594320930880) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 66975467) (lf 21513662484) (lf 66975467) (lf 66975467))) (node (node (lf 41760403) (lf 13770115551286) (lf 41760403) (lf 41760403)) (node (lf 5660817894048289818) (lf 26863505436) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 24418845) (lf 14525085546532) (lf 24418845) (lf 24418845)) (node (lf 213279) (lf 41971760) (lf 213279) (lf 213279)))) (node (node (node (lf 43326085) (lf 212309) (lf 14316489170986) (lf 43326085)) (node (lf 14105727525) (lf 7258857675439120) (lf 14105727525) (lf 14105727525)) (node (lf 25954187937) (lf 12804391203880) (lf 25954187937) (lf 25954187937)) (node (lf 33481411241) (lf 6909074462504968) (lf 33481411241) (lf 33481411241))) (node (node (lf 11839114384516) (lf 11841665259536) (lf 16379155083314) (lf 11839114384516)) (node (lf 16243074880676) (lf 14588952197144) (lf 16243074880676) (lf 16243074880676)) (node (lf 10354461197) (lf 8949636793922614) (lf 10354461197) (lf 10354461197)) (node (lf 65922739) (lf 13487825772556) (lf 65922739) (lf 65922739))) (node (node (lf 22297109) (lf 34134096924) (lf 22297109) (lf 22297109)) (node (lf 10844766130423828) (lf 12528165338140) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 60951) (lf 8951425916250184) (lf 60951) (lf 60951)) (node (lf 33349183) (lf 11702187873300) (lf 33349183) (lf 33349183))) (node (node (lf 10069198377858062) (lf 17480968371258) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 6697975103968410) (lf 6415121812836382) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 120549) (lf 24932400) (lf 120549) (lf 120549)) (node (lf 203051) (lf 8174203796737060) (lf 203051) (lf 203051)))) (node (node (node (lf 70153) (lf 209251) (lf 16790399774762) (lf 70153)) (node (lf 87595) (lf 7259819748120592) (lf 87595) (lf 87595)) (node (lf 10353936901) (lf 17477328738344) (lf 10353936901) (lf 10353936901)) (node (lf 62772939) (lf 11015017211916) (lf 62772939) (lf 62772939))) (node (node (lf 54338191) (lf 14590444349456) (lf 16793084132408) (lf 54338191)) (node (lf 31993713830) (lf 8737289582694424) (lf 31993713830) (lf 31993713830)) (node (lf 32132931215) (lf 7473267544726582) (lf 32132931215) (lf 32132931215)) (node (lf 33353271) (lf 15961736376332) (lf 33353271) (lf 33353271))) (node (node (lf 40185491) (lf 17063668106782) (lf 40185491) (lf 40185491)) (node (lf 16929599868054) (lf 17065010286620) (lf 16929599868054) (lf 16929599868054)) (node (lf 23374361) (lf 18275397640) (lf 23374361) (lf 23374361)) (node (lf 206083) (lf 8315763772384276) (lf 206083) (lf 206083))) (node (node (lf 42283665) (lf 17481641819208) (lf 42283665) (lf 42283665)) (node (lf 50690747) (lf 6556821374921758) (lf 50690747) (lf 50690747)) (node (lf 30724709) (lf 6624300948789256) (lf 30724709) (lf 30724709)) (node (lf 220469) (lf 14315683864612) (lf 220469) (lf 220469))))) (node (node (node (node (lf 75397) (lf 219457) (lf 8316453114640420) (lf 75397)) (node (lf 8033879178167428) (lf 6414020422152208) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 34276212411) (lf 8950045889560606) (lf 34276212411) (lf 34276212411)) (node (lf 29150791) (lf 5992631513925640) (lf 29150791) (lf 29150791))) (node (node (lf 71179) (lf 215971) (lf 25517649968) (lf 71179)) (node (lf 14641550885) (lf 13213486841872) (lf 14641550885) (lf 14641550885)) (node (lf 9816541705) (lf 8949635451745324) (lf 9816541705) (lf 9816541705)) (node (lf 25168269071438) (lf 15964430192652) (lf 25168269071438) (lf 25168269071438))) (node (node (lf 9575653213214728) (lf 26212341784) (lf 8601235755161704) (lf 9575653213214728)) (node (lf 32662972051) (lf 7049676660438040) (lf 32662972051) (lf 32662972051)) (node (lf 107153) (lf 7473268081597498) (lf 107153) (lf 107153)) (node (lf 17144231350488) (lf 8601223407130636) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 11015690987656) (lf 23128217644) (lf 11015690987656) (lf 11015690987656)) (node (lf 16255308313) (lf 13768878748700) (lf 16255308313) (lf 16255308313)) (node (lf 42523) (lf 11289880184852) (lf 42523) (lf 42523)) (node (lf 213273) (lf 11704364717092) (lf 213273) (lf 213273)))) (node (node (node (lf 9703941) (lf 215373) (lf 12941557522470) (lf 9703941)) (node (lf 6587436581) (lf 19347290128) (lf 6587436581) (lf 6587436581)) (node (lf 66944671) (lf 6415398032922664) (lf 66944671) (lf 66944671)) (node (lf 16267907625) (lf 18268315656) (lf 16267907625) (lf 16267907625))) (node (node (lf 3896777221) (lf 209281) (lf 15969252575280) (lf 3896777221)) (node (lf 5408123594249619468) (lf 8740312165951504) (lf 5408123594249619468) (lf 5408123594249619468)) (node (lf 8177645701663940) (lf 7473266202549292) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62247633) (lf 6274519346467852) (lf 62247633) (lf 62247633))) (node (node (lf 6040083) (lf 26222821404) (lf 6040083) (lf 6040083)) (node (lf 16020005) (lf 8950594840072216) (lf 16020005) (lf 16020005)) (node (lf 16796599297220) (lf 8739906291539008) (lf 16796599297220) (lf 16796599297220)) (node (lf 65923821) (lf 5992633124538388) (lf 65923821) (lf 65923821))) (node (node (lf 49100427) (lf 14182432414774) (lf 49100427) (lf 49100427)) (node (lf 25685227179) (lf 17481623703580) (lf 25685227179) (lf 25685227179)) (node (lf 56992417) (lf 16795915315236) (lf 56992417) (lf 56992417)) (node (lf 220447) (lf 31717382192) (lf 220447) (lf 220447)))) (node (node (node (lf 51726981) (lf 221525) (lf 12254898578474) (lf 51726981)) (node (lf 7663276553) (lf 6063276210278416) (lf 7663276553) (lf 7663276553)) (node (lf 50691232) (lf 7050091124785192) (lf 50691232) (lf 50691232)) (node (lf 33481396905) (lf 8386818101245960) (lf 33481396905) (lf 33481396905))) (node (node (lf 73231) (lf 13424763366416) (lf 8316592432643122) (lf 73231)) (node (lf 16243074877580) (lf 6062590089247768) (lf 16243074877580) (lf 16243074877580)) (node (lf 14649952781) (lf 7472305472045110) (lf 14649952781) (lf 14649952781)) (node (lf 31779413) (lf 16374054805516) (lf 31779413) (lf 31779413))) (node (node (lf 14588969297028) (lf 11841668929566) (lf 14588969297028) (lf 14588969297028)) (node (lf 5586648824694721558) (lf 21226339356) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 126681) (lf 17482429013068) (lf 126681) (lf 126681)) (node (lf 34291182782) (lf 6696732888421396) (lf 34291182782) (lf 34291182782))) (node (node (lf 25677872783) (lf 26222827584) (lf 25677872783) (lf 25677872783)) (node (lf 8809174868251802) (lf 7470652983365662) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 120551) (lf 23912542258) (lf 120551) (lf 120551)) (node (lf 216365) (lf 6626366291203108) (lf 216365) (lf 216365)))) (node (node (node (lf 5509489161) (lf 204137) (lf 8316453919946794) (lf 5509489161)) (node (lf 5372024290913567754) (lf 6556819495873552) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 5840189336935760900) (lf 8740315387177000) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 8812479994762410) (lf 6273007517968396) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 7258857692533894) (lf 17064345530384) (lf 16799526607928) (lf 7258857692533894)) (node (lf 8737020457) (lf 6767239608948760) (lf 8737020457) (lf 8737020457)) (node (lf 16383207117966) (lf 8951423500331062) (lf 16383207117966) (lf 16383207117966)) (node (lf 65400503) (lf 6909074999375884) (lf 65400503) (lf 65400503))) (node (node (lf 48049811) (lf 17476666063902) (lf 48049811) (lf 48049811)) (node (lf 14970409) (lf 13217241782300) (lf 14970409) (lf 14970409)) (node (lf 111317) (lf 10189294807052) (lf 111317) (lf 111317)) (node (lf 222127) (lf 13076581085204) (lf 222127) (lf 222127))) (node (node (lf 18979) (lf 33337176140) (lf 18979) (lf 18979)) (node (lf 97855) (lf 7260508821941278) (lf 97855) (lf 97855)) (node (lf 28625477) (lf 8313150821636104) (lf 28625477) (lf 28625477)) (node (lf 219447) (lf 16789594464292) (lf 219447) (lf 219447))))) (node (node (node (node (lf 75399) (lf 200005) (lf 7331840444631076) (lf 75399)) (node (lf 10351222039006754) (lf 10464707751952) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 50691743) (lf 8739489411272734) (lf 50691743) (lf 50691743)) (node (lf 61198023) (lf 7329637663262728) (lf 61198023) (lf 61198023))) (node (node (lf 19682827) (lf 199555) (lf 31703724080) (lf 19682827)) (node (lf 8200149541) (lf 8950044010512400) (lf 8200149541) (lf 8200149541)) (node (lf 14112033289) (lf 7472304129867820) (lf 14112033289) (lf 14112033289)) (node (lf 66969319) (lf 5992632050796556) (lf 66969319) (lf 66969319))) (node (node (lf 21647138441) (lf 17068642594840) (lf 21647138441) (lf 21647138441)) (node (lf 16655124874386) (lf 8738526533284888) (lf 16655124874386) (lf 16655124874386)) (node (lf 42515) (lf 8951424037201978) (lf 42515) (lf 42515)) (node (lf 33355323) (lf 19073622030) (lf 33355323) (lf 33355323))) (node (node (lf 14864921996424) (lf 14591657289772) (lf 14864921996424) (lf 14864921996424)) (node (lf 8202774059) (lf 17067426214940) (lf 8202774059) (lf 8202774059)) (node (lf 6237280849675981850) (lf 28358766612) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 220441) (lf 16239850215460) (lf 220441) (lf 220441)))) (node (node (node (lf 18094597) (lf 210255) (lf 6909078489036838) (lf 18094597)) (node (lf 7663276583) (lf 17474107488272) (lf 7663276583) (lf 7663276583)) (node (lf 8740696625) (lf 11842318522408) (lf 8740696625) (lf 8740696625)) (node (lf 12674634408824872) (lf 15961199501320) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 10342373893) (lf 10464705392656) (lf 16383181627440) (lf 10342373893)) (node (lf 25412589197) (lf 11565283686424) (lf 25412589197) (lf 25412589197)) (node (lf 8177645701662856) (lf 8951422158153772) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62511312) (lf 6907838048785420) (lf 62511312) (lf 62511312))) (node (node (lf 39660179) (lf 51157020) (lf 39660179) (lf 39660179)) (node (lf 30700069) (lf 7473263518194712) (lf 30700069) (lf 30700069)) (node (lf 16796195850388) (lf 8953898743689280) (lf 16796195850388) (lf 16796195850388)) (node (lf 65661164) (lf 6625951826855956) (lf 65661164) (lf 65661164))) (node (node (lf 9998687764228108) (lf 13219146793018) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 33738290867) (lf 34124371996) (lf 33738290867) (lf 33738290867)) (node (lf 106656) (lf 14525087119402) (lf 106656) (lf 106656)) (node (lf 207141) (lf 16791485081650) (lf 207141) (lf 207141)))) (node (node (node (lf 10228231) (lf 221527) (lf 8175029235770410) (lf 10228231)) (node (lf 31317118629) (lf 11564219387920) (lf 31317118629) (lf 31317118629)) (node (lf 36419) (lf 8738940997632040) (lf 36419) (lf 36419)) (node (lf 32300651) (lf 8177086256685064) (lf 32300651) (lf 32300651))) (node (node (lf 10611334667) (lf 13216054804496) (lf 8390122273298482) (lf 10611334667)) (node (lf 50157199) (lf 7469964983286808) (lf 50157199) (lf 50157199)) (node (lf 5984586550283110412) (lf 7261748993757238) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 65399525) (lf 6697281570497548) (lf 65399525) (lf 65399525))) (node (node (lf 77335) (lf 13215363530782) (lf 77335) (lf 77335)) (node (lf 5588619561984085014) (lf 17475986537500) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 108183) (lf 8740320487450702) (lf 108183) (lf 108183)) (node (lf 100727872) (lf 19878928404) (lf 100727872) (lf 100727872))) (node (node (lf 13078217174158) (lf 17068242825280) (lf 13078217174158) (lf 13078217174158)) (node (lf 16021037) (lf 6556134180149278) (lf 16021037) (lf 16021037)) (node (lf 124651) (lf 16246165788732) (lf 124651) (lf 124651)) (node (lf 207153) (lf 8315216164049956) (lf 207153) (lf 207153)))) (node (node (node (lf 4757210232804084740) (lf 200045) (lf 7331841249937450) (lf 4757210232804084740)) (node (lf 25144153739) (lf 7260506942893072) (lf 25144153739) (lf 25144153739)) (node (lf 8036632260609156) (lf 6767929488075820) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 25028547102764) (lf 6906326220285964) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 10876100109) (lf 17474107508240) (lf 7331843665856572) (lf 10876100109)) (node (lf 10700453749739536) (lf 7470927055968280) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 10892384841) (lf 7261199774810170) (lf 10892384841) (lf 10892384841)) (node (lf 66973367) (lf 8386818638116876) (lf 66973367) (lf 66973367))) (node (node (lf 78361) (lf 13216730873896) (lf 78361) (lf 78361)) (node (lf 16257413687) (lf 14591636559900) (lf 16257413687) (lf 16257413687)) (node (lf 111305) (lf 14521858017292) (lf 111305) (lf 111305)) (node (lf 206089) (lf 16237689073684) (lf 206089) (lf 206089))) (node (node (lf 84643) (lf 14596229081166) (lf 84643) (lf 84643)) (node (lf 8740695583) (lf 6768202486936606) (lf 8740695583) (lf 8740695583)) (node (lf 64344805) (lf 7328125834763272) (lf 64344805) (lf 64344805)) (node (lf 215355) (lf 8315765919867940) (lf 215355) (lf 215355))))) (node (node (node (node (lf 83595) (lf 211273) (lf 8319476771639332) (lf 83595)) (node (lf 60641959) (lf 8947295231422480) (lf 60641959) (lf 60641959)) (node (lf 25684700831) (lf 17063668127774) (lf 25684700831) (lf 25684700831)) (node (lf 62770855) (lf 11425699351560) (lf 62770855) (lf 62770855))) (node (node (lf 53287563) (lf 211867) (lf 14318905096240) (lf 53287563)) (node (lf 14645748269) (lf 8950593766330384) (lf 14645748269) (lf 14645748269)) (node (lf 5911824443228325896) (lf 7261747651579948) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 130799) (lf 6625950753114124) (lf 130799) (lf 130799))) (node (node (lf 28089588361) (lf 22591328284) (lf 28089588361) (lf 28089588361)) (node (lf 14968341) (lf 7261195211407384) (lf 14968341) (lf 14968341)) (node (lf 108179) (lf 7472856570040384) (lf 108179) (lf 108179)) (node (lf 128755) (lf 11291507836948) (lf 128755) (lf 128755))) (node (node (lf 7616019) (lf 17480964701228) (lf 7616019) (lf 7616019)) (node (lf 16524273195) (lf 14182002491420) (lf 16524273195) (lf 16524273195)) (node (lf 128667) (lf 14522669618212) (lf 128667) (lf 128667)) (node (lf 217373) (lf 13491876431914) (lf 217373) (lf 217373)))) (node (node (node (lf 39129733) (lf 221519) (lf 22831718442) (lf 39129733)) (node (lf 14107824679) (lf 6555170228419600) (lf 14107824679) (lf 14107824679)) (node (lf 17070649) (lf 8948672842192936) (lf 17070649) (lf 17070649)) (node (lf 33481412297) (lf 13074970472456) (lf 33481412297) (lf 33481412297))) (node (node (lf 23257750155) (lf 26210220048) (lf 12943168139314) (lf 23257750155)) (node (lf 31859235493) (lf 13214557419544) (lf 31859235493) (lf 31859235493)) (node (lf 61707915) (lf 12806270252086) (lf 61707915) (lf 61707915)) (node (lf 64875251) (lf 12250870472716) (lf 64875251) (lf 64875251))) (node (node (lf 76309) (lf 28505319452) (lf 76309) (lf 76309)) (node (lf 30702101) (lf 8951419473799192) (lf 30702101) (lf 30702101)) (node (lf 45591) (lf 7473269960645704) (lf 45591) (lf 45591)) (node (lf 130687) (lf 8314801699702804) (lf 130687) (lf 130687))) (node (node (lf 9998691925764108) (lf 26221254714) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 25684694683) (lf 17070915889180) (lf 25684694683) (lf 25684694683)) (node (lf 54887) (lf 16795916888106) (lf 54887) (lf 54887)) (node (lf 202023) (lf 5992772710976548) (lf 202023) (lf 202023)))) (node (node (node (lf 43848327) (lf 221531) (lf 13079533875242) (lf 43848327)) (node (lf 31182900388) (lf 6556132301101072) (lf 31182900388) (lf 31182900388)) (node (lf 104131) (lf 8739490753450024) (lf 104131) (lf 104131)) (node (lf 65919723) (lf 11014211902476) (lf 65919723) (lf 65919723))) (node (node (lf 9505144613903878) (lf 13770105589776) (lf 16243057784888) (lf 9505144613903878)) (node (lf 62750375) (lf 6555858496933912) (lf 62750375) (lf 62750375)) (node (lf 6020685853485732934) (lf 14180660320310) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 17075377129684) (lf 12938067865612) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 14430743) (lf 14178131155998) (lf 14430743) (lf 14430743)) (node (lf 33201942183) (lf 13766462820380) (lf 33201942183) (lf 33201942183)) (node (lf 16934037458070) (lf 9639002118152) (lf 16934037458070) (lf 16934037458070)) (node (lf 199939) (lf 16787446980628) (lf 199939) (lf 199939))) (node (node (lf 25946308241) (lf 26894702664) (lf 25946308241) (lf 25946308241)) (node (lf 17070621) (lf 7259821627168798) (lf 17070621) (lf 17070621)) (node (lf 124579) (lf 5990982246471688) (lf 124579) (lf 124579)) (node (lf 211253) (lf 22026412068) (lf 211253) (lf 211253)))) (node (node (node (lf 4758337233298133508) (lf 197999) (lf 23905461296) (lf 4758337233298133508)) (node (lf 8245948021818506) (lf 6768200607888400) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 5876288089845695494) (lf 7471616935095340) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 121573) (lf 8595176093132812) (lf 121573) (lf 121573))) (node (node (lf 6581131785) (lf 11841667356696) (lf 8177093236006972) (lf 6581131785)) (node (lf 20899323727888) (lf 6767926803721240) (lf 20899323727888) (lf 20899323727888)) (node (lf 23100635779088) (lf 13768879804474) (lf 23100635779088) (lf 23100635779088)) (node (lf 31779433) (lf 8598062311177228) (lf 31779433) (lf 31779433))) (node (node (lf 9857674860046344) (lf 12530072972332) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 17068569) (lf 13218583964700) (lf 17068569) (lf 17068569)) (node (lf 56988313) (lf 28356669452) (lf 56988313) (lf 56988313)) (node (lf 206093) (lf 8316450967156756) (lf 206093) (lf 206093))) (node (node (lf 84517) (lf 17070927179860) (lf 84517) (lf 84517)) (node (lf 17062196791) (lf 7471889933956126) (lf 17062196791) (lf 17062196791)) (node (lf 62245573) (lf 6624850704607240) (lf 62245573) (lf 62245573)) (node (lf 201023) (lf 13078728568868) (lf 201023) (lf 201023)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5ea2ce15a857e71d9c5a1cb9c9121ec4260fb84d21088096701808e6f6805213b85023b29ca622a84522f8867e724856215f9c5a72c8c12049899e136a2d63bd44d313b8c0a72e84d26f6857a6b644d313b85021098c021349c5a72c8c122f18eca7298452049899e33c44ef1099c6a0fb841a1058c020239cb23b48ec1109c45210387220fb84ee720887a71d8bda72e86721094bdb0fba2b9109dc0602582761098b9218b478b0fba2b513bdc822f69c76114840e1c883ee13b9cb215f9c9219886667019cba13cc2768b344ef13c9c5a1408bda71d84ee724857a6f6812632a84521e24bdb114850213c840e716872e724857a6f6812615f9cb22f69c8133cccf243a8eba3e184d92f6dc5a32a878b8bc84d913cc56272484ee7289c7513bc4ee09d8bd913bc45210387220fba309137d12e3dd44530fb83e60fa9c5a71d84de7208efe104856272486621999c0672e82768b38d8613b84f21de878a1e184513bfdc820fa9c760f99c5a0fba2be701809609d84262e48c0a18b9cba1d9866672444df0f99c5a0fb84de1348c0215a8419137c3ea71d83e671683ee140a2de10544d305e8ec21379cb9103dc6a0fb840e13485021068416300808e72c8ed31509bd9134c40e0fb84d2300841a108857e0259c922f6e2f670144d3103817a72e8ec21379c5a72c8bda89190ea3ae8f861344ecb0fb809e30384213b0c17a72e83ee10580968bf9c05304c17a72e9cb271a83ee3298caa72d9c5a137a2ca1059ca60239bda16d899e8ac44df1589ad905edcb20fb8c0a1068422014808e02780966f69ca6701817a32a84dd05edcb22f7899e22a8cf243c90fa3b28ed240c8efe237828e05e8126137e302716440f71a845a1379c76720863618f8642304887a7249c0672e9c5a140840e15e857e1349bda72c8f863e28caa3ae8ec23e890ea3dea22617c8cf21b68b762f2842e72b84ae7114f7f3b28f7d3b6cb863b690cd21ec3ee18f8642701887a72e62272678cce7295ca37208c130fb863618f86427249c0672e856221ec0963028425137dc6a0fb8c12701809609d84de1098b923008c0a18b9cb272e887a728851214fa2c27165ca311685f23e88eba3e18cbe71687666b6e2267244cbf32a84d521ecc1270183ee02584de1098b923029cba09d862e71aa226724875a728886e72044df1379c811acccbe3308b41137e31671684d23e18eba3e884de140845a71a86b2724875a8c646b3140845a71a887a17c44d314084d271a44df8c59c5a1408c1270182760fba2ce72e9c821999c9215e857e6f69cb20498caa1378f863e28eba3b08fa23de9c8209d83ee18b8d8e2ee8622025845a71a9ada1aca31b7289bef21b85f16b6c6926b69c4610a80a602c804e6fb814a0508b418c5cc1270182760fb8562724a3168c2e2ce8c263171589c92104877a1e2878613b84f21148d868c2631317ca30f3dd912e3e8630b72ea2271999c81114c3ee88982760259ada114a30722f8b41114cbc201384522f0804e37c82e70b986d1304cc12716a2be8c0c562724a2f71989c818afc3ee8af62df0239bda0069c6a0fb853a1509c9272c87668b74c1330486928bda2fa72ea2ff19c9c818bec3ee3028d86109801e18a4c13304a2f78bd9c81134c4d21359bda32a858272c62f71408662724857a15f9bda72c812632a84de8bccf863ae8fa21169c6a22185f1304dc8219c8c1272e44d3049850e1344c131169c6a0fb8c0a36184260078026014808e027862a6f69ca6049850e1348f863e28eba3b08f7a30484367114c1322a842e2dd8c123088ef62f09cb62678cba72c62ef44c8f898bace6a72c62e70fb84258b8c8b60278c0e23a62df33184fd8b6c3ee2fd84198b5d12e3e14fb744c8fb53becefa8b4d10e40c62cf361862d8b2c3ee0278c0e1074f6b4438f698b1ccda05484fd8afe2be72062c31d99c918afc66218f86727249c7672e87668aecc0a361862e00784253bdcef640a817a0a388dd8adc622189801e2e484258acdbda6fb824e07a94c98abcade2d962ab0f980b210c62a73c1a2a344f8f498a7cbfe39b629b3618dbd874cdfe380a1d18a5cb5e3a68b362756293448a28f44290498a2caee2858b658a1ca322b78abd8a0c4761179c31396caf22da496f3968e562f0496725b8a9a2594ccf22d8a5a30188f1332ccce3328b4131cd1364234c6f31c8b7631b627f2d28a4e0dba27b424a2774478f3989cc7be1c0888989bc976269626b3908bc1899c3d25a562632bb8a022d8625f39184e61f48799240c902278625b3948ea1895cb5a2b682b61c68392894c30a893cf4a44f8f19892cf5a43191490ccc3461ec87490c7c3322a8831d1e4c77205384fd1e3c7922cf878d891ccaa33b62432d6833a2c14d0733e8d062f0623f0d583a588ec6da1f8a23718286a52c1c7ee04f4a732888a722c18a5188ce2321bf86e2668623359186da584413f0b2838904dc13604f8b4188bcbb62e3a22b0258425889c27618a62230f78409) (ReplayFast.packedGroup 6 0xa183028898f1a3c78d9644f91363d28f368ba83728e19861424d8664b9987a8f895ba1c690925278b6a2bb986a04580e2704509335382e24ba986261992e661ea3e256e8ada5aca28a2da986a2b798762888b4a0a1a35a3ce911e4248a4e231986d8fdcc72445482b38e8dee20a8e9d8fcc34a1a9874a8fbcfd63fad1363fa63eb28888c62924fd344f8fd18f9c60a86063e32bd8b69352cd4a8f163df23ea3d744f90a22a463c73788dea2f05873284985f2bb8b61408d026408507b4429079353d85e5aca3c661c92e661e8d4e2b083d652783c65e28b5a0ce82ca2bb8af62b7986a56e987603886f62d28286889a3d60c24d4f0f1978a0f5949e0f495ba4b9987a1bd8ada0b2833a2d68b628f7987e38e82820c08f1a44f8f4a04f83861f781aa3538ea18f7d2e661e86f62b682ca2d6880604f8f4a284913e61a8f1a8f4c0e20c258735ac985e61998728f4978a2a792e661e98663aa811a61f587361798665aca3de5e2a2423d5910a41e8b5a61c63df61792e661e98661bba3c60ee83c252795ba5ac8b62284986e064986a045a3db05980e26f263d73c68d9644f8f4a04fa3821fe98618f4cac20b292e661e86ee8908f4a44f8f1a2bd8ade56e98768f3c2860c0623737286e688d489b1f388998f2d2e63aa98798f1d6b24b9987a6178b6a2bd8ade56e98760af86f68f0cb4a0a1a3bf367a2258eeca1e2db483720da3b738ea3b334f8ea18ebd2e661e8eaa61963ab18283318e9c1360134a0f28389e18e8cdde38663831f3a3818e7ca8a0bf630b3d28f4e44f91363cc908a42d836e8c28a4d8e6c0e20bf4353209835202e83ad0d4c8268ca83520d3804d89acc862f08cf63908e6d72dc81a88f4f5f4098f5d4bac83e88f52e772d8e164b992ea2bc8c8631d8b623868d5e374a26a39b63973d486a68e4d11e3f6638f4478f218e2cdda3748bc161ccb6227a8a1e2818a12527986e61c986a25d81aa23e89c18e1c7a28e0ce4639c637f0598ad603888fa6af830a8deca923c6913e4284e4f8d38389392ce4e3928bc18ddc08a0a6803a065637328c8a658dbc2ca8ba636b4079c820e3636728c8a5d8d8cdd62bc8e198d7c276188635b0d187aa0dc63570dca35371d8f1d711c33a0ad9c460e2634f8938301046c85e8ce41170458016046634b38e8e718cdcdd68cd5cb772d987e37592e64baa3373698dae38ea335353cd4e61c63470a19ca72889ca58d0c60a3d683324318ff58cfcdd68cece3a3a763373a6a3333498d2e2f0632f1b886a58cac8260b883a58afc3ba2da622b4318f420dc5cb75aca2be619a22a5e28db261d87be72d631f1bfa31d889cace288a2258c9dcba2944fe34098fe18c8d0c6407631f2888ace0ad828a0c08f1a3c7913e44d8f4a423838a2c58a518afe2be5ac631b377a3172be8c9238862bf8af8e598c2c98e2cb513b44f91398afe22a5e28db261d8b56365833a2d28a220f5a2be0f4949e56e8ace0ad8a52423909244d911e3d38f1e3ce83860bfa303079836d88ace5a88a83c6619622b3968db261d8d965ac87be88a62ff0c286620bf44fb13e8bc18bdc44a1b562f32b98b69210c84243662eb2d687e60d283898b7c3c639662c305980e26ed62bf2bc8b4a288827e0a195ba0f483260c78b722ae80ce27a986e3888c4e256986a2b188c6292a2bb251a2b7423a2b344d90418aac28e0dc6247447909172dc7f672d622b0a38b4a28883ba0f095ba5278ace29490924478f3a0df816661b6227294830272ed08e44d8f1d72dcb562d28a22365833a0a383723cd8f3a44d911e3d390920e28a7e2945cb33948dd62078e9d72bd08e44d8f4d729ca52424911e3ce8371728cda636b8bc1720d0c63d65c7744d8f3571ac33a8909c470dc9c2f3d2913e3cc5c070b4a23d6b6cae638643530d483a5102c07610250f31c68ada0c250eb03d8f773dd912e3b84c473118c422af50db39490cf37b8e9d40cc08a0654f8b4318f293e1cab62584e273d991323e985f532fc3f604e856e13f4a5b2968e2671d4a5b29690cd17bcafa3864577331813a15d84fd109c5ee1098f65296dc8205e9c2e2968f8a7164a5b40c872271a817a70b850672084860f7866a19b9c0672e8a5a436840a3d8912e3e18cbe8ba50db05e90da70b419b0538b41064c1920068199436cbe63339ca53e2c7663e250cf720817a70b866a19b9c0672e84f30fe84f140cdc8205e9c2e3e2c65e7244eff32c8edd3bdca9a2a7a2953b7c12a1364ed304d81953b0c4de3d84cef3a38d15296c17a70b805201d80727299c0629682760a94ca73298ced389c17a70b863a7204ccf0268ccd385ce162a78e250d7d10e436435b0d7835a0134ebf3e38f7e8aa4eb73ad80113aecebe0044cf33058c6132accd62d04c1339981352f1e30e17f48f30fba22921ecede3cb44ef22d88f1032c0ca2af44d333b85f210990ed114c3ee023857a105442744c8fa5106cc0a103c3ee106417b0fb8452103872210984ee14084d2108801e21e9cba)) (q (ReplayFast.packedGroup 6 0x281a44291586fa0648e4692687de56ea43a7606457536a456924644339185ea91094d941bc6c691ca47a0c387f62bd8b6227a8e5a0f3833a61c8a06064906e92486fa926c33a2d6a49a44f8f4a890838e06a98fa653883a0599dc1926d00e1ef8889924d4ca1be87be9268b4e924888941bc7f60ce85ea53194ce53287be23e8b4e25da49a0dc8f3244f906d926c27e0a392e6534506f2d68f4a41b90b20e289be2a18e822cb64930dca48f71d901191ecaf62d88b6a0f3a48e27a830e91c8b5a1b19872281a4925359946658995617a81aa23e897691e987d924d8720c3a4721b1a49292785ea039a49644f8f4a890a49a06aa4a361e821a411911e3c3649f9149949926d96621098f9925c0e640f8f0661e821e059994d924e452536648f0c3a4721b187f62d8833a2d68a063aaa48b5359962655a48717a81aa0e3a2a661f636b17a81aa8da888991cc30e0e08e461b1a4722999932906ce5a2bc8f2b0f68a1e2d84a6757782b60ce8b5a0e08ada6b18f1a3c78f263ca913e44d910a4318f4a3cd904a449838a1f795de1c78ada299a4862a78ade3a7992e64d8b4a0a1a41a1e88371921d5de2da8b620f689ea2858a0a648992a03aa48323e894191cc30e1b1a47239683ce5308af62d8a47f27a8b5a61c8a06648992a64980e606a88fa25d8166084a47b270a47771f8f0591cd9321b1a41e0c363ff2d3a3fd907caf62da8b620f394c227a8b5a61c8a0691b992264a992640f81aa23e897644fa41d91bd872281992261e99293cbcb4a3cb646b2b992e5919cb5a63c95d603a87120ad986e0c25ca72d29ca5918cb02386645f0a39ca5916cdd638664571f795b93b3c0124308ecd914ce46910644f2fa8bc1912c2b60c06447055824d910c84a8ec643f3548e7990ed4da90dc166656643352e816663d642f09f837104fcb5a201813d90acd3e3a664131f7a3b16b1c2b61c7949d3cbca220a39ac50c3c6c60c397b23cb8af22d887be287947617aa41227a98725ed97ba0398b4e059821e0dfa42771d8f09904c27e0a3a41188fe28e3c958772d398753cbc30e5f197b21b190da88f83da51d8f2e2db623f0c397c6436959e5ec86c61c5a23d426d0c6426623f2b6987228797b62d880ea2b797c22888b4a0a182fa3c791364239ac73678a51436d7c65ec86c62bd8b6a2d883ce51d8f2f17a89ea61c8a065ed97be5ee80e661e8166413821e3c5d0263c5430f1b1830e1bea23e39683c20ee830e0d58e463cb883e90282e24369ac5908c2fa8c9e38e3c35ac71b18af2377a32617a819e2d889ea61c8a060458a5e064821a3c1913e41b9ac56b2c2820be5ac76b29ac66f08b422af816625c88f6270994d8c9c19e2d886c650694da2d582828c9641f41b89c18c9c9ea61c8a0653194ce53280ea23e89760be89c23c69c7f44f906d3cbe23e39683c20ee830e39186c621195ba3cb86c650694ba53687f261c811653180ea71f623f0c386c61be830e391a416211a23e0f0a3261b18f2f17a8f2d8c9d4d68ec8eaa5364f2f61c8f2d88fe23e2a88b693cbc6c60459c5e297c0de03995e10c3c6c6297993239683ba5778706297993239683ba57786c60f094c20378af24c293120d58e463cba32639b42fb0c38a7e0be63273868e162aa8dda3748bea2d08cc22f04f2f3658db264b82822888b4a2b3a3260c34a5f0d58e461b1a4165778ada1c7884629799363a78ea24368a9e2ae8aaa34298ee2d883b22d082be27a89ce0678972527992a3cb8b52271902641f4a5f90595de39182821c78ada297912661c90c66488f2a03a830d299cc5e61c9921297cdc64c498726488c5e3838d963678e6e64b8cfe28c8ade2998a5e02688e9906cdc639c8d9661c8e0e3179921905c3ba8f864134b997c18f3cb2a2c483718f2ce8e84c63af8e390154b9ca324b962772888aca0a38d9e2d28a5161fc16627c821561ecc5e2b480e623e89f62505877059837d619caa22ae8e19618c1660a39ce95e2cdda31d8e115accabe3848c9224455bb3758e9d527c2820c052eb0a0a2254b9cdb22994e4f2b3a3cd353ccfe2f046c761998621b1949e5ac83c65e2833a2d683d256e82b64b9987a2b692ea2238d4e8fe987e1c382822008e4d61be24e0e2586752787ce4ba549f6198d4e8f2987e215cdee38e88563a752eb353949e61f882a5aca27656e9866353949e61f8dee38e986e3a78ade21698764ba978989dcaf661bcd4e527987e37b8e3a2d88e9a3558e7561ae3520c0549f1b1a3ae5ac83c65e2833a0f495ba0ad92e661e8ada0f5949e61c828261a80e261b82fe2d381663c8a2760db640f3658e71902c2e2901c3560ec64030d187b20a083712accab62ac86c98ffc1660db489b36a8bc11b1c6c61e896b222698620d192e661e8b6a2b08ade61d90930a38b4a3679ca51b1d0922258d4e20890911b0c6c22ae86c5226d092353881222663fb37ba339424d8668f895ba5ac90925e292ea61da3872b78b694bac2b60ce92e661e871a2b68b4a) (ReplayFast.packedGroup 6 0x40e88fd004ced60044ec73b18011923c2ca0e2cb5a0e2648b00e862d2c1cb5a2c150a32c090a1921c3d68ee635f0fea35d3bfc3e63bf647f302a2998b3c3fa8b344230fb8421238c8b623848ef22d88ed364ca3a36447930fd8791107c3ee10744170fb8415115c3f21154a6f28c8a6d298ca322984a6b28c8a69260c8be26048e722d88e523ac8b623a491322e891113fc3f613f462f0fe862d18cc3fa18c462b0fe8629188c3fa18846270fe8625902c83e90245770fd85758b1c3f68b1626b3868e165e28dd289a646f0b888520ec64671f79309915c9062af643f0e18b26270643b09181158cccdba36aa33190ace3a21663bf0a2a3bd907ccf68f1641319c86827fe63f73fa8f4d8ebcdd6046636f3758e21419d0c6419636b3138d9638562b323ea26e24fa2b241663430b58329423ce5242363238ad89398a5e3f63835c078d582f94c4c3ba701530b2d682b60e252e72d282868d647173908e3e2f0430f1c58af20c350474479045293ca220a1a35a89e8a4d436e43e3854fdb03a87126b4430f1c5830e3d2ce3a375a4290c3d8720c34f37222a3ae0c24f2333f8fd90c3ca661b18f4a1be90da0c3994a57d80ea3caa4a2045819290e9bc90c3ca661fa8f2a29987aa0d186c61c586fa0c38b6292889ea0458f221f68f369248a5e2149c893cdc5ea50694c621480ea7224f231ea8f3617a8a5e2229016406911e4428f223c4821e059a432579993a0af8ad60c24f3750694c653294ba2b580ea2d382be6b4830a5348f1e4b9913609f8f368d650db2998f4a1b1830e576990e03a8f2a928811652f991206485ea0599bc13d2ca661b186fa1b1830e29987164c287aa3d28b6290589ea28797ca1f990d93d2c6c60c38a661c5930a1ea83462d58e2e1faa4162d88a1e2818f4a3778e2238687da31d8c863578da68468e7617a8e4246391922f04f4b06488624c485ea222900e44f8f4a770816690c8b065ee531353394ba51d94ca2c18b4e25d8f4e71a913609f90b64b98b2e28894d13d6cf5a8c888894c2d91e4c28b563968b620ce87f60f38a0652f991692199111c5ca660c386c61c58a9e6b19311704e48e22253132bb93113d1d0263d153132bd93122b7a49e8a58eaa57c994670499698a5d5f6652996e704c0ea6b4cb4a0a182fa8d4a3591c5d8721c5586f1e88e711c5c7163ca990a61b58ef03a94c561bc6c62998716927a4a2045819261b94d665595f203781666f2586f0648eaa57d994a536a43a03a85ea6f050db53685ea536888a406910a3c4a4553f6ccf62f0471761c8a660c386c63f699466438b6a2d8a4161c583461ea83ce28197b6531993e2d687e68da4fdb63b8a660c386c62da8b6290583ce28190da2d6833a3f6991a535996265587e69214fdb0ce8b5a27a87163178ad26b18dc237b9ad23f6986e2c18f4a44f900e925888a1ea94bd61bd8fa61b94b93f6c5ea52f94ce52e88fa8db82ca3d28f5244f911e40f8fda25084721ab5ad338ea4116b1ce3a90a59374478fda88e590b38e90f563bca6663b99463aa994963bc6c60c38a664c483462d8a41627a8a1e28190da2d687e69228eaa536996617a986f06aa4714c4d91a3aa991d4c2e4165eb50f734fa4653eed10e3ee4c5b3cea38e0be4a672998af22d889ea61b95de37e830e64283464c293121b198722878a0664894c2045992a64981922b580ea2d48b4e05989766af8eb2456910643d8c5a2cb8e2a38b9936375a3363a68d5a3844c5b25d88fa2d490b642c913644f904241c905625089be26a8c5a329586f2998b021b18e5a2d8a4160f397b291f94c1527ce2e0d1a34204f50a33778e21412ce2e1ffa3a9299c6c664ca41e577871e2b6987264880ea61b993638e8a665ec885a92898ee530811637282be6b49ace5279c123c68f2644f910a428904a2a4a46e61e88f62d8992a2a78d3a8a5586f1b1830e64ca41e5778ada64283462d58e2e92aa4a25ec9ac60ad880261b64ab57786c661c992203a871e530811692aa46e281903e64a9926064913e2d3897605990b26af8b2d92acb622b7992e2d282860be8f1e44d8f360db816664964a30f0a3b991ed1363cda401907e4165ec993290786c591cc0e692850cf3138e0d216c85a43364672178ea156edc7e40f4903076890141bca222934f2f05983750c3c30e0e0906e9068f2d423c84a3a74f2f1b1a47241b830e0e098723ca8a9e2b08ade91ea4669278e4692a95ba0ce8b5a89c900e404913e44d8f4a423838a3cb82b657b64679278e46919a4ab1f78e9e57d997265b82b68f0646792795ba0ce8b5a92aa46621095f665b8d9e8c764ab0ce8b5a2c182ca3728f4a3d4913e4478f1a4228fda3cb86ae57b847243c647b0c3838241ba47a3ca55bb1ef95b93cacf2a2da64a728783d9927c7161c495f191ecade41b830e91ea471926cb4a4ba647b1fd87be3aa95bb2d695f265a82822d29c4541be4720c386c691e906e56e6457652a43a910c0e608755bb39683ce2bd8b620ce8e46))) (q (q (ReplayFast.packedGroup 6 0xce99262d3816661c992227e992e90f8a0664a897623e81aa270907271d905a0dba53289b592f29983ce530992661c99225b781660ee97b20ce992e971cac697165cb8dca36639b8296963640f37286e6383494738e8b4e0ce88c6432827e9038f4e410893a2518a8a033838a0ca87de2ae8e9d903dc7631c837629287a290365c7231828e43262938a48e0d970ce9a3a78d0a1f7a59e27265bf0ce813d96edc7e27065b70ce838996cc9122af64c306aa4c196bc1aa71149af292a4ba26b65ab2d1a26e92e8a49969c1662319d15968d00a415659f41f8f5e0e3659b3cca2a271fa55b9568385965e2a20e3659330188e1963ccfe23a658b1c58e6d961cb2226a641f33fa41d960c976402657f06a838d95ec8fa89f65772c0a5733258e2195bc3b2075c1d2075804d95acd0e134656738ea5633758e99364cce239b461b1868d91323cc8e2f0655f30384ed956ca8a27059331fe834a92355df374862544ccb260e14a6757791325308a665b7993261c99222da8b6e0388ade27a8a0664b992664a8b4a955c166231a2b1954dc760db654f3918e75943c166943654b0af86f6393593329995de2b68e5a64c654723089a58aec8c62d1a2ba41b6543200930994fc09223a652b0ad81aa0bfa5278e3a4ed91cc1320635cf33258e154c1c8fa06a930693b530f91c8a514c1d0462504b5f2bb8b69299d1325308a6611695de4c3930673c89ea94a99220388ad65b78b5e281992664a81662d3a2b223088c6233992e0a0a36636c99321c382fa3c78f2671d8f120db833e949653b24f904693b65370af86f6372a4d66bea37994cc8c209f8a6194bca8a0c2652b2849cf1949c21208781a606885f23b38fad948c9aa947d0623cf641390482f9442c2b606a9109945c84e945651b042802e0a665173948e9d944d07a3d55cf344c94c2577987290f992e64996de06482860599cf161bd86e0dc650f2d39c76416836e942cb2626965070228185940dcba0be4443214844193fc1360634a932a4a28e2505cf364b992644c94c2577992203889fa2319bda73c9e0201f88e593ec07e04264f700e829993cc9468ade2b629264ef3d4907644264eb3ad8f61939cae691a8db209fa3660bf88c2938ca8a24f49d333289d226064df5e2871639c64db0af86e20c264d70af86f60c25c4723e89c144dc0862394e1f2fe8e1d44cd13227a8b6e649913227a95de0f097b25b782b62d39872934992264c8b622b58ade64b828644d9c45934caf22d864cf2a68b61932c2b60ce8385931ce662d064c30db9c2e0e164bf231906e268a4bb41890958c8cb468c8513328791318c8c8c68c8906d44cd1322db64b73138e1d92ccc0623a64af2319f0d92acaf22dc4427109a221927c97627064972c989c144cca1e44c64472d3828639388c645750fb43e8bc92e1cece2e15133577913264c870e5b7a49644c993291183c25ec95de0ad8ada0c28f1e31ca275925d6de44c99320f097b2911913757782b60338b4a0a191361c38e4d44dc33a3c68f1e8a89c7644d64932fc88e991cdcba0bf645f10d85d9911e43e64b444310d86d10b9c4420b9643f2b78b61904ce02294639f0278c0e8b9634738e8e998c7e3323a6627f25d89bd44cca6644ca27e44c8ae62d8627f2858db289f628371f89bd89fcae6385a3668dc8c8e899c09a23a513f071a40944cd6de577992e2b38b4a0a1913e44c99260f08a165ec99220ad9c4723182fe457dcba41b513344f96de577992e0a18b4a2b38a6664991320409922231906e425909e8a3887a8e7893d456c4361b0513f64b80ce6498a1e44cd6de57782862d28ace299913241b908a427a2a23d183c25ec833a0ad91370e1836e067a44544cc8c22319922327896544bcce2359511f2fc88e1299ca665b7511b01f8086298510f26889be71f9055442cb5290f510727da47143fcb4a91743530b8835143bcb5a71150e72d2a345432ca2289f50c72d6a31d33bcc1633b4ca719fa411102cbe61024bcb2f28ca53b7c3e23b750c311ca281409c3ba899438f2d6838d10ac3e210a46130fa861110cc3e210c442f0f8842d136c3e613644d70f984d5138c3e613848d722a88d5236c8aa23648df22a88dd295ca2229549c32d489c1294ca222944a4b2888a490e5cb5a0e543872d683850e4cb5a0e44e932d58e91272cb5227249bf2d489bd271cb522714ffb4098ff93f3d0263f34f434318f413b1d10e3b14eeb4438ee93aed1323ae502f44c902d3d9d1323d950bf44c90ed418d10a4184f9f4428f9d3c4d10a3c44ed74478ed5429d11e4464fc74478fc5414d136414505b44d90593f0d1363f0500b44f90a53f9d13e3f9497b402897923fd00a23f50bb402915d42dd00a4395087402908540dd00a40d508343090813bbd0c23bb50b34419159400d1064004eb744b8eb542bd12e43f4f0344b8f012e1d0ca2e14b2f42f8b2d42ad0ba2cb50a742c8b2d414d0b62cb4a9342a8a9140ed0ae2a44ed74298a9125ed05225e48ff) (ReplayFast.packedGroup 6 0x3a78d4b3528ea199ecc9a35c43ab0d583a999dc5367e8661f040a61d0d3e3f61d242db0d382da0e9481b20683a9426e2760a387b2182909999cc5321539eb999bcc6603d90e33bb90e161ad86a900666b01e8189999c976271666305988c673b662f3408e753f7e62e3f799311e5ce461e564670afa46564ace7264a8e75997c0e20be665b059a5a9995ca0a2db66530af82b65a3664f3728dc65c5664b20b81c60eb66472d58b5255663df2d4a3dd990d04637f89392a4cb5223e8a918a5caca8a58a514bacb4a0af92e998fc33a4c2663b3408e7998dcada038a4d598bc2ca98b66332608b413f7dc823f749af2d188c626b662f1fea23598ac8fa94a6627294909b4268685988d12a768851a826661f3268a1a259661b340859d8d3e34e987a61a8208546756661f141853214b9d65986c5161469d858d3e34e7f09d321489f918d3e34e74b853a7e76617141853614ba0dd980c516147a1458d3c50e1429d3d44ac50614c9d79444cba236f4fe38529da2148a099248c096246cc0a8b94307288891a422909e31ca3d621e91160c189223834a73340858d295c2b68d39309247cfe240e491b2888a72295891e0c18f1a21ea3d644a8919247c91e24ba3d64448e0d94ac0e294a4c2f2d18a5130acc2e30a8abd97ac9da17189d53b6cbee3b665e3340818d160cc02160a2e5962cdc637294f9955c2be0c0653b231906d3e2c1aa3e264670ad97e58fbc8c696a63172818b6d8c2c8161398799426d09a3f262bb0af9e2718287fe373904a8fb86a56f9e2ee3e94f8b72f9be607f9e25204ca663e2881257b83d60f194d25f0833a0ad98726508ad603882820bf8f1a8a8838606781aa6578a06576cd42297e4ce27848f70a0a5e9204cf8a2998b4a0f583c6204941a567833a23d95f657695d629795f20a3a2764278f460db816657955db61c95e22b18b5a28882ca96f8dce3d38f5231c8ed623e95ea281a4d289d95f123dc3c6567920247f882a43695d657c8d9e23d4a5f2bca60a3778d968c58e2257995e23138c9623189fa2b186c6297a4f123dcdca2b282ca2d68a225768f4e3d48c724298ed629288f623098ee5788aee284895e3138c9a38386f21b158ef23195e5576c2ca0e299321f7a5e2576514b71d8375204ca660f183d63e28b4a0a18ace61c914a63b88125f194765ed80e23678a52427887a1c382f9640cd0a359481363b8ace640a466204591b0ad94c23d48e028e38e4d640c82a5369972367a301452d8722b383c60f5914a64699020ada616365a3828ae8e023938f1a8a894c296f98e98aecace8c2591b61c8ace0f183d62d2a4d227a8a0664694765ed97ba5ef80e2955591b2bca4d24528ace0a183d62d2833a0ada616365991a3858c9635786c639e80de1e8a3560bf591b463919289a514b61c8ace0f183d68ae914a640d7aa5f197b60af86f691197b9452c2862d2833a0ad914a8c08d968e08d9e64099726468e3a1fe8e721e890ed8aec3c637e8af2934a53a980a302365978a385a45a3218d5e4ce933e96258ef2b382862bca60a3778d968c58e223138c961b198ee51d97ba5ed80de27ea2b963bcace0a18b4a0ada30263b930d985c2862d28ace294908a8a8a30296f94b90aac71e03782f90a8c2aa00782a18c2cb560a18b4a28897c664699560ce8e2e8c294c1984c0de63b660f8a8a5bd919cd9e919653b5f2929e4a890d9324cafa324895d919c33a0a18b4a29490e642287a28a8a46622464c30068109204cace0a18b4a0ad88128c08d968e0a60a646a4c2530994694e8f51204c33a2b394d69828d9643987b21e8881252f660b2bca3a18c0c2b60ce8ace0a18b4a4c38a52422909e8a88f468c0838594ee38e8e664bf4028f31889cac692f514b0a18b4a452a53a536a22661bcf1e38e8d9671d986d930c33a2bb8b626558a02059a4c265866070e29cae29466030f5918e46494d643694d997fe24e96f65fb051804d94ed4ba95294d5452d4ba1bd94d53b6cbea39e40d33b680d20044f8b29983d60f1944a5a295725bb82b62888ace61c96e2038a53a5bc8f8a5b5882a5bd8dc645296da8e08d965b9828a2d1930d452cace28882b62d68e2e530834a2008f4e3d49c823b5914a23d88fa3a496ea3428a0627589724148b465b94f8b61c96e203882b62d68dca3e2a4d63138f1a8f588fa5baa5f72818d4235c653b61c96e293489ea28196e65ba88c606a88fa94e65f31f388132048891436ce3a8cd8dd68cf8e9a22390d997bc82222462ff3faa38e0bfa2fe0c2863e1d265eb1b88301979cfd23c665e334fa259246c91a38365df0398219449c8162244f8b1bd8dca9358f1a3e2a2a2449993238396da976cd968e065d7231a1ed974caba0ec413f0ad828a1b883028898f1a2c5a2a204f65cf023a2e5950c43612f592f03384b964acbfa36f59278a894c1648c436131513306a913227157b306a82115b7c1aa0e154c30d2a5413dcd0363dc4a672998af62da8a662bd83ce0ee94c25ec96de)) (q (ReplayFast.packedGroup 6 0xe1a5122704b132c4a585893cb468ef50f31f982b64c2a24e43c472f7f5a30a825472b3728dc666947271c9a0e6867872e87a47271caa0de1c9a0b11cac7321caa1959b6c4fe2e3a2e5887c8ba28d8abd060c17e060804d83de6da83d8536141a0f983de17a147a0993f3e176887851283d4c2f3f38c2da18dda22919cd9a17e12678b89b684c685b2e38b9e32868572c5840e3028e6da14dcf67348536736684f0fe83f21b3684b2aa8a3a18b86cd852e13a8528a467ac664b1f9a649a11ca222d190518add27a49f804d03fd24e492804d03ee2b624e400303e800203f43ab21183a99e6ce3a3a7a67e2a7a29d2d9c7ea1f897152cec2e221483ad282c28a8c843a32828b662a68aa22768b3a0e8653b2d1a539992c7e21fa97e952fe71a52f4f2f2d38f2d23dc2be23d63232b1a321113c3f211366031fca79905dc49605d46a319c86a18c2c50698047cb1f2a309935cada935497b22c897923fc8ae23f440b0efa6490f7c3de102683b0b4a839a10cade298671f2bda71d436d0da396683f0f4a385a0ec3b672d49d32d0814a274510f25d910d812e04aa0e866619ea005a0ee1be884866e807604b876a04a197a211a0dcade8d9683305c91c1a0bd17e49f926e499816a26b67ff2b18ad25005c4b86a9ef618e9e8570fcb3e39d50c370fa7fe4309f8e1229c49a0ac28673959276499089a09c3fe9c3854a9ce68231df8b41a07c9fa26b681b18ea817a04a0c614da07da04c506147a12d0decf460de680f2b190fd981cb4a981680b0599ced9fccdee9fc68073918b4195fc80295f65d727ba5d5a00dd82774851275867ff70f9c6e7f484668184c9322d88ba32467fb0d190e59fdcb0228d88ba377a7f30b58abd9fbc7b20d18371981c28e0cea6059f9c7be9f967eb22d8d319f9c28e2d29c69225c7ce20588959f8c8328ed67df4e788c64ea67db4fa93ce23194059f5c71a9a94b2b3428c4e359474705881665ee47431d18b2a1d04c8f3208c8d439cace43967d3024a7cf2ff84ed9f2cd3634a8bc19f1c4361b3676b16f84c502cc0b29da67c302f81059efcbf69eec08e107530b0d293099edcbf612d808210767a712ca7a53dbc0f63bb8f6d6f9c50e6f967b3256810d9ebc5a2224444f2e9844e01367939e4981d9eac80265d67a730c80be11567a3411a4819e7c7f61fc87ea5f3679b20187fe5fb679702ba7759e4c7fa67e678f1a5842d9e2ccb213667873058c659e0c1e2062677f02ca7759dec0b210c677730884319dcc0b230684313beceea3ea46a3198866a808469f1a88a8e1a74177123849a717406f01b88d63be81759dbc05e8885be70499be501ac06a8885be732c85f66f984d99dac5f68c384319d9d0363bc67639d89ec219d9fe19d8c64a1919e698aec6e28ae675f4f693d6013675b076a4099d5cd8618a66b701e82229ad675319a863e7ee674f9d3866a18f9fed9d3e006194a18934ccae636ca365242cd3224289d55ecc9f25ec674b294a27a8ff49af2b189ad387cbea387414309c814201367477619fc2153a145255c0862fc895623a456b15a8b159d0c02200f819588acbfe3018e7970fdc3e12384761299c1970fe22a126846a70f622b88a9c219cfe73e8069de614ca1419cfe73e765852e752673f151853a7f44d4b8ce8e3a352670f9cfa70e759851e74f670f14aa70d9cfddea807851a837673b9ce85221519fad9cedd761459d4d9cdc01a00e829d9ccc01600b829d644c042009819552fd4be5b68166644672f3829dbd90ce4325b5672b382a0b99c9c7b243f6723059821d9c7c3d22da671b9c6817205895059b7cd9e9b7671b514816a5c867178059de214ca13d9c4c17205894e99c3c54e7e7670b0238415452d14a3d367075cb816254467033348cbd9bfdffe872858277066fb14d9f999bdc506144850e7f8a18a1609da59bcc136941629f36ea29e8d966ef855873284566eb83fa11e1cca07d9b9c70e2b6828291281623c79c760da66e30d190fd9b7e2760a38fcf4278fce1a366db7eda04a1449fdd9b5dd5681285427f766d38b18cd21e48b4188ac4827e04fcb1a1a22a3f25f977e5a6d284385067fb66d3144851e7ee5f9782ca07a14d9f959b3c1369a1818586ae1aa9b39ff619c9e659b3c66e19a9ed586ae1927b086827f861879b3a1aa380a1859b3ce0a37fa19176cdda63829db19b1e6c674d850675f66cb2b290919b1c51a1439fb99b0c5327e54b17300840d0dfcb4e05c83790dac36a2c5837d9afccfe36e8e6d392c92e89b4deb3a88ea637a8e499aec0929adc13206266b304e81899abc09629b66ab025809e29846ab39da31e39c43e30f883ea1aa4b1b3d5907a3d48b5a06a88fa3b58b1a27065533d381662d3a5519a9cada0c066a32b7a6978d9a6968dc669f3418e759a6e3728d982769a5c09a0a6669305989fa0844ab727889de2ad8b3a0ec668f33089819a2cae225a66870228092298631f38ea41e8c7668334d85d132ac4fe8b18ca9160c08e160667f) (ReplayFast.packedGroup 6 0xab1c7f643b65571baa555617ca166176ac30f3a3e18f4cad68f46abf793a35e7d96503940a539aaedc7e8a8833aa81651f2d3a92aa0d827e230a51e0da4c07301a53d0dec37a427676709c83610cbcbd224b80029d988d50c9c32e0c980ba01f8141108c0822fd8421aadc82e0ed889daacc82e227687b28f8a320a943232ba82960c8678f36186259d1c34a0b287fa0e5489b9af889a39b65d389d828e427a1c33d1836974fe74674f619b274a5d1864ca7e2a28941649e87a13f591b2b38b4a6469926a7d602311ba78d335ccd613f46471919ff6866865e8644647191a02218ea1c1191c636191a00daabc1661829da5a8bcdda3748bc2728aa2daaacd3a9596aa77efa00211d9f85aa8de6a196a00d9d1eaa29d1852e14c9de99d1eaa276685469d16aa3152854e14d9d8574feaa274f9d32154a74574fc53e74f6aa37f59d4e14ea01d311cc4696c6a9f37386adaa6e7ca3596a970a090edaa4dc7e8a8a559aa3e47661f689fa2796690e8c2720a641cb07283a1aa2cbea3286a872c78395aa0c2d20ee83ada9fc01e006876615884fe2eb862da9ededa7bd867a79a6a770a387c673967270d1a725a9ccd0aa3d6a6f287a4a9a9ac2862956a670a190eda98c34a1f9838da97c7de0e3684f0b58ddea13664b1b68889977e5de20087e669865df67b87f6689513371fa2a244c658717aa5dd8ece64a96143a30f083a120cc8328ec653b2b1a539251cac625156b35e296b10c1cad60c165372b6a5359d2cb4a9d266cf28ca6cd2c6c9f62c664f32b1a4f1911cace911413f2b3813d4c3cace4c362b327ba2b1a96c436a266a573258115a93cae6a936a53208a54264882e60208109a93cdb28e8699b06aa99a2715d3f1509d3da92cdda38858bb52c80e262e6a472fd88f1a90c43e1316a3f31f8e21a8ec75a1b46a3703898c1a8ce7ca35b6a2f3218e15925dc7e8a881aa0e4c3920e38a8a9256a2b1c386e657f6a272a886d58c1ca368c16a231798215a87cb962ee8dbda86c2b69f56a1717985ea1b1495f326895da84c44a17650d740b90d544cc1aa44c8a8a272667f212a67da83cd9ea566a0b3f78e9a37b94e1a81c976956c1aa956624f0ad870e8936a031f1837da7fc7d2299624b8928395a7ec36298c62f720ea2f5a7dc28629463c30ada3c1092c15609263c31c3a3c1a7cc0220118299a7bc7b6a5e498f263a845a7ae37229b8ae28b869e78e3a449a78c70e1c295c1a77cb9218b69db02582a5a75c54e7d769d310da8e58c3c2b659a442b17da30e10a69cf0258415a34e8d25884d933658d91a72c2ca1fb8391a71c3fa0fc86d5a70c53e26a424b092825606789ea270664b1fda649a6fcb6a2a7a339a6ec33a0a08a55186cdaa18669b711ca795a6cc7c2a5e69af0738d4228369ab3d1837da69c8fa27b893da68e23e920699f022829da66d07e3d78385a65e352912699328a8a2ea63c8ce2e1654725da545a62ccc61e46987338a80214a854281f62530ada2520e163f78fd874da60c16623190c9a5fcb0e0dd697b2d381720dd62a78a9838d95fc34a95f69770588375a3dc8c6a3da579a5ce686062657b27ba579947c97694789a5a5bc71a2956597965900da5acb423328981a46c8c2a464a1b2868d75966c1aa25da59a0dd69673d1907da57caca367a95da58c1669488f2da57c33a0a387be729694f23ea9399eac8069ea68f7a3da94da56c8c6a5369571b994e1a54c976a4b694f2b28b46292694b20ea45d915cdf2915693b06a8976a4e69474468329a50cbfe23849df3508a06277693f281a43d967c34a1f981aa967a5ada4ec392944a92da4dc79a336ccda260693327ca26da4bc9f227065af27e897696b692b2b7a371a49ca06659692327e821da47cf06086691b09fa841a45cade9a1a8b5a3ec716a3e691310d84b98a9e2a60854ef734e8a068c58ef62d8690b2d6a909a43cdee3a6690b25d81aa27ca3be0e18a824148f4da41c976a11443b10e84c1a1ace3aa1a9ac5a40cdba8dc68ff38ea62da3ece7639c8daa34168f741e9095a3cc97671f900a2a0a27d0c2c0ea0c268ef023a88519de1c219da00d9d8e7627fea17e1949ed9115cc4611568eb2e98bba37da21da39c6d21b08de618b68e37c2866a80a68df57280e650d655f027a55da36c8e6238a2e20218bf213268d73558e99a34c8c658a50ab3b590a9a33e22a238475702584210fac3e60fa8755a32c096a2268c71509dc1a30c27618b68bf14c9dd1a2ed93262168b72b7a4b38dca4b2a1068b38b18b41a2bccc613f68ab0fb83f6162464b846864a83f6493253a491a29ca9e2a886c9a28c1aa27063278c98211a27d67e231965da26c6c21b482de18b68970ad96dda24c63a7b3688f2fe8bfe29b688b300a2e5a21cc0a1086883100868da1fce3a39d49e335089e1a1ec1461766877313912da1cc8ba22f89d64fe686f39d8ce22c4686b9078e75a19c986402679f02f810d0c8d11a0c8664b1fb87e666365879e7a64a60163bf25d81aa)))) (q (q (q (ReplayFast.packedGroup 6 0x6f3502b059aaba3c197b13adc3c672d8aa2ab748df3ad902a2376aef01e810aabac02a062436f2d282860db4b732bc83c62dc6ae71f48e71ab8e4260da6adf0f18b69ab4cb4e059a93192fcb562d28a220d192e638ba4bdaa3caf62d88db234ca46a0a5a4923856a878a8a5b5a9ec3ce3966a530f3aad1a81caf62d869e727caa05910c5e2910659b0ce816627ca599a1beaba3cc66071bfa56b0a28a550eac1c60ea64f32fc8e110c9c2d20c94757302875592dc3fa0fc86c110ccc2232c8431894c33a06aa25183bc976aa389c1716e0ee24b9c598c2cd0247462ab213a33d86cc7120a180ea94057ab8f19ac5207d59e5a288668e1881e86c83d60a097ca5ea9476a9397c61c3a43e27a8ada61ca93e5ed97be5ee874603889762d3a2b20be88ca3c68f1e3c99c7e416a28e3c4a57a26a987a95aa721066e2c6331819a13f61b35a2881e5f2959e86c968a20797ca567a2ba44997ad207c866204959e8ed882a38e881e22397aa39c97ae8a4cdaa1ec860a1b8862685f61b38ae87ce5eb5f9f1fb87e66625c0f18ea1b16fec3fa0fd879d6e9ca3a18b43972c683956ccdd0a0799c0d40dd0363bc80f161ad86a7c858bb14a9f9161adf361469d09558c3f20fd85d1557cad6955530f23e8b522b58a220a18b4a4c382fe3658f1a3c9a3d68a38dc292da481554c2be23d82821ef8f1a3c7a3d671d8b1e2c2837143cc0e243c55473d1903954dd536985a30a82055377f0a01e1449f9d549cace0ad833a0a3aa9629586669814ca7124847a7e24677a9e8ca619d467b19e9fe1193c64e19154f353c864219b9fe553cdffa195a17d534c9fa231a4f1435cb4a8aa4c6b0eeaad1016c05a2f3892e29188da4358c6952cc76618b481b0f188192a4c8fa2b68a9240e8e0a21ea3d1519cdde1b2481f207a3b550dc7c6a5e51d7019952611191cf1f3912531fc066549844647591ce2bc946639683d250d82a20a087ce391a38239d8da653c87c65348cfa3418dda3888c8e31f94b153cc44601995261f3946639683d250d82820a8953653c86e27b65537111806697c9525524e29292051cb2a79ac5111c06654991ca524a31a208953637782d62c0a46295d86d21b2a2ce13c8446007810e0ca55375198066549a31a50d82a20a0953652cd4b262e81161c19bf954de31a3778c96a94550f1f58891524d1ca5578066549a71e50d8ada208a5ee61a889d472c066549a71e53c950e019952647591ce50d91ca52494668ae8fde55890da55751cb53c9436543946601995268ae88365584eff0d59b31019e86e558a9e651987aa472949261c8efe3bd95368f8954655489ee0199ba5a79d50e9149562a1be86e396aae1a1bd1ca3bf94910e9c3a6934625f2d6907641f8ed63d7aa85472d1caaba955d6ccc84689743270ee8af60c9aa81472d1ca543a41651994361ef8e5aabc95461f4aade53451cb1c8a41651987aa50d8866abc954647287d90e9ce3a375a8d68cd8e6d0c9c3260e943030af86f60c0586b0f19492519aaee3d482821c3a9e5472d46634091d2543834647295522818ef6934aae5474ce461f48e75472c97661c95362d48d025198b4e50d8ad60a882821ef86fe0dc9c064728f323cea8de71f900a429a38e95e8e2a0c08d0a39b8a8e3598d963138c96383955d472c7be0a08a863fe9b321f4950d3fec2821bf98693bfc866519987254d91d647291d247383822d6833a0f68af62d8954627a8a0655489761ef8066a1b94d2340a62ea3f8e7a38a8e46390956254387f63aa825e5579baa728886231d90a1019d4661ef954625d987254d88fa2d3833a47291d2abd94d21f48d0254387e63fe825e2a18a2e96d8f4e3d59c763fa907a0dda35a1d3a57a27080660568efd3fed1d64738e2a38b8e6e558a3365578fde21594f1097c7e625d8b4e0ce8b5a4028b2e4148f323d78ffa41c83768d6aa628ba874e95e8066056825e3bfc1b23bf8ece3e56af7551897661c95365198b4e0ce8b5a219850205ca9b206487da3cc8f468a89c7e890a57a53c8842558883a1fd9b0e3a08b2da1bc50205ca86e0649b016e9d87254d94362b582b62d691d6473a2ea3d58f5e41eaaf6557a4d2281954655486fe95e88faa1a95623a29ba640e6af747591ce3aaa86a5586af393495465198b4e281955225d8b520bbaaf2534a62e38a8e460a8950e0a0a4020d19b3292f6af351995460bb850205c81920a88282739686f05c8b4ea5e8f323cf900a4188e2aa1b6aeb3aa990a5586adf0bb82a2519828205caade3cca2a21408192abaaaef0f187ce2239492543a3b65309561abad5261bf9ce1ab9d562ab8ceaa5576adf1e8aadb0a08369ab5c6da3d6a48d446d11aa2d4f7f2fa8e153b7c5f23ea8f7e9df481720584fd3afcebe3b7688fa238a6e8dc8ae294f68dfa3798bb62e80ea0379535a37e8de5954993264892a2356ad32bd8b71ab3c02a006810d9cec02a00681059c3e70e9ce85521499d2d3e6cf823e6843310c80061366acb2cf83b1) (ReplayFast.packedGroup 6 0x656933a4cf8a662bca3623758d963888bee396830e8cfa56636c8da632087de31185c6a9e83c2579995243197b9311cd464c793222f045c74cfa5663428af23758e220c38c9e93489ea8d88db23658a6631185c65318c7e23e8b4a2b1828e1ef8a52729908a2c9a281311c30e29993264ca993e657a45a2b1828e1ef87da729a2aa0ce97bd171cdd64238dd64cfa5668cf8a661f6811a2159f3a17192fe06a87be1b69e35032c0ca31140fb2b188c627b88fa03e533b4cf8af20c3933a325a36d4cee4d227a933e0c3987273c933a2818a1e6528d9699654bb51d91d69f994b9adbc6ea4ba665b65994da2318ac69966b6b0ce90e5ad9c022a7ca8b5ad8c04a009829aa2d6b5f90fa92aa0d809a924533f2198e5a9c79ada204533b4cf933aad2996dad6c2d25f26b5718287b285f4d2b95d8c96a8b8cf634a8d65ad4c8222275f1f3768c7638842ff8d482fd13ec4fa1755adb28c8d3236ca46a3859ada22d8bf2026a9f23768dd20e88bc21c59f1d946c07e9466b4f200aa95ad2cae636ca269426cd9e1b99099ad1ca427d16b431bd92e9acfc6eaacf66439909075acfc2beaced2e68d48e4dacdd07e3d7aa61acce7e2299606b375908d816c29a29842eb00d804a0baa21d123e06a123a059710cca67106b2f231a2b1acac34a29548e702688e5ac9c28a9406a6b0ce8acea9a6a6734c8db288aa4dd0d8c04201283628c150931ec9091995d04a0d187b23fd8f424356597365a3497d5cba232854d30398b465345f532c5841a39e5ddb0379c05207c86620483c6207590f965888963ac3d699558632d2aa65575cb4e966491f247986257596d60a0a4d2391987228798f263d94ba038ab0a94098fd618ca661fc986255c96e69068e4661ca4a2ac296e27d59449618caf29348e4661c89ea2878192ac282a261895e67cd9952532993a0af930f038930d618d8ea506986257b58eb0af828273a81667d4491f29987da93498722818a1e06498ea1fc891e55c941a57987be0599dd963ac1925b598ea90c87be1fa9dd9247cb5637387f264382be5b696e25ba87a688e8ad623e9baa2474f732b38f718fccdce0b287ee1e98e2e182a3f1ac8c0e240a6a930ce8a55929e386929a43d9abcad22c646ab38e86a97d8ca1290f5f5f0af8ad63fe5f577d196ee038a5017d4d4c69118c7d7d1c28a0a096ed7d0c2822d39c05645e5e68f4590f0af8dce2d59e26645990e7cfcad6554c8fa5545f37281994d4c0c2caa4e52ff4c099064bf884a7cd5f3b4a792a27cde3361f6a3497c7c6b239b50370248ed1264cbf294f41f702a80622f7892a26481f640d5e432baa36574ac6727cc5d27140a39d747c0821055d1b3918e6d403df424035d13744816a05c940d744d42e0589585702dd1a058816a5da405b1409f5e89c9f367449d063009f5223c809e020805a1439e427cf9c0a07f8e6a7d18a469ab91d5746d54a05c9469016e2727cd9d127d7805a39a9d29016e2727cd9d067d480826ed809e74585027d78c0223c9cce2918b161169f1e475820a7468d563579d267478c1637f80597c7cd969ab5d077c79d061419d017c7c5321439f1d744dd1214e850e7ce5d13744850a7415f53140a88a7d75f3789c9f5e7cd9d0a1469f221489f5239a850230088f2791a88a7d8a6ae0279f5629191d6058816a5d9627314081917d7c5027d08192403476f1db8d8e18b5f437d0854214a9f357d0df421439f5d403dd0a748851274149cb5dba5ba610833aac8966a2bdaac22d89872ac9954e27a8a0669e9a9e2b481aa23ea97e6568d024749a1a1f9aa629258f56403903e3cc907a27089ca2c38d0a0dd8d66313a48207fa271a5fc1aa0ce816217982163c18f0aaa49c76a5f6b271f087aa656a30a6866b2396e98420bba95e6a98ade96ea6072198f2996eeb2296e995a905966a5db8282ac9871a058836a3cea38e98165bb905966a5db828296eab262b6871a3bf9a1a0d187e26728b3a55398723409a7a03882fa6b49c063c68f266a98b0e71fa28ea4fa43e6a789ea23e89be2caa4812cec3c22ce6b271f087aa6568efe68665bb96eab23928954d96ee41659a976e0a0871a61c9a7a03882fa3c79c76ac8a5ba22082060da65bb59a987269e80e25dbab2222085e66568efe68692e66a9a93e6a788faab681ea0a082fa8d68f1a2c3a5b9ac8d66a69e80e2078976eac89a1a3bf884665681920589dc1ac8c7aa22290168e39ac9981c2fa038987269e4f731f9834a981439341c8f4e0e440d72f988da3dc83dd034c0d60346b07ac1a5399abc09e9ab6b1f1f5a62d2cec1c62ce50ef2d282861f987aa43b6b1b03889f6084645b375a45a38ea5663698e2239d8cba3234f5b1f986ee3d69931092c8fa25d824a89b43970b28dce2018395ac5cf160856b132119311ac3c28641b6b0b91a8db234c8e6e026a58dac1d08aac0dc7e95e6aff0f58e59abecb4aa7d6af70a0aaf331683699d2c2862b3a74972dc1662b78f2e3cea38e0bf827e446a916)) (q (ReplayFast.packedGroup 6 0x5f2ab2257d51930d9a43e28794da0598b4e0c787021efa59a0da97ca3cea4168e3a65e57d4a4b23082f2a10827e90fa3860d9995a21fc35227a88fa0c78ad23aa8a660f183d657997ba94a94c90bcc87e0bc96ee23196e521fc31e0d98af60d488c665b8eaa29243530c783668f883d24638a650bcc2f263b95ed0bcc8fa2d4831e0d9887e65b93324cb8eaa3718a66204a4862db819265491d627a8166038a5366b99d0e40a9bb62a498fe5f083520bc807e733487f231887e038919220491ff8ee94c9464c31e0d9918d21fc31e0d9887e27a8b6e204918f3aa89c921fc31e171c2862d28ad2171a4823828dfe0be9cbaa7d45c7410904e31c887a904431f0c785c6655831e171887e0ee95f20f094d661c99460388ad65bc81662d389fa064918e8ac9962281a93e6f69136780518f0c7887e0f0819217194d65bc81660ee95f20f18a6661c994603888c2231996aa10a51a1bf9bc921fc31e905831e171a38665a95f22b3a4a28c58b5e535996265199560388b4623193191c4c3c2a9b45c72bca4a2905aade21f85c61c4891f36cab5e3854713299a4d228189ea61c891e1b1830e1c496e65b896ee984ab46940491f2bc987273c8c963658e2237798f263e98f690c98fe2b5a3ed21fe4d228189ea2bc98725799f3a578920247f95ea55c8166ad2a26a57b8d962318ac696a45c72bcaade299a4a261c86ea0af85c65329192463944a531a446ad291d5171caf2ab78a661ba86929288192396a416171887e36c82a2247839e7d19ce278881ea7ab487f61c9cf21b18116a8580de71744430b88dde110431f0c7887d292ca662daa71e204431f0c78af261c97b65ee92a24a7a4d289aab4a27a8a1e2818d965f094765ef8b462318ac625d88fa292a5aa422909671fa28ea4b81e6a69431f2bc831e7c798724c8931e64ea26aad28dae7288716365995233d8ac639d87a25b9833a43f50c706a83952c7c0e206a930693b8c4e3888dc22c6cb1a3b58b1e5b7431f0c785c62bc9ca61fd94ba7ce9e36464918e89aab4a36590c60195f3b5069e37287a4d152ec866a9e944aaa3830e32590a252e5ca72999ca678da71e204aa6e5065e372999ca60bb88123965ca78e183d6464918ead259731bfab254c9c6fe0a2a4490c7c31e0bb81e23969ada4c9593f61c8a0664f4a832d3833a2d5897627ca3be5b7a99a2a08f4e3a090510c7d8720c7533f0ce932ba1ba3fd4c9c3da21988110c7c31e57896e22d3a4d227a8a0664f81aaaaea59a3c1987e9c78882299431f078933e0649972059831e396994e0f6932a4c98d2a0c3431f2199ca60f4a83e92a831e7458a06231995d729d5ea281a43e204a4a965cd6ea653ca06934533f27ea5ae41f8f5e3c5994e4cf8a65653c1aa1718af21fda9ca961838e1b1833a5b597c7377a57121fc36665c97c621f996a8e1a43e27a98722878a0665194d6658995696b81aa41f8f5e65395f20f496f2299833a1fd838d653c0e240a96f15ebcad68e6487f0d999725eb94d665387f661c99465bc8b4a21f95f22bd8b6265589ea28181662319962a4ca496415594f5bc8a665eb94d60ce994e9c795f1653cace0a19872651a98265557af290836665c8a1ea9496f257c887e299881222788a21f787a2618487f2d282861fdaac621faa69558c88283b533b059836a3ce8f3e8e38f120be88869c8531b8ac81665bc53178f5908aa5652ff06a89f623e82b6949a3d10c7c8e644d831d491c2b691152430599cbd0d9c366acc508f9aa89193d6e43e2048b6d311cad60389305251d08ea72436739f85c6311836661c8ef65b896ea251944a3d6a4165a281aa5b9a5ae41f8f5ea72aa625b588425b64f5b3bd96ea61c96e25129572038990a55c944a21983da5a2a9be06a87de8954947219a4a249143676428e7e1718c46490931a4bf93160d9894639f85c631192424c592fe4c69872219830e51d97c206497ba1d188c6a369d8d0d9d8722198e3a1e8887e39da8ce06483660f68f2a2db8a9ea35436738e87a239d8af68f88b62357a12a760a12224b836671783167ab49474c68c4649093164bf886647281929149ac637b894676094be3d6a431251caf62d889ea1bb8e0a63f98f690c89454c6c8660c3a43e9148e3a0d887da39d86aa35783f20fb84bd4c5d2fe3bd98724c6931664f94c65ed81aa0ce933a1aaa79a1e887de1c0990d4ced8725eda95e65052ff2199245490c8664909247ab091cb4728f29490d2424639192219a45249152432198e3a9148d3e49083620679562491c7daa1a5243215888221d98723bd9ac69148a9e3708b6227a924265397be63e914b2d381660ce914a2c1524349097b65eb97ba23e834625d8f2ea59a92d490c33a925838e3cc8f2e64e98f62b4908f0b28b19311d6f23bd996264297c63118b6227a8a1e65594d62d3aaba06aa59a3c1888261f4c472a78ade2bda33a65a95f21f7aa6a21f9861171c5c6311a36249192428cd4d4700c803e0779561311d6f6171d33a) (ReplayFast.packedGroup 5 0x2b1a7253d6cdde2074a4b0af860a8cb481f2bca5710d9c19e902435327c90290c7d05626a424b09298725b8824a0c783523aa8a669c798720d9a38665095e292194c664e828605981920a89ccd0d9c31e0d48eaa299a71e0929872578a4865318f5a64e993e20796e20ad8a810d4c24a0d99872652424b0c783662928eaa5bd831e0d98a4a0928eaa659a93e65b83521c6910a53681caa5797c9442c286038a5026564a4b0d482ee2928a663d683d620783520ad824a28196ea533833a0a09f368ffa3525eb4353092831e0d9910a57d83523aa8f59442c31e0d98af69c78b622998eaaa494a4b0928a4a8f883522db4a4b8e1824a2458b6e287a3160649f365ba94ce657816623180e26ed9136745435328195e90bcc0e22b482b64c18e0a4bf424b23e831e2b482f20d482ee09289f6038893e40f90428a89c7e416910a2928a66207aab25a2aad25ee4a4b09289f60bc88fa0c78ad20d480e224f904e21e83663aa871a6b296f5092c36629294da5bd83520bc831e2b48a1e90f996e2d28286ac3909e21e824aa86a4a25f2424b0c78ad20bc836629296f65368a1e90f996e2d28352ac39096418a28e4229c7e0bb881247f89eea6980ce0924a4b0c78eaa0d482ee3d689ea2998b522b48a1e532944a2d38a4a475a386207833a0a09201292cb4e25d88fa0a1ab068c8a22621fcd0aa1d43530c783660d4887e57d941a3aaa486299487f0c792a20d9aac253643530d482f20c78ad20d9887e09f8a4a2bd931a5bd8b4e059aad28ac90560339c7e0caa5aead64a4b078835206489760bc88fa0c78ad20d995f655c8eaa2d38166ab48a668ac90560339c7e96ba92e20781f26cc487f0c7836621f8a4a8e1919257d959e3aa83c629951938e1831e0d9a83e0ee8a663aa97c9292c9f60d482f223e831e2b48366464931a5bd8a4a65b531b0c792a33aaa71e299529f41ba4baab4519327d83520bc88fa0c78ad257b9572292e3220598dfe96a487f0bc887e29283530d495e5292e5ae41c905a31caad294e96ed21fc9f60d9887e5bd95f60ce932a0d4487f8e1a43e27d82f20c78eaa21f8a6696ba71e41ca50e55c42f30c788c20bca38690fa84227a827e29291923aa8a660f5a71e207929e55c933e506529f0bca3860c791923aa8a669c7881e0f58a4a230a84209fa43e27a8b522b4a62a5128b4e0ce92031c3a44a2958f1a3a38e86a3c519329288c20bca84209fa43e27aa3860d996f628794da4648a660f1a71e))) (ReplayFast.packedGroup 4 0x2cdee3798dde310800a21d887221a8e8e34283f2846a07e15c8cc609285a603ca12a003940a2f08c027ef843610098e503ccbea3578bc2a17a871003cdfe39aa135002c4ce34286be175887621c8d4e7d3886a33ba12a357a1261ada0fe6e19b8e32c8e8e37b8dde1a48dc206780c61358d163478b8230789b200381e2089822e7609c5e04980561388f8e3e58f923ee8eea4209002184880e002826209a82660e18f4e3d49c763b5893227f80f22668ada0dc9785003c00e1388f8e3e48fba4008612203825a09883827ab81de006a43e0a9400f047800e07786120e08fb63ff880d135d1028bb84e2135812614094b933bccb233b91028bb84e2135812a049850278b94bb76082260644d4f21d887221a8e8e1f986b637b8de61af8c422ae83f29baa11a15ca98a33185a60ec92e235354778318732862456315887669b6544b7609d3a1419d61506c8fa2318976a6995ba270533341889a54cbc3462b588c60598286432531b9fa93194cac4024c8c5e27ef531f3258d654c6cae6a9953078918a514a8e74e7bb5147451907a95e5203536a4365bd51ff3cc8f3a71fa38e2708a8a9f551930389971442c46284a502b)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9293627408785417),(2,4457907726134837823),(4,7316170302288301060),(22,22859030573),(25,14587878474256),(26,10280714513697293),(27,923708835992394799626),(44,1839195711235432463),(50,4439156316495236758),(52,141381939357200257403511378953),(53,1515747497146862084),(62,2093335735418264137),(63,3283766948358286364),(69,13766483845257),(70,66972831),(77,33609554571),(79,4476398137523737),(80,3500503850672786564),(93,18281157157),(94,14315832778760),(96,3500891359399975558),(100,45162637),(102,8812407772764331),(114,54345361),(117,6836922119429764),(125,3840672102620681),(146,88108),(151,39643335204720440507555951598386717),(168,55652501),(170,9859944751048721),(182,25543392915),(185,16930540704391),(186,8670225161075864),(188,2182562408059122193),(190,19248976242696),(191,10033596720490504),(192,9859951067148820),(193,293118359199224309131521044),(194,5047132831447527958),(195,13217269045277),(199,7425738431041672204),(200,14658763566213),(201,13357122403993),(203,969825588630150713860),(204,11056284949046301),(211,5174429134292280346),(212,2784860963086856),(214,6838640511356036),(215,203625),(216,33605645470),(217,25146768911),(218,19524392069132),(219,9998206727893516),(222,6146150981033273356),(223,5118802502559740948),(225,19657937923086),(226,19662099985430),(227,19662099985422),(228,14642206966562318),(229,600553625773413312766478),(232,20843670148),(233,34290893986),(234,25140739729),(247,20075359784997),(248,10915271776421398),(250,11056284949038618),(258,25945779345),(259,30646816933),(261,23129574020),(262,32928518309),(263,15691170269828),(264,31316855433),(265,923491852253352173572),(266,974504582780297222),(267,20217230544935),(268,5378642594998538279),(270,15965644460167),(272,33468273311),(273,14593531357200),(275,15896651830404),(276,25411275405),(277,3898511325723962502),(291,8174189284707365),(308,1967305861525428264),(310,20492642702858),(311,199463),(315,30657317508),(316,32932193941),(318,1145012002746276724425870),(319,16105367230090),(344,6662170105681028),(346,31854514341),(349,31858448013),(352,62212749),(369,1117562060521145119240),(379,33484826825),(390,8813030684325559),(392,25012299410),(393,32529542323),(394,32528492178),(395,32529540754),(396,16655125669522),(401,16792832002164),(402,12943167086613),(403,8597929985079859),(413,16792828323896),(414,6274103945490482),(423,10911423485731878),(424,16792828277269),(426,17552105896098),(428,31871313050),(432,25549431974),(433,23129511976),(452,65355409),(453,17279518606498),(457,4258096022131628091),(458,8950049109503552),(459,4258024414541537325),(464,11052161512006698),(465,6062573710746125),(469,32927468181),(475,33738286738),(482,12806297311397),(483,13081982624938),(484,16105769883291),(485,13081982624922),(498,17205822315162),(516,7470928281763884),(517,8246431608559242),(518,13287999485070),(519,65399977),(522,66945719),(524,66974913),(525,66945695),(528,66942647),(533,130743),(534,34291150495),(542,221977),(543,29153897),(549,50689696),(550,4511919250467030178),(565,11406618723912196),(566,11406619797654020),(567,242182544929079690695019524),(568,30657319109),(569,28506688149),(570,30654171780),(571,15696547383940),(572,30646815381),(573,19253279078937),(575,14327059314675206),(576,16383207117471),(578,31058927306),(580,15833181032070),(582,32928516740),(583,127701),(584,32928516757),(593,558052327428276923146766),(597,61180553),(599,7614145052117161),(601,15970888681608),(603,8847113526539938),(606,14327334193632778),(608,31461054090),(611,3848347209169083053069),(612,31325260429),(619,2093475991198667276),(623,11759150178276422),(624,11757088458443790),(625,11759150178276366),(626,17471690283073),(628,17212002350223),(631,54367374),(632,27971652750),(642,1876493624525753369),(643,16383070511758),(646,31736304273),(658,10915272582786585),(659,850138489812765391385),(660,11970670340647444),(661,1587452352362197524),(662,27952979976),(663,31998451342),(664,29046966420),(665,25814925356),(666,16796599290004),(667,32805062804),(668,25278370980),(672,2290613471667301393),(676,150076495907169898982802989576),(684,26759229106),(685,8388202041261710),(705,19662508932634),(708,11689678545656332),(709,31854776485),(710,1018473647945519507741355025),(711,158090122471261836142235707780113),(714,61922921),(715,7786519121491432474),(718,48053905),(727,103072),(729,8949346196026908),(732,33474839199),(737,276136600307031751799606276),(753,20280848437264),(754,25028816327212),(758,16861283309733),(769,32935873165),(772,16314751326859),(778,16042699105430),(779,1071499419315083429908),(785,960674628299739376657),(790,19592573626376),(794,54607513),(795,24755145314344),(796,213845),(799,17139641657360),(803,4494115958587740834),(804,33474843331),(809,3392558803611570697),(810,7401523091682442),(815,16105773553293),(818,32139748506),(819,64326293),(821,17273598334602),(822,27702154890),(828,12674635214932008),(833,8530935482505890),(842,17137232331929),(844,65383108),(849,16382927125648),(850,17554119163042),(868,65596013),(890,8988400770710690),(901,65399016),(903,17144229513944),(905,20141394907152),(914,1568795786521443794425865),(915,9857472864203286),(918,127648),(932,13449173917031486),(941,50689695),(942,7081983121665035268),(943,1913118077396995599),(944,151333),(945,7154040715702963204),(946,51728549),(947,7298155903778819076),(948,17208100067972),(949,7588219999861902358),(950,61196988),(951,2001853407536631311),(954,203529),(955,207625),(957,130767),(958,156425),(959,49109663),(960,199439),(964,217873),(965,221969),(968,16661983364258),(970,29041441944),(971,9997661133616145),(973,416168888682548992158728),(976,219933),(977,221981),(978,130809),(982,65367721),(983,221983),(985,201509),(986,203557),(987,5280754788997532676),(988,5849895157273),(989,151305),(991,33484298981),(993,7614145051569800),(994,2887309581354810897),(998,7317582353594601511),(999,217901),(1008,213813),(1009,215861),(1010,1071570595855360865300),(1011,4403832713892646957),(1012,211767),(1014,1533796807164049945),(1015,16255839775),(1016,4402139599398264877),(1017,211771),(1018,213819),(1022,1660425362308608534),(1026,7444245549811274778),(1027,16240655538221),(1032,222017),(1033,11084387859484),(1034,7982886975005),(1035,201541),(1036,23124581002),(1037,17208106637453),(1038,7786378383466204182),(1041,215881),(1042,21594976841245),(1044,7516303143849202714),(1046,213837),(1048,217933),(1049,219981),(1051,11969020535539732),(1054,217935),(1057,208721),(1059,16865318754469),(1060,4263367760689690),(1062,8326480686621),(1064,33481125529),(1065,215929),(1066,295536007888346133676176406),(1067,199535),(1068,204673),(1069,208745),(1070,208769),(1071,201581),(1072,15965241806889),(1073,1172956300338697876497),(1074,1588262417285523468),(1075,6781620129186754616),(1077,19527755643418),(1078,17556937736866),(1080,185097),(1081,4087236378506265),(1082,5316783586016496644),(1083,2995146320525849),(1084,2182315153502777873),(1085,66974879),(1086,27777595396652),(1087,4087445900507674),(1089,2182526808017347086),(1090,8169927603408421),(1091,1016519721563463126084),(1092,17075374246100),(1094,14872047855753),(1095,31328407749),(1097,50690235),(1098,4401504215877573157),(1099,62509165),(1100,14538715573272081),(1101,28506688137),(1102,211839),(1103,25146769041),(1105,26334344288841),(1106,1389399799974607377),(1110,25549431977),(1111,9893142582298644),(1123,34123061313),(1124,2995972842205713),(1138,34275933336),(1139,99003),(1140,61961901),(1141,28491950096),(1151,1346991919570848439347214),(1152,8948669620967437),(1168,2887309573422850574),(1169,1533938094002944537),(1191,435270907171989815044113),(1192,8315765930383416),(1209,9998211568384537),(1210,4087235848452633),(1215,2784589441151505),(1216,1425851497599221265),(1217,14820604479842836),(1218,19662107328025),(1219,603065874758944771600034833),(1220,25550470809),(1221,150076599910057313477031398422),(1222,33476147362),(1223,33482725545),(1224,5774091363829777),(1225,9857682924387865),(1226,11277522194961),(1227,1533938094405071377),(1228,7659361836674353164),(1230,378500691325371102011912),(1231,1443936741721647121),(1286,813190783305485917192),(1293,19526677969434),(1298,5992632054471180),(1305,17136699139222),(1309,4257672563292665400),(1316,293118359379474331478552584),(1319,4472683796119069),(1324,16655527532178),(1327,12804945900557),(1328,19670831480345),(1332,2093335253306593809),(1340,12943195433532),(1347,50691245),(1353,3242811717335577),(1357,8316453934626861),(1361,5138261802572352534),(1364,558107830001741973961241),(1367,9856649445257748),(1368,378519354596549381595662),(1397,2784864855931409),(1398,54632078),(1399,17144350338227),(1452,1178142606883127407750278),(1463,10068163423644689),(1506,33484295896),(1514,17554933384354),(1515,9856644067895313),(1516,4902701255539038216),(1521,33476931241),(1559,103057),(1560,2994940296313369),(1561,65398935),(1562,5992634760847405),(1563,5071026048581514260),(1564,201),(1565,9997661133613073),(1566,11548799724179985),(1567,4902701257823887886),(1582,3068225480511735821),(1594,54362769),(1600,61984879),(1602,130719),(1603,600638190020214928398),(1604,51206285),(1605,10947363764186129),(1606,2292091768809470489),(1608,31186571912),(1609,4295673070035752614),(1610,17213218728124),(1611,22726395913),(1612,38401764895),(1613,14820738287300118),(1619,127695),(1713,130806),(1716,1533514919464677896),(1718,65383064),(1769,28368791186),(1785,3908838338076685),(1787,10700386105317416),(1790,17205419656858),(1793,849633063622406318088),(1794,17061789063693),(1795,4403828995791024677),(1796,10032021148561456),(1803,147229),(1807,61962395),(1808,1736990112672211292710),(1809,11757088458445326),(1810,8597240907098132),(1814,1921998196476869644842),(1818,1659615777616837140),(1821,213789),(1823,211791),(1824,219935),(1832,8777776389260450),(1835,174879),(1836,34290893499),(1837,135252831904551214440362429391368),(1838,174873),(1852,65398953),(1857,5992634760847917),(1860,10464699625485),(1862,64084155),(1863,23129574025),(1865,51726893),(1866,8596278273656853),(1871,16243072505901),(1900,8175025213694988),(1910,435012128997090793891857),(1929,4472477235034646),(1933,127633),(1936,32805062809),(1991,65392344),(1999,1090054038399410256409),(2000,1389223599745282568),(2004,25278107813),(2005,8742454443479208),(2007,1659897596734093849),(2008,109257),(2021,8315766739854381),(2023,4474127646628019743),(2056,10351223251427879),(2066,16799277074540),(2070,7614487966327940),(2074,66974395),(2107,739295614444095414798),(2109,8601227446249517),(2130,4402422312391178288),(2145,16798737560114),(2148,11547631627283976),(2150,4512306619466989210),(2154,16791486146610),(2156,1533938095213525529),(2160,29763594102796),(2164,16386405755502),(2183,33074284182),(2184,10280714513697284),(2185,997784500822728020500),(2186,60132028),(2187,31586339477),(2188,8738942885097529),(2189,10915478741216790),(2190,10915272985439766),(2191,168729),(2192,19662508932637),(2193,215893),(2194,13479879285156878),(2195,8326485392921),(2196,813081849184508977672),(2198,34288008379),(2199,3091958432413905595406),(2200,106185),(2201,30654171797),(2203,5984022775561750540),(2204,37820973),(2205,45665790493),(2206,174877),(2207,11759150178277958),(2209,33073499286),(2210,52773009),(2211,217929),(2212,1158947759810641013783065),(2213,1118157804029904973844),(2214,17075373451443),(2215,33614573781),(2216,211743),(2217,738988346639628114956),(2218,34290890399),(2219,55943328),(2220,850138279326084241416),(2221,3824198903642761244),(2222,8735306824217),(2223,56704665),(2224,1478266332063900906001),(2225,27295045803),(2226,26486067365),(2227,32932193938),(2228,203589),(2229,199467),(2230,31317905573),(2231,65372831),(2232,52529829),(2233,30646815364),(2234,19662509981206),(2236,65383072),(2237,8671254879757462),(2238,16860746438821),(2239,1019885893777715461288635400),(2240,4087232486191633),(2241,65635994),(2242,95917),(2243,8947292802399767),(2244,20280848439336),(2245,106144),(2246,65376951),(2247,8988883019990178),(2248,1876493624525753364),(2249,9892308400478216),(2250,13287462878874),(2252,8988883288425634),(2254,66972862),(2255,66974398),(2256,14868009003144),(2257,66972910),(2258,66971836),(2259,12942121703469),(2260,146201),(2261,9893138809500692),(2262,9998692604721684),(2263,25012299413),(2265,32805857988),(2266,65333865),(2268,32805857940),(2269,23125371533),(2270,5066204208534424598),(2271,88904187612444784336295495478289),(2272,64062139),(2273,109216),(2274,8777913827689634),(2275,215833),(2276,215863),(2277,5174288396266005526),(2279,51730597),(2280,33484288183),(2281,2309632869821058452612),(2282,11056284949048861),(2283,66974367),(2284,8949636802314815),(2285,130750),(2286,82065),(2288,8326473333273),(2289,8989020060222626),(2290,16372297658416),(2291,19532855917076),(2292,9856648229432337),(2293,7444104811786046486),(2294,1293724757577654612497),(2295,7444104398663094806),(2296,82073),(2297,6697271100731447),(2298,6128983214411520585),(2300,4472889954823711),(2301,5174429134292276250),(2302,66944183),(2303,9997656972077073),(2304,19528694905369),(2305,13081841052814),(2306,25146769038),(2307,13237654558650423),(2309,81561),(2310,33470626968),(2311,17556680574114),(2312,18767939905544),(2313,146193),(2314,66940575),(2315,10002613239036442),(2316,6415394811697165),(2318,7367300252774537),(2319,109264),(2320,4902736166918562316),(2321,1533938094002418198),(2322,9857679023157780),(2323,4367839247170372770),(2324,130747),(2325,8142461598002838),(2327,16380784890510),(2328,33484826777),(2329,8738252460667415),(2330,65383060),(2331,24603604110),(2332,11839114910340),(2333,171793),(2334,28668385311257),(2335,17075369240229),(2336,5912387943879447048),(2337,98961),(2338,32529540747),(2339,19662106279450),(2340,31327619716),(2341,14536653850295825),(2342,4087235841634838),(2343,11757088459230222),(2344,81553),(2345,28638788760),(2347,1921997418912634147348),(2348,14872047855748),(2349,49901219),(2350,174925),(2351,2290824376312674841),(2352,7047339142091398),(2353,16314754759322),(2354,19657938711054),(2355,106695),(2356,127696),(2357,19257708261896),(2358,19253279076872),(2359,4494185912733366434),(2360,5911824443227778568),(2361,1551523243637121153774088),(2362,5280543270716836868),(2363,7568867561991580686),(2364,8777846450663621),(2365,20440225412),(2366,7047339814490758),(2367,8810547235592836),(2368,1533938094001367048),(2369,11839786261130),(2370,5984022775290934796),(2372,171807),(2373,34290103967),(2374,13764335575177),(2375,2254342664064041237004),(2376,5137909820337460236),(2379,9857681042977288),(2380,29046901269),(2382,23376050819604),(2383,30654171789),(2384,31186571940),(2385,5987717959399545356),(2386,9859950664497689),(2387,61962427),(2388,10103210088343569),(2389,9857680237408788),(2390,3085761198471752987665),(2391,55675557),(2392,34291184366),(2393,66974446),(2394,1588262008593855513),(2395,1792762621682012202116),(2397,33484788377),(2398,22967089928777),(2399,10071468409634321),(2400,3811453721503374023194),(2401,4902736169602916878),(2402,8949356814462480),(2403,31862131332),(2404,32939020485),(2405,66943093),(2406,1660109527728273937),(2407,1425851704161353233),(2408,6003093669052716058),(2409,1810668154648655051281),(2410,1071499419523797518348),(2411,11757019470249489),(2412,2273100447006618365062),(2413,19662099986966),(2414,8947773850556481),(2415,19670830431773),(2416,1206513730503194565161998),(2417,2995972832769036),(2418,8812889621500057),(2419,30646815373),(2420,8326480935436),(2421,1921998826287383482940),(2422,50689653),(2423,4582918421183233567),(2424,16305880372356),(2425,159513),(2426,14321487285439),(2427,50690231),(2428,50689719),(2429,118991),(2430,3500820990655270020),(2431,19327233048093),(2432,6768202503454263),(2433,29032525889),(2434,65398967),(2435,28398203977245),(2437,8316453904472613),(2438,25278367884),(2439,27029230225),(2440,8596687921633829),(2441,1071571583011993445396),(2442,813100675710062962705),(2443,65632429),(2444,8812201619567754),(2445,9859949053882897),(2446,64059565),(2447,19662099986969),(2448,3092013497195602152516),(2449,17482433740304),(2450,11263474171670064),(2451,17479206497820),(2452,12528158519831),(2453,8738797547037),(2456,926951414715669128947729),(2457,11759150178277902),(2458,19364385929),(2459,496791068624948602080260),(2460,8313688345028621),(2461,1755508912484799240746),(2462,31998448297),(2463,8989225404429986),(2464,31048944782),(2465,29046938245),(2466,8177439543233672),(2467,31863707274),(2468,4902630611648519176),(2469,16796599267474),(2470,16796599281304),(2471,4512130076983253666),(2472,32805040274),(2473,9859946764315668),(2474,29046950533),(2475,2649291673991519153169),(2476,22989052548),(2477,37558921),(2478,26478714509),(2479,65653461),(2480,1644828443986346923021),(2481,6274107029609003),(2482,8326480935450),(2483,8810965062721677),(2484,4512023148805839019),(2485,4403828036941666852),(2486,6556135953077380),(2487,4263158246033437),(2488,4087445900523037),(2489,2181856378517467665),(2490,6697285596246064),(2491,4402210514662088747),(2492,8810547236905101),(2493,6266673246263851),(2494,3068225481586530858),(2495,6692460736563212),(2496,16449370936973),(2497,4474125035286059533),(2498,23129574029),(2499,4258024414549924388),(2500,6413458584386061),(2501,3753620840730621997),(2502,12801165253133),(2503,98969),(2504,4902736442195976712),(2505,7983292773917),(2506,6626360531646506),(2507,6624298947344396),(2508,28494080647),(2509,28494080651),(2510,11565311006345),(2511,8175715634696237),(2512,45172365),(2513,19661703626254),(2514,2092666194026312209),(2515,16241730312213),(2516,12254093533205),(2517,32931145362),(2518,27832184479),(2519,3824198903642761292),(2520,12943195449400),(2521,12803069782666),(2522,16455143608968),(2523,10280714513697289),(2524,20217629527567),(2525,20218434833926),(2526,20217226874383),(2527,20218434833935),(2528,18960943121),(2529,12674015933009960),(2530,20493313791498),(2531,32932195507),(2532,2346201817042747686455),(2533,20218434833929),(2534,17552105897122),(2535,7048441742037636),(2536,7587727005261271560),(2537,31320526473),(2538,3465321331036290591),(2539,25953392295),(2540,4204719950711295108),(2541,31317904009),(2542,15691170269837),(2543,16034767653517),(2544,5922471102452356),(2545,16929599869590),(2546,16662251275426),(2547,31865277060),(2548,31865277069),(2550,8951425934359621),(2551,7472512969771584),(2552,130753),(2553,5849894108701),(2554,65383107),(2555,19528694905364),(2556,8986886527348377),(2557,33471426201),(2558,4087236386372121),(2559,17070935552585),(2560,8315212929194508),(2561,28238771866),(2562,1810451981315565955089),(2563,4087238131464730),(2564,16225324520997),(2565,16240628226597),(2566,16240626915877),(2567,2093475990794936844),(2568,8810551274469035),(2569,8316453928327717),(2570,1736665005569409823244),(2571,1002989886657980646054428),(2572,6870854209380365),(2573,64072388),(2574,25953123993),(2575,55935641),(2576,55937172),(2577,7516303142908367898),(2578,7436708938853522),(2579,33468270233),(2580,4257178474545162252),(2581,33599606949),(2582,17074032578728),(2584,4400730155536113676),(2585,1951464305409727768332826),(2586,34276472994),(2589,62446185),(2590,55388804),(2591,66967740),(2592,5552520258779370004),(2593,32927468164),(2594,31854774916),(2595,16799417837709),(2596,4257671051462593044),(2597,10068163423646225),(2598,8672011197443750),(2599,4583130072620763672),(2600,6019629290723229201),(2601,29175148210),(2602,25278367372),(2603,16311525660298),(2604,8810549121996442),(2605,28640880772),(2606,2642466474879393484831),(2607,4256331289562733093),(2608,32529540757),(2609,3427669027653181997),(2610,31854774933),(2611,28506688188),(2612,3825607232395179032),(2613,17557085608657),(2615,3826100923738925065),(2616,4402209556899331129),(2617,6697837124988050),(2618,8953901983034518),(2619,32927468173),(2620,1951464593711159725300250),(2621,2183831177381321289),(2622,4151348357353265826),(2623,66943149),(2624,30792592020),(2625,7516303142908893722),(2626,1126911498020117294097),(2627,34291178679),(2628,24606230664),(2629,28640880781),(2630,55872021),(2631,14501465305652232),(2632,4902630614198654984),(2634,64072340),(2636,5984022706571452940),(2637,2309561130816163886218),(2638,1425851497592925201),(2639,109263),(2640,31865278661),(2641,7614482194442373),(2642,16380382237326),(2643,1425851703751355409),(2644,11757019469455886),(2645,3465177981402509840),(2646,11971017158466121),(2647,8326482247197),(2648,510865574243483033809937),(2650,8812545216951434),(2651,1117615574777223197204),(2652,14872033172106),(2653,5119330268141073425),(2654,9997661137811994),(2655,739295191544033458705),(2656,813190677333598021649),(2657,11701130129453),(2658,16311928313499),(2659,72387552950988692995958288946182),(2660,131468738035029541409318769670),(2661,10033600883601940),(2662,1016014860589587770385),(2663,14588969297037),(2664,5065711213933793800),(2665,5911824375046506504),(2666,7802947880472556564),(2667,54365329),(2668,9997661808900634),(2669,20218437193225),(2670,3100492875708953),(2672,1568675666406283701148172),(2673,16930540701334),(2674,19662508932622),(2675,23129574037),(2676,6697837125774482),(2677,8314513383508493),(2678,28497488530),(2679,30784710290),(2680,6766964745994297),(2681,6026877271765955601),(2682,32805046932),(2683,9997661003594266),(2684,42807445),(2685,6128983214411495961),(2686,2310065781364269589642),(2687,13219555737644),(2688,9997659120350228),(2689,106649),(2690,617734958250562448903650832),(2691,23380884757065),(2692,16386289659534),(2693,11842315641361),(2695,33350330563),(2696,4902735617156455436),(2697,8670293209736358),(2698,6767926818668601),(2699,17144362927266),(2700,8530866498274466),(2701,2346345296701549715977),(2702,4438204754808360086),(2703,17144227934409),(2704,31199154824),(2705,31317904021),(2706,33481150168),(2707,65383095),(2708,54604433),(2709,8776947171664009),(2710,8672011197443753),(2711,19679414072334),(2712,19662509981198),(2716,4309706535677499977),(2717,3391923838998821388),(2718,65352337),(2719,13012050987653),(2720,25543127694),(2721,28389473532438),(2722,8742042127143080),(2723,65383065),(2724,1587452352362983956),(2725,3241230900935193),(2726,8530867040388258),(2727,5588936221332884502),(2728,8596276662789668),(2729,8174203784155684),(2730,66974415),(2731,1644284951610108164625),(2732,50675871),(2733,50675353),(2734,7442766773364734481),(2735,6556821642830868),(2736,78481),(2738,17274131786894),(2739,13766481745545),(2740,11686650724760081),(2741,1173121464749014554),(2742,19524392071692),(2743,56722079),(2744,18768477825036),(2745,33618491053),(2746,19364384388),(2747,13764334262921),(2748,1082836231631411208),(2749,2114914514901000),(2750,11970669802961433),(2751,65372817),(2752,28395928590921),(2753,3876132708717076),(2754,33619815112),(2755,6128138514196347417),(2756,49102489),(2757,15240337119517708),(2758,4902700979855825932),(2759,65634989),(2761,2995972839846408),(2762,1587452561877381652),(2763,850138490570293909512),(2765,23029764341262),(2766,1533514919464677910),(2767,2995146326817305),(2768,4265291904989721),(2770,33476150434),(2771,2291069704031975961),(2772,50687648),(2773,6626901953113629),(2776,28640904856),(2777,28640888472),(2778,4087236379032089),(2779,4087237056412185)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34238,get4 s34238 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34238 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28791b5441c8b634c93aa2d182b625d834a2c1a99a38a8e2e342a5624ee4fbb39688b634c834a0e087220f5836238a8e3a3458dd63ee8c7e2d38b05375c9760d28b522d1a8462c18f4e53091f1345c9760d28b5248a917248ca8463d3a57d2c1c2b6a4242eb03f8e5a0ba83974e783d647042eb22d8d320d2839a009804a0108036487a75e0ad96de49b8f4e2d2a47903fc8b6441932a49d834a0ba80fe4818d32345922a0aba2ea1e98f4e71d90d647d40ff0ba932a49d839a22d8026012804200da7f634caa7a03f936246787aa2d2a59a4d542eb0e691064ca92760ba834a1c888b6009804a01080362c18d320d88e3a4e081aa324a75e4fa93be2b183952c1c34a1c88b06375900338a8361375ea7a32489760d28b523d38f56a11900241e8fba96b87aa2d393a647542eb1a48af20d28b5222d82ea34c8dd648a923264c8e2e3d3a90648753a722da84209faac271a917d4cad1060e692c24ca5383a9e91c14d7c1e22d489762d38f2e059818a3cc9ae6402532b1c48c9230791f645c921e486922a1ea83463cb88c63cf9062ab452c30ee8e5949dd1060e691fa22d8c92a9e92ba4ad918a48e8b4e05987aa0d183763cf9062ab488c6491cd324b251070e69106420522371da9b1441c2ee3078af2310871232490ba44191c74f1ab3e4d3510747182be1ba9105471d362467932e4d551070d187aa009804a0108036ace91d69d78f2e440e3528f450bb009804a010803603fa2b645f926e49982be1ba8ace8f480e22318f268a3a9a5324ca1232450830bb9007219a419400cb5222d93be34c8976a1193c53ffc8b634c94053eec8b6009804a010803634ca2b53edc0ea7214f930389419316c6eaace4c4718287e28604c1f22d8026012829aa1049330cea356912482b39189310e6d27620a93a6311922222f8a3630798724f08f924fc871a3aa93fa38e8b420cd93d20e68a1e47180e2316a3fd0e6c8be28d8e3a2d08c464888b622dba43e2a793ee8ce92460e692c13e4d8724f08c46488882a22d802601080362bc8e5a34c8f2a0f093ee4f4818a471810a05988c60389bd5311c82a4e988b631193fa3e492c249d8eaa4fca7f634c935e9f993ed3e4cc464fe8af60b4a21e3e4935e37793f220a8eaa4e94f9331183ba2bd82d21a48e5aa3a4c472bda2be22e8a362bda7f24d7927620a93a622d92c231193eea10827e1ef9c6a2d393d1311c82a4e988ba28d8af69fc935e49da7e64b049330d5a30520ac93220a8c460bb8f8f1f38e4622d80262ee804a2e58e720a6a84236f4d4f20d8d1f38e8361311c8b6009804a3478c464fb4d1f0128bba18b8d1e4e04d2386a9c4a18f86528034d1f20a8a42a8793f236780260128b9649d82a60a387b27b59ef67c0863a1f5a2e67a1482b9fa93ee20a935e34782d661992223658ace3538d224e04d4f20aa5f24d74d239c99275347c82a4d78d173778af28874cef0b89465108c4b6108482b20a89339c7922120ae7ea4fb92762d28af21a48ace23d8f1aab7a2a24b0882a24c9525310cdde3104c47a10a83e0a64c430b8a21d20adcb220a938264c935d307c8b609f8286a1093ed2e0c33a954a5b524cd3fa201935d138c4e214c851a82144e3762850675a426b74e9d621479dd108dc7b6a5d400b0028d0a3a3826a35989ea37b8dde1af8dc208d8866224889e97c950e1e8824a2878a1228183c60f48eae06484e245490ae0478932559949a50f954e54f955a991833a2b682b61c3a97a23e9afa551493320389322d3966a6109a7a0bc9a9d24cc932601983256d834603882822dfc70e70149330ce83763cca2a224c899b3478b7e34849330cea59a8c396dd203d85a6aa95d66ad44e35e1946e565870e10da2da4ca96d108dc00a3428e8e09a8d6637b8236138981e5d2843662c8a1e2848a06695952e6919a620398351184c1aa3c1987d138c6b637b8de637786be2a7886a21c887684684e239187d21848249202c4aea73461384b8a1e0648e6e7608bee36f908e1539fbd138c87221d886a8468612601a6ea10d84e1184c86a1f997322878a066869516575a5dd138d6ae2878a12610949aa16816632f9d8108dc00a3428e8e35986b637b8de637786be3108aba0fc82365029a6e21a887221da11a20284e268c83b29ba8b3e39b8bee2f084ea1f642370028d0a3a3826a35986b637b8dde1af8c422ae8612202843608d85a60ec8b3e39b8bee2848ca108dc87621c9f4e175a6ea0678236076989a28495166899106682480b1ad86be9028e460d585a61e746133a383821a4880a40190ba3ab44e369b9a3221c8876169a6e9135e9960da426b00282673428d6d098c70a1c395d1049c2b6311400b3a38dee37786be3108a9e0fc800a22481265028b6235780263408e6a0929912a22800d049cde63c8411f05c816255340f30908191003c00e37f8e0284aa00214c9dcd003c00e03c8e0a803853277540f38108532786400f85d8e0a84d400b0028e8e37b8de631083f24ee8f21) (ReplayFast.packedGroup 6 0x307810a038a7de6f54b7346d939e05988b68e1a7de745435332480d20e68026012804200d83c62dca2f227a91e645f925649b92668ad8352a0e8ac60678f9247d51e70f1a2f200980420628c9203488b63ad937e4699376969938545ac71203f4f8b067a949375cc4e9204d4f1f7a5b518cc28695540ff18caac203f46330e680fe4a193de18c89ee35346332068a1e18c8d4f61c93c9206ca1e90f463348b88b6009804a500829e0a1a4ad03fc0d24e280fe18c91e648b9286009804200d916a4f7818a4f2810a05980e26ed882a0f645c706285c518cc036010863207780d23ad938918cc39a034938a479863203f922e4a183524b682b60ce83863d5907a479916a4f7a5ae4f2463306781aa4b683530d5881903fc39a03f92da00d804207783524a191e6009804218c93dd0d4d1e603f92da0e680d24e283d24ec92864f78b4e96687c28c2933503fc0d2ac49389034c35203480fe0e68dd69c7922e353940a38b94c23d5907a30798729218f8a4f74d4f1c88d4d375c0d20d480fe4b6aab60d480fe03488365028e2e0e68b52009804a48b92860d18dd64d983c68ca829a2cf8282ac7933664493de25d8b4ea8081723cc9ade4024dd703f8352034928620da2ba50246330628631345c3d68e1440b2a88409111d4c291e8f4d0d4c0d29c780d29218352034839a2d4916a11191f647e921e48691720d18b4e20d83c625d92328e18e2e48a8a2223193a5111d16a00980420628352034839a11185c60f1923a46292b64cb8c1e4b245c7009803604288b601280428e1829e17192668ad917e23180e270545c717191d68b093c5171c8b60a19e5273388c605991bd111d26e4ae93be47083c603889f68e185c64f6435303487220e6838211183d645a8c1e0d88e2a38e8d164b08dd649f91d64f180e20d452c349b93ea64693d93e2cdd6475a5ae4f144474b08026012a3860a78b5e0e087220e688b601080368ee81de0428f8a45f917247091be11188c60a19e514b0c026010a3ba0624d17345921d471e0d6823852e7e9516b22d802622e80362bb895e28494b9034d8720344fb706a990d2e5c8b6009804a816473f1cf9009034cb9603f839a3ed80d2471928645a872238e93c20d8885a47dab6242e51c71c892c24a1916b3aa9295034c0d24d78a1ea94a43e9ff93f245a91c63aa9231471ceaa47194054fcd3ea3aa93dd4d7c7224b0e4a234751c72d3916545acb4e9ff922e50091672318a4d034d2c245980d24fc91c62d383461ea88b63cba59a3cf90623aaaad24b8a7daa108ade09f8bde8af92312f7c71a229c0e270140d3009804206283461ea88fa2d488b6229803645a93de479940a25d89ee2d381663cba59a38b8f324b6935e71f900aa3c83ba2708a2a28b9b166c48d12343810a48b81a22f780d26af51670d187aa338916627a94ca4f791e625d8b4ea5854cb4fc8ce20d187aa4bc94c734082494fcceaa4fa516733883461ea8d022d8824a2db8af60f692f245993dd4bcc97627b8b4ea5e817294851c73aa91f1459ceaa96e4fb72e580fe0e693ca3ed8eaa4f34fb74998fb646f87aa4ef8b4e96692b6905921a499a42aad891c53edca1ea94a43e48693c643ba4a24ad4b9703f839a22d80262e98b9600d93b245992f23ed91b64fc98724e5810e3288c5e039987a72a904e21e88b69f7a386a1083ba09f92161c782f952ec10625853f34ac91664bc8fb646d839a497939e0d480e661c93953edd1664bc80fe4ec80262e98b9600daac2485871e61c939632881123178fb5459d16646d93f2ab092154fcd16646da4a24fc53fb28783c28ab53f345991b603f839a4ac88b698793964ec93f24d18a1e90f925e4ea991a21593b94fcd2b20ad834a23e8ada2d488b637286f61fe99322958f5209f8ed6288a8424ea53efa108922a0d53c338ea4160d851670e692c24ee925e0d18e2e257939623e925e07891662d488b62298026010939e062897627c81662d393c2a10827e8ff8f3271fa8f240289c23448d0e28a8a2e6c493d306881a6232a98d4f0d39e2d389762d493aa9f78a224e9e5a2ab4532b22da43e9f79e01257c8b622e895d4b0c7224b0495f2bb8a1225752c338e990a0d852471b8860a8624d23348a1aa1908656aa85243092a8269c35107223a3b5138c4e27f19fa21439d4119ec646441867a53c5107191866653c500319a9f653eec8b649142eb7f8a0fe141a09d03fc0fe0e682ea3ee9002a9e91b5400d0024b092b1400e7f64d187222d488b60e0834a06aa7463d78d3249783624ea8e2a2888b4a2cb89764e74fbb9c782e918cc1aa49042eb2bc80fe0ba86323078fbaab792c93eec39a0ba80fe18c8fba44189761c88b522888b4639683c60f5923a46283460a1a3fe3cc900240252773738e91441caf2ab791f93eec2ea03f86322bcaade4ae46334ac939e1c88c1e4ea921649782862bc8c424d1804a2ee8632009829e010871246d818a059860a73742eb03f839a0baa4d227a8fba4859106)) (q (ReplayFast.packedGroup 6 0x4799fbe1439f99479c532146a07d474dd0661a48e3238a59293c51c30c5aaea93e51bf394a67d46dcb4a549432f018832d0c0cada0c040fb2d180f9010cad601051a71b6a3f1035c076035519f2b3ab0d45fcade4464fbb28f8fb9158ea7e158517308aa6b9395caceabe461b395861915cc572a624cdb0548cd9442c0265ac50bb2b5a4e5420cadaa5b50032d4a8f13ffcaea9724fbb2aba8493e4cb46889461b37986193e3cdf28bd4d1f1c0a9e1324c7f69ea4c7f70b8f2d258dd3e1678249257c07a04e823e061456f15b81911dac0929f4a68a963427b1da827a8b3482b8008dfe80347cb14d8542740477f8419fea14c9dad1dce006123c54274e447f1238772aa9846e11f9fd1123c77e1238486125a0611dfdf867e084a27e34773117846a44247631008249171de627349e7e15082490e6c40e1058b8e00684fd0e5dce273f864273743871949001041c6521a0866a83fa78e84d40ff0b8a8e5034de468d79f49019caca2888b5223e9315010c9f698a40371f38e463409c3e1f2402700980d20e698728c2824a64480369218a1e497939e4e5817227b932900dc0fe0e080d28c2824a61c8e4600980660e6804200d81de041925e49b87ce9c7a38231f8e763078d96338a82d041e30a644824a61c876204181aa0e19cbe4e793be0e5a71e0bc921d0e1c1aa25d8b4e31faaba9668f06415a9c261f410737e810646d40270348e4603f8382019839a0098042219908261c83360e185c606286ee27aa30a09287c21d88b7247091be4bc8ce239d8e6e1dc891a1c082691d8c162a0c46ef2db8b622bd83d9171c06603f80d20e19872287aac290f85c63aa89ca4f3923250182b61c6a445171ca1e2d88a9eab0806603483863919082210a33a1bb87621dfa62e09299121f0a11a76f850e82e43873aaa4524a541079c78f8d034c0fe0e0806603481064dc8eaa347938d041e48604180fe01980d20e6a71e4dd91a627d82f248240ff03480fe0e1882a25793720f18b5e009920a010a3ba171937d257c386034882a01980fe257925648288364dc871a22f8a363078e3a21693862d093422d282860cda54a61b92e9257ceaa4e3482b20a80fd1bbc71a1bb92050e1e41603f435337282be8f540ff03492a603f92b20198eaa91492e103fc0fe4b2a71e30740ff4ae923a0e680fe0d481064ad4353ac182869c791f9041caee22d802622e803604140ff22d802622e803603f92b62bb81072d7895e28489620f583d204140ff27b88fa34289762d2828e889a8768c8406703480fe01983524a983864ae923a396a71e420a3823ee83d647e8336365a74a462438701980d20d492a603f9e3648e92b232492ba4628166009804206283864ad9cf23658fba420a30a0928ac60cd87c243f438746292b622d802600d929a04380e66f588c63ee43530d492160e18f9242e93b93e4c38648580fe72c9296396a71e8e08ffe0f59232365a30247c4e870f5a2890e5cc7e0e589f64ef4c7f27c89ee46f438703f8af22d88a1e0d48c7e03f8af22d889ea3a193aa48580660e691b606a908247983369fd93460b283864e74e879fa80fd31fc0fe0e6aafe9c78c1e3a18c7e48a82b649f8a824f64e8703f8af22d889ea9c7aafe0e68e8647d917e2b381aa49b8c923e492653a1c0feabf92160e691d2470aafe9c791720a18ace0ad8b4a0ce8a222d489764868f4e96fa5b6467a60a365a9f64228e86402521b31ca5da294438725d8b520e18f4e3d5a84641e8e8299951d32d280fe9c78af22d889ea485839a06a921a25daaba059a59a3c1905608589aa338853e4748249486d21e976a301485c35203f8066034839a4dc92560cea71e4828c1e4e18b4aabf83624698e2a2c1937d0d4c0fe0d480669fd9005479c3da396508322f8a36a01435303f8066034839a0d490824d050bb81a80fd420d0829149369420d356324934e42090ba4675083a9e908248150bb1fd81aa96b907e3d7924e310c33a0e3435303f80d20e682ca1fb83529348c92287937e4dda94e469435301980fe0e683528908f4e71d833a2198c4242ea9b245ae30a09250bb2bc93823ca4c43934a30a27a824a2dcc7c2a5f43531fb80fe0e688be28d8352391aa7a2d0917e0cda48e3d5907a324926e96b92650d4c7ee22d802622f8a36012804200d8d32391a2b62d091f62b383361baa569019c35245a80fe034839a009804a2bc8c4247983ba307829e0198b724858af2310839a0098042324818a42ea3ae22d93ea9f68282a02521748ca2aa4824b730ee8b7220a92092dccc1e2bc8c422dc8af23108066009804a307829e22d8042485936232482860629356998934d485caf231080660af86ea3738c1e2d480260108036324818a04292164f6a37e4f152170af86ea3738b522888ace3938f1a8f588fa20a9375019cc1e467806645c917e47086ea0af8c9291191bd479ce5a03f4b7332490b90d4d16a03f88b6009804200d8c92062835246d939e4e5925e0598b720ee9216) (ReplayFast.packedGroup 6 0x15ca8ae0069247a1ea4c547dd1f68628656876400b44187ce5cc87d65bd888e3988e6a00284025b495ee14d85065a296ea49195f15bae2c657dd2ba57d568b0ffa0c619a863a57a84f27e555ef5bd84025b4973222395ee5ac95f3456971557bd2ba13c827aa2c87931e4866a7a3851e7ae4793a04a07d002d10657b978639a8e621f596f61f3800a13c8bda8b3803a00787925a29fbe7f5a2c61c39f92565852a0f2818674c47931f587ce223910639a95ee5e195f2398800a8b382de007803a09e8bda13c92ba5cc96f61e486d22a78b428b1920a40d818629883ca3fb97811e4c00a2f6888e5e195f256e96ed002c88e5e195f21b0800a5ba95ba1e496ef5bda006150851274e9f9a16a80f235b56eb57c97321e49fc67ef9b421cc870e18f9f925659e628b183b62d0814e9d9479310d8419002c6c25bd800a1e485427eea0fe10684ae382a1091e4e18a7fb8e0a10684ae869400b1b096f65ba9f967f89b467faa6d21e4870a7fc8bae5b4800aa9656eb106891a12b808e76c55f35cc96f65c5a78e1b9860a49196b25b88542246808e76955ef39a91061f397321f596f62238db236b978257b97169e3860a49196b215085365b888f29739cde76b828a57c56b3182a1065aca0fd491c60a867924657c56e31829fe27fa96b31b895f31fe95960ed96ad57bd10636c978239887ce1f596f622395b657b96d2106840257ca2c65a285e20f5946d5a2dfbe6d09e629d495f709e8b4157cd1061f596f61f3888e3988e6a36c978256d95ee5b484021068da636b95f257d9fbe6d09e627f587069d4852a565a2ce74c83ca007a4fd57dd2964a385e2482946e090aa3157cdf9a7e4849e178920a707823a51b55ef3698ddea9655eb7a89e8e14d9e5d579deae7bb85127a54fef36786064418a421f588661e88812578959638b83c661c956a560834a200874a3fba246a569585578c7ce1f5828a1c3934e7ab8e6a2f69eee14d9e6956ec70a10d96d156dca4255ce71e0a855477968e6a7955527058a5d1135c70e0a08ada135550f25d8f9153cd4f214d85426ee54f370d85326f754d777d853675043a34d783a298c44e71398249533c6e68f954cb3738f528e48a4931fcc7e96f49db27589da342819e8928e91362c6269e38d8a91854bb058a441512d20a7f5a0961469d99502d1e62c59215419c1663d090669428f2d1e9c7be1e9972d501df9e5f987e26004c471b68c454fceabe7ca86567dd53eb0cea6c91e4c792a2c53df4f793ea7e8852a75053eb153851e75a53df77da026146a0e54f3c26a14a854e7e653cb04d90314f1e0ce37fa0c14f0d8d65b398be4bc98c94efcaaa86653b34ec93be845863a7f753bf19b86427ee53bb75f864276853b384d9fbe195a0fd4eac2e2214a56d323cc8e38553a7a0da266a4a539f1ef93970a3938f435938b89ea5394e1cad6411a38e94b893d3ddc0ee3dda795126cbd6126a22115fcc0215f88f14e0cfe61d4537f193a8c219153773cc8a7eaa1537376e9dfe1cc9d794dadf0a7a987327b553670a0870677653630a38282590535f006a4f54d1c282038aaf12b9cae64d18db6384526f1b8926d4d5c28a5d0534f1c3828a3679ef54d1cbf22fba3654cdc66a7fa532b0d18b4e4008f3290053171c3a6a5424c34642452e30ee9851420c282420458b16292db8d382494b0c8f629e8a494aeca3e6e952b32c0a3a14a9c8520c9526f182a17d44dcaaa2ab86c9381c95244d4a3707a85f5267c3f628e8a36331a44d25ac4769dc447f12f847e1b1408728c8aa62a5a7cea50808625a45f33058bce1288e06318442f308842d15ec4a217c429f49b9b3e15e842249b9b3e28e8a322aa8a960a79b7e3028e2236f429f15e9b3a0a79b2a19c9b6915ec57a6da432f267832d15ed2a649b9b3e4ac9b2a4ae9af2023857a24686726df52bb49b9b3e28ca55e6d89ac207f92ba6dd926e6cf92a64ac9b2a0bd849e6dc832e2679b7a19c8e6a6df52bb6b0926e6cf92b26ca82f62a58aae0ca9b6212792ba4b084ae6bc92a649b9b3e8b68eca15f9b726de899e57152c34a992c218f9b654b0ca3a28f8aaa2ab862ea8e86294aed26e6cf8bf64a9808e15ea2e54adc4dea6d52a749b9b3e28c8a3ea769b6e4a99b694acca3228fa9d94a9c6626ca446b2f5846a3068c6549bd26e6da529b02a81f203d458716180f149bc65e19a866e18e9b6e6ca9b7e6d9927e6bc8a3a49ba8c149fc08aa1e526f1f48e6a092854e6de429f28c8a3e01f83160a752672a58b4148ec92a26594ae326953148bc50a77a521f487922e7568526761522f154852a820521f766a096148a145486e986a00850e8315217a61a12d482d20a14c85421439fad482d206753850675d5207144853674b51fb14c85426d547578b887568d951f719b9c0d19dc67669546a32b1a3e919ed19268546772729aa9193c67647d86a279b866e7c0464719394f2191464f193867947dc6761a8865e1999e851e0c782a0851f3a189d8d479d44a))) (q (q (ReplayFast.packedGroup 6 0x182a182868824a19b86727fa9eca88b857e86785421449dae32fa0a5323c7d61f3888e00282ea27991365b597ba323a1ce5b8a182196865682f9ede7ffa22e15f8cbea31a1c9323c88e493924a62fa1a219b86723809fea7b2971288b88f2a738b9232358bf493924a223864218e863e80a9f0a88b88f2a738b922fd8c8e8858e0a5c4513744d92565eec8024a5c3c65a352574a5a11d44dc7fe182a105279c2ea1f396fa44d86e227951371f587ce5b6888e44da11e860925639a933687293c6a3152572239252495a1ce19686567b79ffe88ba9ce23c8b922fd8c8e8718dfe5cb51371f382ea5be800a20183c65a4440f3698dae325aa990bac00a22387ce1f5840e3988e6a44d82ea5b697ba62f915a5b696b610684025bba0069b49f9a1449fbd62fd86e4cd57bb1f5840e22397ba61bd15a106586b18f9dad5f2deb618fa1055eec7d61f382ea5b6925622391361038e6a39886c292d800a56d97ba9d497c218e8e8e844a6d27e557c31f387d67f58e8e7989fda9b48c3e7e4852a74c81369bc97be0f28cca22682a15eed7ba45696b55eec706178957a0f2945156dcab25ee9fc6809854256d94d68b1813a5ef8b410bac88e1038e6a398800a1f387d6456841a57b82ea4cd97ba106933644d9fc6809854256d94d68b1813a2d08ab25efe6f20efa7655eed7ba18ea1055eec53618ea19d0bac41a20097ba0ba93215eec41a36c94660b582e20a896a65a1956a1d8828a5edc70679a53235b396aa10083b60ef959251a87064c842eb20082ea51dc70a1c396860ed956d0bac6c25bb85aa0ba94769ba87329be56ef8f296b33a3a00a14da1d557bc7d609255b7144a6754f1cc0a973536b006813624692094cde11e87285367ff4ab32ac93367b24ab318e863e79c440f002888e1f387d65bb840e5cb96f22ac936a5aa8802847a18287396e2195a0be15c9ffd4dac3b60ef959251a915a5bc972e5b385e256d839a4ec4ab322396ee10387ce5cb800a2ac88025aa915a0ed96ce1c195914a5e156190a1052acc88e1f58ab2868863a18fa02a2029f092acc88e1f5864219b86727b29fea202d15aa73440f1f5824a1f3840e202870e279e71e55e480b22386c2002880a83fa6f682785aa4da480b103888e1b0800a1f387d620293c6279a71e0f583c661c957a51496925c792fe3509725279e132877a0ca19686561449ef2802a8ca875480b2238ab21b0800a1f387d68b185a616a89e64f19726877a71e0f583c661c865a55e94525a480425c7440f22386c200287d6103929616a936a4f1a1de874865a1959ef2202a0094f1ce8e873865a1958dfe7b79ffe202a1c54dae1823a3a18d4a5c88e1b0800a4a58e028688e8e16aa1b54a5c00a22387ce1f5863a19086c215ca02a3a385aa81345734568399103c40e15c9296380a6ed4a5c506144850e4a586421cca21a4dc858280a52978618e027fd8fcf12ba2d915cc572380a0b515cc63a190863e7ed936a23ca8ca3828bf63f3440f9ba96e2833a09e4f1865a1959e962029f99002d10622387ce1f596f65cc800a15c840e4a5959657b97165bb97861c396b29ba56ef61994655acd6f622396b25b8c506144a6f614387329bf56b322386c2833a09e19686567a59f9a10da9cd57bc60a5ac86e29bda09d56dc706178a6e94a5c40e00291061f397321f596f622383ca51b95b65c586c20b586ca2a79296348832a10d9d1d56dc3ca51b83b65ab96b23f785e25e19cf25b45297103800a44187d65bd888e56d97828d9a39e4ec85e245696d1103c57244187ce1f596f610392968d7827656d9782a93978657ba71e56555ef0bb870e0a6808a47952971f3800a44192965e195df2bc8e1b8e895de38654b34ac8d894a5d1061f596f60028572103929657b97821f394b25cc55ef91a978629ba3722ba8ae2565870e94f91e54a5c40e15c91061f596f61f38b92a30862e00e801e4a5978291aa9025e18aea56581961c391e54a5d6e21f38b92a308b8e15c800a44192961f596f64a395ee5e18e169188c8e2fa95965b4828a1c195e557bcb922e2840e15c800a44192961f596f64a395ed5b8c7ce2e48626a308b8a103857200291064a587d65bd928e2a78ddea4097865e095ef3678f2283d440f00291064a587ce5cc87d64a3888e8e7878a103a8c218b801e0b7a2e61058b8e32384365e186d22a78a6a5e094b39c78fed103c7d61f3878a8e7800a441888e2e48de623c840e10d86d22a894b229a978152cc00a44187ce57b973115cc7d61f385724aea2c600295ba053a4c61f387d615c800a56e803a52c95f33638e6d57bc2d66198fee5e155bb335a8ae39b524718986222eb803a13f457300291061f3888e1f595ee15c92463358e6d491d7325bd801a04e9246105a2e62fd8e165e1a18618295f1491cd224ec96e24d797160f2831a0c5a3a21b0946e53c978656e81fe74e45731f387d68b1800a15ca8ae006a88a4918d2157bc7ce1f5a2c600291065bd83fe34893b214d91f6) (ReplayFast.packedGroup 6 0x9f95ee1cd8e6a13c82ea3238cca18e9f961338cbd332c88e20a913532fc3461d48ff63d0836a14c854e843482b51d882a14da8bd323c7d61f3888e57b87363988e6a01284f233b88021ff8c8e0ba83461e88e8e32f848e7e5920a1cc927e7ec936a9bc97be0f283be08e8cca8c1a9f25ee959933bd8ee4cd4cbf8b1888e32388023a3848e32f9b5a8118b42150814e5ef920532fccd216a84fe1b0935e0ed83ca33b978d323dfc66d09fba3a387327f6a6d27e4473701287ce3238cbe4eca8c2363873639b4cbf323804a57b91f61f3873639b8e3e390a8c252c86427fb9f961508cbe74d54b383d8cbe9b54c8f01295ee47d866e32394b214c932249f9b1952ccc8e6e693234c88e6d323c7ce38f8c8ea3085364ec53231f387d6399819a2b8a6211cdc04a57b91f61f387366d792ba1909b451cdce6657b804a22387ce1f5819a2b884e2200804a2b88e661f587ce06695ee47d87a23a387367f69d327f78e023548e164c89c0a05c83be60f47371cd850e7ed9fb23808d523859faa4c89c0a12881720ef97992b8ce661f593c91cdcce274b9d5675487329b18736380a35e09d96b252c82a2a93a6962b88d424f056b31288d5275254b30ed94b25e851f722387ce47d9ffe6d28e8e1dc848f7efa006632848d1dcce661dc51f722387ce47d93b26e2a11ea308d8e1dc947720aa12e1539d8147dc53614c8ab2323c7ce38f8e66a3091f52accab21dc8e6d2acd27e6bf47731f387d606693ca47945c3399819909ec31601f8299012c7d6092804a1dc8e6a398888e1f387d609e8ab244d427b012877239a8e621f387d65ac85c209ea67217145c35ac91e68b195f65bb92a29b485426e2427b1f587ce1dc8e6239a804a5ac88021ff87a2323827a63789e651d85c24c8956ea93828a5b258df0a0816250583b651c56b3a14959f481866aa059afe760a6d25ac52073a3920509ec7d61f3888e3988e6a2ac870a1c184021718e8e09e92060ed85c20a381624758db252545c30ed944205a969d09ec40239a8e6222387ce1f5959e48198de0ba89e64c8940e09e8d860b88dde17883b2a2685c27f658df0a38162507943aa9391d5481dd4e6bb9d32754a6d2481559f504956a05885e274c4c8f0f283be637870a1c1840256c95a255a85c6a93828e56b4ab32ac96ea138404b1dc8e6a22387ce1f58c8e0128ab28b3803a00783d6061404b1f5824a56787d61f3877239a8c8e012863a19a98f257a813a9c08186007a2ce3a39ed163cc4ce1418791567c8021f587ce1dc8e6a32387a20f283be6378706567840201258df5a18346566404b1f587ce1dc8e6a3238e8e01298de18f9f969c09ff1637de667a087329c095e933bc70a1c185e263783b650e8cee50758df504949651e82d6519559b365959a439870e5e78db25e8404b39a8e6222387ce1f583fa4ae827a361a2ce00e801e012818609082262d0a2c61758d762fba7c95eec70a1c184a212795b270c8c767284c8f2239136323824a5b5ce8e6324c8f092882ba05a7025bb477338b888e1f387d61e88d2218196d6092882a5ee877205593823238e8e6328682572a7027bc58cb7efa00a801851263253830d1866e19c9e6279f836a14493823cc47731dc866e19c85c51dcd8de1dc9fbd637c6827ab8532a1457bb5b5882a1f5824a1f38d224ae8e665ee97ca06691e55f2c66e19c9e62734819a1439e5d5eec7d60f58191572c6827ab85067a5482b1f5824a1f3882a84d97ca803482b1f587ce223882a0928d2237fa02a7a18e8e0a3828281398f67f787ce4ae87d6399819a7ed850e755a88e572849e1789c3a08e91d5572d8de52c95c937fc66a7af853214d850673f9f1615d9ea520ac82a3238e02a38482b5ee86c63a38dfe20a8e0a63ca04e8108d5263de0f69c0a6d563cc66a7c49f1a7af8d5214d9f1520ac82a84d97cb14c85361419dd687685768334dff3808dfe20a86827ba9ef27ab8d5214d9eed5eec70a0928e8e63c56d722387ce1f5929609296d65ee8c8e2008e8e5f298f3100882b20a9fbe8028d5280185421449d3a632e7027e657cb0f196855eec70e1c2a71e55b56d75b39322100880279ca02a19c8c8d2e3cb8e2e495df92284fd4a5e60a279c2ea1f3a78e57787ce0ba8622007803a1f592461e2a35e9e3800a22389e64a586e61b8972e5bc95921ff84e20f281854a5cc8e1ff88065b6969247983be0614c8f8739ede1a09ffd279c7ce0ba8622007803a1f592461e2800a22396fa5b5971206584e247988021c3968e0ed95750bac00a0ba89e632388021ff9295323cc8e39a8e6222387ce1f5913609297ba56ddb9656d89225f257bb1f5888e3238e6a44d8e621f397ba632853663bdb5256d58cb1f3888e1f58c8e39a91365ee877e18ea0255eec9224f197ba62fe19e18f9f055eec54276b863e73a5137847a1ca09285424cd93c67704c8f00289e60ba888e1f387d644d8c8e1ff9249493c34a8fd99311dfdfea1df8536141a19e15da0a5492c88e)) (q (ReplayFast.packedGroup 6 0x2eca71e17192461878e628b1804a223827e0a88a3205084ba2d0a7665ef83be09287ce1f585a69c785c6491861e39a83f60d391061b1826e0478d8e14d9db618e9dd11b1ce6a398834e0a6910622387ce1f58cee1c286c67539fee182a7111c2ce6a398834e44187ce1f597c236346c715094f274d9cc2481860a07c94f912ee2c609e82722d041433348bb20fd84ba176807e02e81422d0461f348935e56e45c7012888e1f387d6456a54210d85c61878e3e9228cd5187ce6e3318d5264945c71f387d639896e90d3e71e279804a10d87a20a6800a0ba8606187831a0d3888e1f386c617196a91b1c9e60ba888e1f38dde4a58d86a26461f0d389e60ba804a22387ce5648dde4a58d86a96434f0ba86060a6800a38b89e6012888e1e88dc60d383c655a834a200874a3fd8fea72091420e38e920678d0a917434f279804a22387ce0d385c70efa54210d8c9a12e80fe00b801e042434f1e8829a00282ea181831a279804a0f5987210d84ba9468fee45f96a50c6ce2e0d288020d394c10a6c3d61f587ce0a696da0ba94529c7957a0c6972e1c383c65a498725c792fe5c9a93e5ca82a2578431b0a687ce55e87d65b6800a6b6972a0a8828a0c645c310d992d121ccbe48296ea9d3853674e863e74d429b121828209f95ee0a6910622387ce1f5a71e0f5a92a58c94223988e6a0588c8e567877d121c3c657b829a012910622387ce1f587a2121a71e0f58ade569963250881620da8f328a8a5be57e915a9a68e6239a84f2323a851123c31644644870f195ee0a687ce1e882ee6b6848660083d60ce82b69c195120da8f323cea2a28e396de5eb9a228989a05121c3d61c383c657b91061f387a212198069b99515121d5ee0a68a3222387ce1f5861e47d877239884f23328cee3a3848d0a6c7d609287ce121829a0a386c50a6d572170829a12187ce17186c79c79629171caca1b145c3121a71e1cd429b121804a441888e1f387d61e89e720a685c617081567a08e8e68b870a9749a310a6db2279a87ce1f58e6a3999e8638097ca0a6873744187ce58c831a58b448701291061f387d60bb82820a8861e68b8ace1b19e6a1c39a32121870b170931d1b1c7ce1f587a20ed98f257aa2c61b1865252c8e6257d46c72d2853214d836a7bb8f3a19b9305187c61e0ed98f257a826e52c85367bb866e7c543b71f387d60ed461f0c6804a22387ce1f59e6a79c86e21c38e8e6629e821708d5295045c31879e610c6c88e1f387d60c69e6279c8e8e7a085c2187c5c679fa7021449e5d170c04a121ce6a73c431b1f387d60c683b739a8e6634892ba06683b614194b10edde9619b9ea50c6c04a22387ce1f598f257a826e34898663869246a748a9e187aa5909bc88e1f387d63988cca5ba863a1cd404b09b804a1f387a25ad87d61b1a71e56f831a6b698960f583c6529a6e65e4431b1f3804a09b96b61e887d61b19106626a71e56f828222382a262483b6620831a625934e1c38e6a7b7882a79a43b709b804a1f398925ad87d61b19106626a71e0a895be0a0888e1b892ea7b79e6a6cb95ca17088290c6c31a0f594a50c6c1620da8f3a8918e56365a60909bc04a1f387d69c7826e09284027ef87061c2957a58b9ada0a8927e58a426f0f5a71e09b804a1f587620ed87d6092888e1f385e251494221c1831a7ff9d3a2b896d50edc7d61f394bd0a6c3ca064426f01291061f387d65cc991e09b83ca54585e2363426f1f3910601287d664784025cc93360ed85e20a894da5458a321dc8299012c04a002834644187d61e8826e121a71e0f595d20a094b64bd8caa09886e263998866b6a31a63898c204590e6038866e6fc4cab0649ce1121e71e1214ca330a8ca1121c26e480804a1f5824a0edd10600284020c685e20f5943d0c6c2825ed429b801848e1508d0a74e824235b426f480804a441888e1f387d60a6803a28f827609c83b609b824a10096e232a9f9909bc26e09d8a3e00b84861c2846e12794da0f283160c69c1a4be936a11554db0a89ada53543b70a6826e09d804a002910622387a20ed82925369ada09898e50edc34663882a29b290d60ed98e63cc97a6519a2a2a2e54db1f586c60a68a3e480804a00291060f594764bd96b10a6c3d60a654d71c1870a5a0429b480804a00291061f5829a4bd92fa04794d94bec5e209252f752d81621b1429b09e9202535959a0a6957201291064bd87d61b192fa4808a32ad2829663982625acdd3a1dc8536774429b9c78299566d59a74e848a6f2559b121849e6ee54d71f58191480c04a00291061f387d648054b37ab866e7af465352c94d67ab865283f54d719a863a7aa54b37efa752798547700e801e061536b51995654cdc4027ef82621c196826b6967e0a8927f0a39e61480c3d6363c19232f811e4804cbf74c9d8218e866e19a9d7e76884f27364ae349f8ae1323cade9b3477f5359d891cddf961cd8e8e1dfa1051cdc73614da1ae6e8a6d11cddb829b4a111012ce2e1f387d61e8804a) (ReplayFast.packedGroup 6 0x1f387d61558bda0d384ba19c9da21449e1d155c88e0128556157d15a114455713384ba18f9db61449d7d13cc4ce0b781e201287d613c82ea05882e6248857e06484ba4ee851276d864278742e701287d615585121579eee7b39cf619093c60b9455f39a85820e544f307887d61f3804a172834e00e8487121850e14a9eb9121dcda1449cf500ec04a1f5803a2c5434f9739476a7742e77af9cfe14485827c542df012888e1f387d60d382de0b984862f684e283a867282f44870b9915a2c584520e6829a18fa0a50b9c2e6456a9ce0e69e9d0b9c4e21729e9d0b7c04a22387ce1f582de171856217284850b7c04a22387ce1f582e62f6855e22384f219c82de0649dc10b9c4ce012888e1f5915a0b98b16114986a0a645cb23c8b92a3045c7143852a7ad857e854455f143a11e19ca15513ce15677f8512160a2190d3c4f20f183d61f587ce223804a09ba39e1e894520d395120cea6ca4fb91d513cc3c620083d60d342df0b7888e456843613885ca173822608b84ba3549921138cb8ea9fa2e512ed21a485434f1f587ce012888e09ba71e525941200e870e0b7cb16114839a0a641870b781860f1834e20084b90d3c7ce0d341870b787ce06184f2200a71e0f195a1061c9e605881e201287ce1f582ee138855e248aa46025857e4d78e16061a6da662870ea00455f1f384e24d089e60a081620b787d6012878a0fb8556178988207d858666284ce1c395e61609ce1155deae7aa9cda19093c67af44e327981621e882820da8f3e3e782ee07882de1f587ce012878a0ff888e138855e7aa8732155455f1f587ce223804a1e281e227981620bb84e20a082de1618732157858273745871f387d616183966b89cd63a38e629b49cf9161c1e2064455f1cc85127b344e3248809615f935e061a6da4dca80219093ba757851276d42df27987d61f3804a1e2888e1e882de05884e238b834615782820da8f323f9874e1588487248857e495851212145637ad9cea14485827c1455f27982de1f5804a2238162078a39e9c793ee0a8960e0a3819273a455b423a365138c4e213ce71e57e44e30a0836a3cca2a298f83c65f342df1f3834e0b7a71e0f5941d0b7c9e60b787a20a0836a3cca2a253083c612ec3d651e42df0f187ce0b7834f0f594dd0b7c88e1f587ce012878a0b989e68e787a238b83461d38ff23fd8f9e3d090d60d385420ed8486a328a6e5f891d60b783ca5834487867a1ca190a2190edc04a22387d639a913624898bd0d3c04a0ff888e1f387d61e8a11e15692563388e6256d42e7143852a4958e6a85442df0d18e2e0a094c23d38fea1d3850e7ad8922495426f0b78fce1b08bda09b42df3778e163888bda2a894650a6d21a502426f37798661b4403b1f587ce012888e4568bda10d8fba0f583c600e876ea398e6e2a8819a2d88d56173403b456843600b803a0b785621b485ce1728a9e07789ce2d841f773c8e6a103414335485cd014d44a014854e62e405374c851e756404b1f5824a05081f6014829a01291e67ef8ae2572404b0a6805209b804a1f3866e19c84e2798429b01481f63998e6a1f3826e4aea1367f7932237f405307d8e6a05087ce01485060a6a0ce37f8ae244a429b014853207d8e6639a868219b8ab20ed405307d8e6a33887ce09b92ba18183fa0a6834e0d1804a116888e1f588661e8848612e8156161836a3cc8f3a3cf8fc63e7868a15785c66c99b1e79ca88e79e8c121cea7d213c9e76188862e2f88bba37982e6013805201e9bf2082892a17f8faa8b488d62d3a865171c26e01287ce13844bb07d8e6639a87ce09b92ba050804a1f591e612e97ca138c2768d7827aa44448707d8e6639a87ce09b92ba05087d609f848647997ca12edd561439fb5121c1f61f3826e4ae83fa012888e1f58c1213c862218b8bba37982e6013807aa4441f71f3826e05087d607d920a12185c612e84e219ca0f68b3861f00e84f3007819512ec4f212e45c77e6851280144e357a851279f44bb57ca8c1121c506a05853619b968a83e41f709b81421f381f6a05879219b84f283d41f709b8606050834e0a6888e1f387a27f19fbe7f59f9214a873a32f81f63988e3e83da8c24e041f77f587ce09b92ba0d387d639b84f28b39e6251d90360a0823a08982427f29c2278a81f67f3426f050829a22387ce1f595ee09b848612e84e2398a81a33b87320a79f9a18f93ca57a44e34eca0f619086565b89f9912ec88e0a6814257b826e1218e6a2b88d21121d1e6138863a19087327e49fb639a920909bd5ee0509f9639a8d224ec8ae29b1a6c275741431f387d68b1a71e17192461878e6239a814204e814e4d78652092826e47e8b4109bc486a1441431f587ce9c785c6491861e39a8e620fd834e0a6804a441888e13f8bb23348142194824a09b85369d3a8924a8426f0928cee09b9e6679a9e821828e8e585840e1c399e109bc24a0a3828209b9fe27fc8e8e59f96166b686e65a0426f182863e5bb9615050c7ce1f584fe)))) (q (q (q (ReplayFast.packedGroup 6 0x6a5a6ae69c480b4f693d60e947cb0e082ee2198eaa4729aa51e4c7ca4758792ab096623aa9aa21c4985e60e976669c833a1bf82822b58a551f2c88e60e880a17a85e6631824a61c8f5a1f2a30a69c9aa259890f2684488f078a4165988eaa6a88e5a93497660a8828261c8f5a631a43aa37882b17a9bf5202c80a204ceaa6a8480b1fda4d227a98723d68a0669c98c66a580e606aa496a4747cb905983a1fda3e25d9833a0f391d63aa9aa293487be3d68a066319a961be85ea3ed47931fa87f6684913e60e478b1e2879280685527524793152854e779478b785a03e151a2091afccda1e046bb1ae86be032477f3368b411d5e6aa1d5a886a7a477303886fe908821d1dbd3624d5957d1d8dca239e451b2118d422ad426b4f3a0c609a851a801465714a845e119872d194d1c619585161944657195a0151d4ce9635f8df51d2ca7209245ef2e49f55026ccfe34ca38a02685ee963473b11d8bc69dc4737005802a065473302b8c1a99b472f7188516713470b2a68a9e31246df7369bc20bd9d811b1e092765852285046c384e9d8e148a0891a8c50e14ea0d91a6c4ba173468b2dd8b7a3464657471850a7f34653835850684f464b22e88be275802518bc24a149d53618b8526142853e7eb45277f585267e4462f54da616152872d0dec37a09246232e88c7636f44ff22584fd07dc13a07d45cb04e84fd171dcf25a145871f3a54d15fc2b6395908a224a2a235345732d186a1158e8d2587455f1579ffa82e8506846455f157a07e14b9f99157c5161429fbd156ce3e36a8e71155df7e7e0850a7e2452b14aa056141a05d14ac52e145a05110bcbc610b44f3565a24e5e044e31f19aba6a9967e05c84d512ecd42009a7c9121cd969c9445325d834638b9009106d6666a8976a60f8e5672ba63d103cfe21039df2143a0e1103c53a1429d79002eb521a4800a97b43b710383b67ab440f19283b710386620ed440f7ac86367aa43cb16d8d6d0efcb3624287150edc63e840437b487837a0ed850e48b43b70dea0de14e9d750dec53e1508512759434f28c8b410cbc28e89da27aa80432b4518e910bacb027c79ca2a8ba4610b9c28e2d2837a89d42df0a3828258a40ff10d80fd09bcaea00e41f701e8195061c1861f29f2e14c9d21061df22a759d09050c04a22740534828051012e71e06181420a887d62198812002869227987ce012878a0fb888e07d826e99587fe182922a533a10659e924a39a840e106426f1f5888e012800a1f386921e289e6219814220482a206181f658a828e09b9ede7ad9eca1909f0a4f183b61509ce909bc00a1a489e605087ce1f5888e012878a21988120a8818607d962a0a3880656983be50881620b9858507dc6e20a09ede7b08e8e1a69ef27a285aa0ca9e95061c1420a887d6002869227987ce012878a0ff910622387a20a6818658c9a2e1b892ea9b79ede7b08d9668c869a3858fce7a24187441800a1a489e605087ce1f5829a0a8804a1e283ee1829ec21b782ea1b895d25a0923207d41431f58262012403b8e78559002c7d609287d6012a39e44187ce1e8803a002814266383460618922a91809615f82de38599e29b299de8d98aea4d796169b6870e12e41870d1818609899de9b290d66788f3a891826e36590e69c7961509bce168b68c9e66ea53a67242638e793ed061e39e0a3828267796162ba908e29b41439c7910600287d6012a39e1f381862f685ca29b829a1388606223826e1e88142020a88a5798e6e0ba8e2a68c9aba0d190d63cc8fe61d4848608e834d050d10600287d6012a39e1f381862f685ca29b829a1388606223826e1e882627a594d60ba98e668c9aba0d190d63cc8fe61d48e2a0508e6d098d10600287d6012a39e1f381862f685ca29b829a138888e09b82626488bf6973814212142eb1c3967e2b282e9050c88e10d8142648432b5799eae160850e73842eb59f909258c4187002804a441888e1f586c2061832e0e582eaa29832a39a93c6423829a121432b00287d6012a39e4418a6a0a682e61439eaa7af86427ab429b0a3828259f42632c584520a6848653582620a095cd0bac2d60ba83290e5c08212a84150cbc7d6223880a01242eb2a786c90b7c7d60ba41871f587ce223804a15c82de4f181860bac1920f2a3750b7c7d61f3888e01285721b08fce0b784aa0ba827e248857e0e584ba14a864282c854281e42eb1f5804a0b7845a8e782ea0618e6a12e85560a0863e82ba0b2757a0aa0cb9c51061c1867a5a0ce196a09d061c1867a9863e82d42df106a9ce2c5829a14a818719c86427a4403b012888e1f387d6061803a2f6986d00ec03a0b742eb0ba81627589cd618f9d5d0b7c4f20b781e21f587ce223804a15882ea058855e15c85c50e5c80a0e545c775784ba1908529158c4e2172834e12e852a19c85577a89e8e1509cd514ae09a75e854283e44f30b7804a1f387d613384f21558156058850e14a82ea2f6803a12e867285e455713c82de00e84ce078804a) (ReplayFast.packedGroup 6 0x2accd3e35b4aaf2d28e4e72e919d2a8cea63a88abaab2431f27c831d29bc07aab381890c3c3f60fb830e9d0805100bc02e0b3a5b129ac58ea3b859518bc58e18b49e371da7ed275c3464e745df1778889223c33a435937643f47c33878dae39b44e309fa341135d39e580421b2d295fa65e88c6467420f03889f6086411b04683ae64291c9046c11a0eb820e135967a6149aba1fd8f2a2b086fea6e44d704689d6083811a13598561f09a2e8c284e209247c3615833a1f99081135ceaa046420f046820e59e9aba61ca4a26a291d62b580e21359a2a22387c205885e614699da9d69aae27d88970a08771146c2be1ba87f23cd44d792891d659e98726a280e20d187aa13588867d08041135d1d659e9a8a038804227ea7229098f2d083c11a275811a92891d661c8eaa6a380e213588961f08162179820e3c29c76ab6420f083821e06789ea27d851a6ac44d761c811a3aa9a8e92891d668b83461ea80420a08b4e2f741273c68fd2292411b0eb964269981264728856667885e43d811a2cf8a9e2ae987292883b22d89a3e475819e01089ea038a636059a325049c3ae699964269a8dc6278981604999f28c28a661f184d605c8041049c3ae605987268f8e2e53088023d38f5e71d914e3a48d0a01089e60928d0235b8d6627a8a062878c4e696812647549e30eb987268f964292891d62788a6a9d6a40a3bf9a5a0678a66058876e1f1aae2ac64a6b0eb987268f964292891d60389a6667c83460108b4e1db87b22df49e30eb9a6661c9a3e590a4a247580e266786f698d8f1e3c9905a3c489e267c88460d58efe3918a6605880420648b4e27ea692067a4062a88aae2d88b422818972336a98626a49e38ae9a69277c3461ea8375276c7c209249d73aa967d0eac3c20ea490b9ac858d0ebe71e0eb480b96ba51295f43af0ef83ae20291ce5ca480b0eb96a692191d601098725d589fa56380e29f8880a5e0977e5308f528e3800a935970d202d1d656397560388af22759772281a5f6a958a590ebd1ce0eb431f0598b4e25daaba0c746af3c182110ebc3ae0efc3c6aac43af0108a6e61ca48647581660eb922648a962a56b965627e8b0659b8a060efa3150ebe48647598720eb86ae5ff9a1e6808a062b580e29349a2a242800a66146af0eb804292191d605998721ab92c64b2984660a8a068c589fa0efc04a202a62e34083be3b68d75202c24a0648a691abc3ae92191d661ca7e21aba4d227a8a062789a7d1abe4860eba7e20ad91d661c80422d386ae69f9a8e6a28a065308dc62d88f4e2a69c7627682362cd8ab11abe4860eba7e24758042059987229b8b4e27e80e21ab94c23d38f5671d8f123cb823608487a2092819e98b8b3697b89de6ab880a67346af2199ab23ab8a0645490ae1ab4ae33d58f1208446af3508a5a266aaee78443af921987229b80420eb97fe2c19a010ebc04292191d6059987229b8ae260a80e29f898560eb9852396804a2c743af3718e2e03889f225d8b4e219800a0eb97e20af86f69358f1a3c78f263f49c7e29c9c768a38f121ab9c4608d987a3b7a7212c7c2a21ec82826ffaaee7394b0747581aa575a5ae1e8907e2248f5ea974ae32d38b065758e2a1ed8ab3ac7824929cc9f24004a6f0ce83465ff4a6b1ed9de1295cb3639c49e70d1a9ed276c34a38b880227649e32bc8ad603882b627597726879ab20ce8e2e20094c23d3a2fe3d449d70ad8ad62d688fa2c749cf06a88fa27da5c1242c6f6202a25268b8ef668747430daa42608743af1ff88025f841d70b681d60eb469f1b9860a8eaa2361d0869e2c88e362a28ebe27042370d1823523cc82e22448d7412967d22fc1da00948973bf996d223cefe65a481305883691f2c1621f183751e4ce52223404320496621e4983a1f29a4e61ca48669c91d62259aa29348a065d99a960a08041225c79260e87ca693a486475987269c881259888966a582f327d82f1225c812598879260e87ca693a486475987269c97660ad8a062d88a9a22588bb3d4a38e1c3a3d1225e4ca06789e1202e5fe93547932029aa62259aa22bcaade69387926708dce20496625d9a4d22d598722819a727cf9a95225c80a6a988963aa9a4d225c81292883c622599c23ad9a12598880a6a9a2ba5d9489747596628ca8b3e0a89766ac7828265481920589ccd204e4169c7983a1f29a4d202c80a60e87ca9f89a4d202ce3a20d885a693976667087ca60ea41659882822049a12391888e6a9880a3aa91d66a8a4d28c2987227a995269c85e60588771223c356213a5164efa259204c7ca60ea41659882820af87e22049aa62239aa288da5e64c5488f1f2a3ae60e48131f2983a8aea416598480b1f2983a1c488111f2c80a1f29aa22bc8382981480b1f29aa24f693d6a9e9766475880a6a98792670a2423d58f12934987227a8a0669c9a9606aa58634a98c5202c7ca2029aa11f2ceaa6a987ca21599c11f2c88e47587caab09661223c7ee0b2976696d880a6a88dca3bd9872)) (q (ReplayFast.packedGroup 6 0x53d8b7267443e30a380b629088660a8a30a0928a7a0f883da0649c0a73343e329ea30a0928a420a8828e02d88460649c0a0f84a7b8c2824a61c87be0a380b60ea88620ce8b1e2cd9659218d82e218983d280c0b62c18866280ab12616833a19daac255981661efa5c65759a928989ab5280c0b62c188665a082862c7985a0ea956619d81662808efe2764a0333b88d1275cac627b941926ec5e645a48d361c9a9120acb5296045df1be85dd1d1c7f21fd97e5185c7ea1fd98010abc33a0d1980102dc0b61858b0220aaa7a1d1833a1fd828e1efa7e622390d63658f324ac978a8a89c7e96d82ae61ca4d2281802600c8dd223489ba4e794e6a7999ad26ed97e53aa57e66f48d361c8e468c28e6e0928f229c4934a33b93511d1ea7a2d58b4a288828e1ef98729348a061d192b236586ca234834638b87ea8d6a7263cc8a7629e8ac671f913a40298225219826a5489ba3a446cb93490a2357a84e28180260ba8e4239d8f5aa9ea30a1b287660928192238e856014474761c87be0a387468c288d20d1a6565f6939e5f548d351f97f613597f11d1c7be0a3824a21c8cca1d197da33b97d521cd48a521886305c8ced1b2c2d6377883a1b2482b18580b62c1882a1ef8862a9e98723d692b24288d9631388720d18bde610939e60c486320a987236288629f9833a31d486321988626018c465fa48736269a0a68694d2545483f6639a1a452951520ace462d2aa7a61ca4d28c2819209289da047882a0ce83763cca2a2890883e37782d64288f5a357a2da39d80521d7c75e1d986c920fca022f6482b60c8d1a6104743357896118ccdda3748d05185d00602de41602d44d70598ced114c8724f7421b17a8d2102dcb062d28a222bc871261ca4d228180b608684d637782e21ef8032365861618c816620a8b560a3836a33b8f325878452594463350889d650a4617588902a59344d79348a0661c861618c81661ef882a135828e9958cee58744d757e8346135463350f941e9959421185d66a588a656581421b9348a0627a98721c4a30a276824a744821a9028f5a067861618c85e60858f0a71d828e2044617744964e50b95c60a385e60398741086c24a74489da185863220a8d1a086960120acb4a290965ea2796760a38ac64a746332d2942a50c8ac6231828e89ba4ba41b461759a960650b821b0a38cc902de4d22818af261c87122c18a420a1861602d8dde0b88f5a0a8811600c8d96395909e3d192e6086863205988e118cd50286c94a5086c28618c821900cc0265e28e123218d5e39b8b321c58032442463367f988e0388829086d5325418fda52b40b72c186320a1a4d2281987220f88d205980b6086909e3d188e1086c286086a53a92f897666b40b71ef80b5234c8d2acf8b7e54048d32b38b4a5399166537483f0a1a4d228189ea2bc98722d2883e234997e66a83461ea89d303886fe70148d30afab3e67f930e683483f53aab3e541463361c86323d688d232a86fe4648c9e68246330a1987220f8be205986323ce88e31ef836918cc28618c483f686ab3e67246170a1a4d228189ea61c87122908e468c28356276819209282a218588e220fa40a3d68116a158c2605c9ae273a89d23a39cf9309cc26a8581621d080e203798b5309d53252b840203a9bf1238c24a06489da39182862d288e202d8c260da9ae23ce8f3e2d0a24641889722abce5636489a9238cace0a188e23238162179874203899a9238cb5653a953255086d73739551185ca420a887128c2824a06489da0d58e460a1a4d2281802661c8af22ab811e37782e220f8f5a6b888e2a718116a1580ca02886d618593a9348c9fa039a721234c8d26864d1b0a38cef4e2836932ad53e86c94b5309c17290c46338e3a24618ca53a66e4be353e8b7e54f4aaf0a18b4a2ab811e0da8f3a8e3a24618c8caa4674aaf641994a2df995923fc7aa704a7ed234d8ce3f69a790f8dcda21d9ce902dcace0a18b562d28a22adb82be18c86ea37387f22df8aae3c68f1e21e903a22a8be22348fd244e9c761a9aa9e0f883728f38d7a02d8c260d0833e3a480122e18d0e23f4c8f391ab6e3238d96ab94ccb1ef824a20485e671d901232fc7f29924cab67288c666e4a0327a97ea0cea97e6758a0231d4c9f6b480dea8d4c8f0a186328d4881131dd9ca4e799b9316c24a304d2223d34bdf1f9888d2f6d4fa9f994992eee7a23c3481327688120924bb353ea2425264b1f0ce8ace1ef8b1d18ccace18c4b7f0af86ea9114b073d2a4521e98b062bd8e3aab08ef62d8a41627a8b7e0cea7e64358f322ec8dee8fea8d61f78e6e365888d2ecdf9e53da4966744b7f2df94952e4c8fa27b9c7e9274a1b3268a192e3da225759a152dfcb4a600983e3bd98720d181663cb984a60b8f3e25d88c64cc4b7b2b1a9812ddc8fa27ba3212cdd39e5994b1f4c9a3524354b072158f4a2c7990a9148f4a91994062cd98622c14b373d287a21ea998a1baa5964ba4b1f584a7e664295b12c1d7e63169801) (ReplayFast.packedGroup 6 0x2ce82e21e9815e5999a166aa954a6a69a760d187ea03886fe0a09c060be8b0e3c68f1e8e39c7e71d9016711836a07a8889057c6fa1e98ade2d889ea61c821a0048b4e23483b25a0815e6a443b30598b4ead987a627a86fa009821a0ec962e59696720d18e2e1fa89de9478f3236e8daa3f99c7e9f2874e13684ce06785d50ecc1661be821a21883360d183b21f89a21218c1662d387a62b7821a0048f2e3ce8f3e3f19062218a51e89b8d962308a6209f935ea5c86fe4d99c061a380e20359a0617987ea762486308688622749a81234cb4e0869512559955650e953a0d18e2e9008ad63cc8ffa22dca8620a48a70a088a51f8da0606784da91dab191bec1da3508a062ad46cb20688561f8883a1b286fa1e98ade2d88a06086880e1fda30a064824a70285e676246fb0ce883a2b78b622818026215821a55291de55995562d387f61e9a30a391861a064824a9af9c0aa5ea7ca6c38f3277e8e8220a46cb1f88ade2d88a06009987220689ea086983e4b494961ef86ca61281669478daa36ea30a26ea7ca064824a00ea0ee067a94a5e886fa1009d391f8cade2d88a0661c8856219881a8e183da08682ae1e987ee22588d220388d669d9a9a22d87e1235ce2e1f9821a5758f2e6a08f323cfa2a23f9913a3c4aa628ba874e0678a8e1338e9234288de34888d5237c5ea235c5d210d98d5234cade2d88a0661c8856086954a55995562d38e2e1e78f320dc88b709f88b3446a341225d83e4b392d6525985a60b984a2d38f2e2d58e2e25d8f323cf8a724029c7e4188d123438a2a28b84da4f4aad1223d0124079c76419a5320da47ef1fb9511218c28259c47a708689da8c287a51fbcb8e60047e395f81aa27d88fa3d38f5671d907a8d68b0e27047c309fa4b11e7e2a220a8a868ba475b9a1a6aa16444531148269136c97613646eb1f482491b2d84a23e982d19ecdc264d429b217a799086c0120a6891e08643e31fbaad5086d006a9e8af247583e25f1a84e9fd90a261c9f1e321867a08687a227686b31c5a62d086c33a0108f2e5758f3e3c4a4d228198d20869a7d19ed0060f898722bc97c6010aa7a47581662d3979e60a85ea3488f0a71d89de1b297fd0f8c67a40183e21efaa7a475833a0108c7e575994e67343e319e90064b292c65f883e234a979d0f8c7f2401aa7a475804217a987260a83e2348467b401aa7a47580421ef867a3d2985519ed14a57599de3bd99cd185cd3222dab49173cb4e010456f1d6a35d13ec4ba13e44db27b9c45110c7deaa5429b00487120a6a4166b643eb545943e53e954e0afa23a2d389e23f5409b91aa41630780990a6d1d693489ea9058af28eb829a61c8a060108b4e05984da37782e211088521ef8032a378116a718dae36984ba0fa86161fa9bd27229ad615b80ca173461758a9a0262482de17a8771136d1d601081662d3a4d2281987218587be13687ea38b89de3cc8fe619e88d6583467b0d1a3aa66c828227444db2d5962a6619a021369a1d185d9de59f9a2e6a386ea0af9102277429b8eb91d693489ea9058af20d58e462118efe6fe824a17981621858dde0b8a75a11087c261c8032064829aa3781163699d8a12e8e8e6f846174758efe092816217988468eba4d227aa41661c81920a69d8a1fc960e22599b10a6d67e6a3829a1dc45df0599bcd0fad67e68b83ea63844db3739f3d0f8cf121ef83e10cfc3ba8e1415f0a080e24ce8ad603893e64f89a9e1bf88fa0be9c063c68f1e3c98b260d0833e71f9c768a39c460da893e25081a60578bd223743eb0d19365026e9f202643e3406a649097e7561e7409b91a8db228c83563918e6e1ac809904bc7e24b040b7391ab09004c0b60f8812e0ab8012ab08b4a28888660fa98721bb8a0609784da1ea8e2e1778f2e3cc882a4e79a81177c3ea13687aa097886604b8012ab086ee28189ea02d83e218582ae60f9a9a9258f3243544db097886604b8012ab086ee28189ea61c83e202d98026819a166888b8e06a88fa558425f219812e004aac21bb8a0661c83ea02d83e20ab953a47691e25449556552949638b825d0fac0b60f8812e0048af6ab08b062199a32616956619d87aa5759ab62818b6104be416004c86217783e202d9872004943a58b965a59981660d1a5c5004c7be0a383e202d8b4a2b386fe19e834638b87ea4b98ffa92f8a4e9c99ad223f8f322a382ba0ac88b23688d9a0188fe644e83ea1d38e9232d812e2e18ece0048d123e5897a136939e179953919ed51219e9a05218c5de0f880b62c1886668c968255986764cb88d1177c7be02da4a20f885de18588620a382ae2d290d63cc8f3a8a8a2462c7838a29f987241b965a2319665218c3e292880b62d295b260098722b38a4e60b88c660f425f1ea8b4a288882a0978f3227945df02d8b0668c968243b98590f8c0b6280828e1ef83e22bdab12ab08e468c298722d8824a27a8a0670288620da833a1fda7e63cc9c76223a2a24048d960e385de39b819e3388d564f0a94a))) (q (ReplayFast.packedGroup 4 0x22591a620347472b79872219a4a638e8ffe365815e0879ac6370a29e086a93e90f8a1e1e987ee50182ae8e1867a1b2802618286da1d192d260f86aa907a3c62d387da13a8fca1d6827ea2d47470b2a39689046cb66299c666d86ca0d18b4e0ee961288c88a519ee43e287821e8e1821a55295122d39872086953a05794f619e83ba7d7943919ec21a05794f652582ca89091a63d4956619e9ac51becde26b144532178d49087e43e27aa3862b7815e086a45208784520eea93e1e9a30a203824a1d185e61b286fa1b683b11bec21a60f8b726a646cb67197e657599d1114ce4608781e28e18ade28c815e08688660f6a2320d58b42a4fa30a336824a9b3803a47943b30598b4e2238889087c21a8e1815e08783ceac494f6525a30a0cea2423169549087c21a90fa452391a3862b7815e219a23228794f655983da8c287f2211824a9b39c0a77041d303889f6087415f004821a05788566ae811a21981d20e0833a1fdaac247580421bb816627a8a066ab95d606a88828a941d3004821a057811a4ff94024a99851057c6ca2ce88522b78a321be815e0d5a40a074a9728c28e46092803a2d08cda2608cf6114415f2b78b6227a987208686ca0cf88521be8856) (ReplayFast.packedGroup 2 0x4bc67aa4f80261e99872087a386057821a21986ca1d183baad9829a1b5834608687e23cb8f323ce8fd23f9a38e412812e5a047e36aaa2ba59946d7086962e68c9a066888ad62d586d51d1c866086815e8e1821e61ca93e1e9867a1b2a43e28782ae1fb8746))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(2,98999),(3,8600951756747309),(4,16128442909),(9,105667),(11,2273100447006618366611),(12,4494257380993113238),(13,50689709),(14,29046954149),(16,55617612),(18,50690721),(20,16240656586797),(25,1118157802722487996950),(33,16317709918405),(38,33476146847),(45,33476153531),(52,6556821641256980),(53,2960444330364965),(60,28096676493),(62,4088545417140809),(63,6697837125779090),(65,12806262901269),(70,17070924277789),(71,8946743038458381),(73,9894925792210457),(75,28619866653),(80,50691261),(87,24593334813),(97,16239850231853),(116,4902700982944932364),(117,3501489495608208516),(125,23130348169),(131,4902700982944932366),(134,33451704861),(141,9998691795745297),(151,2310263234754228335762),(152,55924901),(153,61972591),(154,8315216172445741),(155,28633549465),(158,21648188553),(167,55399466),(171,8738527338576411),(183,7471889121819157),(185,4263158238950412),(186,17142607594649),(188,4262747667444241),(192,19257708261908),(195,8316729082070557),(198,4472546355854873),(199,3805351367162385),(202,1173570164624385675838),(203,4263160524847642),(207,55918233),(211,33610372250),(212,3811435706829984263705),(222,16243074618508),(225,23932717589),(229,23129311881),(230,12804953034917),(232,4511847229218171524),(234,49102481),(235,55673428),(236,267910429385489369280953727505),(237,25279670320),(239,98975),(242,31729997455),(248,2291114748952090),(250,314887351258634178488601683984),(258,29175922321),(259,8597928905074733),(262,2291220887216281655358),(264,61164169),(267,2001853751805103632),(272,6726545322031641),(273,4474745374128665),(276,17554119148703),(282,24753123380773),(287,15966047651884),(289,16848105272861),(291,7614488505561737),(294,10281058110280196),(302,32543459490),(309,1533938094539286545),(310,22962928652814),(312,14868008996885),(313,49108524),(316,2346560906544595353116),(318,2236207379970001814670),(319,8246429058154634),(326,1172955806864139891208),(329,16243074091053),(330,6626366555704357),(341,3392699692494375972),(342,63810236),(343,12942121660461),(344,3826102160669832216),(347,13150835009173),(348,23380213668425),(350,10703273264964140),(351,3483401557158672921),(353,61964987),(354,25277581452),(368,24606230537),(369,8777697419344924),(370,16105367230093),(371,28478580765),(375,1736520749094089794056),(379,17075106320552),(380,12674429056479793),(388,7424717049151896081),(389,65383074),(390,32670840503),(391,45164173),(392,16867605203156),(395,31724754084),(396,8777914221419170),(401,32798500004),(402,62496963),(403,32798492820),(404,7331291516149805),(405,3392699688736281125),(413,17488083483724),(418,49152838222),(422,8530311632211106),(423,55597364285749763201317513675496509469),(424,4185966812435077645),(427,14501461144115208),(428,8108099708738210),(430,3898512979292679847),(431,14458789131947),(432,3537448470930546733),(433,4185966817281335341),(439,5216926062096908),(442,49641004),(443,27967700112),(446,130803),(450,16386434642598),(459,3392697615340816904),(460,970258039749507813892),(461,45161095),(462,3698763702738959),(463,1951206014611502379324954),(464,16039738951820),(466,25277581356),(468,4476278238667701942),(469,14872047866021),(470,8318383853753477),(471,8668368661730966),(472,4493904851952564386),(474,4277589541349825160),(475,14594338750485),(476,739187104325655601676),(479,17208108996250),(480,14458252261035),(482,4259573763872444461),(484,66942623),(487,1951464268923188162608666),(496,14872047847445),(498,9998689912501265),(514,2290613477312314897),(516,10004190154991633),(518,109201),(522,7444245411029359130),(527,615014357782267173412552221),(540,484317791449056412955846672),(556,7614488511328916),(557,7444245410626155543),(558,10106239650638865),(559,51199631),(568,4511914981794584621),(572,50690207),(575,849723348786803128852),(578,4258024620709452420),(588,850137609374258180628),(599,14385500985993),(600,31724750988),(602,20217631886863),(614,49156775502),(615,16317849118379),(627,2356472129819516875793),(629,2996110820121608),(630,23102519837),(631,9998692604721676),(646,31728161425),(653,10699422285438477),(661,64067260),(666,8636414236644520),(667,13766481746569),(680,17555460275854),(683,421703521542958395964062446092),(684,66967760),(696,10103414633011208),(697,33484819157),(732,1443935918967503377),(733,3665026476184084),(734,1533938090377750545),(736,1389292250501490705),(740,28391767314958),(741,29046965912),(748,1352942834787651693066768),(750,4921596025857937928),(772,10103214925167130),(775,55936664),(784,19662099986958),(799,1172757472211851555857),(804,6768205724679711),(808,2291601656901175169174),(815,11267735181880880),(822,54105771),(827,1533938094539286540),(837,55935633),(839,13216728019513),(885,5916926727878906376),(897,28509047433),(917,23380213643801),(929,52789905),(989,1024516245873188146180),(994,16380382237199),(995,15899345904790),(996,1948551218563944980),(1023,17212674248857),(1024,3811454284453059009050),(1070,3030318835227676652040),(1114,95788),(1116,28103220877),(1119,28640880777),(1127,11969020128410137),(1129,8736113192479),(1133,5849485163033),(1135,17554119161506),(1136,3608554644369117828),(1140,11704364767277),(1145,11704359481389),(1148,4402419562538360844),(1166,2151642612653684169225),(1168,8316454204688524),(1171,2199942180328199199),(1177,33611420826),(1179,6626902088117785),(1181,13449173914909751),(1190,4758337853920645636),(1196,33484271257),(1197,26746787483145),(1206,12942391724172),(1208,4475041001636931614),(1212,997550031683802380826),(1221,19257700396052),(1226,1127235792521281681945),(1233,1317166005707088396),(1239,39922315),(1241,1659438546595361297),(1247,16800082392228),(1249,7586881547922321928),(1251,1533938094539289620),(1253,2995972840897050),(1257,32809003720),(1265,32928516749),(1266,17208100072077),(1274,8326480936477),(1275,28639844517),(1276,4402070058520571924),(1278,55918225),(1326,4902736166918568465),(1329,121388),(1330,10106650500034073),(1347,1948551218833166868),(1353,4263158243146257),(1361,6660861335754772),(1399,8530723414562987),(1403,50690604)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x89d909e21e8d9e2b2811e1c088669c981d64729805075c11a0a382a2075a42a79383c250888f653741d7928951505dc012011821a0468aca2d2828e36787be1c0a626181a6de0ff82a29749eda7bd87d239a824a15392a1052c17245a411f0048eaa1ef8012047814a05d8aca367a5d29c9816690597f505dcaf601180120108b4e05998729058b6260a97fe61589ea2818ad22778e3a6118f323ce8f3e25d9c7e429906226aa57a3388d0a2158e6e5f88d963598c4e903414b04787be004814a974816245a414b011a4169149855047c0121ef8046086811a2b2828e367a276974a726427816621e8f4627288128c296225fd88f690a997d036c2d207540470048eaa61c80da0118382052829a05d80da38e8ffe365811e0e083620048866ab087021ef821aa4f9ac60858fde53b91960974217a4f91a2097950905dc0da0e0829a0368e3a3ff8d962b78b6204783820d88012219aac20ce87021ef821aa4f9ac637081761d4821e3f7827a66b99be4d68ad23cba31e3ce8216359427b004821e3f7811e0e088666b180daab08e3a0d88ffe36587021ef821a5759352097421f04783822199ac60368012ab08e3a0d8a93e3ff8d961c087be086821e452937a0979a0d05dce3a9e68ea20fc803e0fb83f63558d5a12fa972164830d052c0120368046ab0833a1c087be0478ade05289ca2d3831654f95162daa93e2b4955a0cf827e0a4827a9fb8f323cea2a21e78fc6429a2ea38a8a8e3ff8d961a38e0e0ff8c4e05d84ca52d433f2b788b10c5c012272814a011833a1ef8f2e3cca2a23ce904657580121c0811e0368ade2198b6aa4f8b629779a8627a83b2310a5b62b485ea07c8a8a636a19224f843631388c21318316298414b00480da011aac21ef811ea4f883e2728fde67595d653e404761c804600487021ef811e036821a219814aab0949a4629182a4f8e3a5238ffe6b18d96097404761ca93e00487021ef811e0368ade0cf8b6227a80460a6980661392de27298320d18b4e05989762b48f2e9478f323ce8f3e36a8dba71f904641884ba136987aab489aa06797a62308ce2298a45e359827e1f78c4e23f81f2920429b38e8299011c0da0cf802600487021ef811e011984e5fe97de4af98366098e3a6b18346372a41e2b4a6be3ff8de23cb8d963ceaa9a085d0a6433404703681e20cf802600487021ef811e2b78a3208688662d889ea0858e3a6b18ffe365825e00f80462eda9f9097cde23708e3a9af8d3e2b78b6227a86aa8f1a41e1f684ea337aa9a25c897e1d68c4ea16a972a2d859209f83fe12b868e1748fbe3f0819e71f91162708a76383421700487021ef811e2b7a3b25fa980627298320d181663cb83b22b4a51e3cc8f3a17a85e63658fd23f99c7e429869e95e8c1690341d721481d5047c0123aa8ade2d889ea391a29e036aac2052801261ca93e8c28ffe09289da3658daa0978842272811e2d3821654f949a556833a1c0a9b23cc8f3a3cf9c7e3f1906295e84da89b8d0a06788c2a528a6252d827ea20421727a85e60e7833a2dca9b24fd9a863cf84ba3c4a4420858f8a636439f179802627a80124b79832613870223e83b21b587de06784f9097e30a092814a097839e0cea4525538c122ec439f052a452526426b951a841097e30a276824aa4f85e6097833a2dc83e291499d5097e30aa4fa452004814a1c0824a05885e636589da3918ade28c89ca5fa983261383b21f7826a204a9b209f8336a2d8b420078cda097426b2b48b4e3ce8f3e4298f12418a40e392a721052c33e036c0121c08866929839e90a8ade2d889eaa4f93fa61c8012237826a05289421ef8b4e2358ada25e834605791ea47b953e55689760a0a4023fe9c063cc8f3a3cf91fe2a18a8e0ac82ba0369c7e3f190a6418882a95e8e2a38c8cae9af93a6365868e3838bd6314892e2e1812289b497b0048eaa54548d7057943d09ac866929839e90a93fa61c88de09a43eba46938509ac26a05988527708876760426b004815e272414ba4f8ade28c8356391a30a9028b42092803a0528cda2608cc209a439f0048702219a4a66428866235a4a64fe839e004a58a3aa943e0a083e9250c15e553439f2198ade2daa4a64fe987200488de3aa89ca0599d8221d9dc20e79cc607c9bca244e51a45f48df2b7a686062935ea4548d72b78b62a4f8b6a9298a320d58e468c28b4203c824a00e8cda47948d327c933d229c07a47048970248189223c702a55475330d8751188cb8a188486327caab9126c05e126480f2d2919d1fbe95e00447e30eb97411eac092924421b37e82191e9e5663498d2eaaa802672847472d48a911b5c9f283b43532b68351163cade167858e04ea9711b2c136a5c44fb12eaa1213e467b89784d90a6df623bd8ade28c88429fca90e34b8912005802aa2da766a5a421f5f39982575997d057ceaa004412f1af85d9004c012086812e0468af62da815e1ea89da8c29a29057c12e004821a0578042676811a4b883ce45291d5) (ReplayFast.packedGroup 6 0x17a96ceaa68c4e31ea482226904e13a887a1d687c20be468727e80e22b580124a09286183c88a40590469208c4eaa6451f1478012329451f00483ea1e8871a2b6918e1f685021478ade2e5987232a80e23aa92924a29732340a93e5de87723658dba36a877623088caa10827e0be8f1a3c78f2671f8fc28a384da233868e1a18b5206981a2888860e93a47774a380e22b6a9a6413a28e21e91228f48a8e433aa991dce836a4a88c209f8ccaa6943a328ca6a2a4a8e6e0078cfa0e8451f004987232a919235243eb0fa851e5919a525d187a21dc9872690477305982820da8f3e3c48f3a8e38ad603897ae9a488f6abd82b606799a29028be1147c3ea07887a2147963a55f816661c8e461f48a660648775147c3ea1e887d2299877205a81e20648e4661c851e1dde5d22d98ade8a7a93e92993a60d58e6a014451f61c97361c380e2147973ea4f8b661dba501147d73603887d2299816a07881923918ada26c82f22df96962d9835628c8ade8a7803a24487764e98e6a1474773078973a30d83e2abd80e261c9a350fac3ea00487725649776281a43e34b80125da987246497591dcc3ea0048eaa27295965dea262a4f975e46497810fac0120788b8e27d87d209285e625b95925da9c0a03886fe46481d21dc977e0fa8f0d25bc5e627d891600487023aa89ca565896e366816a4648f0e1dc83ea5e04d9b1798012272959605a81d1083cf12902819e0834b8f00498722e34d9345d83a651a4d8f5dd92720e94d8b21594e135ec34a5c64b1b23e8ad22d682ca3728b1a93b4d4f5148fde5134d4b3aa978132bccaeada4d2f046977d349e37a936477f8ec877d348d1323a3a495346d99268f82be1b8a499337c3462b1a7264358d963ce8e124118dd5332e23e0be4cc3012a38532dc7d6549824932bce022d24b8f2e3975932ac0122e34ca73aa95950bfc2be0bf405328c82621dd8051327c16a2df42ff2b382860bf8369324e42e92c4c8f4e6801249a4c8760580125a94c770049691316d4fe0049451314d4820049441311d80a0049699310d51a004945930dc70e6944c271c39a5d304cc125094c17a8aa231304c70e54a4be31c398192f7c33a5fb4bdb1b9968d2f1d7865cb88025aa477f1dfa7926694bb754a8d9e4754b732dc94812ecd81620099f11dfcc921df4b4b0ad833a2d282868d58e4d1dfe6025f447771dd877d2e3ceaa5d74b7f2d1ab2d2dcc80253f4b6704687e12d4d77a61e975d2ced52a69089fa694451f6ee9bde1479bbd2cdc9363db8499260c9822cd4a57295a5e92cde1fe724892e87b4b1f059aaf52c1c50e7784b030fd85ae37a4ab700aa4c115acc9615a47831e085d92a8db4e6e485326c14a9305c94ad29ce48629c4a8b1b880ed29fdce67778a4677c417b05e9c62761820284f4a7b907a34529dcbfa3df4a733408191256c4ae25680829e74a4f125a1bd165c5b2359421f165821d283c23a99a4a032f1a9b5279c2f67bf49e38c48969277c23a7de494302b8941276cc0a39e49d311ea1bd119c466710a065119c9d21198ca67fe49d3709846271e49bb52b98b603895c5260c98287c89367234983249892a725497f25e9fe618f9e6d25ec63a19a9ec5166c59a49047572b78755087c21e761496f56580e25d7411300a801a044417b25b817925cd46e3aa945525bc20a07f9de1253c0829f0494301580f523fd45e5ce85ea5b048d75ce97365cf80fa1f848bf957894e90f48b322194a905edbce0818179165c8b26f381ea6fa437b165837922cc1f207f9cc910ce2d610c487314da209217dc261279ff9210c5a681d47ff24b87fd20fc3f625b8cd520bc2427de48133d98fa607b410f02e810d12cc0be12c87ed1ffc0622f4929a438a7851fbc07a08fa7b11f9cc1a31990b63e641ef07c85f501bc12207b806d043c232043406f24989962f4806d1efcbfe94f479f511956e03896bd1d9c85e34f8aa1063c50206347531d48b665cc87f25be47535c6974a1ff96fd1d1c1ce3508a0e2a68f291b5d76e231975d1a9c6a65c688025d246cb51581aa5cf46a71fd87e65cc469f25d84f9173c67617397f61fa980d196d54a2319539173c7f620099e90b4c0e22b590468e382d113ecb5a4148f4e41ca559132c012520816660344bb5759a59104e01e18ea1950f8c012058817254743b30128e590e7c766456436329f83890cfc65a19c86a50c9ca321b243235759a5d0c5c3464e3430f03880de62742d393897ad03fc82e03f40db0b48322036429b05998a109ee11a14c9ff9097c412092421f71881e678c421b9cb9de5085e8f6990a579075cb4a173417728186ed057d5d6010411f214a4b6aa088be0c9404727d8745004c046004821a1ef811e1fb811a2bdaac24758b620108a0645295d667388563aa9ab1047c15e04787be011801205d821608781d6ab08aca367a6e251f421f9058175085c1762bd811e1ef804690581d6ab08b620a38a128c2887209241d7ab091d505dc1760048046086811a)) (q (ReplayFast.packedGroup 6 0x8e18adea4f95220aca4161238c520ce81ae29987d23168b7238b8fde53881b209f83723cca2a220a8a8696d41b32b7a34106bc33a1408172a5e92f2064803a3cc8ce671fa57a1368e8234481b206b84050acc01290f89ea5478b4e37187a25098c120a082b20f88a661f48c5a0d18e2e9008f323ce882a8e38a864c542b30a08ad22d3836aabda51e3ce8f3e36590a64188e4a383406b3718b561e8806a90593ea314406b004951e61c8c422908ad22d391aa46c87a250982863048bb68a5830630b8c5631782ba0ac90e633b83420f8816e93a80690e3c3460b6437f27b882a415a26d0b6c8c60a1880e89e837d014c04601482d90b9c8fa44342db51a976a921aac2564985e5d68ad65d1a4a25aaa4a65df8b460a288c64579325014c052011a71e012a3860a8a3ba012a3860eb8d9e2db89ea2da8ac22d787d6092a71e1e8945e064940e51680fe0a2870e30ba316153950e5184053011805225caac292982da3aa867613c96ad0b6d73a1f89696893957d014c0469288971011c04633080510b4daaa599983ead39a15069cada0a0870eaa44053011a71e011805206983ae07882a21f5804a064824a702828e73341a79c7976a07887d60128b6e06496f20eb95920a88b5e702828a5d680e22319bb23819ced014c0469c7804607887a201487ce1f5804a2da8b6e0a8819209283ae2d78ac227a816a2d18d9e03f81a689d82e64258b260d1906215889a5069d582231a5aa8c5958903fc70e0a29ce1014c0461e8804232d804201181e21f387d6012824a0a88b5e36795865db974e1c3828a2d58dc603883060af82b65c1969e209a32a0b68b3e03f96c2a1581161009bf1011c1e21e8804601481a66949746905981a575817669741a701480460049786069977e90596aa1fd8af62d889ea5da928261ca93e5d6977623ea5ae06aa496a4e907e3c182ca3d7a5865c4a57e5b3839e5cb41a7004a4165aa87f62bd8b6227a976a5aa8af6078987205d975a5dd88fa06aa496a4e89d642282ca033a53a1389711014c04607887a20b48052695974a905981e575817669840530b480462bd87a2371a41614785c20e4987201495d60ce8f2e31f8f323cfa2a23f9913a3c481a628ca93e67ba5de6668e2e1d3838e3a484ce0678d0a17486ba17541a71f48a662bd8b6227aa93e68e93a266694ba0e798a5014c7a22d898720598b4e28c89ea078980aa4f981225da51e23e8e620c981a23f99c7e270a27e0678d0a3a38e8201497ee0d1904a20a874e5f49b0e13386ba17440531e8a93e60481a20598b6227aa51e39a987260287d200e8051068c1663cc90560daa91aab44053299981223e89764aa92ae05987a271f89c289f81a60688e823448d0e101833601444072d3882a4bc8a2a28b9aea33a84062e1439301182d214785c22bd8b6227aa4161e8939a603833a61ca93e68d9a4a2b48d2223e81aa431903e3cc999661e98a20e787da67a85ce3408e2e95f83923d58fea41e874ea2884ce2c3875a324439f10d8e46186883a8a7839e1a645c32bd8b6227a8b6a078973a4098776a4f973e1b28d2296b8b1a40f8f0641f96fe61e8f5e5aea57e5c687d2299803a05a85c25ec451f0118af62d889ea2daa4160b481e21e8851e1b581661f095d60ce8f2e3cea24689d817669647c39748c851b5c0424fa980d147c1e25ce87e24098776367857205d908a348973d0fac33a31f42d301180120b4a43e8e183ba3aa89ca5ab8a125d7851e5cca93e0fa451f004a43e8e183ba5ab8a125d789ca27a87d25bd85e605aa93e5dea5ae06aab1641f42d3004804607898723aa89ca5e0975e1b5a4165ab82d25cc81760fae59e5de42d327e8aca07887d25bd816a367a5aa05d9779011c51e0119a6e0fa99f638b8b565919a5207887a25d18b4e05983463cb8f323ce8f461f08b3a690932e0388b6624488de0a09abe0b48b2e230898aa0d8e6a6f747c35d187c27d88b651f0cb4e288882a8989a5d011c51e0fa8046592957e5868e2e0d1963a61c963627e957e0598b4e48392121e88f2e3cc8f3e71f90621f08b66a4f963e89b900213681a6068882a3438d12232a9911f0d57e1e8a5d1011c04614783ea07887a21f0850222681662338b6690f89ea61c8912237896e0d18f2e3cf90623c481662d3a93e22d8b2238b8e362c489a669188ca4d984d21a148b73cb8f3a8e38f320598b4e22d80e26af882a309aaf522dcb4e68e828222d931525bd9e61c39345233c166974489b2b6974a497925a1dd8dc61c38d0203889faac98b66a4f973e1dc8d9636e8daaaa68c4e52447c30fa87d91ddd8725cd471b0d18829011c51e0fa87a25ce867667a8346371987268d80e21c6a43ea4f89ea69288fa1f68d0230d828270182fa2c28b0e3c68f260119c7e8a3a1922ca89bd1c6cb6607582864398e027014687038a921147c51e00483ea1e8972e56492864a097865da87ea61c975a2b580e227e87da34086fe464977e2b7a93e5dd877236e8daa3988686) (ReplayFast.packedGroup 6 0x4aca5be66541b3011803290598726b6871290582fe9058712075a4d227a87a228181b20ae81ca0c18c5a0c58c410c1c2ba288801205984d60c1836a68e99e638a871a3cc41cb00487a239187d20c183e229941b30728f5a06c430700482ba33b836a58d9a3a3ce8f3e25da2464188aad0bfc2a2004951e58e9a360388052010a4d227a8e5a2bc87a22819a4a0bf87d267aa2ba3378dde66542ff004951e58e9a36038819229983e20bf9bb23d6a4390bfc012547963a0109a3666580e20bf42d3004987654b420f447a94235d40df12e91d5035c1ca0048c4258d999268e81660a086e20daa51eabd8f3a3cf8d960378fc6418868e035aad1072c01266796424759a3e1b880e22c741b30049642475a8de62a81661c1aaf506bc0125f4830666440ff0048c8647580420fa999d03ece56ada828642784ca87040330118af200caa7a1c48f29026cac62df405309fa46a1db4033011a4d20148a0600c946e5d2977a026959690580fe5ab409b011a4d228180325de98725d7974a51b80520388ad61bf91925e08db21dc4033011a4d2281987227a80521e88b5600c809a515940e3109462905891e25d88fa31491d62888b462318ac603e944e4698dce0b28c5a40e8ed61f49022417824a32fa26e15089a1026c032011a4d228198723968052026957e40997365cf891e96b87e241c907603e8c728e496fe15ca53a37388060b2833d026c032011a4d228189ea01487a206b809a905891e07296a25dc87f606c824a1f49726469970a42892b23d68c4e36594d25b141b349c802605a85e606ca44208341b33c28f1231c901a06c41cb1e8832a09287d207296a62029729072c8fa2318ac607282d207984da41c907631c904615ca36a24e432b05a82d25a987f6049c1aa9258f0604942d32d188c62b18b7ea4ca5aa03990563658d22171420f34a96c5072c9d606a96921fa81c9026c1ae9348a0639687a20f6958a026957a1f687ea38b8d02083956e03981ca6b6958d083caf25f18c9655d8d663738d0a0ca41cb2b188c62df89d6a6981ea410904e31c902206cc57294e8672222409b06ba4d2281958a27a8af21e887d2026824a5639d121798b462318ac62dfa26e039906a55b90225f18cbe55d41af9348a0661c89ea5609752905aa8e25d969a5d587f606a8a222d1a4963c1812609287d25c78e2e0d284f9049c16aa884033011a4d2281987227a8e5a01482ee0f680325158c4204991d636ca46a02693a609f8c5a2b987ea3708dde5138a4a979955d049d46223e89760a28a0aac1887e3e4406b342912d00cc04639682ee0f6a4d2281987227a805237e80323ac97365cf91562b580e242f806a1f685026b688fa25d82ee1f8876e282ab062f28f9101ac7d2026824a32787e100cc04639682ee0f680521e881ae01a87da6b680e22b580321d491925ca970e3738a4a979a4d900ccd020388ad69348a0600989ea2bc8dde0b88f5a00c8dae369919249e97725ca96ca1bf87ea17a860d01ac0460148e5a0bb83da06b98725c7806a6b6975501ac6fe1fa98722b38b460a2806a5c08dce049a55501acace9348a0661c8af237782e23d6803201a8d960be9cba29441af9348a061e887d20268192092816a17981ae2b580e21a1851a3c19c7e06c91925dc41b32df84da0d9970d06bc2ee0a898725d5828a73640ff27c81aa61c80fd03ed0a24ac8c4e36580f903fd75e96b907e3d78f16a72a5865c58f5a5b440b727e89f25d4406b0bb80de1e74053011805293489ea2bc973a517976e561aa8e90580425a79872281974e5d88ac606a8d223c1a5865b097c695d97063708945014c2ee011a4d227a8e5a2bc87a25ce945e5db83da61c8a065d397622b580e21bf80521f6972234087ea38b806a0be827e0a2a46a010406b5ce8f1a3c9a38e44ea28e405a4822228c4e23f8d665f18d0a49d9705014c6fe5d380e22b587a21f480b65b98042179828a14682fa5c1820e3c940471e8805201a80fe0118e860f58d160eb81d628881ae1f387d62db98ea09289ea05c828e07288c694e909642790623d1a26e06caa01072da926a09a062d589760d18e2ea6a8b2d06cc3460ab81ca68841af01480fe0118d1607583d601a87a21f3a71e2da840a0b4404703f804606b8cc247541af01a804655280fe01487a21f387d69c7804a2d79512092943a0e3953903fc06a014801201187a254a80fe2069a6503fc0126179a42ab096466948286004a4a24e3833a606406b01aa486014806a9c7804a8e182a20eb87d609287ce011819206b81720cb80fe0d1942106bc06a014804a8e183ae9c787ce011954e541942e646aab2522406b014806aab081ae206811906bc06aab080521e881b206b43070ce938d06cd85eab080121e8a4a206c82ba4e38cee0ce834605ca9fe5fb42bb29080121db42b327b88c6290ab067c38d0a447a94235841b300496368f08c4506bc01258ea4a232b980d01ac05200480461e8952e46c91aa5478b4e61c8c4201a91d6))) (q (q (ReplayFast.packedGroup 6 0xe78d023078dba0e883660b941a761ca71e365a78e0e981a60b78ada1c384820aca7268ae83ea0eb42b35fd97ce5fc92ea0eb88de0ac42df56895a61b9ab55069e71e0ce81a60b787b23f7a6ca0ec83ad0b7d5fa58c96220b28a822e09626a4f82dd120d80612097e90e9c3a6504947e12094790e9c1a65078fde508413f1f588a20f1a71e9f8803604f972e56483a697b971104fc7d697b80369f887d622487de22883c613a8d9613ca64e61ca71e04f956a5a396922f6969a9949916292413f61ca71e04f96fa55d97024c2a65222e413f61ca71e3f7973255e971e04f82f20eba93e5c944f3353944113ac7d698e44e37c78a0600982e5135cb3230a8715132d47e9c9944112ec7169a7448f9aaa68616744831ec926d110cc82a92440b3768afaa8f440700c88a10ffea725b143eb1ec80322b683ea51e987224497d623797da03885dd0fac2821ec8932a6e8b4e20099c90ecd41e568a93e58295d658143a75aa8bc65e194ca64c43a361c8d021d5858d0e7c03e008818aa2a439306a8b190e3df2618f9f290e2c54284f437319b9e3d0daeb062ca8b750d9cc7aaa64363242859d085c9ee085412727c81250d2c47627841cb27b81c90d0c65e25e433f12987fd0ccc8be8b8432f08e88a50cac3ae321432712a894d0c8c03298b431700ca3490c2c03272d430708092390b9c0321ac402f28f802d0b4c4821cc42bb14a8555068e34ea2b9d3d03ecada1c78309037d6ae004981d035c502474a8ae06140b730f8d71011c7fa49340330c195ee02d80321e880d69058046037aac23bd80fa3d2831503ec0123d29819037c04600c8ef600980b60048c8e0ca4047035a41600caac22bd80b60048e3a3bd80261e882ba03e80de8e19f621238326011a4523ff81a257591ae316a332a8241a300999ee4e88fde8cca90e66640477d88e3a3bd801260484ca3148c46068804671f8d0a136a90e3a697d2378a45218997ee1829bc607c9d7d03ece3a3bd8012692951e60380fa06a833a90f9f6227a9a362738b1a37b99950aec0d6905aac202d87a20a3a2764278f464fa84ca0da40fb00486d5035c0b600480321e883222d380d603ea4a60ae8d2e5908c86110a33d0aec0b603e80d600c87a29068012606964646d8b4a1f7a3fa88c40fb035832202d80120c18a6600c8e3a21680fa591832e3058d2e2b79f624fe8326690952a0acc9128f640fb02d80120c18a6600c8e3a1c482d1035c32202d80120c18a6600c8e3a3bd87a237e80fa2d9a43e2b79f6292982e64fe832627a885a24480d630583a29e382b25869426aab95fd0accad22d380120aca3da538a402372860a0af8f326e7a3de54842b30048c5a059896d03ec0b61e893ea00c80b60048306299832237e832e29082a20ae8ef61e8981256a8d9e03e8a1e61c82b2311432f29082a20ae8e3a004885a30598723408e6e365a5927b888c634696350c8c0323bd802602d801232383220cac3a6694432302d801258e803238e832201090f6929432302d80121c3803238e83061e88b4a603885a665909a1ba99e90c5c0120c89529037cc8600480dd0b9c79292940b700ca7e202d41b32e2911102dc0b6ab0803292891c902dc30657b803238e80b60c186ea092990a61c832a0cb831606c82d25d681aa5d1972eacda5ad0b4cd0239b87a600f80220fb83f6062859106ccef6009926a0b440b70c195ee00c82e602d945264294423f7885651340b71e880320b987da37e8e3a3bd98720cc990a02d96965c6973e5cd834a06c8dee27340b70cc990a61c8ef602d88561c0834225d834238e9ac63788aaa2ae8a9e3408e6e365802637ea3b634f87de3518d662fb97aa3288dbe13a83261d6859292c83fe12b827e174819e0cf43435a897263f797090cfc68e3ef9c7e9259c46311433361c8ef638e97225d8974e642969e0d28fde2738dee5c1432f3bd8026364432b3bd802636343173bd802648d83a65aa4307140803238e82e620c87d90bfc0829da42e791480310b4c3a65da42172318ac623e8215072c8c62d182e506cc6ca5d194565bf97365cf80b62c641af2e49055011eb02068403300c83b201140ff90f83ad014d0962c9933100cc0469348a1e00c801203f8052607833a695804639687a254b83da05995d6aa39a6269aa2629719a45014c03200480fe695804693489ea1e8a4161c4964a54b80520b48f3a411a38e61c9a4603884d642e9a6903fc0469348a1e06c804639683daaa3804600c81b261c81ca1e880fe31491d6310833a4e540ff011803206c98720728e5a0f6a4d227a80121e880fe37790a24ac82d60bf8c4e36581ae3219a3e67c8bb20ce8e2e3cb8f323cea2a23f990460e283328648606039a7c662a41af05980120a3836a1358f3260299e68a8833a20083629c940ff03f828e05980120da84d606b8f3298398090bfc0121f48a660648e4639683da37792b20b58e6a1d7881e23841cb39683da00487a26039a36aa3833a01090d6a038f32365a2a2) (ReplayFast.packedGroup 6 0x39d477327581ea026476360b89ee612475f00488661fd87ea5aaab120dc475b68e80125d4472f1cb9c211c7c71e719475369080125d6464f0de860e8d3464700c864e19182a209da6a102dcc3202d474f2818a5d1c5ca063508716297454b152a1691cdc74e1d48736708475314d853e709474f71c9c3614b9c99152c54a7f3474b62789fa62847371529c611ccc52e80c471f14b9c291c6c52e80b471707381da16b803222481751c4de0e14f9d911b5c4ce18686d51c1c0ae43aa9b51bfcc7aa9046db00486da5c446eb2a7aa251b9c0121c086fe564425316d82510a5d1d654688c654740cb35f80c9028c29602846e30049595072cd0a07244bf19c85a2006861a12f436b25d8f9233883691b7c35621187951b5cbf635a45cb312847d140cbd224b82d1123c50217243a714083a5068c502068424b1238249171c5c609243630d8824900dc03609241f714081f51b4c5029ee46cf140a505164c502164426314082610b9c2e6092458f1638249158c56209246cb29a82491aec5023b446b3140a7411aac5021cd44ff14084fd1a6c5024f2468f14093ed1a1c5024f14397140839500ec50200e461f140861d066c5020664673140a8ad197c50225740f314080f1192c5029734643140881518cc502335462714089190c8c322092461b140a889183c502a3241830608249182c5029ed4607140a7bd17ac50291c45df1408921173e61a092456f1409031159c5028b24517140a2f9120c48209244cf140a2e5125c566092441f140841d065c502065417f05f82490e8c0320e844932d58dce0afa37a5eb447b00ca22a36ea835118c03236c8d3288a93a50efc8620c795d606a8f0614f987d0a7c29e0ef850a1419b4d0efdb921459b410d0c53e78540470d080360928046151853a061a71e921987217383be708434300d824a06180d2055a34e9eb80360928046151818614e9f829c7a48661c8116708847a7ef404700d824a0348186055856e01183428469fc212484961189c629cfa7a68174343034a5ed011c0d297ba4860d080450efc79e05c89b9011c03609280d206181568d381a20519d3e2a884ce9c783be9ce819a0878e2a528947201194a515bc036092853203481869c7a486177856e21745df00d824a92185de0588a91177e71e00d824a14c8186034944607f856e70945cf921a71e15bd872045439b0e69d7e1429d5d0e6c53a148a0790e1c3860d9c36614e850a6ef43870e6853a14883850e6c6de1429d620bd9cd50e1e07e0bd9e8d0dbdd96148a0910d9dbc21489c4d0d0c0d2449418703480367d4410710381068528a7e1439e9a291a0d1041c3420d991f1034c7ce012839a92185ce012803609287ce22780d20db838609f81067ca93f214d8e6a7dc410700d824a1f3804a227836e0348106061436f15ba78e0db41870129b3600d824a0e19f261909f3239a8e629bc8185041c53619a866e18e95468d79f6a39a9f6d034df4e7c8810618e80d10e6c0360928b169c2839a40345cf012ab5110cc4de10c44d7880a01614da13d009c02613545c7009a8f9170c0262c0459f0098a79164c02620f40db00980d9114c02611442e700982e5158c02618c455f00987610bac0260ba4557009a389153c0263c8452b00986a9149c02646f451f009aa99146c026a1a4183009818113cc0269e644eb00990d90d6c0260d644e30098715132c02672844bb009a3c5120c026341447f0098bc1013c026013444b30089d9106c41a8068872850441b106852e152a171106e03e14f9fd1105c50a707438f85ca1421549d950dbc36e0e3866a74a438f7dd86827ca438710583860e344177929e4e18e9e3d0dbc36e79641a70819be5064c03239c402300893b6004928d035c03200f81a6105a9f2ab080d606444170fb83fa0abc2ae25f41a700c83ee0fd855e1d240d70098bbe2ea8b9aab081a500fc3f60fba8aa4b64023008804a1f3803609283ee00fa742035402300d824a0fd83ee008803e921a34e97885250fac1aa2b8a8950ecc0260fda5f90e9cb16105808e0de43a30098e7a29d8af293740270098a060e842b30ac8f4d0e8cd42192439f00497610dcd9f6004972d0b7d2ee004923d0b5c7c61eb87ba5c642935e580125a1426f00c8df22e88b9e0b782d62ba8a320dc826e11286d21b3a45630a8abe11f890e0a4877a57742932ea8ba62ba8a328d385261ef9e422988e5e0a4a3a50dccd022ba8a320b58df230a8abe30e8d650b7c2d60b7436f0dc9e4d0d9c50a7358a4675b434314e85227a38a4682242df2ba8296a51403792180350accc7271d836e263880d00dc0361f58d0239e8dae0e78af2138a4d10abe7620d0866218d9e65069c39e12e413f8468e0a85040379c784ea36587d622888920f187de04f81a600d83660ac82ae0b7436700da7e2069813e1f588921f788a20f1a71e5a095b258b949e97b96110b7c3ae106857e2b3a74a13241a704f87d622487de22883c613a8036a3f800a06942b30c88e3e)) (q (ReplayFast.packedGroup 6 0x24baaf5002c01e00c8e7a035a71e00d800a1618e765148e421eb814e36b8af21578556388840a1108c3204581861199445053c00e51a400b9c7800e053943a00294f6161a2ba544414f00c8e7a0358dae0538af21108775053c1869c79ada0a891d600c80361f1828e8b79eda79b8586100863a50594a60c69471042ccd2359405b01691b20049179016d17a016919a042800e478410b042a71e45ba60a8b7aa4e3659186ada91d5042c7c600d405b45e805a47b8b56373a71e45b810a2b08ad62d88a1246e410b0af8a2622b903a21e88f5016c05a9c7916d016d17a04291e22b68059042d16213a405b20d91862d68a2622b83523c688f5012c3ae67c40470eb9642004958d00ac14e2a8401f016804a921804600a8a7200d858a1938c02133801e042821a09e9d120a283ae156800a18a83b6143a0a218fa0b9042c53a148810a1989e8d09ec3d2016421b7a6850e7ac417b1b0850e14ea0d1042c53a148a07d011c05a00d810a0118d52012818622482fe1864047016804a97b804503fc082186404700d8a7200a80fe042804600d817a199840d05ec51618d8399054c6c21429d6d03fca7200a80360168152116810a2199dee0f5800e03f8d5e28481d68b89dde2f48cf243790b23ac40ff003803635ca67a03f8c96182833205e865a77741d775c85967794153061810b29c805a00a804a162402b016802a01288f100ac00e01683d600d802a7028af2331810900accc600a8af2042c3f60e89f1e132402b003805a0f483d600c8cc60fd8036075a38239c815219c8e3e300818600a801a11f987204286fd075e7e201683d20f58ce239798721c58cda075821a564946a5aa976a5dd975a06a89f234880e21ab421b00d821a525954a555953a0ce87c64bc421b3658036086984a60f982e1d889762d389ae26a83ae41a834e3d183361f2421b0ce821a5999a766a680e227d83e9086c33a365803200d831e59c9a820ad857e2b580e20eb87c60c241d76ad97865599aaa0c79859054c0328e08e7238f80324df414f6bd852e6bb4143050827a151853a7ef41437609dbe14b9d39034e13e1519fcd016c05a33184fe053815200d88a203487ce05084be31e899e931413f8358b0684f405b00da48601641071cb852e1059c21003c00e10140973179c6d003c3d600da2720f183d237e8032224858e3389126208800e162813e1828d5e0cca43e03f809636585de91f810608681d60c1836e0e1a8290dbd422588a81e61c961d0c1ca2216287b60d1837605e9d666c29dde7789daa9fe8f3250b89861cf421b89c8046162860a086944e55d838605e421b1bd86f2503958655ba81e3269581041e272162860a744a71a0e1a7fa05e821a51386f6846409700ca27204f8d5e90f858a0cc8d5230081069cca736025841e12b85d2077a4ce29540477589d821429dbd003c032224858e0f5803689c83d21c58cda1dc85b20c18d5e0118c022fe800d011c032224858e1dc83d20f580361c58cda16c83062848ab61688d5e131801a449a27210780469cf800e3828e5e6bf81990c1c14e006830639786d619143074998b61086c50e82ea0d28359c56127830504fc13e190853a148836e382a07d04fc13e086850e9caa0d9190c642760850a75846431e48e0a165c50a765458f00c88920f5803689c837a16583d600da27200c837a25888922fd8642163801a133464300c803e19047933829d711dcccc6163475f28182ea1bb47571478c7a1d546db34e859d0acc33a0aca63d190cb9e190469f39c879239e46432eb87790e4c9f60e444ff13f8035140c062140458f19080350fec3fa361847d124c9f21a7446311d87e50f6c03216341af27c88c61dc81fe07c81ae89b42eb28181da57641270cda46d010d8723aa87a2078801221980320108a322b7a43e8e18a0604982ea4a09776156847a1de846209b8df256483da24486e603882e230aa28630e87d21e880e211e8032156801290f928227a86da0be827ea1088c24e184911b6c0124a0a38e124d0161e587d5118c8fa004976a2d597121fc8dce118a4164c096a9118c0121b6971207895922448ad603882be6b38d250bac46201041271189759010ceaa0048032010975a4988af21e940433aa87a207880122198032049976a010a4d23968af22888ac6281976223e82ea56183da0a880e20a284925c197c60459bfe214886a70042eb00c80123aa976a2198c8e0e88dae369877a2e782e9049ceaa1e881e200488661f0977e1f695921d7a4165aa81765dd880a049916a0dc47db46487a11f5d4c614747d321a8e8e72747c30358af200c87a5079d096418908a71f88c62d1a93207984d91e8c01200c879e2bc87a245d87a70e88da636b9f1e1de47a378d879f1e787a2004a4a23aa96a91e8c0123aa94691e7ceaa004946a1e798725d6479f004aac2287a43e34b838221980321e787465dd479f004976a231891627b820e9758882856479717987ba222479338f854d1dec54e1ddc4e2) (ReplayFast.packedGroup 6 0xb4a1f68078bce027a886884406f00c81e202b80f63bb8fae3bc90860008a1e88089fe01b83322fda1f62659dea1b485f6851406f00c801a287a43e000a01e86f866e8848bee065821661c989d000c032116a146000a01e258806e8828c963228c9a287a53e880a1f62f980760309c9a24a81020899e3a4a68ee640b88da290819700ca1be812a29a104410300c9f79030c03200080c101bc03200089622778032313806e78e8002258862e04ea14672684c204085aa883833e87d817f0248195040c03201b9e3a02a8002807845a078839a034ca1e880406f00c80020328961000c03200080d2882400300c806e72680020de9dea851845a0788c9a12ba2e281da1f6287a202093892a16d894288392b63b840d300c806e000837a31384c61698a1e093406f00c80020de9dea85181e204084aa12da2e281da20a87d806e1ce9e3a16d823235a406f00c80127de822e0919e3a01ba20101cde3a08b9f79000c03285180720348001053c0322774073287807235d40d3221a1bd01cc032851a1be2218032326899287da1be12ba0761829c9a851845a0788a028838d5a880861e24aa486ab0868e58da99e279400300c8072851845a07886023ea8eea0008c9a12d84ae2649c9a81da1be87d80ae0188a8a10a400300ca146078845a1808faa3ba835e01c817e097808e88280d2726814e31b80021c3a1bd053c032245892e23aa1f5034c0322839f7901cc032851845a078a01e18b896204e814e8828bd6034842601d805e01ca1f67269efe08f8102283a2ae23940d300c814e882862e258813a85181f606580d272684c20249e3a16aa1f60cfa20d053c03218b896204ea01e851845a0788c8a326a53e87d8be601d842615b814d066c5fe3be9299053c0327bf801aab0a9161db40d300c896218b822a0f240cb0899f79030c9de25840a311b869610b408b00ca87e38e8192005801209ba272a9d402f2d882422da401f00ca71600c80d214b853a751401700c8cce177808a1628bfa007802a397819a13d802e005807e61c87169a386be2d0835603086ee0778d5617687c205380a28f88af636f8312032414f92982a1030ca1ea94a43e0a8402f00c85de022858a3318bfa00a803e397819a149801e00b8d3613d98721c5a68e1af8b421e182720d68356113890e17681c203080ba1bb8f8e1d0870a312843a4308f2a3768292061989e629814e048839262b402f11f837e35f82a60a898721c58af600b408b0358cf62fe808a11f8d82177869a00c8a3a0a783f6331847d022c08a34d8d7290f8621022ce5e02285de2fe8d56357869a00c8baa2e78aaa28f829e0cd813a11343c700c8e79009c07a04c80250ebd73a5d1aa0e1f8439b0178b350e1c13a065410b0428379006c3860eb839a00d84ce00680320a38772224428f00c828d0ebc39a00d8386192803200783790e8c0321dd439b00c844a0e1c01e00da48689c81bf00c896106eca1623a400706e800606f437f36a8dba11f437714e9bdd0dbc53e1549bc1075c1d61a886c50d4c67e1a0a01d094c25235a43372a98a3a172431f0c783462f7431f35e96950c6c6e65d1870e55f430b5df801269943071e8946d0a6c29a52a42ff69480125da417b27c81790b8c0321a18379014c1662d38b7a94e88c601442db2b580e22ee81d10b1d78601097450b0c3ee0fd862d0ade9362d042af135854a14f852e80e40d30349d9109ae25a3a78cba12e400b048800a5158f4a54aa41609a400b2b7800a54b82ae8af80390abc2ae90a94e10abc2ee0ab884e46b84f10abc69200e803251594fe8a4831509ad1d600e8316365ab42362417b2d38166234886209f905609a415305e815109bc3e209b429702385e90a3ce760a2ce4618c427b68d89f268e426f515816a5ce421b9d58059085c01205bcf4a05b4187004816f01096d1056c74a52a414f5bf94e2905817666597d20ef9999048c00a54b405b0aba76100ac02a2a8853a1519b41015c032a1f403b00e800a9f8943d00ed426004940d009c0ba013400b1e8800a54791aa46b802637e8032016a4d261c83a24c68eb227a8a065468d96475829645491565488ac615ca5aa2888f02422909671fa28e136a57aa6980aa0488e8a0158eba06d82c28f7402700c800a1e79872009942646b952a547a4165158c521bb81760ce89ea548803a11e855a1de826e538888e0b2a5be7898f4e53f9c7650d916900ec00a547897654688fa0ce8b4e2b48dc646a8b5601691d60a58a220858e8242a9052402837e0b082c6410905605c815a05b8ece24e90fa26840270bb800a00c804246b945661c951e2d3803a0c8916a5318e3e31687b20a084468ae948253882e2053847a2b78026147414f0a5a8ce0a89ef900ed45600e87c633f94560f89872310a2720bb80320a09ce60a8a266183a51a90f9dde1d09bce24ba73d00ed4560f8a2725478b4e61c8c420bb803239d8e2a3918c5a1ed83466c082da475a43ea4f8ade00e952230487421e2837e)))) (q (q (q (ReplayFast.packedGroup 6 0x6dc032777419b00ca1e1065c032834418f00ca139062c03281b418300c8e75053c03287e413300ca20504ac032727410f00ca011040c03270940f700c862d03cc03287940ef00c9ba9034c03272240cb00ca1fd031c03285040c300ca13d02fc03281c40bb00c9de102cc0326f340af00c9c9102ac03286e40a700c9d85028c032718407f00ca0d501dc032715407314e8542000406f0db9c71018c032018838a77840631548711017e16a14e9e0d013c0320d588461e6403b4eb80124a04037351859d003c01a00d8ef661c8056310803a004800a0038d561bb403b00c8ce25179176518852a16781ca475403704880120c1400f00d800e04891ae167805500dc01a0488f4a54a400700c8465000c03200d80068838002006803a34f812100dc0328518006883800200d9c9a07c81fe78e9dea00c8132062808e16d862d00dc032013807a00da146001a20e0008d5a284a20a89ca6b629b836278e84aa81da1be2218349013c03285180068839dea0de81ea16d9e3900dc032851a2020819dea07e9e3a082a6b672640070018265009c86e028400700c8026726a14600d81fe77a81f278e8132001808e000818900dc032006a14600d800286f88b200c8026726a14600d8006342803a35984ae280a07500ec03286f888685140270068032001a14600d800200ea0de0de804e04c802681d8c2201784b6882a1be225a1f62f4806210c8fa2434857a1c08c61018c032001803a0de804e000808217a405f00c802681d804e02ea14600ea0de32c837a0018082000810e1fb8916254a20a87d8bd20a58461009c03200183ee00e837a013802602e808285180360009bae12a83269e78afe0b3894a86f84562af85ba1ada1ea1e3872621b9889013c03200ea0de001808200d800278e812a013a07612aa79e2568916254a20a87d8bd29e190d28b583969e2404f00c9e3a851a0de32c80360018c229de8ebe3e0860a42da20a86f85f20b8a21100ec03200e805e013a075017c032001849677a8082851803600084aa9e7895a2458952882a1f62f4a78642d8fb228d85a678e404f00c800600e849677aa14600d8c220139e3a07a80b1013c03200e804e1378fa2851a1be00d85ae6fba1e9013c0328518c2286f8036808a77e87a85ae78e403b001860a640403700ca1460018036726a1be1288422882403700c80d2851400700ca01e001803600e804e72680ba258803211687ee293a209013c032122a14500ec03200d8006807a14618b8962013a07630885ae87a803a726865e45ca1f60f78f62137a02286f403b00c804e81d810200d803a00c80f2258404f00c8006169862d00ec032258a14600da01ea6d8ec2018403700c800600d9c9a86f803202ea01e104866a0359efe01f82760ec8026166403700ca1463428d6a00c800618b884200c8962807848a880820a0178706245892a87d8bf2024a43e23b400700ca01e78e81be851862e0139c9a017848a00ea20226d800607b8faa3e88f6a42b868a9db400700ca14678e813a01d803288089b607c80aa00d80ee81d8ee23bb8f0242b8fae001899a17f87f6168a1e900ec03278ea1460139c9a07ca01e122805e02a81be18b813a000803a0bb80ee3b98f66018a1be19a807100ec03278ea1460139c9a07ca01e06f862e04e800200e806e01de1be00c80020bd80731b39efd01bc032851848a204806300c849a0f7a20a1eaa1f5013c03285181be807826601380a602fa076117a7763de8f6601883de87d9f7a2548c060cba2120d49efd018c03201e862e04e8002063404f00c826606f807a18b813a78ea1460b08d0a0138d6600c87ee12c845a81da1be18788863b7403711c80ae3dd400300ca14600c806e726807687d8a1e030806222a80360fc8002078807278e824e02a80c635b85be16aa1ea837862e21d83e604a860617e81823ea825a3b140c700c9c9a02aa1f6880892a018a20a2598d6a129929a16f85aa34f8ee287aa0de6308f0204a819a1fd81b501cc032287806e00d80ca01c40c3287803200d80c6029806e726807687d8062078a20224aa14609386aa03080d3127a1bd030c0f63bb8fae17d407701d8d7600c882e030407728780c20248bf201d40c301b8036287807101de43e13b407300c837a169824d01bc03201b82467de406f00c806e35a814e108896101bc03200d85aa277837900dc03281d806e72689de00ca07601b9c9a00da1f6255a20a85184763068002078896215980b201c403700ca07600d8032882806e726a14601d9e3a088822e08c82520de407700c84762f48c1a25a8f8242d8c6624980d100dc03281d806e72681e200da01e851862e258845e07d8e260f7403700c8a1e81d806e726800285180362779de900dc0321828036880899600ca1be11b8886628406f00c89d200c800201d806e24580c287d819688289360344197287a43e44740c300c892a034407700c8062017a1f63b2a01d01bc03202b800207880f63bc90b601ba20a140846a) (ReplayFast.packedGroup 6 0x8281fe02e40af02880ae08180b10c6c2ae14d892a043431724b818d0c4c0060224033259803200a430f24b80290c2caee00a4237561801208d42df0b789d609ed77a004827900dc00e00d8029045c11635a401b00683ad0c1c01a0c742ff00683190bdc01a235426f006826d0b5c01a0b540df00680dd0bac01a1df42e700686a50b8c01a1db42df00686750b4c01a92942c700687290adc01a3ca42b300699a50a8c01a695429f0069a490a6c01a5cf42830069a5909ec01a698426b0069a6908dc01a58e420f006964907dc01a5c641ef0069975076c01a67a41d3006961906bc01a4db41a700696fd061c01a5ce4177006957d05cc01a5d2416f0069695056c01a5fb412300699f9045c5b608c41070b48106040850601d40ef0068a062d88a9a0baa9ae1bb405327e8051033d0c21308089013c36602c80a201d81a604a403b006972600499ed002c01a002803a07d400b00682c6006804e03381e203b812225d987200a800a0dc803a0048b4e0599a6e045a416591932e061830a531847a09783da1d582e5048c01a5dd801269740ef006875d033c01a61c802a013800e9288a1eab0a43e08387460c280ce6ad87a269740cf00688c627b81ee0daa15a22080ee5d1404f00682fd002c01a002815a5d19a522d3804e60688464c483aa0ba964654a9a5e059987200a81ae2b580e20c2a2b22b788c2298a366391916a0058181013c01a05697460e080ce54a804e1bb40cf006815a5d183826948a1eab0a43e59187466999a5e0a1814a072404f0069a522d38a062849a5e00a817a0139a65002c01a05b80129149a6e05c800a69480ce04883aa287981a7d6a16e0f396460068b560048e8e3a0a43e0ac9a65033c01a05b801269481729149a6e0788166033874e6978176606884617584e689c9d9e3a39d89033c01a05b8012694816600281729149a6e06780ce606833a05da2a66978e8e281a16d033c01a067816e0049a52002a45269b88464c481da5919a5e033897671f9c46271802a3a38a1285340cf0598f0641581d261fa722ab4802a06780ce2308aee2848f8690141772188611002c01a27a816e0049a52002987200a8b3a27baa521d19a5d002c01a27a817205b80120ea800a2ce89f22409a5d05cc01a05b8012694916a914817260682363509a5e0ef8122287817508dc01a05b8012694801a0048d4269789ee072d87200a4173006816e0049a520ea800a05c89f20724173006916a0eaa27205b801269481727648d56085ce4606041cb3509a5d05dc7c6030416f0069746056c01291480425e1414b27b836903bc286591404f05988622319056a4c4037039808900ac01a00a8c46642804d00ac01a0e080ee00a801200daac25c7a4a65608f725d540370138ef60e0805634f8035013c04e00a80125d740ef013802a004a4525d7404f010802b1f0801a05b9a46052a41692882ea03b99e6211835645a829e391a272064804e13d8cda0ad834e91f8029052c01a5cd816e68d8b4e6918c460ce815a2bdaac22d8951a05d89ea0528a820ef89762a1832238a84f905bc01a4e48f4a05b88560c580561d499e66648bfa1148fde31140ef0068e2e2d597360d19636056980a68da4a20ba8b4e546814a09e8976900a2ba1ec932a3cc99923a3900a21480ed061ce2e2d583461ed823689c8f320729009056c01a1d4973658d83828f0815905bc84a01583162fe8269056e4a668f414b0068759045c01a694981a54a987205d87522029a5d022c01a05b801205698a60229872627814a0bb811652a830e0b798a20a6809a62a861662b88de3479bc9014c286014415b006816e004814a61c815a02282ee04594aa0c38a06296415b0068159022c01a05b801205294aa02295c22bd98a261c989e2d8a416281979662983be202916a622414b006816e004814aab095c1052c01a05b8012628808a0bba4a25e5833a61c8a1e9348f2a62798ae90f8ac262a8286231991a432814a622408b006816e004987262798a262c8ef662989ee3d298ae022aac228795c2347a43e0a082a27b9408b006816e00498b238e82de085832202298a905bc01a5ae818605b96cd061c01a5ae818600696c261c96be0b78316015821616786da36583fe5b2408303080a224a818d01ec07a02081bd042c1be12380f5018c5620428555017c062017800109ace5209a403300c8981042c03204241d700c81d50b4c0321cb410700c810500ac03200a414300c814104fc03204f415300c81510adc0320ad421b00c82190b3c0321d042c300c87350aec0321a742af00c82ad0a9c032173429f00c86dd0a5c032106429300c83a509dc0320e3403f00c803d068c032068424b00c824909cc032171421f00c821d099c0321b2425f00c8559096c0320ae425300c865508fc0320ed423300c837908ac032194422300c9c3d085c03214a41fb00c992907dc032146405b00c805907cc032a3341ef00ca5d507ac0329cf41df00c8589072c0326c041c300c9de5)) (q (ReplayFast.packedGroup 6 0x2b58c5ea6880f900bcd5e0b3800e01e813a9e04027012802e00986160024027017803e0108026012a43e00c8ad602880e20bb82d203b803a01c89f207d8b4e059a2b2230a84209f80523c18f1a3cc82120c0a3fe067812600d40530128026028a43e00c80e22b5807207d8b4e03b803a059a2b2230a84209f805e00f9c7e95e8d0e01a80e22b5a2b223289f225da4820259042413905a21e800226a82aa134404b01c80a2017803e009804a01081f601481c9028c0ee00e8072017803e00987a200381f6028804a0a1814a0c28b61028c00e90f406f11e8015009c02600f805f38e801d009c02600caa0601b402701b80ee00e88fa01ca41601b802600d8e7e00a805e0ba9301009c06e01080ee009807200e80a20128a22047806e07d8b4e00a805e0c18491028c06e07d802e00a817a05683ba036404b5ca8012012400f287800d026c3c2003409727d82d9024c0020a9408f01d83c5021c00245a407700094c501cc1da004972101bc1d20049579017cc76056405b0a880125db404f1b8820d011c2b2004971500fc122004973100bc1ae004925100aeac2003402738a801f0008321005c272000c002005807a06083c63908e461898109005c00203f803e00581ea1f0808d005cd5e00f80021828016007987202b8029000c00201b401b31e851d000c02e33d8cfe000801600380d61f187ba61c80ee1f0802a00693a60dfa43e35780ce10f8025006c02a005801900fc01689c402f00087ba1f1801661c80ee1f0826200a801b003829a061801a09b87e20798099009c08a00285e20398095005c05e0098bea00b803e33d8d5e0118c9a31e802a11f82ba0978d86005a592016800208f853a01386361989cdd016c60a0164047009805e3548d5e00ba3ba0f083ce61c82b693480eeaa28a9630c804608b860a04481de04b81a1011c05e61ca3ba0f380260f082d2a508d5e93485ee00a808a00b824e01181460a281f9011c002054836603a80462318235013ddca771892a6f2402f017858201780268ee824208980ee354985e1ef802a08e804e30c8c7a022802e2a5807239181369a3878208a8106096825224a84727f2407315d8075013c0ee1ac985e8ee823a000805e0098c4e0ae854e0978d961ee87c60bd4027017a3ba01c824208e804e1ef80922ff876a02189061ac8025013e3ba01c823a090805e160896600a800201380be028892a71b852e70c40a31cca15d013c96600a800202880aa24d871a01340ab1c78001028c92624b8a5901cc07207a8a1e934808f0028e0a0504073617802a023800228780a28b88072075408f03f805d01cc0aa2498151017d85e02381be8ee802a8b8807201780b6182806f00082160b5405f249892e017824601b8001023c0b28ee823a00080f602382d603d862674640bf80d852e85940bb0b1801299340b304e828d02ac00202c80aa1489c5902cc0ca782852283c40af00389f627e80ee0e7829d01cc0ae02c807206340b709d80720d081c101bc06e0db837502cc0ae01c855285840af7639e0614f81b502ade026f69e0a259830d01acade03889f225d8c4e382808241d905e95e806a26a40a70f3800d027c6fa12040838e3938694c82f901fc8fa19e407702da681013e15a24ba16500dc1ee00496f900cca1200a402713886b9000c02600080329f4a43e009800200c8a121ef4033000802616080260138a1e000803290f861ea94a99e61c802a00d8b6201fa4d201d407f31e8c320c440772fa8cc615d813aaa28592064821a0fe843620e86e900dc082041822a00d892a141810d013e2720094003009a2722878d6e009804e03d800216a800601da61e022407704e817d013c00228780260138a1a159404f00ca61e18140032878002009802a013808e8b88082144838600d8075013c02a00982c20ab804e24d89920a5404f0b080020c6808100dc19624a807d009c0262878035009c0be00a804e009800202b805e020892a15081b5013c02606f80360278c0e06e804e00981be15980360938c9a045404f009a2e206f402700981de013a2e2013802a00980aa07580ba031892e029404f0138a1600d40ab357804d029c0b21438075013c0a6354802604f80aa02f802a02080c2116804e24a80c706d850e06540c3009829207740bf617803502ac02674981dd029c0260779d2600c4027009803628780a309385b635c402700d8bea00980a202c85320408d5e354856a09385c204a819e16b81ce034a43e61c88763a3826a0b78029009c1ca00d8026357824d009c02600d8d5e09581c624583ce0b481f1009c03635785ae16d85a60788082009892a062814e066847221d8a01009c0be04c80f200980a900dc00e087803608c81460a34037003821e029803607785a60b380cd00dc00e00d80c20298d5e0758a1200aa2e202e892e07f81b500dc00e02980c208785a63578a121318035030c0a202c85e6058816a06140bb028831603140af028854202c40a702b80ba030820202940bb) (ReplayFast.packedGroup 4 0x3b800e01a804a035800202188fa13680e22b5907641f80064118f1600ba48224f8ade31388c2a0dab1a020815605a8e0a0028db60188e21003c0ee00080421f0800a01d801e02381ca0158e3e008805a09e803a13690760019046014987a003403b1f0800a07280020108076015805a27e80ee09e80220238d960078e3e088819e06a80de905a46e013804602e82be0198036014800f0048089001d07231c8572365808d000c0020038b6d000c03e025809a029800202480d6003803a00187a201380de3dc806e014400737e800600a801601e8adaaca82d20b840971f08009024cd3601d800e35b407b1c88079009e452009407b01e8015021c04a27c8069001c0060bf407b00182e501cc006409406b0018299017c00606940530019781012c006061402f00187e100ac00605d401b0018171005c00605b401336e801a005400700a80122b7800203580760238b6211e825e005851e0928c7a30c808aa21826600b8005004c01200ac7b200f4013035801202387c201d81b20e88c0a0244013055801200a87c2974800900fc086009402b1f08119004c0ee00a803e905801100fea0600c8ac6021808e1218025004c0120ca815e0a0403b0278ab100dc0ea))) (q (q (ReplayFast.packedGroup 2 0x1d940071f081ca003800606780ee01a800206a8016905802a00680d601280860028dc601d801e023822238f8d9691b805e0af806600b801200d8089001c1ca003803a00a8006005801a03b806a0128002202803d001c0ee003806a012838201c8c6a8e1803200b8006136403b0728023) (ReplayFast.packedGroup 1 0x3d2800a2b4800e01280ee01a800200988560178dca004802a905801606a82ca1fe807d004c0063d2800a03b800e01a80020bc8022005819e)) (ReplayFast.packedGroup 0 0x728006))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z900:=zu 17 0 [21,25,1] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1117:=zl 21 0 [20,23,17,29,53] (by decide)
  have Z1120:=zl 21 0 [20,17,29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1332:=zl 25 0 [24,29,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1480:=zu 28 0 [30,20,12] (by decide)
  have Z1481:=zu 28 0 [30,20,60] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1598:=zl 30 0 [28,26,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1855:=zu 35 0 [39,43,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1958:=zu 37 0 [39,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2644:=zu 51 0 [49,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2753:=zu 53 0 [49,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3215:=zu 62 0 [63,60,30] (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3288:=zl 63 0 [62,61,55,47,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3551:=zb 23 5 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3594:=zb 28 3 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3608:=zb 30 1 (by decide)
  intro h16 h26 h64 h78 h87 h88 h90 h92 h102 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u112 (R u109 (zu 45 1 [44,47,61] (by decide)) 109) 112) 126)
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u48 := (R u112 (m.sepC 47 (by decide)) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s34238 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 30 3 (by decide)),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk1.1.1.1.1.2.1⟩,⟨(R u26 Z894 26),(zp true [41,59] [32] 0 1 (by decide)),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1588,(zp true [14,28,59] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,9,30] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z186,(zb 54 1 (by decide)),(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),Z186⟩,⟨Z1095,(zp true [7,28,35] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨bk107.1.1.2.1.2.2,(zp true [21,26,59] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u126 (R u120 Z2775 120) 126),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨Z366,(zp true [11,21] [32] 0 1 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),Z366⟩,⟨(R Z1227 u56 56),(zp true [11,26,35] [] 0 0 (by decide)),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u112 Z2080 112),(zp true [28,35,41] [] 0 0 (by decide)),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R u64 Z3065 64),(zp false [5,33,39] [] 0 0 (by decide)),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z588 u16 16),(zp true [21,26] [32] 0 1 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u26 Z1426 26),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨bk107.2.2.1.1.1,(zp false [5,29] [40] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3382,(zp false [9,29,57] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 35 1 (by decide)),(zp false [17,51,57] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z970,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z970,Z970⟩,⟨Z1611,(R (zp true [14,37,62] [] 0 0 (by decide)) u102 102),Z1611,Z1611⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,18,29] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 62 1 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),bk65.2.2.1.2.2.1⟩,⟨Z1111,(R (zp true [7,37,38] [] 0 0 (by decide)) u102 102),Z1111,Z1111⟩,⟨Z1862,(zp true [21,35,41] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨(R u120 (R u87 Z2823 87) 120),(zp false [5,17,30] [] 0 0 (by decide)),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z394,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),Z394,Z394⟩,⟨(R u26 Z1311 26),(zp true [11,31,41] [] 0 0 (by decide)),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2155,(zp true [31,35,59] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(zp true [26,28] [32] 0 1 (by decide)),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1487,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1487,Z1487⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨Z3456,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z3456,Z3456⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 39 4 (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),bk65.1.2.1.1.2.2⟩,⟨Z999,(zp true [7,14,31] [] 0 0 (by decide)),Z999,Z999⟩,⟨(R u64 Z1640 64),(zp true [19,26,28] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2663,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),Z2663,Z2663⟩⟩,⟨⟨Z285,(zp true [7,14] [16] 1 0 (by decide)),(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z285⟩,⟨Z1140,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z1140,Z1140⟩,⟨(R Z1939 u102 102),(zp true [26,28,38] [] 0 0 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨bk113.2.2.2.2.1.1,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u26 Z471 26),(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1327 26),(zp true [11,59,62] [] 0 0 (by decide)),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨bk43.1.2.2.1.2.1,(zp true [35,38,59] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u64 Z3213 64),(zp false [9,17,54] [] 0 0 (by decide)),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨Z724,(zp true [28,38] [32] 0 1 (by decide)),Z724,Z724⟩,⟨Z1507,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1507,Z1507⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3506,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(m.conC 4 (by decide)),(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),bk65.2.1.1.2.1.1⟩,⟨(R Z1038 u88 88),(zp true [7,21,31] [] 0 0 (by decide)),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1731,(zp true [19,35,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.2.2.1.1.2.1,(zp false [5,6,17] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u87 Z332 87),(R (zp true [7,37] [32] 0 1 (by decide)) u102 102),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),(R u87 Z332 87)⟩,⟨(R u87 Z1193 87),(zp true [11,19,31] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2018,(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),Z2018,Z2018⟩,⟨Z2999,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),Z2999,Z2999⟩⟩,⟨⟨bk43.1.1.2.1.1,(zp true [14,38] [32] 0 1 (by decide)),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨(R Z1407 u92 92),(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u102 102),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2242,(zp false [3,20] [40] 1 0 (by decide)),Z2242,Z2242⟩,⟨Z3320,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u112 Z812 112),(zp true [35,38] [32] 0 1 (by decide)),(R u112 Z812 112),(R u112 Z812 112)⟩,⟨Z1533,(zp true [14,21,41] [] 0 0 (by decide)),Z1533,Z1533⟩,⟨(R u113 Z2521 113),(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3564,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 31 1 (by decide)),(zp false [17,29,33] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z922,(zp true [7,11,14] [] 0 0 (by decide)),Z922,Z922⟩,⟨Z1599,(zp true [14,31,38] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨Z2575,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z2575,Z2575⟩⟩,⟨⟨Z191,(zb 59 0 (by decide)),(R (zp false [23,24,54] [] 0 0 (by decide)) u88 88),Z191⟩,⟨Z1099,(zp true [7,28,59] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1833,(R (zp true [21,28,37] [] 0 0 (by decide)) u102 102),Z1833,Z1833⟩,⟨Z2804,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),Z2804,Z2804⟩⟩,⟨⟨(R Z375 u16 16),(zp true [11,31] [32] 0 0 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),(R Z375 u16 16)⟩,⟨Z1280,(zp true [11,26,59] [] 0 0 (by decide)),Z1280,Z1280⟩,⟨(R u120 (R u112 Z2092 112) 120),(R (zp true [28,37,41] [] 0 0 (by decide)) u102 102),(R u120 (R u112 Z2092 112) 120),(R u120 (R u112 Z2092 112) 120)⟩,⟨(R Z3099 u128 128),(zp false [5,39,54] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z592,(zp true [21,31] [32] 0 1 (by decide)),Z592,Z592⟩,⟨Z1430,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1430,Z1430⟩,⟨bk45.2.1.1.1.1,(zp false [5,33] [40] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3395,(zp false [9,51,57] [] 0 0 (by decide)),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,(zb 36 5 (by decide)),(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),Z35⟩,⟨Z982,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z982,Z982⟩,⟨(R u87 Z1615 87),(zp true [14,41,59] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2636,(zp false [3,20,24] [] 0 0 (by decide)),Z2636,Z2636⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 63 0 (by decide)),(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),bk65.2.2.1.1.1⟩,⟨Z1115,(zp true [7,38,41] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1876,(R (zp true [21,37,41] [] 0 0 (by decide)) u102 102),Z1876,Z1876⟩,⟨(R u120 Z2867 120),(zp false [5,17,54] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z403 u88 88),(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u26 Z1315 26),(zp true [11,35,38] [] 0 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2178,(R (zp true [31,37,59] [] 0 0 (by decide)) u102 102),Z2178,Z2178⟩,⟨bk109.2.2.2.2.1,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [26,37] [16] 1 0 (by decide)) u102 102),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1491,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1491,Z1491⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [17,30] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3463,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 41 2 (by decide)),(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),bk65.1.2.2.1.1⟩,⟨Z1003,(zp true [7,14,41] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(zp true [19,28,41] [] 0 0 (by decide)),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u120 Z2671 120),(zp false [3,29,39] [] 0 0 (by decide)),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(zp true [7,21] [32] 0 1 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),(R (R Z297 u78 78) u102 102)⟩,⟨(R Z1144 u88 88),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1955,(zp true [26,31,35] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2942,(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z489,(R (zp true [13,62] [32] 0 0 (by decide)) u78 78),Z489,Z489⟩,⟨Z1360,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z1360,Z1360⟩,⟨(R u43 Z2225 43),(zp true [35,59,62] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3237,(zp false [9,20,24] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨(R Z749 u16 16),(zp true [31,35] [16] 1 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1514,(zp true [14,19,28] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3522,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z146,(zb 51 0 (by decide)),(zp false [20,29,33] [] 0 0 (by decide)),Z146⟩,⟨(R Z1063 u23 23),(zp true [7,21,41] [] 0 0 (by decide)),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1749,(zp true [19,38,41] [] 0 0 (by decide)),Z1749,Z1749⟩,⟨bk113.2.2.1.2.2.1,(zp false [5,9,17] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u87 Z340 87),(zp true [7,41] [32] 0 0 (by decide)),(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),(R u87 Z340 87)⟩,⟨(R (R u87 Z1197 87) u88 88),(zp true [11,19,62] [] 0 0 (by decide)),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2038,(zp true [26,38,59] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [14,59] [16] 1 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1411 u92 92),(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [3,27] [46] 0 0 (by decide)) u92 92),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3326,(zp false [9,24,54] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨(R u112 Z822 112),(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),(R u112 Z822 112),(R u112 Z822 112)⟩,⟨(R u126 Z1554 126),(zp true [14,26,31] [] 0 0 (by decide)),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,5,30] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3572,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 31 5 (by decide)),(zp false [17,29,57] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨(R Z933 u90 90),(zp true [7,11,28] [] 0 0 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u87 Z1603 87),(R (zp true [14,35,37] [] 0 0 (by decide)) u102 102),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 59 3 (by decide)),(R (R (zp false [23,27,33] [] 0 0 (by decide)) u88 88) u92 92),bk1.2.2.1.2.1.2⟩,⟨Z1103,(zp true [7,31,38] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1847,(zp true [21,31,35] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨(R (R Z2812 u23 23) u56 56),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨Z380,(zp true [11,38] [32] 0 1 (by decide)),Z380,Z380⟩,⟨(R Z1301 u90 90),(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [28,38,59] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (zp false [6,9,27] [] 0 0 (by decide)) u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z613,(R (zp true [21,37] [32] 0 1 (by decide)) u102 102),Z613,Z613⟩,⟨Z1466,(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u102 102),Z1466,Z1466⟩,⟨bk45.1.2.1.2.2.1,(zp false [9,17] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3434,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 37 3 (by decide)),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),bk1.1.2.1.2.1.1⟩,⟨Z991,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z991,Z991⟩,⟨Z1621,(zp true [19,21,28] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨(R Z2650 u56 56),(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z261,(zp true [7] [16,32] 1 0 (by decide)),(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),Z261⟩,⟨Z1126,(zp true [7,41,62] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨Z1885,(zp true [21,38,59] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R (R u120 Z2887 120) u128 128),(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u26 Z1319 26),(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R Z2203 u110 110),(zp true [31,38,62] [] 0 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u126 Z3191 126),(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R Z665 u78 78),(zp true [26,41] [32] 0 1 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1495,(R (R (zp true [13,37,38] [] 0 0 (by decide)) u78 78) u102 102),Z1495,Z1495⟩,⟨(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128)⟩,⟨Z3488,(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z87,(zb 42 0 (by decide)),(zp false [20,24,29] [] 0 0 (by decide)),Z87⟩,⟨Z1007,(zp true [7,19,26] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨Z2678,(zp false [3,30,39] [] 0 0 (by decide)),Z2678,Z2678⟩⟩,⟨⟨Z304,(zp true [7,28] [16] 1 0 (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),Z304⟩,⟨(R u87 Z1185 87),(zp true [11,14,26] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1964,(zp true [26,31,59] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R u26 Z2966 26),(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(zp true [14,21] [32] 0 1 (by decide)),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1382,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1382,Z1382⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R (R Z3261 u111 111) u128 128),(zp false [9,20,53] [] 0 0 (by decide)),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R Z772 u111 111),(zp true [31,38] [16] 1 0 (by decide)),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1519,(zp true [14,19,59] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk113.1.1.2.2.1,(zp false [24,53] [40] 1 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3545,(zp false [17,20,30] [] 0 0 (by decide)),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z159,(zb 51 4 (by decide)),(zp false [20,29,57] [] 0 0 (by decide)),Z159⟩,⟨(R Z1068 u23 23),(zp true [7,26,31] [] 0 0 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z1778 u102 102),(zp true [19,41,62] [] 0 0 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2734,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),Z2734,Z2734⟩⟩,⟨⟨Z353,(zp true [7,59] [32] 0 0 (by decide)),(zp false [29,30,33] [] 0 0 (by decide)),Z353⟩,⟨Z1213,(zp true [11,21,35] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨(R Z2047 u111 111),(zp true [26,59,62] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨bk107.2.2.2.1.1,(zp false [5,29,39] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [14,62] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u26 Z1416 26),(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk107.2.1.2.1.2.1,(zp false [5,9] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3351,(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [37,62] [16] 0 0 (by decide)) u102 102),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1573,(zp true [14,26,41] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,5,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3579,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 33 2 (by decide)),(zp false [17,33,51] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨(R Z959 u23 23),(zp true [7,11,38] [] 0 0 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u87 Z1607 87),(zp true [14,35,62] [] 0 0 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨bk113.2.1.2.1.1,(zp false [3,17,51] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(m.conC 1 (by decide)),(R (R (zp false [23,27,54] [] 0 0 (by decide)) u88 88) u92 92),bk65.2.2.1.2.1.2⟩,⟨Z1107,(R (zp true [7,35,37] [] 0 0 (by decide)) u102 102),Z1107,Z1107⟩,⟨Z1855,(zp true [21,31,59] [] 0 0 (by decide)),Z1855,Z1855⟩,⟨(R u120 Z2819 120),(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z386,(zp true [11,62] [32] 0 1 (by decide)),Z386,Z386⟩,⟨Z1306,(zp true [11,28,62] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [28,59,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk45.2.2.1.2.2.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩,⟨⟨(R Z617 u92 92),(zp true [21,41] [32] 0 1 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1477,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1477,Z1477⟩,⟨bk109.1.2.2.1.1,(zp false [9,29] [40] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3451,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z3451,Z3451⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 38 1 (by decide)),(zp false [18,29,39] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z995,(zp true [7,14,19] [] 0 0 (by decide)),Z995,Z995⟩,⟨(R u64 Z1632 64),(zp true [19,21,38] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R Z2654 u56 56),(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z267,(zp true [7,11] [32] 0 1 (by decide)),(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),Z267⟩,⟨Z1130,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z1130,Z1130⟩,⟨Z1890,(zp true [21,59,62] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(zp false [5,20,51] [] 0 0 (by decide)),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [13,38] [16] 1 0 (by decide)) u78 78),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u26 Z1323 26),(zp true [11,38,59] [] 0 0 (by decide)),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨bk43.1.2.2.2.2.2,(R (zp true [35,37,41] [] 0 0 (by decide)) u102 102),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R (R u126 (R Z3207 u110 110) 126) u128 128),(zp false [9,17,30] [] 0 0 (by decide)),(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩⟩,⟨⟨(R Z694 u16 16),(zp true [28,31] [32] 0 1 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1500,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1500,Z1500⟩,⟨(R (R u112 (R Z2486 u111 111) 112) u128 128),(zp false [20,33] [40] 1 0 (by decide)),(R (R u112 (R Z2486 u111 111) 112) u128 128),(R (R u112 (R Z2486 u111 111) 112) u128 128)⟩,⟨Z3496,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 44 0 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1025,(zp true [7,19,41] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [19,31,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.2.2.1.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z318,(zp true [7,31] [32] 0 0 (by decide)),(zp false [24,53,57] [] 0 0 (by decide)),Z318⟩,⟨(R u87 Z1189 87),(zp true [11,14,59] [] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1996,(zp true [26,35,41] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R u126 Z2984 126),(zp false [5,24,51] [] 0 0 (by decide)),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(zp true [14,31] [32] 0 1 (by decide)),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨Z1397,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),Z1397,Z1397⟩,⟨bk107.1.2.1.2.2.2,(zp true [38,41,62] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u64 (R (R (R Z3290 u48 48) u56 56) u62 62) 64),(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),(R u64 (R (R (R Z3290 u48 48) u56 56) u62 62) 64),(R u64 (R (R (R Z3290 u48 48) u56 56) u62 62) 64)⟩⟩,⟨⟨(R Z776 u111 111),(zp true [31,59] [32] 0 1 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u26 Z1525 26),(zp true [14,21,31] [] 0 0 (by decide)),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,5,9] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3551,(zp false [17,20,54] [] 0 0 (by decide)),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z163,(zb 53 2 (by decide)),(zp false [20,39,51] [] 0 0 (by decide)),Z163⟩,⟨Z1077,(zp true [7,26,41] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨(R Z1782 u102 102),(zp true [21,26,35] [] 0 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R Z2757 u56 56),(zp false [5,9,39] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z359,(zp true [7,62] [32] 0 1 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),Z359⟩,⟨(R (R Z1223 u23 23) u56 56),(zp true [11,21,59] [] 0 0 (by decide)),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2053,(zp true [28,31,41] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨bk107.2.2.1.2.2.1,(zp false [5,29,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z568,(zp true [19,31] [32] 0 1 (by decide)),Z568,Z568⟩,⟨Z1422,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z1422,Z1422⟩,⟨(R u112 bk107.2.1.2.2.2.2 112),(zp false [5,20] [40] 1 0 (by decide)),(R u112 bk107.2.1.2.2.2.2 112),(R u112 bk107.2.1.2.2.2.2 112)⟩,⟨Z3359,(R (zp false [9,27,54] [] 0 0 (by decide)) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [38,59] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1579,(zp true [14,28,35] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,9,17] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3594,(zp false [17,24,54] [] 0 0 (by decide)),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 30 5 (by decide)),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk1.1.1.2.1.2.1⟩,⟨(R u26 Z900 26),(zp true [41,62] [32] 0 1 (by decide)),(R u26 Z900 26),(R u26 Z900 26)⟩,⟨Z1591,(zp true [14,28,62] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk113.2.1.1.1.1,(zp false [3,9,39] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z188,(m.conC 3 (by decide)),(R (zp false [23,24,30] [] 0 0 (by decide)) u88 88),Z188⟩,⟨Z1096,(R (zp true [7,28,37] [] 0 0 (by decide)) u102 102),Z1096,Z1096⟩,⟨bk107.1.1.2.2.1.2,(zp true [21,26,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u126 Z2778 126),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z369,(zp true [11,26] [32] 0 1 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),Z369⟩,⟨Z1254,(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),Z1254,Z1254⟩,⟨(R u120 (R u112 Z2083 112) 120),(zp true [28,35,59] [] 0 0 (by decide)),(R u120 (R u112 Z2083 112) 120),(R u120 (R u112 Z2083 112) 120)⟩,⟨Z3067,(zp false [5,33,53] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨Z589,(zp true [21,31] [16] 0 0 (by decide)),Z589,Z589⟩,⟨(R u26 Z1427 26),(R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u102 102),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk45.1.2.2.2.2.2,(zp false [5,29] [40] 1 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3392,(zp false [9,30,53] [] 0 0 (by decide)),Z3392,Z3392⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 35 2 (by decide)),(zp false [17,53,54] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨(R u87 Z979 87),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u87 Z1612 87),(zp true [14,38,41] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 62 3 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),bk65.2.2.1.2.2.2⟩,⟨Z1112,(R (zp true [7,37,41] [] 0 0 (by decide)) u102 102),Z1112,Z1112⟩,⟨Z1863,(zp true [21,35,59] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2827,(zp false [5,17,39] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z397,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),Z397,Z397⟩,⟨(R u26 Z1312 26),(zp true [11,31,59] [] 0 0 (by decide)),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2175,(zp true [31,35,62] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [26,31] [32] 0 1 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1488,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1488,Z1488⟩,⟨bk45.2.1.2.2.1,(zp false [17,24] [40] 1 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3458,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 39 5 (by decide)),(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),bk65.1.2.1.2.1.1⟩,⟨Z1000,(zp true [7,14,35] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨(R u64 Z1643 64),(zp true [19,26,62] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u120 Z2665 120),(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R Z294 u78 78),(zp true [7,14] [32] 0 0 (by decide)),(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),(R Z294 u78 78)⟩,⟨Z1141,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u78 78) u102 102),Z1141,Z1141⟩,⟨Z1944,(zp true [26,28,41] [] 0 0 (by decide)),Z1944,Z1944⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z472,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),Z472,Z472⟩,⟨(R u26 Z1330 26),(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨bk43.1.2.2.1.1,(zp true [35,38,62] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨(R u64 Z3215 64),(zp false [9,17,57] [] 0 0 (by decide)),(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩,⟨⟨(R Z746 u16 16),(zp true [28,41] [32] 0 1 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1509,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1509,Z1509⟩,⟨(R u49 Z2505 49),(R (R (zp false [23,27] [40] 0 0 (by decide)) u88 88) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3517,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(m.conC 10 (by decide)),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),bk65.2.1.1.2.1.2⟩,⟨(R (R Z1040 u88 88) u92 92),(zp true [7,21,35] [] 0 0 (by decide)),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1742,(R (zp true [19,37,41] [] 0 0 (by decide)) u102 102),Z1742,Z1742⟩,⟨bk113.2.2.1.1.1,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u87 Z334 87),(zp true [7,38] [32] 0 1 (by decide)),(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),(R u87 Z334 87)⟩,⟨(R u87 Z1194 87),(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2020,(R (zp true [26,37,59] [] 0 0 (by decide)) u102 102),Z2020,Z2020⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(zp true [14,41] [16] 1 0 (by decide)),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨(R Z1408 u92 92),(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3321,(zp false [9,24,29] [] 0 0 (by decide)),Z3321,Z3321⟩⟩,⟨⟨(R u112 Z813 112),(zp true [35,41] [32] 0 1 (by decide)),(R u112 Z813 112),(R u112 Z813 112)⟩,⟨(R u26 Z1536 26),(zp true [14,21,59] [] 0 0 (by decide)),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨Z2522,(zp false [3,5,24] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3566,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 31 2 (by decide)),(zp false [17,29,39] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R Z930 u90 90),(zp true [7,11,19] [] 0 0 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u87 Z1600 87),(zp true [14,31,41] [] 0 0 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z192,(zb 59 1 (by decide)),(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),Z192⟩,⟨Z1100,(zp true [7,28,62] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1837,(zp true [21,28,38] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨(R (R Z2809 u23 23) u56 56),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R Z377 u16 16),(zp true [11,31] [32] 0 1 (by decide)),(zp false [30,51,57] [] 0 0 (by decide)),(R Z377 u16 16)⟩,⟨Z1292,(zp true [11,26,62] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨(R u112 Z2093 112),(R (zp true [28,37,59] [] 0 0 (by decide)) u102 102),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨(R (R Z3100 u92 92) u128 128),(zp false [5,51,53] [] 0 0 (by decide)),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z602,(zp true [21,35] [16] 1 0 (by decide)),Z602,Z602⟩,⟨Z1431,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1431,Z1431⟩,⟨bk45.1.2.2.1.2.2,(zp false [5,53] [40] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3399,(zp false [9,53,57] [] 0 0 (by decide)),Z3399,Z3399⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 37 0 (by decide)),(zp false [18,20,29] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z986,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z986,Z986⟩,⟨(R u87 Z1616 87),(zp true [14,41,62] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2642,(zp false [3,20,29] [] 0 0 (by decide)),Z2642,Z2642⟩⟩,⟨⟨Z247,(zb 63 1 (by decide)),(R (zp false [23,30,57] [] 0 0 (by decide)) u88 88),Z247⟩,⟨Z1116,(zp true [7,38,59] [] 0 0 (by decide)),Z1116,Z1116⟩,⟨Z1879,(R (zp true [21,37,59] [] 0 0 (by decide)) u102 102),Z1879,Z1879⟩,⟨(R u120 Z2869 120),(zp false [5,17,57] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z405 u88 88),(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u26 Z1316 26),(zp true [11,35,41] [] 0 0 (by decide)),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2179,(R (zp true [31,37,62] [] 0 0 (by decide)) u102 102),Z2179,Z2179⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1492,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1492,Z1492⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [17,53] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3464,(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 41 3 (by decide)),(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),bk65.1.2.2.1.2.2⟩,⟨Z1004,(zp true [7,14,59] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨(R (R Z1674 u92 92) u128 128),(zp true [19,28,59] [] 0 0 (by decide)),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u120 Z2672 120),(zp false [3,29,51] [] 0 0 (by decide)),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zp true [7,26] [16] 1 0 (by decide)),(zp false [24,29,53] [] 0 0 (by decide)),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1145 u88 88),(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1956,(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),Z1956,Z1956⟩,⟨Z2946,(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z500,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z500,Z500⟩,⟨Z1365,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1365,Z1365⟩,⟨bk107.1.2.2.2.2.1,(R (zp true [37,38,41] [] 0 0 (by decide)) u102 102),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3255,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z3255,Z3255⟩⟩,⟨⟨Z750,(zp true [31,35] [32] 0 1 (by decide)),Z750,Z750⟩,⟨Z1515,(zp true [14,19,31] [] 0 0 (by decide)),Z1515,Z1515⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [23,30] [40] 1 0 (by decide)) u88 88),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3524,(zp false [17,20,24] [] 0 0 (by decide)),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z152,(zb 51 1 (by decide)),(zp false [20,29,39] [] 0 0 (by decide)),Z152⟩,⟨(R Z1064 u23 23),(zp true [7,21,59] [] 0 0 (by decide)),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1754,(zp true [19,38,59] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.2.1.2.2.2.2,(zp false [5,9,20] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u87 Z343 87),(zp true [7,41] [32] 0 1 (by decide)),(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),(R u87 Z343 87)⟩,⟨(R (R u87 Z1198 87) u88 88),(zp true [11,21,26] [] 0 0 (by decide)),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R Z2043 u111 111),(zp true [26,38,62] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [14,59] [32] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1412,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1412,Z1412⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,30] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3327,(zp false [9,24,57] [] 0 0 (by decide)),Z3327,Z3327⟩⟩,⟨⟨(R u112 Z823 112),(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),(R u112 Z823 112),(R u112 Z823 112)⟩,⟨(R u126 Z1560 126),(zp true [14,26,35] [] 0 0 (by decide)),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨bk49.1.2.1.2.1,(zp false [3,5,33] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3574,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.conC 11 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R Z934 u90 90),(zp true [7,11,31] [] 0 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1604,(zp true [14,35,38] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk49.2.1.1.1.1,(zp false [3,17,29] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 59 4 (by decide)),(R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92),bk1.2.2.1.1.2.2⟩,⟨Z1104,(zp true [7,31,41] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1849,(R (zp true [21,31,37] [] 0 0 (by decide)) u102 102),Z1849,Z1849⟩,⟨(R u120 Z2815 120),(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z381,(zp true [11,41] [16] 1 0 (by decide)),Z381,Z381⟩,⟨(R Z1302 u90 90),(zp true [11,28,38] [] 0 0 (by decide)),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(zp true [28,38,62] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z614 u92 92),(zp true [21,38] [16] 1 0 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1467,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Z1467,Z1467⟩,⟨bk45.1.2.1.2.1,(zp false [9,17] [46] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3436,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z3436,Z3436⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 37 4 (by decide)),(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),bk1.1.2.2.1.2.1⟩,⟨Z992,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨Z1625,(zp true [19,21,31] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R Z2651 u56 56),(R (zp false [3,23,33] [] 0 0 (by decide)) u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z262,(zp true [31] [16,32] 0 1 (by decide)),(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),Z262⟩,⟨Z1127,(zp true [7,59,62] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨Z1886,(zp true [21,38,62] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(zp false [5,20,29] [] 0 0 (by decide)),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),bk1.2.2.2.1.2.1,bk1.2.2.2.1.2.1⟩,⟨(R u26 Z1320 26),(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R Z2204 u110 110),(zp true [31,41,59] [] 0 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u126 Z3193 126),(zp false [9,17,24] [] 0 0 (by decide)),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨Z688,(zp true [26,59] [32] 0 1 (by decide)),Z688,Z688⟩,⟨Z1497,(R (R (zp true [13,37,41] [] 0 0 (by decide)) u78 78) u102 102),Z1497,Z1497⟩,⟨(R u112 (R (R Z2483 u110 110) u111 111) 112),(zp false [20,24] [40] 1 0 (by decide)),(R u112 (R (R Z2483 u110 110) u111 111) 112),(R u112 (R (R Z2483 u110 110) u111 111) 112)⟩,⟨Z3489,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,(zb 42 2 (by decide)),(zp false [20,24,30] [] 0 0 (by decide)),Z88⟩,⟨Z1008,(zp true [7,19,28] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1678,(zp true [19,31,38] [] 0 0 (by decide)),Z1678,Z1678⟩,⟨bk49.2.2.1.1.2.2,(zp false [3,33,39] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z307,(zp true [7,28] [32] 0 1 (by decide)),(zp false [24,51,53] [] 0 0 (by decide)),Z307⟩,⟨(R u87 Z1186 87),(zp true [11,14,28] [] 0 0 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1965,(zp true [26,31,62] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨(R u126 Z2973 126),(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(zp true [14,28] [32] 0 1 (by decide)),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1383,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1383,Z1383⟩,⟨bk107.1.2.2.1.2.1,(R (zp true [37,41,62] [] 0 0 (by decide)) u102 102),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R (R Z3262 u111 111) u128 128),(zp false [9,20,57] [] 0 0 (by decide)),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨(R Z773 u111 111),(zp true [31,38] [32] 0 1 (by decide)),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u26 Z1520 26),(zp true [14,19,62] [] 0 0 (by decide)),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [27,29] [40] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3546,(zp false [17,20,39] [] 0 0 (by decide)),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z160,(zb 51 5 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),Z160⟩,⟨(R u87 Z1070 87),(zp true [7,26,35] [] 0 0 (by decide)),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R Z1779 u102 102),(zp true [19,59,62] [] 0 0 (by decide)),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2744,(zp false [5,9,29] [] 0 0 (by decide)),Z2744,Z2744⟩⟩,⟨⟨Z354,(zp true [7,59] [32] 0 1 (by decide)),(zp false [29,30,39] [] 0 0 (by decide)),Z354⟩,⟨Z1215,(R (zp true [11,21,37] [] 0 0 (by decide)) u102 102),Z1215,Z1215⟩,⟨(R Z2048 u111 111),(zp true [28,31,35] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨bk107.2.2.1.2.2.2,(zp false [5,29,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [19,21] [16] 1 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u26 Z1417 26),(R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u102 102),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [5,15] [40] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3352,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [37,62] [32] 0 0 (by decide)) u102 102),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1575,(zp true [14,26,59] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3589,(zp false [17,24,29] [] 0 0 (by decide)),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 33 5 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨(R u87 Z967 87),(zp true [7,11,41] [] 0 0 (by decide)),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1608,(R (zp true [14,37,38] [] 0 0 (by decide)) u102 102),Z1608,Z1608⟩,⟨bk113.2.1.1.2.2.1,(zp false [3,17,53] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(m.conC 7 (by decide)),(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),bk65.2.2.1.1.2.1⟩,⟨Z1108,(zp true [7,35,41] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1856,(zp true [21,31,62] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨(R u120 (R u87 Z2820 87) 120),(zp false [5,17,24] [] 0 0 (by decide)),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z388,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),Z388,Z388⟩,⟨(R u26 Z1308 26),(zp true [11,31,35] [] 0 0 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk45.2.2.1.2.2.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩,⟨⟨Z618,(zp true [21,59] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1480,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z1480,Z1480⟩,⟨bk109.1.2.1.2.1,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3452,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 38 2 (by decide)),(zp false [18,29,53] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z996,(zp true [7,14,21] [] 0 0 (by decide)),Z996,Z996⟩,⟨(R u64 Z1634 64),(zp true [19,21,41] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u120 Z2659 120),(zp false [3,24,39] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z269,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),Z269⟩,⟨Z1131,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z1131,Z1131⟩,⟨bk45.1.1.2.2.1,(zp true [26,28,31] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(zp false [5,20,53] [] 0 0 (by decide)),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u26 Z1324 26),(zp true [11,38,62] [] 0 0 (by decide)),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [35,37,59] [] 0 0 (by decide)) u102 102),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R (R u126 (R Z3208 u110 110) 126) u128 128),(zp false [9,17,33] [] 0 0 (by decide)),(R (R u126 (R Z3208 u110 110) 126) u128 128),(R (R u126 (R Z3208 u110 110) 126) u128 128)⟩⟩,⟨⟨(R Z695 u16 16),(zp true [28,35] [32] 0 1 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1501,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1501,Z1501⟩,⟨bk49.1.1.1.1.2.2,(zp false [20,51] [40] 1 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3498,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 44 1 (by decide)),(zp false [20,24,57] [] 0 0 (by decide)),bk1.2.1.1.1.2.2⟩,⟨Z1031,(zp true [7,19,62] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.2.1.2.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R Z321 u23 23),(zp true [7,31] [32] 0 1 (by decide)),(zp false [24,54,57] [] 0 0 (by decide)),(R Z321 u23 23)⟩,⟨(R u87 Z1190 87),(zp true [11,14,62] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2006,(zp true [26,35,59] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2986,(zp false [5,24,53] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [14,35] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1401,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1401,Z1401⟩,⟨bk107.1.2.1.2.2.1,(zp true [38,59,62] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3317,(R (zp false [9,23,30] [] 0 0 (by decide)) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z809,(zp true [31,62] [16] 1 0 (by decide)),Z809,Z809⟩,⟨Z1527,(zp true [14,21,35] [] 0 0 (by decide)),Z1527,Z1527⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3555,(zp false [17,20,57] [] 0 0 (by decide)),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z164,(zb 53 3 (by decide)),(zp false [20,51,57] [] 0 0 (by decide)),Z164⟩,⟨(R u87 Z1082 87),(zp true [7,26,59] [] 0 0 (by decide)),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1784,(R (zp true [21,26,37] [] 0 0 (by decide)) u102 102),Z1784,Z1784⟩,⟨(R u126 (R u120 Z2762 120) 126),(zp false [5,9,53] [] 0 0 (by decide)),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z360,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(zp false [29,33,53] [] 0 0 (by decide)),Z360⟩,⟨(R (R Z1224 u23 23) u56 56),(zp true [11,21,62] [] 0 0 (by decide)),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2056,(zp true [28,31,59] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨Z3047,(zp false [5,30,53] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨Z579,(zp true [19,62] [16] 1 0 (by decide)),Z579,Z579⟩,⟨Z1423,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z1423,Z1423⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,⟨Z3372,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [38,62] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1582,(R (zp true [14,28,37] [] 0 0 (by decide)) u102 102),Z1582,Z1582⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [3,9,23] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3595,(zp false [17,24,57] [] 0 0 (by decide)),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(m.conC 5 (by decide)),(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),bk1.1.1.2.1.2.2⟩,⟨Z906,(zp true [59,62] [32] 0 1 (by decide)),Z906,Z906⟩,⟨(R Z1597 u23 23),(zp true [14,31,35] [] 0 0 (by decide)),(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z189,(m.conC 9 (by decide)),(R (zp false [23,24,51] [] 0 0 (by decide)) u88 88),Z189⟩,⟨Z1097,(zp true [7,28,38] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨bk107.1.1.2.2.2.2,(zp true [21,28,31] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2787,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z372,(zp true [11,28] [32] 0 1 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),Z372⟩,⟨(R u26 Z1255 26),(zp true [11,26,38] [] 0 0 (by decide)),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u112 Z2084 112),(zp true [28,35,62] [] 0 0 (by decide)),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨(R u64 Z3070 64),(zp false [5,39,51] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z590 u16 16),(zp true [21,31] [16] 1 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u26 Z1428 26),(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk45.1.2.2.2.2.1,(zp false [5,29] [46] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3393,(zp false [9,30,57] [] 0 0 (by decide)),Z3393,Z3393⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 35 3 (by decide)),(zp false [17,53,57] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨(R u87 Z980 87),(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u87 Z1613 87),(zp true [14,38,59] [] 0 0 (by decide)),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2626,(zp false [3,18,51] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 62 4 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),bk65.2.2.2.1.1⟩,⟨Z1113,(R (zp true [7,37,59] [] 0 0 (by decide)) u102 102),Z1113,Z1113⟩,⟨Z1870,(zp true [21,35,62] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨(R u87 Z2828 87),(zp false [5,17,51] [] 0 0 (by decide)),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z400 u88 88),(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1313 26),(zp true [11,31,62] [] 0 0 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2176,(R (zp true [31,37,38] [] 0 0 (by decide)) u102 102),Z2176,Z2176⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [26,35] [16] 1 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1489,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1489,Z1489⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3460,(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 41 0 (by decide)),(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),bk65.1.2.2.1.2.1⟩,⟨Z1001,(R (zp true [7,14,37] [] 0 0 (by decide)) u102 102),Z1001,Z1001⟩,⟨(R Z1646 u16 16),(zp true [19,28,31] [] 0 0 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u120 Z2667 120),(zp false [3,29,30] [] 0 0 (by decide)),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(zp true [7,14] [32] 0 1 (by decide)),(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1142 u88 88),(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1949,(zp true [26,28,59] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u26 Z475 26),(R (zp true [13,62] [16] 0 0 (by decide)) u78 78),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1332 26),(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨bk43.1.2.1.2.2.1,(zp true [35,41,59] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u64 Z3216 64),(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z747 u16 16),(zp true [28,59] [32] 0 1 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1510,(zp true [14,19,21] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk113.1.1.1.2.1,(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3519,(zp false [17,18,29] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 48 4 (by decide)),(R (zp false [20,27,54] [] 0 0 (by decide)) u92 92),bk65.2.1.1.1.2.2⟩,⟨(R (R Z1041 u88 88) u92 92),(R (zp true [7,21,37] [] 0 0 (by decide)) u102 102),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1743,(R (zp true [19,37,59] [] 0 0 (by decide)) u102 102),Z1743,Z1743⟩,⟨bk113.2.2.2.1.1,(zp false [5,6,29] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z335,(zp true [7,41] [16] 0 0 (by decide)),(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),Z335⟩,⟨(R (R u87 Z1195 87) u88 88),(zp true [11,19,41] [] 0 0 (by decide)),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2021,(R (zp true [26,37,62] [] 0 0 (by decide)) u102 102),Z2021,Z2021⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [14,41] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1409 u92 92),(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [3,23] [46] 0 0 (by decide)) u88 88),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3322,(zp false [9,24,30] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨Z820,(zp true [35,59] [32] 0 1 (by decide)),Z820,Z820⟩,⟨Z1547,(zp true [14,21,62] [] 0 0 (by decide)),Z1547,Z1547⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3569,(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 31 3 (by decide)),(zp false [17,29,51] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R Z931 u90 90),(zp true [7,11,21] [] 0 0 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1601,(zp true [14,31,59] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,17,18] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z193,(zb 59 2 (by decide)),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),Z193⟩,⟨Z1101,(zp true [7,31,35] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1840,(zp true [21,28,59] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨(R (R Z2810 u23 23) u56 56),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R Z378 u16 16),(zp true [11,35] [32] 0 1 (by decide)),(zp false [30,53,57] [] 0 0 (by decide)),(R Z378 u16 16)⟩,⟨Z1293,(zp true [11,28,31] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨(R u120 Z2094 120),(R (zp true [28,37,62] [] 0 0 (by decide)) u102 102),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R (R Z3101 u92 92) u128 128),(zp false [5,51,57] [] 0 0 (by decide)),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z604,(zp true [21,35] [32] 0 1 (by decide)),Z604,Z604⟩,⟨Z1432,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z1432,Z1432⟩,⟨bk45.1.2.2.1.1,(zp false [5,57] [40] 1 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3432,(zp false [9,54,57] [] 0 0 (by decide)),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 37 1 (by decide)),(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk1.1.2.1.2.2.1⟩,⟨Z989,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z989,Z989⟩,⟨Z1617,(zp true [14,59,62] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨Z2644,(zp false [3,20,39] [] 0 0 (by decide)),Z2644,Z2644⟩⟩,⟨⟨Z256,(zb 63 3 (by decide)),(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),Z256⟩,⟨Z1117,(zp true [7,38,62] [] 0 0 (by decide)),Z1117,Z1117⟩,⟨Z1882,(R (zp true [21,37,62] [] 0 0 (by decide)) u102 102),Z1882,Z1882⟩,⟨(R u120 Z2872 120),(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z406,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),Z406,Z406⟩,⟨(R u26 Z1317 26),(zp true [11,35,59] [] 0 0 (by decide)),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2201,(zp true [31,38,41] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨bk109.2.2.1.2.1,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [26,38] [16] 1 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1493,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1493,Z1493⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [17,54] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3465,(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 41 4 (by decide)),(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),bk65.1.2.2.2.1.1⟩,⟨Z1005,(zp true [7,14,62] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨(R (R Z1675 u88 88) u128 128),(zp true [19,28,62] [] 0 0 (by decide)),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u120 Z2673 120),(zp false [3,29,53] [] 0 0 (by decide)),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(zp true [7,26] [32] 0 0 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),(R (R Z299 u78 78) u102 102)⟩,⟨Z1146,(zp true [11,14,19] [] 0 0 (by decide)),Z1146,Z1146⟩,⟨Z1958,(zp true [26,31,38] [] 0 0 (by decide)),Z1958,Z1958⟩,⟨(R u26 Z2956 26),(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(zp true [14,19] [32] 0 1 (by decide)),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1371,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1371,Z1371⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [37,38,59] [] 0 0 (by decide)) u102 102),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R (R Z3258 u111 111) u128 128),(zp false [9,20,29] [] 0 0 (by decide)),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z753,(R (zp true [31,37] [16] 1 0 (by decide)) u102 102),Z753,Z753⟩,⟨Z1516,(R (zp true [14,19,37] [] 0 0 (by decide)) u102 102),Z1516,Z1516⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [23,57] [40] 1 0 (by decide)) u88 88),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3525,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z156,(zb 51 2 (by decide)),(zp false [20,29,51] [] 0 0 (by decide)),Z156⟩,⟨(R Z1065 u23 23),(zp true [7,21,62] [] 0 0 (by decide)),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1755,(zp true [19,38,62] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u87 Z346 87),(zp true [7,59] [16] 0 0 (by decide)),(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),(R u87 Z346 87)⟩,⟨(R (R u87 Z1199 87) u88 88),(zp true [11,21,28] [] 0 0 (by decide)),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R Z2044 u111 111),(zp true [26,41,59] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨bk107.2.2.2.1.2.2,(zp false [5,29,30] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [14,59] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u26 Z1414 26),(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk43.2.2.1.1.1,(zp false [3,39] [40] 1 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3328,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R Z824 u78 78),(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R Z1566 u78 78) u90 90),(R (zp true [14,26,37] [] 0 0 (by decide)) u102 102),(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,⟨bk49.1.2.2.2.1,(zp false [3,5,39] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3575,(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 33 0 (by decide)),(zp false [17,30,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨(R Z957 u23 23),(zp true [7,11,35] [] 0 0 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1605,(zp true [14,35,41] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk113.2.1.2.2.1,(zp false [3,17,33] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 59 5 (by decide)),(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),bk1.2.2.1.2.2.2⟩,⟨Z1105,(zp true [7,31,59] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1850,(zp true [21,31,38] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨(R u120 (R u87 Z2817 87) 120),(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z383,(zp true [11,41] [32] 0 1 (by decide)),Z383,Z383⟩,⟨(R Z1304 u90 90),(zp true [11,28,41] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp true [28,41,59] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z3105,(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R Z615 u92 92),(zp true [21,38] [32] 0 1 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1468,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1468,Z1468⟩,⟨bk45.2.1.1.2.2.2,(zp false [9,20] [40] 1 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3437,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 37 5 (by decide)),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.2.2⟩,⟨Z993,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨(R u64 Z1629 64),(zp true [19,21,35] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2652,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),Z2652,Z2652⟩⟩,⟨⟨Z263,(zp true [59] [16,32] 0 1 (by decide)),(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),Z263⟩,⟨Z1128,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z1128,Z1128⟩,⟨Z1888,(zp true [21,41,59] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R u120 (R Z2889 u88 88) 120),(zp false [5,20,30] [] 0 0 (by decide)),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(R (R (zp true [13,37] [16] 1 0 (by decide)) u78 78) u102 102),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨(R u26 Z1321 26),(R (zp true [11,37,62] [] 0 0 (by decide)) u102 102),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2205,(zp true [31,41,62] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨(R u126 Z3202 126),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z692 u16 16),(zp true [26,62] [32] 0 1 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1498,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),Z1498,Z1498⟩,⟨(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128)⟩,⟨Z3491,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),Z3491,Z3491⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 42 3 (by decide)),(zp false [20,24,33] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1018,(zp true [7,19,31] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [19,31,41] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,33,51] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z309,(zp true [7,31] [16] 0 0 (by decide)),(zp false [24,51,57] [] 0 0 (by decide)),Z309⟩,⟨(R u87 Z1187 87),(zp true [11,14,31] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1967,(R (zp true [26,35,37] [] 0 0 (by decide)) u102 102),Z1967,Z1967⟩,⟨(R u126 Z2978 126),(zp false [5,24,29] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(zp true [14,31] [16] 0 0 (by decide)),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1384,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1384,Z1384⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [37,59,62] [] 0 0 (by decide)) u102 102),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u64 Z3271 64),(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R Z774 u111 111),(zp true [31,41] [32] 0 1 (by decide)),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1522,(zp true [14,21,26] [] 0 0 (by decide)),Z1522,Z1522⟩,⟨bk113.1.1.2.1.1,(zp false [29,30] [40] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3547,(zp false [17,20,51] [] 0 0 (by decide)),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z161,(zb 53 0 (by decide)),(zp false [20,30,57] [] 0 0 (by decide)),Z161⟩,⟨(R u87 Z1072 87),(R (zp true [7,26,37] [] 0 0 (by decide)) u102 102),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z1780 u102 102),(zp true [21,26,28] [] 0 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2753,(zp false [5,9,30] [] 0 0 (by decide)),Z2753,Z2753⟩⟩,⟨⟨Z356,(zp true [7,62] [16] 0 0 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),Z356⟩,⟨Z1218,(zp true [11,21,38] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z2049,(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),Z2049,Z2049⟩,⟨bk107.2.2.2.2.2.2,(zp false [5,29,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z559,(zp true [19,21] [32] 0 1 (by decide)),Z559,Z559⟩,⟨Z1419,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1419,Z1419⟩,⟨bk107.2.1.2.1.1,(zp false [5,17] [40] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3353,(R (zp false [9,27,51] [] 0 0 (by decide)) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1576,(zp true [14,26,62] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk113.1.2.2.1.1,(zp false [3,6,29] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3591,(zp false [17,24,30] [] 0 0 (by decide)),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 34 5 (by decide)),(zp false [17,39,53] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨(R u87 Z968 87),(zp true [7,11,59] [] 0 0 (by decide)),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u87 Z1609 87),(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk113.2.1.1.2.1,(zp false [3,17,57] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 62 0 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),bk65.2.2.1.1.2.2⟩,⟨Z1109,(zp true [7,35,59] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1858,(R (zp true [21,35,37] [] 0 0 (by decide)) u102 102),Z1858,Z1858⟩,⟨(R u120 Z2821 120),(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z390,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z390,Z390⟩,⟨(R u26 Z1309 26),(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [31,35,38] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(zp false [6,29,53] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [21,62] [16] 1 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1481,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u102 102),Z1481,Z1481⟩,⟨bk109.1.2.1.1.2,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3454,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z3454,Z3454⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 38 3 (by decide)),(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),bk65.1.2.1.2.1.2⟩,⟨Z997,(zp true [7,14,26] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1636,(zp true [19,21,59] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨(R u120 Z2661 120),(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z272,(R (zp true [7,13] [32] 0 0 (by decide)) u78 78),(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),Z272⟩,⟨Z1138,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z1138,Z1138⟩,⟨Z1913,(zp true [26,28,35] [] 0 0 (by decide)),Z1913,Z1913⟩,⟨bk49.2.2.2.1.1,(zp false [5,20,57] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u26 Z1325 26),(zp true [11,41,59] [] 0 0 (by decide)),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨bk43.2.1.1.1.1,(R (zp true [35,37,62] [] 0 0 (by decide)) u102 102),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),(zp false [9,17,39] [] 0 0 (by decide)),(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨Z696,(R (zp true [28,37] [16] 1 0 (by decide)) u102 102),Z696,Z696⟩,⟨Z1503,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1503,Z1503⟩,⟨bk49.1.1.1.2.1,(zp false [20,53] [40] 1 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3500,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),Z3500,Z3500⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 44 2 (by decide)),(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),bk65.2.1.2.1.2.2⟩,⟨(R (R Z1036 u88 88) u92 92),(zp true [7,21,26] [] 0 0 (by decide)),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [19,35,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.2.1.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R Z324 u23 23),(zp true [7,35] [32] 0 0 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),(R Z324 u23 23)⟩,⟨(R u87 Z1191 87),(zp true [11,19,21] [] 0 0 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2012,(zp true [26,35,62] [] 0 0 (by decide)),Z2012,Z2012⟩,⟨(R u126 Z2989 126),(zp false [5,24,57] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1403,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1403,Z1403⟩,⟨bk107.2.1.1.2.1.2,(zp true [41,59,62] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3318,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u112 Z810 112),(zp true [31,62] [32] 0 1 (by decide)),(R u112 Z810 112),(R u112 Z810 112)⟩,⟨(R u26 Z1530 26),(R (zp true [14,21,37] [] 0 0 (by decide)) u102 102),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,5,17] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3557,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z166,(zb 53 4 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),Z166⟩,⟨(R u87 Z1083 87),(zp true [7,26,62] [] 0 0 (by decide)),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨bk43.1.1.2.1.2.2,(zp true [21,26,38] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u126 Z2769 126),(zp false [5,9,54] [] 0 0 (by decide)),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z363,(zp true [11,14] [32] 0 1 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),Z363⟩,⟨(R (R Z1225 u23 23) u56 56),(zp true [11,26,28] [] 0 0 (by decide)),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2062,(zp true [28,31,62] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨Z3052,(zp false [5,30,54] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R Z586 u16 16),(zp true [19,62] [32] 0 1 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u26 Z1424 26),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [5,27] [40] 0 0 (by decide)) u92 92),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3375,(zp false [9,29,33] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [38,62] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1584,(zp true [14,28,38] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3596,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 31 0 (by decide)),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk1.1.1.2.2.2.1⟩,⟨Z921,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z921,Z921⟩,⟨(R Z1598 u23 23),(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨bk113.1.2.1.2.1,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z190,(m.conC 2 (by decide)),(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),Z190⟩,⟨Z1098,(zp true [7,28,41] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨bk107.1.2.1.1.1,(zp true [21,28,35] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2801,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z2801,Z2801⟩⟩,⟨⟨(R Z374 u16 16),(zp true [11,31] [16] 0 0 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),(R Z374 u16 16)⟩,⟨(R u26 Z1260 26),(zp true [11,26,41] [] 0 0 (by decide)),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨(R u120 Z2085 120),(R (zp true [28,37,38] [] 0 0 (by decide)) u102 102),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z3076,(zp false [5,39,53] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨(R Z591 u16 16),(zp true [21,31] [32] 0 0 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u26 Z1429 26),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨bk45.1.2.2.2.1,(zp false [5,30] [40] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3394,(zp false [9,33,39] [] 0 0 (by decide)),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 35 5 (by decide)),(zp false [17,54,57] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨(R u87 Z981 87),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1614,(zp true [14,38,62] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨Z2628,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),Z2628,Z2628⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 62 5 (by decide)),(R (zp false [23,30,39] [] 0 0 (by decide)) u88 88),bk65.2.1.2.2.2.2⟩,⟨Z1114,(R (zp true [7,37,62] [] 0 0 (by decide)) u102 102),Z1114,Z1114⟩,⟨Z1875,(R (zp true [21,37,38] [] 0 0 (by decide)) u102 102),Z1875,Z1875⟩,⟨(R u87 Z2833 87),(zp false [5,17,53] [] 0 0 (by decide)),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z402 u88 88),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1314 26),(R (zp true [11,35,37] [] 0 0 (by decide)) u102 102),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2177,(R (zp true [31,37,41] [] 0 0 (by decide)) u102 102),Z2177,Z2177⟩,⟨bk109.2.2.2.2.2.1,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [26,35] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1490,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u78 78) u102 102),Z1490,Z1490⟩,⟨bk45.2.1.2.1.1,(zp false [17,29] [40] 1 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3462,(R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u88 88) u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 41 1 (by decide)),(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),bk65.1.2.1.2.2.2⟩,⟨Z1002,(zp true [7,14,38] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1654,(R (zp true [19,28,37] [] 0 0 (by decide)) u102 102),Z1654,Z1654⟩,⟨Z2669,(zp false [3,29,33] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨(R Z296 u102 102),(zp true [7,21] [16] 1 0 (by decide)),(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),(R Z296 u102 102)⟩,⟨(R Z1143 u88 88),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1950,(zp true [26,28,62] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u26 Z478 26),(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1333 26),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨bk43.2.1.1.2.1.2,(zp true [35,41,62] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u64 Z3220 64),(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z748 u16 16),(zp true [28,62] [32] 0 1 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1513,(zp true [14,19,26] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp false [23,27] [46] 0 0 (by decide)) u88 88) u92 92),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3521,(zp false [17,18,51] [] 0 0 (by decide)),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,(zb 48 5 (by decide)),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z141⟩,⟨Z1042,(zp true [7,21,38] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1744,(R (zp true [19,37,62] [] 0 0 (by decide)) u102 102),Z1744,Z1744⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u87 Z336 87),(zp true [7,41] [16] 1 0 (by decide)),(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),(R u87 Z336 87)⟩,⟨(R (R u87 Z1196 87) u88 88),(zp true [11,19,59] [] 0 0 (by decide)),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2032,(zp true [26,38,41] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [14,59] [16] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1410 u92 92),(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk43.2.1.2.1.1,(R (zp false [3,27] [40] 0 0 (by decide)) u92 92),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3325,(zp false [9,24,53] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨(R u112 Z821 112),(zp true [35,62] [32] 0 1 (by decide)),(R u112 Z821 112),(R u112 Z821 112)⟩,⟨(R u126 Z1549 126),(zp true [14,26,28] [] 0 0 (by decide)),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨bk49.1.2.2.1.1,(zp false [3,5,29] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3570,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 31 4 (by decide)),(zp false [17,29,53] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z932,(zp true [7,11,26] [] 0 0 (by decide)),Z932,Z932⟩,⟨Z1602,(zp true [14,31,62] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk49.2.1.1.1.2.2,(zp false [3,17,20] [] 0 0 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨Z194,(m.conC 8 (by decide)),(R (R (zp false [23,27,30] [] 0 0 (by decide)) u88 88) u92 92),Z194⟩,⟨Z1102,(R (zp true [7,31,37] [] 0 0 (by decide)) u102 102),Z1102,Z1102⟩,⟨Z1841,(zp true [21,28,62] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨(R (R Z2811 u23 23) u56 56),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R Z379 u16 16),(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),(zp false [51,53,57] [] 0 0 (by decide)),(R Z379 u16 16)⟩,⟨Z1296,(zp true [11,28,35] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨(R u120 (R u112 Z2095 112) 120),(zp true [28,38,41] [] 0 0 (by decide)),(R u120 (R u112 Z2095 112) 120),(R u120 (R u112 Z2095 112) 120)⟩,⟨(R Z3102 u92 92),(zp false [5,53,57] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z612 u92 92),(R (zp true [21,37] [16] 1 0 (by decide)) u102 102),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1433,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z1433,Z1433⟩,⟨bk45.1.2.1.2.2.2,(zp false [9,17] [40] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3433,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 37 2 (by decide)),(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),bk1.1.2.1.1.2.2⟩,⟨Z990,(R (R (zp true [7,13,37] [] 0 0 (by decide)) u78 78) u102 102),Z990,Z990⟩,⟨(R u87 Z1618 87),(zp true [19,21,26] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2648,(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2648,Z2648⟩⟩,⟨⟨Z258,(zb 63 5 (by decide)),(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),Z258⟩,⟨Z1120,(zp true [7,41,59] [] 0 0 (by decide)),Z1120,Z1120⟩,⟨Z1884,(zp true [21,38,41] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R u120 Z2878 120),(zp false [5,20,24] [] 0 0 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨(R u26 Z1318 26),(zp true [11,35,62] [] 0 0 (by decide)),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z2202 u110 110),(zp true [31,38,59] [] 0 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u126 Z3189 126),(zp false [9,17,20] [] 0 0 (by decide)),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [26,38] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1494,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1494,Z1494⟩,⟨(R u112 Z2479 112),(zp false [17,57] [40] 1 0 (by decide)),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3467,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 41 5 (by decide)),(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),bk65.1.2.1.1.2.1⟩,⟨Z1006,(zp true [7,19,21] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(zp true [19,31,35] [] 0 0 (by decide)),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨Z2674,(zp false [3,29,54] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨Z300,(zp true [7,26] [32] 0 1 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),Z300⟩,⟨(R Z1147 u88 88),(zp true [11,14,21] [] 0 0 (by decide)),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1962,(zp true [26,31,41] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨(R u26 Z2962 26),(R (zp false [5,23,54] [] 0 0 (by decide)) u88 88),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z507 u78 78),(zp true [14,21] [16] 1 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1381,(R (R (zp true [13,14,37] [] 0 0 (by decide)) u78 78) u102 102),Z1381,Z1381⟩,⟨bk107.2.1.1.1.1,(R (zp true [37,38,62] [] 0 0 (by decide)) u102 102),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R (R Z3260 u111 111) u128 128),(zp false [9,20,30] [] 0 0 (by decide)),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z758,(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),Z758,Z758⟩,⟨Z1518,(zp true [14,19,41] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [24,27] [40] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3531,(zp false [17,20,29] [] 0 0 (by decide)),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z158,(zb 51 3 (by decide)),(zp false [20,29,53] [] 0 0 (by decide)),Z158⟩,⟨Z1067,(zp true [7,26,28] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1756,(zp true [19,41,59] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨Z2731,(zp false [5,9,24] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z348,(zp true [7,59] [16] 1 0 (by decide)),(R (zp false [27,54,57] [] 0 0 (by decide)) u92 92),Z348⟩,⟨Z1212,(zp true [11,21,31] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨(R Z2046 u111 111),(zp true [26,41,62] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨bk107.2.2.2.1.2.1,(zp false [5,29,33] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [14,62] [16] 1 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u26 Z1415 26),(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(zp false [5,9] [40] 0 0 (by decide)),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,⟨Z3339,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1572,(zp true [14,26,38] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,5,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3578,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 33 1 (by decide)),(zp false [17,33,39] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R Z958 u23 23),(R (zp true [7,11,37] [] 0 0 (by decide)) u102 102),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u87 Z1606 87),(zp true [14,35,59] [] 0 0 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨bk113.2.1.2.1.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(m.conC 0 (by decide)),(R (R (zp false [23,27,53] [] 0 0 (by decide)) u88 88) u92 92),bk1.2.2.1.1.1⟩,⟨Z1106,(zp true [7,31,62] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1853,(zp true [21,31,41] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R u120 Z2818 120),(zp false [5,17,20] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z384,(zp true [11,59] [32] 0 1 (by decide)),Z384,Z384⟩,⟨(R Z1305 u90 90),(zp true [11,28,59] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp true [28,41,62] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨bk45.2.2.2.2.1.2,(R (R (zp false [6,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R Z616 u92 92),(zp true [21,41] [16] 1 0 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1471,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z1471,Z1471⟩,⟨(R u45 Z2312 45),(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3439,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z3439,Z3439⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 38 0 (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z994,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z994,Z994⟩,⟨Z1630,(R (zp true [19,21,37] [] 0 0 (by decide)) u102 102),Z1630,Z1630⟩,⟨(R Z2653 u56 56),(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z265,(zp true [7,11] [32] 0 0 (by decide)),(R (zp false [23,39,54] [] 0 0 (by decide)) u88 88),Z265⟩,⟨Z1129,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z1129,Z1129⟩,⟨Z1889,(zp true [21,41,62] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(zp false [5,20,33] [] 0 0 (by decide)),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u26 Z1322 26),(zp true [11,38,41] [] 0 0 (by decide)),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R Z2206 u110 110),(zp true [31,59,62] [] 0 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R (R u126 (R Z3205 u110 110) 126) u128 128),(zp false [9,17,29] [] 0 0 (by decide)),(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(zp true [28,31] [16] 1 0 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1499,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u102 102),Z1499,Z1499⟩,⟨(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(zp false [20,29] [40] 1 0 (by decide)),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128)⟩,⟨Z3495,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 42 5 (by decide)),(zp false [20,24,51] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1019,(R (zp true [7,19,37] [] 0 0 (by decide)) u102 102),Z1019,Z1019⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [19,31,59] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.2.2.1.2.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk49.2.2.1.2.2.2,bk49.2.2.1.2.2.2⟩⟩,⟨⟨Z315,(zp true [7,31] [16] 1 0 (by decide)),(zp false [24,53,54] [] 0 0 (by decide)),Z315⟩,⟨(R u87 Z1188 87),(zp true [11,14,41] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1969,(zp true [26,35,38] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨(R u126 Z2983 126),(zp false [5,24,30] [] 0 0 (by decide)),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z512,(zp true [14,31] [32] 0 0 (by decide)),Z512,Z512⟩,⟨Z1385,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1385,Z1385⟩,⟨bk107.1.2.2.1.1,(zp true [38,41,59] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u64 (R (R (R Z3288 u48 48) u56 56) u62 62) 64),(R (R (zp false [9,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u64 (R (R (R Z3288 u48 48) u56 56) u62 62) 64),(R u64 (R (R (R Z3288 u48 48) u56 56) u62 62) 64)⟩⟩,⟨⟨(R Z775 u111 111),(zp true [31,59] [16] 1 0 (by decide)),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u26 Z1524 26),(zp true [14,21,28] [] 0 0 (by decide)),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨bk113.1.2.1.1.1,(zp false [29,53] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3550,(zp false [17,20,53] [] 0 0 (by decide)),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z162,(zb 53 1 (by decide)),(zp false [20,33,39] [] 0 0 (by decide)),Z162⟩,⟨Z1076,(zp true [7,26,38] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1781,(zp true [21,26,31] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨(R (R Z2756 u56 56) u62 62),(zp false [5,9,33] [] 0 0 (by decide)),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z357,(zp true [7,62] [32] 0 0 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),Z357⟩,⟨(R Z1222 u23 23),(zp true [11,21,41] [] 0 0 (by decide)),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2050,(zp true [28,31,38] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨bk107.2.2.2.2.2.1,(zp false [5,29,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z565,(zp true [19,31] [16] 1 0 (by decide)),Z565,Z565⟩,⟨Z1420,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1420,Z1420⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(zp false [5,17] [40] 1 0 (by decide)),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,⟨Z3357,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [38,41] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1578,(zp true [14,28,31] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3593,(zp false [17,24,53] [] 0 0 (by decide)),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 35 0 (by decide)),(zp false [17,51,53] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨(R u87 Z969 87),(zp true [7,11,62] [] 0 0 (by decide)),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1610,(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),Z1610,Z1610⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(m.conC 6 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),bk65.2.2.1.2.1.1⟩,⟨Z1110,(zp true [7,35,62] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1859,(zp true [21,35,38] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨(R u120 (R u87 Z2822 87) 120),(zp false [5,17,29] [] 0 0 (by decide)),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z392,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),Z392,Z392⟩,⟨(R u26 Z1310 26),(zp true [11,31,38] [] 0 0 (by decide)),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [31,35,41] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨bk45.1.1.1.2.1,(zp true [21,62] [32] 0 1 (by decide)),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1484,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1484,Z1484⟩,⟨bk109.2.1.2.1.1,(zp false [17,20] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3455,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z3455,Z3455⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 38 5 (by decide)),(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk65.1.2.1.2.2.1⟩,⟨Z998,(zp true [7,14,28] [] 0 0 (by decide)),Z998,Z998⟩,⟨(R u64 Z1638 64),(zp true [19,21,62] [] 0 0 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2662,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),Z2662,Z2662⟩⟩,⟨⟨Z276,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z276⟩,⟨Z1139,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z1139,Z1139⟩,⟨bk109.1.2.1.1.1,(R (zp true [26,28,37] [] 0 0 (by decide)) u102 102),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z459,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z459,Z459⟩,⟨(R u26 Z1326 26),(zp true [11,41,62] [] 0 0 (by decide)),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨bk43.1.2.2.2.1.1,(zp true [35,38,41] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3211,(zp false [9,17,53] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R Z697 u16 16),(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1506,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1506,Z1506⟩,⟨bk49.1.1.2.1.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3501,(zp false [17,18,20] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 44 5 (by decide)),(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),bk65.2.1.2.1.1⟩,⟨(R (R Z1037 u88 88) u92 92),(zp true [7,21,28] [] 0 0 (by decide)),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [19,35,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z325 u23 23),(zp true [7,35] [32] 0 1 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),(R Z325 u23 23)⟩,⟨(R u87 Z1192 87),(zp true [11,19,28] [] 0 0 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2017,(R (zp true [26,37,38] [] 0 0 (by decide)) u102 102),Z2017,Z2017⟩,⟨(R Z2996 u90 90),(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [14,38] [16] 1 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1404,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1404,Z1404⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [3,5] [40] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3319,(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z811,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),Z811,Z811⟩,⟨(R u26 Z1531 26),(zp true [14,21,38] [] 0 0 (by decide)),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,5,20] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3563,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z167,(zb 54 0 (by decide)),(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),Z167⟩,⟨Z1093,(zp true [7,28,31] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1807,(zp true [21,26,41] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨(R u126 (R u120 Z2771 120) 126),(zp false [5,9,57] [] 0 0 (by decide)),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z365,(zp true [11,21] [16] 1 0 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),Z365⟩,⟨(R (R Z1226 u23 23) u56 56),(zp true [11,26,31] [] 0 0 (by decide)),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R (R Z2075 u48 48) u56 56),(R (zp true [28,35,37] [] 0 0 (by decide)) u102 102),(R (R Z2075 u48 48) u56 56),(R (R Z2075 u48 48) u56 56)⟩,⟨(R u64 Z3063 64),(zp false [5,30,57] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [21,26] [16] 1 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u26 Z1425 26),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3378,(zp false [9,29,53] [] 0 0 (by decide)),Z3378,Z3378⟩⟩,⟨⟨Z883,(zp true [41,59] [16] 1 0 (by decide)),Z883,Z883⟩,⟨Z1585,(zp true [14,28,41] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk113.1.2.2.2.1,(zp false [3,9,29] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3608,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z3608,Z3608⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
