import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s25722 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 221527) (lf 3589) (lf 3589)) (node (lf 8104935117636742) (lf 14589757504540) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 17062196783) (lf 17070110579776) (lf 17062196783) (lf 17062196783)) (node (lf 8671741968485542) (lf 13080633310258) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 19149321) (lf 14182424550424) (lf 19149321) (lf 19149321)) (node (lf 14642600485) (lf 11566095290398) (lf 14642600485) (lf 14642600485)) (node (lf 31325523593) (lf 5990982246471688) (lf 31325523593) (lf 31325523593)) (node (lf 62759601) (lf 8316591358901290) (lf 62759601) (lf 62759601))) (node (node (lf 18702438766600) (lf 26218102830) (lf 18702438766600) (lf 18702438766600)) (node (lf 25681546895) (lf 17477328732200) (lf 25681546895) (lf 25681546895)) (node (lf 6128138514200037396) (lf 6694807669316620) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 65918651)) (node (node (lf 49100435) (lf 20421031960) (lf 49100435) (lf 49100435)) (node (lf 8668436843023510) (lf 17065815605294) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 48671) (lf 8388193027661836) (lf 48671) (lf 48671)) (lf 197927))) (node (node (node (lf 75399) (lf 209257) (lf 75399) (lf 75399)) (node (lf 46486183) (lf 23105394716) (lf 46486183) (lf 46486183)) (node (lf 13150432353438) (lf 17483234322508) (lf 13150432353438) (lf 13150432353438)) (node (lf 29153899) (lf 15970877886544) (lf 29153899) (lf 29153899))) (node (node (lf 40705675) (lf 51150876) (lf 40705675) (lf 40705675)) (node (lf 25413638821) (lf 6556821374921758) (lf 25413638821) (lf 25413638821)) (node (lf 20748875) (lf 11703821554696) (lf 20748875) (lf 20748875)) (node (lf 8813030826419378) (lf 8317006091683900) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 9716662359303172) (lf 13770116599866) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 17064493) (lf 12530050165804) (lf 17064493) (lf 17064493)) (node (lf 111255) (lf 15964430192652) (lf 111255) (lf 111255)) (lf 34290130110)) (node (node (lf 5155429569463331854) (lf 11840167893016) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8202769947) (lf 7471893155181622) (lf 8202769947) (lf 8202769947)) (node (lf 124645) (lf 6626775655276558) (lf 124645) (lf 124645)) (lf 202035))) (node (node (node (lf 9710085) (lf 209269) (lf 9710085) (lf 9710085)) (node (lf 87595) (lf 14180660309020) (lf 87595) (lf 87595)) (node (lf 100933) (lf 12938073896972) (lf 100933) (lf 100933)) (node (lf 12814616116631596) (lf 8174890991509540) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 45161098) (lf 13425303909406) (lf 45161098) (lf 45161098)) (node (lf 14911036971) (lf 17063668121630) (lf 14911036971) (lf 14911036971)) (node (lf 6020121941324106766) (lf 6203875186985992) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 126583)) (node (node (lf 48050839) (lf 34134096960) (lf 48050839) (lf 48050839)) (node (lf 49112723) (lf 17065547169836) (lf 49112723) (lf 49112723)) (node (lf 56994505) (lf 6626363069977612) (lf 56994505) (lf 56994505)) (lf 213265)) (node (node (lf 85667) (lf 12802240574488) (lf 85667) (lf 85667)) (node (lf 8809175004832922) (lf 8740317266225206) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 27576901) (lf 12116681580580) (lf 27576901) (lf 27576901)) (lf 213313))) (node (node (node (lf 10231303) (lf 51150883) (lf 10231303) (lf 10231303)) (node (lf 8245123388097674) (lf 34124365852) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 54366919) (lf 14522670142502) (lf 54366919) (lf 54366919)) (node (lf 62772911) (lf 8175715893671974) (lf 62772911) (lf 62772911))) (node (node (lf 11978432910470) (lf 13423696960556) (lf 11978432910470) (lf 11978432910470)) (node (lf 23802500775) (lf 6556135522326568) (lf 23802500775) (lf 23802500775)) (node (lf 21273161) (lf 6909211901459464) (lf 21273161) (lf 21273161)) (lf 31779433)) (node (node (lf 21649238665) (lf 14596229081166) (lf 21649238665) (lf 21649238665)) (node (lf 125589) (lf 8953896059334700) (lf 125589) (lf 125589)) (node (lf 63051) (lf 8175025209238540) (lf 63051) (lf 63051)) (lf 215325)) (node (node (lf 85543) (lf 17062862821400) (lf 85543) (lf 85543)) (node (lf 96941) (lf 7473268081597498) (lf 96941) (lf 96941)) (node (lf 64342693) (lf 12942120613930) (lf 64342693) (lf 64342693)) (lf 215373)))) (node (node (node (node (lf 5639) (lf 221531) (lf 5639) (lf 5639)) (node (lf 5513169417) (lf 11979749609500) (lf 5513169417) (lf 5513169417)) (node (lf 17062194719) (lf 17488066179136) (lf 17062194719) (lf 17062194719)) (node (lf 12674634408839240) (lf 13081975487548) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 13764332424324) (lf 17480959458328) (lf 13764332424324) (lf 13764332424324)) (node (lf 8199096845) (lf 7048715393062942) (lf 8199096845) (lf 8199096845)) (node (lf 31325522569) (lf 6905775927597064) (lf 31325522569) (lf 31325522569)) (node (lf 61186737) (lf 7331292299425840) (lf 61186737) (lf 61186737))) (node (node (lf 18702447679496) (lf 13770115551286) (lf 18702447679496) (lf 18702447679496)) (node (lf 6697148857535630) (lf 17065010305064) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 14872050501780) (lf 6906326220285964) (lf 14872050501780) (lf 14872050501780)) (lf 65661164)) (node (node (lf 8194894349) (lf 17475181230104) (lf 8194894349) (lf 8194894349)) (node (lf 48059033) (lf 8950597792862254) (lf 48059033) (lf 48059033)) (node (lf 110752) (lf 11291506264078) (lf 110752) (lf 110752)) (lf 208167))) (node (node (node (lf 83595) (lf 204141) (lf 83595) (lf 83595)) (node (lf 61166247) (lf 17477865592860) (lf 61166247) (lf 61166247)) (node (lf 17480430476446) (lf 8953900622737486) (lf 17480430476446) (lf 17480430476446)) (node (lf 28087851) (lf 6203878945082404) (lf 28087851) (lf 28087851))) (node (node (lf 53302923) (lf 51157020) (lf 53302923) (lf 53302923)) (node (lf 31859235493) (lf 8949358694788126) (lf 31859235493) (lf 31859235493)) (node (lf 16108059722890) (lf 13078211099656) (lf 16108059722890) (lf 16108059722890)) (node (lf 25579378755668) (lf 8390123615475772) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 28628560517) (lf 17068651507770) (lf 28628560517) (lf 28628560517)) (node (lf 46489257) (lf 8949360573836332) (lf 46489257) (lf 46489257)) (node (lf 126663) (lf 6625950753114124) (lf 126663) (lf 126663)) (lf 199555)) (node (node (lf 11016497343630) (lf 7470927055968280) (lf 11016497343630) (lf 11016497343630)) (node (lf 5660817894048289818) (lf 24447582262) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 124647) (lf 8316450161850382) (lf 124647) (lf 124647)) (lf 210231))) (node (node (node (lf 39129733) (lf 215971) (lf 39129733) (lf 39129733)) (node (lf 5372023466279846922) (lf 24981304348) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 11428727301) (lf 14522663851022) (lf 11428727301) (lf 11428727301)) (node (lf 121573) (lf 6909078220601380) (lf 121573) (lf 121573))) (node (node (lf 20717067) (lf 26213914654) (lf 20717067) (lf 20717067)) (node (lf 8468585999) (lf 8950595645378590) (lf 8468585999) (lf 8468585999)) (node (lf 32132931215) (lf 6204150064894984) (lf 32132931215) (lf 32132931215)) (lf 33353271)) (node (node (lf 48053911) (lf 14595423774792) (lf 48053911) (lf 48053911)) (node (lf 8527424342803602) (lf 7472853885685804) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 127705) (lf 8174475453420556) (lf 127705) (lf 127705)) (lf 220433)) (node (node (lf 6050564613) (lf 8738526533284888) (lf 6050564613) (lf 6050564613)) (node (lf 96829) (lf 14181197185082) (lf 96829) (lf 96829)) (node (lf 28625445) (lf 14315704852516) (lf 28625445) (lf 28625445)) (lf 222127))) (node (node (node (lf 39654023) (lf 11222520970264) (lf 39654023) (lf 39654023)) (node (lf 6588487205) (lf 17069305270300) (lf 6588487205) (lf 6588487205)) (node (lf 102985) (lf 14525355555882) (lf 102985) (lf 102985)) (node (lf 66969295) (lf 6697148158074922) (lf 66969295) (lf 66969295))) (node (node (lf 14179607584390) (lf 23128211500) (lf 14179607584390) (lf 14179607584390)) (node (lf 25682075303) (lf 7259822969346088) (lf 25682075303) (lf 25682075303)) (node (lf 107209) (lf 8176261622958088) (lf 107209) (lf 107209)) (lf 17144231350488)) (node (node (lf 56967833) (lf 17070927179860) (lf 56967833) (lf 56967833)) (node (lf 93751) (lf 7260510969424942) (lf 93751) (lf 93751)) (node (lf 108235) (lf 8175712404011020) (lf 108235) (lf 108235)) (lf 210207)) (node (node (lf 5299825134215644166) (lf 8951007156935704) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8740697631) (lf 8951424037201978) (lf 8740697631) (lf 8740697631)) (node (lf 27577895) (lf 16240655521834) (lf 27577895) (lf 27577895)) (lf 213327)))) (node (node (node (node (lf 34323) (lf 200035) (lf 34323) (lf 34323)) (node (lf 14103629321) (lf 14178781253660) (lf 14103629321) (lf 14103629321)) (node (lf 34275686071) (lf 8739907365280840) (lf 34275686071) (lf 34275686071)) (node (lf 65393383) (lf 16243071440956) (lf 65393383) (lf 65393383))) (node (node (lf 13766483841668) (lf 23128201244) (lf 13766483841668) (lf 13766483841668)) (node (lf 23801976485) (lf 8737565265909790) (lf 23801976485) (lf 23801976485)) (node (lf 31329718921) (lf 8594625800443912) (lf 31329718921) (lf 31329718921)) (node (lf 32005791920) (lf 6909217270168624) (lf 32005791920) (lf 32005791920))) (node (node (lf 13383187) (lf 14594749278262) (lf 13383187) (lf 13383187)) (node (lf 8386960926002318) (lf 6415536008748076) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 42567) (lf 11428944694284) (lf 42567) (lf 42567)) (lf 64084156)) (node (node (lf 9998691925767180) (lf 8736602387921944) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 127657) (lf 7473266470984750) (lf 127657) (lf 127657)) (node (lf 54885) (lf 12940773718030) (lf 54885) (lf 54885)) (lf 204075))) (node (node (node (lf 6836920372497540) (lf 203119) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 31319216805) (lf 13767268129820) (lf 31319216805) (lf 31319216805)) (node (lf 17070641) (lf 14522662278152) (lf 17070641) (lf 17070641)) (node (lf 62772939) (lf 6626366291203108) (lf 62772939) (lf 62772939))) (node (node (lf 11811341) (lf 33328787484) (lf 11811341) (lf 11811341)) (node (lf 8316454742348964) (lf 7260783699850270) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 5984586550283113540) (lf 16239307053064) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 125683) (lf 8177093504442430) (lf 125683) (lf 125683))) (node (node (lf 77335) (lf 42768448) (lf 77335) (lf 77335)) (node (lf 7933290003) (lf 7260785578898476) (lf 7933290003) (lf 7933290003)) (node (lf 111193) (lf 8174063136557068) (lf 111193) (lf 111193)) (lf 205711)) (node (node (lf 13078081645710) (lf 6556270813797400) (lf 13078081645710) (lf 13078081645710)) (node (lf 25416259227) (lf 13768342933558) (lf 25416259227) (lf 25416259227)) (node (lf 120515) (lf 11428946791444) (lf 120515) (lf 120515)) (lf 212283))) (node (node (node (lf 43326085) (lf 201607) (lf 43326085) (lf 43326085)) (node (lf 23533541003) (lf 14593515615260) (lf 23533541003) (lf 23533541003)) (node (lf 15696547384002) (lf 28366159920) (lf 15696547384002) (lf 15696547384002)) (node (lf 122479) (lf 8386821859342372) (lf 122479) (lf 122479))) (node (node (lf 20725263) (lf 17063668123166) (lf 20725263) (lf 20725263)) (node (lf 6319525391) (lf 7473264323501086) (lf 6319525391) (lf 6319525391)) (node (lf 14321487285390) (lf 6908249828777992) (lf 14321487285390) (lf 14321487285390)) (lf 65400503)) (node (node (lf 19244814706696) (lf 17481641819208) (lf 19244814706696) (lf 19244814706696)) (node (lf 125619) (lf 14591636576300) (lf 125619) (lf 125619)) (node (lf 65385113) (lf 6626775386841100) (lf 65385113) (lf 65385113)) (lf 211225)) (node (node (lf 5263725831013024772) (lf 14176633782296) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8740166173) (lf 13768879804474) (lf 8740166173) (lf 8740166173)) (node (lf 62247653) (lf 11704633152550) (lf 62247653) (lf 62247653)) (lf 209223))) (node (node (node (lf 52240007) (lf 13423691717656) (lf 52240007) (lf 52240007)) (node (lf 8199099941) (lf 33317492764) (lf 8199099941) (lf 8199099941)) (node (lf 14112033289) (lf 16246161070122) (lf 14112033289) (lf 14112033289)) (node (lf 34288293551) (lf 8315629286219818) (lf 34288293551) (lf 34288293551))) (node (node (lf 12852745) (lf 13770112929836) (lf 12852745) (lf 12852745)) (node (lf 32128197295) (lf 11979754331176) (lf 32128197295) (lf 32128197295)) (node (lf 109267) (lf 8388192490790920) (lf 109267) (lf 109267)) (lf 130811)) (node (node (lf 8141339) (lf 17488084270200) (lf 8141339) (lf 8141339)) (node (lf 10915272581729302) (lf 12805193364526) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 104091) (lf 6909212438330380) (lf 104091) (lf 104091)) (lf 218399)) (node (node (lf 24606232199) (lf 11840967949340) (lf 24606232199) (lf 24606232199)) (node (lf 17062723127) (lf 14595394670656) (lf 17062723127) (lf 17062723127)) (node (lf 62771943) (lf 13080364874800) (lf 62771943) (lf 62771943)) (lf 211285)))) (node (node (node (node (lf 75397) (lf 209251) (lf 75397) (lf 75397)) (node (lf 14105727497) (lf 11980286482460) (lf 14105727497) (lf 14105727497)) (node (lf 25683648159) (lf 14596199980108) (lf 25683648159) (lf 25683648159)) (node (lf 61197001) (lf 16243339876414) (lf 61197001) (lf 61197001))) (node (node (lf 37558923) (lf 26220194844) (lf 37558923) (lf 37558923)) (node (lf 23264578189) (lf 11978412153886) (lf 23264578189) (lf 23264578189)) (node (lf 8177644761352328) (lf 7328125834763272) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 30729779) (lf 8316592432643122) (lf 30729779) (lf 30729779))) (node (node (lf 76309) (lf 17479207781942) (lf 76309) (lf 76309)) (node (lf 8737021481) (lf 7259960945171500) (lf 8737021481) (lf 8737021481)) (node (lf 6165082517612825622) (lf 12940773193740) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 6885977045520137278)) (node (node (lf 10069194215795726) (lf 7470652178059288) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 95803) (lf 8951422426589230) (lf 95803) (lf 95803)) (node (lf 58987) (lf 6203738553337870) (lf 58987) (lf 58987)) (lf 203057))) (node (node (node (lf 18092549) (lf 218023) (lf 18092549) (lf 18092549)) (node (lf 46486153) (lf 12806265531420) (lf 46486153) (lf 46486153)) (node (lf 36419) (lf 21511579148) (lf 36419) (lf 36419)) (node (lf 8812479994762410) (lf 8385584908751908) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 4830535840238408708) (lf 13422887981086) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 8316454742345868) (lf 13765120655390) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 5984586550283110412) (lf 6203737748031496) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 65399509)) (node (node (lf 14433815) (lf 28496930880) (lf 14433815) (lf 14433815)) (node (lf 10774259677545490) (lf 13766999703596) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 31765065) (lf 6626088192068620) (lf 31765065) (lf 31765065)) (lf 209815)) (node (node (lf 20003) (lf 8948808133663768) (lf 20003) (lf 20003)) (node (lf 25145726619) (lf 17066889353270) (lf 25145726619) (lf 25145726619)) (node (lf 8530729332999330) (lf 15964432289812) (lf 8530729332999330) (lf 8530729332999330)) (lf 203069))) (node (node (node (lf 51726981) (lf 217471) (lf 51726981) (lf 51726981)) (node (lf 25144678027) (lf 19955740) (lf 25144678027) (lf 25144678027)) (node (lf 15696546595972) (lf 31193907304) (lf 15696546595972) (lf 15696546595972)) (node (lf 12886153764588590) (lf 8319476771639332) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 23529856651) (lf 13423427475496) (lf 23529856651) (lf 23529856651)) (node (lf 8468057615) (lf 8951420279105566) (lf 8468057615) (lf 8468057615)) (node (lf 107089) (lf 6909074462504968) (lf 107089) (lf 107089)) (lf 66973367)) (node (node (lf 19253271209992) (lf 33328787532) (lf 19253271209992) (lf 19253271209992)) (node (lf 96917) (lf 8739903607184428) (lf 96917) (lf 96917)) (node (lf 47643) (lf 8174887770284044) (lf 47643) (lf 47643)) (lf 218393)) (node (node (lf 44386949) (lf 7472851201331224) (lf 44386949) (lf 44386949)) (node (lf 21723960596508) (lf 14181197191226) (lf 21723960596508) (lf 21723960596508)) (node (lf 64346853) (lf 15965240741926) (lf 64346853) (lf 64346853)) (lf 216393))) (node (node (node (lf 6558215) (lf 20418691096) (lf 6558215) (lf 6558215)) (node (lf 14645746219) (lf 17070915889180) (lf 14645746219) (lf 14645746219)) (node (lf 5912387943877872648) (lf 16246165788732) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62773969) (lf 7331291494119466) (lf 62773969) (lf 62773969))) (node (node (lf 21240329) (lf 13424771230766) (lf 21240329) (lf 21240329)) (node (lf 32123999911) (lf 13766462832680) (lf 32123999911) (lf 32123999911)) (node (lf 109141) (lf 5780013988191244) (lf 109141) (lf 109141)) (lf 66975475)) (node (node (lf 15482395) (lf 12527360030744) (lf 15482395) (lf 15482395)) (node (lf 48058007) (lf 13767268139054) (lf 48058007) (lf 48058007)) (node (lf 24422941) (lf 8176262159829004) (lf 24422941) (lf 24422941)) (lf 202021)) (node (node (lf 31050256007) (lf 21223193628) (lf 31050256007) (lf 31050256007)) (node (lf 8471211567) (lf 28476217408) (lf 8471211567) (lf 8471211567)) (node (lf 62770887) (lf 16241460828208) (lf 62770887) (lf 62770887)) (lf 221525))))) (node (node (node (node (node (lf 5637) (lf 210267) (lf 5637) (lf 5637)) (node (lf 8104935922943110) (lf 17063668104220) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 17062196767) (lf 17482429013056) (lf 17062196767) (lf 17062196767)) (node (lf 119401) (lf 14317583900722) (lf 119401) (lf 119401))) (node (node (lf 19157513) (lf 14594741413912) (lf 19157513) (lf 19157513)) (node (lf 8200149517) (lf 6133921711937566) (lf 8200149517) (lf 8200149517)) (node (lf 31327621829) (lf 6202088480577544) (lf 31327621829) (lf 31327621829)) (node (lf 62247633) (lf 7331841249937450) (lf 62247633) (lf 62247633))) (node (node (lf 9575653212428296) (lf 14591925725230) (lf 9575653212428296) (lf 9575653212428296)) (node (lf 32128196263) (lf 7472853348814888) (lf 32128196263) (lf 32128196263)) (node (lf 6128983214411523092) (lf 7328126371634188) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 65923821)) (node (node (lf 49100427) (lf 14176633763864) (lf 49100427) (lf 49100427)) (node (lf 93865) (lf 17478134038574) (lf 93865) (lf 93865)) (node (lf 56992417) (lf 8319473550413836) (lf 56992417) (lf 56992417)) (lf 200999))) (node (node (node (lf 83591) (lf 199021) (lf 83591) (lf 83591)) (node (lf 23800925833) (lf 14179318126620) (lf 23800925833) (lf 23800925833)) (node (lf 17480431529134) (lf 17488066179148) (lf 17480431529134) (lf 17480431529134)) (node (lf 28628523) (lf 16248977021032) (lf 28628523) (lf 28628523))) (node (node (lf 44899979) (lf 26886311964) (lf 44899979) (lf 44899979)) (node (lf 23801973389) (lf 12528167971870) (lf 23801973389) (lf 23801973389)) (node (lf 20223499) (lf 12116138418184) (lf 20223499) (lf 20223499)) (node (lf 125557) (lf 8177093236006972) (lf 125557) (lf 125557))) (node (node (lf 9716662896174084) (lf 26221254714) (lf 9716662896174084) (lf 9716662896174084)) (node (lf 17064489) (lf 7260510700989484) (lf 17064489) (lf 17064489)) (node (lf 108231) (lf 16239308101644) (lf 108231) (lf 108231)) (lf 17557085609150)) (node (node (lf 21650814607) (lf 7048714587756568) (lf 21650814607) (lf 21650814607)) (node (lf 16524801579) (lf 8738530559816758) (lf 16524801579) (lf 16524801579)) (node (lf 117443) (lf 6697144399978510) (lf 117443) (lf 117443)) (lf 205107))) (node (node (node (lf 18098693) (lf 203659) (lf 18098693) (lf 18098693)) (node (lf 7931189803) (lf 14592978742300) (lf 7931189803) (lf 7931189803)) (node (lf 11428729413) (lf 14525079255052) (lf 11428729413) (lf 11428729413)) (node (lf 25028545517612) (lf 8315628480913444) (lf 25028545517612) (lf 25028545517612))) (node (node (lf 23122482308) (lf 21918941214) (lf 23122482308) (lf 23122482308)) (node (lf 8468586023) (lf 17475986554910) (lf 8468586023) (lf 8468586023)) (node (lf 6020685853485732878) (lf 6626087655197704) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 33354359)) (node (node (lf 41758355) (lf 34142485568) (lf 41758355) (lf 41758355)) (node (lf 63796915) (lf 17477865603116) (lf 63796915) (lf 63796915)) (node (lf 65385173) (lf 6696731814679564) (lf 65385173) (lf 65385173)) (lf 215313)) (node (node (lf 87715) (lf 7049676660438040) (lf 87715) (lf 87715)) (node (lf 8809175004828826) (lf 8951423500331062) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 27576869) (lf 12254120535076) (lf 27576869) (lf 27576869)) (lf 215361))) (node (node (node (lf 10235399) (lf 33337176099) (lf 10235399) (lf 10235399)) (node (lf 8245948021818506) (lf 26863505436) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 60658375) (lf 14523476500522) (lf 60658375) (lf 60658375)) (node (lf 66969319) (lf 8316453383075878) (lf 66969319) (lf 66969319))) (node (node (lf 14177456166022) (lf 12804950881324) (lf 14177456166022) (lf 14177456166022)) (node (lf 25682075307) (lf 11842315376680) (lf 25682075307) (lf 25682075307)) (node (lf 54894281) (lf 7331424369671176) (lf 54894281) (lf 54894281)) (lf 13237654830239832)) (node (node (lf 42283669) (lf 17070110579779) (lf 42283669) (lf 42283669)) (node (lf 64322213) (lf 6556823522405422) (lf 64322213) (lf 64322213)) (node (lf 38427) (lf 6697968765270028) (lf 38427) (lf 38427)) (lf 217373)) (node (node (lf 7394316839) (lf 17475181254680) (lf 7394316839) (lf 7394316839)) (node (lf 97855) (lf 8739905486232634) (lf 97855) (lf 97855)) (node (lf 60132005) (lf 13079559568426) (lf 60132005) (lf 60132005)) (lf 216397)))) (node (node (node (node (lf 9735) (lf 207763) (lf 9735) (lf 9735)) (node (lf 14103629349) (lf 22565376028) (lf 14103629349) (lf 14103629349)) (node (lf 17062190623) (lf 14595394672712) (lf 17062190623) (lf 17062190623)) (node (lf 12674634408839208) (lf 13494292351036) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 13766479907972) (lf 21918923804) (lf 13766479907972) (lf 13766479907972)) (node (lf 14645746213) (lf 11840976345118) (lf 14645746213) (lf 14645746213)) (node (lf 31329723081) (lf 7327988395808776) (lf 31329723081) (lf 31329723081)) (node (lf 32005804240) (lf 8175717235849264) (lf 32005804240) (lf 32005804240))) (node (node (lf 75283) (lf 26220206134) (lf 75283) (lf 75283)) (node (lf 8386960926004390) (lf 17477328738344) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 16796599297172) (lf 7328538688497676) (lf 16796599297172) (lf 16796599297172)) (lf 65661116)) (node (node (lf 9996488740972556) (lf 6062590089247768) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 65367721) (lf 14591905011758) (lf 65367721) (lf 65367721)) (node (lf 106656) (lf 11703823127566) (lf 106656) (lf 106656)) (lf 197931))) (node (node (node (lf 99979) (lf 209261) (lf 99979) (lf 99979)) (node (lf 31317118601) (lf 12530312829980) (lf 31317118601) (lf 31317118601)) (node (lf 8740698673) (lf 8953901428043860) (lf 8740698673) (lf 8740698673)) (node (lf 62773995) (lf 6626091413294116) (lf 62773995) (lf 62773995))) (node (node (lf 7118946179815563) (lf 27700010012) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 31855037069) (lf 12803045880862) (lf 31855037069) (lf 31855037069)) (node (lf 10354461197) (lf 13490527963144) (lf 10354461197) (lf 10354461197)) (node (lf 25579782195284) (lf 8601229849581628) (lf 25579782195284) (lf 25579782195284))) (node (node (lf 55915157) (lf 17480968371258) (lf 55915157) (lf 55915157)) (node (lf 46488233) (lf 12804924929068) (lf 46488233) (lf 46488233)) (node (lf 102039) (lf 6696319497816076) (lf 102039) (lf 102039)) (lf 201607)) (node (node (lf 13078217176214) (lf 8737564460603416) (lf 13078217176214) (lf 13078217176214)) (node (lf 5660817893911712794) (lf 14180660314166) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 118467) (lf 6909212706765838) (lf 118467) (lf 118467)) (lf 213303))) (node (node (node (lf 43324037) (lf 219513) (lf 43324037) (lf 43324037)) (node (lf 5372024290913567754) (lf 13768878748700) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 5840188786643076100) (lf 14522665423892) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62245549) (lf 7331290688813092) (lf 62245549) (lf 62245549))) (node (node (lf 8134151) (lf 14182426123294) (lf 8134151) (lf 8134151)) (node (lf 14914708015) (lf 14589757528094) (lf 14914708015) (lf 14914708015)) (node (lf 32132404879) (lf 6626362533106696) (lf 32132404879) (lf 32132404879)) (lf 65400563)) (node (node (lf 48049799) (lf 17069305270307) (lf 48049799) (lf 48049799)) (node (lf 96947) (lf 8739491290320940) (lf 96947) (lf 96947)) (node (lf 111257) (lf 8315212942824460) (lf 111257) (lf 111257)) (lf 198933)) (node (node (lf 13567808037) (lf 8949632767390744) (lf 13567808037) (lf 13567808037)) (node (lf 8740173357) (lf 14593515618362) (lf 8740173357) (lf 8740173357)) (node (lf 30722629) (lf 15964972306468) (lf 30722629) (lf 30722629)) (lf 202053))) (node (node (node (lf 43848327) (lf 13421544225816) (lf 43848327) (lf 43848327)) (node (lf 8200149547) (lf 17481623703580) (lf 8200149547) (lf 8200149547)) (node (lf 14112034373) (lf 14526160865322) (lf 14112034373) (lf 14112034373)) (node (lf 66969263) (lf 6908254392180778) (lf 66969263) (lf 66969263))) (node (node (lf 3938825) (lf 23103045676) (lf 3938825) (lf 3938825)) (node (lf 23802498703) (lf 7470929203451944) (lf 23802498703) (lf 23802498703)) (node (lf 43603) (lf 8387367857063944) (lf 43603) (lf 43603)) (lf 128635)) (node (node (lf 56963721) (lf 17070935568468) (lf 56963721) (lf 56963721)) (node (lf 8470160935) (lf 7471617203530798) (lf 8470160935) (lf 8470160935)) (node (lf 128723) (lf 8316449893414924) (lf 128723) (lf 128723)) (lf 213279)) (node (node (lf 5299825683971458054) (lf 8740313239693336) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17062723131) (lf 8953897938382906) (lf 17062723131) (lf 17062723131)) (node (lf 29150791) (lf 16790411339818) (lf 29150791) (lf 29150791)) (lf 215375)))) (node (node (node (node (lf 4650039322884967428) (lf 202083) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 6587435529) (lf 14591099686940) (lf 6587435529) (lf 6587435529)) (node (lf 25684696735) (lf 8740319682144328) (lf 25684696735) (lf 25684696735)) (node (lf 61198025) (lf 16380510395452) (lf 61198025) (lf 61198025))) (node (node (lf 71179) (lf 26217568284) (lf 71179) (lf 71179)) (node (lf 23801976461) (lf 8948671500015646) (lf 23801976461) (lf 23801976461)) (node (lf 8177645701663940) (lf 11014210853896) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 32004743344) (lf 7331429738380336) (lf 32004743344) (lf 32004743344))) (node (node (lf 39660179) (lf 17066900647990) (lf 39660179) (lf 39660179)) (node (lf 90673) (lf 6556273498151980) (lf 90673) (lf 90673)) (node (lf 42519) (lf 11703822603276) (lf 42519) (lf 42519)) (lf 130687)) (node (node (lf 5119330265992800268) (lf 6063277284020248) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 127641) (lf 8739903875619886) (lf 127641) (lf 127641)) (node (lf 58981) (lf 13078212672526) (lf 58981) (lf 58981)) (lf 207147))) (node (node (node (lf 68101) (lf 204143) (lf 68101) (lf 68101)) (node (lf 44386953) (lf 14179586563100) (lf 44386953) (lf 44386953)) (node (lf 21998972991536) (lf 14311926571016) (lf 21998972991536) (lf 21998972991536)) (node (lf 62772907) (lf 7330053738222628) (lf 62772907) (lf 62772907))) (node (node (lf 20199949) (lf 33337176092) (lf 20199949) (lf 20199949)) (node (lf 8315629705185420) (lf 7471889933956126) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 5984022775292528652) (lf 16789062871048) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 65399525)) (node (node (lf 6565395) (lf 51157056) (lf 6565395) (lf 6565395)) (node (lf 10770410849977362) (lf 7471891813004332) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 23374409) (lf 8314800625960972) (lf 23374409) (lf 23374409)) (lf 206083)) (node (node (lf 42286745) (lf 11977606847512) (lf 42286745) (lf 42286745)) (node (lf 25684698795) (lf 8739492632498230) (lf 25684698795) (lf 25684698795)) (node (lf 120483) (lf 11703824700436) (lf 120483) (lf 120483)) (lf 219451))) (node (node (node (lf 51714693) (lf 213919) (lf 51714693) (lf 51714693)) (node (lf 31587130027) (lf 17067426214940) (lf 31587130027) (lf 31587130027)) (node (lf 14595424355460) (lf 28366684210) (lf 14595424355460) (lf 14595424355460)) (node (lf 17074804303) (lf 8597928093448228) (lf 17074804303) (lf 17074804303))) (node (node (lf 20733455) (lf 17068644167710) (lf 20733455) (lf 20733455)) (node (lf 14910510631) (lf 8739901728136222) (lf 14910510631) (lf 14910510631)) (node (lf 16383207117966) (lf 7330462296989704) (lf 16383207117966) (lf 16383207117966)) (lf 66973427)) (node (node (lf 9857674860046344) (lf 27700010060) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 47008405) (lf 17065547175980) (lf 47008405) (lf 47008405)) (node (lf 47699) (lf 6697144131543052) (lf 47699) (lf 47699)) (lf 213273)) (node (node (lf 10280713976038404) (lf 14588952215576) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 11122667829090332) (lf 7472855764734010) (lf 11122667829090332) (lf 11122667829090332)) (node (lf 64344805) (lf 12116950016038) (lf 64344805) (lf 64344805)) (lf 211273))) (node (node (node (lf 43855495) (lf 13425302336536) (lf 43855495) (lf 43855495)) (node (lf 6051088909) (lf 34124371996) (lf 6051088909) (lf 6051088909)) (node (lf 14114132489) (lf 16383600024618) (lf 14114132489) (lf 14114132489)) (node (lf 34288291535) (lf 8315766725174314) (lf 34288291535) (lf 34288291535))) (node (node (lf 21241353) (lf 14591657289772) (lf 21241353) (lf 21241353)) (node (lf 32124526223) (lf 8948810281147432) (lf 32124526223) (lf 32124526223)) (node (lf 108227) (lf 8599298724896776) (lf 108227) (lf 108227)) (lf 128755)) (node (node (lf 7616019) (lf 11565283686424) (lf 7616019) (lf 7616019)) (node (lf 50163379) (lf 7471892081439790) (lf 50163379) (lf 50163379)) (node (lf 128667) (lf 7331424906542092) (lf 128667) (lf 128667)) (lf 220447)) (node (node (lf 31052354215) (lf 11978407427100) (lf 31052354215) (lf 31052354215)) (node (lf 8740691487) (lf 17069305270336) (lf 8740691487) (lf 8740691487)) (node (lf 64869095) (lf 13492681738288) (lf 64869095) (lf 64869095)) (lf 212309)))) (node (node (node (node (lf 83589) (lf 199017) (lf 83589) (lf 83589)) (node (lf 23800925861) (lf 12530044393500) (lf 23800925861) (lf 23800925861)) (node (lf 34275684015) (lf 17070110579788) (lf 34275684015) (lf 34275684015)) (node (lf 65393353) (lf 16380778830910) (lf 65393353) (lf 65393353))) (node (node (lf 40704651) (lf 25007256604) (lf 40704651) (lf 40704651)) (node (lf 31855040165) (lf 7471065300229150) (lf 31855040165) (lf 31855040165)) (node (lf 8177645701663880) (lf 7328538151626760) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 64349875) (lf 8316593774820412) (lf 64349875) (lf 64349875))) (node (node (lf 11416119827) (lf 17480967322678) (lf 11416119827) (lf 11416119827)) (node (lf 12869161) (lf 7471067179277356) (lf 12869161) (lf 12869161)) (node (lf 111315) (lf 13078212148236) (lf 111315) (lf 111315)) (lf 34291182830)) (node (node (lf 10069198377858070) (lf 8948395816800280) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 8471737907) (lf 8953896327770158) (lf 8471737907) (lf 8471737907)) (node (lf 6381115388755739682) (lf 6625951021549582) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 207153))) (node (node (node (lf 5511685) (lf 199029) (lf 5511685) (lf 5511685)) (node (lf 61170345) (lf 24444431388) (lf 61170345) (lf 61170345)) (node (lf 101059) (lf 14521858017292) (lf 101059) (lf 101059)) (node (lf 121453) (lf 6626778608066596) (lf 121453) (lf 121453))) (node (node (lf 23122482308) (lf 13423424854046) (lf 23122482308) (lf 23122482308)) (node (lf 89647) (lf 21226356766) (lf 89647) (lf 89647)) (node (lf 106063) (lf 6625950216243208) (lf 106063) (lf 106063)) (lf 64342741)) (node (node (lf 40185491) (lf 28505319488) (lf 40185491) (lf 40185491)) (node (lf 49114803) (lf 23105404972) (lf 49114803) (lf 49114803)) (node (lf 23368217) (lf 7329775639088140) (lf 23368217) (lf 23368217)) (lf 222127)) (node (node (lf 22051) (lf 6556820569615384) (lf 22051) (lf 22051)) (node (lf 33737762475) (lf 17479207786550) (lf 33737762475) (lf 33737762475)) (node (lf 117349) (lf 8316450967156756) (lf 117349) (lf 117349)) (lf 205117))) (node (node (node (lf 6907426824589445) (lf 219519) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 31590276779) (lf 27669331996) (lf 31590276779) (lf 31590276779)) (node (lf 101959) (lf 14522669618212) (lf 101959) (lf 101959)) (node (lf 12885122300288046) (lf 8390120394250276) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 27824823947) (lf 22591340584) (lf 27824823947) (lf 27824823947)) (node (lf 14914706983) (lf 8953894180286494) (lf 14914706983) (lf 14914706983)) (node (lf 10892384841) (lf 7331286930716680) (lf 10892384841) (lf 10892384841)) (lf 64868023)) (node (node (lf 20574972553) (lf 33337176140) (lf 20574972553) (lf 20574972553)) (node (lf 125629) (lf 8951009841290284) (lf 125629) (lf 125629)) (node (lf 42571) (lf 8315625259687948) (lf 42571) (lf 42571)) (lf 220441)) (node (node (lf 45435525) (lf 8739488605966360) (lf 45435525) (lf 45435525)) (node (lf 49641133) (lf 14593515624506) (lf 49641133) (lf 49641133)) (node (lf 62245573) (lf 16789874468902) (lf 62245573) (lf 62245573)) (lf 221513))) (node (node (node (lf 10752519) (lf 26212335640) (lf 10752519) (lf 10752519)) (node (lf 14641550861) (lf 17483234322460) (lf 14641550861) (lf 14641550861)) (node (lf 5912387943877871624) (lf 5005819820644360) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62773937) (lf 8175716430542890) (lf 62773937) (lf 62773937))) (node (node (lf 21258765) (lf 12805194150958) (lf 21258765) (lf 21258765)) (node (lf 25681548943) (lf 22568534056) (lf 25681548943) (lf 25681548943)) (node (lf 15727897109) (lf 5991120222297100) (lf 15727897109) (lf 15727897109)) (lf 66975467)) (node (node (lf 41760403) (lf 12802238986264) (lf 41760403) (lf 41760403)) (node (lf 64843431) (lf 23373840430) (lf 64843431) (lf 64843431)) (node (lf 24418845) (lf 8598474628040716) (lf 24418845) (lf 24418845)) (lf 204069)) (node (node (lf 6415535501558918) (lf 13765120637980) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 8471211551) (lf 33317492800) (lf 8471211551) (lf 8471211551)) (node (lf 62770855) (lf 16378899782704) (lf 62770855) (lf 62770855)) (lf 210263))))) (node (node (node (node (node (lf 9733) (lf 212315) (lf 9733) (lf 9733)) (node (lf 86569) (lf 17475986537500) (lf 86569) (lf 86569)) (node (lf 8470158879) (lf 17070915889216) (lf 8470158879) (lf 8470158879)) (node (lf 14119375401) (lf 15966851354674) (lf 14119375401) (lf 14119375401))) (node (node (lf 9808654857) (lf 17064347627544) (lf 9808654857) (lf 9808654857)) (node (lf 14645748269) (lf 6415396690745374) (lf 14645748269) (lf 14645748269)) (node (lf 28104297097) (lf 6624300948789256) (lf 28104297097) (lf 28104297097)) (node (lf 62247601) (lf 6697973597108272) (lf 62247601) (lf 62247601))) (node (node (lf 18702447680524) (lf 13425310200886) (lf 18702447680524) (lf 18702447680524)) (node (lf 32123997839) (lf 8950596987555880) (lf 32123997839) (lf 32123997839)) (node (lf 32939281045) (lf 8313288797461516) (lf 32939281045) (lf 32939281045)) (lf 65919677)) (node (node (lf 12803069781130) (lf 14588952197144) (lf 12803069781130) (lf 12803069781130)) (node (lf 93849) (lf 7472854154121262) (lf 93849) (lf 93849)) (node (lf 110800) (lf 8600948529221644) (lf 110800) (lf 110800)) (lf 202023))) (node (node (node (lf 99975) (lf 200045) (lf 99975) (lf 99975)) (node (lf 31319216807) (lf 14591636559900) (lf 31319216807) (lf 31319216807)) (node (lf 17480431529118) (lf 8740320487450702) (lf 17480431529118) (lf 17480431529118)) (node (lf 29152843) (lf 16386415975528) (lf 29152843) (lf 29152843))) (node (node (lf 53288587) (lf 26894700572) (lf 53288587) (lf 53288587)) (node (lf 31856089765) (lf 7471615056047134) (lf 31856089765) (lf 31856089765)) (node (lf 61710027) (lf 12253577372680) (lf 61710027) (lf 61710027)) (node (lf 25579782202468) (lf 8317830725410876) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 9716662896962052) (lf 14594750326842) (lf 9716662896962052) (lf 9716662896962052)) (node (lf 10700453750265896) (lf 7471616935095340) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 126675) (lf 5992632050796556) (lf 126675) (lf 126675)) (lf 33354305)) (node (node (lf 21650812559) (lf 11840171038744) (lf 21650812559) (lf 21650812559)) (node (lf 8471209515) (lf 8949636793922614) (lf 8471209515) (lf 8471209515)) (node (lf 117411) (lf 7330463102296078) (lf 117411) (lf 117411)) (lf 207155))) (node (node (node (lf 18106885) (lf 213369) (lf 18106885) (lf 18106885)) (node (lf 5370334616419582986) (lf 17066889341980) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 13576213061) (lf 13487829714956) (lf 13576213061) (lf 13576213061)) (node (lf 121579) (lf 8597103459721252) (lf 121579) (lf 121579))) (node (node (lf 45161092) (lf 26213908510) (lf 45161092) (lf 45161092)) (node (lf 6589009423) (lf 7472852006637598) (lf 6589009423) (lf 6589009423)) (node (lf 6020685853485730830) (lf 7329775102217224) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 31780407)) (node (node (lf 48049811) (lf 26894702664) (lf 48049811) (lf 48049811)) (node (lf 25146779283) (lf 13767000756268) (lf 25146779283) (lf 25146779283)) (node (lf 56994457) (lf 6907838048785420) (lf 56994457) (lf 56994457)) (lf 216337)) (node (node (lf 91811) (lf 12802243720216) (lf 91811) (lf 91811)) (node (lf 8809037429298330) (lf 13768878751802) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 30726757) (lf 12941315307556) (lf 30726757) (lf 30726757)) (lf 217409))) (node (node (node (lf 18632199) (lf 21917349912) (lf 18632199) (lf 18632199)) (node (lf 8245948290253962) (lf 14183076237340) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 60661447) (lf 14523744937002) (lf 60661447) (lf 60661447)) (node (lf 62770895) (lf 6274935689863210) (lf 62770895) (lf 62770895))) (node (node (lf 14179603649670) (lf 13425307579436) (lf 14179603649670) (lf 14179603649670)) (node (lf 23802500751) (lf 7048716735240232) (lf 23802500751) (lf 23802500751)) (node (lf 54894281) (lf 8175849306094600) (lf 54894281) (lf 54894281)) (lf 65400553)) (node (node (lf 40184457) (lf 17070130262094) (lf 40184457) (lf 40184457)) (node (lf 64309909) (lf 12530315455534) (lf 64309909) (lf 64309909)) (node (lf 63003) (lf 6909074999375884) (lf 63003) (lf 63003)) (lf 218397)) (node (node (lf 5298136284355380230) (lf 7473263518194712) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8740697655) (lf 8951011720338490) (lf 8740697655) (lf 8740697655)) (node (lf 118375) (lf 13491876431914) (lf 118375) (lf 118375)) (lf 218445)))) (node (node (node (node (lf 34311) (lf 220075) (lf 34311) (lf 34311)) (node (lf 6587436553) (lf 13766462820380) (lf 6587436553) (lf 6587436553)) (node (lf 25684700847) (lf 17069305272392) (lf 25684700847) (lf 25684700847)) (node (lf 12673603213496360) (lf 14318926078012) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 7048439726935172) (lf 26213891100) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 14641547789) (lf 7259821627168798) (lf 14641547789) (lf 14641547789)) (node (lf 29180138121) (lf 8172413332232200) (lf 29180138121) (lf 29180138121)) (node (lf 32005804208) (lf 8316454725253168) (lf 32005804208) (lf 32005804208))) (node (node (lf 6040083) (lf 14180682603574) (lf 6040083) (lf 6040083)) (node (lf 8385998717799566) (lf 8739903070313512) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 8599858840176788) (lf 8172963624921100) (lf 8599858840176788) (lf 8599858840176788)) (lf 65657020)) (node (node (lf 9998687764228108) (lf 10878095211544) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 65367705) (lf 17065815611438) (lf 65367705) (lf 65367705)) (node (lf 56729760) (lf 12116139991054) (lf 56729760) (lf 56729760)) (lf 199979))) (node (node (node (lf 83603) (lf 197999) (lf 83603) (lf 83603)) (node (lf 46486181) (lf 12805191785500) (lf 46486181) (lf 46486181)) (node (lf 17071677) (lf 9639002118152) (lf 17071677) (lf 17071677)) (node (lf 62248619) (lf 8174203796737060) (lf 62248619) (lf 62248619))) (node (node (lf 72205) (lf 28496930844) (lf 72205) (lf 72205)) (node (lf 31859235469) (lf 7049677465744414) (lf 31859235469) (lf 31859235469)) (node (lf 14651005509) (lf 14315161690120) (lf 14651005509) (lf 14651005509)) (node (lf 65399539) (lf 7331843934292030) (lf 65399539) (lf 65399539))) (node (node (lf 55913093) (lf 26886312000) (lf 55913093) (lf 55913093)) (node (lf 23802239144) (lf 7049679344792620) (lf 23802239144) (lf 23802239144)) (node (lf 126615) (lf 6907425731921932) (lf 126615) (lf 126615)) (lf 201987)) (node (node (lf 13078217176206) (lf 8948670694709272) (lf 13078217176206) (lf 13078217176206)) (node (lf 25685227179) (lf 14592978747446) (lf 25685227179) (lf 25685227179)) (node (lf 118435) (lf 7331425174977550) (lf 118435) (lf 118435)) (lf 214327))) (node (node (node (lf 51712645) (lf 221561) (lf 51712645) (lf 51712645)) (node (lf 5372024291182003210) (lf 24984450076) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 5840189336398889988) (lf 28363014180) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 121517) (lf 8175715625236516) (lf 121517) (lf 121517))) (node (node (lf 20717063) (lf 14594742986782) (lf 20717063) (lf 20717063)) (node (lf 14911036943) (lf 17063668127774) (lf 14911036943) (lf 14911036943)) (node (lf 32132402831) (lf 7330049980126216) (lf 32132402831) (lf 32132402831)) (lf 66974455)) (node (node (lf 6414433838244998) (lf 17069305270339) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 91813) (lf 8950597524426796) (lf 91813) (lf 91813)) (node (lf 65385161) (lf 8385581687526412) (lf 65385161) (lf 65385161)) (lf 205077)) (node (node (lf 10276865685341188) (lf 13764315349016) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 8740173341) (lf 17067426218042) (lf 8740173341) (lf 8740173341)) (node (lf 30722597) (lf 16239850215460) (lf 30722597) (lf 30722597)) (lf 204101))) (node (node (node (lf 52236935) (lf 11841667356696) (lf 52236935) (lf 52236935)) (node (lf 6588487181) (lf 27669338140) (lf 6588487181) (lf 6588487181)) (node (lf 14114132549) (lf 14527771484202) (lf 14114132549) (lf 14114132549)) (node (lf 62758575) (lf 7330466860392490) (lf 62758575) (lf 62758575))) (node (node (lf 12852749) (lf 26217578540) (lf 12852749) (lf 12852749)) (node (lf 32124526247) (lf 8737566608087080) (lf 32124526247) (lf 32124526247)) (node (lf 58963) (lf 8177086256685064) (lf 58963) (lf 58963)) (lf 33355371)) (node (node (lf 7610840062175368) (lf 17483244043348) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 10915272581735446) (lf 8738254608165934) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 108187) (lf 8386818638116876) (lf 108187) (lf 108187)) (lf 215327)) (node (node (lf 5299825684776764422) (lf 8951419473799192) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8740695599) (lf 26863505472) (lf 8740695599) (lf 8740695599)) (node (lf 29150759) (lf 12255731147824) (lf 29150759) (lf 29150759)) (lf 216399)))) (node (node (node (node (lf 69253) (lf 204131) (lf 69253) (lf 69253)) (node (lf 14105727525) (lf 17065010286620) (lf 14105727525) (lf 14105727525)) (node (lf 34275686063) (lf 8951425916250184) (lf 34275686063) (lf 34275686063)) (node (lf 61197993) (lf 16792827258940) (lf 61197993) (lf 61197993))) (node (node (lf 11278859) (lf 23371471900) (lf 11278859) (lf 11278859)) (node (lf 31856089771) (lf 6415534129699870) (lf 31856089771) (lf 31856089771)) (node (lf 7614145052117128) (lf 6202225919532040) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 31736307888) (lf 8388197859500080) (lf 31736307888) (lf 31736307888))) (node (node (lf 47001235) (lf 17068650459190) (lf 47001235) (lf 47001235)) (node (lf 8737021485) (lf 7048854711065644) (lf 8737021485) (lf 8737021485)) (node (lf 36375) (lf 12116139466764) (lf 36375) (lf 36375)) (lf 33355375)) (node (node (lf 9998691925764108) (lf 6415121007530008) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 65360537) (lf 8951010109725742) (lf 65360537) (lf 65360537)) (node (lf 54887) (lf 14315163262990) (lf 54887) (lf 54887)) (lf 208171))) (node (node (node (lf 3412485) (lf 205711) (lf 3412485) (lf 3412485)) (node (lf 61166245) (lf 17065815596060) (lf 61166245) (lf 61166245)) (node (lf 99907) (lf 14527762571272) (lf 99907) (lf 99907)) (node (lf 65918635) (lf 8174478674646052) (lf 65918635) (lf 65918635))) (node (node (lf 20208141) (lf 34134096924) (lf 20208141) (lf 20208141)) (node (lf 8316454742348940) (lf 8738527338591262) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 5984585725245949964) (lf 5851894024521736) (lf 5984585725245949964) (lf 5984585725245949964)) (lf 65399509)) (node (node (lf 8139287) (lf 27691621440) (lf 8139287) (lf 8139287)) (node (lf 10774259678340642) (lf 8738529217639468) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 31765077) (lf 8385169370662924) (lf 31765077) (lf 31765077)) (lf 207763)) (node (node (lf 42286232) (lf 7471064494922776) (lf 42286232) (lf 42286232)) (node (lf 25684694683) (lf 8950598866604086) (lf 25684694683) (lf 25684694683)) (node (lf 124611) (lf 12116141563924) (lf 124611) (lf 124611)) (lf 220475))) (node (node (node (lf 43330181) (lf 210303) (lf 43330181) (lf 43330181)) (node (lf 25144153739) (lf 17479744648220) (lf 25144153739) (lf 25144153739)) (node (lf 15694935983236) (lf 28369305660) (lf 15694935983236) (lf 15694935983236)) (node (lf 17074802255) (lf 8316590553594916) (lf 17074802255) (lf 17074802255))) (node (node (lf 10611334663) (lf 17480961031198) (lf 10611334663) (lf 10611334663)) (node (lf 14914706987) (lf 8951007962242078) (lf 14914706987) (lf 14914706987)) (node (lf 16383207115918) (lf 8174887233413128) (lf 16383207115918) (lf 16383207115918)) (lf 64874167)) (node (node (lf 19253271211028) (lf 28496930892) (lf 19253271211028) (lf 19253271211028)) (node (lf 64317093) (lf 17477865609260) (lf 64317093) (lf 64317093)) (node (lf 47691) (lf 6908250365648908) (lf 47691) (lf 47691)) (lf 214297)) (node (node (lf 10280714512909316) (lf 17062862815256) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 21723960603692) (lf 8739493169369146) (lf 21723960603692) (lf 21723960603692)) (node (lf 61196997) (lf 12254388970534) (lf 61196997) (lf 61196997)) (lf 213321))) (node (node (node (lf 52252295) (lf 20417889816) (lf 52252295) (lf 52252295)) (node (lf 14641550885) (lf 17070110579740) (lf 14641550885) (lf 14641550885)) (node (lf 5912387943877872708) (lf 16795916888106) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 34288291503) (lf 6697972791801898) (lf 34288291503) (lf 34288291503))) (node (node (lf 21258767) (lf 14594746656812) (lf 21258767) (lf 21258767)) (node (lf 25681548967) (lf 7049403930012712) (lf 25681548967) (lf 25681548967)) (node (lf 124627) (lf 5217064030575628) (lf 124627) (lf 124627)) (lf 128747)) (node (node (lf 7616011) (lf 11840162641944) (lf 7616011) (lf 7616011)) (node (lf 48064167) (lf 8738529486074926) (lf 48064167) (lf 48064167)) (node (lf 33609585818) (lf 8316587332369420) (lf 33609585818) (lf 33609585818)) (lf 198949)) (node (node (lf 24607805063) (lf 12528165338140) (lf 24607805063) (lf 24607805063)) (node (lf 17062723119) (lf 17481623703616) (lf 17062723119) (lf 17062723119)) (node (lf 61198023) (lf 14317315465264) (lf 61198023) (lf 61198023)) (lf 214357)))) (node (node (node (node (lf 99973) (lf 201065) (lf 99973) (lf 99973)) (node (lf 44388005) (lf 23102248988) (lf 44388005) (lf 44388005)) (node (lf 34275683999) (lf 17482429013068) (lf 34275683999) (lf 34275683999)) (node (lf 8741766846058664) (lf 16793095694398) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 44898955) (lf 26221245468) (lf 44898955) (lf 44898955)) (node (lf 31859235499) (lf 8737702704864286) (lf 31859235499) (lf 31859235499)) (node (lf 8177645701662856) (lf 11291504691208) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 64874163) (lf 7331843665856572) (lf 64874163) (lf 64874163))) (node (node (lf 11416121877) (lf 25007259706) (lf 11416121877) (lf 11416121877)) (node (lf 17064495) (lf 8737704583912492) (lf 17064495) (lf 17064495)) (node (lf 111303) (lf 13490529011724) (lf 111303) (lf 111303)) (lf 34291182782)) (node (node (lf 10069198377858062) (lf 6133920906631192) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8471737899) (lf 12806267106358) (lf 8471737899) (lf 8471737899)) (node (lf 118501) (lf 8314800894396430) (lf 118501) (lf 118501)) (lf 197939))) (node (node (node (lf 9705989) (lf 205173) (lf 9705989) (lf 9705989)) (node (lf 61166217) (lf 13768341875740) (lf 61166217) (lf 61166217)) (node (lf 102083) (lf 14522663326732) (lf 102083) (lf 102083)) (node (lf 25028547102764) (lf 6908253586874404) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 37033092) (lf 11979107884062) (lf 37033092) (lf 37033092)) (node (lf 6589011495) (lf 14177439088670) (lf 6589011495) (lf 6589011495)) (node (lf 14919441935) (lf 7329637663262728) (lf 14919441935) (lf 14919441935)) (lf 125669)) (node (node (lf 41759383) (lf 33328787520) (lf 41759383) (lf 41759383)) (node (lf 48064147) (lf 14179318136876) (lf 48064147) (lf 48064147)) (node (lf 31765017) (lf 6204150601765900) (lf 31765017) (lf 31765017)) (lf 203021)) (node (node (lf 26147) (lf 12527362665496) (lf 26147) (lf 26147)) (node (lf 6697975103968410) (lf 8739904949361718) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 28627557) (lf 11429486808100) (lf 28627557) (lf 28627557)) (lf 209815))) (node (node (node (lf 69127) (lf 221567) (lf 69127) (lf 69127)) (node (lf 6556273527833738) (lf 28476211228) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 20746823) (lf 14523474927652) (lf 20746823) (lf 20746823)) (node (lf 66969323) (lf 6626778876502054) (lf 66969323) (lf 66969323))) (node (node (lf 23529856647) (lf 26216529960) (lf 23529856647) (lf 23529856647)) (node (lf 14910508559) (lf 6133923054114856) (lf 14910508559) (lf 14910508559)) (node (lf 21274189) (lf 8175711867140104) (lf 21274189) (lf 21274189)) (lf 8953906156129462)) (node (node (lf 42283671) (lf 34142485580) (lf 42283671) (lf 42283671)) (node (lf 84629) (lf 8740315924047916) (lf 84629) (lf 84629)) (node (lf 63059) (lf 8385994004389900) (lf 63059) (lf 63059)) (lf 211229)) (node (node (lf 60119717) (lf 8950594840072216) (lf 60119717) (lf 60119717)) (node (lf 96955) (lf 17067426224186) (lf 96955) (lf 96955)) (node (lf 62245541) (lf 12117486886954) (lf 62245541) (lf 62245541)) (lf 211277))) (node (node (node (lf 6558213) (lf 13770107686936) (lf 6558213) (lf 6558213)) (node (lf 8200149541) (lf 17488066179100) (lf 8200149541) (lf 8200149541)) (node (lf 31325523653) (lf 11013942417416) (lf 31325523653) (lf 31325523653)) (node (lf 62771921) (lf 8316453919946794) (lf 62771921) (lf 62771921))) (node (node (lf 21258761) (lf 13425308103726) (lf 21258761) (lf 21258761)) (node (lf 32128196267) (lf 14178781265960) (lf 32128196267) (lf 32128196267)) (node (lf 15725791765) (lf 6202226456402956) (lf 15725791765) (lf 15725791765)) (lf 66975419)) (node (node (lf 41760395) (lf 20417886232) (lf 41760395) (lf 41760395)) (node (lf 25683650215) (lf 14179586572334) (lf 25683650215) (lf 25683650215)) (node (lf 48719) (lf 8177086793555980) (lf 48719) (lf 48719)) (lf 207141)) (node (node (lf 8104935923207842) (lf 21226339356) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 17062196791) (lf 34124372032) (lf 17062196791) (lf 17062196791)) (node (lf 64868007) (lf 16791216646192) (lf 64868007) (lf 64868007)) (lf 214359))))) (node (node (node (node (node (lf 34309) (lf 215387) (lf 34309) (lf 34309)) (node (lf 6587436581) (lf 11842310131740) (lf 6587436581) (lf 6587436581)) (node (lf 17062194735) (lf 17483234322496) (lf 17062194735) (lf 17062194735)) (node (lf 16267907625) (lf 16379168218162) (lf 16267907625) (lf 16267907625))) (node (node (lf 11565309168772) (lf 17068642594840) (lf 11565309168772) (lf 11565309168772)) (node (lf 14642600461) (lf 11840973199390) (lf 14642600461) (lf 14642600461)) (node (lf 31329718981) (lf 6694669693491208) (lf 31329718981) (lf 31329718981)) (node (lf 62235313) (lf 6909079831214128) (lf 62235313) (lf 62235313))) (node (node (lf 18702447680520) (lf 26220199990) (lf 18702447680520) (lf 18702447680520)) (node (lf 32128196239) (lf 14591099705384) (lf 32128196239) (lf 32128196239)) (node (lf 16796599297220) (lf 11015017211916) (lf 16796599297220) (lf 16796599297220)) (lf 64346813)) (node (node (lf 8194897429) (lf 17062862796824) (lf 8194897429) (lf 8194897429)) (node (lf 127671) (lf 8739491558756398) (lf 127671) (lf 127671)) (node (lf 56729760) (lf 8390117173024780) (lf 56729760) (lf 56729760)) (lf 204071))) (node (node (node (lf 75403) (lf 203117) (lf 75403) (lf 75403)) (node (lf 44387977) (lf 17065547159580) (lf 44387977) (lf 44387977)) (node (lf 17480431525022) (lf 8951426721556558) (lf 17480431525022) (lf 17480431525022)) (node (lf 29152811) (lf 16798732839016) (lf 29152811) (lf 29152811))) (node (node (lf 44906123) (lf 42768412) (lf 44906123) (lf 44906123)) (node (lf 31856089741) (lf 8738252460682270) (lf 31856089741) (lf 31856089741)) (node (lf 54367883) (lf 12940772145160) (lf 54367883) (lf 54367883)) (node (lf 13096848487663700) (lf 8319479992864828) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 55913107) (lf 17067437518906) (lf 55913107) (lf 55913107)) (node (lf 46489261) (lf 8738254339730476) (lf 46489261) (lf 46489261)) (node (lf 108183) (lf 6203738284902412) (lf 108183) (lf 108183)) (lf 100724800)) (node (node (lf 25677872783) (lf 7259820821862424) (lf 25677872783) (lf 25677872783)) (node (lf 5660817894048293914) (lf 13768341880886) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 120551) (lf 6697969033705486) (lf 120551) (lf 120551)) (lf 208179))) (node (node (node (lf 37032581) (lf 214393) (lf 37032581) (lf 37032581)) (node (lf 5372024291182269986) (lf 17479207775260) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 10353936901) (lf 16236615345676) (lf 10353936901) (lf 10353936901)) (node (lf 62248621) (lf 6697971986495524) (lf 62248621) (lf 62248621))) (node (node (lf 73231) (lf 13770109259806) (lf 73231) (lf 73231)) (node (lf 14911036967) (lf 8739489411272734) (lf 14911036967) (lf 14911036967)) (node (lf 6020685853350202382) (lf 8174200038640648) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 33353319)) (node (node (lf 41758343) (lf 14183106911304) (lf 41758343) (lf 41758343)) (node (lf 32664022707) (lf 7261747651579948) (lf 32664022707) (lf 32664022707)) (node (lf 111305) (lf 7330050516997132) (lf 111305) (lf 111305)) (lf 218385)) (node (node (lf 84517) (lf 7260782894543896) (lf 84517) (lf 84517)) (node (lf 8809174868251802) (lf 24984453178) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 28625477) (lf 13078754262052) (lf 28625477) (lf 28625477)) (lf 219457))) (node (node (node (lf 37556871) (lf 26212317208) (lf 37556871) (lf 37556871)) (node (lf 88621) (lf 14595394670620) (lf 88621) (lf 88621)) (node (lf 8106588688450694) (lf 14525087119402) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62770863) (lf 6626779413372970) (lf 62770863) (lf 62770863))) (node (node (lf 14179607584394) (lf 23102248995) (lf 14179607584394) (lf 14179607584394)) (node (lf 32124526251) (lf 11842318522408) (lf 32124526251) (lf 32124526251)) (node (lf 107215) (lf 7331836686534664) (lf 107215) (lf 107215)) (lf 65393369)) (node (node (lf 42283657) (lf 17482447125582) (lf 42283657) (lf 42283657)) (node (lf 16792832002196) (lf 7049404735319086) (lf 16792832002196) (lf 16792832002196)) (node (lf 6237280849675981850) (lf 7331287467587596) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 220445)) (node (node (lf 5299825684777029154) (lf 8739900922829848) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8740697647) (lf 8740317803096122) (lf 8740697647) (lf 8740697647)) (node (lf 29151847) (lf 15965777612842) (lf 29151847) (lf 29151847)) (lf 210255)))) (node (node (node (node (lf 9739) (lf 197987) (lf 9739) (lf 9739)) (node (lf 14105727527) (lf 22568521756) (lf 14105727527) (lf 14105727527)) (node (lf 25684700831) (lf 17481623705672) (lf 25684700831) (lf 25684700831)) (node (lf 6489412817325690920) (lf 15968193531964) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 13766483841670) (lf 22591328284) (lf 13766483841670) (lf 13766483841670)) (node (lf 14645746189) (lf 7470927861274654) (lf 14645746189) (lf 14645746189)) (node (lf 31327621769) (lf 8383519566338056) (lf 31327621769) (lf 31327621769)) (node (lf 16386971771056) (lf 8597929704060976) (lf 16386971771056) (lf 16386971771056))) (node (node (lf 13380115) (lf 14182432414774) (lf 13380115) (lf 13380115)) (node (lf 8386960926004366) (lf 8740315387177000) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 45591) (lf 11291505739788) (lf 45591) (lf 45591)) (lf 33618516156)) (node (node (lf 9998691925767188) (lf 7469964983286808) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 86681) (lf 17478134044718) (lf 86681) (lf 86681)) (node (lf 52837) (lf 12253578945550) (lf 52837) (lf 52837)) (lf 203051))) (node (node (node (lf 99987) (lf 201071) (lf 99987) (lf 99987)) (node (lf 23800924809) (lf 23370685468) (lf 23800924809) (lf 23800924809)) (node (lf 17071665) (lf 28361953288) (lf 17071665) (lf 17071665)) (node (lf 65920747) (lf 6204153822991396) (lf 65920747) (lf 65920747))) (node (node (lf 10342373899) (lf 28505319452) (lf 10342373899) (lf 10342373899)) (node (lf 6626779844921484) (lf 12803049026590) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 14649952781) (lf 15964429144072) (lf 14649952781) (lf 14649952781)) (node (lf 64349909) (lf 8176268870715454) (lf 64349909) (lf 64349909))) (node (node (lf 14588969297028) (lf 26894700608) (lf 14588969297028) (lf 14588969297028)) (node (lf 91699) (lf 12804928074796) (lf 91699) (lf 91699)) (node (lf 16934037458070) (lf 7329638200133644) (lf 16934037458070) (lf 16934037458070)) (lf 203659)) (node (node (lf 13078217174158) (lf 6415533324393496) (lf 13078217174158) (lf 13078217174158)) (node (lf 25416263339) (lf 17479207780406) (lf 25416263339) (lf 25416263339)) (node (lf 124651) (lf 8386956345506830) (lf 124651) (lf 124651)) (lf 210235))) (node (node (node (lf 39131781) (lf 199555) (lf 39131781) (lf 39131781)) (node (lf 25144679083) (lf 14181197181980) (lf 25144679083) (lf 25144679083)) (node (lf 5840189336935760900) (lf 28364587050) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 62245549) (lf 8316453114640420) (lf 62245549) (lf 62245549))) (node (node (lf 12336655) (lf 17063668106782) (lf 12336655) (lf 12336655)) (node (lf 8468059687) (lf 17475986561054) (lf 8468059687) (lf 8468059687)) (node (lf 16383207118022) (lf 6626774849970184) (lf 16383207118022) (lf 16383207118022)) (lf 65400551)) (node (node (lf 78361) (lf 17069324955720) (lf 78361) (lf 78361)) (node (lf 91797) (lf 14179318143020) (lf 91797) (lf 91797)) (node (lf 56988313) (lf 6274931663331340) (lf 56988313) (lf 56988313)) (lf 206101)) (node (node (lf 10280714513697314) (lf 20421050392) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 8202770973) (lf 17479744651322) (lf 8202770973) (lf 8202770973)) (node (lf 26511909) (lf 16377289169956) (lf 26511909) (lf 26511909)) (lf 206149))) (node (node (node (lf 43851399) (lf 13423423281176) (lf 43851399) (lf 43851399)) (node (lf 14642600491) (lf 28476217372) (lf 14642600491) (lf 14642600491)) (node (lf 10890807817) (lf 15971283161130) (lf 10890807817) (lf 10890807817)) (node (lf 34288293583) (lf 8174891796815914) (lf 34288293583) (lf 34288293583))) (node (node (lf 21241357) (lf 13767023562796) (lf 21241357) (lf 21241357)) (node (lf 25682075279) (lf 8948672842192936) (lf 25682075279) (lf 25682075279)) (node (lf 42515) (lf 8317823746088968) (lf 42515) (lf 42515)) (lf 33355323)) (node (node (lf 79387) (lf 17483252431956) (lf 79387) (lf 79387)) (node (lf 10915271640894486) (lf 8949360842271790) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 128715) (lf 8597924872222732) (lf 128715) (lf 128715)) (lf 217375)) (node (node (lf 24607806119) (lf 8953893374980120) (lf 24607806119) (lf 24607806119)) (node (lf 8740695583) (lf 14183076237376) (lf 8740695583) (lf 8740695583)) (node (lf 27037223) (lf 12942925920304) (lf 27037223) (lf 27037223)) (lf 221519)))) (node (node (node (node (lf 71301) (lf 207203) (lf 71301) (lf 71301)) (node (lf 14103628297) (lf 17477328719900) (lf 14103628297) (lf 14103628297)) (node (lf 34275686047) (lf 8953899817431112) (lf 34275686047) (lf 34275686047)) (node (lf 65393381) (lf 15968461967422) (lf 65393381) (lf 65393381))) (node (node (lf 11279883) (lf 24470383644) (lf 11279883) (lf 11279883)) (node (lf 25412589221) (lf 6556271619103774) (lf 25412589221) (lf 25412589221)) (node (lf 8177095005538440) (lf 6624438387743752) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 124531) (lf 8316454993688626) (lf 124531) (lf 124531))) (node (node (lf 7400970914441363) (lf 17479207775267) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 12869165) (lf 11980294347820) (lf 12869165) (lf 12869165)) (node (lf 60951) (lf 12253578421260) (lf 60951) (lf 60951)) (lf 33349183)) (node (node (lf 81439) (lf 11565289984024) (lf 81439) (lf 81439)) (node (lf 33333792920) (lf 8740316192483374) (lf 33333792920) (lf 33333792920)) (node (lf 58983) (lf 15964430716942) (lf 58983) (lf 58983)) (lf 201009))) (node (node (node (lf 9703941) (lf 209263) (lf 9703941) (lf 9703941)) (node (lf 31317117577) (lf 17478134029340) (lf 31317117577) (lf 31317117577)) (node (lf 35395) (lf 14311929716744) (lf 35395) (lf 35395)) (node (lf 61707947) (lf 8315216164049956) (lf 61707947) (lf 61707947))) (node (node (lf 10346576397) (lf 34142485532) (lf 10346576397) (lf 10346576397)) (node (lf 8316454338906252) (lf 8949633572697118) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 5984586550283113484) (lf 5992631513925640) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 127733)) (node (node (lf 14430743) (lf 27700010048) (lf 14430743) (lf 14430743)) (node (lf 10774259140674578) (lf 8949635451745324) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 23374361) (lf 8596275604768780) (lf 23374361) (lf 23374361)) (lf 208131)) (node (node (lf 18979) (lf 8737701899557912) (lf 18979) (lf 18979)) (node (lf 33738815147) (lf 14592978753590) (lf 33738815147) (lf 33738815147)) (node (lf 124579) (lf 12940775290900) (lf 124579) (lf 124579)) (lf 198973))) (node (node (node (lf 51718789) (lf 211867) (lf 51718789) (lf 51718789)) (node (lf 31586604683) (lf 26862452764) (lf 31586604683) (lf 31586604683)) (node (lf 8036632260609156) (lf 28369829950) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 17074789935) (lf 8317827504185380) (lf 17074789935) (lf 17074789935))) (node (node (lf 10615537167) (lf 11842341328936) (lf 10615537167) (lf 10615537167)) (node (lf 14910510607) (lf 8740314044999710) (lf 14910510607) (lf 14910510607)) (node (lf 16383071587470) (lf 7330599735944200) (lf 16383071587470) (lf 16383071587470)) (lf 66973415)) (node (node (lf 19253271211016) (lf 28505319500) (lf 19253271211016) (lf 19253271211016)) (node (lf 96933) (lf 7473266202549292) (lf 96933) (lf 96933)) (node (lf 63069) (lf 7330462833860620) (lf 63069) (lf 63069)) (lf 217369)) (node (node (lf 45437605) (lf 17475181248536) (lf 45437605) (lf 45437605)) (node (lf 21723557156892) (lf 8950599403475002) (lf 21723557156892) (lf 21723557156892)) (node (lf 61196965) (lf 12941583743014) (lf 61196965) (lf 61196965)) (lf 214345))) (node (node (node (lf 70153) (lf 21917368344) (lf 70153) (lf 70153)) (node (lf 8199099917) (lf 17482429013020) (lf 8199099917) (lf 8199099917)) (node (lf 5911824443228325896) (lf 14525088692272) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62773993) (lf 6909079025907754) (lf 62773993) (lf 62773993))) (node (node (lf 12851721) (lf 17068647837740) (lf 12851721) (lf 12851721)) (node (lf 23533014671) (lf 12804388058152) (lf 23533014671) (lf 23533014671)) (node (lf 108179) (lf 11014211902476) (lf 108179) (lf 108179)) (lf 128699)) (node (node (lf 15481371) (lf 11977602119704) (lf 15481371) (lf 15481371)) (node (lf 50163367) (lf 8949635720180782) (lf 50163367) (lf 50163367)) (node (lf 24422989) (lf 7331837223405580) (lf 24422989) (lf 24422989)) (lf 199973)) (node (node (lf 31052357287) (lf 12803044293660) (lf 31052357287) (lf 31052357287)) (node (lf 17062723103) (lf 27669338176) (lf 17062723103) (lf 17062723103)) (node (lf 61197991) (lf 15966582919216) (lf 61197991) (lf 61197991)) (lf 217429)))) (node (node (node (node (lf 71303) (lf 204137) (lf 71303) (lf 71303)) (node (lf 22726658697) (lf 13766999693340) (lf 22726658697) (lf 22726658697)) (node (lf 34275679903) (lf 17070915889228) (lf 34275679903) (lf 34275679903)) (node (lf 120427) (lf 14319999819844) (lf 120427) (lf 120427))) (node (node (lf 53287563) (lf 42762268) (lf 53287563) (lf 53287563)) (node (lf 31855040141) (lf 8948808938970142) (lf 31855040141) (lf 31855040141)) (node (lf 104011) (lf 11428943645704) (lf 104011) (lf 104011)) (node (lf 65922739) (lf 8176268602279996) (lf 65922739) (lf 65922739))) (node (node (lf 11416119813) (lf 26221248570) (lf 11416119813) (lf 11416119813)) (node (lf 12868137) (lf 8948810818018348) (lf 12868137) (lf 12868137)) (node (lf 126681) (lf 14315162738700) (lf 126681) (lf 126681)) (lf 34291178686)) (node (node (lf 10069198377856014) (lf 6556133374842904) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 8202774059) (lf 12806270252086) (lf 8202774059) (lf 8202774059)) (node (lf 120549) (lf 6626363338413070) (lf 120549) (lf 120549)) (lf 199987))) (node (node (node (lf 18094597) (lf 207221) (lf 18094597) (lf 18094597)) (node (lf 8174891678910600) (lf 24447577116) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 104131) (lf 14523468636172) (lf 104131) (lf 104131)) (node (lf 12814616116631596) (lf 7330466055086116) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 23122482308) (lf 12803741611038) (lf 23122482308) (lf 23122482308)) (node (lf 6589011471) (lf 14589757521950) (lf 6589011471) (lf 6589011471)) (node (lf 6020685853485732934) (lf 8174062599686152) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 125653)) (node (node (lf 40185479) (lf 33337176128) (lf 40185479) (lf 40185479)) (node (lf 63794867) (lf 14591636570156) (lf 63794867) (lf 63794867)) (node (lf 111317) (lf 6274519346467852) (lf 111317) (lf 111317)) (lf 211217)) (node (node (lf 84643) (lf 8949357889481752) (lf 84643) (lf 84643)) (node (lf 8809175004832938) (lf 8951011183467574) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 30724709) (lf 11704364717092) (lf 30724709) (lf 30724709)) (lf 211265))) (node (node (node (lf 10228231) (lf 205185) (lf 10228231) (lf 10228231)) (node (lf 8245948290520738) (lf 33317486620) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 5876288089845695494) (lf 14525085546532) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 62772943) (lf 8174891259944998) (lf 62772943) (lf 62772943))) (node (node (lf 27829026447) (lf 11980317154348) (lf 27829026447) (lf 27829026447)) (node (lf 14914706959) (lf 6415398032922664) (lf 14914706959) (lf 14914706959)) (node (lf 21274185) (lf 8316449356544008) (lf 21274185) (lf 21274185)) (lf 127609)) (node (node (lf 40185481) (lf 14596220692558) (lf 40185481) (lf 40185481)) (node (lf 125605) (lf 8951422158153772) (lf 125605) (lf 125605)) (node (lf 42523) (lf 8597100238495756) (lf 42523) (lf 42523)) (lf 212253)) (node (node (lf 8033879178167428) (lf 14588952221720) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 49641133) (lf 17479744657466) (lf 49641133) (lf 49641133)) (node (lf 64342725) (lf 12254925841450) (lf 64342725) (lf 64342725)) (lf 212301))) (node (node (node (lf 10760713) (lf 26212341784) (lf 10760713) (lf 10760713)) (node (lf 6588484109) (lf 6063278089326622) (lf 6588484109) (lf 6588484109)) (node (lf 28104298121) (lf 5779876012365832) (lf 28104298121) (lf 28104298121)) (node (lf 62771889) (lf 8386822664648746) (lf 62771889) (lf 62771889))) (node (node (lf 18698143799304) (lf 23371481134) (lf 18698143799304) (lf 18698143799304)) (node (lf 32123999887) (lf 14591099699240) (lf 32123999887) (lf 32123999887)) (node (lf 6128983214411523140) (lf 6624438924614668) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 65922747)) (node (node (lf 49102491) (lf 13764315330584) (lf 49102491) (lf 49102491)) (node (lf 33199842983) (lf 14591905005614) (lf 33199842983) (lf 33199842983)) (node (lf 65119) (lf 8317824282959884) (lf 65119) (lf 65119)) (lf 208165)) (node (node (lf 8104385361822854) (lf 14177439071260) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 8471207455) (lf 14596199980096) (lf 8471207455) (lf 8471207455)) (node (lf 60657319) (lf 12943194355762) (lf 60657319) (lf 60657319)) (lf 217431))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6807e772999a0dd840a66b8b763c68f1e3958e5e3c18f420f383d277986d60059932671852e2cc8c4e19c99e21cc873e18399b61549dcd14bd9ae7988b763c78e5e3d0801a01f9dca1a9852e77346a766280aa102801a666837601f9dca11a99da2f48b763c68e563c183ce1b599c677999320f480ba41786a618399e232d897625781c52ddd98a02a846a6768bd2006807e772999a794840a2dd8376123848a2cc801200783d20ed86713a5c3763c08f160f4801212446a71a98126006807e772999a0dd9e523a58f063958f1a1228b771cf8b753a5c1267958e96006807e772998a666837679480aa10283ce77986d21b5993267181b218399e231384923c68f1e3958e5e4178f4232c8e26212852f1cc852d799cf1e2fc9de5795d98a79580a9798c3ae02a4e9702a83ae3a5455302a846a01f855234a5e5f31399e13a5d98a02a8e96795cbd211a99d93a5c126006999a0dd9e5201f9dca79587321228f1a3958f0666280aa1029de664c81321ae99362dd9916006999a0dd807e3a599a5795c01a01f9dca773c01a666807e66986ae1a699b677399ad411c596192401b4118c66006504702a846a01f801a3168d1d006c6ae66d801a1a699ae1cd99c602a83ae1cc807e669837e12f84c617d902b04e8e6364c81da645401b00686a5394d9b6321c8561ea495f0d39959006c01a14bc0aa10e998a0dc86be1ae99e664d8d320878671006c0aa102843a662846a6768bd23cf8e563c19e5a3ce8e524119036794807e669837e006858a1639932678814631984c214d853267799162de8c1a2348c862578e6a673401b79580aa10e998a3cf8e563c18372102846a6768bd20f480c264c81460069e5a3d18e6240a8f3a39490463db9e520df8b7e34c8b3630f84c214b853614c99b667799161eb81663215e5b0dc85760f383d21b580c267185f664c5e571af99e5794c4ce1ab99b601f99a6135999a141991604e9e4f0288185382cc6a2ba413f382813d791c9f227e9e2e673489f21b8b9627e889d2a0ca822854b771ab99b502ac6ae66d86be6798b7601980a264580b267380aa7919935792d09e3ce5e4727e8b960c49e4678f821e1a95e4734c86a5790c2ae39dce763ad4b771ab86be2dd8e2178fcd520919e1731f907d2ddc6ba64d86ae66d86be679837e2ee83be14d869a6669e1666b83761cf8d3208786722dd9e3b3d090863c75e373108bce31e8b36411909e4075e3318199c578bc87622c5e2b03a8a5d789cf9a787d06a41e504b31e864a7879049788c0de0ff5e1f4288f2d786c3f60fe803e2d384c9785d99a01f99a6772857e78580de64c4e972188e95785d99a01f99a60df857677285820ff8bf66785e037808491784ce724155e0f4278f01782c3d203099312fcce5e3c2499b2cd8e7240c40e321e80e22668bf22335def77b9999781cc461234b77133807e2dd99a5780cf1639490467635deb21886492ddcb76123991631185566774b7704a84da122407f01f8b7510dcf064288f1905cc4360df85c277a83be2ce8b3e05c5deb00a802e0ff8b4e1304e9f087866516cc59e666857616d85b277a4e970c4812a13b87a61228e7b1508f6d39ac87602c8bc622a4c7f39a8e9d150d09e3c543b73c190a23cf41730ff803e130407f01f99ce2f1854a677854266d8546645852266683b631184ce1ae993605c86a71a699ad05cc0760c4887604a83761cf821e1258f163948e9609189f222c407f1519916148999a04a854a6778c460dd854266d84ce2e3895e01f99ae1cf8c7e125407f01f886e1a986aa64d99e60c489fa05c889e39e8f974218f952ddc45a0df9dfe6738b7600b806602880aa64599361a686be1ab99ae67999b60de821e34c89fa0c482463a58e523ce86721cc873e1cd999a67185c612e4b771169dfe673837e0ef86ba1a686be1ab8b3e2dd993666b99e666d821e27e837a34c8d5241d8e523ce86721cc873e1cd999a67185c612f5dff0df80b22f183bd77ed0863bc5df72e480820ea5df331b81521315def1d799b577ad932678814631984c131fcc7e3c5909e4115de70dd80c216883d1778ce7e777d0ae3b45ddb2ed8e11074ca323b690923fe41cf073803e0745dd702f8bd20f45dd32c18e362b7899d773c4d61cf96253ecd0723ec5dcb66299a615e999965fc9e229f8a5d243c41e103997d23ec90e23e8a5d771cc6a1304e033808dfe2dc5d877618362770c2fa018493b2f483d524bc93a28e892d76fc8762828bbe22c4c1f2df8dc23074c5f3188c5e2ba5dbb4298fe576dcaf2280831a76ccfea76bd0923b05dab2508965769ca8e2718b09768cdee12787be1e15d9f37e8e3d766cc661325d972c08a7a09a833e764c2ae42dced242b8ea11dfcee240690b51d8c76205384c51dec77e2b98779763cc4631e5d8b2f38c4e32d5d870a182f60d85d83182840575fcb020b89d7175ecc8e3278b7175dc2fe0d55d731f79d6f09c833504fc13604f8ae975ac37616a873a1235d670db83a1) (ReplayFast.packedGroup 6 0x2f6858703083d9101c59e1ce848e1228b2a00483d90f5c04e00c8179085c552006997a0db86a26798b9a1a7993602083aa3bc90864138eea4278f161a599b60319916085858666283d61058405161c0c60e286ea1a480420fd85da17485c267899c639799990f5d916085869e64d8696154801a65e836e1a899e62e680820ea8ef2421904e3ba909e3c080c616185920f58bd2101c40667643d70e2801a65e836e22684ca01381461a499321b480c20f5489b006997a0db85761729e09164d9163c5801a65e836e666812a16484923118c4e6778cf66784593666801a15d85a6678865a33d856d161d916085869e64d869666d8312154801a65e836e1a899e62e680820ea8ef641a8e9a3bc90864138eea4278f163c080c630f8586164999a124857616999e2315856e196459330f801a65e8b9a3168c7a67745872d88b3e006997a020838a0db8012007812a091999a27c89fa31999ce67888b22f680320f586d21a442171a799361a599b60c48552006997a0db86a26798b9a02083aa3bd906a3a680c60e2840a11d84421c199da662869200c805e085824627e99ce27c8bd2006997a0db8b9a02083aa3bb90a240e88a62348c1d15fc5261314553031869e64d86a26798552006997a0db8b9a02083aa3bc9086413840637099d9154cd2e006997a0db8b9a02083aa3bd906a41e8d49101c01a65e8b9a33f8d0a79440c70e2801a65e836e61a99a6031840a103842a66299da1ba8bee100803e01080ea03984061a4869e1a88b422d78d3a64d99e639c8a5e0208b9a0ea8dce3be8c3a40588d223e8f9e67384b721b89fa2264407669801a65e80c6103998a10286ea0e2842a6768bee10080de64c804a0fe85760db87321a1869e1a586a264d99b667980822e6840613e999a0ea84b63ba8ef22dc909e4218ba23c58f7239499dd101c36e134812e12281273c790863bc83a9031d9a603181261cc840615d858666685523d5801a65e8bf62fb99e26768b8615f458766980c6049840615d801a65e85ea1d78a0a67144071cc86ea0e2801a65e85520fd84061148bf667699e22e1857e666875e1d999b667184fa16589f515fc01a65e836e1348582313848e3c790863bc839d154c732006997a00a803e03799321a599b61548eea3bc909e4218f163dc8586666857e04b8b75161c01a65e84fa1d999c61648e5267781da645853e05d412703186ea669838a006997a0db85860498c864208e726198d366798b9a1a5839e66d8eee4288f2e77a5867049838a1ba9082132999a39c85861a4869601099b610185522f28bf63ba99e24278c4e41689f632c99c63898845420c38a2d38b5e101902b0108691321d9a603181261ba85860e28c8640a8042037869264c86962d799b639c85523ba909e3c5908266685ea27d99c5321d9a603181261ba85860e2801a65e836e2d38bee39c99da32186962e1999a0e799b627d8eea671909e1808f1664c908304b895d40ad9a603186ea1618c866668f571d1801a65e84d21ba838a1548eea4278f16257812e64c9d8218099e26718e5f3139d69321d9a603186ea161801a65e85ea6718696282d9b613e89f7154885639741271ba85860e2803e01381261a486962d499b610185523ba909e3c5895e66685ee40a495f006997a13e836e1248b76313873a78c99e1161c38a15d85861ecc03e01384062d48691161c5760e285861018042037869264c8b5e15f895d161c5762d38bf613299e21609999031d9a60e2998a03185761629dca163858664c99e26718146319876613240c766980c64278eea15487471a599b5154c01a65e84fa15486a267947432ec801a65e80660228082673993621d8a0a22c45530db8b9a0e740c766299a6197838a006997a0db8f023c5869e1a586a264d99b6679808213e839a3bc90864138c861ec999a42087461ce8742154801a65e836e020839a3bd906a41e8b9a61b986679184922ca8b3231483ce0f48d4a35480c636289f61b68ace3d590a64025e47006997a2e6836e004812a0f499162cb8bd235499da27e8ba267380a67914553006997a2e699a613e85511ecc01a65e836e66999b613e80820e68ef2421904e2e687b23198c5a79447b3006997a0db99a666d84fa020839a3bc90863dc9e5664581da64c814613184ca1ec8571795c01a65e836e66984fa020839a3bd906a41e8ef2421904e2e6813a13184ca14f9e5217f993203083d22cb8d5227e817a02999cd794d9de6789dcf3108c79321c01a65e836e66984fa64d80820e68ef24218f7266287324208c8666650833c58f02123848a2ca80120f44c871cc876632199c5394c732006997a0db9e0666687661d78e526714e73006997a13384d21319999397ceee4288f2e1924e573bc90863dc87a92ddc36e1348489257c4ca66647b317d84c614f99c6133853a64599b60c488561ec46a734299d9154dd8e67740ab03a8401006c0aa10e801914bce72420407f0c18302018401b1a6998a02a846a6768bd2)) (q (ReplayFast.packedGroup 6 0x4b80c208584990e4c0c666b813e6798d32006997a00399c615d836e17285c2173993266299e21b580c22f6866a0ed83d904fc01a65e839204f8b922e183971a999dd0e4c00e671857603199ae006997a0db8b2a062998a1b5855a67885ce17983966669932677874a03083da3c190a23c688b20e4455b03199ae00399c631099de15687360e4455b15d801a65e836e062998a2ca80c666b800e67186d6313999a172993203083da3c190a23cf8b3219a418b17085da797999904fc00e671857603199ae006997a0db813e06286d666285c217685d666699e264c874a2f3812e676849a3c78d0a42199de3bc84ea156418b06299e2176998a2f48cfe676418b2cb800e671857603199ae006997a0db8bda66285c2175999a64c874a04b849a3c790863d0866904fc13e677839606299e10e5c00e671857603199ae006997a0db85ce17685e6666998a64c85861b580c23c78bf20f6418b04f99de00399c615d80c666b801a65e836e0e590a23c6858666685ca170993266280c21b5818a0f645870db874a13a9e050e5c00e671857641783d504fc74234299da04f839338399b5062cf0a38b90864188cb104fc00e67180c666b801a65e836e04f84e266685ca170993266280c21b5841624e889a0e9413f03199ae006997a00399c61cd85760db83aa3ba909e3c08f161238d2e666998a17286d61619931049c3da0048499003c576006997a0db860e04f999a00384ce13484ea13884e60e599a667799b664585d217785e26629932678812e3138bda062849a3c7908640986b603199ae006997a0db99e60498d322cd418b006997a04f999a00384ea67784d2669860e174998a17899e22f68c4e177993204b80c2139991613899b60e58392133857603199ae0db8e0e6798d320498b3640c8f7a3c48e6e0f68662009412761a886e67380a6049413f183801a65e85c617a99a61039989003c60e006997a0db800e4218f1e06299a6103998a1818602321400f03199ae006997a0db8ef2409875a04f85d2178998a6788c4e2f6800e679855a23199dd003c36e34c800e0ea455b006997a0db855904fc75a3d08ef2183801a65e836e669840e662860618099e264c8c823ca8f7a415813e794455b1b09df664d413f03199ae006997a0db986a2d899e634c83aa002808201e867264d99161cf99b6156813d2d8c01a65e836e231c7420ea475b3d080c666b801a65e836e2c98b9a679875a64d821e19c873e1ad99b51d6c01a65e8b9a1b099e5183c01a65e836e183998a17485ea1818602669999a67899321348c823c790863bc8e51183c01a65e875a66688c667784ea18348c72d888c666d4b631d6999a006997a138860d231ce5e183c75a666801a65e8e522d88eea64c909e18388c66784e5f1d6999a03199ae006997a0db84d266985de17899326788c4e2f69de63c08f0642790a23ba902238399e62e68d320e9800f0038b351d6c0c666b801a65e838617185fa66999e22f69e5a3c0909e3ba8e5213f84fa140991666d99de1d68d39394c01a65e836e0e6839e019808a0208b9a673993676f99e534ecc5a04e853e1314d370538ae9062c5e279781891ecc38a1ec418b006997a0db8576177849204b9931060c18200b818934bc57617088b266646ff0e28d3a1bf902a10048c731388c5321d9e264c8c8331385ae04b8491307c5d62fb844a7884b6303085a20db8b620f48b1e2ca839e1d188f92d8c36e3c08f0642790a23ba8f1a0e78b2223e4a0b28e8a3e77449f741a8f7523ec12e1688491231c5a62f68e95101c14610148b3006997a138836e397848a678812e17999311d7cc4232042172ca83d9031c0c619d821504fc09e049c13e06140c7085801a65e80c6677812614584ea77b4127006997a1d78082049475f006997a1a899e62e682161cc836e0ea8ef24218f7222c999a1d7876666d99c621687a922ccef2421904e03199de006997a1a899e62e69d8d1d1c5423ba45bf4058f9d101c5ca13041271a79935031c2161cc80c6101852a666854e645812a006997a01e84ce049440708580c60e2801a65e84061d7876631699b66718746130813a051991664c851233d99e276785be38b963d1d1c2161d799b61d980c617085ce1d19989226de0e3ba474767899c6006997a34286526769d9e105885a15fce2e5804407006997a66684061388745101c57e019802a66682161cc80c60e2801a65e836e3428cf667699e22268c4e3ba909e3c5848e15d85a6101457f1a5857d226c01a65e85b32e185930db83a915fc0c6085999a1cc818a645812a006997a01e99b613881270db8cf6678857e3138126125457f006997a2e186a5154c8c624d440766284420fd43d738b8cb1085c0c60e2801a65e869666d821614484e2145991666699de04e8c5a15f4217006997a1a899e62e6869e64d80821a599b6031838a0db83aa3ba909e3c08f1615482160f586921b486e61ba99c66628406666852604e857e12e85b231985ca6789932) (ReplayFast.packedGroup 6 0x28c50633698dae2dc505f274905b2a38b09415d0b2413d0723f6503304082ad40acd7e3854feb3fa83aa2a5872d3fad5be571940e3fa94fe75f8ede41c8fda3c8cb023c84feb0ea8fea0d9872d409c23a0aa50230ea8e4a5764feb50395be2c48a622a38a9629f95ca4c995d609b89d62bc823a0aa8ea64298fe628088865734f9f3248f7735e8e113dcc3aa5768e4a5714f5b0958a153d5c9ea2ba4f4704082a53cfcc8a37a8e11049c9e20494ee73e48ee53ced0923d64f034248ea9365cd9e3658b710eac70e3c094fe50395c656f9d7e3b790723f683aa5778afe2a48f232c289b227389d257395d2572894206888ba2604f031c385e20d98a920ea95de3c095bd3c6c7923c3cdee3854f034c9826e364940e2bf8b0a27489ce5738182572811e5748d670598a7604088ba61682ae28c8ea242b8ff50eac3aa5714c2f37d8df22dc4a0f27a8df235046e72788a1514ecf8e14e8339161c9e228343ab3788f0246c91ae35b8d9a2a48dd2503858653f8d660ea95d63c389e238d8be23668cba3358c2e2dc88421b98d413c0d1b246b8d6e3668a92374940e16194fe35983aa5758f0e0b88b0237e882220a8e3656f95ba3289d723b790723f68c3633495ca57488ba06b898e25095cd359c7921e695c237e8d650eacf022bc82e20ea831e56f8ebe1c690a64c98ea63c5c26a29b82a93c0c23a3c045871618f031c99325161d40e3c095d63c591b246b8d6e3668a9237489e22858a0e1a78baa35085853c5d1b246b8d6e3668a9237489e237c8a0e2ea85853c3c9e238e8e4237d8df22f88a0e2ea8b713c0cd9a29b823a3c08ebe4298ea60aa826e56f8f0b20e8d2d3c0c23a2bc8de238e882e5708ef30bb879a0c74e970c78e730f38ea50e8c2e209a83a20cd4e6342d82a9397c83e048ccd6390411f047802a0484e573788e15359ce3633b8e2133acce233a8b71356cd9a3568d663788c15174c23a27585d1394c6761de4d3b3668d2f3788e39321c6761e04c1738d8bf332e8cc62dc4b930d98b11199ca6e27586652ddd01a3e34b6331684c12cbd0ae42a4b1f207829275d495f0fb870124ed5de008c82200848c7230893522ccb021f482f20cd475b059810263e47433f986d74298fa91a9d0923fa466728182aa198cfe64298ea5183cfe64298ed5178ca922c445d32818fea4248ec20c745873668c222dc8df632e8e35156cd5a3598b7114ed01a3b843cf4298ebd0f2ced242b8f7d0eac2e275f83a30c782173b490ae3ae413f09e9d75049ca8628540c702283a102aca7a0ab40672ff8bfa297402337e801f36c8e39005cb7e3708c15003c3822ff80a9002cb662d380d60ff400704999a6006997a001850267784d266684fa66d838613f99161ee8d39001c13e04999a600399c615d80c666b801a65e836e005998a00199da10a8b863948eea3bb909e4288f163ce901e3cb800a19c8022007821e2dd993666685f217b99e264c8bce0768b361929916310885604e809e67799b614e8175002c126669801a65e8006676842a3948eee4288f2e3ba909e4168f3a3c58016662813e00399c615d80c666b836e2cc8b2e123999a17c99e232c864a1f88e9e1569935001c12666983ca00399c608599b6215813e03199ae006997a0f39936001800a1ea8f6e4278f16156400b0db8b222cc8009001c12666983ca08599b6005998a15d801a65e836e3d1906a3c8855a2c883aa019800601e895e645999a04e817617c853e6788c42677455b005998a04f81266698576006997a0db848e66685ee64c81da645809e0f6c13a05e43cf0f2813e00399c615d80c666b801a65e836e020821e77d83aa6778b1e2c88b2619c8f4641a906633b83d667843cb00399c604999a608599b6215813e39543b71298b71085c13e03199ae006997a0db86b66798b9a34c86b264d808208782150e5c13a05d401704999a6006997a10380c666b800e67186d604f85760db8e523ba909e3c08f3a0f2801619943932958929085c3aa19c818b7928ee9002c3aa002867104fc00e67180c666b874a666813e17b81260628e62669418b049800e67180c666b874a66683861cc8d3a04f85f2348413f00399c603199ae1d2999a0e1873204999a615d801a65e836e66286d6103813e64c85fe6788bda0f38f024278eea062991634e99de1408e51062c01a65e840e13f8e5104fc126669801a65e998a10380c666b800e67186d61d2999a1cc85760db818e03086220f28c663c0909e3ba8e520e1801a65e84fe39c813a645412700399c615d80c666b801a65e836e04f99e634c81261d2873666699b617285c2173993266299e203086d62f683da3c190a23cf866e08786b264d412703199ae04f99e634c801a65e8b9a15d836e0e4999a049998a17685d606299e264c812e1268f1e4218ef23d0902619c800a00883aa2cd84ea2f38395049c39266680c666b813e6798d32006997a00399c615d836e1b5866a3d1906a3c38f22085993217999e23138bda0494217))) (q (q (ReplayFast.packedGroup 6 0x59781821918af6250816661699060848d0239f8e863a2991e42b909241c8e2e38a90063aa8f8a2b382a20c388652ddcee22dd88653b4c3c232886153afc72614eced22a385393add9e2219453b0ea8b622a08ed23af8de228f8e363348cd638e87c62988a9629f8eb60bb879a476853a4d3810a3f393165ae534f5a4968e5448af208e8afa0e853173f3951e58d96ae06b9d9514ed33a4d3931618c8afa14e4eb7334933e5969666598810a08e88ba59782a226d88863ad88ee3e48fb53afca8e3af4ecf3e48ecd3afca963af8a7e5438e4a4d5969650396b9543d35a5a696be503c10a3f3caf208e82a239c8ef13b4d05e3b499ae3b48fce476cde264d4fcf0ea8b622a08ed23af8b0a04781823f396a64d596c219180fe05987d6641990e19688321cb4fcf0608e4a4d6969a577810a30386466468d126414f433228b713b4d05e2a08b620ea8ed25968b0a4c982ee1e689ce544968e2c087d25034ed33f38a822d883aa2c2932627395c22c082e23b4966a5ac96a61f499993b4c2e22c089b24768db21918f4275c8ed242b969d3d0cf4259151db3788e3a38d8cd61c2884114ec1ae14e51d337890bf20f8fd93f3ca823f3969639296993f3c3aa2d88a823af82ee2c2932626c89ce5708b021f499de39296b61918f430689d213afd66a392966d393d0863d04c0b3b08f020a84a832a08a922c289b23af934236f8b6259582ee47491da0ea905e2739672047967a59d818229d810a2be8af605989426168e4e42f906a4148c0a2b38dd637796863668d5a38d8cfa3744c0b25088ba2be900a40190a642b8faa3f48fba23c897e25b8c0a7734ebf1c98a830ea96823f38ebe5a18de22a0950e64dc01e1cb4ebf2d896823f396560bb8afe37793420ea905e59c810a0478ebe64d89ce3e9967a59d818242b8af62508166401985a2b34ebf2c28a7e59f8af208e82a23a990a63af831a05996753f3d32654396823f383a9748c1067485d8f1ad8e11760cc063714f232a28f21007c83a0075d6f53f8fa5662c9d6280509705983212d8cb620cb998a3ac998a2d8832e37b99ae29f90961ee8e163519d6e008872d75bd35a46c96bd425cb620cb998a66b8a7e6628b624258dee1ee8e163518e4a4d591b25ae5d6b08e8665679c106084598b4d19989678c3ce3e0598b2a58b0a67889b22d890962c083aa41789ce67996965ac96a619181a222e89426629021679c1824178b62425832e0ea8646679969a5a3968a61981a2059865a07399f9679c646041969e42b8ed275f99e60689d233fa820e3eb90923a159e75ad8022591569f0418fa639f8fea08481665a759e32d890960ea87ee2c282e22c089ce39299df5ac96a6666c646068833a7789021503c646068853b14e8865425cb620cb8dee0ea999a2a096823acc36a1784a834d0826a0b88b020cb8a7a2a08ea23a98eb242b90a64068ed23af90960cd87c64d08a7a66b8a3e29f8e3a59f96862bc823a50399db1e4831d66bc36a2c459a722e88f1666cb620ea8a962c289b22c0905e273967259e967604181a222e89420598202662c98265ed4fe39f55bf2bd95bd3f3ca962c289b22c0905e273993659c967a59d8fa606888ba25090ae3f3593741789ce59c8fea59e59332219d2161bceda61acf3a1b850173d28e670099016399586737b98653c8cd7e3c8586720a8fd9590c0fe0ab55df05996a9576c16659055d72c0881275b4a8309a8a81574cb022029d6d2d8d3462d855cb2bd8166084832a571c3ce3a0551b3ec8ead2d8cb62548950e0ea95c20da951a2c555c3548950e0ea8a962c2951b19189b241789ce544951a54581063fa81663ed82123a4cf923a44b634d18b6156ecf023a14fcf3f3898153fd0ae3f3534737b87ba35b8e152d8c2fe4c98b621cb8c8737b87ba3214b634c9881e1cb4a1f03f81064d142b30e18b610a8c2b228782a1503cd863858d464178dc630396714c9c36641e4aaf2b28aae0c750273c08f85285c9e2285502305989ba0824feb3038a7204188ba26f88f1367c6321f68865308cd9e3088dd13f6ccd638f4a830aa82ae08c823a042967e59c89e235f8a813dcc6460ea4a1735a8a153d6ca6e4094f232788f593c6cd6e374412735b81250ead40e5718fea3dc94fe0ea95c240887d25778db23788e3638e883656e8ca20b88b023c687924178cd257295d222e81ae0ce8ed23b790ae41c8eba3f68f222638a7e2a58aaa575932608e831d3dcd5c63fa90225778f0b36c8f090eac3aa5714f1b50398664c995c63fa8f725778db237895da38e8a7e20e95d63c694fd619ca96576cfea3dc95de36c8de22c28e3633c8e19573caf60598eaa76b831956fc1660c651b32bc823a09a866546bcdb234b493b2788d7e28543ab3fa83aa5768e4a24e4f1b09a82e20ea95da29e8af208e82aa1998ea23a98d4642b90a63b48ebe22c831e3c695c1422ddba4224f634298f6142ac9d622189fd3d4d0ae3d4507b2a58b11338cce2418506722e8ff742b8ff6) (ReplayFast.packedGroup 6 0x3b28f657b7c0fe0a85edb4298ed97b5ca9a30d89257b4c02e0445ecf3de8eb9266c14601840f326680f20095ecb3438b097b1c9ce3368d257b0de1a262534b34b8e3e369940e4d28bf17afc13a1305ebb5038c157adc09a78b5eb321f8ae97abc1ae0cc5eab041820d7a9c3ea0185ea3202819e0cf5e9f1ff8339321c2fe3215e9b3158b714d0c1a24d089857a5c1a208051d70688331339c2f24754cdf3398cde2dc5e933628dc57a3ce3638e8ca21f19e7a26255d70b895d57a2d4fe26043370b88335233c8ce2975e870689dd576fc9fe76f89717a0caee76a9dbe27f5a3b2219a3979fcf7a3ee5e7b3f78ee60ce5e773ae9dde53f967759d833179cddde0ce5e6f1ca830d79acbbe22848ab32488a9798cdfa391540f324940d797c9423de5e5702988a55a0cbbe22b567f068833959ec8ba5a741bb0d881b306c81ba018543b37b87ba3874d433788d9a38d468f1a38d4124ed43a24e830d2f1cbc678b493b1c7893959dca2a26056731fd82f259953432b1833124ed34224e943a5a0905e59c8b122c5810229f89b2273967e59d967a2bc816622186d5685c1020a8568324e934229e85e25a059372208965475c8063d051cf3c0906d23cc8ba06888f241b4f3764d8a0523ccebe23c4a832a38b1124eca82102934247591ce68589b279596720408a7650e8b06273967659e81662bd86d6221888e59f893a0a88ea63ab83ce3a2831a0b98f35796c88208c8a1177cddf223b5e572749a150f9c3e636d8c013cdc202084819a06481a61928e663cd5e5325b9e473f18ec578cc0ce0445e2337e8e39786d04e3b75a174d0905e5ac967e59d943a060823a0599a15782cac62595e0736a867e3505a1759f96764d0967204089c222199166859aee02488a5252c94a32f899d780c7762ba5df70bf836123dc8f61d0c74227f467b0a2867941bceda3f5906d77cca2a0ab4c5f28a88ed265cc5e265895177bcc2214e8e1577ac26e0ab5dd722e898141cc09a229418704c81850a5c29641c5dd32a48b09773ca3a2c25dcb09a82e20cc5dc7415897d76fcfc63fb5db729f8b1176bc3520bf884519ec67a08b5d9b2ef88a9765ca922c65d732508981748cac626059e32e19d65677cde238f493b08c8939547caf608e951d401ce66401599b2ea88a964dc6620a956b70f786215acca7e2c256af3788e35543d50e38d569f250897d5a3c5861b9825a22a568b02b88a9547c8866628ff239d8f5942bc26e3d650a73c08f59428cc76346509f2ea88a1424c8c22494a832a09439423c0920268a11421c0da29750730a2806141bcafa547506b26f9d210e8cb020e845d32bc85d1410c9d676d502f2f383d5031cb9e031501f0e19e1923ec37223e490f106890d3a7c37a3a7501b1089dd5404c3767814f930d993f10cecb020ce466f0de866d19ac37a19a46730de86710f4c3720f444930dd8491122c37612244970dd8495123c376123449b0dd8499225c86e225439f0db839d260cafa2604a072758a0527fc9d627f43432c083410cccb020cc433f2c0833d38ccafe38c498f2be898d262cafa262497f2be897d261cafa26143a70db83a50e6c36e0e64f6b3e48f693a3d01a3a34ecb4068ec9396d0863964eef4288eed3f1d0723f14e8b41c8e8939bd09239b4fff424908d3fed0a63fe4fbf4298fbd3ded0ae3ff4f5f42b8f5d22fcf7a22f500f3de906d402cf7a4104e9b41a8e992cdd09e4078b35401d02e2cd4acf4048acd400d00e2b34fff4018acd3fed00a2b34a333ff8a313e8d00228c4e6f3fe8a3122fcfa222f402739b8025396ce5a00956870dd9e01599c2720cdcb020cd56632c09d713f6cde23f646ff2fe86fd227c0862274c830dd8c81101c386101565f0e09e21596c38677156570e19d99228c87622848af21d88ad350c9ea35047630e1876108bc9ee08b43bf0df83bd100c38210044bb0e184b90ffc3820ff43fb0e083f90fdc3820fd4a132788a11286c9e2286495321f8951229c87622948ab21d88a9233c87a23344cb0e184c912fc38612f44c70e184c5130c38613046930e28691283cda62834c1f0e08c1d591c38677c41731488171577c29220c8361570c88623b551f0cc8ac62605513023810d543cd763578bf1503cc8a418534f324934b35e8e214c5cd9a39751db2408a5d422ca9a2748b193f9cfe64298ea60a84fcb4068fc91b5c8ba76a88ee1b58fbd3ebd08a3714e973a582a104fc36604f4f432c0826a0cd4ee32bc823a3bc453b37a8de62dc430f0c38a9214e4ebf4248fad280c9d608e8ef276c8a010c3c53a0c38d9a3c6853a0c38de23aacd9a38d8cee35b8e110c3d05e0c34b6309b864603f8a1f21990260ab4a173248f410c3c53a2a083aa3af830e1e68a1e5a6935a543810a285811e06095de1ac9909287ca821f58a820ea853a2c289b21c3879a1918a1e2198f863e2909241c8eaa3a2821205995da4d2968a09b8a760ab430f2a08ebe0ea8b6259b933e5968afe0428b0a26c89ce0479662)) (q (ReplayFast.packedGroup 6 0x838cbc2151a069837cdb239060db31684bd835cde238659831588dea6604617127861576fcc7676f4f431ff8f417a9c6227a9861d834d40e3864c030fb8c01833c4460358115832c77a1ba8615831c19e0ce44871218751423d08e0b660031f787d25d25553800955255b48c72a389c623150b725081a20cc9e1a26040ab1f4826a3d090b602a60c320d91ad74cdc867c29ce1740cd8a361975d739dce67409d321cf9d35739e0c273e873673960c31d2873a74b60bf21e89e6297427709d822d7dec4da7de55531f4955182ecde23358e35457c9d62bb8ff9456d15a457806182dd13244b80611d0c74223a5fff2099f4d7e2c82675d4b0f2a389c62c35f2b1f587ca5235efb2bb9ef9554c7ca1f59551425caf64255f1f29e96417a4ca7a7a443f30e083f17c3c7e27ff439f2e1839d7c2c4d27c35ea37c79f0922fc2727a8487321c88bd65acbf67e2429b0348299321c13a65a481f29e9f290dbc81e32140c70db80c582cca7e284597f37b87ba40a40e365f96b227480e1265caea052c14a2655fa30bf8351720cd6e3885c5b29f8585663c45e0ef490f2b98e190cac32a720890e71684266635a8f7e89a8d82bc38e7df85167e6476b1da8ae96bdc9c276f5a130599a110a0cdb20a0567f201967d6bcdaf63709af172fcc9a1f08e21720c32a66a9c821049cbd7b5c87621e9ed582ac46281b60a72a889e621e8da20a0c28229760a321d9fbd827ceb63b8609b499888649d50934ae92a222192dd272c9ca42460973288c063465517058816654545d329b85d1824c1a206796317f2c1463199fc9823c0a6822cbb678b60873338cc22dc5eef04e9eed820c38a0e18789406c372406418b062867181fc676214607b1e186961e36077035810d7e4c0a27e460732cf83bd81bcbae81ac0a20ef606717781cd123cc4e12360631bba05f2fb83f9816cd3219c60574d188493d0c2f23d060532eb846e813c0960ef6033115a031812d452392944d811cbf6100604324781150fccb560fc806180fcbee1005ea71289ea580ed57e22195717fddff65616037201973980ccbee80bc0d6100602b3af99a5809cbf60fe602303783f5807c8165e7601b06896f9762c97a762601703583fd804c0d60fd600f2fb83fd802c6be385477f1df8e3116ec89a16e60072e68d3235260031fb87e21f595417ffc8121fe95557fec0be7f75ff71fd979d7fccbf60ff466b34c86697fbc8e63065feb7848c797f9cc4e1245fe32f38c1916ec0c216e9fdf2f683d17f6c1465955fd703381c5387cbf659742b71af8e1d046ca9a2a881190a6c2b60a65fd305185ee130452b316852a1015fcf2f38b867d5807a7595fcb17f84c17f1d2ae4aa80617f0c08e7db5fbf2a18d6a1615fbb33288ca2675fb72448baa02688ad7a5c9ba7a55fb32819db256f5dbf2999dbd78dcb7a78d5e4f6a89c761469d19660c4be132813a15c596b14c9e4d2efcbb62ef8e210cac32a10a841e10c99690cac32a10b8416660432b0ca99716afdc8a1449abd7ebdfae73d9c9a1349d157ebdfae13584fa71a5faf72084e27375fab7e99c9a6b484fe7455fa77e99ab213e9a617e9c5121419c817e8df9e72584e66b35f9f13b84e26975a8f73c9a8e1449c657dfdf9e7df9a8213a9a517dfc4f67df5f9f6b59c9e1399cf97e6df9a13b851271b5f9b6a584e2699439f105839d050c34605081c17e5c30a2ba5f932ee83bd7e3c6be38855db57694357e2c5f20fe5f8705982117e0dc966b384fe7445f7f1469c617b9dee63b55f7b1439d01776cd767768585714cea60f383151d8d64631987622ba4ab331984bd0cac42271443272bd816e0c943170c58ab20ca5f77249847a24a5f730299f6f04c81791b7c3720de86dd7dacede4138eda2c081a222e8e6e2adcab626042ab29e82a930bccd63908e3e28f8dae28486e62ef8c2d7d9c02a05e5f6305989c20804a5726a89a62959dc72b88361770cdee2ba435b3788e1a0d68e15027c09e0298a11543ccae22e89427718e310d6cde2503950d0a3df4a0d7835a0a39dc17d7d0623905f5b04c81c9338ce3a3388e3d7d5cc1a4028efd760cd467605f536f69bde1cf9bb97d3c2fe0d65f4b0bd82860d55f4702381797d0c9422615f3f05988866845f3b37b9f373268e197ccc49e1de5f2f37b87817bdc26e7bd5a0f0599a0d398c23a29b82e23985f2b29a8a724ec5f273628d865234a333ec8a313ebca6a3eb8a0575acaf209b9d697c8c2e23d05deb29e810277a5ec306b9ec20d05dbf2bb888676f4e6309c8e625995f1b37d8e457c5df167c79f1a733851269e5f1f13484fe13e9a817c6c4e21399aa17c5df0a71d9a4e13b9c5d7c2df0a69285067185f13134850213e9cf97c3c4e213a9d197c2c4da1359a510a6c2260a65f0732685617c0c26a3988f412f9cbea2f98a5d7bfc26e0aa5efb22199897bdc26a5535ef32738b157bbc53e0ac5eeb67b992607b9b197addeb62495ee70f383217b8cca23465edb09a9eda3394f67) (ReplayFast.packedGroup 6 0x40a1ca58c5f0b41ea1ce4ce5c77008a1f22ac8e35718dc627c49f0a7335c6371d9c9e1379c61889c2fa0d448f7270888623d62230d99e25819c34e81961eb0b2809211ca0e97e8c27a0d99fa1843c8ba29e8fa239d9031803cde23958e1a4d38d627ae444b112a00d7b0c8ba7b05da30bb879e1214f270bf8f25263ced63b78ffa4138a222634acb0f786192aecb0222e81ae2ae950d292cb023f58fde39b8ee62b2499720b9e2238f8a5a292899677d4f6b1f0a10d3c9c8267684e6703a83fd356ddd23788d9a83f8d5a384421b41896ad06acdee1ef8e19057c7d22508af60b88b023de8ace3fe8eba3b98f6a3f483223bc9eaa22c875259e8076057821a06a8c823998f25799cc9a87a56c72a48d9a3744b331e696c52c8de6623e418b2c88b320628591581c5ee2fb965d355cb963554bc72f180fe5814bc72f193b1225c95a2378895789ca962c64d5727e84b67898d55887c9fa12d9e2635358af29086f28544e4f62b8a5d1d2e21a70487361d29bc12c9cf1e77e8e4e2c9621b1cd873e6f15e3f34c9e3d854c00e10080e62974913244a15116ec5ba0e9621700f802e045621314da051883c1de68a5f9b00f802e0435f7f7df9f9a14784f2692620b0b589220474243087824119bcd3219b62073c48f2a004c3d200484917dcdf727f0892986dcae60d861532ea8c3940cca7640c42f70bd83513f9cfe64205fef53f9dde0b8a1b5785caf61b99c5a08c88828548315423c21e27e8d320909e163544a8b05184c912ec14612e42532a2825242343430bc82721fd83412decb7a2f49fed880c472793c2ce0435b4b7939b4987fc13204380624cc82f609d4c6b31a84c5162c0c216283d1793e1fe79384fa13f9ad5793e1fe6ad851279361ff145851a1409aa16d2e1fe6d29a4e1479e4d6d2c50a6d261ff7219a661419c9d87edc4a1669b2d233c06623361f736486e187ccc6a12f61ef193a08634661eb1f09c81879d4fe7779675878c94226e81a6261a1df65e9021876cde238460e783993c576bc36609e9dae8764acb2af83412aecaca2ae81d20d061db09e83660d761d737e8e35874c6ee874501313c9011874c60210e83f5873ca7a58b8b124178a7e58a9ef258d888658c8aee040a1cb1b5816650c610b328a10931bcc6e13061c758da0f308e9f017bec23a0e85eab0bc87d20ce534353f9dde4d055531919ea936ae002554414b2b881491a3cdaa1a350832999ef91eccc6e83c47671be85ea1d987b242084c97eccaf27ec5f6b26f9f69543c9b654348f729988f5547ca6e5474f3729b8f351b5c9b61b5612f068819e5c9433306883322615b4b1439a51581c102581560b0409609681da0607b9b492cdcb363525d2353f9dde0688a2b0cf833a28a9d2130cc19e84b4c2730c8c251ffc7fe5ce61c35aa83ae58561bf18d820d309cc262dc5eb32799eb186ec6420825e9f09a82a93dcc6423dc5343068934228a89893d5c2f27a74e032dc8e023d561b7250967706896757a7c19e7a7468b1a2822d86cc7c215a61af20282e25994bf32838bf186ac73e6f356c71e78939257c81a2574a0708e8a05457c79e85b4957255915d414c7de5b149f727d9051869d00e3c461a31f787ee523619f09c87de0cf619b142896d800c7ee800619735f86e5856c67685661932c48a3e34b618f1069ff9862c38a0e1877978bcbbe78b61871e8a16d860c8ba26d88ed61bc61e574c0de10043c709c880a57483c661b551b54699a50cccfde3b9833185fc9da277888f22390055c1c7fe5c159372509935764c26a764833185ec0ce0186177059888641061732aa83212cdcb3641d616f2bd816e0c86073028813a14ca072130611f847833985ac63a08356c71f996c5859cfb23b14b2719c8b26164567f0bc967d858cb9e164615f0588321856c81a7cc615703781c17ccc7b67cc610b221a10a59e409f027817959ec9b659e61532509e462595e7379c8f7d79dc1a22509e760c8614f0599e52425612b22e9e6180dc81280d610b842a129852c88684a61473a48ff184aca6a2bb89fd798c1a2250a129208cdb22089e61228cbb62284e3b378a0ba2108e39850cd7a3588b71269ccda27389a584fc9ce5ac5e7b0bc87d20689e7a7a1612b0cf9e1a84a613b1e1a13731b895184cc9ba76a612f18e820984ac9ba2605e8727089427a146e729f86e5849c3ae1cb61232708211357c53a3575eb727188c22a39eb6231611f7788209282ccd22739ef22828b09846cdb238d5017405866d845c942457607f1e2a07e1e160d3378a0d282e611335e8d6233a610f3789f35357ce1a3858d5e75e610b4138fed5a7c94253f8f7a288969d841c10a0ab4dbb01984012dacb562da8dba82f610300a817d4ccc0ce0704bc7041933102cc0b22f160ff33c8e3583ecbbe22855bb56e820d1d5c3760de875583dc3f60fe80e601960f305484c9666cc5a13149730df8386157496b25a8aaa25c4907241999983bd5ba08060eb033810d839d3da22193b9)))) (q (q (q (ReplayFast.packedGroup 6 0x39894513e6c32e1c7907d176c71e24e93563e696c2378882a59a85da40ad02a607c6b2865507f82e8fa728f99ad3e6c706593871e4d5832e24e8e26212997e5ae8e6251345db5ae83a2513424327490325a541771769ff101cc17601c84f613784f260e8c7613382426079c163e99bdd090c6ae0904ef329786f636e4d4f2f38c1a40d9e0e169901905dc1761ab8d4d355c6ee8094d4f60e807213d897e68742430609a1d05dc07213784f260e8c766079bde1168c7660e981e3bc807213c84de6f78b8e133a06e8389c1e70a86ba6db80861a69bfe34c81762348dc288741773708d3202189fa2e3817635388e241f994e31f82420a7811d05dc086355407360e8c761339b7e01c88d205d9bca6638ef26f0850a6ee845a3e686ba6d9598f60e86ae6df4f9b0218f9912dc08612d417760e9b7e1339dfe1169e3d01cd83a6df9e8a116983a6df8c7613380726f3a06e663407360e9b7e1ae8176650983a6df84ce77f9bca23880727a28c766d9998e3e6ddfe6f28b8e8389bd627e84b63e69e1e3548d321a69bbd7a2d83a78f9b7d05dd83a6df817678fdbba14286ae6f0417760e9b7e133809631d845e05d998f1ab8ef1034c0d20af810d05de21605d590f087a05960ec4ea146897e6894ef33bc9a3268984f2691581f6df9b9a13c9b895c7c18268c4c13025998d2dfcb7e3708c11294ca52374561705a81624c0559f058816a5384fa71169dfd3bccef26f484ee7084ef314784f66f04ac325f8aab2aa8ef21ab8ac13bccef268984d26874ef313f84da6df4ac32b085061369bc12b0da321359a252aac97e6ee9a2a1399b8213b86ae6f7497f133818123bc9fa021821e78f41ab53982aa56782e223b93c62a58b0a417897e26c89ce607983a06888ba28a96aa32681aa5ef87d27aa9d2203e8ede3e98eba3d8904e3fa89825858ac22aa86561d48322120815a870856528ac1a20b88162190820a39f8e8287983ce85c497f1e89f3923bc2aa56782e229e8ef27a79f023a987de1f987d20f397765c797be85696aa1e8831e2bc997e61042ab25f96aa4c993c65398ef20aa88ee05883163b08f0228a497f4c993c65398ef20aa88ee29e990e5c78f265ef82ee4178c9a193981e04082a23f38e963a88eae6108aaa53f8fb284f96b260e89b222e897e82599a5643c2aa1f396225ef48ef1e8879a88a96aa5ef97763c987da5c742ab4c993c65398ef20aa971e29e905e60781020a88ea60f3990e23b886207d83153bcc23a87f48ef4f1905e6078102539990e21886425aa8f265ef8ee2610a13e60e88ba23b81da87782a23bc8ea22aa9e8923bcd7e23b590f4f1981e04094e685a97be3c988265aa8182058990e6a98472047616b1e68ee221998423e18f0287782a10aad3264f194e618ea22e3e08f8a0f38e8a0aa97be3b898425ac89b227389d260e981e069810285a42ab4c993c6539863a88b8f863c082aa09b836e5dd4a2b28a82a188bd4e618a88667ced6aa1e4879a7ce97bd88ac79a0db97bd0aacf5a0aaa1ff610a1df08ca19528ac10228a61cf409886528ad05e60744871e5848503ecfd23b58a2903cc0fa03c4e631f78e610e8caf208e87d21e683a1872c10226f8201859c7d22dd9671831c8ba26f8989824c0ce023a1fd781c82604f5e033799e0523bc6e67168232220831685988ed58bc62e58b462b1e8862a219598b08e99891dcc7727804a072bc8a057eccc0a0c55f0b08e8a6e7ec5e970599fee39f9e957b3c08e0449e7700f81790c6caf208e831979bc9be7755e232bd816684c5de72bf8af227582ee3b88dde7b35de30408fcd0b1cd6a0b15c3f23488862709a3e7959c3d679c63e6795d970678c63205833930ccc627788c3158dc2e205989ba79d56337fb8eb958bc1620844c631f9a0c5254cc622544e8f3a38f8d429d0a63b04b2b2008cae3778e31004cbda31385a600448fb78385427798b2a23e562b0b881a27645627250a1de260562332681a934ec82e34e42c776d82c61b943f703785ee0fd55435918c5a34d84c53c3c7ba3c341231f18122788905104dc13605e552b1f787d25d155070118052072508768a81d66515053414908655087ce54a50871f287da54b427f09f9085414c7d2414543310082be019533b13d9c5d470c3820e1861946fd6e254c87f65b24f373cd933a46f963e76594320d995060b88a963788b0a26c89d2273962e58a963282488ba7a390b636c827258851bf24e94323929e6e58e4f3750c91be58e8f3609b870e5884f3746f963a77491be58e8a9226c905e58a8a7604089ce58b96322bd816636086d658d88827ef4d8322e8afa29d89d608e8af23cd82a63518ea23ab8ff63ec8d826698c0637451bf47091be24e8e4a58f9f0a589a1c71eea00d7c2d43224e905e58a879a0bb9f0a588962e4258e7277a4ecf2758ee23b38fa17c2c93a392963e3788a7a0a78db20078d2e54199ae1f18a7e8715d9758b907a4ce9db62a0963658a8a6e2bb88867c2963a76589ce) (ReplayFast.packedGroup 6 0x6998f520ec83a007829286d52a7069a1bd483c60a0725197704a21a70048d721d823208e88d64b75157090a0ae7df4dc721d91552b3cae6384434337182824a9834246591890d0e0a648387322be88760cb82f206883423b99fbe450830a49d8dd62758af22b3894249952a73719266828927643d9142410928f417925d441c4c61844dc737182821c9910549bcafa2508af6425816605e8eba61c8f79441ca8682890ce43f90fa441879a0bb9096221921f3b18fc678851970d985e1455dfbe466510379982413ecc9be56e4dc70a08a1a8288a9279c8a862da8d72368d292283921135ccda209b8d71368d222410921535cc2ee1e6803a017805601290a67f19096302ce7240c4b6b00e805e015804a82d915a454914a09b8a6e40c81022218eae3eca1812a1c9d27b54a1b0a78eb127fcdee7a548d72a18d722864283455926e0a0910221f89e678f905e4a388d64b28e4a4b38de22ba82de4a9810230295bd235d05e4a38282440887600e80560129fbe4b092a605e8112059888604099110a0d26e21d803a01582824b388d646587ee4558e4a4b2905e8299fbe4a392a605e92c205988868159ae1235c2824b38a9609ea0be235921e36892ca392926d235c2820d98a9609e86d21788b690a0ca962e488760a092c2095a0b10a0c87a2798a960a0921e7a7926e45591962bc89d675f8eda3ff8ed676e8ee609c8b0229a8d8a3e88de20c28f0e3518dc627f88d6417928d7a7c7264b25e970bf9eb17a4cde20c25e8b2a4a0bd79ccda20a4a0bd78fc87608c823a82c92c178acad62975e033169fd15cac1a25ca5def60b9b6e6145de31e7a15d763cdee3865d6f56d9846360985172ec1a239f902123cc26a23c5c2b175965d6ded5c67e156a74038f295a5c1da63e56931af8dd159bc1327d99f59598d942652873e653564f04ca1027d6564b22e8886250a18275b8981590cfc62594a3322e8a3286050430bb8a76221816608e90412efe0a22ef563332682412efca862ef55db3518f0d542c79280354533589e01512c2e230c4b37281998a2e58b35511c9ba7a554433ee896d50fc27a7e2543764590726bb4e6f364880e5434e2b3519e81288df6a39b8abe47543332bd82e22bf894226e90b647583322888ed638a8ff94f8c2e258c95bd3d1ca763d1535b20ea0dd4d5c8625894fe33fd8fe285251cf06889be22e826a473903123cca7604088f14d4caf605982e27b996614bac26e56e4047011805207191c1233de2a2334743299888626d88ba1d051eb08e8102420a1467e151e739c82a5429d0a63b851e335fa1d9477cc063519e91262c10222e81a626f820e65e8989448e1ce40c45a372e9b421689ccd3c6c8861b548a76de842a6ec433f1099b790b4c606809424309082d20c3ddd23508cfa2a48d9a3c640af02b88a5090c93a090830e0cf43ab3a388650cfd12241782d20ea871a50f943677482c64c987e236489ce51293e25118a6609c81a27da833d0ead05e0b482420ea9dd250f92ea273810a51196c25108a765128aee221a1821b58fb61c38e7657691c709b9031449c2e229ba0f1448c2420c3945141ac26e5904bbf7ef8d6a2ef9ded0c2c056017830a7ac48f73518e5518cc10623d42d30b486320908f3741e872d0b4cf3641a86320908de21cb85da0b491224498b0a503a0fd41acf3681289393cdc2420c348f72bb88f518cd1c609083aa24e830e3929452417a0c22828f0a50f8f3651193e218c81ae41a51cb79c8865471c2420c3944d090c7060904e632bc9ef9090c71e0904d832bd9635090c72209046670408d81090c93a09096c24718e4a59496be514935a09b8af208e86663518e623c3966d471d64e4d5826e41796965b096ba5a9951e51342430908d2e37890db28f8e3e2c28f8733c85d9283d0ae39c8ee1176dd8e38642431c885da24e871e1c182423928f8615d950a47990da24e8a0e2119652437cf0e3519d69283d05e20b8de243791c6283a00d471d1c677891dd437d1ca77891e1436d0da437935a70a8de2283c6961ad8a0e3848c927ae51e747996c24d451e724e87c65b0905e59296be47991ea5a4a00e18e9dea1e4a1cd542c842214966a1ee8f0e3519c2a54291e647aa00d70ad0da437a00d542dd6a46c950959ac36a76d4f8724e824239292ea51494365b0905e2828d8a09b944a50f94462758afa843424324e87c65939356513863a09b9c2a5ae96b259a88663e18f02090566b1e6997e59a5c2b09b9d6a3d68d463a983ce3b88f0e59a5c1729c9f696f5c9d25ac5bcb18e81a66dbc8ba58955bb040903218e81a656e5b6718e81a6589598f0b89ec160ec63a549ccae87845db1c885d9548c27279845db3cd893a1c785da5499356548882659a905e5b096965ae81023f3944d549c93a39296c2549907f474907d549d5265af8826398966d5b0d05e3e6e19635f86b20969c5a22a8e21398d05e5a6935a0408fce51445db1c1871e24e832e1768e4a3e6884a4d6965265f96be)) (q (ReplayFast.packedGroup 6 0x2e8c9ea2798ba27a6518f278808a01e98d68239879460c8d22389e56635425f097989d0b0c08e27989ee04ca179097c9e227b82c2097517714584e263851731359ad513dd17213d9a7a13c9aa113dc51e13d9ccd45cdab673884ee746516f45b84fe14384da71b516f4599a661349a95459c4de1409a49456cbce01b842e23991537d59d65015d1525fe404b0128056070513381989ce44c50ab29990a9454c1aa611514b05181c144ece4a60a51330d3805d1dbce4a06a443731385a67fe8436124476b1db876905dc44605d511300e89ce77450ff04c8992037920d43eca5a62b50e741491bd438ca7a7bf48ef2e588ed1d0caee1d050d729b9989431cdb271d48972e38895355c6063554a0729b8a05430c47a88244b72e584b542dc452818414b2b48149424c54682a50571559f91054c15284d4c6f0548c6d411c63a18b89393fac5ee5978b4e7f44fe34709ea5387cafa5a74dff206a0c9371c9ba42d495f36d895d366c7ee80d4d3b415a0c52a1c2ce11f4a130859095235c7a2857468f37f868d21ddb4a15c8241217c85e41141770358175182c60a387475b14082410a0c5fe7f6413706b87e60ce40f329a89d62be88ba3f8403b04d80f200e82824509622090816249981a22508af626e9fee58d8e7e3eea19a408403b03c81360cb828200e805e26c962228a8241017cb162c28a960da403b417915245289b622e8d3a0b7803a017805601281a27a190b63f782723b9a0b60ce80221fb916d048ca3e5ab40f304d832e04880f248f8e4a7a4925504dc0f221d923e1d680f221d812204d88d644e90e621f89e62d58de2007924a2ba920a2bc823a0b790ae75a8ea635183ce6768e55235ce4a495487727f81351d6d32604d46cb362826e3fd458716186ca284413703c91820488282576905e4638a722d59192417918e26d911a37b919a22187ba7a09f3605b9175048c8d6048813644691922a1803a015817a21d90d60da875921dca86464816600e805605e872a463887600e804a45c811604199122218dc5048c1364d1812203c923d048c13604888d68298eb134ec87e2799dc1048c13623580f20a08d3a4828a86485921226d8fea48d8d9a048a1d66199e8a32891f2098998e44c4feb4858a8648487ee0689e863f78ee644c82e20ce4d3b04d80f20a082721f78d3a2a1924684a9241359d6220904a2b1e88a2934ed34604d477f2048d921df95d52dac0726fc48d704d80f20a0803a01790c60d9a0a20978d663fa8a9279c80f20a0803a015804a2a1817a2da88d634e931649290c207291fa08e81a667a48d721d92ba42488d66844feb4448d3a4394d670d98d6627f90e5359e0a22a49e723fa8a9279c803a017a0a209788760158d664888a8608e817a4859f3e4844d6709b8d928288afa00e80560128a8605e811243892ae3599291438c26e3648afa2758a6e3d68ea23fd88ba27f9241431c5e204d50c344e81664914feb2a18b6935cc63a8784b4706b8c6124ac26a0b89ead04dc0f2494892a443916600e805601281364ad817a4a78112059810263e89fe0da492b24a91a60a080f2494927e45992b62bd96361e8962247b492b03c9252015804a0d99fa250f81c91d6c03a012811221d805e0159db6097875a452915a2218102655475b24a875a4a4492b08e9a0d0d0dcf273684fa719413721d803a21e804a2a39202274892903cd05e04d83420a08b4603c916635c873237890c20c2801e4338b562da4da34598d73392916d260c88628040f303c898226d88ba1cc8de2430830a3c291d22d58d726d990e12d5c8760aa49831cc887637890c20c290fe3c28d720aacd7e71640f30aa80f23688af60bb879a21d909658d8ec63f18e4a78891aa424a0b229f823221a8b92444486b0408e9503cc03a015817a0bb879a22e8afa21d886a01290c64ad92e225089b62bd816642596363778eba469926e53f8f7a5a7836626089da277988e6228caa329811244381922e380f261642ab0bb879a31d82aa26c8b564ad89422bda14d2d5cda231d82ee1e68b5658c4da339292b90aacc760bb879a3268b0a0908b162a5836a2d582aa4ad4b5725089b62bda16e05b9e510aace4a0aa4b4704d83420a0929e2d18e4a4a84b4745282ee1e6928a25089ba2bd909605996363b1918e3f1896e31d932643e914a3c291e236841370d0828221d803a2d58b46012927e04d91ba4a1905e497811630e8c0e0418fea6748fb639d88768269db682c836608c82a243d492b04389294a1d18a04d91ba0a091424999446041928d430cde24c9830904dc28204d928645082ee377920249788ba45090c22be887621a803a015926605e894226e81662bd92c282c823256f8eba53f969e3de898232a8ca627689de622888f064819a222888d4b0d2662bd89422be927682689d679f9e21480c87621e920104dc73204d52032a389d27dd4137499905e497887e37889e62ba828200e805601291420c28136059932647490f604492020728102) (ReplayFast.packedGroup 5 0x268efe4028eea78385020e389e2631858a624895a22b88d21d7495b2d28bb60b08565227c54e6378bd210580151d6c85e026844e035875a043475f2e1841646a424b14084ce020854e6378b861648efa16f8ef63a68eea783885e0e389fa22784b6234824a102847211398c66308bd216298921d79e32023987a059824608798ca1a5855d1d7c85e1138472153838e2a1989d153c85e14084ce278847a7ed98d60228b9e097989615386b663a89fa1648efa16f8c7e22784b6234824b047a2160a7824a0599f4661e425f2178092097454f217847a15398da247875a047454f140838e7c18502133885e2789fb6635808a2e785923bf9e120e3854e7f08d0a15b454f63584ce62481de61e854e638895a1d78cfe6394897234811d217d86233e98da21781e6624485f6188b7a21798c630798c2104806e4608eea783903e3be85be33e98da2b58ad227a89e62788a463428cfe638899e31c88965418c2642798d533ec85e6318d122dec85e631986201b98de2e1842e4608efe4028b7a354987a07598924638bca2f491766304b7b637986201b842e4608efe4028b862de98da43f91a52ded86201b842e4608efe4028b8621798c614081f2079987a624854e6388b7a33e51771109c2943fc85e34098c533ed8c21109c2a2f28c19217d86221781fa636485f618862643f91766378cfa618862643f9176078885e62450ff618842618985020e381e262490fe159919a33c885d43fd862078989243f98de33e885f637986221798e543fc42601b918207898923bf900a2e190fd46acbd230651a77f898e5466c502133838e61e856633c9fce6395177140838e354917615950ff3068bd22f398c243f98e53cbc60a639485f01b84264608eee3cb8eea7838502133919221798c2634860242d5193163a18d45dc9e223488e245d518f2788c1a00588d223898ea79a98d5460c502133839940fc57617985d66399ffa6304d5327891812e6e2026274b7f1bba011140cd526338b9a35185022b589e23848cf63438d0a63998da6378bce3708696632a006787903e2df88d2236917722898d52e6d8ea2e68e0e6338d53090851206098792e8ca367b24b9b63a824245d86b6633475b0b3989d140d8c6464850263a8e0e1d698e1140d8c609084fe140987a6388b9a102842a103842663798c261883822fba03280582c22e886ee1874b9b4638b9a46483a63bd9e1e278a08e63586961ac98ca6258d3227e8d51464d8ce13e8241))) (ReplayFast.packedGroup 4 0x2b731382b62f38f2a4038cb10b0d90e78e8489062c18a2c984950adc5827f9425f0258466793424b09298b61ab824a62d86ba0ad824a09798b50add8960b098ce09298b62b68ad62788556415a08e635869a1af846611a98ca1e298ea61898de0ad88ee27e88e22cc97a50b0d8ce09298b6278987a1ae869a1af989663298ea0c482c10e3c3ae09042c323b80b263542b72788a4628d80b224c425f2b582b5092c24a0979895092d89e020854e6378b8621782ce092847204788d20b098c21058bd27d591810b0c85e0b38472047854e2918a3681d809a2748925092c85e0b382c2624824a63a808215398de140838e631856610a808e4608eea783858a630844e81d458b2f485890b0c24a63a808215398de21785020e3875a62782ce22798c610a91823bf900a159808e0b09e320e088d21d798c1227c85e0b38502033854e63784ce28d84727e6811e54488d261e889e17985d663998c21059fcd227c9ca072475b217824a63a80ce02089e202696822348b9a15398de2e1885e631842a4608efe22b900a6309fe21138f2d159c55e3838565164c09a822424b14084ce020854e6378b861648efe402824a635875a22798c122bc54e6378bd2105885e)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,14317174956040),(2,16172475043465),(3,26757124263),(4,5378642594998538279),(5,24754742676520),(6,14315832778760),(7,34291150495),(8,66942647),(9,7316170302288301060),(14,105667),(17,8388060437628574),(18,26218151055),(21,34156379212),(23,106654),(25,15903245291158),(28,22859012653),(31,6838640511356036),(39,29046938250),(42,4261783715721736),(43,28506688149),(44,55675557),(49,20075359784997),(52,22588232324),(56,16937125227663),(60,1118157802722487996950),(62,14642206966562318),(70,8775843361131652),(71,26887663753),(72,66968793),(73,65383060),(77,10068167992557082),(79,25550470809),(80,11978838711942),(82,62756495),(84,54105771),(87,39643335204720440507555951598386717),(92,23801450149),(93,32124522121),(96,88205),(97,23123008132),(98,535875863533840765956),(106,17471690283073),(108,3500961729889246852),(110,917894696594268122326148),(115,27694546063),(116,5174290599591316502),(133,147229),(134,8988401584932002),(139,12252775786643),(144,88108),(146,55399466),(148,14658763566213),(151,22188200582),(157,12252776573075),(159,8670227166728839),(160,32126883471),(163,3501489495608204420),(165,6838365632402564),(166,12528190827145),(168,37587527688),(170,109252),(172,16309915047562),(173,1164148172610763511306),(176,1080181160995548047882),(177,65383065),(180,16449638322343),(189,11016496293518),(194,33605645470),(195,130809),(197,19524392069132),(198,9998206727893516),(201,5118802502559740948),(202,8174891275718697),(204,4473854436850198),(205,19662099986966),(206,19662099985422),(207,2996171391300291593),(208,1921854294739407362602),(214,17552105896098),(219,49114783),(227,44386860),(228,7614145051569800),(229,23130348164),(230,20072003291652),(231,20080191622693),(232,2995146320525849),(233,20079519484420),(234,18769157584944),(237,2236207379967984883362),(239,15691170269828),(241,4155541796699674),(242,164639),(243,213789),(244,10351220965264902),(245,12885122300280366),(246,44898948),(249,8389854532038313),(252,8139638313653380),(253,12529940123279),(254,15829952975015),(255,15828877659782),(256,15829951401606),(257,16104159270543),(269,2001149307240846345),(274,16035440316038),(289,2898338867443280927258),(291,10492578541099051),(292,10492233332577802),(293,10492234943190538),(294,10492234943714826),(301,22280832846357),(302,12805221734031),(303,16105367754923),(304,16103756617354),(305,16105367230090),(306,16105367754378),(317,4258024827672092717),(330,31856088719),(331,208757),(334,17279518606498),(336,199467),(340,8178677569393288),(342,8777776389260450),(351,8948390297632296),(353,29046966437),(356,31865277065),(360,1737170469836129591343),(364,20080191621636),(366,2003119425784651268),(367,207685),(372,4087236378506265),(374,128236),(376,127648),(386,32122162831),(387,174879),(389,4294124750164023974),(394,11263474168257053),(396,4088545416614441),(408,174873),(409,1177863036638564007031318),(410,21043878587443),(411,21043877537298),(412,21043475932690),(414,24602290323),(418,6592073953781907),(419,32812922551),(420,16655125669522),(425,215893),(434,3811435706829984263705),(437,850138279326084241416),(439,21318889915926),(441,64072340),(447,16998722261159),(464,4088545417140809),(465,153381),(466,6697972817491507),(469,11056284949038618),(471,24753123380773),(472,4512023148805839019),(473,25682597543),(474,14458252261035),(475,34123061313),(476,14458251208363),(478,13081982624938),(479,4476813809827357),(492,27295046827),(511,3357086085000224287),(519,14595412521561),(520,34288006839),(526,34273574542),(538,1659897249102574100),(540,14327059314675206),(541,16243075664012),(547,141381939163708978233780741135),(549,22588494409),(550,151333),(552,31865278661),(553,4185192351448453670),(554,31862131332),(556,19662509981206),(559,38400712223),(561,31192879752),(563,4439156316495236758),(565,9998692601051674),(572,3664682877730329),(573,66943093),(574,13689750181400079),(577,31327619716),(579,61962395),(580,8741766837915785),(586,10068165572442649),(587,15970888681608),(590,45121580),(594,31595798214),(596,32132142730),(597,3848347209169083053069),(599,8140465103265430),(602,11688643994617868),(604,12942929381004),(607,72237),(608,435270907101345798175257),(609,11759150178276366),(610,3875719578934809),(611,1356446416869584292819982),(613,17557070102170),(614,3500820990655270020),(617,27836112526),(637,187197),(639,51213983),(640,850138489812765391385),(641,23380213643801),(642,130767),(643,2995146326817305),(644,19732840331802),(645,16661983364258),(646,65354777),(647,812829860707023727624),(648,1989206343643592788557334),(650,2820187341733405),(652,285751209015147019488996360),(658,3091958432413905595406),(660,17143959761095),(661,8388202041261710),(672,103072),(674,16105367754383),(682,12117486934061),(683,19532855917076),(684,16448965138603),(685,11757294752402446),(686,307625210509685375486410262),(688,23666966573),(690,4293877703509627534),(691,64084123),(707,54366880),(711,25146769567),(712,1913118077396995599),(714,13449173369910831),(715,211839),(717,215649430980113407581558491593241),(721,10071468406488602),(725,109251),(728,1587558321695248921),(730,8315629299851309),(733,19731230259248),(735,13148818067081),(740,56704665),(744,62236337),(751,33476147362),(753,7472853366646793),(761,16042699105430),(764,4602273061315110050),(768,4439931887864606383),(770,38271201814),(772,15691842407049),(773,4602484650471949474),(775,31319215759),(776,33484295896),(777,8530729728574626),(779,4601179248298640532),(780,2819222849467404),(791,5911824443227778568),(792,10071464107324430),(794,17273598334602),(795,27291900075),(799,207637),(800,20493313791503),(801,44911245),(823,4602202692574348450),(824,4602483407068946082),(825,19670831480345),(826,4602202692570930850),(843,66972862),(845,17208107947659),(846,26334344286734),(848,66974446),(851,1025689331325168799241),(853,32128192679),(854,34290893986),(855,4151348357353265826),(857,95788),(860,3875720120262173),(864,5439189171741),(869,8777913827689634),(870,12806283623967),(871,11263473901919785),(872,17488084238876),(874,8949636802314815),(878,3898511325723962502),(881,2784866198107158),(895,4294054382359633578),(896,2162420404225456293018),(898,16177315796634),(903,3811454284453059009050),(906,2261314412278063597580),(908,13449173917031486),(910,17556532980894),(915,4439155489703537726),(916,13081982627498),(917,66971836),(918,7154040715702963204),(919,34290097823),(920,2994940296313369),(921,15832234676391),(922,52529829),(923,2292126543291641391),(924,146201),(925,221977),(926,162603),(930,217873),(931,164625),(932,221969),(933,1659437721558722568),(935,21035958691349),(938,34291184361),(940,65354904),(941,19593791305776),(943,215881),(946,219933),(947,285751209068872729145651734),(948,6697148857507367),(952,9998211568384537),(953,221983),(955,201509),(956,3898512425235590278),(960,215833),(962,66940575),(963,125115),(965,19252870132244),(966,850138490570293909512),(968,109209),(969,25144679071),(973,33333792928),(974,215863),(975,125163),(976,19661701529113),(977,19251257945108),(980,211767),(981,38401760799),(982,19252869607958),(983,211771),(984,213819),(985,161565),(986,130733),(988,23129522737),(989,65657061),(990,7444245549811274778),(993,65658577),(996,11084387859484),(997,203589),(998,109256),(999,128229),(1000,7786378383466204182),(1001,64830616),(1003,2183901960995908116),(1004,2784590653305366),(1007,213837),(1009,217933),(1010,219981),(1011,2995146319999496),(1014,66944175),(1016,576366584977766626628279428),(1017,2995972831717384),(1018,11842745355919),(1021,7444104811786046486),(1022,7516303143849202714),(1023,215929),(1024,7570346339377648666),(1025,276136600307031751799606276),(1026,208745),(1027,208751),(1028,10492441507945515),(1029,538959496175833338874884),(1030,20217631100425),(1031,6556823552086183),(1032,9575588394187278),(1033,164633),(1034,128213),(1035,12885122301066798),(1036,37600113174),(1040,2995972840634905),(1041,45113903),(1042,1007260601101019797544),(1043,217935),(1044,6556823548625471),(1045,31853726349),(1046,106697),(1047,201),(1048,8989020060222626),(1049,3811381663634458186262),(1050,19253279085081),(1051,7568867561991580686),(1052,28506688137),(1054,82073),(1055,66936472),(1056,23376050819604),(1057,6203463430070287),(1058,65376928),(1059,2111207811313576452),(1060,31319214733),(1061,19526681901594),(1064,32004726893),(1065,2995146319999510),(1066,11970670339856969),(1067,19252876425753),(1069,31322889383),(1071,34291146399),(1072,61190793),(1073,17548074113195),(1077,11969020128410137),(1078,34291183294),(1079,12861965089305),(1080,19257708261908),(1081,6556823548624430),(1086,15833709498007),(1088,127532),(1089,1106789554561120676158602),(1092,127683),(1096,1317342344051175958),(1097,5849485163033),(1100,25682068111),(1102,4583130068449005633),(1106,11980181675654),(1108,970295055908645915140),(1109,8316454204688524),(1110,2003299476452690441),(1111,9997661003594266),(1113,3068227619003849228),(1115,8315216172442157),(1116,2180107440857894114828),(1117,30916562575),(1124,20218437193225),(1125,3429362633680124987),(1131,66944183),(1132,7982875949593),(1137,37600128537),(1138,1173121463805031438),(1139,10622352921),(1140,66936479),(1141,19664381686806),(1142,4439754863674731657),(1143,13246191481679385),(1144,66967765),(1145,10033596720490504),(1146,1534043924283275801),(1159,19595674290205),(1193,9575657381843464),(1210,1443936471413972505),(1221,34290884255),(1225,81561),(1228,11978432910473),(1230,1626381703966952278029),(1232,28395928854047),(1233,127675),(1234,8989220839979170),(1235,117436),(1236,2713671484325405),(1237,739295614446385510926),(1238,34288004767),(1272,2820188948675092),(1283,17556680574114),(1292,1996037798770669589126),(1293,1959108913209084483592),(1294,64084155),(1296,7425738431041672204),(1297,5439181568520),(1298,2819222849468940),(1300,124599),(1343,211791),(1346,34276459581),(1347,1173570162493812407343),(1349,11840964278797),(1350,5065711213933793800),(1351,2995972832768534),(1352,2784866206248479),(1353,4473854441315869),(1354,4474127646628019743),(1360,8812407772764331),(1364,9575656581255694),(1383,33317476877),(1391,19526673773588),(1392,3026854291336740506632),(1393,146193),(1394,1443865207028066312),(1395,19320515343380),(1396,15829951401615),(1397,19670830431773),(1398,95861),(1399,12599194104974),(1409,16034633436815),(1410,4582705657620214281),(1413,20412903437),(1416,95917),(1417,1443936746961123854),(1418,3101657750843912),(1419,9575653086345736),(1420,121388),(1424,7659361836674353164),(1425,27295045803),(1426,813190783305485917192),(1427,14179611254413),(1429,16448965138058),(1430,17271987721866),(1431,15828877659791),(1432,3392981441835988488),(1433,19662106279450),(1434,55917720),(1435,27694538381),(1436,38401764895),(1437,6026877340765142554),(1438,22967089928777),(1439,19670836737567),(1441,1967305859108197898),(1442,30654171797),(1443,16798210697928),(1444,17144228196517),(1445,5639138527419912),(1449,188203),(1451,66972910),(1452,109264),(1453,4294124475286114958),(1456,213),(1457,34290919656),(1473,4581787969412429343),(1479,12942389049356),(1482,4582917176171183631),(1543,109245),(1550,4473854445772317),(1561,66942639),(1562,14820737883589654),(1563,1126048027642842841698471),(1603,21043878585877),(1612,1811209853241334725680),(1613,5987717959399545356),(1626,16448427479207),(1630,171793),(1631,109243),(1632,2319324406766229871268),(1638,16311525660298),(1641,5912387943879447048),(1643,56704152),(1655,66968766),(1656,10281058111080964),(1657,9575656576012812),(1665,3753197116437044233),(1669,37600113172),(1678,3536461239548154380),(1699,3753621256284446765),(1711,2253679091003568709677),(1724,4403689498477889548),(1725,4088820294521356),(1746,8316454739974189),(1755,1443936747363777038),(1758,10033053950818824),(1778,1443936747368242717),(1781,109257),(1797,5174397800764685846),(1802,15829280312975),(1807,3826381839949664780),(1812,19318233638924),(1814,64072388),(1816,4258024827678390317),(1824,65394876),(1838,14501400486624797),(1839,125101),(1849,4258096022131628091),(1856,17479206497856),(1864,28391902051359),(1868,2180108711771348426797),(1881,10280714513697284),(1882,7982882241049),(1883,2347211327046735132701),(1884,11757088459230222),(1885,13081841319574),(1886,8530935482505890),(1887,19662508932637),(1888,13246191481711704),(1889,1792762621681473227908),(1890,6597182546201040399),(1891,61962427),(1892,3098358543817736),(1893,19670828334618),(1894,32935873156),(1895,34288008379),(1896,5660817893910927901),(1897,106185),(1898,5984022775561750540),(1899,8949360850973326),(1900,174877),(1901,109216),(1902,213845),(1903,4273499685822697996),(1905,13975596903566),(1906,19657938711054),(1907,106695),(1908,127696),(1909,11757088458445326),(1910,33614573781),(1911,211743),(1912,9998691795745306),(1913,2290824376312674841),(1914,19257712995865),(1915,315037371839459366257651890702),(1916,3030313161403139109384),(1917,13081841052814),(1918,203557),(1919,26486067365),(1920,16309646347919),(1921,25144671897),(1922,5984022775290934796),(1923,199463),(1925,2254342664064041237004),(1926,171807),(1928,22825489696797),(1929,54608025),(1930,17281662946454),(1931,28505897092),(1932,13764333998724),(1933,2057554399915956258),(1936,29767351151624),(1937,170781),(1938,199475),(1941,28506688141),(1942,29046901269),(1943,3811453721503374023194),(1944,2784866206236182),(1945,127661),(1946,32939020485),(1947,22962927866382),(1949,37031556),(1950,2784866609690143),(1952,1071499419523797518348),(1953,22962928652831),(1955,1206513730503194565161998),(1960,6626366312178221),(1962,19662509981198),(1965,15973575925449),(1967,16103756617357),(1969,31192866991),(1971,26883463817),(1972,13764332950150),(1974,4474264337791513),(1975,37591724564),(1976,31736291439),(1978,6203463699599374),(1979,31855302285),(1980,106144),(1981,8738252460667415),(1983,19253279076884),(1984,3100489518952980),(1985,12942929384612),(1986,4087238660207641),(1987,12803062398519),(1988,8316453904472613),(1989,6626779440683053),(1990,17556546639550),(1991,19257704591894),(1992,19662099986969),(1993,17479206497820),(1994,8949346196026908),(1995,13081982624922),(1996,13081846046381),(1997,65632429),(2000,11759150178277902),(2002,25543392915),(2003,13081841319566),(2004,3392981855501317680),(2006,14179603651206),(2007,4602061611485199522),(2008,9575450413374472),(2009,37033095),(2011,37558916),(2012,7614145052089997),(2014,4258094769580038669),(2016,1921854294323869284397),(2017,9575657113664008),(2019,61962405),(2021,4511002251849442442),(2023,3752774758474996267),(2024,25140474510),(2025,4185544192499415597),(2026,4185967232828887085),(2027,4185967233640484909),(2028,2113058550847496),(2030,31058927306),(2032,37558921),(2034,32123213455),(2036,16103487917711),(2037,14177456166025),(2039,10351839440555526),(2040,12674015933009960),(2042,27983484602412),(2043,14536653854227997),(2044,16447352950406),(2045,4582212389222514231),(2046,10351839440555529),(2047,12874072276622),(2048,8949636777934367),(2050,65632421),(2051,34276472994),(2052,12530342776457),(2053,15828877659785),(2054,7259946441260559),(2055,4582205921134403103),(2056,12530342776463),(2057,16448428265639),(2058,7587727005261271560),(2059,15829951401609),(2060,31320526473),(2062,3826100226458157086),(2063,16036109831814),(2064,8212343651896452),(2065,16448426692230),(2067,15691170269833),(2068,31317904009),(2071,16036111405223),(2074,15691170269837),(2075,16034767653517),(2076,11980184308365),(2077,11567326368388),(2078,17205419660442),(2079,2347246724524376931482),(2080,17205151221402),(2081,8531072653024930),(2082,31865277060),(2084,917783998326738939353737),(2087,785159744597941828121),(2092,55937172),(2096,66940591),(2097,22967089926670),(2099,13767695733380),(2100,17549554179746),(2101,66967740),(2102,16311526185131),(2103,34288008375),(2105,4583130072620763672),(2106,11565310743172),(2107,19320914057224),(2109,7614279934628007),(2110,28506688188),(2111,17557085608657),(2113,9857681307480598),(2114,4309706535677499977),(2115,1118157028460142539286),(2116,8988883283435170),(2117,7516303142908893722),(2118,34291178679),(2119,1443336614530522124),(2120,9575450418354184),(2121,17066903292568),(2123,8739903875595791),(2124,11687544348772364),(2126,2309561130816163886218),(2127,109263),(2128,16867739141282),(2132,4439649310553493671),(2133,11979644804746),(2134,25146777261),(2136,20075359783428),(2137,2291115287666719),(2139,9997661137811994),(2141,1588263041667183636),(2143,131468738035029541409318769670),(2144,5911824375046506504),(2145,9997661808900634),(2146,25550747299),(2148,66944160),(2149,109204),(2151,19662508932622),(2152,8949346196012572),(2153,188199),(2154,4185332806545864243),(2155,19661164658205),(2156,16241464267916),(2157,17274131786894),(2158,9575655502257164),(2161,34276472482),(2162,9575587851279372),(2163,19318913398832),(2164,13147877744262),(2167,109077),(2170,23795670665),(2171,2236315609435543001762),(2172,17273598859435),(2173,10915891057019926),(2174,4295600633783804463),(2176,12184992418948),(2177,3746602165178009931815),(2179,6203463415652367),(2180,16317833628297),(2181,26887657097),(2184,54607513),(2185,11016496290955)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25722,get4 s25722 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25722 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22b42af61595ae1fb8ed256b826a0cd8eda3c082ae04287065874ed35f3879a6158dde56b87ee09a83363b58f620b887521208eda3ce9782212a1f63b4877d339c6124a881fe0da86124179ef239295b248d982907fc61215d81fe4f59856417982629d810233997ce47087a21908f27287836e5e04a1f09b87e22874ce74f5905e609810229d92d64b482ee1e68ce65e08fa61908f253e9d3d66098e5f040801e2709f865719095339c79a0bb826e39782ad07fc6124a886124178576392982a0408ce6472816219081fe3a18f0277a8bf30db978507fc1fe084818e26c89be2fc984d339c61239292da4b78ce60d597d21e682ee417982a4a49dea397cea637dc3ce425801d339ce4a5f4905e60a81020908642257c01e23cd15e2709b7919dc79a77a87ca87346134e9980a18498668308676204cfa638e4677830975a20f90be3978ae628f8a5a41783622c297e2063801e26c810277a816683b4613602927649c93a66038d8618499ae290881223c979637b945219d87ba257918123cd57e41797e23778ce62018ed63b983ce42e8e32328801e45782421938c9a3488d1a26c89ce30188f25ff48134e9957e0b8905e5f8980e5d688125998eda3c09de9184c6120db927649c8df63c9c2420d5cc9a19388320a494521f09f36243934e2b5835640f853937dd79620c829241797e24e981021338162007915e2708ec63a282020848df6063862657f83625ad83de0be8cc24414613602905e5f893a6040975a77a8ea63ab8fbe3a2909a5e588260bf8f2637b893a058801e0608af62709f620848df6063862657f9df62908a4e2c28aea273893e054896e184843a459509b77a8e764268ea22cb980e3618a7a4848dde38c8ca24b282421938c9a72f9d8234652cb77a8ea60f3915e007503f87b903e2c18be54b0c1a683152bb20a9d9e8448f0d4adc2ee1e683214abc7a209052ab0da8a811abc47e1aba0094a8ce4a4f6529f59e801d4a4ce4a5e1528f7908fb54a2c3da15852877a19e1a59f527f26e9b5949bc1662bd89427fb9441495d246267524b26e8e1d491cade2b88781490cade385515f0bb915d34ecb2a32b81a634e5237473984d488c3165718211485df4a06c835d484c7fa1f2980d483c2ee778520b3929731480c7ce200980d47ec9ae00e51f309a87e60cd51cb5cc8f265af51c35cb8f265ae4fb30588315265cdfa265401f0079842472983e5fc91c25db8d923ec93be09b94de7748afe41789ce605983229d903222e8ea23a98ff60f39e662af8aa623596a1472c01e6108e4a5fc4fb34c98fb1007c01e3ecd59647297f1007d3264ef8de2007976e09b97f24748a0a417971660c8fb260549970bf8995472d1ca47c983e2a4832e66b51cb47c983e53791ca61091c25db9d7e3b78e8a774905e26c89ce605983206895521ca960d47cce4a61091cb47c8a0a5db802260c94de83097b606882e25c587d21e6863a47251f31f78272537833647c983e3628a0a4179832705981547cd2ae4aa8d590f2c3ca18a51ef09087c27cd51c3392870e60f51bf180965d46ed1ba46f9c9a1479a6146fc5161469ad146edb0672c8512753476b0548769161ce6a16148cf1bd86f223351732a5836609e82d92fcc8263368a55134c4d22fc84fa13f9add2fcdabe74744d37299c8a1419a6d086cbf208643430d0917213884d145cd17272551ab13c9f0609051a766784e2664519b7379ab213b9d15465dd0e6aa84ee735518f136850673d51832858e1945cc3421359c7d134dcf21349d1145bd16e45c84e213e9bb945cdb821359b7d45bdb8a6f084d26f744f3718916e13c84d61429c6d13cdc8613c9c5d45bdc627c4851674c44df137824143fcc6a38650e704e84c5294ca3a29450a37f28cda31b89a1427caee42a50533268d7e388503f3488be234a4fcb336803a8214f2f5f394a628193913becafa84544f72b79fba14e44df13d84de3be84da45c4efb1379cfa1419a95137c50a14384de6a04ef706c828d3a5c0726f444eb45b84e90d4c14e0d44df308e8e9513acdf213a851a4ce44eb69384ea69e4ecb2f98c393adc62607e81e26814e9b1278241048c1222c44a47019a0151d2d1961d28a461ce9bbd284ca125754e0f08e95ce3d64df705899e537cd16e7219ce21399ab5354c1663b28fca782909533eceb623544bf54a954e1f295690c1c4c231b84be0c18ae91ffd05243987fe1fc880a55547ff1ff954506ec29220c81b91b9dc5a5a286e533addb24204c7329d8ebe3c09df12e6c5fe03389922dec1460724b332cc81ea07e99252ccd9460799b192c9cb8610b9d652b4cdf237d8cea7d74a87160859a6f18a8a6c94a471d29bfd227c89e66149e70409fb1012c87a00e804a33489ad278c62642849cb0d995ad227c89e730495b09e83660d5455f15788ef7c5824122bc626219489f10b9c5512ec5ee12e485f0b3811d1d6cb4e597458b14d8241159c43a355454f033825d140c6ee122c602808446b1f08241) (ReplayFast.packedGroup 6 0xc5431f4cd93c60598af227c93ba839811e29989c204186d635493d23e389ce36780064dc42232bf8a6e2759d6a09b90ae36487e21988ea23a98f023fd886e2e58f522cb9dba87d86de08886d90bacf021a990ae42097690b9c23a2bc82e605883163b08f021a990ae2fc90d50b9d6525a6895e5aa40cb2908a5a374402729b823a2bf8af22759d6a09b90ae36487e225786623a88ea639d8fa221b8b962248f522cb83ce1b6a1f61b7831e2ab8d320328bde0ba82e638c80264018ca621c42232f78221305c7e22194bf35dd88865da4b773f380fe5824b2b08e90ae39c89812aed12621682e22bc831e3b08f023c54ab729780663994aa780a8e85088cd3229b8afe2bc89d62cd8d4a376907638c9e4a31286720889001260d2ae3ec8241257c26e547460f22e89b653f9d7112fc4be1c2860d22bcde238d8c1633c8f751f7d7c636097b9183c4be0c3907a0d9860e1f788ae55397723608a0a5de48af0c384be41e836618387de378830a2a58b0a26c8af222b9d7e4d48ed65ee92b20f3a00e483846922bcaf255a959a282905e0bb816642595a65638ec6250888659047df378830a1e4879a4ab8e56386924e55a8d7a3588c761b297ba18a8cde5f142170b89d7e08588d5183c60e1f792ad183cde21ee8e1a12f8a962c2830e61987de090860e05881823439aa11f7cde21ee9f351eddd7e1f78b7518bca6685d461761b86150ebc62e0eb99dd1e8c2ee33e460f18e864258e44bf0c3860e442910e12f8db237894523e78c15183ca6e12f830e2bc80221e8905e46b860e1f18e6255a958e2609599083e0c665e820d183c4be830830e27c87921e68e5655a8d461ed860e3cb47b70e891f25ba47a33c284bf0c384be443910a1e8a1c620447a30c38a0a4f391d24db905e4ed93c218e81a622e89be58944bf25787a20c39ef612f88ae39887b51e8c95e0c390de5538aa65b687a247c87923b59dba3958d462814aa70c390de48a92264ae495f265823a29b830e417892a5d197725d982ee85d492b08e8a6e09b9efe4298ea65ee97aa23dddba42048af0c387921e6974623d9d691edd0a655a47a31f98e611e3dcbe090462f37e862d198caf23d6866243544c3130802e0ef46cb5ab8c8e41846773908e3e296a1b5197c82e0bf878d18ac9ba49b46136e99bee10899450f2c08e88581790d4d6560a083510f1c79a1e89e664cf404b21f80490ebccd200e42af2219ac907fc3ca0eb93d60ab81fe5cb95ae1f991f27778f7e0f1862a58896b90f1c3ca07f83c60ab43cb0eb82ae07f83ca4c7936a0b88e4a4f68a0a378905e4f299ae4ec81ae28f88ad0f2c2ae0eb81fe0f28a0a184865e00886ca417962266b824228f862a5ab8f7e3288676007465f1848a0a1978de241788128468ca200786763df862a1b8cf6a09046cb1f687e6552467777794fe47c95a259e9589197c7ce1f99565184ca0a54d972241799ae5c28a3e34b96ae1f18ca27c88ede413929d0f2d20a1848e4a56c962247c87e60f28241184ce4a5f495b241780aa04091390ebc2ae07f83ae18493d65cb8676615882e2829d9e197984919dd62241796ba41198261e88a760408f25184c3ae0ab81fe184936a39293da20b8a0a76793ca197cca235c801d184c3ae0ab81fe265962241782424828e4a60a8bf21f6862a4099de90ebc2ae07f83ae0f1d3d65f3879a0bb972e417982618e8e5d0ebc2ae07f83ae0f1936a28293ca41793b218e81a622e89be589801d0f1c1fe0ab83c60eb8a0a3c2905e19797c25d086125e9465f18e82ee1e687ce2198df63e0420f04089be08343c70ab81fe0eb96e628297222be8f0a41796d65c2826e362867677a83368438ea60768aa60f392b50ebd2a2482905e18e913a040801e2bd81662709f863a083ce4ad8e4a5f442af07f980a5bf82ae55f86ca25793a609a82e229e927649c8a0a00897fe5d6892a06b880a3628ed63b683c67c09d920f38ffe3ce95fe08c80ee1b886da0f0865e00783ae24e950a85b43af1ed86560eb847e47786cd257c6ca4e9957e09a8a7a5bf927649c980e361881637b962241799ae5f88a361ee8f0e0078e1a2ae8c8a5ff830681f8ae23588a162739fb91b2d57e0b896fe5e586ca6038de255f8a0a41788125ff97e236c81ae22bc8ba7a389b600746cb4e9957e3d08ee642e8d862ca97fe0da9ef118bc7ba4d242af0ab81fe5bf980a4e98a0a5ff8f0a417975a5f8861306983372be8a7a77a89be22e8ea253f8ab61b242af07f96fe60293a60ab905e58897e204083363a18f0277a836e5d6433724e962e270801d0abd80e36196fe49d92724e997964808dde41797e204082ae24e8c9a0cd87927cd8e220078d7a54397fe27384f50cdcd8641797e24e9810237782ee007909605989c23ae8ec63d78b2e3a2875238c858208442af18b895d07fd07e18481fe33993d656b98560b8826a1fb83363b583ce41799ae6098a620ab96225aea18600742af56b98561fb826a0cd9dde3df97ce0ab879a)) (q (ReplayFast.packedGroup 6 0x1f49d6e120981a60d81a27488e7e1c49552584448337787d2083835636090966088eba3b19dde3d78b2e3a29eaa22c87520638a2e1208e3232886261b6961a1948ac9189c626191861a0f7961918ed59a46791a256d958e5698af64258afe37789423ae8ec64928f7a53f8fc632a8ca627689de12f888e788420f0d5802608381fe5cb905e2a58b0a2c4982626c89ce272801e612a12e18e9b6d083cf2259a820e0d58f0a24a8892611492b3c283561e6836e5f548930d5820e3c297363c893de29fa19608c83564178b0a60b89b218e8891083cf22877820e0c7c79241492ad083ca7e2c289b284f905e0d5820e4db971a0c7970d083c35618e820e4f3982260d889304095c9083c63a0d5983a32b81a64f0820e60647df1f79569211ccae4b044bf25084bd1d5cca2348474f096824e06c466f21e887e47e46672b48ce10d5c356185c7263ac449f127861512fc9b67754357009835635a905e1b98b4a06543571c384be4c99dd24d189ce0d5801e00e8d423568ca24af8d7248144bf4c993164d1870e0d5c01e0598af6417835600781664179dd226c9e661c892ae3dc81822f1811e64182123408e8a6478f8a31243575e193da5f4982a09b8c0a4ad433b6b68e2e6b1431f05989e50abccfa099caf600741970658125088c64229641971ac8bbd056c9a200e405721186667044027065815a00984be01789b227381ce0888bde2138056305826605982ae84b8c3284797262188d810abc026056819612f805e27381ce088884e01582660ab9539099cc16566971a60da12e18e8cae6d18d026d7405712f8026015816609942230658026088805e5888dd90abd83a569426706584be009805e26c815a56d944a5cd42370739b4d088c19605680260888c1601789b208d936e4c8863a06782e284781664f0423706592aa08d423f7688f664574237065889219b8196009889208e96224ab8aae0904223065802612f95b622493dd065c1960889326009815a3398af241782364e4936e4ed93c20bb879a37790960c78ec20909cbe1a98ab908dc02608e892a08f810208d879a3f997b908fc0265ea929a4a5826508dc23a009810221c8fce5ee42234c9802612f815a5cd863a06597d61f3879a82793dd065d326065815a009962241792ae090818256782224db93b64f0983a27093ce27387ba6b3422358892ae08e83163b086a65768a05065c15a00984be5cd805618e81964f783668889fa22a089b2273818e77b419700984be015816608e962241792ae198982d056c0260ab83562f78af227582222bf8bf2417805e2738a0e1e68dde05690963ae8ec27778f5e3238f7a1a987561d395a64b1982225190aa4208a120ce8d3208f82360659015056c2222838dde1e6835601789ce26c80260ab8bf22f78af2566983628a81a2748824203e8eba1938c9a3d892b61d4815a120a1b1283c35601789ce26c905e0ab802655a97aa5ee97c61f781a222e9355088c0260ab83560888a9612f97d656d80561e68d826148a032738b090d5d326088c026088836a0ab866e2249ef24e493c24f3879a36042232838afe0ab80262bc89d608893924f082ee1e68dde4258eba3de8c8e24f8d524f342232bc823a29b82220d582ee37787d63b88a023ae886e3d78756099435741782ae009924e49497465ea97ba0d581664ab8661283c2ae00984be5f593de0159042337415f1e68af22758c8e0578eba457466f37d8026468919e4c8956a283826777987d637782ee1e68ee23ae8f5e1d48c52174874e34c8ec21a98b2e2bc8a6e2808b962bf8d4a2cd90763639e4a38c866e2f582663b34df700984be5f593de0e895b52abd58e2ab95990abc0260ab8a965888b0a376d2ae09081825678dee1ee8e1a3439aa21c78f710abd62209092ae0ab80261ee8f0e060959e4d38d62376836a68c4ddb37b82fe20989fe8209ac68218e2e6b642af00984be015816627c962241787ba4ab81820ab982d367ca6626d9649354c1be2694ceb1f887d65d146573269f361959981339c7ea1f596e9337d05e60b4c8f2be9e5d312ce2e2194c171fa87ee54e4bf31f587ee55a4bdf0b882ee55a42af83e82ad2aecd4642a4aaf05b8661296c1626a8495f42a9db24ad48f33418d1221d489308e8ab9009c72600948730598661199c6665d287ce5b746df191863a57946671f687ca5bb44871469a310f1c656090431f0bb920e3d984850bac63a190963d009c4be00993461c382ea77489b24178af279983c61c882423dc831e19993860bb87d633e46672bc88863548f8e30593764ca810623c431f0c7937d0bacaf24f1938a0bb879a1f59e661c882423dc8cf9009d3461c384be0ba802619942232838221009c23a77489b24179e661c892ae090802605b8f7247a922203f95e9199c23a77489ce26c8a924178af2199973e5d882ee1e68869199c26e28397a219997b10bac70e08e905e1b782ea3b09e6626042eb08e82e91b7d7be28397751b6c9c20419f85198ccea) (ReplayFast.packedGroup 6 0x539888653547b331687b234d84c91edc16a53947a3517949220094c11e6c1a252d46df25085a1199e03a55d425b0408a763af8f0209645a32c08ffa3b58fd259d407301c9c21121c4fe6e243a370884866e2435736097fd0c7dca26b684e673f42eb06797290b9cd82600426704080fe57c425b3178f45094c23a21c423709e8252096422306984bd085c16657d41bb66781d66d0404b0f4a1a632c40270098e4a01240fb3be80f9057caf20994057273805d012c056057804a0cb805e36c8de283f85d9057c1ba012832e5b0802605787921e692ae5f48c9a4178a6a388805e5eb81aa35189b227381662219e825f2415f01581ba012832e5b0802601789ce06a8d8261397ca0e8870a4f4405706e804a0cb8056378805e0c289b205782424ab864228a87b638e89ce36b8da64868a16176415f3da805706e804a0cb805e26c805609092ae28a815e273977d057c64201296c2085a1662bc97d1015c04a0cb805e06e884a80082e25b080261f0805608d82225d2922e48c97864179f3627381aa5da8dd6057977d08dd6c2009879a21897d2417864e83e97ae64c81a9088c04a009935206a4057012832e01781ba212a002015974a5b7879a273819e08d4057012832e01781ba800802675f8ede777904e3df80561e696ee41789ce06797ae06a84be5f2405721980561b7871e0da41bb06e8a962c28dee1ee8e1a5888d0e09092ae06082210abdf3209041bb1ee804a0cb836a5b0835607f8dee2c48b163868a3e58885a283f81ba0ba8a4906ec04a0cb836a2c48a3e1ee8dee3868b165b0835607f962283f82e5012c1ba01240af41c80ae45c420b8508a16384404b082804a199879a0bb831e1c296c23da824219087a23f687c60ab8af233e42af19082ad1e8c31e4c98a963788b0a2108f8638f4667082804a0c793262a596c2009956629a8666830917e2c289b2378830a4178a0a38e8f6a5569562503955e545888638a8e11199c31e4c98a9654b8b0a26c905e282955a5589bca557431f5b0835607f8de20c7879a0bb87a220490be19947a3282803a3788f0a846805e3318cba33c8e1235185d2434a141199c2ee1e68a0a41796c20d581fe2bc8f6a0908642058920e3b18e8a33e87ca1f396ce5b4824e4d7431f378866620490be0c78f6a4ab4667282803a36c8f0a017917e51488ad0c7ca0a4178de23da8242190831e21987c64368d2d0c7c2425b0835607f8af23df8f8253f83ce26088d608e8ac64d893864e381a679b420b082804a5b089e62bc8a96009905e4c98b0a06a956e56489ce059888656a921e4ad420b199804a257824205886424ab96c20d581fe2bc905e0c782ee4838ec63a28fc6082823a2ca886a2dd87065da420b41796c20d581fe2bc80264ee81aa83989c2788896608293d224f818e269431f5b0835607f939608e898239c831d199c6661e849e74c995b11e8c04a257905e0ba92ae09096c20d581fe1e8823a2608ec20f38f023e082a20c7886604087ce5c447a32bc93724e587ce1e8495f01296c20d581fe009905e72f8d4606a895e08e9f0a28182ee3fc8e760c7495f0598af24e5895e4ee404b01298660128a0e7818a9600989e6588824205887ba37b905e2c28f0e386959206a89b23519dbd283c04a27985a3619962209092ae0b987ba0db81620da971d012c04a5888a0d012ca2e2a593261998b0a37b9622282804a4ab81ce1eea00e38683820e1917a34385a1199ca962c289b24c9905e273866656a4a2f5888a2e292d2ae37b87ba0db8e1a0da805e3439bdd28bd6220908a2e265836a017a1922c4812228d8a0a340876a2b04a2f27996220b9c7ba4ab82425b0905e83e818205882e68399ac9283c642090482f20b83ad279d6c20d581fe2a596c2007905e4c98b0a56295b226c89ce61995a26f295350c7c31e4e5425b09e89e504dc13606b825a3b7466700981aa1999591279c83248549df64da0b1276cd7e1b949cb26e93e11d3c2e23714087021874d251ca4e43e492b26e9fed197cdfa197490701b8b2522ccaf24354893037a1d1223c0a6241435736f83551f7ccc632e8cd200e8b711f4c9f270f47531088d4d1d3cb9642346db16b9d89158deea42181e25a5409f29f8572158813a02746676f2953d0c7da165eb425b41384bd083ca4a12f41bb3928027009835608381fe2a58b1206e879a4ab96225f341bb08380260d581ba007978207f9352272420f06e83565ac89b265f905e84f831e35fa1967169cbe08c825a22a824226091e219081620f38f82199820e21946675dc9e165de462720f8665120c83e3358c2e1d38675093c10226f8211083c7ca33a97d506ec0260d581ba083a0c2615824e0cb82e21fb801e017816626c89ce6128d820688862847424f009835606e81fe2a589ca2c441bb417820e1208832189803a29f8d7e865968e096824e2d29dda2b981b918ed97a872462706f8cda2738a55120d97e29f8b0a273905e083a0c276d836a26c83562f7831e1f7863a))) (q (q (ReplayFast.packedGroup 6 0xc9c9c226e94c90c5ca764a3a181096d4f629b870e1c8948e1f88b6250b42131c5942d03fc29e03f88d5066c0fa0669dd226c94b253993024c993fa41789ce53194da0688e2a39f95521ca941d066c0fa1e4905e53194b24d1870e1c8949a51f8a561f24193221823a22c9db20c940fb1e4819203e819a5fd94be4c995823608056600419b03e819200994fa08494f24c994061fb8a962c289b2538905e84f94d253a88ba0689d227988e7e09c95520664213009932650187ee5389406417805653494ea22e81a27988d9e09c8106066d48a1c4942903ec1921e4819a03e97fa530932656181ab360805660140fb0648f220648a962c289b22c4932606687921ee87c224e80fa05781aa0848d820b88a12015870a5d542135558dae37782ee45789d60158eba323957906ad78e55d920e0158eba38a97ed03ed4b252494ba3e48dde20182f201594b61e680f9066c026064905e39281aa535932650287ba52a805679e94ed064c21206498121ee979a37793aa5fd879252f82ee4258eba06697e6410825a32c419b52f819a6f58cb1066caf62758c8e7699801064c2121ee83164eb92fa4e08dde0bb939e417939a27092fa0598af643a90f21e490963ae8ec23b194fe1a98fc62048cb284f93a276a8e1e12f819a0648c8e3298caa222a17d204d05e4e6939e4be8af643b90f627588864278c8e25a8d4637093a21f08c7638489ce06084f66bb8baa6be43171f088120848792607893a05a8cb22b2823a21c83163b08f0242b9ede417974e1c195f12b2c93a05a818229e905e52b8102270888634d94b62739435204c2121ee879252c978e0bb905e5f68102204825b1f096b226c879224e81628658d7e08c9c5a0c58882096481332c815e37c476f040a1210eaca7604089c257042131db80261ee94a64c394fa1f5905e534802653889c204087921f0944e190959e0ea82111dbc76e0098df91dbc76e00987c2090864205a8e4a4178d3e2b289c20848e863c08c720a8881208ca19653d46e777686e52d1c8467868b45074cb0209c8d8a074967136ac2f25244a2322e8a722c082723628a2241b46b71ad96c5353cdaa3534e2b4d08e2e74847cb09b87ca4484d3b3618d39382cade1764d3f0098d3d37ece4a4c44df73018d15372c26e3724ddb05a8d35373ca6e2874dcb29b823a4798315371d262009914d36bd57e0099401369c0264fb4d9b55c80264fd425b0968ec1363c2e25554d73201880254c4d6b6519bee10b9b81353cd4e7fd975d353cd9a3534d537d28ef5350c26e3504d4f7c39545350c23a7148f591acd5821ac93a934fce4a5354d372bb8f1933ed9466f988e26fb4ceb07a81f663d4ce707c99f9338c06670a46b31ac9171337c7ee4f94cb307f94b9327d7e627097f52cad4b626e94b12a8d46a53e8cae53a491b2348c3921ecb2a21e487f1bc891914dc0d62a89431130cc5a14d8bba13044e76cf84e66cd42f70bd990921edd4666d88e274e42f766584e665d40db03689250a1c2860bd415b21e887e0564c9b77e8905319c5c667743073168305317c03e7b446237f58621314d8be63b84fe6214c130258c11293ca4e6679aa207c9d11312c5560604c3350396ad30bdc9a6b484e673d4c177239cea1399ac51b2cc9e1b24c130469691292d6a61b641bb29281b928bca2e6f74c0b167913274d4bf307599bd2f8cd027524bdf116856d2f5d1327084bc743080d22f9427f3728dce03491da09f436309e8361037c64e06040c30378b79012cc4238b80c20124bbf0379f592cacb2a74f88e666c4b2b23688de66e489f2ca889d2e5db5267f851a6cd4b771469ac52cddd9e87c8e3d2cacb2a105842265d4b2b72699ba1049cc115bc56e4554b277529c961469acd161ca7e16141bb06e9aa12b4c21e3964acb4c481025354aaf27483c9293caae2934ac33dc904618f95e12aecf9612d4aaf07e81ee6b34a5f2f88bae30e4a2f28b9b211ddc77634f8691296c09681d404b2f6804920dc8368374a5752c86465074a4f64281f60064a4b292990a076992d137c56a1374a4b07881ee67f45432bb81023c6427f045811e2a8827d004c5420044a2f078994d20fcbee373883d23fc0d602388fd28ac75e3484a0f1639fdd279c2ce70849a717a90b516ec5ba73144bb12e9fd226982fe38249a717ba1550f6c3fe00a83d90c1e0da37b8305260c5ce31989811d4c8e61d449831499ebd115c456581496703381151d7c0d6115895d000cb862f4875e40d903a7838eee0f48002759491b1bd8a5d23fc0d204588fe2468ef1257c08e810493f15e8bd2306900a881454b2ee854a30448d74b98102506483f372a15119dc83e335867505fc4ce05f47fb023a0e91f8c7fa7ca94aa1f894711fed49253087fa51d47f306994b51f6c7f21f6945a1f294551fcd49251787f251d47a31e887cf23587ce1fa94a9235d45a1f5946d1f6c7ce1f6947122bc8ae067a01922bd57a069953121ac19e0689465218d3fa4fd88865004813) (ReplayFast.packedGroup 6 0x1f8dc721449a991acdcae1449afd0e8c6b20e847df0118e151f3cd0e15b47c300991691efc3860df897223b47bb00e8386266466337ba1f1056c51271a403b2d5911200e8a0a273905e2c28a961ef815a32c89fe1ee9142499925e410923d056c03a273815a06387ba450926649d925e4629dca08e86611efd1120098da1197c65e3b547bb43d802643346a723699c901cc6a601c479b2128d4e6f847935e5978a221978d1d8c76254b96ee1fb96e11d8c7621f9a01d1d8d56e1fa95551cac02653647275e6802652940eb03a887d1b9d1b6009911d1b3d5e200994111b1d45e53088164fc46b71ad99f21479b391adc5161449a091acc6b2145851269146b3687851e6e646a72da84d63a5469713b9cd119bda2a68c84fa68746670518c6e5968ae913cdb4a0e584f1198c8f63b5465f76e83ce0c6895622c46572b58be614e460f842942115acd6a15a993a10c9b95174db621079b71166c1a22884573107993d15acd6a10a842665743bb23092550edc57215a83ba0ed45974a28571160c0a205e42b784982b5150c02642b975113acde240a4483166820111ac9ba1ca445311388fd000c416000438b114883d084d6220844357011a00d0c9c4ce2b0432300987cd030c5ee03043171758bbd0c2c43e29642e70118e510b1c0464d342b701186cd096c04639542531658a8508fc04681f421b19b8fe1084c046195420b16082b506cc1be00e81b1074ccae2624193377880208f418329ea10505bd40a0099585048c7d635c40fb27e9be502ac38a0e1865e48e405b0e1899a761404711a804602a816e03e8a0a009879201687ba378905e0c384825f9979a60298022998d360bb80ee06486b200982e5016c0aa03e8a0a01180261e48dbe378905e120805a32c93260828dad016c4ce01187ba03e8de2417848207480aa05b8af628280261e482120cb82e20168a962c2818204883223ae9dde360979259c9755084d05e05b8af62828026084932655e9556199a132791920d084d05e282931a4e8939a47488864d9a13206981a9082c0260d541d336f80aa011802603e87920a787ba378905e01684823c28cb200982525e2974e0bb826e38340ab03e8a0a00e8046009879237197ee3568de21ee905e5fd978e12097da29c82ee00788ba27580aa3518d7a35887de846975217481d24e7932655d40ab03e8a0a00e8dc63788e123cf8c921a58219016cde20c28a0a66b820a28d8a3e014805a5ab89527e540471f0818202a832e01782421ee80fa282812201188421ff81ce21a99de6808ab23408cf27de9b45011c0aa03e8a0a0cb805e1ee8de20c285da3358d0e0118c31048c7c203e8de236ca0c2431821284640ab02a8b1228d87ba03e8de21f081221d88a3e2c58182084c7c209080fa378a0fe34082c6384420b37899ae28f96ae38e8cc632e945208240ab03e8de202a8eaa1ad40ab1f0824202a80fa084836a501805e05a8f2236b8a6a26c91164468de2282905e4ff88627a08d463848cf230c421302a80fa0d98f0a09692fa51d826e084425b03e83661f082421ee80aa1e48f0a3788a0a41791d21f684820c9825a0c5448329f8d7e1b9431719093064bb81a62198e8e1a9425b0c9864205a825a09b912221994625328f8a0698e8a1a9425b5229486520947a2078541084d2fa44f9142282905e52d94ae04090320c58ea222194fe32c84be12081a651740ab08485e208494e21ee907a2a094b25269302531825a4fe810202a425b0848a82531907a4c0825a52c4213084832e0da94b21e487ba1f082425268642859870a51f42c71b184e9084c21252c93fa0d99302096c0fa1e487ba1f08f0a090949a51f86421f2421341794c506ac60e3ee40ff3fb8ac659040fb03f802608480fa56197fa1e481a903ec0fe00982125fe80fa05993264eb87921c3981e5d78d42603421303e861603e80fe41780261e487c2607893a05893261c3872605780262a487220b1826608497e25d6825a57f421308e86620844727009939e00797da5d4810237242c74e6939e27093a62998886047932e04186d64e889ce6459e56673425b29d826e3648afe009906a3a88ea60f38a0242597fe2af9065084c0265d38166372419b2998d3503fc0fa774819a27380fe53094ee09693124c98212502425b03e80fe53087924d1981e09640ff03f80fa0b187264be42c703f80fa06687260b1472b0689d2239f86a50b1c2c677489ce4c187c26078722090930a4b99616299810634d42c777489ce41789b24bf94ca4c982c625093f653387ee06889d62bb9d2239f86a609087be5258dde0bc85a11a9c16a86e40ff03e9dd2273905e06680fe52b94b629d81021f0981e0908dda52e40ff03e819a03f810229d9dd227387921c387c260787220908f7205a8a1e5218d3652040ff03e905e1e4870e1f0981e1c8947a53380fe3dc8dcd084c9ba06882122a4908a2748c361c682ce523a1a224d827222d9e61084d4d67a18fde3b98e928679552084948d)) (q (ReplayFast.packedGroup 6 0x1ed415b172864e011856e3439a8e342815a179831e17785d619484e238b8d5a009885a68c9a5269c9a822e184161d4942e0bd8c2283082ce1cb4d5b2c98d5383083612c9d7fa2c989ba769980534dc162314c16a52c457f6c09a5e69d9afa2d5841615f483720d8361036c096047810e2748a8e03643630118d427e38d4219380de0118c5215b85c62dd8d3617283627638d4d0d8c90e0d84d433438d3634fca962c24d3734d86521cb4c2f0c38c2d34dc0467748d0e7204ceb0098c2f074942d2ddcc2e2dd851e1459a552ddcb767234ce700b83bd335cc7637d4c670119975314ccd6319856d2dacb6a314850614498b9337c046835486b22b802621a4cd30338061331ce7a1ea4a7b1198a7932ad3a600993092dacb6a31444db46584da1419ced24ec73624e469732a8695135d1961359a892e5da922e59ad1305c93632a9aa5138cc166a184e26954b6b61f84fa61d47e3744851271f44ef13e9a590c7c31e1f884ee1389a69204cb6a13e881132ec6ea80b4813204997132ac5061359a8531bda6a1459ad930bdcaa6ba851274d44e71398c8d056cc2e05684ee31b4c976c39d521449cb50bac2ea56a81a654f4c8f67d99f213899fd31bc4e26984b5f0118b5d31acc0e66a47cf1f3855d2e5c4d66ac415b0569a911adc6b62e54bc71449b3207599712d7c6623864aa333488ed197c2e21979f211fbcb4e1fb4a333f28d1924fc1460ac48733858c6a38847ef2d787ed1b1c94a1b1459b26f859911ac71a11a408b022a1611fac04638846df26e86dd12ec14612e47d7107893d027c046027453711e8bc509fc47a09f446b1138535094c57609441ab26e88861fa81ee07881aa76a43e727381be31b42df0b795dd074d05e3e68e4a00981d230894d1074ce4a00981d230894e1074ce4a009804630894f283e81d24c387d64c9940601594ea4a1846a3598725074ca6622189d6392802645889c22bf80460a781020b181d25228d9209b8a3253a89ce19984f674e99ce74191ee0479ece1199f9d074c02639282c6040829e29988862bb9162270804651487ee2a883e630a94ea1b587ea074959e51a963221c4aa33928e26009804650a811e19199ce66c995666889ce216836a34099c267588322a84c232a480462c28d6e4408c22388897e34387bd31bccda2dc43e733283e5308ca9201187de3888c2231acde623047ef230853a38647eb36781da06647d700987ee1f587ea5018726781946930cd7de04093a1309d7de00994c92f9d6e206997912dad1a665c47f31fc945d2ccd7e600994d10b9c72e20682e52c9d7fa27097e91eec0ce1ee4ac72b18b2667b81f66c64b2707aa20d2afcb326fa9b2a0789959006cabe0068b6a2c9466719980552c9cb2664a494b009894a337946d2d8c9ce2dc494b1f987ea05b46672ef89ce2c29ef228d8a3a25286662688ade28091ed199c3461998d662a240072af80062c98b6264a4bbf2738afb336866e2dc4abf2af8af9232d5f227095f519bc1be0154487232866e1418485232c66e6f785126e043e72328c2a0f94bab64f99461039939288ca221624b7377389a91e2c07e1e24b6b2d88eb60064b633ad8ce92d5da8e1719ae52cddc1a68f85126e44b2707a81de6414abf0798abd2beda0607e8ce51d8c1221d84ac32b0861d2b2c0920b2810d2b1dbea68f81da6ca498f2be898d2b0c6ee18647af00993111eac7ae00987a92afceb668181d66ab4ab30bf88267cb49377429ac61369ce9133c4ce24d48ff13390e5198c4ce19846671338665090c8fe09044f313384f1165c59609042b70ad82412a1c4ce2cd4307133830529ec4ce8134a6f133a06912ec4ce12e449f1278241027c09e090421308482411b2c6ca09042b313382b129ac4ce4284a5b1339541295c4ce3fa4a231339999287c4ce5934a171339e01284c4ce31a487321c8241280c4ce31b49ff85682410e5c4ce0e5421b086824127ec4ce814499b133a06d262c4ce7f241871338185101c4ce10149731339dfd25ac4ce591481f2078241155c556090453314c8241151c546090453f14f8241148c52209045271498241129c4a609044a3128824112bc4ae09043bf13383bd196c4ce196464f1938241131c4ce131462b325824112ac4aa09043b70ed8241142c92a18a8d820688e7e1429021255e226018495368a850a691493b24e9a9e1359a7d24ec50613b9cc9195c65614184d6640493766690fd195d90613b9991004de0e004403b00e865523fc03a35743b700e83b5016c03a01648f700e8d5123bc03a30c423700e8235189c03a18946cb00e86c913dc03a13d48d700e8d95230c03a285435b00e835922dc03a850435700e835522cc03a824487300ea1ed219c03a309486300ea111210c03a380483f00ea0d10a5c03a0a5407f00e807d0a3c03a0a3453b00e8539156c03a156481f00e9d79205c03a2dc406300e80611accb261ac85161479a5d204c4d665b480717a83fd1ffd57600993f9048c1225c19585) (ReplayFast.packedGroup 6 0x1758172224869a73e9d3674b877a7398376313812a1ae85aa12691f66dd80f62b48f1d026c0a27db408b000809683a80ce0458a9e2409f71005c62e1514013000840a025847683a40030119c9e0228002004801666f80ce026887615b814617289ce072409b011840a63c895e75384161b64017011842e10984120e74013011808a0048876005806f7f099bd005c0460269cc6022801221d9d1a727806e46480163c180a63bb9d422e783a5026c046004808a46a800227380c1005c04600488767468002727919222680c5004c046708804602699be0228002061801215b80ba005831673180be1018c3e44c9d3616d83d23c4900e23c902e75343170118a0263c84b902ec0462f68bce0e64017011800202e804602699be72789063bf900a2e1808a004856e051818600089ce2748c1a07288e2005802a7509d9a7554013011818602699be000808a72783ba03185263ba9cfa0049cc627383150eec9ce2874187011857602699be02285d67319ffa00085ca3c4900e73e8c4e1779d3640b80bb3449d4d029c0a6061409b0119c9e022a1ea6dd80821ed800202688d22479d4e2e18bce454409b0118aa5000c0460229c9e3289d4a02e99be03383ba000a1ea11c84461ed9b7675380822e18bce6788efe4028c1a23488da045809a7504003011808a02e99be21d844a281804602280ba66f9d1a21d84567279d4e023858e11d9e3223484f2000447701189e5112c0461124457011847a112c9e61fe43bb0119c9e0ee9d1a46a842a1039d4e1159cc50eec0461029c9e63ca1ea1119d4e1059cc60e085d670aa0220028bfe1bb86ea21f88b20b5856e04780c20ee8a89111c04603390c2111856e023a2022c6444703381461728b7a4cc9da6888811d0e7dd1a0e6dd4e3079cc502ec046727839e02e80467529d4e2e1915902ec0460e780ba746808a7278c1e731839a1119cf90e6c41201b80123ba8399111c046752852607c9ad50e7c04602e9d1a0e7847618b439f3288d1502ec04607e9d49022c0460229d1a6d480ba0e5c1e266f40c701189060319d4e2239d4102ec0460229d1a1119c9e11285ae02e80d6731840e2838f063bb83960319d42223839e7534397011808e0e591a916bc44a111808a3288d1a11e895d112c756022c046111808a66f85ba11285ae75246db1149cc516bc3c62ab444b01185ba6d484461499cfa3208f2a40385ae313808a66f897a1b69d4e0378cb61128bda73145bb011808a1ed99bd022c0461119b52727897e011852673e8c823c79dfa2419d4e0229d4222381e675244470119b5221d8a3e344804615b887672798f27538446102842e10599be2339cc5111c0466b58bf2011856e21d98f216e8446233c5c280489d227388ce0b5811d16ec0467279d4e2e19ad601e85b92a9c4722179c21292c1d66b54a3f0119b526b581de7524a332668531284c0467084a071139cc5136c04610684327319606753443f02584da10f8b3a0ef44d70119f8201184d613e850669749ef0119c1d01cc04601c49df011916d0e8c0460e8496b0238132334444b0358449254ca4a32043530a0835e17e835124dc45a18b431f011831d20ecd0e5ac46a71a999c675688e275846a71a999c22399d5d1a9c8de1a948374918969200cb3e29b451f2e5918e466450f1439c226fc8506691450f143851e254450f6f7850e68c469724d869630547e313296567c647b711c862d1d4c7520bb8d8d1d4cdaa4fc470353c802660246a35fd802653844cf26e84cd196d3664e088024eb46530378a31089c04227b822636e462f037865903fc1662bd862e420888603f464f29d81022a9824d15fd4fa07494bd0c6ca0676c83190e1c37e0e191a9145e13a2ba44db10fa02d135c7e26ab40e30a48db24d680e220e44cf2bd8166272892a08c8fba277415b13684d5037c0de1338d0e3428d420df8cf651488c20568b09133c0de0d8c0467e3433b02881850c7ce1a0becdee284416b1a88701056ca3e28e8c01037c0de0be932601782fa4c9815a3548bbe05a8026011864e34386b607494ee068816d0bec64e011816a2ef8d520c782fa0da83a23438b350bec64e011833a05685c60d882925779df60be84cd0c7c0260c7433b05a80260568046193856e3548cf63439a8e2dc831f07494ee26e94e505ac15a011864e05a81620ce856e3238cf6343831e6a38b7225e97ee270905e309433b354857e17185ce193816a05880462c9833a173857e2c985c6193816a05880461948b7638b8c961459a69194c57e193836226c85c60568ba201782925779df62b98a5915fc5c217185ce193816a058804619488361d4879e1ed8d0a343857d1edc5c617380461ed9d8e5e747536949ac669c9ace6b68d0e3448e2e46e8416580416b056804619394b205a875217385c62ef8b2a1ed883653047b7011864e1ed8b7638b8c6e32547b7011864e3439b0238b8b551d4c56e33d8d0e6a38b722ca415b193815a0588c52193815a0588d52138c1d2)))) (q (q (q (ReplayFast.packedGroup 6 0x5bc94ae49683ae830825a337978a5d38bb21898d9a59c8ed60f388625f6915e1b2460f52b82ee4e685ba55c97da0f98af6309816625083d60c6c78e3518d7e0c697e10f5cdde2bf82ee1e7920e25f8eba0f58f7916ec5ba5e28dee52b939a0cb87de35191b218343af20a83ad16ed4ae4e685ba0cb939a52b97ea7b6860f59a97e116ecde20968d4646c902a5f8435b5fd958241780562cc9286600426732b9f41085c35a009860e57e85ba41795f229d826657d82162bd819a1b595fe0aac8820aa460f0d6802641788ca57c85ba84f95f657f80ff08e80fd16ec35a00985ba4cb8a9657d905e57c8b0a4c989ce54095fa142928635995ed16ec35a00996021b983550d6d4160d68c2e50a435b5058cea507905e50686e60968cde0d688ee2a88d46183942503edbfa03e9b69111c27e03688de0ee43430d0844623985ba17945ff11c88fe0d240734158071011c04620d45e70118879177c0461f3450f011850d147c04614743870118385175c04622745bb011881116dc0462da45af0119e2d056c04605645170118515121c04612145ab01188f1169c0461ad459f01187ed165c0461e2456f0118871157c0461a5454f0119f2d151c0462ac453701186b1149c0467d444f301187bd090c04609043b701183b5139c04649044df0118a4d06ec04606e44db0118a2d134c04649144bb01184d1126c04613743430118341124c046243447b011874911dc046598435b011835911cc04621d4467011a189117c04620f44570118dfd112c0467ea44470119fad10dc0466a344230119ea1101c04615743d701198810f4c04669c43cb0119ac50f0c0466b243bb0119d0d0e9c0466b6439f0119c250e6c0467244397011856d0ddc0466e2434b01191a90c9c0466ff431701198a90c2c0461e042f70119d1509fc046744425f0119acd061c04664241770119a3105cc04666d41430119bad047c0466f74117011994d03dc0466a840db011999d034c04667f40cf0118779031c0466c840c320088fd02fc0460bf88261e140bb0119c19029c0460bd81e6139409b2a582d9022c3221d8406f27d87a901ad27a0099161004d7ee55d97da473939d000c04601a80127468002754806e66f81e207b9b526b58992011813205e966e02885fe46a406f011806e023806a00489d225f83ca119859501bc04601a801274680027549ad613781da2e69b5101ac0460049d1a75281f66b581ea6d481fa01b40130118002754808a66f8cfe0049d4d005c0462f74013011809a6d480ce0049cc62f4806a0009d5217980a60059ad670891320509d3602e9c9e15b807a2e199e24528efe402847230688d2256811d02ec046148845e73e859e1b3406b011800275480166b58012731840a01a9c9e3408cfe75296b207c80b266f9c220b380d9026c0460059ad6000809a75440a701180166b58002754862e02299be117856e2629b52026c1de2f8408b01180166b5800275481f22f8401701180027548cfe011808a66f80167278a120009d522609cfa0049cc6753897e01184222418eea78388fa4068c0a6d440171168015022ca120239e76880406b0118002754841633f9d4d004c01201180023409d51004c0460009d5205d99be2fd9d4a07991766d44003004875601a862e116800101ac0460049d4a000806a6b5808a07c809a66f408b011806a6b5801275281de6d4406b011801275280021519d1a01a81ea6d4406b01180021518012328806a66f8d1e000801211b808901ac04600085460294013011801266f806a029dd1a07b9ad60789b5204c85820004013000846601180ba7318012033806a74680a673e8c4e1378002025896625788d22429d4e7508b820ce87d502ec04601a80a613798f21144013011806a02984de63c86da0119b527469cfa31380120008ca20f08bda1868b221198325029c04601a9d1a00080a614c9ad602e81da6d440bb011809b0338099029c06a00089fa7b8406b000806a24d852101ac0460009cfa11680462848b06029806a66f40a70118002284862e31380120299cc62f68b221539b51029c00202589d2833406b0118002284862e1519ad663c806a0759cc66d485d633889ce0d281cd01ac0460048002151843604a9ad5004c046000806a10280a60059ad60049b5228481de752840a274885d029c046000806a10280126d4801629299bd01ac0460049b527468396011800274680126d4840a01a830a0479cc61079d4e24781ea752406b000806a32180460b5840a000806a02880d2746801232898f273e80a6753841e73180d62918ac236e40a701182ca6dd82d6102800201a80a203486be75580126d498f22eb899a14d827e32089123b28f1e75088d22ae409b0979c2101ac0460049b5274681da6b54013011840a000801266f809a01a9d1a13684dd01ac046000809a6b5840a02e806a3079cc618b852273e8c4e04a85a61248f2a40380a60f59d35029c0462f5406b011801266f80020269ad601a9d4e1089cc6) (ReplayFast.packedGroup 6 0x601405f199805d022c0be015405f022805e0e589ce0288e0a2c285da7ee8a3a37a89a204c817a00d88b5028c05e1fa408b022837e01789ce1fa91ee2f084f5027c0a205f408b273805e022809e0ce8936347898a126409f273805e2c28a3a38289a1022c9ce774905e022809e253814a11b84621608019052cbae30e8a5e2fa89a9027c9ce77389a1022c9ce0228b0a2a58b1633f8cca32f8bae017814a0df836a06d834621082821608499022c666022905e2eb89ce774805e126846230e8e0a7ee408b273805e4248d21017c9ce0178cee2dc866e273805e33b8b162dc808a0d38a0a213963237b8b0a24f8a3a2678ae208f408b273805e2c290c22738afa0178cee2738b0a28e899e2b88ade28d808a06ba079022c9ce0178b0a28d8cee28e899e2b787b276980565ac88a2342808a111963225f84de108408b2289632139897e0568406157885a1e486aa24e405f28289ce06a88c601596b222885e609d808a33d8b7214a8b1644c86a62c29dd20178a3a2a583462678ade81e87a20c881fe19680fe5e3879e58c408b06a82760a5808a2738d2623196b22288a0a2c28a3a06f809e0ad884e21486be1a342b702789ce2c5808a06a834e3128019027c9ce06a88c65ac88a23498b0a28e963229a809d0a5c3820df824d06fccca3158295022c9ce3498cca31581aa23196b222880561a9808a2c29dd228e8a9606f84660a5c81e2058a6a2ee809d06fc27627381aa23180565ac8a0a1e8832207f865a03f9262230408b2738d262c58b0a28e8a4202281be77189a106fc9ea2db8b42332814a0d1853a2ba40ff27080fd022c9ce06a88c65ac88a201586a609d8a0a02281be1a180cd09dc0de7b1425b1ae86be1a6867a09d82b5093c32a11f821506ac24e06a897e18a424f58c89ce096824e0a58cf633682ab10185b606b42972738295096c9ce09682971ed8d25096cbb22ee89ce33d840611284ba29a8dc22948069093c37e1528d263158cca205837e37988b61f741bf27a81af0c1963106ac9ce06a82ce78941ab27396b27ad9ecd04fcd7e1fa41370e0a0f60a58ab502ac5de10d409f0d0892e015409b52780265e4406b027802601a813e282809901ac06a027802651a80aa1f981aa06b89d201586a222e813679882f209c824d06bc09e009809906ac09e009809a06f81aa328806a027802651a80aa06b86a27d08fde3b98f5622f824f1c9802252241bf26e86a106ac06a027802651a80aa06b86a25ac89421c08aee417805622e89b612f88862998fd23f58fbe3af896233588e902ac09e009940641780aa026409f52f809e0939581027c09e0d993aa41794be1a8816601a97020158c9e03f87025ac89ce04f80e3069863a088409f52f9db61c0809e04f8b0e1a8805605989ce1f4409f1a894be76d87022bc806a5c08a82015801206a9526604406b027806a117409f15f86a22ef813e250905e01580de03887260098af605998120d693264ea90420f5870258c8586027413f53a802660040e306f80e252f97f62bd825a560882604f83e64ea9802059905e01581aa29d81021c082aa1b5425b03894be0cb824f01797f62bd89ce274980201584ce0bb980906fc25a00997f603782fe619981205981be2d898020cc9582209861e3a6897e6ae8e2e6a941bf09680265fd8166037831a0bf9866604818e06f95820b88332847980238b89ce74a41bf063825a00997f6037831a6199812209813e06f93aa600824e25094fe77589860158e2e2749d25093c16639f8fba09390227e19e22015818e03b88822a389d20e49df50ccc92a72e431b09680264178c9d0bfc06a3308cce099c8b615b42634178055096d4be038c026619809b07494f9004c4ea282826602a8056004836a098809a057830e0388702007859a511975a0418259038c2ee038401302a8012098d1860d540132828012026d26a0d5401301588ba099815e02a91ce00494461d389ca0bb80ee09882320268ca9004ca0a41e80110bbc16624a88863eea131099d13e0d5425b1c48215067c71e08540ab37880aa0158f0a47b932606780261e586420d5912e1f290c9067ccde31d825a3518de247b830e13a8d3632c9af6038cdc60d540ab26580aa0158026282949e26f91363c2825a33794722ec932618992f64ba945902ac0aa015882e4c9938204094920c38726282978e5e481660668cb2038973a0cd818e19d8be5064d4b2150939d02fc106085405b016802e1f8405702f805600991460d594d502fc1d2015c0be52b805655c819e5fa97da05993264e682660bb81925e242ef52b8f9a5f8805655c93264e6836e0bf8f0d099cd660c682ee5e2405701597ea067d25a0d5405702f819e52b82e20cb9d963b7904e017805626c97da0998c250bfcd4675a974d02fd6f20eb80de5fa83324c983e6183978a20982fe359854637b897e1f780be12c85161aa85b50ccd4ae0eb97da2bd97ea36682e216e8a962c2805626c8c260cc850a2508a2647b8dd616843af)) (q (ReplayFast.packedGroup 6 0x687e9015c92601541d72428055072cc3601541c7248805505fc91601541632a68055056d37a00992f1054d78e0099499053d38200992f5052cda655541335fe802653941271eb93ad044d75e009948d03dd79e00994a9038d23a009913502fc7c24a040af47f802644a40870e183b500fc28a1a2401302f801200f8086017815a00997ee02b873215d884e0488002417963201587ea21a81ce3c89e6a5ff88866d540bf02b803e021805e0288dde004815a2c080265fb857604893a2197966a5ff40af00f80020178d66026404708e8131004c03e004805e011836e0264047009803e01797ee4c993a2000905e58c805604f90425ff403f02b821600f905e069816618d804502bc00215d838e084408b00086e1011c9ba0228056081997a12f403f004802602197fa00f8002359905e01193265e380563f7817e34e89be3a492a601a8716085403f00980865fe87fe0b88b460984013009814a02f8a962e48576004897607380ae03d816e1ff803e02d89d239b805502bc5760048976073885200980ae20288be3b7904e03897fa32b80b61df40e306989ba08880166d640af00482e206980265d4975e2bd894232b80b62638c6100fc57621481a603d87fe00f927d004c26202b801201780a1004c8d2009801102bc026389805e5fb89c205980be2348576038836676b966e76d97fe02b9a39038c02601797ee05997562038d9202d857622b815a0b8a1ae09c877e8478eda163986902fc026021805e02f80e260197565fb80b609b8d92203905e0158a7604497fe5ac89b20598c3205382a608c812677a8069053cea23ab8b2e3a28e32120876d044c02601780fe5fb40e3021802603897525fe8d9220380b632b8e3242c904e01140e302f826205980e102fc08601780264de93ae04c93a202d8e6e09840b737580ab00091ed021c026052404741781ed00fc80e202816d00ac002090401b58c800300080aa0064003000802a0118c5a131802e00f80864178111021c00200a804631684c602182ce2c440872a38a96317404725f80aa1018bba29e800100ac00202f80aa25f802a25f80aa10182aa12c804611285b60008cf2308905e017806a01581521da8c0e1dc8216151844e1884047341897e02a800227e802b07d84d5000c0aa000801b17687ea37a8dee1af85fd001cc2a194400325f905e32489da2288056006800202a84060aa81d600a87de0be81460018d067e988e208f8bc6641402b02a84f209988c2017801a10181520aa85b64178c9227688a201586c238180b62ba8a5a07e814e0c084d60fc8d06093401b25f802a0ec801a41781ca41780560df83561c8869a1af86ba01a81626bc80466488dc2646404723881026c29ac20219a1900ad05e32483be00b801a02a805609f8d6e085806a18f810631a401b0df8c8a32480aa341825e41583be006802a00b82662308866015827e1aa829624f85f604585460119fba0714297000808a195427f00080aa1f782fa085810619542672d48d6215b425f3228c2a099423f00084fa14198fd075c23e07584ee6aa423f0f0839a13f83b902fcbba29e40ab18b845a03781f602a866202f85d902ac97e02a420f74080267c941f707d805607ec9be270805e1ca97ed07dc9b241641f329f810226e894230181de3f58e863f0967a25b876e32889e107bc84601541e72718055077cf0231c9e5a0a841d7141851271e41bb6e0993a0789b11034c0de58c838e30a80d222d41b72a78055061c8ba08341731138b7d045ca223398589034c34a03484a503dd3ea0099545034c97e11c40cb0a480ca1cb40b3047811610c89ed029d73a0099471000c97e000404b51980265be40172748055000c04a000839602c80de2d7400300080b23438015012c93602c401734281b5000c0b2029800218b897e0058186146845a319401725f80b218b80a600580f625f80b218b840a02980022d7857617085c617385ca0f483ca0e9804a03440f725f80b218b80a607580f611685a60e885ca44c898a2a1816103dc0a625f80b2005862d029c0b20378d0e34280a620e88a2822802a2a3855211083fd036c93201540b325f81ba02c849a051831d02cc1ba02c80da1018a1616a824d036c17203680b2341851e274805639a80f623881ee0f0417302c80da06e8a160518d060be89d21ab8089036c0da061864234d40f7036823e0bd40b302c817209f81f203d417307e81ee09740b3036817207d8185029c0a606d85d65ac80b1029c0a608541cb22a9d9a1fa40a706d80de02996b216b802a00b805e07240a706d83c603796b225f80b2029829614d85a607981de0614297822802e0ac40a702980a9058c1621388d350a1c116650847665999620a0cc4601b418b04b818909ec5ee158407301c89dd09dc27a06b423f23883b906fc37610a89ed06dc92e179805506bc28625541ab2a3805501bcb8a01b8c7905fc1024e7415b55e80264ff414b417801104cd302009939d02fcba206b40a353b8026) (ReplayFast.packedGroup 6 0x274033003869a00c836101bc73e0a0403301b86be01d803210290562ee86ba29e85d2162807a1079a426f39c0a04a857a1cf82c101edbaa6889ba234c821e0c4873e19c9e4a3db86461e940776ed841e713406f01b843215c406f6ec841a6574033050841e27b400f6fb800e6e984166e0869a00c40677fa8f2900cdbee00386126e9803215d84166e086be6fe840a019806e2ee8a7a162406f000800e1849bee6e984166e086be6fe811e6fc840a00c85760199bda34c83723a6808a1cd9be217e9bf63479e3621b8c226f9806a30381d5019dbda04780726ee8526052905668a86ba04a82c26da40331059b821af9bfa047840a00c80664159a2a1ae869a6da9bda149821e01d83126438f4a31f824627c859203e406710284166e080326ee80721af9bfa0479bf2311869a149806d00cc4c20d8400f6289bee047840a00c803e6f6800e1b486ee1bc80b66f887360229d76019856a6e080d67fc8822020807a7bb848501ec11e1cd853e68a86c601e831216c9b6a3ba86c2792866a6fe40830328471019c4c21af9439003c03200f811e102a012809a02215a85626fd800e415a0721af9bf21499bfa310806d00fc40a1ba869a804856900cc0321a6811e6f6803e022814e1cd86ee6f8403f024811e00c9bee102873200f800e0ab8e9a15986026ee9bf60338c4e6fc806e1af9bf9003c00e10f897233e80da05881b61cb403f1cc9b6a6f6840a1b486ee3a782ae3d28f4e25c86be16f852e6f99bfa2e084b634c8c0e352403302483826fb811e15a80d600c86ea1bb9bda02d80a61cd808a0ab84b2121808e01f803e01840336da9b8202080d6628840a80ba0462d49bf605481561a4803208a806604682d61cb41576e085761cc81560008e99055c0726ee85b21d1848d054c40a6da9b820209bda087814e1cc815217a860201c9bba0629b19054c0020ab414f6f6811e102808a016873617a9be1024c382628840a1ae856a03582ca024814e80b872e1a7811a01982260a688f606c9ffe17a8059053c6ba15a80d6024838204786ea1bb9bda0298736022807e153414b6fc8cc640440cf0e0855615880d60258dee16540bb05280b601c80ba022881a0038606180838205380d680b8bfa033840602385962b581521cb82be0b59e29054c08e035846a04340cf0358382025859601f8ad62b780ce05580623048259053c07215880b215a86be415828610c9c4a7139c46313806d052c0b602e808a206a032039985e0e28f35039c0b6206a03e039a03218084260418abe06e817e1ae82da07282e5048cd060d240bb02d873202e40c302d80bb1bb805b02d848a016808a02e80c61cf9b1502ec05a02d808a14980ba078847502ec08a80c80ba86a89ed02ec42a80c80d60b480720e0808a03081221cf83160e7845225480b9048db7e045c24a033d056032c45234740c301c840602586be03081da68940c3022873e04b839e0828e26212827603281ad016c0b601c808a1499bbe1409b1e01680c102dc47a0338089016d8a6078994a035a0328119c0a70389521149c0500bc02e17b875a2a2402f022832601680b6702802e70080f717a817102dc0b6016c05a08540b76c79bda02d80c30769a2d02ddbda1d781ea701405b6f6994a15884260309b8500bc7c611e8732000873602d821601685226e1802e10b994900bc5c262980d6805a0120028bfe132802e21f82d604340b700083c6016c05a1cd9bda1f1847a1cc800217c85ee02d83de0fb83ea085843210a994a6e180961af8116251821a2b280e32b3822d02dc7366f687c611e85ee1cc838202d821610c842a6529b86025a02e0a38bfa38e8d4d02ddbda15d8856000840a0388649016c7366f688561f1847a1cc8002016901e02d80e3113843a3cc994a3269b85016c7366f698a61bd86f201682162ad843210a994a6e180d60b58096043405b1bc86f61cd9bda21587c611e8732000840a0f8844e10e8712652805a34b8121016db862418efe4028b861f19f4a0d4805a703865a0409fe102dd01e1f6840a0048649029dc2e6e3842a6f8409b1bd86ea1bb86f278a8e4e21f8ada0c598a60c28736022c14a038808a0658069022c08a03d81d202d814a5ac801629d81020a7966a017809a05489ba52480122bd816608886d6220a0b208c814e39f8ea23ae820243895be06382de029414f05280b65ac80160408a7605494922bd805e02681661b5888282c8232004808a03d94fe59e8ca607c810229d86d622289ba25099a60848faa3ed8fbe39d800225b9ede412414b054808a03d80b608e81d252480fe09840b702d808a03d40b702d801634f814d02dc14e017809a22e81524c980b60298e260528d4e54840b705381d201780b6054809a08d823a27593265248af605287521b742370539492004822203884ce555836608d423b52880265e5422351680265b840d300080d1084c9be1934207170827901cc0722aa41fb2d9859d045cbba04540c3030853107dc00235941ef))) (q (ReplayFast.packedGroup 6 0xdc26200bc05e003804200c805212f81023f5803e00a8a7e077400f01781d200682623378132028800e12f803e04f8035003c00e01a8262074801a3378132270805e02880be07b8d4602a8de6124818e06881a605b802e4c995de0498112083826e03c804600d8006085400f074805e0c380a2018812600381a24c9816d003c00e0c381d204c805e02880be12f806600fcfd276e803e427400f0c381d2018812604c805e02889ba02f8016003a2221c681ce0ba894a2149b59018c262074830e02f8062019c19600d406301781d20c380a222e81320ea8fb61c38e764718111016c1f602240576198089014c03226e8041000c0021fc404f0008f91012c00244f404300094b500ec00251d403700094f500cc00252c402f000946d00ac00252e402700092f9007c0025304013000945d002c0024fc400735d800600a4003098800229f800a004825666b40138658003007800a00980024c6957e017957a55d816606681060674003012801e01a800a004802600b836a4d980020858706056859a00c4003037800100bca961c2802e2c4871e2a582ce0ae803600e402f01a801200996ca166805e00b403701a821630381060098b4a2d6805200d891a05e9262059991900ec04202a82c600e404b0028615007c00a0a7836a007804a03f804e17881fd013c00a0a79669012c016002829e0da8b15007c00a0a7836a009804e06a801e5fb81e62c6401f002829e0da802655d826a0b8804a4758eda3c0805676d801d015c00a009957609a806a7c782160a78706064404f009804e473805e5fb404f002802655d404b0028a19008c02202240470428a76303951a060403301793a1002d32630896c2002801200981fe00c93665b29d6a00fcd4607b4033037803e00c804300682660b1865100fc05200d817a13c403307b8c0605781fe01a800a0098d462e9862674080d2098821618c80463eb400b1c3800a20c829203781ee0b1801a07e838622d8db60fb8169002c706085806a0048026006805e07b826204f802e0028d4630387425bf400f0378a9200581ca34a8d263158cce1568dd2294800e235402f0048049003cbb6015400b5bd801252c4003000800a00386be07b400f2ea800e104841a6e0400f000833e6e9400b0028b12071840a0b58895000c00a1028002003a03202580d61c2810d003c002102800a00c856228c802e022800e1a680b642d80ba039994100cc02e022800a2fb840a18296065748456597402f000800a102873200c960600b40331cc8002002840a1588a3200bc69a030400f00280022eb8bee102802e00c9b1a1588abe4158a6e28c888e6fc9bba6f98c4604b8b8e00383fa15d9685003dbba311800e019849500cc00a0008bee102960646f869a02d402f04780020028bee102a032035a01627e89fe022800e28ca21220180866f8867e00b400f0479bba149873a1be9be1000c00e628811e0028bee102894600c960600089a66f8835e00f802e3a6a05e80583fe6518abe03a810605f403f1ba996a10083fa12780421bf879a1dd8e4500cc00a2fb840a0d2803e32e86ea574803100fc00a0d28bee10280b61bb91be80b80333418abd003c00a003803200f8abe80c86ea1bb80b500fc00a003840a2fb91be57486ea02d40330028122003c00a102960600385aa2b1400f102800a2fb813a0039f66100400f00c85ea00f840a002960601381ba13686ea003404f00085f214f8a2a002403304e840a0028bee00c403f00280023a68bee10283d900cdf660ff400f109802e654400b003800a01388a615a840a00c8072101803e10a9b7e62684526e49fc26c489526e78bf63558cba02d403f0028406102807215a800e01388a662c9bce1149c4200f86ee355817280b9c4a1808bca3139b2e320897a3ca900e87e8cb500fc00a15a800e01388a61019bce0e081be10280b60298cba00f873a2fd808a187868225a404f107840e6e54033003800a06f856a10280d6000803203d80a6013802e17b81460fd8b1e070404f1028032002856a03580ee00381be029885600b8e9a7d384d2804a0167fc88222ff86c602689ae0048a620b5804a54c962a4d9402f022873600b4033002856a1028cba1d986ea00f8b522fe8bf60298e9a1a49f4a3908d4d002c40a1a6803200290562ee804e01c8a5629e8561013c40a16280b61bb88920338059002c07600c869a003840a01b800a14c80b6159817202e8115002c06e01d80321a6800e102849a018817601ea0120c580d6025837e1bd80820138136002811a01f825901ec00e17b8079002c00a132408305d80961ee807b07680c5018c49a03580961af837e02086ee01e806212a84ae128808a00b9ff21cd837a70b9c3a70c9c3634c9e3609480ad020c49a80483f63a685ea022802e1cd9a360769b2501ec6be1bc86ba038406f01d80321a6800e10280b201b849a081856205183f6597a1562d38b1e2a2406f14c86be0a184327119c4e702806e6f340771028072143813a) (ReplayFast.packedGroup 3 0x9880060c3806a017800e0108032006800200484be00b8fde0098ee6005800a1668f560088039006c0060c3806a29c800e00c805e0108056830803a362801a009932600281a209c87f6061401b001805e0038042473802e002818e19d400730882620038036063805e01081a200293260098002007804a00c805201a8d8600680aa07b84923798d46577803a09b80f200a8006011821500dc26200380360098016002801e017804200c92860164017017800e01080320cb804e8889db6005802a00f84bd))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z147:=zu 3 0 [2,7,19] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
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
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z677:=zu 13 0 [12,9,29] (by decide)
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
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z896:=zu 17 0 [19,21,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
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
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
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
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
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
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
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
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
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
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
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
  have Z2644:=zu 51 0 [49,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  intro h8 h16 h64 h72 h78 h90 h92 h96 h102 h112 h120 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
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
  have good : Claims4 f s25722 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 42 5 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z986,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z986,Z986⟩,⟨Z1587,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),Z1587,Z1587⟩,⟨Z2626,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z159 8),(zp true [11,38] [32] 0 1 (by decide)),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1108,(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),Z1108,Z1108⟩,⟨Z1873,(zp false [3,5,20] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨(R u120 Z2876 120),(zp false [20,30,53] [] 0 0 (by decide)),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (zp true [22,31] [32] 0 1 (by decide)) u96 96),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1191,(R (zp true [19,31,62] [] 0 0 (by decide)) u96 96),Z1191,Z1191⟩,⟨Z2177,(zp false [5,6,30] [] 0 0 (by decide)),Z2177,Z2177⟩,bk109.2.2.1.2.1⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u78 78) u102 102),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1412,(R (zp true [22,31,59] [] 0 0 (by decide)) u96 96),Z1412,Z1412⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [5,39,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.1.2.2,(zb 51 5 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u92 Z1020 92),(R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u102 102),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R Z1619 u96 96),(R (zp true [37,41,62] [] 0 0 (by decide)) u102 102),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1132,(zp true [14,26,28] [] 0 0 (by decide)),Z1132,Z1132⟩,⟨bk45.1.1.2.2.1,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2942,(zp false [29,33,53] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R Z483 u26 26),(zp true [28,35] [32] 0 1 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u8 Z1215 8),(R (zp true [21,26,37] [] 0 0 (by decide)) u102 102),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R (R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111) u128 128)⟩,⟨⟨Z750,(R (zp true [11,21,31] [] 0 0 (by decide)) u96 96),Z750,Z750⟩,⟨Z1474,(zp true [26,28,41] [] 0 0 (by decide)),Z1474,Z1474⟩,⟨bk113.1.1.1.2.2.2,(zp false [6,23,29] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 57 5 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1042,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨Z1731,(zp false [5,29] [40] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R Z2759 u62 62),(zp false [17,23,51] [] 0 0 (by decide)),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(zp true [14,28] [32] 0 1 (by decide)),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1152,(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),Z1152,Z1152⟩,⟨Z2018,(zp false [3,18,23] [] 0 0 (by decide)),Z2018,Z2018⟩,(m.sepC 58 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u90 Z1286 90),(R (zp true [21,31,59] [] 0 0 (by decide)) u96 96),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨bk107.2.1.2.1.2.1,(zp false [5,20,29] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 7 1 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1515,(zp true [26,41,59] [] 0 0 (by decide)),Z1515,Z1515⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 31 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [31] [16,32] 0 1 (by decide)) u96 96),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1091,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96),Z1091,Z1091⟩,⟨bk107.1.1.2.1.2.2,(zp false [18,20] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u120 Z2817 120),(zp false [18,29,51] [] 0 0 (by decide)),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z347 u72 72),(zp true [21,22] [32] 0 1 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1175,(zp true [19,21,28] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨(R u8 Z2062 8),(zp false [3,30,33] [] 0 0 (by decide)),(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨Z602,(zp true [38,41] [32] 0 1 (by decide)),Z602,Z602⟩,⟨(R u92 (R u90 Z1349 90) 92),(zp true [21,59,62] [] 0 0 (by decide)),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨bk45.1.2.1.2.2.1,(zp false [5,24,51] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 13 2 (by decide))⟩,⟨⟨Z936,(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),Z936,Z936⟩,⟨(R u126 (R u90 Z1563 90) 126),(zp true [28,38,41] [] 0 0 (by decide)),(R u126 (R u90 Z1563 90) 126),(R u126 (R u90 Z1563 90) 126)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 37 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 44 5 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z992,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z992,Z992⟩,⟨Z1591,(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),Z1591,Z1591⟩,⟨(R Z2649 u56 56),(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R Z189 u72 72),(zp true [11,62] [32] 0 1 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1112,(zp true [14,21,35] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1879,(zp false [3,5,33] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R u120 Z2885 120),(zp false [23,29,39] [] 0 0 (by decide)),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(zp true [26,35] [32] 0 1 (by decide)),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1195,(R (zp true [19,37,59] [] 0 0 (by decide)) u102 102),Z1195,Z1195⟩,⟨(R Z2203 u110 110),(zp false [5,9,33] [] 0 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R (R u126 (R (zl 61 1 [60,63,57,53,45] (by decide)) u110 110) 126) u128 128)⟩,⟨⟨Z688,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z688,Z688⟩,⟨(R u92 Z1447 92),(zp true [22,35,62] [] 0 0 (by decide)),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128)⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 53 3 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u92 Z1024 92),(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R Z1623 u96 96),(zp true [38,59,62] [] 0 0 (by decide)),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨bk49.2.1.2.2.1,(zp false [17,18,23] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1139,(zp true [14,26,62] [] 0 0 (by decide)),Z1139,Z1139⟩,⟨(R Z1939 u102 102),(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R (R Z2971 u26 26) u62 62),(zp false [29,53,54] [] 0 0 (by decide)),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z500,(zp true [28,59] [32] 0 1 (by decide)),Z500,Z500⟩,⟨(R u120 Z1234 120),(zp true [21,26,62] [] 0 0 (by decide)),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨bk107.1.2.1.2.2.2,(zp false [5,17,29] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(m.conC 0 (by decide))⟩,⟨⟨(R Z772 u111 111),(zp true [11,21,41] [] 0 0 (by decide)),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1490,(R (R (zp true [26,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z1490,Z1490⟩,⟨bk113.1.1.2.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 8 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1065,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u96 96),Z1065,Z1065⟩,⟨Z1749,(zp false [6,20] [40] 1 0 (by decide)),Z1749,Z1749⟩,⟨(R u126 (R u120 Z2771 120) 126),(zp false [17,29,33] [] 0 0 (by decide)),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨(R u8 Z304 8),(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1156,(zp true [14,35,62] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z2032,(zp false [3,20,23] [] 0 0 (by decide)),Z2032,Z2032⟩,bk43.2.2.2.2.2.1⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [35,41] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1306,(zp true [21,35,41] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨(R u112 bk107.2.1.2.2.2.2 112),(zp false [5,20,51] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.2 112),(R u112 bk107.2.1.2.2.2.2 112)⟩,(zb 7 5 (by decide))⟩,⟨⟨Z895,(zp true [11,28,59] [] 0 0 (by decide)),Z895,Z895⟩,⟨Z1519,(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),Z1519,Z1519⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [11,14] [16] 1 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1096,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1096,Z1096⟩,⟨Z1837,(zp false [20,30] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨(R u120 Z2821 120),(zp false [20,23,30] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R Z351 u72 72),(R (zp true [21,31] [16] 1 0 (by decide)) u96 96),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1179,(zp true [19,21,38] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨(R u120 (R u112 Z2092 112) 120),(zp false [3,33,51] [] 0 0 (by decide)),(R u120 (R u112 Z2092 112) 120),(R u120 (R u112 Z2092 112) 120)⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨(R u92 Z610 92),(zp true [41,59] [16] 1 0 (by decide)),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1360,(zp true [22,26,38] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk109.1.2.1.2.2.2,(zp false [5,29,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 14 0 (by decide))⟩,⟨⟨Z959,(zp true [11,38,62] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1575,(zp true [28,41,62] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 38 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 48 1 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z999,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z999,Z999⟩,⟨Z1611,(zp true [35,38,59] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨(R u120 Z2659 120),(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R Z193 u72 72),(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1122,(zp true [14,21,59] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1883,(zp false [3,5,57] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨(R (R u120 Z2890 120) u128 128),(zp false [23,30,33] [] 0 0 (by decide)),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(zp true [26,41] [32] 0 1 (by decide)),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨Z1199,(zp true [21,22,26] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R (R u126 (R (zl 61 1 [63,57,53,45,29] (by decide)) u110 110) 126) u128 128)⟩,⟨⟨(R Z695 u16 16),(zp true [11,14,59] [] 0 0 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u92 (R u90 Z1454 90) 92),(zp true [22,38,41] [] 0 0 (by decide)),(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,⟨bk49.1.1.1.2.1,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 20 3 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 54 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1028,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1028,Z1028⟩,⟨(R u64 Z1640 64),(zp false [3,20] [40] 1 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.2.2.1.2.2.2,(zp false [17,20,29] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u8 Z261 8),(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1143,(zp true [14,28,38] [] 0 0 (by decide)),Z1143,Z1143⟩,⟨Z1964,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z1964,Z1964⟩,⟨(R u126 (R u90 Z2979 90) 126),(zp false [30,39,51] [] 0 0 (by decide)),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z512,(R (R (zp true [31,37] [16] 1 0 (by decide)) u96 96) u102 102),Z512,Z512⟩,⟨Z1266,(zp true [21,28,38] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨Z2242,(zp false [5,17,51] [] 0 0 (by decide)),Z2242,Z2242⟩,(m.conC 3 (by decide))⟩,⟨⟨(R Z776 u111 111),(zp true [11,22,28] [] 0 0 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1500,(R (zp true [26,35,37] [] 0 0 (by decide)) u102 102),Z1500,Z1500⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(m.conC 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1071,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1071,Z1071⟩,⟨(R Z1778 u102 102),(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2787,(zp false [17,29,54] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z309 8),(zp true [14,59] [32] 0 0 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1160,(zp true [14,38,41] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨(R Z2044 u111 111),(zp false [3,23,33] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,bk107.2.2.2.1.2.1⟩,⟨⟨(R (R Z586 u16 16) u28 28),(zp true [35,62] [32] 0 1 (by decide)),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 (R u90 Z1337 90) 92),(R (zp true [21,37,41] [] 0 0 (by decide)) u102 102),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨bk107.2.2.1.1.1,(zp false [5,23,29] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 11 0 (by decide))⟩,⟨⟨Z906,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z906,Z906⟩,⟨Z1533,(R (zp true [28,35,37] [] 0 0 (by decide)) u102 102),Z1533,Z1533⟩,⟨bk113.1.2.2.1.1,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 34 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [11,22] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1100,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),Z1100,Z1100⟩,⟨Z1853,(zp false [20,53] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨Z2828,(zp false [20,23,53] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨(R u8 Z359 8),(zp true [21,35] [32] 0 1 (by decide)),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1183,(R (zp true [19,22,31] [] 0 0 (by decide)) u96 96),Z1183,Z1183⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,39,54] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R u126 bk109.2.2.2.1.2.2 126)⟩,⟨⟨bk45.1.1.1.1.1,(zp true [59,62] [32] 0 1 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R Z1385 u28 28),(R (zp true [22,28,31] [] 0 0 (by decide)) u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk109.1.2.1.1.2,(zp false [5,30,33] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 14 4 (by decide))⟩,⟨⟨Z970,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z970,Z970⟩,⟨Z1579,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z1579,Z1579⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 41 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 48 5 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1008,(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),Z1008,Z1008⟩,⟨Z1615,(R (zp true [37,38,41] [] 0 0 (by decide)) u102 102),Z1615,Z1615⟩,⟨(R u120 Z2666 120),(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1127,(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),Z1127,Z1127⟩,⟨Z1887,(zp false [3,6,39] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨bk49.2.2.2.1.1,(zp false [24,30,53] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z459,(zp true [26,62] [32] 0 0 (by decide)),Z459,Z459⟩,⟨Z1206,(zp true [21,22,38] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨(R u43 Z2225 43),(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨(R Z746 u16 16),(zp true [11,19,41] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1466,(zp true [22,41,62] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk49.1.1.2.2.2.2,(zp false [6,17,23] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 9 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u92 Z1032 92),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp false [5,15] [40] 0 0 (by decide)) u16 16),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨Z2731,(zp false [17,20,54] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z272,(zp true [14,19] [32] 0 1 (by decide)),Z272,Z272⟩,⟨Z1147,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z1147,Z1147⟩,⟨Z1969,(zp false [3,17,23] [] 0 0 (by decide)),Z1969,Z1969⟩,(R u90 (zu 57 1 [59,41,25] (by decide)) 90)⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1279 u26 26),(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨bk43.2.1.1.2.2.2,(zp false [5,18,29] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(m.conC 5 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,22,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1509,(R (zp true [26,37,59] [] 0 0 (by decide)) u102 102),Z1509,Z1509⟩,⟨(R u113 Z2521 113),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 29 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 62 3 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1082,(R (R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96) u102 102),Z1082,Z1082⟩,⟨(R Z1782 u102 102),(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R Z2809 u56 56),(zp false [17,51,53] [] 0 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z340,(zp true [19,21] [32] 0 1 (by decide)),Z340,Z340⟩,⟨Z1165,(zp true [14,41,62] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z2049,(zp false [3,29,33] [] 0 0 (by decide)),Z2049,Z2049⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (zp true [37,59] [16] 1 0 (by decide)) u102 102),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 (R u90 Z1345 90) 92),(zp true [21,38,59] [] 0 0 (by decide)),(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,⟨bk45.1.2.2.1.2.2,(zp false [5,23,51] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 11 4 (by decide))⟩,⟨⟨(R u90 Z923 90),(zp true [11,35,41] [] 0 0 (by decide)),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R (R Z1545 u26 26) u62 62),(R (zp true [28,37,38] [] 0 0 (by decide)) u102 102),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 35 3 (by decide))⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (zp true [11,31] [32] 0 0 (by decide)) u96 96),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1104,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1104,Z1104⟩,⟨Z1862,(zp false [29,53] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨(R u120 Z2869 120),(zp false [20,29,39] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u8 Z366 8),(zp true [22,26] [32] 0 1 (by decide)),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1187,(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),Z1187,Z1187⟩,⟨Z2155,(zp false [5,6,17] [] 0 0 (by decide)),Z2155,Z2155⟩,bk109.2.2.2.2.2.2⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u92 Z1394 92),(R (zp true [22,31,35] [] 0 0 (by decide)) u96 96),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk45.2.1.2.1.2.2,(zp false [5,33,51] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 17 2 (by decide))⟩,⟨⟨Z981,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),Z981,Z981⟩,⟨Z1583,(R (R (zp true [31,37,41] [] 0 0 (by decide)) u96 96) u102 102),Z1583,Z1583⟩,⟨bk113.2.1.1.2.1,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 44 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z988,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z988,Z988⟩,⟨Z1588,(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),Z1588,Z1588⟩,⟨Z2628,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z160 8),(zp true [11,41] [32] 0 1 (by decide)),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1109,(zp true [14,21,22] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1875,(zp false [3,5,23] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R u120 Z2878 120),(zp false [20,33,39] [] 0 0 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u8 Z376 8),(zp true [22,41] [16] 1 0 (by decide)),(R u8 Z376 8),(R u8 Z376 8)⟩,⟨Z1192,(zp true [19,35,41] [] 0 0 (by decide)),Z1192,Z1192⟩,⟨Z2178,(zp false [5,6,39] [] 0 0 (by decide)),Z2178,Z2178⟩,(R u126 (zu 61 1 [60,57,53] (by decide)) 126)⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u92 (R u90 Z1441 90) 92),(R (zp true [22,31,62] [] 0 0 (by decide)) u96 96),(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨(R u112 Z2479 112),(zp false [5,51,53] [] 0 0 (by decide)),(R u112 Z2479 112),(R u112 Z2479 112)⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(zb 53 0 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1021,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1021,Z1021⟩,⟨(R Z1620 u96 96),(R (zp true [37,59,62] [] 0 0 (by decide)) u102 102),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1133,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1133,Z1133⟩,⟨bk45.1.1.2.2.2.1,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2946,(zp false [29,39,51] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R Z484 u26 26),(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u8 Z1218 8),(zp true [21,26,38] [] 0 0 (by decide)),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111)⟩,⟨⟨Z752,(zp true [11,21,35] [] 0 0 (by decide)),Z752,Z752⟩,⟨Z1475,(zp true [26,28,59] [] 0 0 (by decide)),Z1475,Z1475⟩,⟨bk113.1.1.1.1.2.2,(zp false [6,23,30] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 24 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1044,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1044,Z1044⟩,⟨Z1742,(zp false [5,29] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨(R (R Z2760 u56 56) u62 62),(zp false [17,23,53] [] 0 0 (by decide)),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1153,(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),Z1153,Z1153⟩,⟨Z2020,(zp false [3,18,29] [] 0 0 (by decide)),Z2020,Z2020⟩,bk43.2.2.2.2.1.2⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u90 Z1287 90),(R (zp true [21,31,62] [] 0 0 (by decide)) u96 96),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨bk107.2.1.2.2.1.1,(zp false [5,20,30] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 7 2 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,28,35] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1516,(zp true [26,41,62] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨bk49.1.2.1.2.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 31 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zp true [59] [16,32] 0 1 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z1093,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u78 78) u102 102),Z1093,Z1093⟩,⟨bk107.1.1.2.2.1.2,(zp false [20,23] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u120 Z2818 120),(zp false [18,29,53] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z348 u72 72),(zp true [21,28] [16] 1 0 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1176,(R (zp true [19,21,31] [] 0 0 (by decide)) u96 96),Z1176,Z1176⟩,⟨(R u112 Z2080 112),(zp false [3,30,39] [] 0 0 (by decide)),(R u112 Z2080 112),(R u112 Z2080 112)⟩,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩,⟨⟨(R u92 Z603 92),(zp true [38,59] [32] 0 0 (by decide)),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u90 Z1351 90),(zp true [22,26,28] [] 0 0 (by decide)),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨bk45.1.2.1.2.1,(zp false [5,29,30] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 13 3 (by decide))⟩,⟨⟨Z941,(R (zp true [11,37,62] [] 0 0 (by decide)) u102 102),Z941,Z941⟩,⟨Z1572,(zp true [28,38,59] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.2.1.2.1,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 37 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(m.conC 4 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z993,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u96 96),Z993,Z993⟩,⟨Z1592,(R (zp true [35,37,41] [] 0 0 (by decide)) u102 102),Z1592,Z1592⟩,⟨(R Z2650 u56 56),(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R Z190 u72 72),(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1113,(R (zp true [14,21,37] [] 0 0 (by decide)) u102 102),Z1113,Z1113⟩,⟨Z1880,(zp false [3,5,39] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨(R (R u120 Z2887 120) u128 128),(zp false [23,29,51] [] 0 0 (by decide)),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z406,(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),Z406,Z406⟩,⟨Z1196,(R (zp true [19,37,62] [] 0 0 (by decide)) u102 102),Z1196,Z1196⟩,⟨(R Z2204 u110 110),(zp false [5,9,39] [] 0 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R (R u126 (R (zl 61 1 [60,63,57,45,29] (by decide)) u110 110) 126) u128 128)⟩,⟨⟨(R Z692 u16 16),(zp true [11,14,21] [] 0 0 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u92 Z1448 92),(R (zp true [22,37,41] [] 0 0 (by decide)) u102 102),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128)⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 53 5 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1025,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1025,Z1025⟩,⟨Z1627,(zp true [41,59,62] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk113.2.2.1.2.1,(zp false [17,18,29] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z244,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),Z244,Z244⟩,⟨Z1140,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Z1140,Z1140⟩,⟨Z1950,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z1950,Z1950⟩,⟨(R (R Z2972 u26 26) u62 62),(zp false [29,53,57] [] 0 0 (by decide)),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u90 Z501 90),(zp true [28,62] [32] 0 1 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u120 Z1240 120),(R (zp true [21,28,31] [] 0 0 (by decide)) u96 96),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨bk107.1.2.1.2.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(m.conC 1 (by decide))⟩,⟨⟨(R Z773 u111 111),(zp true [11,21,59] [] 0 0 (by decide)),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1492,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Z1492,Z1492⟩,⟨bk113.1.1.2.1.2.1,(zp false [6,30,33] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 59 4 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1067,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z1067,Z1067⟩,⟨Z1754,(zp false [9,20] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨(R u120 Z2773 120),(zp false [17,29,39] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u8 Z305 8),(zp true [14,38] [32] 0 1 (by decide)),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1157,(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),Z1157,Z1157⟩,⟨Z2038,(zp false [3,20,29] [] 0 0 (by decide)),Z2038,Z2038⟩,bk107.2.2.2.2.1.1⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [35,59] [16] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u92 (R u90 Z1334 90) 92),(zp true [21,35,59] [] 0 0 (by decide)),(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(zp false [5,20,53] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,(zb 9 0 (by decide))⟩,⟨⟨Z896,(zp true [11,28,62] [] 0 0 (by decide)),Z896,Z896⟩,⟨Z1521,(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),Z1521,Z1521⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [11,14] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1097,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1097,Z1097⟩,⟨Z1840,(zp false [20,33] [40] 1 0 (by decide)),Z1840,Z1840⟩,⟨(R u120 Z2822 120),(zp false [20,23,33] [] 0 0 (by decide)),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u8 Z354 8),(R (zp true [21,31] [32] 0 0 (by decide)) u96 96),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1180,(zp true [19,21,41] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,33,54] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R u92 Z611 92),(zp true [41,59] [32] 0 1 (by decide)),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1371,(zp true [22,26,41] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk109.1.2.2.1.1,(zp false [5,29,53] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 14 1 (by decide))⟩,⟨⟨Z960,(zp true [11,41,59] [] 0 0 (by decide)),Z960,Z960⟩,⟨Z1576,(zp true [28,59,62] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk49.2.1.1.1.2.2,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,(zb 38 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 48 2 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1001,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1001,Z1001⟩,⟨Z1612,(zp true [35,41,59] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨(R u120 Z2660 120),(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z194,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),Z194,Z194⟩,⟨Z1124,(zp true [14,21,62] [] 0 0 (by decide)),Z1124,Z1124⟩,⟨Z1884,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z1884,Z1884⟩,⟨(R (R u120 Z2891 120) u128 128),(zp false [23,30,39] [] 0 0 (by decide)),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [26,59] [16] 1 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1201,(zp true [21,22,28] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨bk43.1.2.2.1.1,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨Z696,(zp true [11,19,21] [] 0 0 (by decide)),Z696,Z696⟩,⟨(R u92 (R u90 Z1455 90) 92),(zp true [22,38,59] [] 0 0 (by decide)),(R u92 (R u90 Z1455 90) 92),(R u92 (R u90 Z1455 90) 92)⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 54 3 (by decide)),Z35,Z35⟩,⟨(R u92 Z1029 92),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R (R Z1646 u16 16) u28 28),(zp false [3,39] [40] 0 0 (by decide)),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u8 Z262 8),(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1144,(zp true [14,28,41] [] 0 0 (by decide)),Z1144,Z1144⟩,⟨Z1965,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),Z1965,Z1965⟩,(R u126 (zu 57 1 [59,61,49] (by decide)) 126)⟩,⟨⟨bk43.1.1.1.2.1.1,(R (R (zp true [31,37] [32] 0 1 (by decide)) u96 96) u102 102),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨(R Z1275 u26 26),(zp true [21,28,41] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨bk43.2.1.2.1.2.1,(zp false [5,17,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zb 0 4 (by decide))⟩,⟨⟨(R u112 Z810 112),(R (zp true [11,22,31] [] 0 0 (by decide)) u96 96),(R u112 Z810 112),(R u112 Z810 112)⟩,⟨Z1503,(zp true [26,35,59] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 28 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(m.conC 7 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1072,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z1072,Z1072⟩,⟨(R Z1779 u102 102),(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2801,(zp false [17,29,57] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨(R u8 Z310 8),(zp true [14,59] [32] 0 1 (by decide)),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1161,(zp true [14,38,59] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨(R Z2046 u111 111),(zp false [3,23,39] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,bk107.2.2.2.1.1⟩,⟨⟨(R Z587 u16 16),(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u90 Z1341 90),(R (zp true [21,37,59] [] 0 0 (by decide)) u102 102),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk45.1.2.2.2.2.1,(zp false [5,23,30] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(zb 11 1 (by decide))⟩,⟨⟨(R Z907 u26 26),(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R Z1540 u26 26),(zp true [28,35,41] [] 0 0 (by decide)),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 35 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [11,28] [32] 0 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1101,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u102 102),Z1101,Z1101⟩,⟨Z1856,(zp false [20,54] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨Z2830,(zp false [20,24,53] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R u8 Z360 8),(zp true [21,41] [16] 1 0 (by decide)),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1184,(zp true [19,22,62] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,39,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R u126 bk109.2.2.2.1.2.1 126)⟩,⟨⟨bk45.1.1.1.2.1,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨(R u92 Z1387 92),(zp true [22,28,41] [] 0 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk109.2.1.2.1.1,(zp false [5,30,39] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 14 5 (by decide))⟩,⟨⟨Z971,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z971,Z971⟩,⟨Z1580,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),Z1580,Z1580⟩,⟨bk113.2.1.2.2.1,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 41 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 51 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1016,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1016,Z1016⟩,⟨Z1616,(R (zp true [37,38,59] [] 0 0 (by decide)) u102 102),Z1616,Z1616⟩,⟨(R u120 Z2671 120),(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1128,(zp true [14,22,41] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1888,(zp false [3,9,39] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨bk113.2.2.2.1.2.1,(zp false [29,30,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z466,(zp true [26,62] [32] 0 1 (by decide)),Z466,Z466⟩,⟨(R u8 Z1207 8),(zp true [21,22,41] [] 0 0 (by decide)),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R (R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111) u128 128)⟩,⟨⟨(R Z747 u16 16),(zp true [11,19,62] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1467,(zp true [22,59,62] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨(R u49 Z2505 49),(zp false [6,17,29] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 23 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 57 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R u92 Z1033 92),(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [5,17] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2734,(zp false [17,23,29] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(zp true [14,21] [32] 0 1 (by decide)),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1148,(R (R (zp true [14,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z1148,Z1148⟩,⟨Z1996,(zp false [3,17,29] [] 0 0 (by decide)),Z1996,Z1996⟩,(R u126 (zu 57 1 [61,49,41] (by decide)) 126)⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u90 Z1281 90),(R (R (zp true [21,31,37] [] 0 0 (by decide)) u96 96) u102 102),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨bk43.2.1.1.2.2.1,(zp false [5,18,39] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,26,28] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1510,(R (zp true [26,37,62] [] 0 0 (by decide)) u102 102),Z1510,Z1510⟩,⟨Z2522,(zp false [9,29,53] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 29 3 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 62 4 (by decide)),Z87,Z87⟩,⟨Z1083,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),Z1083,Z1083⟩,⟨Z1784,(zp false [17,20] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨(R Z2810 u56 56),(zp false [17,53,54] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z341,(R (zp true [19,31] [16] 1 0 (by decide)) u96 96),Z341,Z341⟩,⟨Z1166,(zp true [14,59,62] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z2050,(zp false [3,29,39] [] 0 0 (by decide)),Z2050,Z2050⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z593,(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),Z593,Z593⟩,⟨(R u92 (R u90 Z1346 90) 92),(zp true [21,38,62] [] 0 0 (by decide)),(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,⟨bk45.1.2.2.1.1,(zp false [5,23,53] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 11 5 (by decide))⟩,⟨⟨(R u90 Z926 90),(zp true [11,35,59] [] 0 0 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u90 Z1550 90),(R (zp true [28,37,41] [] 0 0 (by decide)) u102 102),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨bk113.1.2.2.2.1,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 35 5 (by decide))⟩⟩,⟨⟨⟨(R u8 Z147 8),(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1105,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z1105,Z1105⟩,⟨Z1863,(zp false [3,5,6] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨(R u120 Z2870 120),(zp false [20,29,51] [] 0 0 (by decide)),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u8 Z369 8),(zp true [22,28] [32] 0 0 (by decide)),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1188,(R (R (zp true [19,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z1188,Z1188⟩,⟨Z2174,(zp false [5,6,20] [] 0 0 (by decide)),Z2174,Z2174⟩,bk109.2.2.2.2.2.1⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u92 Z1395 92),(R (R (zp true [22,31,37] [] 0 0 (by decide)) u96 96) u102 102),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk45.2.1.2.1.1,(zp false [5,33,57] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 17 3 (by decide))⟩,⟨⟨Z983,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z983,Z983⟩,⟨Z1584,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u96 96) u102 102),Z1584,Z1584⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 44 1 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z989,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z989,Z989⟩,⟨Z1589,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),Z1589,Z1589⟩,⟨Z2644,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),Z2644,Z2644⟩⟩,⟨⟨Z161,(zp true [11,59] [16] 1 0 (by decide)),Z161,Z161⟩,⟨Z1110,(zp true [14,21,26] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1876,(zp false [3,5,29] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R u120 Z2879 120),(zp false [23,29,30] [] 0 0 (by decide)),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(zp true [26,28] [32] 0 1 (by decide)),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1193,(zp true [19,35,62] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z2201,(zp false [5,6,53] [] 0 0 (by decide)),Z2201,Z2201⟩,(R u126 (zu 61 1 [60,53,29] (by decide)) 126)⟩,⟨⟨(R Z665 u78 78),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 (R u90 Z1442 90) 92),(zp true [22,35,41] [] 0 0 (by decide)),(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,⟨(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(zp false [5,51,57] [] 0 0 (by decide)),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128)⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 53 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1022,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1022,Z1022⟩,⟨(R Z1621 u96 96),(zp true [38,41,59] [] 0 0 (by decide)),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨bk49.2.2.1.2.2.1,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1134,(zp true [14,26,41] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R (R Z2968 u26 26) u62 62),(zp false [29,39,53] [] 0 0 (by decide)),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R Z485 u26 26),(zp true [28,41] [32] 0 1 (by decide)),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1223 u56 56),(zp true [21,26,41] [] 0 0 (by decide)),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨bk107.1.2.2.1.2.2,(zp false [5,17,20] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩,⟨⟨Z755,(R (zp true [11,21,37] [] 0 0 (by decide)) u102 102),Z755,Z755⟩,⟨Z1477,(zp true [26,28,62] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk113.1.1.1.1.2.1,(zp false [6,23,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 24 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 59 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1063,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1063,Z1063⟩,⟨Z1743,(zp false [5,33] [40] 0 0 (by decide)),Z1743,Z1743⟩,⟨(R u126 (R u120 Z2762 120) 126),(zp false [17,23,57] [] 0 0 (by decide)),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1154,(zp true [14,35,41] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z2021,(zp false [3,18,39] [] 0 0 (by decide)),Z2021,Z2021⟩,bk43.2.2.2.1.2.1⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1292,(R (zp true [21,35,37] [] 0 0 (by decide)) u102 102),Z1292,Z1292⟩,⟨bk107.2.1.2.1.1,(zp false [5,20,33] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 7 3 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1517,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),Z1517,Z1517⟩,⟨bk49.1.2.2.2.1,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 31 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1094,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1094,Z1094⟩,⟨bk107.1.1.2.2.2.2,(zp false [20,24] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u120 Z2819 120),(zp false [20,23,24] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R Z349 u72 72),(zp true [21,28] [32] 0 1 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1177,(zp true [19,21,35] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨(R u120 Z2081 120),(zp false [3,30,51] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u92 (zu 59 1 [58,51,27] (by decide)) 92)⟩,⟨⟨(R u92 Z605 92),(zp true [38,59] [32] 0 1 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u90 Z1353 90),(R (zp true [22,26,31] [] 0 0 (by decide)) u96 96),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk45.2.1.1.2.2.2,(zp false [5,29,33] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 13 4 (by decide))⟩,⟨⟨Z957,(zp true [11,38,41] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1573,(zp true [28,38,62] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨Z2575,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z2575,Z2575⟩,(zb 37 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(m.conC 10 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨Z995,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨Z1609,(R (zp true [35,37,59] [] 0 0 (by decide)) u102 102),Z1609,Z1609⟩,⟨(R Z2651 u56 56),(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z191,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z191,Z191⟩,⟨Z1114,(zp true [14,21,38] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1881,(zp false [3,5,51] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨(R (R u120 Z2888 120) u128 128),(zp false [23,29,53] [] 0 0 (by decide)),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(zp true [26,38] [16] 1 0 (by decide)),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1197,(zp true [19,38,59] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z2205,(zp false [5,9,51] [] 0 0 (by decide)),Z2205,Z2205⟩,(R (R u126 (R (zl 61 1 [60,63,53,45,29] (by decide)) u110 110) 126) u128 128)⟩,⟨⟨(R Z693 u16 16),(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u92 Z1449 92),(R (zp true [22,37,59] [] 0 0 (by decide)) u102 102),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R (R u112 (R Z2486 u111 111) 112) u128 128),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R (R u112 (R Z2486 u111 111) 112) u128 128),(R (R u112 (R Z2486 u111 111) 112) u128 128)⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 54 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u92 Z1026 92),(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u64 Z1629 64),(zp false [3,5] [40] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.2.2.1.1.1,(zp false [17,18,51] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z247,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z247,Z247⟩,⟨Z1141,(zp true [14,28,35] [] 0 0 (by decide)),Z1141,Z1141⟩,⟨Z1955,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z1955,Z1955⟩,⟨(R u126 Z2973 126),(zp false [30,33,39] [] 0 0 (by decide)),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u90 Z505 90),(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R Z1248 u72 72) u96 96),(zp true [21,28,35] [] 0 0 (by decide)),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨bk107.2.1.1.2.1.2,(zp false [5,17,33] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 0 2 (by decide))⟩,⟨⟨(R Z774 u111 111),(zp true [11,21,62] [] 0 0 (by decide)),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1494,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z1494,Z1494⟩,⟨bk113.1.1.2.1.1,(zp false [6,30,39] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 59 5 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1068,(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u102 102),Z1068,Z1068⟩,⟨Z1755,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z1755,Z1755⟩,⟨(R u126 (R u120 Z2775 120) 126),(zp false [17,29,51] [] 0 0 (by decide)),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R u8 Z307 8),(zp true [14,41] [32] 0 1 (by decide)),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1158,(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),Z1158,Z1158⟩,⟨Z2041,(zp false [3,20,39] [] 0 0 (by decide)),Z2041,Z2041⟩,bk107.2.2.2.2.1.2⟩,⟨⟨Z559,(zp true [35,59] [32] 0 0 (by decide)),Z559,Z559⟩,⟨(R u92 (R u90 Z1335 90) 92),(zp true [21,35,62] [] 0 0 (by decide)),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨bk107.2.1.1.2.2.2,(zp false [5,20,54] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 9 3 (by decide))⟩,⟨⟨(R Z904 u26 26),(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1522,(R (zp true [28,31,59] [] 0 0 (by decide)) u96 96),Z1522,Z1522⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 33 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [11,21] [16] 1 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1098,(R (R (zp true [13,37,38] [] 0 0 (by decide)) u78 78) u102 102),Z1098,Z1098⟩,⟨Z1849,(zp false [20,39] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨(R u120 Z2823 120),(zp false [20,23,39] [] 0 0 (by decide)),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u8 Z356 8),(R (zp true [21,31] [32] 0 1 (by decide)) u96 96),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1181,(zp true [19,21,59] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [3,39,51] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,bk45.2.2.2.2.2.1⟩,⟨⟨Z613,(zp true [41,62] [16] 1 0 (by decide)),Z613,Z613⟩,⟨(R Z1383 u28 28),(zp true [22,26,59] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk109.1.2.1.2.2.1,(zp false [5,29,54] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 14 2 (by decide))⟩,⟨⟨Z962,(zp true [11,41,62] [] 0 0 (by decide)),Z962,Z962⟩,⟨Z1577,(R (R (zp true [31,35,37] [] 0 0 (by decide)) u96 96) u102 102),Z1577,Z1577⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 38 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 48 3 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1002,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1002,Z1002⟩,⟨Z1613,(zp true [35,41,62] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨(R u120 Z2661 120),(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [13,22] [32] 0 0 (by decide)) u78 78),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1125,(zp true [14,22,26] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨Z1885,(zp false [3,6,23] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R (R u120 Z2892 120) u128 128),(zp false [23,39,54] [] 0 0 (by decide)),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [26,59] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1203,(zp true [21,22,35] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R u64 (zu 62 0 [63,60,54] (by decide)) 64)⟩,⟨⟨(R Z697 u16 16),(zp true [11,19,26] [] 0 0 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u92 Z1459 92),(zp true [22,38,62] [] 0 0 (by decide)),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.conC 3 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u92 Z1030 92),(R (zp true [13,22,59] [] 0 0 (by decide)) u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1678,(zp false [3,39] [40] 1 0 (by decide)),Z1678,Z1678⟩,⟨bk113.2.1.2.2.2.2,(zp false [17,20,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u8 Z263 8),(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1145,(zp true [14,28,59] [] 0 0 (by decide)),Z1145,Z1145⟩,⟨Z1966,(zp false [3,17,18] [] 0 0 (by decide)),Z1966,Z1966⟩,(R u126 (zu 57 1 [59,61,41] (by decide)) 126)⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R Z1276 u26 26),(zp true [21,28,59] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨bk43.2.1.2.2.1.1,(zp false [5,17,54] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(m.conC 4 (by decide))⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),(zp true [11,22,41] [] 0 0 (by decide)),(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨Z1506,(zp true [26,35,62] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 28 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 62 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1076,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1076,Z1076⟩,⟨(R Z1780 u102 102),(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2804,(zp false [17,30,53] [] 0 0 (by decide)),Z2804,Z2804⟩⟩,⟨⟨Z318,(zp true [14,62] [32] 0 1 (by decide)),Z318,Z318⟩,⟨Z1163,(zp true [14,38,62] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨(R Z2047 u111 111),(zp false [3,23,51] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u90 Z1342 90),(R (zp true [21,37,62] [] 0 0 (by decide)) u102 102),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk45.1.2.2.2.1,(zp false [5,23,33] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 11 2 (by decide))⟩,⟨⟨(R Z908 u26 26),(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R (R Z1541 u26 26) u62 62),(zp true [28,35,59] [] 0 0 (by decide)),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [11,31] [16] 0 0 (by decide)) u96 96),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1102,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1102,Z1102⟩,⟨Z1858,(zp false [20,57] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨Z2831,(zp false [20,29,30] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R u8 Z363 8),(zp true [21,41] [32] 0 1 (by decide)),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1185,(zp true [19,26,35] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [5,6,9] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R u126 bk109.2.2.2.1.1 126)⟩,⟨⟨bk45.1.1.1.1.2.2,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨(R u92 Z1388 92),(zp true [22,28,59] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(zp false [5,30,53] [] 0 0 (by decide)),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,(zb 17 0 (by decide))⟩,⟨⟨Z979,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z979,Z979⟩,⟨Z1581,(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),Z1581,Z1581⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 41 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 51 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u92 Z1017 92),(R (R (zp true [13,21,31] [] 0 0 (by decide)) u78 78) u96 96),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1617,(R (zp true [37,38,62] [] 0 0 (by decide)) u102 102),Z1617,Z1617⟩,⟨Z2678,(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),Z2678,Z2678⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1130,(zp true [14,22,59] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨Z1889,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z1889,Z1889⟩,⟨bk113.2.2.2.2.1.2,(zp false [29,33,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z472,(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),Z472,Z472⟩,⟨(R u8 Z1209 8),(zp true [21,22,59] [] 0 0 (by decide)),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R (R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111) u128 128)⟩,⟨⟨(R Z748 u16 16),(zp true [11,21,22] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1468,(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),Z1468,Z1468⟩,⟨bk113.1.1.1.2.1,(zp false [6,17,53] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 57 3 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R u92 Z1035 92),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [5,20] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R (R Z2756 u56 56) u62 62),(zp false [17,23,33] [] 0 0 (by decide)),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(zp true [14,22] [16] 1 0 (by decide)),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1149,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1149,Z1149⟩,⟨Z2006,(zp false [3,17,39] [] 0 0 (by decide)),Z2006,Z2006⟩,(R u126 (R u90 (zu 57 1 [61,49,25] (by decide)) 90) 126)⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [31,59] [16] 1 0 (by decide)) u96 96),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u90 Z1283 90),(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk43.2.2.1.1.1,(zp false [5,20,23] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 5 2 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1513,(zp true [26,38,59] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 62 5 (by decide)),Z88,Z88⟩,⟨Z1089,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),Z1089,Z1089⟩,⟨bk43.1.1.2.1.2.2,(zp false [17,23] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u120 Z2815 120),(zp false [18,23,29] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z343,(R (zp true [19,31] [32] 0 1 (by decide)) u96 96),Z343,Z343⟩,⟨Z1167,(zp true [19,21,22] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨(R u8 Z2053 8),(zp false [3,29,51] [] 0 0 (by decide)),(R u8 Z2053 8),(R u8 Z2053 8)⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨(R u92 Z597 92),(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u92 (R u90 Z1347 90) 92),(zp true [21,41,59] [] 0 0 (by decide)),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨bk45.1.2.2.1.2.1,(zp false [5,23,54] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zb 13 0 (by decide))⟩,⟨⟨(R u90 Z927 90),(zp true [11,35,62] [] 0 0 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u126 (R u90 Z1552 90) 126),(R (zp true [28,37,59] [] 0 0 (by decide)) u102 102),(R u126 (R u90 Z1552 90) 126),(R u126 (R u90 Z1552 90) 126)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨(R u8 Z152 8),(zp true [11,35] [32] 0 1 (by decide)),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1106,(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),Z1106,Z1106⟩,⟨Z1866,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z1866,Z1866⟩,⟨(R u120 Z2872 120),(zp false [20,29,53] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u8 Z372 8),(zp true [22,28] [32] 0 1 (by decide)),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1189,(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),Z1189,Z1189⟩,⟨Z2175,(zp false [5,6,23] [] 0 0 (by decide)),Z2175,Z2175⟩,bk109.2.2.2.2.1⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1397,(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),Z1397,Z1397⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [5,39,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 17 4 (by decide))⟩,⟨⟨Z984,(R (R (zp true [13,14,37] [] 0 0 (by decide)) u78 78) u102 102),Z984,Z984⟩,⟨Z1585,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u96 96) u102 102),Z1585,Z1585⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 42 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 44 2 (by decide)),bk1.1.1.1.1.2.2,bk1.1.1.1.1.2.2⟩,⟨Z990,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨Z1590,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),Z1590,Z1590⟩,⟨Z2648,(R (zp false [15,24,54] [] 0 0 (by decide)) u16 16),Z2648,Z2648⟩⟩,⟨⟨(R Z188 u72 72),(zp true [11,59] [32] 0 1 (by decide)),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1111,(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),Z1111,Z1111⟩,⟨Z1877,(zp false [3,5,30] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨(R u120 Z2882 120),(zp false [23,29,33] [] 0 0 (by decide)),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1194,(R (zp true [19,37,41] [] 0 0 (by decide)) u102 102),Z1194,Z1194⟩,⟨(R Z2202 u110 110),(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u126 (zu 61 1 [57,53,29] (by decide)) 126)⟩,⟨⟨Z677,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z677,Z677⟩,⟨(R u92 (R u90 Z1443 90) 92),(zp true [22,35,59] [] 0 0 (by decide)),(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,⟨(R u112 (R (R Z2483 u110 110) u111 111) 112),(zp false [5,53,54] [] 0 0 (by decide)),(R u112 (R (R Z2483 u110 110) u111 111) 112),(R u112 (R (R Z2483 u110 110) u111 111) 112)⟩,(zb 18 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 53 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u92 Z1023 92),(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R Z1622 u96 96),(zp true [38,41,62] [] 0 0 (by decide)),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨bk49.2.2.1.2.1,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [13,37] [16] 1 0 (by decide)) u78 78) u102 102),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1137,(zp true [14,26,59] [] 0 0 (by decide)),Z1137,Z1137⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2970 u26 26),(zp false [29,51,53] [] 0 0 (by decide)),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u90 Z495 90),(zp true [28,59] [16] 1 0 (by decide)),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u120 Z1231 120),(zp true [21,26,59] [] 0 0 (by decide)),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨bk107.1.2.2.1.1,(zp false [5,17,23] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R u64 (R (R (R (zl 63 0 [61,59,55,47,31] (by decide)) u48 48) u56 56) u62 62) 64)⟩,⟨⟨Z758,(zp true [11,21,38] [] 0 0 (by decide)),Z758,Z758⟩,⟨Z1489,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),Z1489,Z1489⟩,⟨bk113.1.1.2.1.2.2,(zp false [6,29,30] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 24 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 59 2 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1064,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1064,Z1064⟩,⟨Z1744,(zp false [5,53] [40] 0 0 (by decide)),Z1744,Z1744⟩,⟨(R u126 Z2769 126),(zp false [17,29,30] [] 0 0 (by decide)),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z300,(zp true [14,35] [32] 0 1 (by decide)),Z300,Z300⟩,⟨Z1155,(zp true [14,35,59] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z2022,(zp false [3,18,51] [] 0 0 (by decide)),Z2022,Z2022⟩,bk43.2.2.2.2.2.2⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [35,38] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1293,(zp true [21,35,38] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(zp false [5,20,39] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩,(zb 7 4 (by decide))⟩,⟨⟨Z883,(zp true [11,28,38] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1518,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u96 96) u102 102),Z1518,Z1518⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 31 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1095,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1095,Z1095⟩,⟨Z1833,(zp false [20,29] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨(R u120 Z2820 120),(zp false [20,23,29] [] 0 0 (by decide)),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z350 u72 72),(R (zp true [21,31] [16] 0 0 (by decide)) u96 96),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1178,(R (zp true [19,21,37] [] 0 0 (by decide)) u102 102),Z1178,Z1178⟩,⟨(R u120 (R u112 Z2083 112) 120),(zp false [3,33,39] [] 0 0 (by decide)),(R u120 (R u112 Z2083 112) 120),(R u120 (R u112 Z2083 112) 120)⟩,(R u92 (zu 59 1 [51,43,27] (by decide)) 92)⟩,⟨⟨(R u92 Z608 92),(zp true [38,62] [32] 0 1 (by decide)),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u90 Z1358 90),(zp true [22,26,35] [] 0 0 (by decide)),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u45 Z2312 45),(zp false [5,29,39] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 13 5 (by decide))⟩,⟨⟨Z958,(zp true [11,38,59] [] 0 0 (by decide)),Z958,Z958⟩,⟨Z1574,(zp true [28,41,59] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 38 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 48 0 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z996,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u102 102),Z996,Z996⟩,⟨Z1610,(R (zp true [35,37,62] [] 0 0 (by decide)) u102 102),Z1610,Z1610⟩,⟨Z2652,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),Z2652,Z2652⟩⟩,⟨⟨(R Z192 u72 72),(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1115,(zp true [14,21,41] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z1882,(zp false [3,5,54] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R u120 Z2889 120),(zp false [23,29,57] [] 0 0 (by decide)),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [26,38] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1198,(zp true [19,41,59] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R u126 (R (zl 61 1 [60,57,53,45,29] (by decide)) u110 110) 126)⟩,⟨⟨(R Z694 u16 16),(zp true [11,14,41] [] 0 0 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u92 (R u90 Z1453 90) 92),(R (zp true [22,37,62] [] 0 0 (by decide)) u102 102),(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 54 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1027,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u96 96),Z1027,Z1027⟩,⟨(R u64 Z1634 64),(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.2.2.2.1.1,(zp false [17,20,23] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z256,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z256,Z256⟩,⟨Z1142,(R (zp true [14,28,37] [] 0 0 (by decide)) u102 102),Z1142,Z1142⟩,⟨Z1962,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z1962,Z1962⟩,⟨(R u126 Z2978 126),(zp false [30,33,51] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1254,(R (zp true [21,28,37] [] 0 0 (by decide)) u102 102),Z1254,Z1254⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [5,17,39] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(m.conC 2 (by decide))⟩,⟨⟨(R Z775 u111 111),(zp true [11,22,26] [] 0 0 (by decide)),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1497,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),Z1497,Z1497⟩,⟨bk113.1.2.1.1.1,(zp false [6,30,54] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 28 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(m.conC 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1070,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Z1070,Z1070⟩,⟨Z1756,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1756,Z1756⟩,⟨(R u126 Z2778 126),(zp false [17,29,53] [] 0 0 (by decide)),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u8 Z308 8),(zp true [14,59] [16] 0 0 (by decide)),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1159,(R (zp true [14,37,62] [] 0 0 (by decide)) u102 102),Z1159,Z1159⟩,⟨(R Z2043 u111 111),(zp false [3,23,29] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,bk107.2.2.2.1.2.2⟩,⟨⟨Z565,(zp true [35,59] [32] 0 1 (by decide)),Z565,Z565⟩,⟨(R u92 (R u90 Z1336 90) 92),(R (zp true [21,37,38] [] 0 0 (by decide)) u102 102),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨bk107.2.1.1.2.2.1,(zp false [5,23,24] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 9 4 (by decide))⟩,⟨⟨(R Z905 u26 26),(R (R (zp true [11,31,37] [] 0 0 (by decide)) u96 96) u102 102),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1527,(R (zp true [28,31,62] [] 0 0 (by decide)) u96 96),Z1527,Z1527⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 33 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [11,21] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1099,(R (R (zp true [13,37,41] [] 0 0 (by decide)) u78 78) u102 102),Z1099,Z1099⟩,⟨Z1850,(zp false [20,51] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨Z2827,(zp false [20,23,51] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨(R u8 Z357 8),(zp true [21,35] [16] 1 0 (by decide)),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1182,(zp true [19,21,62] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [3,39,53] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,bk45.2.2.2.2.1.2⟩,⟨⟨Z618,(zp true [41,62] [32] 0 1 (by decide)),Z618,Z618⟩,⟨(R Z1384 u28 28),(zp true [22,26,62] [] 0 0 (by decide)),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk109.1.2.1.2.1,(zp false [5,29,57] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 14 3 (by decide))⟩,⟨⟨Z967,(zp true [11,59,62] [] 0 0 (by decide)),Z967,Z967⟩,⟨Z1578,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z1578,Z1578⟩,⟨bk49.2.1.1.1.1,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 38 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 48 4 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1005,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1005,Z1005⟩,⟨Z1614,(zp true [35,59,62] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨(R u120 Z2665 120),(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1126,(zp true [14,22,28] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨Z1886,(zp false [3,6,29] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2893,(zp false [24,29,53] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z455,(zp true [26,62] [16] 0 0 (by decide)),Z455,Z455⟩,⟨(R u8 Z1204 8),(R (zp true [21,22,37] [] 0 0 (by decide)) u102 102),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩,⟨⟨Z724,(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),Z724,Z724⟩,⟨(R (R u92 Z1464 92) u96 96),(zp true [22,41,59] [] 0 0 (by decide)),(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 54 5 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1031,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1031,Z1031⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,39] [46] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z267,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z267,Z267⟩,⟨Z1146,(zp true [14,28,62] [] 0 0 (by decide)),Z1146,Z1146⟩,⟨Z1967,(zp false [3,17,20] [] 0 0 (by decide)),Z1967,Z1967⟩,(R u126 (R u90 (zu 57 1 [59,61,25] (by decide)) 90) 126)⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1278 u26 26),(zp true [21,28,62] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk43.2.1.2.1.1,(zp false [5,17,57] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 0 5 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,22,59] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1507,(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),Z1507,Z1507⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 29 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(m.conC 6 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1078,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),Z1078,Z1078⟩,⟨Z1781,(R (zp false [15,30] [40] 1 0 (by decide)) u16 16),Z1781,Z1781⟩,⟨Z2807,(zp false [17,39,53] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z320,(zp true [19,21] [16] 1 0 (by decide)),Z320,Z320⟩,⟨Z1164,(zp true [14,41,59] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨(R Z2048 u111 111),(zp false [3,24,39] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 (R u90 Z1344 90) 92),(zp true [21,38,41] [] 0 0 (by decide)),(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,⟨bk45.2.1.1.1.1,(zp false [5,23,39] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 11 3 (by decide))⟩,⟨⟨(R u90 Z920 90),(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R (R Z1544 u26 26) u62 62),(zp true [28,35,62] [] 0 0 (by decide)),(R (R Z1544 u26 26) u62 62),(R (R Z1544 u26 26) u62 62)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨Z141,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),Z141,Z141⟩,⟨Z1103,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1103,Z1103⟩,⟨Z1859,(zp false [23,29] [40] 1 0 (by decide)),Z1859,Z1859⟩,⟨(R u120 Z2867 120),(zp false [20,29,33] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u8 Z365 8),(zp true [21,59] [32] 0 1 (by decide)),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1186,(R (zp true [19,28,31] [] 0 0 (by decide)) u96 96),Z1186,Z1186⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(R u126 bk109.2.2.1.2.2.2 126)⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u92 Z1391 92),(zp true [22,28,62] [] 0 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk45.2.1.2.2.1,(zp false [5,33,39] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 17 1 (by decide))⟩,⟨⟨Z980,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z980,Z980⟩,⟨Z1582,(R (R (zp true [31,37,38] [] 0 0 (by decide)) u96 96) u102 102),Z1582,Z1582⟩,⟨bk113.2.1.2.1.1,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 41 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 51 3 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1018,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z1018,Z1018⟩,⟨Z1618,(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102),Z1618,Z1618⟩,⟨Z2681,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),Z2681,Z2681⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (zp true [13,31] [16] 1 0 (by decide)) u78 78) u96 96),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1131,(zp true [14,22,62] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨Z1890,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),Z1890,Z1890⟩,⟨bk113.2.2.2.2.2.2,(zp false [29,33,51] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z477,(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),Z477,Z477⟩,⟨(R u8 Z1213 8),(zp true [21,22,62] [] 0 0 (by decide)),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨bk107.2.1.1.1.1,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R (R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111) u128 128)⟩,⟨⟨(R Z749 u16 16),(zp true [11,21,28] [] 0 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1471,(R (zp true [26,28,37] [] 0 0 (by decide)) u102 102),Z1471,Z1471⟩,⟨bk113.1.1.1.2.2.1,(zp false [6,20,29] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 57 4 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1038,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u102 102),Z1038,Z1038⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [5,23] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R Z2757 u56 56),(zp false [17,23,39] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(zp true [14,28] [16] 1 0 (by decide)),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1151,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z1151,Z1151⟩,⟨Z2017,(zp false [3,17,51] [] 0 0 (by decide)),Z2017,Z2017⟩,(R u126 (R u90 (zu 57 1 [61,41,25] (by decide)) 90) 126)⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u90 Z1284 90),(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(zp false [5,20,24] [] 0 0 (by decide)),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,(zb 7 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,26,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1514,(zp true [26,38,62] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨bk49.1.2.2.1.1,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 31 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 63 3 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1090,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96),Z1090,Z1090⟩,⟨Z1807,(zp false [17,29] [40] 1 0 (by decide)),Z1807,Z1807⟩,⟨(R u120 Z2816 120),(zp false [18,23,51] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z346,(zp true [21,22] [16] 1 0 (by decide)),Z346,Z346⟩,⟨Z1168,(zp true [19,21,26] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨(R u8 Z2056 8),(zp false [3,29,53] [] 0 0 (by decide)),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(m.sepC 59 (by decide))⟩,⟨⟨(R u92 Z599 92),(zp true [38,41] [16] 1 0 (by decide)),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 (R u90 Z1348 90) 92),(zp true [21,41,62] [] 0 0 (by decide)),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨bk45.1.2.1.2.2.2,(zp false [5,23,57] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 13 1 (by decide))⟩,⟨⟨Z932,(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),Z932,Z932⟩,⟨(R u126 Z1554 126),(R (zp true [28,37,62] [] 0 0 (by decide)) u102 102),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨bk113.2.1.1.1.1,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1107,(zp true [14,19,21] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1870,(zp false [3,5,17] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨(R u120 Z2873 120),(zp false [20,29,54] [] 0 0 (by decide)),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (zp true [22,31] [32] 0 0 (by decide)) u96 96),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1190,(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),Z1190,Z1190⟩,⟨Z2176,(zp false [5,6,29] [] 0 0 (by decide)),Z2176,Z2176⟩,bk109.2.2.1.2.2.1⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1401,(R (zp true [22,31,41] [] 0 0 (by decide)) u96 96),Z1401,Z1401⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [5,39,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 17 5 (by decide))⟩,⟨⟨Z985,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z985,Z985⟩,⟨Z1586,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Z1586,Z1586⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 42 3 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
